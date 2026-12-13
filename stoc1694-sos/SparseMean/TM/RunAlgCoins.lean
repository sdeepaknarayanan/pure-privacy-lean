import SparseMean.TM.RunAlgInput
import SparseMean.TM.RunAlgSamplerCert

/-!
# A polynomial common coin count for the concrete algorithm

A path has a sketch and two radius indices. Only a prescribed prefix of the sketch
and the capped radius indices affect the number of coins used. The encoded length of
these path descriptors is polynomial in the original input length, uniformly over all
paths, so the sampler's coin bound also has this form.
-/

open Turing.MultiTapeTM SoS.Solver SparseMean.Bit SparseMean.Assembly

namespace SparseMean.TM

/-- Inputs that enter the algorithm's core. -/
abbrev GoodInst (T : Tune) := {x : Inst // ValidIn T x.1 x.2.2.length ∧ shapeOK x = true}

abbrev encGoodInst (T : Tune) : GoodInst T ↪ List Bool :=
  (Function.Embedding.subtype _).trans encInst

/-- The actual constants and normalized records of an admitted input. -/
noncomputable def cstNorm (T : Tune) (x : GoodInst T) : Cst × List (List ℚ) :=
  let c := cstOf T x.val.1 x.val.2.1 x.val.2.2.length
  (c, x.val.2.2.map (normRec c.dp.d c.l0 c.Rb))

abbrev encCstNorm : (Cst × List (List ℚ)) ↪ List Bool :=
  encPair encCst (encList (encList encRat))

/-- A sketch prefix and the two indices used by a path's sampler request. -/
abbrev PathInfo := List Bool × ℕ × ℕ

abbrev encPathInfo : PathInfo ↪ List Bool := encPair encBits (encPair encNat encNat)

abbrev CoinPath (T : Tune) :=
  {a : GoodInst T × PathInfo //
    let c := (cstNorm T a.1).1
    a.2.1.length ≤ c.dp.m * c.dp.d ∧ a.2.2.1 ≤ c.Jc ∧ a.2.2.2 ≤ c.Jf}

abbrev encCoinPath (T : Tune) : CoinPath T ↪ List Bool :=
  (Function.Embedding.subtype _).trans (encPair (encGoodInst T) encPathInfo)

private noncomputable def clipCoinPath (T : Tune) (x : GoodInst T) (sk : List Bool) (j₁ j₂ : ℕ) :
    CoinPath T :=
  let c := (cstNorm T x).1
  ⟨(x, sk.take (c.dp.m * c.dp.d), min j₁ c.Jc, min j₂ c.Jf),
    by
      change (sk.take (c.dp.m * c.dp.d)).length ≤ c.dp.m * c.dp.d ∧
        min j₁ c.Jc ≤ c.Jc ∧ min j₂ c.Jf ≤ c.Jf
      exact ⟨by rw [List.length_take]; exact min_le_left _ _, min_le_right _ _, min_le_right _ _⟩⟩

/-- The sampler request corresponding to a canonical path. -/
private noncomputable def request (T : Tune) (a : CoinPath T) : SampleArg :=
  let (c, Y) := cstNorm T a.val.1
  ((c, rowsL c.dp.m c.dp.d a.val.2.1,
    fineGridQ c.h c.del0 (coarseGridQ c.h a.val.2.2.1) a.val.2.2.2), Y)

private theorem request_polyTime (T : Tune)
    (hCY : ComputableInPolyTime (cstNorm T) (encGoodInst T) encCstNorm) :
    ComputableInPolyTime (request T) (encCoinPath T) encLoIn' := by
  let en := encCoinPath T
  have hval : ComputableInPolyTime (fun a : CoinPath T => a.val) en
      (encPair (encGoodInst T) encPathInfo) :=
    ComputableInPolyTime.of_eq fun a => rfl
  have hx := (ComputableInPolyTime.fst (encGoodInst T) encPathInfo).comp hval
  have hv := (ComputableInPolyTime.snd (encGoodInst T) encPathInfo).comp hval
  have hsk := (ComputableInPolyTime.fst encBits (encPair encNat encNat)).comp hv
  have hjs := (ComputableInPolyTime.snd encBits (encPair encNat encNat)).comp hv
  have hj₁ := (ComputableInPolyTime.fst encNat encNat).comp hjs
  have hj₂ := (ComputableInPolyTime.snd encNat encNat).comp hjs
  have hpair := hCY.comp hx
  have hc := (ComputableInPolyTime.fst encCst (encList (encList encRat))).comp hpair
  have hY := (ComputableInPolyTime.snd encCst (encList (encList encRat))).comp hpair
  have hA := rowsL_polyTime.comp
    (((DPar.m_polyTime' (Cst.dp_polyTime' hc)).prod
      (DPar.d_polyTime' (Cst.dp_polyTime' hc))).prod hsk)
  have hL := fineGridQ_polyTime' (Cst.h_polyTime' hc) (Cst.del0_polyTime' hc)
    (coarseGridQ_polyTime' (Cst.h_polyTime' hc) hj₁) hj₂
  change ComputableInPolyTime _ _ (encPair encSP' (encList (encList encRat)))
  exact (hc.prod (hA.prod hL)).prod hY

private theorem pathLength_polyBounded (T : Tune)
    (hCY : ComputableInPolyTime (cstNorm T) (encGoodInst T) encCstNorm) :
    PolyBounded (fun a : CoinPath T => (encGoodInst T a.val.1).length)
      (fun a => (encCoinPath T a).length) := by
  let size (x : GoodInst T) := (encGoodInst T x).length
  let size' (a : CoinPath T) := size a.val.1
  let c (x : GoodInst T) := (cstNorm T x).1
  have hc : ComputableInPolyTime c (encGoodInst T) encCst :=
    (ComputableInPolyTime.fst encCst (encList (encList encRat))).comp hCY
  have hm := (DPar.m_polyTime' (Cst.dp_polyTime' hc)).polyBounded_length
  have hd := (DPar.d_polyTime' (Cst.dp_polyTime' hc)).polyBounded_length
  simp only [encUnary_apply, List.length_replicate] at hm hd
  have hJc := (Cst.Jc_polyTime' hc).polyBounded_length
  have hJf := (Cst.Jf_polyTime' hc).polyBounded_length
  have hsk : PolyBounded size' (fun a => a.val.2.1.length) :=
    ((hm.mul hd).comp (PolyBounded.self (size := size'))).mono fun a => a.property.1
  have hj₁ : PolyBounded size' (fun a => (encNat a.val.2.2.1).length) :=
    (hJc.comp (PolyBounded.self (size := size'))).mono fun a => length_encNat_mono a.property.2.1
  have hj₂ : PolyBounded size' (fun a => (encNat a.val.2.2.2).length) :=
    (hJf.comp (PolyBounded.self (size := size'))).mono fun a => length_encNat_mono a.property.2.2
  have hu := ((((PolyBounded.const 2).mul (PolyBounded.self (size := size'))).add
    ((PolyBounded.const 2).mul hsk)).add ((PolyBounded.const 2).mul hj₁)).add
      (hj₂.add (PolyBounded.const 3))
  apply hu.mono
  intro a
  change (encPair (encGoodInst T) encPathInfo a.val).length ≤ _
  simp only [encPathInfo, length_encPair, encBits_apply, size', size]
  omega

/-- A common coin budget with absolute constants covers every sketch and pair of radius indices,
including paths that the two draws never reach. -/
theorem coinsEnough_poly (T : Tune) (solve : Input → Output)
    (S : SampleArg × List Bool → List ℚ) (coinsS : SampleArg → ℕ) (K F : ℕ)
    (hle : ∀ x, coinsS x ≤ samplerBudget K F x)
    (hCY : ComputableInPolyTime (cstNorm T) (encGoodInst T) encCstNorm)
    (hCore : ∀ x : GoodInst T, CoreOK T (cstNorm T x).1) :
    ∃ Kc Ec : ℕ, 0 < Kc ∧ 0 < Ec ∧
      (parts T solve S coinsS).CoinsEnough (fun n => Kc * (n + 1) ^ Ec) := by
  let size (a : CoinPath T) := (encGoodInst T a.val.1).length
  let c (x : GoodInst T) := (cstNorm T x).1
  let Y (x : GoodInst T) := (cstNorm T x).2
  have hc : ComputableInPolyTime c (encGoodInst T) encCst :=
    (ComputableInPolyTime.fst encCst (encList (encList encRat))).comp hCY
  have hCn := (DPar.n_polyTime' (Cst.dp_polyTime' hc)).polyBounded_length
  have hCm := (DPar.m_polyTime' (Cst.dp_polyTime' hc)).polyBounded_length
  have hCd := (DPar.d_polyTime' (Cst.dp_polyTime' hc)).polyBounded_length
  have h1 := (qb₁_polyTime' hc).polyBounded_length
  have h2 := (qb₂_polyTime' hc T).polyBounded_length
  simp only [encUnary_apply, List.length_replicate] at hCn hCm hCd h1 h2
  have hpath : PolyBounded (fun a : CoinPath T => (encCoinPath T a).length) size :=
    PolyBounded.self.mono fun a => by
      change _ ≤ (encPair (encGoodInst T) encPathInfo a.val).length
      simp only [length_encPair, size]
      omega
  have hn := hCn.comp (g := fun a : CoinPath T => a.val.1) hpath
  have hinv : PolyBounded (fun a : CoinPath T => (encCoinPath T a).length)
      (fun a => ⌈(1 / (deficitScore Cst.dp).eps (request T a).1 : ℚ)⌉₊) :=
    (((PolyBounded.const (8 * (T.Cp + 1))).mul hn).add (PolyBounded.const 4)).mono
      fun a => samplerInv_le T a.val.1.val.2.1 a.val.1.val.2.2.length a.val.1.property.1 _ _
  have hBudget := samplerBudget_polyBounded_of (request_polyTime T hCY) hinv K F
  have hBudget' := hBudget.comp (g := id) (pathLength_polyBounded T hCY)
  have hsk := (hCm.mul hCd).comp (g := fun a : CoinPath T => a.val.1) (PolyBounded.self (size := size))
  have hfirst := h1.comp (g := fun a : CoinPath T => a.val.1) (PolyBounded.self (size := size))
  have hsecond := h2.comp (g := fun a : CoinPath T => a.val.1) (PolyBounded.self (size := size))
  obtain ⟨Kc, Ec, hB⟩ := (hsk.add (hfirst.add (hsecond.add hBudget'))).exists_le
  refine ⟨Kc + 1, Ec + 1, by omega, by omega, ?_⟩
  intro x hv hs sk j₁ j₂
  let hgood : GoodInst T := ⟨x, of_decide_eq_true hv, hs⟩
  let a : CoinPath T := clipCoinPath T hgood sk j₁ j₂
  let P := parts T solve S coinsS
  have hA :
      P.coinsS ((c hgood, sk, P.Lhat (c hgood) j₁ j₂), Y hgood) =
        guardC coinsS (request T a) := by
    change guardC coinsS ((c hgood, skRows (c hgood) sk,
      fineGridQ (c hgood).h (c hgood).del0 (coarseGridQ (c hgood).h (min j₁ (c hgood).Jc))
        (min j₂ (c hgood).Jf)), Y hgood) = guardC coinsS (request T a)
    change guardC coinsS ((c hgood, skRows (c hgood) sk,
      fineGridQ (c hgood).h (c hgood).del0 (coarseGridQ (c hgood).h (min j₁ (c hgood).Jc))
        (min j₂ (c hgood).Jf)), Y hgood) =
      guardC coinsS ((c hgood, rowsL (c hgood).dp.m (c hgood).dp.d
        (sk.take ((c hgood).dp.m * (c hgood).dp.d)),
        fineGridQ (c hgood).h (c hgood).del0 (coarseGridQ (c hgood).h (min j₁ (c hgood).Jc))
          (min j₂ (c hgood).Jf)), Y hgood)
    unfold skRows
    rw [rowsOf_eq, rowsL_take]
  have hG : guardC coinsS (request T a) ≤ samplerBudget K F (request T a) := by
    unfold guardC
    split
    · exact hle _
    · exact Nat.zero_le _
  change P.need (c hgood) (c hgood).dp.d (Y hgood) sk j₁ j₂ ≤ _
  unfold Parts.need
  have hq₁ : P.q₁ (c hgood) + P.b₁ (c hgood) = qb₁ (c hgood) :=
    q₁_eq T solve S coinsS (hCore hgood)
  have hq₂ : P.q₂ (c hgood) + P.b₂ (c hgood) = qb₂ T (c hgood) :=
    q₂_eq T solve S coinsS (hCore hgood)
  rw [hA, hq₁, hq₂]
  have hneed := Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_left hG (qb₂ T (c hgood))) (qb₁ (c hgood))) ((c hgood).dp.m * (c hgood).dp.d)
  exact hneed.trans ((hB a).trans
    (Nat.mul_le_mul (Nat.le_succ Kc) (Nat.pow_le_pow_right (by omega) (Nat.le_succ Ec))))


/-- The actual input adapter supplies the constants and normalized records for the
coin proof. Its empty tape contributes no resource to this bound. -/
theorem coinsEnough_poly_of_valid (T : Tune) (solve : Input → Output)
    (S : SampleArg × List Bool → List ℚ) (coinsS : SampleArg → ℕ) (K F : ℕ)
    (hle : ∀ x, coinsS x ≤ samplerBudget K F x) (hTc : T.c ≤ 1 / 12) :
    ∃ Kc Ec : ℕ, 0 < Kc ∧ 0 < Ec ∧
      (parts T solve S coinsS).CoinsEnough (fun n => Kc * (n + 1) ^ Ec) := by
  have hRaw : ComputableInPolyTime (fun x : GoodInst T => toRaw x.val) (encGoodInst T) encRaw :=
    ComputableInPolyTime.of_eq (fun x => (encRaw_toRaw x.val).symm)
  have hW := (wOf_polyTime T).comp (hRaw.prod (ComputableInPolyTime.const []))
  have hCY := (ComputableInPolyTime.fst encCstNorm encBits).comp hW
  refine coinsEnough_poly T solve S coinsS K F hle (hCY.of_enc_eq (fun x => ?_)) ?_
  · have e := congrArg Prod.fst (wOf_toRaw T x.val [] x.property.1 x.property.2)
    exact congrArg encCstNorm e.symm
  · intro x
    exact coreOK_cstOf_of_valid hTc x.property.1

end SparseMean.TM
