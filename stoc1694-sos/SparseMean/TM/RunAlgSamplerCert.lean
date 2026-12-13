import SparseMean.TM.RunAlgSamp

/-!
# The runtime of the guarded sampler

The cited time, space and coin bounds have the same expression. The score's
geometric size is computable in unary. On an admitted data set, the outer
parameter test controls the remaining inverse-privacy term.
-/

open Turing.MultiTapeTM SparseMean.Bit SparseMean.Assembly

namespace SparseMean.TM

abbrev SampleArg := SP Cst × List (List ℚ)

/-- The resource bound of the approved HKMN sampler and coin-count machines. -/
noncomputable def samplerBudget (K F : ℕ) (x : SampleArg) : ℕ :=
  K * ((encSIn encSP encRec x).length + (deficitScore Cst.dp).size x.1 +
    ⌈(1 / (deficitScore Cst.dp).eps x.1 : ℚ)⌉₊ + 1) ^ F

theorem deficitSize_polyTime :
    ComputableInPolyTime (deficitScore Cst.dp).size encSP encUnary := by
  have hp : ComputableInPolyTime (fun p : SP Cst => p) encSP encSP :=
    ComputableInPolyTime.id'
  have hn : ComputableInPolyTime (fun p : SP Cst => p.1.dp.n) encSP encUnary := by polytime
  have hm : ComputableInPolyTime (fun p : SP Cst => p.1.dp.m) encSP encUnary := by polytime
  have hlog := MaxCut.TM.clogQ_polyTime'
    (ComputableInPolyTime.rat_div' rOut_polyTime rIn_polyTime)
  exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hn hm) hlog

/-- The input test `1/ε ≤ n` pays for the sampler's inverse privacy factor.
The bound also covers the score's fixed privacy parameter on a rejected request. -/
theorem samplerInv_le (T : Tune) {p : Params} (l n : ℕ) (hv : ValidIn T p n)
    (A : List (List ℚ)) (L : ℚ) :
    ⌈(1 / (deficitScore Cst.dp).eps (cstOf T p l n, A, L) : ℚ)⌉₊ ≤
      8 * (T.Cp + 1) * n + 4 := by
  obtain ⟨_, _, _, hε, _, _, _, _, _, _, _, hnε, _, _, _⟩ := hv
  let q : SP Cst := (cstOf T p l n, A, L)
  change ⌈(1 / (if ValidP Cst.dp q then q.1.dp.eps else 1 / 4) : ℚ)⌉₊ ≤ _
  split_ifs
  · have he : q.1.dp.eps = epsS T p.2.2.2.1 := rfl
    have hcap : 0 < (8 : ℚ) * ((T.Cp : ℚ) + 1) := by positivity
    have hf : (1 : ℚ) / epsS T p.2.2.2.1 =
        (8 * ((T.Cp : ℚ) + 1)) * (1 / p.2.2.2.1) := by
      unfold epsS
      field_simp [hε.ne', hcap.ne']
    rw [he, hf]
    apply Nat.ceil_le.2
    push_cast
    have h := mul_le_mul_of_nonneg_left hnε hcap.le
    linarith
  · norm_num

theorem samplerBudget_polyBounded_of {P : Type} {encP : P ↪ List Bool}
    {x : P → SampleArg} (hx : ComputableInPolyTime x encP encLoIn')
    (hinv : PolyBounded (fun a => (encP a).length)
      (fun a => ⌈(1 / (deficitScore Cst.dp).eps (x a).1 : ℚ)⌉₊))
    (K F : ℕ) :
    PolyBounded (fun a => (encP a).length) (fun a => samplerBudget K F (x a)) := by
  have hp : ComputableInPolyTime (fun a => (x a).1) encP encSP := by
    rw [encLoIn_eq.symm] at hx
    exact (ComputableInPolyTime.fst encSP (encList encRec)).comp hx
  have hs := (deficitSize_polyTime.comp hp).polyBounded_length
  simp only [encUnary_apply, List.length_replicate] at hs
  have hlen := hx.polyBounded_length
  rw [← encLoIn_eq] at hlen
  exact (PolyBounded.const K).mul (((hlen.add hs).add hinv).add (PolyBounded.const 1) |>.pow F)

/-- Compose a certified sampler input with the guarded sampler. The supplied tape can
have any length. The algorithm's exact tape condition is used separately in `algCore_eq`. -/
theorem sampG_polyTime_of {P : Type} {encP : P ↪ List Bool}
    (S : SampleArg × List Bool → List ℚ) (coinsS : SampleArg → ℕ) (K F : ℕ)
    (hle : ∀ x, coinsS x ≤ samplerBudget K F x)
    (hS : ComputableInTimeAndSpace (fun a : HKMNScore.CoinIn coinsS => S a.1)
      ((Function.Embedding.subtype _).trans (Encoding.encPair (encSIn encSP encRec) Encoding.encBits))
      (Encoding.encList Encoding.encRat)
      (fun a => samplerBudget K F a.1.1) (fun a => samplerBudget K F a.1.1))
    (hc : ComputableInTimeAndSpace coinsS (encSIn encSP encRec) Encoding.encNat
      (samplerBudget K F) (samplerBudget K F))
    {z : P → SampleArg × List Bool} (hz : ComputableInPolyTime z encP (encZ encSP encRec))
    (hinv : PolyBounded (fun a => (encP a).length)
      (fun a => ⌈(1 / (deficitScore Cst.dp).eps (z a).1.1 : ℚ)⌉₊)) :
    ComputableInPolyTime
      (fun a => if validB (z a).1.1 = true then sampT S coinsS (z a) else [])
      encP (encList encRat) := by
  obtain ⟨K', E, hh⟩ :=
    sampT_computableInO encSP encRec S coinsS (samplerBudget K F) hle hS hc
  obtain ⟨T, U, hT, hU, hzO⟩ := hz.exists_computableInO
  have harg : ComputableInPolyTime (fun a => (z a).1) encP encLoIn' := by
    rw [← encLoIn_eq]
    exact (ComputableInPolyTime.fst (encSIn encSP encRec) encBits).comp hz
  have hb := samplerBudget_polyBounded_of harg hinv K F
  have htime : PolyBounded (fun a => (encP a).length)
      (fun a => K' * ((encZ encSP encRec (z a)).length + samplerBudget K F (z a).1 + 1) ^ E) :=
    (PolyBounded.const K').mul (((hz.polyBounded_length.add hb).add (PolyBounded.const 1)).pow E)
  have hsam : ComputableInPolyTime (fun a => sampT S coinsS (z a)) encP (encList encRat) :=
    (hh.comp hzO).computableInPolyTime (hT.add htime) (hU.add htime)
  have hp : ComputableInPolyTime (fun a => (z a).1.1) encP encSP := by
    rw [← encLoIn_eq] at harg
    exact (ComputableInPolyTime.fst encSP (encList encRec)).comp harg
  exact (validB_polyTime.comp hp).ite' hsam (ComputableInPolyTime.const [])

end SparseMean.TM
