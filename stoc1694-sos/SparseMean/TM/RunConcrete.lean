import SparseMean.TM.RunAlgInput
import SparseMean.TM.RunAlgSamplerCert
import SparseMean.TM.RunAlgCoins
import SparseMean.TM.RunGuard
import SparseMean.TM.RunBounds

/-!
# The exact native machine for the sparse-mean algorithm

The parameter and shape gate runs on every input. The admitted branch reads
the normalized records, makes the certified profile, sampler, and decoding
calls, and uses the very same coin blocks as the statistical algorithm.
-/

open Turing.MultiTapeTM SoS.Solver SparseMean.Assembly SparseMean.Bit

namespace SparseMean.TM

private def gate (T : Tune) (x : Inst) : Bool :=
  validInB T x.1 x.2.2.length && shapeOK x

private def rawInput {coinsN : ℕ → ℕ} (z : CoinInput coinsN) : RawRun :=
  (toRaw z.val.1, z.val.2)

private theorem rawInput_polyTime (coinsN : ℕ → ℕ) :
    ComputableInPolyTime (rawInput (coinsN := coinsN)) (encCoinInput coinsN) encRawRun :=
  ComputableInPolyTime.of_eq fun z => by
    change encPair encRaw encBits (toRaw z.val.1, z.val.2) = encPair encInst encBits z.val
    change frame (encRaw (toRaw z.val.1)) ++ z.val.2 = frame (encInst z.val.1) ++ z.val.2
    rw [encRaw_toRaw]

private theorem gate_input_polyTime (T : Tune) (coinsN : ℕ → ℕ) :
    ComputableInPolyTime (fun z : CoinInput coinsN => gate T z.val.1)
      (encCoinInput coinsN) encBool :=
  ((guardW_polyTime T).comp (rawInput_polyTime coinsN)).of_enc_eq
    fun z => congrArg encBool (guardW_toRaw T z.val.1 z.val.2).symm

/-- The admitted machine branch, with the native solver pads in the profile and
decoder calls. The sampler and its coin count use their certified machines. -/
private def nativeCore (T : Tune) (C : ℕ) (solve : Input → Output)
    (S : SampleArg × List Bool → List ℚ) (coinsS : SampleArg → ℕ) (w : WIn) : List ℚ :=
  decOfL C solve w.1.1 (AW w) (sampG S coinsS (preW T C solve w))

private theorem norm_read {T : Tune} {coinsN : ℕ → ℕ} {z : CoinInput coinsN}
    (h : gate T z.val.1 = true) :
    wOf T (rawInput z) =
      let c := cstOf T z.val.1.1 z.val.1.2.1 z.val.1.2.2.length
      ((c, z.val.1.2.2.map (normRec z.val.1.1.2.1 z.val.1.2.1 c.Rb)), z.val.2) := by
  obtain ⟨hv, hs⟩ := Bool.and_eq_true_iff.mp h
  exact wOf_toRaw T _ _ (of_decide_eq_true hv) hs

private theorem nativeCore_polyTime
    (T : Tune) {C : ℕ} (hC : 1 ≤ C) {solve : Input → Output}
    (hSolve : ComputableInTimeAndSpace solve encInput encOutput (timeBound C)
      (fun x => timeBound C x + (encInput x).length))
    (S : SampleArg × List Bool → List ℚ) (coinsS : SampleArg → ℕ) (K F : ℕ)
    (hle : ∀ x, coinsS x ≤ samplerBudget K F x)
    (hS : ComputableInTimeAndSpace (fun a : HKMNScore.CoinIn coinsS => S a.val)
      ((Function.Embedding.subtype _).trans (Encoding.encPair (encSIn encSP encRec) Encoding.encBits))
      (Encoding.encList Encoding.encRat)
      (fun a => samplerBudget K F a.val.1) (fun a => samplerBudget K F a.val.1))
    (hc : ComputableInTimeAndSpace coinsS (encSIn encSP encRec) Encoding.encNat
      (samplerBudget K F) (samplerBudget K F))
    {A : Type} {encA : A ↪ List Bool} {w : A → WIn}
    (hRead : ComputableInPolyTime w encA encWIn)
    (hInv : PolyBounded (fun a : A => (encA a).length)
      (fun a => ⌈(1 / (deficitScore Cst.dp).eps (preW T C solve (w a)).1.1 : ℚ)⌉₊)) :
    ComputableInPolyTime (fun a : A => nativeCore T C solve S coinsS (w a)) encA encOut := by
  have hNativeInput : ComputableInPolyTime (fun a : A => preW T C solve (w a)) encA (encZ encSP encRec) := by
    rw [encZ, encLoIn_eq]
    exact (preW_polyTime T hC hSolve).comp hRead
  have hSam : ComputableInPolyTime (fun a : A => sampG S coinsS (preW T C solve (w a)))
      encA (encList encRat) := by
    unfold sampG
    exact sampG_polyTime_of S coinsS K F hle hS hc hNativeInput hInv
  have hDecodeInput : ComputableInPolyTime
      (fun a : A => ((w a).1.1, AW (w a), sampG S coinsS (preW T C solve (w a))) : A → DecIn)
      encA encDecIn :=
    (cW_polyTime.comp hRead).prod ((AW_polyTime.comp hRead).prod hSam)
  have hDecode := (decOfL_polyTime hC hSolve).comp hDecodeInput
  exact hDecode.of_enc_eq fun _ => rfl

private theorem nativeCore_eq
    (T : Tune) (ht : T.c ≤ 1 / 12) (C : ℕ) (solve : Input → Output)
    (S : SampleArg × List Bool → List ℚ) (coinsS : SampleArg → ℕ)
    {coinsN : ℕ → ℕ} (hEnough : (parts T solve S coinsS).CoinsEnough coinsN)
    (z : CoinInput coinsN) :
    alg (parts T solve S coinsS) z.val =
      (if gate T z.val.1 then nativeCore T C solve S coinsS (wOf T (rawInput z)) else []) := by
  by_cases h : gate T z.val.1 = true
  · obtain ⟨hp, hshape⟩ := Bool.and_eq_true_iff.mp h
    have hv : ValidIn T z.val.1.1 z.val.1.2.2.length := of_decide_eq_true hp
    have hCst := coreOK_cstOf_of_valid (ell := z.val.1.2.1) ht hv
    have hNeed sk j₁ j₂ := hEnough z.val.1 hp hshape sk j₁ j₂
    have hTape sk j₁ j₂ := (hNeed sk j₁ j₂).trans_eq z.property.symm
    have hAlg : ((parts T solve S coinsS).valid z.val.1.1 z.val.1.2.2.length &&
        shapeOK z.val.1) = true := h
    simp only [alg, hAlg, ite_true, h, nativeCore]
    rw [show wOf T (rawInput z) = _ from norm_read h]
    exact algCore_eq T C solve S coinsS hCst _ _ hTape
  · have hf : gate T z.val.1 = false := Bool.eq_false_of_not_eq_true h
    have hAlg : ((parts T solve S coinsS).valid z.val.1.1 z.val.1.2.2.length &&
        shapeOK z.val.1) = false := hf
    simp [alg, hf, hAlg]

set_option maxHeartbeats 800000 in
private theorem concrete_run_polyTime
    (T : Tune) (ht : T.c ≤ 1 / 12) {C : ℕ} (hC : 1 ≤ C) {solve : Input → Output}
    (hSolve : ComputableInTimeAndSpace solve encInput encOutput (timeBound C)
      (fun x => timeBound C x + (encInput x).length))
    (S : SampleArg × List Bool → List ℚ) (coinsS : SampleArg → ℕ) (K F : ℕ)
    (hle : ∀ x, coinsS x ≤ samplerBudget K F x)
    (hS : ComputableInTimeAndSpace (fun a : HKMNScore.CoinIn coinsS => S a.val)
      ((Function.Embedding.subtype _).trans (Encoding.encPair (encSIn encSP encRec) Encoding.encBits))
      (Encoding.encList Encoding.encRat)
      (fun a => samplerBudget K F a.val.1) (fun a => samplerBudget K F a.val.1))
    (hc : ComputableInTimeAndSpace coinsS (encSIn encSP encRec) Encoding.encNat
      (samplerBudget K F) (samplerBudget K F))
    {coinsN : ℕ → ℕ} (hEnough : (parts T solve S coinsS).CoinsEnough coinsN) :
    ComputableInPolyTime (fun z : CoinInput coinsN => alg (parts T solve S coinsS) z.val)
      (encCoinInput coinsN) encOut := by
  let I := CoinInput coinsN
  let A := {a : I // gate T a.val.1 = true}
  let en : A ↪ List Bool := (Function.Embedding.subtype _).trans (encCoinInput coinsN)
  let w (a : I) := wOf T (rawInput a)
  let input (a : A) := preW T C solve (w a.val)
  have hVal : ComputableInPolyTime (fun a : A => a.val) en (encCoinInput coinsN) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hRead : ComputableInPolyTime (fun a : A => w a.val) en encWIn :=
    ((wOf_polyTime T).comp (rawInput_polyTime coinsN)).comp hVal
  have hY : ComputableInPolyTime (fun a : A => (w a.val).1.2) en (encList encRec) := by
    exact ((ComputableInPolyTime.snd encCst (encList encRec)).comp
      (ComputableInPolyTime.fst (encPair encCst (encList encRec)) encBits)).comp hRead
  have hN := (ComputableInPolyTime.length_list encRec).comp hY
  have hN' : ComputableInPolyTime (fun a : A => a.val.val.1.2.2.length) en encUnary :=
    hN.of_enc_eq fun a => by
      change encUnary a.val.val.1.2.2.length = encUnary (w a.val).1.2.length
      rw [show w a.val = _ from norm_read a.property, List.length_map]
  have hNbound : PolyBounded (fun a : A => (en a).length) (fun a => a.val.val.1.2.2.length) := by
    simpa only [encUnary_apply, List.length_replicate] using hN'.polyBounded_length
  have hInv : PolyBounded (fun a : A => (en a).length)
      (fun a => ⌈(1 / (deficitScore Cst.dp).eps (input a).1.1 : ℚ)⌉₊) := by
    refine (((PolyBounded.const (8 * (T.Cp + 1))).mul hNbound).add
      (PolyBounded.const 4)).mono fun a => ?_
    have hv : ValidIn T a.val.val.1.1 a.val.val.1.2.2.length :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp a.property).1
    change ⌈(1 / (deficitScore Cst.dp).eps (preW T C solve (w a.val)).1.1 : ℚ)⌉₊ ≤ _
    rw [show w a.val = _ from norm_read a.property]
    apply samplerInv_le T _ _ hv
  have hCore := nativeCore_polyTime T hC hSolve S coinsS K F hle hS hc hRead hInv
  refine (guarded_polyTime (f := fun a : I => nativeCore T C solve S coinsS (w a))
    (encB := encOut) [] (gate_input_polyTime T coinsN) hCore).of_enc_eq fun z => ?_
  exact congrArg encOut (nativeCore_eq T ht C solve S coinsS hEnough z)

/-- One uniform machine with a polynomial fair-coin schedule, for the same
concrete algorithm used in privacy and utility. -/
theorem runsWithin_concrete
    (T : Tune) (ht : T.c ≤ 1 / 12) {C : ℕ} (hC : 1 ≤ C) {solve : Input → Output}
    (hSolve : ComputableInTimeAndSpace solve encInput encOutput (timeBound C)
      (fun x => timeBound C x + (encInput x).length))
    (S : SampleArg × List Bool → List ℚ) (coinsS : SampleArg → ℕ) (K F : ℕ)
    (hle : ∀ x, coinsS x ≤ samplerBudget K F x)
    (hS : ComputableInTimeAndSpace (fun a : HKMNScore.CoinIn coinsS => S a.val)
      ((Function.Embedding.subtype _).trans (Encoding.encPair (encSIn encSP encRec) Encoding.encBits))
      (Encoding.encList Encoding.encRat)
      (fun a => samplerBudget K F a.val.1) (fun a => samplerBudget K F a.val.1))
    (hc : ComputableInTimeAndSpace coinsS (encSIn encSP encRec) Encoding.encNat
      (samplerBudget K F) (samplerBudget K F)) :
    ∃ (coinsN : ℕ → ℕ) (K' D : ℕ), (parts T solve S coinsS).CoinsEnough coinsN ∧
      RunsWithin (alg (parts T solve S coinsS)) coinsN K' D := by
  obtain ⟨kc, ec, _, _, hEnough⟩ := coinsEnough_poly_of_valid T solve S coinsS K F hle ht
  have hRun := concrete_run_polyTime T ht hC hSolve S coinsS K F hle hS hc hEnough
  obtain ⟨K', D, h⟩ := runsWithin_of_polyTime hRun (kc := kc) (ec := ec) (fun _ => le_rfl)
  exact ⟨_, K', D, hEnough, h⟩

end SparseMean.TM
