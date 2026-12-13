module

public import ListDecoding.FiniteRecoveryFieldsRuntime

/-! Exact projection composition from the released sketch and numerical recovery. -/

@[expose] public section

open Turing.MultiTapeTM

namespace ListDecoding

def finiteSignBudget (c : FiniteStageParameters) (d : ℕ) : ℕ := c.signsSide ^ 2 * (d * d)

theorem finiteSignBudget_polyTime {A : Type} {encA : A ↪ List Bool}
    {c : A → FiniteStageParameters} {d : A → ℕ}
    (hs : ComputableInPolyTime (fun x => (c x).signsSide) encA encUnary)
    (hd : ComputableInPolyTime d encA encUnary) :
    ComputableInPolyTime (fun x => finiteSignBudget (c x) (d x)) encA encUnary := by
  refine (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_mul' hs hs)
    (ComputableInPolyTime.unary_mul' hd hd)).of_enc_eq fun x => ?_
  simp [finiteSignBudget, pow_two]

theorem finiteProjection_polyTime_of_sketch {ks kc : ℕ} {S C A : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    {Csolve : ℕ} (hC : 1 ≤ Csolve) {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolve : ComputableInTimeAndSpace solve SoS.Solver.encInput SoS.Solver.encOutput
      (SoS.Solver.timeBound Csolve)
      (fun x => SoS.Solver.timeBound Csolve x + (SoS.Solver.encInput x).length))
    {encA : A ↪ List Bool} {c : A → FiniteStageParameters} {d : A → ℕ}
    {X : A → Output} {tape : A → List Bool} {hscore : ∀ x, (c x).score.dimension = (c x).signsSide ^ 2}
    (hd : ComputableInPolyTime d encA encUnary)
    (hSide : ComputableInPolyTime (fun x => (c x).signsSide) encA encUnary)
    (ht : ComputableInPolyTime tape encA encBits)
    (hB : ComputableInPolyTime (fun x => (c x).recoveryBound) encA encRat)
    (hη : ComputableInPolyTime (fun x => (c x).eta) encA encRat)
    (hRank : ComputableInPolyTime (fun x => min (c x).rank (d x)) encA encUnary)
    (hSketch : ComputableInPolyTime (fun x =>
      let signs := (tape x).take (finiteSignBudget (c x) (d x))
      let Z := MaxCut.signZ (c x).signsSide (MaxCut.signsOf ((c x).signsSide ^ 2) (d x) signs)
      List.ofFn (finiteSketchWithMap sample count solve (c x) (d x) (X x)
        ((tape x).drop (finiteSignBudget (c x) (d x))) (hscore x) Z))
      encA (encList encRat)) :
    ComputableInPolyTime (fun x =>
      (finiteProjection sample count solve (c x) (d x) (X x) (tape x) (hscore x)).map projectionColumns)
      encA (encOption encOutput) := by
  have hs := ComputableInPolyTime.bitsTakeWithInput ht (finiteSignBudget_polyTime hSide hd)
  have hp := (hd.prod (hSide.prod (hs.prod (hSketch.prod (hB.prod hη))))).prod hRank
  refine ((runRecoveryFromTape_polyTime hC hsolve).comp hp).of_enc_eq fun x => ?_
  apply congrArg (encOption encOutput)
  let signs := (tape x).take (finiteSignBudget (c x) (d x))
  let Z := MaxCut.signZ (c x).signsSide (MaxCut.signsOf ((c x).signsSide ^ 2) (d x) signs)
  let v := finiteSketchWithMap sample count solve (c x) (d x) (X x)
    ((tape x).drop (finiteSignBudget (c x) (d x))) (hscore x) Z
  change ((finiteRecoverWithMap solve (c x) (d x) (hscore x) Z v).map projectionColumns) =
    runRecoveryFromTape solve (((d x), (c x).signsSide, signs, List.ofFn v, (c x).recoveryBound, (c x).eta),
      min (c x).rank (d x))
  rw [runRecoveryFromTape_min]
  have hEq : (List.ofFn fun i => v (Fin.cast (hscore x).symm i)) = List.ofFn v := by
    apply List.ext_getElem
    · simp [hscore x]
    · intro j hj hj'
      simp only [List.getElem_ofFn]
      rfl
  rw [← hEq]
  exact (runRecoveryFromTape_eq solve (c x) (d x) (hscore x) signs v).symm

end ListDecoding
