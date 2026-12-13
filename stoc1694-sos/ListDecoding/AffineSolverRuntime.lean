module

public import ListDecoding.AffineTest
public import MaxCut.TM.PadSolve
public import MaxCut.TM.ProblemsCert

/-!
# Bit complexity of degree-two affine solver calls

An encoded degree-two problem has a polynomial-size unary pad computed from its own
bit length. The padded machine agrees with the supplied solver on that whole family.
The rational residual check uses the complete encoded size of the moment list.
-/

@[expose] public section

open Turing.MultiTapeTM MaxCut.TM

namespace ListDecoding

/-- A uniformly computed family of degree-two solver inputs admits the existing padded solver
with a polynomial unary pad, and the pad never changes its answer. -/
theorem solveDegreeTwo_polyTime {C : ℕ} (hC : 1 ≤ C)
    {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolver : ComputableInTimeAndSpace solve SoS.Solver.encInput SoS.Solver.encOutput
      (SoS.Solver.timeBound C) (fun x => SoS.Solver.timeBound C x + (SoS.Solver.encInput x).length))
    {A : Type} {encA : A ↪ List Bool} {x : A → SoS.Solver.Input}
    (hx : ComputableInPolyTime x encA SoS.Solver.encInput)
    (hdegree : ∀ a, (x a).1.degree = 2) :
    ComputableInPolyTime (fun a => solve (x a)) encA SoS.Solver.encOutput := by
  let size (a : A) := (SoS.Solver.encInput (x a)).length + 2
  let pad (a : A) := size a ^ (C * (2 + 1) + C)
  have hsize : ComputableInPolyTime size encA encUnary :=
    ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.encoding_length SoS.Solver.encInput).comp hx)
      (ComputableInPolyTime.const 2)
  have hpad : ComputableInPolyTime pad encA encUnary :=
    (ComputableInPolyTime.unary_pow _).comp hsize
  refine ((padSolve_polyTime hC hsolver).comp (hpad.prod hx)).of_enc_eq fun a => ?_
  have hle : SoS.Solver.timeBound C (x a) ≤ pad a := by
    unfold SoS.Solver.timeBound
    rw [hdegree]
    dsimp only [pad]
    rw [pow_add]
    apply Nat.mul_le_mul
    · apply Nat.pow_le_pow_left
      dsimp only [size]
      rw [MaxCut.TM.encInput_eq, length_encPair]
      omega
    · apply Nat.pow_le_pow_left
      dsimp only [size]
      rw [MaxCut.TM.encInput_eq, length_encPair]
      change (encPair encRat encRat (x a).2).length + 2 ≤ _
      omega
  simp [padSolve, hle]

private theorem rawBallBound_asList (n : ℕ) (B : ℚ) :
    SolverLift.rawBallBound n B =
      (zerosL n, B) :: (List.range n).map fun i => (expSqL n i, -1) := by
  unfold SolverLift.rawBallBound MaxCut.rawTerm
  rw [ofFn_zeros, ← map_finRange]
  congr 2
  funext i
  rw [ofFn_expSq]

/-- Assemble the exact solver input including its ball constraint and squared tolerances. -/
theorem liftSolverInput_polyTime :
    ComputableInPolyTime
      (fun p : ℕ × (ℚ × (List SoS.Solver.RawPoly × ℚ)) =>
        ((SolverLift.problem p.1 p.2.1 p.2.2.1, p.2.2.2 ^ 2, p.2.2.2 ^ 2) : SoS.Solver.Input))
      (encPair encUnary (encPair encRat (encPair (encList encRP) encRat))) SoS.Solver.encInput := by
  rw [MaxCut.TM.encInput_eq']
  simp only [SolverLift.problem, rawBallBound_asList]
  unfold zerosL expSqL
  polytime

/-- Read one raw polynomial from the solver's complete rational moment list. -/
theorem evalRawMoments_polyTime :
    ComputableInPolyTime
      (fun p : ℕ × (SoS.Solver.RawPoly × SoS.Solver.RawPoly) =>
        SolverLift.evalRawMoments p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encRP encRP)) encRat := by
  have hcoeff (n : ℕ) (out : SoS.Solver.RawPoly) (e : List ℕ) :
      MaxCut.coeffQ n out (fun i => e.getD i 0) = coeffQL n out e :=
    coeffQ_eq out (fun i => e.getD i 0) e (fun _ => rfl)
  simp only [SolverLift.evalRawMoments, hcoeff]
  polytime

/-- Check every residual using exact rational evaluation, without rerunning the solver. -/
theorem checkResiduals_polyTime :
    ComputableInPolyTime
      (fun p : ℕ × (ℚ × (List SoS.Solver.RawPoly × SoS.Solver.RawPoly)) =>
        SolverLift.checkResiduals p.1 p.2.2.1 p.2.1 p.2.2.2)
      (encPair encUnary (encPair encRat (encPair (encList encRP) encRP))) encBool := by
  simp only [SolverLift.checkResiduals, abs_le]
  apply ComputableInPolyTime.allWithInput
  · fun_prop
  · have heval := evalRawMoments_polyTime.comp
      (g := fun (p : (ℕ × (ℚ × (List SoS.Solver.RawPoly × SoS.Solver.RawPoly))) × SoS.Solver.RawPoly) =>
        (p.1.1, p.1.2.2.2, p.2))
      (encIn := encPair (encPair encUnary (encPair encRat (encPair (encList encRP) encRP))) encRP)
      (by fun_prop)
    exact ComputableInPolyTime.decide_and
      (ComputableInPolyTime.rat_le' (ComputableInPolyTime.rat_neg.comp (by fun_prop)) heval)
      (ComputableInPolyTime.rat_le' heval (by fun_prop))

/-- The exact lifted feasibility test is polynomial in its unary dimension and encoded rows. -/
theorem testLifted_polyTime {C : ℕ} (hC : 1 ≤ C)
    {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolver : ComputableInTimeAndSpace solve SoS.Solver.encInput SoS.Solver.encOutput
      (SoS.Solver.timeBound C) (fun x => SoS.Solver.timeBound C x + (SoS.Solver.encInput x).length)) :
    ComputableInPolyTime
      (fun p : ℕ × (ℚ × (List SoS.Solver.RawPoly × ℚ)) =>
        SolverLift.testLifted solve p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary (encPair encRat (encPair (encList encRP) encRat)))
      (encOption encRP) := by
  let enc := encPair encUnary (encPair encRat (encPair (encList encRP) encRat))
  have hsolve := solveDegreeTwo_polyTime hC hsolver liftSolverInput_polyTime (fun _ => rfl)
  rw [MaxCut.TM.encOutput_eq'] at hsolve
  refine (hsolve.optionElimWithInput (encC := encOption encRP)
    (body := fun p out => if SolverLift.checkResiduals p.1 p.2.2.1 p.2.2.2 out
      then some out else none)
    (ComputableInPolyTime.const none) ?_).of_enc_eq ?_
  · have hcheck := checkResiduals_polyTime.comp
      (g := fun (p : (ℕ × (ℚ × (List SoS.Solver.RawPoly × ℚ))) × SoS.Solver.RawPoly) =>
        (p.1.1, p.1.2.2.2, p.1.2.2.1, p.2))
      (encIn := encPair enc encRP) (by dsimp [enc]; fun_prop)
    exact ComputableInPolyTime.ite hcheck
      ((ComputableInPolyTime.optionSome encRP).comp (ComputableInPolyTime.snd enc encRP))
      (ComputableInPolyTime.const none)
  · intro p
    unfold SolverLift.testLifted
    cases solve (SolverLift.problem p.1 p.2.1 p.2.2.1, p.2.2.2 ^ 2, p.2.2.2 ^ 2) <;> rfl

end ListDecoding
