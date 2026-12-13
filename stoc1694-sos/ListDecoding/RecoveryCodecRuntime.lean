module

public import ListDecoding.Recovery
public import ListDecoding.AffineSolverRuntime
public import SumOfSquaresSolver.Algorithm.RawPoly

/-! The exact degree-four recovery program and readout on encoded rational lists. -/

@[expose] public section

namespace ListDecoding.Recovery

open Turing.MultiTapeTM MaxCut.TM
open SoS.Solver

set_option maxHeartbeats 1600000

/-- Ambient dimension, measurement rows, target coordinates, and three rational scales. -/
abbrev RecoveryListInput := ℕ × (List (List (List ℚ)) × (List ℚ × (ℚ × (ℚ × ℚ))))

abbrev encRecoveryListInput : RecoveryListInput ↪ List Bool :=
  encPair encUnary (encPair (encList (encList (encList encRat)))
    (encPair (encList encRat) (encPair encRat (encPair encRat encRat))))

/-- The packed input to the exact solver, in the same row and coordinate order. -/
def packRecoveryInput {d k : ℕ} (Z : Fin k → Matrix (Fin d) (Fin d) ℚ)
    (v : Fin k → ℚ) (B r δ : ℚ) : RecoveryListInput :=
  (d, List.ofFn (fun l => List.ofFn fun i => List.ofFn (Z l i)), List.ofFn v, B, r, δ)

def rawSketchResidualL (d : ℕ) (Z : List (List ℚ)) (v : ℚ) : RawPoly :=
  ((List.range d).flatMap fun i =>
    (List.range d).flatMap fun j =>
      (List.range d).flatMap fun k =>
        let z := (Z.getD i []).getD j 0
        [ (expPairL (varCount d) (k + d * i) (k + d * j), z),
          (expPairL (varCount d) (d * d + (k + d * i)) (d * d + (k + d * j)), -z)]) ++
    [(zerosL (varCount d), -v)]

private theorem posIndex_val {d : ℕ} (i k : Fin d) :
    (posIndex i k).val = (k : ℕ) + d * (i : ℕ) := by
  simp [posIndex, finProdFinEquiv]

private theorem negIndex_val {d : ℕ} (i k : Fin d) :
    (negIndex i k).val = d * d + ((k : ℕ) + d * (i : ℕ)) := by
  simp [negIndex, finProdFinEquiv, Nat.add_comm]

theorem rawSketchResidual_eq_list {d : ℕ} (Z : Matrix (Fin d) (Fin d) ℚ) (v : ℚ) :
    rawSketchResidual Z v = rawSketchResidualL d (List.ofFn fun i => List.ofFn (Z i)) v := by
  unfold rawSketchResidual rawSketchResidualL MaxCut.rawTerm
  rw [ofFn_zeros, ← flatMap_finRange]
  congr 2
  funext i
  rw [← flatMap_finRange]
  congr 1
  funext j
  rw [← flatMap_finRange]
  congr 1
  funext k
  simp only [ofFn_expPair, posIndex_val, negIndex_val, getD_ofFn_val]

def recoveryQuarticL (d : ℕ) : List ℕ :=
  (List.range (varCount d)).map fun i => if i = d * d + d * d then 4 else 0

def rawSketchConstraintL (d : ℕ) (Z : List (List (List ℚ))) (v : List ℚ) (r : ℚ) : RawPoly :=
  [(zerosL (varCount d), r ^ 2), (recoveryQuarticL d, -1)] ++
    (List.range v.length).flatMap fun l =>
      rawNeg (rawSq (varCount d) (rawSketchResidualL d (Z.getD l []) (v.getD l 0)))

theorem rawSketchConstraint_eq_list {d k : ℕ} (Z : Fin k → Matrix (Fin d) (Fin d) ℚ)
    (v : Fin k → ℚ) (r : ℚ) :
    rawSketchConstraint Z v r = rawSketchConstraintL d
      (List.ofFn fun l => List.ofFn fun i => List.ofFn (Z l i)) (List.ofFn v) r := by
  unfold rawSketchConstraint rawSketchConstraintL MaxCut.rawTerm
  rw [ofFn_zeros, List.length_ofFn, ← flatMap_finRange]
  congr 2
  · unfold recoveryQuarticL
    rw [← MaxCut.TM.ofFn_val]
    congr 2
    apply congrArg List.ofFn
    funext i
    simp [extraIndex, Fin.ext_iff]
  · funext l
    rw [getD_ofFn_val, getD_ofFn_val, rawSketchResidual_eq_list]

def rawObjectiveL (d : ℕ) : RawPoly := (List.range (varCount d)).map fun i => (expSqL (varCount d) i, 1)

theorem rawObjective_eq_list (d : ℕ) : rawObjective d = rawObjectiveL d := by
  unfold rawObjective rawObjectiveL MaxCut.rawTerm
  rw [← map_finRange]
  congr 1
  funext i
  rw [ofFn_expSq]

def rawRecoveryBallL (d : ℕ) (B : ℚ) : RawPoly :=
  (zerosL (varCount d), B) :: (List.range (varCount d)).map fun i => (expSqL (varCount d) i, -1)

theorem rawRecoveryBall_eq_list (d : ℕ) (B : ℚ) :
    SolverLift.rawBallBound (varCount d) B = rawRecoveryBallL d B := by
  unfold SolverLift.rawBallBound rawRecoveryBallL MaxCut.rawTerm
  rw [ofFn_zeros, ← map_finRange]
  congr 2
  funext i
  rw [ofFn_expSq]

/-- The actual unpadded solver input, with tolerances computed from the exact raw rows. -/
def recoverySolverInputL (x : RecoveryListInput) : SoS.Solver.Input :=
  let (d, Z, v, B, r, δ) := x
  let constraint := rawSketchConstraintL d Z v r
  let γ := recoveryTolerance constraint δ
  ((varCount d, 4, ([rawRecoveryBallL d B, constraint], []), (rawObjectiveL d, [])), γ, γ)

theorem recoverySolverInputL_eq {d k : ℕ} (Z : Fin k → Matrix (Fin d) (Fin d) ℚ)
    (v : Fin k → ℚ) (B r δ : ℚ) :
    recoverySolverInputL (packRecoveryInput Z v B r δ) =
      let γ := recoveryTolerance (rawSketchConstraint Z v r) δ
      (recoveryProblem Z v B r, γ, γ) := by
  simp only [recoverySolverInputL, packRecoveryInput, ← rawSketchConstraint_eq_list, ← rawRecoveryBall_eq_list,
    ← rawObjective_eq_list]

@[fun_prop] private theorem varCount_polyTime {α : Type} {input : α ↪ List Bool} {d : α → ℕ}
    (hd : ComputableInPolyTime d input encUnary) :
    ComputableInPolyTime (fun a => varCount (d a)) input encUnary := by
  have hm := ComputableInPolyTime.unary_mul' hd hd
  exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hm hm) (ComputableInPolyTime.const 1)

@[fun_prop] private theorem nestedGetD_polyTime {α : Type} {input : α ↪ List Bool}
    {Z : α → List (List ℚ)} {i j : α → ℕ}
    (hZ : ComputableInPolyTime Z input (encList (encList encRat)))
    (hi : ComputableInPolyTime i input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a => ((Z a).getD (i a) []).getD (j a) 0) input encRat :=
  ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.listGetDWithInput hZ hi []) hj 0

private theorem rawSketchResidualL_polyTime :
    ComputableInPolyTime (fun a : ℕ × (List (List ℚ) × ℚ) => rawSketchResidualL a.1 a.2.1 a.2.2)
      (encPair encUnary (encPair (encList (encList encRat)) encRat)) encRP := by
  unfold rawSketchResidualL
  refine (ComputableInPolyTime.listAppend _).comp (ComputableInPolyTime.prod ?_ ?_)
  · apply ComputableInPolyTime.flatMapWithInput (encA := encUnary) (by fun_prop)
    apply ComputableInPolyTime.flatMapWithInput (encA := encUnary) (by fun_prop)
    apply ComputableInPolyTime.flatMapWithInput (encA := encUnary) (by fun_prop)
    fun_prop
  · polytime

@[fun_prop] private theorem rawSketchResidualL_polyTime' {α : Type} {input : α ↪ List Bool}
    {d : α → ℕ} {Z : α → List (List ℚ)} {v : α → ℚ}
    (hd : ComputableInPolyTime d input encUnary)
    (hZ : ComputableInPolyTime Z input (encList (encList encRat)))
    (hv : ComputableInPolyTime v input encRat) :
    ComputableInPolyTime (fun a => rawSketchResidualL (d a) (Z a) (v a)) input encRP :=
  rawSketchResidualL_polyTime.comp (hd.prod (hZ.prod hv))

@[fun_prop] private theorem rawSq_polyTime' {α : Type} {input : α ↪ List Bool}
    {d : α → ℕ} {p : α → RawPoly}
    (hd : ComputableInPolyTime d input encUnary) (hp : ComputableInPolyTime p input encRP) :
    ComputableInPolyTime (fun a => rawSq (d a) (p a)) input encRP := by
  unfold rawSq
  apply SoS.Solver.Poly.prodRaw' hd
  · exact (ComputableInPolyTime.unary_pow 2).comp
      ((ComputableInPolyTime.length_list (encPair (encList encNat) encRat)).comp hp)
  · change ComputableInPolyTime (fun a => [p a, p a]) input (encList encRP)
    fun_prop

@[fun_prop] private theorem rawNeg_polyTime' {α : Type} {input : α ↪ List Bool} {p : α → RawPoly}
    (h : ComputableInPolyTime p input encRP) : ComputableInPolyTime (fun a => rawNeg (p a)) input encRP := by
  unfold rawNeg encRP
  fun_prop

@[fun_prop] private theorem rawSketchConstraintL_polyTime' {α : Type} {input : α ↪ List Bool}
    {d : α → ℕ} {Z : α → List (List (List ℚ))} {v : α → List ℚ} {r : α → ℚ}
    (hd : ComputableInPolyTime d input encUnary)
    (hZ : ComputableInPolyTime Z input (encList (encList (encList encRat))))
    (hv : ComputableInPolyTime v input (encList encRat))
    (hr : ComputableInPolyTime r input encRat) :
    ComputableInPolyTime (fun a => rawSketchConstraintL (d a) (Z a) (v a) (r a)) input encRP := by
  unfold rawSketchConstraintL recoveryQuarticL
  polytime

@[fun_prop] private theorem recoveryTolerance_polyTime' {α : Type} {input : α ↪ List Bool}
    {p : α → RawPoly} {δ : α → ℚ} (hp : ComputableInPolyTime p input encRP)
    (hδ : ComputableInPolyTime δ input encRat) :
    ComputableInPolyTime (fun a => recoveryTolerance (p a) (δ a)) input encRat := by
  unfold recoveryTolerance coefficientBound
  polytime

/-- Exact construction of the degree-four solver word in polynomial time. -/
theorem recoverySolverInputL_polyTime :
    ComputableInPolyTime recoverySolverInputL encRecoveryListInput SoS.Solver.encInput := by
  rw [encInput_eq']
  unfold recoverySolverInputL encRecoveryListInput encPr rawRecoveryBallL rawObjectiveL encRP
  fun_prop

/-- The existing verified solver is polynomial on any computed fixed-degree-four family. -/
theorem solveDegreeFour_polyTime {C : ℕ} (hC : 1 ≤ C)
    {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolve : ComputableInTimeAndSpace solve SoS.Solver.encInput SoS.Solver.encOutput
      (SoS.Solver.timeBound C) (fun x => SoS.Solver.timeBound C x + (SoS.Solver.encInput x).length))
    {A : Type} {encA : A ↪ List Bool} {x : A → SoS.Solver.Input}
    (hx : ComputableInPolyTime x encA SoS.Solver.encInput) (hdeg : ∀ a, (x a).1.degree = 4) :
    ComputableInPolyTime (fun a => solve (x a)) encA SoS.Solver.encOutput := by
  let size (a : A) := (SoS.Solver.encInput (x a)).length + 2
  let pad (a : A) := size a ^ (C * (4 + 1) + C)
  have hsize : ComputableInPolyTime size encA encUnary :=
    ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.encoding_length SoS.Solver.encInput).comp hx)
      (ComputableInPolyTime.const 2)
  have hpad : ComputableInPolyTime pad encA encUnary :=
    (ComputableInPolyTime.unary_pow _).comp hsize
  refine ((padSolve_polyTime hC hsolve).comp (hpad.prod hx)).of_enc_eq fun a => ?_
  have hle : SoS.Solver.timeBound C (x a) ≤ pad a := by
    unfold SoS.Solver.timeBound
    rw [hdeg]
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

def readRecoveryL (d : ℕ) (out : RawPoly) : List (List ℚ) :=
  (List.range d).map fun i => (List.range d).map fun j =>
    ((List.range d).map fun k => coeffQL (varCount d) out (expPairL (varCount d) (k + d * i) (k + d * j))).sum -
      ((List.range d).map fun k => coeffQL (varCount d) out
        (expPairL (varCount d) (d * d + (k + d * i)) (d * d + (k + d * j)))).sum

theorem readRecovery_eq_list (d : ℕ) (out : RawPoly) :
    (List.ofFn fun i : Fin d => List.ofFn fun j : Fin d => readRecovery d out i j) = readRecoveryL d out := by
  unfold readRecovery readRecoveryL
  rw [← map_finRange, List.ofFn_eq_map]
  congr 1
  funext i
  rw [← map_finRange, List.ofFn_eq_map]
  congr 1
  funext j
  simp only [Matrix.of_apply]
  congr 1 <;> rw [Fin.sum_univ_def, ← map_finRange] <;> apply congrArg List.sum <;>
    apply List.map_congr_left <;> intro k _
  · simp only [← posIndex_val]
    exact coeffQ_eq out _ _ (by intro z; rw [← ofFn_expPair, getD_ofFn_val])
  · simp only [← negIndex_val]
    exact coeffQ_eq out _ _ (by intro z; rw [← ofFn_expPair, getD_ofFn_val])

/-- The exact matrix readout is polynomial in the unary dimension and moment list. -/
theorem readRecoveryL_polyTime :
    ComputableInPolyTime (fun a : ℕ × RawPoly => readRecoveryL a.1 a.2)
      (encPair encUnary encRP) (encList (encList encRat)) := by
  unfold readRecoveryL
  fun_prop

/-- The first stage of numerical recovery, including all rational readout. -/
def runRecoveryMatrixL (solve : SoS.Solver.Input → SoS.Solver.Output) (x : RecoveryListInput) :
    Option (List (List ℚ)) := (solve (recoverySolverInputL x)).map (readRecoveryL x.1)

theorem runRecoveryMatrixL_eq {d k : ℕ} (solve : SoS.Solver.Input → SoS.Solver.Output)
    (Z : Fin k → Matrix (Fin d) (Fin d) ℚ) (v : Fin k → ℚ) (B r δ : ℚ) :
    runRecoveryMatrixL solve (packRecoveryInput Z v B r δ) =
      (runRecoveryWith solve Z v r B δ).map (fun out =>
        List.ofFn fun i : Fin d => List.ofFn fun j : Fin d => readRecovery d out i j) := by
  rw [runRecoveryMatrixL, recoverySolverInputL_eq, runRecoveryWith]
  simp only [packRecoveryInput, readRecovery_eq_list]

theorem runRecoveryMatrixL_polyTime {C : ℕ} (hC : 1 ≤ C)
    {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolve : ComputableInTimeAndSpace solve SoS.Solver.encInput SoS.Solver.encOutput
      (SoS.Solver.timeBound C) (fun x => SoS.Solver.timeBound C x + (SoS.Solver.encInput x).length)) :
    ComputableInPolyTime (runRecoveryMatrixL solve) encRecoveryListInput (encOption (encList (encList encRat))) := by
  have hs := solveDegreeFour_polyTime hC hsolve recoverySolverInputL_polyTime (fun _ => rfl)
  rw [encOutput_eq'] at hs
  refine (hs.optionElimWithInput (encC := encOption (encList (encList encRat)))
    (body := fun a out => some (readRecoveryL a.1 out)) (ComputableInPolyTime.const none) ?_).of_enc_eq ?_
  · have hpair : ComputableInPolyTime (fun p : RecoveryListInput × RawPoly => (p.1.1, p.2))
        (encPair encRecoveryListInput encRP) (encPair encUnary encRP) := by
      unfold encRecoveryListInput
      fun_prop
    exact (ComputableInPolyTime.optionSome _).comp (readRecoveryL_polyTime.comp hpair)
  · intro a
    unfold runRecoveryMatrixL
    cases solve (recoverySolverInputL a) <;> rfl

end ListDecoding.Recovery
