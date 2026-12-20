import SparseMean.TM.HKMNLow
import SumOfSquaresSolver.Main

/-!
# The hypotheses of `HKMNPure` for the deficit score

**`deficit_hyp`**: for every solver function `solve` that is computed by a multitape Turing machine
within sos-lean's bound `timeBound C` (time) and `timeBound C x + |x|` (space), and answers every
valid problem correctly (`SolverCorrect solve`), there are `K, E` with

  `(deficitScore Cst.dp).Hyp encSP encRec K E`.

These are exactly the two conjuncts of sos-lean's `SolverExistsQuadratic`, so
**`deficit_hyp_exists`** holds outright, from `SoS.Solver.exists_solver_quadratic`. (`Hyp` itself
does not mention the solver: its evaluator and low-ball function are existential, and are
`Ev Cst.dp solve`, `Lo Cst.dp solve`.)

The proof is `HypMath.hyp` applied to `hypMath_deficit` (the mathematics,
`TM/HKMNInstance.lean`) and the seven time bounds `comp_dim`, `comp_bound`, `comp_eps`,
`comp_rIn`, `comp_rOut` (`TM/HKMNParams.lean`), `comp_Ev` (`TM/HKMNEval.lean`) and `comp_Lo`
(`TM/HKMNLow.lean`), with one `K` and one `E` for all of them. The solver constant `C` is
replaced by `C + 1 ≥ 1`, as `padSolve_polyTime` requires.
-/

open Turing.MultiTapeTM SoS.Solver SparseMean.Assembly SparseMean.Bit

namespace SparseMean.TM

theorem timeBound_le_succ (C : ℕ) (x : Input) : timeBound C x ≤ timeBound (C + 1) x := by
  unfold timeBound
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega)))
    (Nat.pow_le_pow_right (by omega) (by omega))

theorem bound_mono {K₀ E₀ K E x y : ℕ} (hK : K₀ ≤ K) (hE : E₀ ≤ E) (hxy : x ≤ y) :
    K₀ * (x + 1) ^ E₀ ≤ K * (y + 1) ^ E :=
  Nat.mul_le_mul hK ((Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) hE))

/-- **The deficit score satisfies the hypotheses of `HKMNPure`**, for every correct solver
computed within sos-lean's time bound. -/
theorem deficit_hyp {C : ℕ} {solve : Input → Output}
    (hs : ComputableInTimeAndSpace solve encInput encOutput (timeBound C)
      (fun x ↦ timeBound C x + (encInput x).length))
    (hsolve : SolverCorrect solve) :
    ∃ K E : ℕ, (deficitScore Cst.dp).Hyp encSP encRec K E := by
  have hs' : ComputableInTimeAndSpace solve encInput encOutput (timeBound (C + 1))
      (fun x ↦ timeBound (C + 1) x + (encInput x).length) :=
    hs.mono (fun x => timeBound_le_succ C x)
      (fun x => by have := timeBound_le_succ C x; omega)
  have hC : 1 ≤ C + 1 := by omega
  obtain ⟨K₁, E₁, h₁⟩ := comp_dim
  obtain ⟨K₂, E₂, h₂⟩ := comp_bound
  obtain ⟨K₃, E₃, h₃⟩ := comp_eps
  obtain ⟨K₄, E₄, h₄⟩ := comp_rIn
  obtain ⟨K₅, E₅, h₅⟩ := comp_rOut
  obtain ⟨K₆, E₆, h₆⟩ := comp_Ev hC hs'
  obtain ⟨K₇, E₇, h₇⟩ := comp_Lo hC hs'
  set K := K₁ + K₂ + K₃ + K₄ + K₅ + K₆ + K₇
  set E := E₁ + E₂ + E₃ + E₄ + E₅ + E₆ + E₇
  refine ⟨K, E, HypMath.hyp (hypMath_deficit Cst.dp hsolve) encSP encRec ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact h₁.mono (fun _ => bound_mono (by omega) (by omega) le_rfl)
      (fun _ => bound_mono (by omega) (by omega) le_rfl)
  · exact h₂.mono (fun _ => bound_mono (by omega) (by omega) le_rfl)
      (fun _ => bound_mono (by omega) (by omega) le_rfl)
  · exact h₃.mono (fun _ => bound_mono (by omega) (by omega) le_rfl)
      (fun _ => bound_mono (by omega) (by omega) le_rfl)
  · exact h₄.mono (fun _ => bound_mono (by omega) (by omega) le_rfl)
      (fun _ => bound_mono (by omega) (by omega) le_rfl)
  · exact h₅.mono (fun _ => bound_mono (by omega) (by omega) le_rfl)
      (fun _ => bound_mono (by omega) (by omega) le_rfl)
  · exact h₆.mono (fun _ => bound_mono (by omega) (by omega) le_rfl)
      (fun _ => bound_mono (by omega) (by omega) le_rfl)
  · exact h₇.mono (fun _ => bound_mono (by omega) (by omega) le_rfl)
      (fun _ => bound_mono (by omega) (by omega) le_rfl)

/-- **The deficit score satisfies the hypotheses of `HKMNPure`**, with sos-lean's solver
(`SoS.Solver.exists_solver_quadratic`). -/
theorem deficit_hyp_exists : ∃ K E : ℕ, (deficitScore Cst.dp).Hyp encSP encRec K E := by
  obtain ⟨C, solve, hcomp, hcorrect⟩ := exists_solver_quadratic
  exact deficit_hyp hcomp hcorrect

end SparseMean.TM
