module

public import ListDecoding.ProjectionLift
public import ListDecoding.SubsampleCertificates
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Projecting the certified inliers

The transpose of the rational frame contracts Euclidean norm. Substitution of
the corresponding linear directions preserves the inlier SoS certificate.
-/

@[expose] public section

open Finset Matrix MvPolynomial
open scoped RealInnerProductSpace

namespace ListDecoding

theorem frameMul_transpose_inner {d q : ℕ} (U : Matrix (Fin d) (Fin q) ℝ) (x : Vec d) (y : Vec q) :
    ⟪y, frameMul Uᵀ x⟫ = ⟪x, frameMul U y⟫ := by
  have h := Matrix.dotProduct_transpose_mulVec U (fun i => y i) (fun i => x i)
  simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, frameMul, dotProduct, mul_comm] using h

theorem frameMul_transpose_norm_le {d q : ℕ} (U : Matrix (Fin d) (Fin q) ℝ)
    (hU : Uᵀ * U = 1) (x : Vec d) : ‖frameMul Uᵀ x‖ ≤ ‖x‖ := by
  let y := frameMul Uᵀ x
  have h := real_inner_le_norm x (frameMul U y)
  rw [← frameMul_transpose_inner U x y, show frameMul Uᵀ x = y from rfl,
    real_inner_self_eq_norm_sq, frameMul_norm U hU] at h
  by_cases hz : ‖y‖ = 0
  · change ‖y‖ ≤ ‖x‖
    simp [hz]
  · have hy : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    apply (mul_le_mul_iff_left₀ hy).mp
    simpa [pow_two] using h

/-- Substitute the rows of the frame as linear polynomials in the new direction. -/
noncomputable def frameSubstitution {d q : ℕ} (U : Matrix (Fin d) (Fin q) ℝ) :
    Poly d →ₐ[ℝ] Poly q :=
  aeval fun i => ∑ j, C (U i j) * X j

private theorem eval_frameSubstitution {d q : ℕ} (U : Matrix (Fin d) (Fin q) ℝ)
    (v : Fin q → ℝ) (p : Poly d) :
    eval v (frameSubstitution U p) = eval (U *ᵥ v) p := by
  let ev : Poly q →ₐ[ℝ] ℝ := aeval v
  have he : ev.comp (frameSubstitution U) = aeval (U *ᵥ v) := by
    ext i
    simp [ev, frameSubstitution, Matrix.mulVec, dotProduct]
  exact congrArg (fun f : Poly d →ₐ[ℝ] ℝ => f p) he

theorem frameSubstitution_direction {d q : ℕ} (U : Matrix (Fin d) (Fin q) ℝ) (x : Vec d) :
    frameSubstitution U (direction x) = direction (frameMul Uᵀ x) := by
  apply MvPolynomial.funext
  intro v
  rw [eval_frameSubstitution]
  have h := (Matrix.dotProduct_transpose_mulVec U v (fun j => x j)).symm
  simpa [direction, frameMul, dotProduct, mul_comm] using h

theorem frameSubstitution_normPower {d q : ℕ} (U : Matrix (Fin d) (Fin q) ℝ)
    (hU : Uᵀ * U = 1) (t : ℕ) :
    frameSubstitution U (normPower d t) = normPower q t := by
  apply MvPolynomial.funext
  intro v
  rw [eval_frameSubstitution]
  simp only [normPower, map_pow, map_sum, eval_X]
  congr 1
  let x : Vec q := WithLp.toLp 2 v
  have h := congrArg (fun x : ℝ => x ^ 2) (frameMul_norm U hU x)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h
  exact h

/-- Orthogonal projection preserves the exact even moment coefficient of the input. -/
theorem MomentBound.frameProject {n d q t : ℕ} {data : Data n d} {I : Finset (Fin n)}
    {μ : Vec d} {B : ℝ} (h : MomentBound data I μ t B)
    (U : Matrix (Fin d) (Fin q) ℝ) (hU : Uᵀ * U = 1) :
    MomentBound (fun i => frameMul Uᵀ (data i)) I (frameMul Uᵀ μ) t B := by
  apply momentBound_of_isSumSq
  obtain ⟨_, _, hc⟩ := h
  have hs := hc.isSumSq_of_empty.map (frameSubstitution U)
  have ha (a : ℝ) : frameSubstitution U (C a) = C a := by
    exact (frameSubstitution U).commutes a
  simpa only [map_sub, map_mul, ha, frameSubstitution_normPower U hU, empiricalMoment,
    map_sum, map_pow, frameSubstitution_direction, frameMul_sub] using hs

end ListDecoding
