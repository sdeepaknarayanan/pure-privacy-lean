import Solutions.KSRIPOperator

set_option autoImplicit false

/-!
PSD sketch localization from a common direction, as used in Section 8.2.2.
Rank-two RIP is applied only to differences of rank-one projectors; the
extension to a high-rank PSD matrix is proved by spectral convex decomposition.
The squared bound below is slightly sharper than the paper's nuclear-norm
route, and in particular supplies the norm estimate needed by that route.
-/

open scoped BigOperators Matrix RealInnerProductSpace

namespace KS1694RIP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem projector_difference_norm_sq (u w : EuclideanSpace ℝ ι)
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    ‖flat (projector u - projector w)‖ ^ 2 = 2 * (1 - ⟪u,w⟫ ^ 2) := by
  rw [flat_sub, norm_sub_sq_real, flat_projector_norm u hu,
    flat_projector_norm w hw, flat_projector_inner]
  ring

theorem projector_difference_sketch_sq
    (A : EuclideanSpace ℝ (ι × ι) →ₗ[ℝ] F) (δ : ℝ) (hRIP : RankTwoRIP A δ)
    (u w : EuclideanSpace ℝ ι) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    ‖A (flat (projector u - projector w))‖ ^ 2 ≤
      2 * (1 + δ) * (1 - ⟪u,w⟫ ^ 2) := by
  have hr := hRIP (projector u - projector w)
    ((projector_hermitian u).sub (projector_hermitian w))
    (by simpa [sub_eq_add_neg] using projector_add_smul_rank u w (-1))
  rw [projector_difference_norm_sq u w hu hw] at hr
  have hh := (abs_le.mp hr).2
  nlinarith

/-- Weighted Cauchy-Schwarz, with actual nonnegative weights summing to one. -/
theorem weighted_sum_sq_le {κ : Type*} [Fintype κ] (p x : κ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    (∑ i, p i * x i) ^ 2 ≤ ∑ i, p i * x i ^ 2 := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (f := p) (g := fun i => p i * x i ^ 2) (r := fun i => p i * x i)
    (fun i _ => hp i) (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
    (fun i _ => by nlinarith)
  simpa [hsum] using h

/-- A high-rank PSD trace-one matrix with quadratic alignment `q` has sketch
squared-distance at most `2(1+δ)(1-q)` from the aligned unit projector. -/
theorem psd_sketch_localization_sq
    (A : EuclideanSpace ℝ (ι × ι) →ₗ[ℝ] F) (δ : ℝ) (hRIP : RankTwoRIP A δ)
    (X : Matrix ι ι ℝ) (hX : X.PosSemidef) (htrace : X.trace = 1)
    (w : EuclideanSpace ℝ ι) (hw : ‖w‖ = 1) :
    ‖A (flat (X - projector w))‖ ^ 2 ≤
      2 * (1 + δ) * (1 - ⟪w, X.toEuclideanLin w⟫) := by
  let ev := hX.isHermitian.eigenvalues
  let b := hX.isHermitian.eigenvectorBasis
  let s := fun i => ‖A (flat (projector (b i) - projector w))‖
  have hsum : ∑ i, ev i = 1 := hX.isHermitian.trace_eq_sum_eigenvalues.symm.trans htrace
  have hdecomp : X - projector w = ∑ i, ev i • (projector (b i) - projector w) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
    rw [← spectral_decomposition X hX.isHermitian]
  have hnorm : ‖A (flat (X - projector w))‖ ≤ ∑ i, ev i * s i := by
    rw [hdecomp, flat_sum, map_sum]
    calc
      _ ≤ ∑ i, ‖A (flat (ev i • (projector (b i) - projector w)))‖ := norm_sum_le _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [flat_smul, map_smul, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (hX.eigenvalues_nonneg i)]
  have hnonneg : 0 ≤ ∑ i, ev i * s i :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hX.eigenvalues_nonneg i) (norm_nonneg _))
  calc
    _ ≤ (∑ i, ev i * s i) ^ 2 := (sq_le_sq₀ (norm_nonneg _) hnonneg).mpr hnorm
    _ ≤ ∑ i, ev i * s i ^ 2 := weighted_sum_sq_le ev s hX.eigenvalues_nonneg hsum
    _ ≤ ∑ i, ev i * (2 * (1 + δ) * (1 - ⟪b i,w⟫ ^ 2)) := by
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
        (projector_difference_sketch_sq A δ hRIP (b i) w (b.orthonormal.1 i) hw)
        (hX.eigenvalues_nonneg i))
    _ = _ := by
      rw [SBM1694Spectral.rayleigh_eq_sum_eigenvalues hX.isHermitian]
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      rw [show (∑ i, ev i * (2 * (1 + δ))) = 2 * (1 + δ) by
        rw [← Finset.sum_mul, hsum, one_mul]]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [ev,b]
      ring

end KS1694RIP
