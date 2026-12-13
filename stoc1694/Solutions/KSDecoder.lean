import Solutions.SBMSpectral
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false

/-!
# Robust spectral decoding for weak SBM recovery

This is the Rayleigh-quotient comparison on printed p.65 of submission 1694.
It proves that the actual leading eigenvector of the decoded sketch retains
planted correlation when the decoded operator is close to the signal projector.
The RIP/sketch argument establishing this operator error is a separate input;
no executable eigensolver or bit-time guarantee is asserted here.
-/

open scoped RealInnerProductSpace BigOperators

namespace KS1694Decoder

section Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem quadratic_error_le (B : E →L[ℝ] E) (w x : E) (hx : ‖x‖ = 1) :
    |⟪x, B x⟫ - ⟪w, x⟫ ^ 2| ≤ ‖B - InnerProductSpace.rankOne ℝ w w‖ := by
  have heq : ⟪x, B x⟫ - ⟪w, x⟫ ^ 2 =
      ⟪x, (B - InnerProductSpace.rankOne ℝ w w) x⟫ := by
    simp [InnerProductSpace.rankOne_apply,
      inner_sub_right, real_inner_smul_right, real_inner_comm x w, pow_two]
  rw [heq]
  calc
    _ ≤ ‖x‖ * ‖(B - InnerProductSpace.rankOne ℝ w w) x‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖B - InnerProductSpace.rankOne ℝ w w‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = _ := by rw [hx]; ring

/-- Comparing Rayleigh quotients gives squared alignment without a gap hypothesis. -/
theorem alignment_sq_of_rankOne_error (B : E →L[ℝ] E) (u w : E) (η : ℝ)
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hdom : ⟪w, B w⟫ ≤ ⟪u, B u⟫)
    (herror : ‖B - InnerProductSpace.rankOne ℝ w w‖ ≤ η) :
    1 - 2 * η ≤ ⟪u, w⟫ ^ 2 := by
  have hwerr := (quadratic_error_le B w w hw).trans herror
  have huerr := (quadratic_error_le B w u hu).trans herror
  have hww : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw]; norm_num
  rw [hww] at hwerr
  rw [← real_inner_comm w u] at huerr
  have hl := (abs_le.mp hwerr).1
  have hr := (abs_le.mp huerr).2
  nlinarith

/-- Global orientation avoids imposing an arbitrary sign convention on eigenvectors. -/
theorem exists_oriented_distance_sq_le (u w : E) (η : ℝ)
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (halign : 1 - 2 * η ≤ ⟪u, w⟫ ^ 2) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ‖u - σ • w‖ ^ 2 ≤ 4 * η := by
  have habs : |⟪u, w⟫| ≤ 1 := by simpa [hu, hw] using abs_real_inner_le_norm u w
  have hsq : ⟪u, w⟫ ^ 2 ≤ |⟪u, w⟫| := by
    have h := mul_nonneg (abs_nonneg ⟪u, w⟫) (sub_nonneg.mpr habs)
    nlinarith [sq_abs ⟪u, w⟫]
  by_cases hsign : 0 ≤ ⟪u, w⟫
  · refine ⟨1, Or.inl rfl, ?_⟩
    simp only [one_smul, norm_sub_sq_real, hu, hw]
    rw [abs_of_nonneg hsign] at hsq
    nlinarith
  · refine ⟨-1, Or.inr rfl, ?_⟩
    simp only [neg_one_smul, sub_neg_eq_add, norm_add_sq_real, hu, hw]
    rw [abs_of_neg (lt_of_not_ge hsign)] at hsq
    nlinarith

theorem absolute_correlation_loss (u w v : E) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hv : ‖v‖ = 1) :
    |⟪w, v⟫| ≤ |⟪u, v⟫| + ‖u - σ • w‖ := by
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hinner : |⟪σ • w, v⟫| = |⟪w, v⟫| := by
    rw [real_inner_smul_left, abs_mul, hσabs, one_mul]
  have hdecomp : ⟪σ • w, v⟫ = ⟪u, v⟫ - ⟪u - σ • w, v⟫ := by
    rw [inner_sub_left]
    ring
  calc
    |⟪w, v⟫| = |⟪σ • w, v⟫| := hinner.symm
    _ ≤ |⟪u, v⟫| + |⟪u - σ • w, v⟫| := by rw [hdecomp]; exact abs_sub _ _
    _ ≤ |⟪u, v⟫| + ‖u - σ • w‖ := by
      have h := abs_real_inner_le_norm (u - σ • w) v
      rw [hv, mul_one] at h
      linarith

/-- The exact constants used in the paper's weak-recovery decoder. -/
theorem correlation_of_rankOne_error (B : E →L[ℝ] E) (u w v : E) (ρ : ℝ)
    (hρ : 0 < ρ) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hv : ‖v‖ = 1)
    (hdom : ⟪w, B w⟫ ≤ ⟪u, B u⟫)
    (herror : ‖B - InnerProductSpace.rankOne ℝ w w‖ ≤ ρ ^ 2 / 1024)
    (hcorr : ρ / 3 < |⟪w, v⟫|) : ρ / 4 < |⟪u, v⟫| := by
  have halign := alignment_sq_of_rankOne_error B u w (ρ ^ 2 / 1024) hu hw hdom herror
  obtain ⟨σ, hσ, hdist⟩ := exists_oriented_distance_sq_le u w (ρ ^ 2 / 1024) hu hw halign
  have hdist' : ‖u - σ • w‖ ≤ ρ / 16 := by nlinarith [norm_nonneg (u - σ • w)]
  have hloss := absolute_correlation_loss u w v σ hσ hv
  linarith

end Operators

/-- A leading matrix eigenvector maximizes the unit Rayleigh quotient. -/
theorem leading_rayleigh_dominates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (hB : B.IsHermitian) (u w : EuclideanSpace ℝ ι) (μ : ℝ)
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (heig : B.toEuclideanLin u = μ • u)
    (hmax : ∀ i, hB.eigenvalues i ≤ μ) :
    ⟪w, B.toEuclideanLin w⟫ ≤ ⟪u, B.toEuclideanLin u⟫ := by
  have hsum : ∑ i, ⟪hB.eigenvectorBasis i, w⟫ ^ 2 = 1 := by
    rw [hB.eigenvectorBasis.sum_sq_inner_right, hw, one_pow]
  rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
  norm_num only [one_pow, mul_one]
  rw [SBM1694Spectral.rayleigh_eq_sum_eigenvalues hB]
  calc
    _ ≤ ∑ i, μ * ⟪hB.eigenvectorBasis i, w⟫ ^ 2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hmax i) (sq_nonneg _)
    _ = μ := by rw [← Finset.mul_sum, hsum, mul_one]

/-- Submitted p.65: the leading eigenvector of the decoded sketch retains correlation.
The operator-norm error is the precise bound established there from RIP and residuals. -/
theorem ks_decoder_correlation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (hB : B.IsHermitian) (u w v : EuclideanSpace ℝ ι) (μ ρ : ℝ)
    (hρ : 0 < ρ) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hv : ‖v‖ = 1)
    (heig : B.toEuclideanLin u = μ • u) (hmax : ∀ i, hB.eigenvalues i ≤ μ)
    (herror : ‖B.toEuclideanLin.toContinuousLinearMap -
      InnerProductSpace.rankOne ℝ w w‖ ≤ ρ ^ 2 / 1024)
    (hcorr : ρ / 3 < |⟪w, v⟫|) : ρ / 4 < |⟪u, v⟫| := by
  apply correlation_of_rankOne_error B.toEuclideanLin.toContinuousLinearMap
    u w v ρ hρ hu hw hv _ herror hcorr
  exact leading_rayleigh_dominates B hB u w μ hu hw heig hmax

end KS1694Decoder
