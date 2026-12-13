import SparseMean.Statement
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The error function `ψ(x) = x √(log(1/x))`

The two properties stated at the start of Section 10.2 (`sec:sparse-program`): `ψ` is
increasing on `(0, 1/8]`, and `ψ(x)/x = √(log(1/x))` is decreasing.
-/

noncomputable section

namespace SparseMean

theorem one_le_log_eight : 1 ≤ Real.log 8 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have := Real.exp_one_lt_three
  linarith

theorem psi_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ psi x :=
  mul_nonneg hx (Real.sqrt_nonneg _)

theorem log_inv_nonneg {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : 0 ≤ Real.log (1 / x) :=
  Real.log_nonneg (by rw [le_div_iff₀ hx0]; linarith)

theorem one_le_log_inv {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 8) : 1 ≤ Real.log (1 / x) := by
  refine one_le_log_eight.trans (Real.log_le_log (by norm_num) ?_)
  rw [le_div_iff₀ hx0]; linarith

theorem psi_pos {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 8) : 0 < psi x :=
  mul_pos hx0 (Real.sqrt_pos.2 (lt_of_lt_of_le one_pos (one_le_log_inv hx0 hx)))

/-- `ψ` is increasing on `(0, 1/8]`. -/
theorem psi_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1 / 8) : psi x ≤ psi y := by
  have hy0 : 0 < y := lt_of_lt_of_le hx hxy
  have hLy := one_le_log_inv hy0 hy
  have hLx : Real.log (1 / x) = Real.log (1 / y) + Real.log (y / x) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp
  have hlog : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hsq : x ^ 2 * Real.log (1 / x) ≤ y ^ 2 * Real.log (1 / y) := by
    rw [hLx]
    have h1 : x ^ 2 * Real.log (y / x) ≤ x * (y - x) := by
      have := mul_le_mul_of_nonneg_left hlog (sq_nonneg x)
      have e : x ^ 2 * (y / x - 1) = x * (y - x) := by field_simp
      linarith
    have h2 : x * (y - x) ≤ (y ^ 2 - x ^ 2) * Real.log (1 / y) := by
      have hyx : 0 ≤ y ^ 2 - x ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left hLy hyx
      nlinarith
    nlinarith
  have hpx : psi x ^ 2 = x ^ 2 * Real.log (1 / x) := by
    rw [psi, mul_pow, Real.sq_sqrt (log_inv_nonneg hx (by linarith))]
  have hpy : psi y ^ 2 = y ^ 2 * Real.log (1 / y) := by
    rw [psi, mul_pow, Real.sq_sqrt (log_inv_nonneg hy0 (by linarith))]
  exact (pow_le_pow_iff_left₀ (psi_nonneg hx.le) (psi_nonneg hy0.le) two_ne_zero).1
    (by rw [hpx, hpy]; exact hsq)

/-- `ψ(x)/x` is decreasing: for `0 < x ≤ y`, `ψ(y) ≤ (y/x) ψ(x)`. -/
theorem psi_le_ratio {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : psi y ≤ y / x * psi x := by
  have hy0 : 0 < y := lt_of_lt_of_le hx hxy
  have : Real.sqrt (Real.log (1 / y)) ≤ Real.sqrt (Real.log (1 / x)) :=
    Real.sqrt_le_sqrt (Real.log_le_log (by positivity) (one_div_le_one_div_of_le hx hxy))
  rw [psi, psi, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hx.ne']
  exact mul_le_mul_of_nonneg_left this hy0.le

end SparseMean
