import Mathlib

set_option autoImplicit false

namespace PurePrivacy1694

/-- Weight used for the privacy extension in paper #1694. -/
noncomputable def weight (R s t : ℝ) : ℝ :=
  (Real.exp (s * t) - 1) / (Real.exp (s * t) + R - 1)

/-- Scalar event mass of the mixture with weight `weight R s t`. -/
noncomputable def mix (R s t u p : ℝ) : ℝ :=
  (1 - weight R s t) * u + weight R s t * p

@[simp] theorem weight_zero (R s : ℝ) : weight R s 0 = 0 := by
  simp [weight]

@[simp] theorem mix_zero (R s u p : ℝ) : mix R s 0 u p = u := by
  simp [mix]

theorem weight_denominator_pos (R s t : ℝ) (hR : 1 ≤ R) :
    0 < Real.exp (s * t) + R - 1 := by
  have hexp := Real.exp_pos (s * t)
  linarith

theorem weight_nonneg (R s t : ℝ) (hR : 1 ≤ R)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ weight R s t := by
  apply div_nonneg
  · have h := Real.one_le_exp (mul_nonneg hs ht)
    linarith
  · exact le_of_lt (weight_denominator_pos R s t hR)

theorem weight_le_one (R s t : ℝ) (hR : 1 ≤ R) :
    weight R s t ≤ 1 := by
  unfold weight
  apply (div_le_one (weight_denominator_pos R s t hR)).2
  linarith

theorem mix_nonneg (R s t u p : ℝ) (hR : 1 ≤ R)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (hp : 0 ≤ p) :
    0 ≤ mix R s t u p := by
  exact add_nonneg
    (mul_nonneg (sub_nonneg.mpr (weight_le_one R s t hR)) hu)
    (mul_nonneg (weight_nonneg R s t hR hs ht) hp)

theorem mix_eq_quotient (R s t u p : ℝ) (hR : 1 ≤ R) :
    mix R s t u p =
      (R * u - p + Real.exp (s * t) * p) /
        (R - 1 + Real.exp (s * t)) := by
  unfold mix weight
  have hden := ne_of_gt (weight_denominator_pos R s t hR)
  have hden' : R - 1 + Real.exp (s * t) ≠ 0 := by
    have heq : R - 1 + Real.exp (s * t) = Real.exp (s * t) + R - 1 := by ring
    rw [heq]
    exact hden
  field_simp
  <;> ring

/-- A symmetric fractional-linear comparison with positive denominators. -/
theorem fractionalLinear_comparison
    (A B p x y e : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hp : 0 ≤ p)
    (hx : 0 < x) (hy : 0 < y) (he : 1 ≤ e)
    (hxy : x ≤ e * y) (hyx : y ≤ e * x) :
    (A + x * p) / (B + x) ≤ e * ((A + y * p) / (B + y)) := by
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (add_pos_of_nonneg_of_pos hB hx)
    (add_pos_of_nonneg_of_pos hB hy)).2
  have h1 : 0 ≤ A * B * (e - 1) :=
    mul_nonneg (mul_nonneg hA hB) (sub_nonneg.mpr he)
  have h2 : 0 ≤ A * (e * x - y) :=
    mul_nonneg hA (sub_nonneg.mpr hyx)
  have h3 : 0 ≤ B * p * (e * y - x) :=
    mul_nonneg (mul_nonneg hB hp) (sub_nonneg.mpr hxy)
  have h4 : 0 ≤ p * x * y * (e - 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg hp hx.le) hy.le) (sub_nonneg.mpr he)
  calc
    (A + x * p) * (B + y) ≤
        (A + x * p) * (B + y) +
          (A * B * (e - 1) + A * (e * x - y) +
            B * p * (e * y - x) + p * x * y * (e - 1)) := by
      linarith
    _ = (e * (A + y * p)) * (B + x) := by ring

/-- Scalar weight-change inequality underlying Lemma 5.1.

The comparison itself holds for arbitrary real times and nonnegative `s`.
Nonnegative times ensure additionally that `weight` is a probability weight.
No division by `u`, `p`, or either mixture mass occurs.
-/
theorem mix_change_le
    (R s t t' u p : ℝ)
    (hR : 1 ≤ R) (hs : 0 ≤ s)
    (hp : 0 ≤ p) (hpu : p ≤ R * u) :
    mix R s t u p ≤
      Real.exp (s * |t - t'|) * mix R s t' u p := by
  rw [mix_eq_quotient R s t u p hR,
    mix_eq_quotient R s t' u p hR]
  apply fractionalLinear_comparison
  · exact sub_nonneg.mpr hpu
  · linarith
  · exact hp
  · exact Real.exp_pos _
  · exact Real.exp_pos _
  · exact Real.one_le_exp (mul_nonneg hs (abs_nonneg _))
  · rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (le_abs_self (t - t')) hs
    nlinarith
  · rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (neg_le_abs (t - t')) hs
    nlinarith

end PurePrivacy1694
