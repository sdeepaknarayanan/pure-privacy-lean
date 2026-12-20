import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace PurePrivacy1694.SBMPartial.Laplace

/-- Density with rate `ρ` and center `t`. -/
noncomputable def density (ρ t x : ℝ) : ℝ :=
  (ρ / 2) * Real.exp (-ρ * |x - t|)

noncomputable def law (ρ t : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (density ρ t x))

private theorem density_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (t x : ℝ) :
    0 ≤ density ρ t x := by
  unfold density
  positivity

private theorem density_left (ρ : ℝ) {t x : ℝ} (h : x ≤ t) :
    density ρ t x = ((ρ / 2) * Real.exp (-ρ * t)) * Real.exp (ρ * x) := by
  unfold density
  rw [abs_of_nonpos (sub_nonpos.mpr h), mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem density_right (ρ : ℝ) {t x : ℝ} (h : t ≤ x) :
    density ρ t x = ((ρ / 2) * Real.exp (ρ * t)) * Real.exp (-ρ * x) := by
  unfold density
  rw [abs_of_nonneg (sub_nonneg.mpr h), mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem lower_mass {ρ : ℝ} (hρ : 0 < ρ) {t a : ℝ} (ha : a ≤ t) :
    law ρ t (Iic a) = ENNReal.ofReal ((1 / 2) * Real.exp (ρ * (a - t))) := by
  have hf := (integrableOn_exp_mul_Iic hρ a).const_mul ((ρ / 2) * Real.exp (-ρ * t))
  have heq : EqOn (density ρ t)
      (fun x => ((ρ / 2) * Real.exp (-ρ * t)) * Real.exp (ρ * x)) (Iic a) :=
    fun _ hx => density_left ρ (le_trans hx ha)
  have hi : IntegrableOn (density ρ t) (Iic a) :=
    (integrableOn_congr_fun heq measurableSet_Iic).mpr hf
  rw [law, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (density_nonneg hρ.le t))]
  congr 1
  calc
    (∫ x in Iic a, density ρ t x) =
        ∫ x in Iic a, ((ρ / 2) * Real.exp (-ρ * t)) * Real.exp (ρ * x) :=
      setIntegral_congr_fun measurableSet_Iic heq
    _ = (1 / 2) * Real.exp (ρ * (a - t)) := by
      rw [integral_const_mul, integral_exp_mul_Iic hρ, mul_div_assoc',
        mul_assoc, ← Real.exp_add, show -ρ * t + ρ * a = ρ * (a - t) by ring]
      field_simp

theorem upper_mass {ρ : ℝ} (hρ : 0 < ρ) {t a : ℝ} (ha : t ≤ a) :
    law ρ t (Ioi a) = ENNReal.ofReal ((1 / 2) * Real.exp (-ρ * (a - t))) := by
  have hnρ : -ρ < 0 := neg_neg_of_pos hρ
  have hf := (integrableOn_exp_mul_Ioi hnρ a).const_mul ((ρ / 2) * Real.exp (ρ * t))
  have heq : EqOn (density ρ t)
      (fun x => ((ρ / 2) * Real.exp (ρ * t)) * Real.exp (-ρ * x)) (Ioi a) :=
    fun _ hx => density_right ρ (ha.trans (le_of_lt hx))
  have hi : IntegrableOn (density ρ t) (Ioi a) :=
    (integrableOn_congr_fun heq measurableSet_Ioi).mpr hf
  rw [law, withDensity_apply _ measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (density_nonneg hρ.le t))]
  congr 1
  calc
    (∫ x in Ioi a, density ρ t x) =
        ∫ x in Ioi a, ((ρ / 2) * Real.exp (ρ * t)) * Real.exp (-ρ * x) :=
      setIntegral_congr_fun measurableSet_Ioi heq
    _ = (1 / 2) * Real.exp (-ρ * (a - t)) := by
      rw [integral_const_mul, integral_exp_mul_Ioi hnρ, neg_div_neg_eq, mul_div_assoc',
        mul_assoc, ← Real.exp_add, show ρ * t + -ρ * a = -ρ * (a - t) by ring]
      field_simp

/-- The positive-rate density normalizes exactly. -/
theorem isProbability (ρ t : ℝ) (hρ : 0 < ρ) : IsProbabilityMeasure (law ρ t) := by
  constructor
  have hadd := measure_add_measure_compl (μ := law ρ t) (s := Iic t) measurableSet_Iic
  rw [compl_Iic, lower_mass hρ (le_refl t), upper_mass hρ (le_refl t),
    sub_self] at hadd
  simp only [mul_zero, Real.exp_zero, mul_one] at hadd
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] at hadd
  norm_num at hadd
  exact hadd.symm

theorem cdf {ρ : ℝ} (hρ : 0 < ρ) (t a : ℝ) :
    (law ρ t).real (Iic a) =
      if a ≤ t then (1 / 2) * Real.exp (ρ * (a - t))
      else 1 - (1 / 2) * Real.exp (-ρ * (a - t)) := by
  have := isProbability ρ t hρ
  by_cases ha : a ≤ t
  · rw [if_pos ha, measureReal_def, lower_mass hρ ha, ENNReal.toReal_ofReal (by positivity)]
  · rw [if_neg ha]
    have hreal : (law ρ t).real (Ioi a) = (1 / 2) * Real.exp (-ρ * (a - t)) := by
      rw [measureReal_def, upper_mass hρ (not_le.mp ha).le, ENNReal.toReal_ofReal (by positivity)]
    rw [← hreal, ← compl_Iic]
    have h := measureReal_add_measureReal_compl (μ := law ρ t) (s := Iic a) measurableSet_Iic
    simpa using eq_sub_of_add_eq h

/-- The exact event comparison underlying the Laplace mechanism. -/
theorem private_event {ρ : ℝ} (hρ : 0 < ρ) (t t' : ℝ) (E : Set ℝ) (hE : MeasurableSet E) :
    (law ρ t).real E ≤ Real.exp (ρ * |t - t'|) * (law ρ t').real E := by
  have := isProbability ρ t hρ
  have := isProbability ρ t' hρ
  have hbound (x : ℝ) : density ρ t x ≤ Real.exp (ρ * |t - t'|) * density ρ t' x := by
    have htri : |x - t'| ≤ |x - t| + |t - t'| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (x - t) (t - t')
    unfold density
    rw [mul_left_comm (Real.exp (ρ * |t - t'|)), ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left htri hρ.le
    linarith only [this]
  have hle : law ρ t E ≤ ENNReal.ofReal (Real.exp (ρ * |t - t'|)) * law ρ t' E := by
    rw [law, law, withDensity_apply _ hE, withDensity_apply _ hE, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro x
    change ENNReal.ofReal (density ρ t x) ≤ _ * ENNReal.ofReal (density ρ t' x)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (hbound x)
  have hfin : ENNReal.ofReal (Real.exp (ρ * |t - t'|)) * law ρ t' E ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    using ENNReal.toReal_mono hfin hle


/-- The two-sided deviation estimate used for the released statistics. -/
theorem tail_le {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    (law ρ t).real {x | u < |x - t|} ≤ Real.exp (-ρ * u) := by
  have := isProbability ρ t hρ
  have hlo : (law ρ t).real (Iic (t - u)) = (1 / 2) * Real.exp (-ρ * u) := by
    rw [measureReal_def, lower_mass hρ (by linarith), ENNReal.toReal_ofReal (by positivity)]
    congr 2
    ring
  have hhi : (law ρ t).real (Ioi (t + u)) = (1 / 2) * Real.exp (-ρ * u) := by
    rw [measureReal_def, upper_mass hρ (by linarith), ENNReal.toReal_ofReal (by positivity)]
    congr 2
    ring
  have hsub : {x : ℝ | u < |x - t|} ⊆ Iic (t - u) ∪ Ioi (t + u) := by
    intro x hx
    change u < |x - t| at hx
    by_cases hx0 : 0 ≤ x - t
    · right
      change t + u < x
      rw [abs_of_nonneg hx0] at hx
      linarith
    · left
      change x ≤ t - u
      rw [abs_of_neg (not_le.mp hx0)] at hx
      linarith
  exact (measureReal_mono hsub).trans
    ((measureReal_union_le _ _).trans_eq (by rw [hlo, hhi]; ring))

end PurePrivacy1694.SBMPartial.Laplace
