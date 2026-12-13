import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PurePrivacy1694Utility

/-- Mixing weight in the scalar utility estimate for paper 1694, Lemma 5.1. -/
noncomputable def mixingWeight (R s t : ℝ) : ℝ :=
  (Real.exp (s * t) - 1) / (Real.exp (s * t) + R - 1)

theorem denominator_pos {R s t : ℝ} (hR : 1 ≤ R) :
    0 < Real.exp (s * t) + R - 1 := by
  have hexp := Real.exp_pos (s * t)
  linarith

theorem mixingWeight_nonneg {R s t : ℝ} (hR : 1 ≤ R)
    (hs : 0 < s) (ht : 0 ≤ t) : 0 ≤ mixingWeight R s t := by
  apply div_nonneg
  · have hexp : 1 ≤ Real.exp (s * t) :=
      Real.one_le_exp_iff.mpr (mul_nonneg hs.le ht)
    linarith
  · exact (denominator_pos hR).le

theorem mixingWeight_le_one {R s t : ℝ} (hR : 1 ≤ R) :
    mixingWeight R s t ≤ 1 := by
  unfold mixingWeight
  apply (div_le_one (denominator_pos hR)).mpr
  linarith

theorem one_sub_mixingWeight {R s t : ℝ} (hR : 1 ≤ R) :
    1 - mixingWeight R s t = R / (Real.exp (s * t) + R - 1) := by
  unfold mixingWeight
  field_simp [(denominator_pos hR).ne']
  ring

theorem one_sub_mixingWeight_le_exp {R s t : ℝ} (hR : 1 ≤ R) :
    1 - mixingWeight R s t ≤ R * Real.exp (-(s * t)) := by
  rw [one_sub_mixingWeight hR, Real.exp_neg, ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_left (by linarith) (Real.exp_pos (s * t))
  linarith

/-- The logarithmic threshold makes the exponential error at most `η`.
The proof only needs `η > 0`; the customary restriction `η < 1` is unnecessary. -/
theorem exponential_error_le {R s t η : ℝ} (hR : 1 ≤ R)
    (hs : 0 < s) (hη : 0 < η)
    (ht : s⁻¹ * (Real.log R + Real.log (1 / η)) ≤ t) :
    R * Real.exp (-(s * t)) ≤ η := by
  have hRpos : 0 < R := by linarith
  have hmul : Real.log R + Real.log (1 / η) ≤ s * t := by
    calc
      Real.log R + Real.log (1 / η) =
          s * (s⁻¹ * (Real.log R + Real.log (1 / η))) := by
            field_simp [hs.ne']
      _ ≤ s * t := mul_le_mul_of_nonneg_left ht hs.le
  have hlog : Real.log (R / η) ≤ s * t := by
    rw [Real.log_div hRpos.ne' hη.ne']
    simpa only [one_div, Real.log_inv, sub_eq_add_neg] using hmul
  have hexp : R / η ≤ Real.exp (s * t) :=
    (Real.log_le_iff_le_exp (div_pos hRpos hη)).mp hlog
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos (s * t))).mpr
  simpa only [mul_comm] using (div_le_iff₀ hη).mp hexp

/-- Any event changes by at most the mass placed on the auxiliary distribution. -/
theorem mixture_event_error {w u p : ℝ} (hw : w ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |((1 - w) * u + w * p) - p| ≤ 1 - w := by
  have hnonneg : 0 ≤ 1 - w := sub_nonneg.mpr hw
  have habs : |u - p| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith
  calc
    |((1 - w) * u + w * p) - p| = |(1 - w) * (u - p)| := by
      congr 1
      ring
    _ = (1 - w) * |u - p| := by rw [abs_mul, abs_of_nonneg hnonneg]
    _ ≤ (1 - w) * 1 := mul_le_mul_of_nonneg_left habs hnonneg
    _ = 1 - w := mul_one _

theorem mixingWeight_event_error_le {R s t η u p : ℝ} (hR : 1 ≤ R)
    (hs : 0 < s) (hη : 0 < η)
    (ht : s⁻¹ * (Real.log R + Real.log (1 / η)) ≤ t)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |((1 - mixingWeight R s t) * u + mixingWeight R s t * p) - p| ≤ η := by
  exact (mixture_event_error (mixingWeight_le_one hR) hu0 hu1 hp0 hp1).trans
    ((one_sub_mixingWeight_le_exp hR).trans (exponential_error_le hR hs hη ht))

end PurePrivacy1694Utility
