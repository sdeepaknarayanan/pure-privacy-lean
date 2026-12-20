import Solutions.SBMPartialLaplace
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

set_option autoImplicit false

open MeasureTheory Set

namespace PurePrivacy1694.SBMPartial.Scalar

/-- Clamp to `[0,N]` and round to the mesh of spacing `1/J`. At a tie use
the lower index, so the cells are right-closed. -/
noncomputable def round (N J : ℕ) (x : ℝ) : Fin (N * J + 1) :=
  ⟨min (N * J) ⌈(J : ℝ) * x - 1 / 2⌉₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem round_measurable (N J : ℕ) : Measurable (round N J) := by
  let clip : ℕ → Fin (N * J + 1) :=
    fun i => ⟨min (N * J) i, Nat.lt_succ_of_le (min_le_left _ _)⟩
  exact (measurable_of_countable clip).comp
    (Nat.measurable_ceil.comp (by fun_prop : Measurable (fun x : ℝ => (J : ℝ) * x - 1 / 2)))

/-- A cut before the last mesh point is the corresponding half-integer cut on
the real line, including the lower clamping tail at index zero. -/
theorem round_le_iff {N J i : ℕ} (hJ : 0 < J) (hi : i < N * J) (x : ℝ) :
    (round N J x).val ≤ i ↔ x ≤ ((i : ℝ) + 1 / 2) / J := by
  have hJR : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  change min (N * J) ⌈(J : ℝ) * x - 1 / 2⌉₊ ≤ i ↔ _
  have hcut (a : ℕ) : min (N * J) a ≤ i ↔ a ≤ i := by omega
  rw [hcut, Nat.ceil_le, le_div_iff₀ hJR]
  constructor <;> intro h <;> linarith only [h]

/-- Rounding changes distance from a center in `[0,N]` by at most half a mesh
step. This bound includes both clamped tails. -/
theorem round_error {N J : ℕ} (hJ : 0 < J) {t : ℝ} (ht : t ∈ Icc 0 (N : ℝ))
    (x : ℝ) : |((round N J x).val : ℝ) / J - t| ≤ |x - t| + 1 / (2 * (J : ℝ)) := by
  have hJR : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  let z : ℝ := (J : ℝ) * x - 1 / 2
  let y : ℝ := (⌈z⌉₊ : ℝ) / J
  have hval : ((round N J x).val : ℝ) / J = min (N : ℝ) y := by
    change ((min (N * J) ⌈z⌉₊ : ℕ) : ℝ) / J = _
    push_cast
    rw [← min_div_div_right hJR.le, mul_div_cancel_right₀ _ hJR.ne']
  rw [hval]
  by_cases hx : 0 ≤ x
  · have hy : |y - x| ≤ 1 / (2 * (J : ℝ)) := by
      apply abs_le.mpr
      have hj : (0 : ℝ) < 2 * (J : ℝ) := by positivity
      have hlow := Nat.le_ceil z
      have hhi : (⌈z⌉₊ : ℝ) ≤ z + 1 := by
        by_cases hz : 0 ≤ z
        · exact (Nat.ceil_lt_add_one hz).le
        · rw [Nat.ceil_eq_zero.mpr (le_of_not_ge hz), Nat.cast_zero]
          have hprod := mul_nonneg hJR.le hx
          dsimp [z]
          linarith only [hprod]
      have hb : 1 / (2 * (J : ℝ)) * (J : ℝ) = 1 / 2 := by field_simp
      have hc : (- (1 / (2 * (J : ℝ)))) * (J : ℝ) = - (1 / 2) := by rw [neg_mul, hb]
      constructor
      · apply (le_of_mul_le_mul_right _ hJR)
        dsimp [y]
        rw [hc, sub_mul, div_mul_cancel₀ _ hJR.ne']
        dsimp [z] at hlow
        linarith only [hlow]
      · apply (le_of_mul_le_mul_right _ hJR)
        dsimp [y]
        rw [hb, sub_mul, div_mul_cancel₀ _ hJR.ne']
        dsimp [z] at hhi
        linarith only [hhi]
    have hclip : |min (N : ℝ) y - t| ≤ |y - t| := by
      rcases le_total y (N : ℝ) with hh | hh
      · rw [min_eq_right hh]
      · rw [min_eq_left hh, abs_of_nonneg (sub_nonneg.mpr ht.2),
          abs_of_nonneg (sub_nonneg.mpr (ht.2.trans hh))]
        linarith only [hh]
    apply hclip.trans
    calc
      |y - t| ≤ |y - x| + |x - t| := by
        simpa only [sub_add_sub_cancel] using abs_add_le (y - x) (x - t)
      _ ≤ _ := by linarith only [hy]
  · have hx' := (not_le.mp hx).le
    have hz : z ≤ 0 := by
      have hprod := mul_nonpos_of_nonneg_of_nonpos hJR.le hx'
      dsimp [z]
      linarith only [hprod]
    have hy : y = 0 := by simp [y, Nat.ceil_eq_zero.mpr hz]
    rw [hy, min_eq_right (Nat.cast_nonneg N), zero_sub, abs_neg, abs_of_nonneg ht.1,
      abs_of_nonpos (sub_nonpos.mpr (hx'.trans ht.1))]
    have hpos : 0 ≤ 1 / (2 * (J : ℝ)) := by positivity
    linarith only [hpos, hx']

/-- Distribution of the clipped and rounded ideal scalar release. -/
noncomputable def roundedLaw (N J : ℕ) (ρ t : ℝ) (hρ : 0 < ρ) :
    ProbabilityMeasure (Fin (N * J + 1)) :=
  ProbabilityMeasure.map
    (⟨Laplace.law ρ t, Laplace.isProbability ρ t hρ⟩ : ProbabilityMeasure ℝ)
    (round_measurable N J).aemeasurable

theorem roundedLaw_real_apply (N J : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ)
    (E : Set (Fin (N * J + 1))) :
    (roundedLaw N J ρ t hρ : Measure (Fin (N * J + 1))).real E =
      (Laplace.law ρ t).real (round N J ⁻¹' E) := by
  change (Measure.map (round N J) (Laplace.law ρ t)).real E = _
  rw [measureReal_def, Measure.map_apply (round_measurable N J) MeasurableSet.of_discrete]
  rfl

theorem roundedLaw_cdf {N J i : ℕ} (hJ : 0 < J) (hi : i < N * J) {ρ : ℝ}
    (hρ : 0 < ρ) (t : ℝ) :
    (roundedLaw N J ρ t hρ : Measure (Fin (N * J + 1))).real {j | j.val ≤ i} =
      (Laplace.law ρ t).real (Iic (((i : ℝ) + 1 / 2) / J)) := by
  rw [roundedLaw_real_apply]
  congr 1
  ext x
  exact round_le_iff hJ hi x

theorem roundedLaw_private_event (N J : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (t t' : ℝ)
    (E : Set (Fin (N * J + 1))) :
    (roundedLaw N J ρ t hρ : Measure (Fin (N * J + 1))).real E ≤
      Real.exp (ρ * |t - t'|) * (roundedLaw N J ρ t' hρ : Measure _).real E := by
  rw [roundedLaw_real_apply, roundedLaw_real_apply]
  exact Laplace.private_event hρ t t' _ (round_measurable N J MeasurableSet.of_discrete)

theorem roundedLaw_tail {N J : ℕ} (hJ : 0 < J) {ρ t u : ℝ} (hρ : 0 < ρ)
    (ht : t ∈ Icc 0 (N : ℝ)) (hu : 1 / (2 * (J : ℝ)) ≤ u) :
    (roundedLaw N J ρ t hρ : Measure (Fin (N * J + 1))).real {j | u < |(j.val : ℝ) / J - t|} ≤
      Real.exp (-ρ * (u - 1 / (2 * (J : ℝ)))) := by
  rw [roundedLaw_real_apply]
  have hsub :
      round N J ⁻¹' {j | u < |(j.val : ℝ) / J - t|} ⊆
        {x | u - 1 / (2 * (J : ℝ)) < |x - t|} := by
    intro x hx
    have h := round_error hJ ht x
    change u < |((round N J x).val : ℝ) / J - t| at hx
    change u - 1 / (2 * (J : ℝ)) < |x - t|
    linarith only [h, hx]
  have := Laplace.isProbability ρ t hρ
  exact (measureReal_mono hsub).trans (Laplace.tail_le hρ t (sub_nonneg.mpr hu))

end PurePrivacy1694.SBMPartial.Scalar
