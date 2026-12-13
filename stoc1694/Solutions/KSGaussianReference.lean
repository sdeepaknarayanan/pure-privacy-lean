import Solutions.KSGaussianEnvelope
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

set_option autoImplicit false

/-!
Existence of the actual public Gaussian reference normalizer on the finite
Euclidean output ball. This discharges the public reference's nonzero/finite
normalizer conditions; it does not supply a finite-bit Gaussian sampler.
-/

open MeasureTheory
open scoped ENNReal

namespace PurePrivacy1694.KS.GaussianReference

open Powered GaussianEnvelope

noncomputable def ballVolume (n : ℕ) (R : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  volume.restrict (Metric.closedBall 0 R)

theorem ballVolume_finite (n : ℕ) (R : ℝ) : (ballVolume n R) Set.univ < ∞ := by
  simpa [ballVolume] using (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).measure_lt_top

theorem ballVolume_positive (n : ℕ) (R : ℝ) (hR : 0 < R) :
    0 < (ballVolume n R) Set.univ := by
  simpa [ballVolume] using
    Metric.measure_closedBall_pos (volume : Measure (EuclideanSpace ℝ (Fin n))) 0 hR

theorem ballVolume_supported (n : ℕ) (R : ℝ) :
    ∀ᵐ y ∂ballVolume n R, ‖y‖ ≤ R := by
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
  simpa only [Metric.mem_closedBall, dist_zero_right] using hy

/-- A strictly positive centered Gaussian density has finite positive mass on
the public positive-radius ball, including the zero-dimensional case. -/
theorem centered_normalizer (n : ℕ) (α κ R : ℝ) (hα : 0 ≤ α) (hκ : 0 ≤ κ)
    (hR : 0 < R) :
    densityNormalizer (ballVolume n R) (centeredDensity α κ) ≠ 0 ∧
    densityNormalizer (ballVolume n R) (centeredDensity α κ) ≠ ∞ := by
  have hf : Measurable (centeredDensity α κ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) := by
    unfold centeredDensity
    fun_prop
  have hs : Function.support (centeredDensity α κ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) = Set.univ := by
    ext y
    simp [Function.mem_support, centeredDensity, ENNReal.ofReal_eq_zero, Real.exp_pos]
  constructor
  · apply ne_of_gt
    rw [densityNormalizer, lintegral_pos_iff_support hf, hs]
    exact ballVolume_positive n R hR
  · apply ne_of_lt
    apply lt_of_le_of_lt _ (ballVolume_finite n R)
    calc
      _ ≤ ∫⁻ _y, (1 : ℝ≥0∞) ∂ballVolume n R := by
        apply lintegral_mono
        intro y
        unfold centeredDensity
        apply ENNReal.ofReal_le_one.mpr
        apply Real.exp_le_one_iff.mpr
        have hp : 0 ≤ α * κ * ‖y‖ ^ 2 := by positivity
        linarith
      _ = _ := by simp

/-- The source's reference normalizer hypotheses are now derived for volume
on the actual output ball, not supplied as analytical oracles. -/
theorem reference_normalizer (n : ℕ) (α κ R : ℝ) (hα : 0 ≤ α) (hκ : 0 ≤ κ)
    (hR : 0 < R) :
    densityNormalizer (ballVolume n R) (referenceDensity α κ) ≠ 0 ∧
    densityNormalizer (ballVolume n R) (referenceDensity α κ) ≠ ∞ := by
  obtain ⟨h0,htop⟩ := centered_normalizer n α κ R hα hκ hR
  let c : ℝ≥0∞ := ENNReal.ofReal ((2 * Real.exp (-κ / 2)) ^ α)
  have hc0 : c ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _))
  have hctop : c ≠ ∞ := ENNReal.ofReal_ne_top
  have heq : densityNormalizer (ballVolume n R) (referenceDensity α κ) =
      c * densityNormalizer (ballVolume n R) (centeredDensity α κ) := by
    unfold densityNormalizer
    simp_rw [referenceDensity_eq_scaled_centered]
    exact lintegral_const_mul' c _ hctop
  rw [heq]
  exact ⟨mul_ne_zero hc0 h0, ENNReal.mul_ne_top hctop htop⟩

end PurePrivacy1694.KS.GaussianReference
