import Solutions.SBMTransitionAccuracy
import Solutions.SBMSamplerTransfer

set_option autoImplicit false

open scoped BigOperators
open SBM1694FiniteWalk

namespace PurePrivacy1694.SBMPartial.Scalar

/-- One public tape block samples the downward-rounded lower endpoints. The
additional last atom is represented by `none`. -/
def tapeSample (q : ℕ) {m : ℕ} (lower : Fin m → ℚ) (tape : BitBlock q) : Option (Fin m) :=
  SBM.cumulativeStep (fun _ => SBM.transitionCounts q lower)
    (fun _ => SBM.optionIndex m) none tape

noncomputable def tapeSampleLaw (q : ℕ) {m : ℕ} (lower : Fin m → ℚ) :
    PMF (Option (Fin m)) :=
  (blockLaw q).map (tapeSample q lower)

theorem tapeSampleLaw_eq (q : ℕ) {m : ℕ} (lower : Fin m → ℚ)
    (hsum : (SBM.transitionCounts q lower).sum = 2 ^ q) :
    tapeSampleLaw q lower = SBM.roundedOptionLaw q lower hsum :=
  SBM.cumulativeStep_kernel (q := q) (fun _ : Option (Fin m) => SBM.transitionCounts q lower)
    (fun _ => SBM.optionIndex m) (fun _ => hsum) none

private theorem sum_some_le_one {m : ℕ} (p : PMF (Option (Fin m))) :
    (∑ j, mass p (some j)) ≤ 1 := by
  have h := mass_sum p
  rw [Fintype.sum_option] at h
  linarith only [h, mass_nonneg p none]

private theorem reference_remainder {m : ℕ} (p : PMF (Option (Fin m))) :
    SBM.remainderPMF (fun j => mass p (some j)) (fun j => mass_nonneg p (some j))
      (sum_some_le_one p) = p := by
  ext j
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ j) (PMF.apply_ne_top _ j)).mp
  change mass (SBM.remainderPMF _ _ _) j = mass p j
  rw [SBM.remainderPMF_mass]
  cases j with
  | some j => rfl
  | none =>
      have h := mass_sum p
      rw [Fintype.sum_option] at h
      simp only [SBM.withRemainder]
      linarith only [h]

/-- The rounded finite scalar law has absolute error at most the sum of its
interval error and the dyadic rounding error over the first `m` atoms. -/
theorem tapeSampleLaw_totalVariation {m : ℕ} (q : ℕ) (lower : Fin m → ℚ)
    (p : PMF (Option (Fin m))) {ζ : ℝ}
    (hlo : ∀ j, (lower j : ℝ) ≤ mass p (some j))
    (hwidth : ∀ j, mass p (some j) - lower j ≤ ζ) :
    totalVariation (tapeSampleLaw q lower) p ≤ (m : ℝ) * (ζ + (2 ^ q : ℝ)⁻¹) := by
  have hs := SBM.transitionCounts_sum q lower (fun j => mass p (some j))
    (fun j => mass_nonneg p (some j)) hlo (sum_some_le_one p)
  rw [tapeSampleLaw_eq q lower hs]
  have h := SBM.roundedOptionLaw_totalVariation_le q lower (fun j => mass p (some j)) ζ
    (fun j => mass_nonneg p (some j)) hlo hwidth (sum_some_le_one p)
  rw [reference_remainder p] at h
  exact h

private theorem exp_bounds_quarter {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    Real.exp (-a) ≤ 1 - a / 4 ∧ 1 + a / 4 ≤ Real.exp a := by
  have h := Real.add_one_le_exp a
  have hlin : 1 + a ≤ Real.exp a := by linarith
  constructor
  · apply (mul_le_mul_iff_left₀ (by linarith : (0 : ℝ) < 1 + a)).mp
    calc
      Real.exp (-a) * (1 + a) ≤ Real.exp (-a) * Real.exp a :=
        mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ ≤ (1 - a / 4) * (1 + a) :=
        by nlinarith only [ha, mul_nonneg ha (sub_nonneg.mpr ha1)]
  · linarith only [ha, hlin]

/-- A.19's public choice `2^(-q) ≤ a p₀/(8(m+1))` gives the pointwise
exponential envelope, including the atom receiving the residual mass. -/
theorem tapeSampleLaw_exp_envelope {m : ℕ} (q : ℕ) (lower : Fin m → ℚ)
    (p : PMF (Option (Fin m))) (a p₀ : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hfloor : ∀ o, p₀ ≤ mass p o)
    (hlo : ∀ j, (lower j : ℝ) ≤ mass p (some j))
    (hwidth : ∀ j, mass p (some j) - lower j ≤ (2 ^ q : ℝ)⁻¹)
    (hq : (2 ^ q : ℝ)⁻¹ ≤ a * p₀ / (8 * ((m : ℝ) + 1))) (o : Option (Fin m)) :
    Real.exp (-a) * mass p o ≤ mass (tapeSampleLaw q lower) o ∧
      mass (tapeSampleLaw q lower) o ≤ Real.exp a * mass p o := by
  have hm : 0 < (8 : ℝ) * ((m : ℝ) + 1) := by positivity
  have habs :
      |mass (tapeSampleLaw q lower) o - mass p o| ≤
        (m : ℝ) * ((2 ^ q : ℝ)⁻¹ + (2 ^ q : ℝ)⁻¹) :=
    (SBM.mass_sub_le_totalVariation _ _ o).trans (tapeSampleLaw_totalVariation q lower p hlo hwidth)
  have hbudget : (m : ℝ) * ((2 ^ q : ℝ)⁻¹ + (2 ^ q : ℝ)⁻¹) ≤ (a / 4) * p₀ := by
    have hh := (le_div_iff₀ hm).mp hq
    nlinarith only [hh, (show 0 ≤ (2 ^ q : ℝ)⁻¹ by positivity)]
  have ⟨hl, hu⟩ := SBM.multiplicative_envelope_of_abs_error
    (mass p o) (mass (tapeSampleLaw q lower) o) p₀ _ (a / 4) (hfloor o) (by positivity)
    habs hbudget
  have ⟨hl', hu'⟩ := exp_bounds_quarter ha ha1
  exact ⟨(mul_le_mul_of_nonneg_right hl' (mass_nonneg p o)).trans hl,
    hu.trans (mul_le_mul_of_nonneg_right hu' (mass_nonneg p o))⟩

end PurePrivacy1694.SBMPartial.Scalar
