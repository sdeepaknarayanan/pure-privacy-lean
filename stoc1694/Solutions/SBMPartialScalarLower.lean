import Solutions.SBMPartialScalarRelease

set_option autoImplicit false

open SBM1694FiniteWalk

namespace PurePrivacy1694.SBMPartial.Scalar

/-- The midpoint cut, evaluated exactly in the rationals. -/
def cutRat (J i : ℕ) : ℚ := ((i : ℚ) + 1 / 2) / J

@[simp] theorem cutRat_cast (J i : ℕ) : (cutRat J i : ℝ) = cut J i := by
  unfold cutRat cut
  push_cast
  rfl

/-- A certified lower atom estimate from a center approximation with error at
most `η`. The upper CDF enclosure is used at the lower cell boundary. -/
def scalarLower (J B k : ℕ) (ρ t₀ η : ℚ) (i : ℕ) : ℚ :=
  let hi := Laplace.cdfBounds B k ρ (cutRat J i - t₀)
  let lo := if i = 0 then 0 else (Laplace.cdfBounds B k ρ (cutRat J (i - 1) - t₀)).2
  hi.1 - lo - ρ * η

private theorem shiftedCdf_error (ρ : ℚ) (hρ : 0 < (ρ : ℝ))
    (a t : ℝ) (t₀ η : ℚ) (hcent : |t - (t₀ : ℝ)| ≤ (η : ℝ)) :
    |Laplace.cdfAt (ρ : ℝ) (a - t) - Laplace.cdfAt (ρ : ℝ) (a - (t₀ : ℝ))| ≤
      (ρ : ℝ) / 2 * (η : ℝ) := by
  apply (Laplace.cdfAt_abs_sub_le hρ _ _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show a - t - (a - (t₀ : ℝ)) = -(t - (t₀ : ℝ)) by ring, abs_neg]
  exact hcent

/-- For every nonresidual bin, the computable lower endpoint is certified and
its absolute error is controlled by the center and CDF precisions. -/
theorem scalarLower_bounds {N J B k : ℕ} (hN : 0 < N) (hJ : 0 < J)
    (ρ t₀ η : ℚ) (hρ : 0 < (ρ : ℝ)) (t : ℝ)
    (hcent : |t - (t₀ : ℝ)| ≤ (η : ℝ))
    (hB : ∀ i : ℕ, i < N * J → |(ρ : ℝ) * ((cutRat J i : ℝ) - t₀)| ≤ B)
    (j : Fin (N * J)) :
    let p := mass (referenceOption N J (ρ : ℝ) t hρ) (some j)
    let l := (scalarLower J B k ρ t₀ η j.val : ℝ)
    l ≤ p ∧ p - l ≤ 2 * (1 / (2 : ℝ) ^ k + (ρ : ℝ) * (η : ℝ)) := by
  have hη : 0 ≤ (η : ℝ) := (abs_nonneg _).trans hcent
  have hρeta := mul_nonneg hρ.le hη
  have hmesh : 0 ≤ 1 / (2 : ℝ) ^ k := by positivity
  have hc (i : ℕ) (hi : i < N * J) :
      ((Laplace.cdfBounds B k ρ (cutRat J i - t₀)).1 : ℝ) -
            (ρ : ℝ) / 2 * (η : ℝ) ≤ Laplace.cdfAt (ρ : ℝ) (cut J i - t) ∧
      Laplace.cdfAt (ρ : ℝ) (cut J i - t) ≤
          ((Laplace.cdfBounds B k ρ (cutRat J i - t₀)).2 : ℝ) + (ρ : ℝ) / 2 * (η : ℝ) ∧
      ((Laplace.cdfBounds B k ρ (cutRat J i - t₀)).2 : ℝ) -
          (Laplace.cdfBounds B k ρ (cutRat J i - t₀)).1 ≤ 1 / (2 : ℝ) ^ k := by
    obtain ⟨hl, hh, hw⟩ := Laplace.cdfBounds_correct B k ρ (cutRat J i - t₀)
      (by simpa only [Rat.cast_sub] using hB i hi)
    rw [Rat.cast_sub, cutRat_cast] at hl hh
    have ht := abs_le.mp (shiftedCdf_error ρ hρ (cut J i) t t₀ η hcent)
    exact ⟨by linarith only [hl, ht.1], by linarith only [hh, ht.2], hw⟩
  dsimp only
  rw [referenceOption_mass]
  change _ ≤ (roundedLaw N J (ρ : ℝ) t hρ : MeasureTheory.Measure (Fin (N * J + 1))).real
    {j.castSucc} ∧
    (roundedLaw N J (ρ : ℝ) t hρ : MeasureTheory.Measure (Fin (N * J + 1))).real
      {j.castSucc} - _ ≤ _
  rw [roundedAtom_formula hN hJ hρ, Fin.val_castSucc, if_neg (ne_of_lt j.isLt)]
  unfold scalarLower
  by_cases hzero : j.val = 0
  · simp only [hzero, if_true, sub_zero]
    push_cast
    obtain ⟨hlo, hhi, hwidth⟩ := hc 0 (hzero ▸ j.isLt)
    constructor <;> linarith only [hlo, hhi, hwidth, hρeta, hmesh]
  · simp only [hzero, if_false]
    push_cast
    obtain ⟨hlo, hhi, hwidth⟩ := hc j.val j.isLt
    obtain ⟨hlo', hhi', hwidth'⟩ := hc (j.val - 1) (by have := j.isLt; omega)
    constructor <;> linarith only [hlo, hhi, hwidth, hlo', hhi', hwidth', hρeta, hmesh]

end PurePrivacy1694.SBMPartial.Scalar
