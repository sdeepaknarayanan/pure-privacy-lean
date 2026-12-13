import Mathlib

/-!
# The deterministic coordinate-sign step in SBM rounding

Source: submitted paper 1694, *Pure privacy for structured problems in polynomial time*,
Lemma 7.10, printed pp. 49–50 (PDF pp. 50–51), and Corollary A.20,
printed p. 219 (PDF p. 220).

This file proves the conversion from squared vector alignment to a bound on the
fraction of mislabeled coordinates, with `sign(0) = 1` and a global sign flip.
The unnormalized version applies directly to a nonzero rational power-iteration
column. It does not establish the PSD spectral step, power-iteration accuracy,
bit complexity, differential privacy, or the complete SBM recovery theorem.
-/

namespace PurePrivacy1694SBMRounding

open scoped BigOperators

/-- The paper's coordinate rounding convention, including its value at zero. -/
noncomputable def signPlus (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

/-- The same rounding operation on the rational vector computed by the algorithm. -/
def rationalSign (x : ℚ) : ℤ := if 0 ≤ x then 1 else -1

theorem rationalSign_cast (x : ℚ) : (rationalSign x : ℝ) = signPlus (x : ℝ) := by
  simp only [rationalSign, signPlus]
  norm_cast

/-- Number of coordinates on which the rounded vector disagrees with the labels. -/
noncomputable def mismatchCount {ι : Type*} [Fintype ι] (w z : ι → ℝ) : ℕ :=
  (Finset.univ.filter fun i => signPlus (w i) ≠ z i).card

/-- The labeling error is minimized over the two global orientations. -/
noncomputable def labelingError {ι : Type*} [Fintype ι] (w z : ι → ℝ) : ℝ :=
  min ((mismatchCount w z : ℝ) / Fintype.card ι)
    ((mismatchCount w (fun i => -z i) : ℝ) / Fintype.card ι)

private theorem product_nonpos_of_mismatch {x z : ℝ} (hz : z = 1 ∨ z = -1)
    (hm : signPlus x ≠ z) : z * x ≤ 0 := by
  rcases hz with rfl | rfl
  · by_cases hx : 0 ≤ x
    · simp [signPlus, hx] at hm
    · simpa using le_of_not_ge hx
  · by_cases hx : 0 ≤ x
    · simpa using neg_nonpos.mpr hx
    · simp [signPlus, hx] at hm

/-- Cauchy–Schwarz restricted to the agreeing coordinates, exactly as in Lemma 7.10.
No normalization is required; this form avoids computing a square root. -/
theorem correlation_sq_le_agreement_mul_sqnorm {ι : Type*} [Fintype ι]
    (w z : ι → ℝ) (hz : ∀ i, z i = 1 ∨ z i = -1)
    (horient : 0 ≤ ∑ i, z i * w i) :
    (∑ i, z i * w i) ^ 2 ≤
      ((Fintype.card ι : ℝ) - mismatchCount w z) * ∑ i, w i ^ 2 := by
  classical
  let a : ι → ℝ := fun i => if signPlus (w i) = z i then z i else 0
  have hdrop : (∑ i, z i * w i) ≤ ∑ i, a i * w i := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : signPlus (w i) = z i
    · simp [a, hi]
    · simpa [a, hi] using product_nonpos_of_mismatch (hz i) hi
  have hsq : (∑ i, z i * w i) ^ 2 ≤ (∑ i, a i * w i) ^ 2 := by
    nlinarith
  have hzsq (i : ι) : z i ^ 2 = 1 := by rcases hz i with h | h <;> simp [h]
  have hacount : (∑ i, a i ^ 2) =
      ((Finset.univ.filter fun i => signPlus (w i) = z i).card : ℝ) := by
    simp only [a, ite_pow, zero_pow (by omega : 2 ≠ 0), hzsq]
    simp
  have hpartition :
      (Finset.univ.filter fun i => signPlus (w i) = z i).card + mismatchCount w z =
      Fintype.card ι := by
    simpa [mismatchCount] using
      (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset ι)) (p := fun i => signPlus (w i) = z i))
  have hpartitionR :
      ((Finset.univ.filter fun i => signPlus (w i) = z i).card : ℝ) =
      (Fintype.card ι : ℝ) - mismatchCount w z := by
    have h : ((Finset.univ.filter fun i => signPlus (w i) = z i).card : ℝ) +
        mismatchCount w z = (Fintype.card ι : ℝ) := by exact_mod_cast hpartition
    linarith
  calc
    (∑ i, z i * w i) ^ 2 ≤ (∑ i, a i * w i) ^ 2 := hsq
    _ ≤ (∑ i, a i ^ 2) * ∑ i, w i ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a w
    _ = _ := by rw [hacount, hpartitionR]

/-- The final rounding inequality in Lemma 7.10, valid for an unnormalized vector. -/
theorem mismatch_count_le_of_oriented_alignment {ι : Type*} [Fintype ι]
    (w z : ι → ℝ) (δ : ℝ) (hz : ∀ i, z i = 1 ∨ z i = -1)
    (hnorm : 0 < ∑ i, w i ^ 2) (horient : 0 ≤ ∑ i, z i * w i)
    (halign : (1 - δ) * (Fintype.card ι : ℝ) * (∑ i, w i ^ 2) ≤
      (∑ i, z i * w i) ^ 2) :
    (mismatchCount w z : ℝ) ≤ δ * Fintype.card ι := by
  have hcs := correlation_sq_le_agreement_mul_sqnorm w z hz horient
  have hprod := halign.trans hcs
  have h := (mul_le_mul_iff_left₀ hnorm).mp hprod
  linarith

/-- A global label flip makes the correlation nonnegative. The implemented
coordinate signs are kept fixed, including at zero. -/
theorem labeling_error_le_of_alignment {ι : Type*} [Fintype ι]
    (w z : ι → ℝ) (δ : ℝ) (hn : 0 < Fintype.card ι)
    (hz : ∀ i, z i = 1 ∨ z i = -1) (hnorm : 0 < ∑ i, w i ^ 2)
    (halign : (1 - δ) * (Fintype.card ι : ℝ) * (∑ i, w i ^ 2) ≤
      (∑ i, z i * w i) ^ 2) : labelingError w z ≤ δ := by
  have hnR : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  by_cases horient : 0 ≤ ∑ i, z i * w i
  · have h := mismatch_count_le_of_oriented_alignment w z δ hz hnorm horient halign
    exact (min_le_left _ _).trans ((div_le_iff₀ hnR).mpr h)
  · have hznegs : ∀ i, -z i = 1 ∨ -z i = -1 := by
      intro i
      rcases hz i with h | h <;> simp [h]
    have hsum : (∑ i, (-z i) * w i) = -(∑ i, z i * w i) := by
      simp only [neg_mul, Finset.sum_neg_distrib]
    have hnegorient : 0 ≤ ∑ i, (-z i) * w i := by rw [hsum]; linarith
    have hnegalign : (1 - δ) * (Fintype.card ι : ℝ) * (∑ i, w i ^ 2) ≤
        (∑ i, (-z i) * w i) ^ 2 := by simpa [hsum] using halign
    have h := mismatch_count_le_of_oriented_alignment w (fun i => -z i) δ
      hznegs hnorm hnegorient hnegalign
    exact (min_le_right _ _).trans ((div_le_iff₀ hnR).mpr h)

/-- The normalized conclusion used both in Lemma 7.10 and at the end of A.20.
For A.20 take `δ = h + α₀` after its squared-alignment estimate. -/
theorem labeling_error_le_of_unit_alignment {ι : Type*} [Fintype ι]
    (w z : ι → ℝ) (δ : ℝ) (hn : 0 < Fintype.card ι)
    (hz : ∀ i, z i = 1 ∨ z i = -1) (hunit : ∑ i, w i ^ 2 = 1)
    (halign : (1 - δ) * (Fintype.card ι : ℝ) ≤ (∑ i, z i * w i) ^ 2) :
    labelingError w z ≤ δ := by
  apply labeling_error_le_of_alignment w z δ hn hz
  · rw [hunit]; norm_num
  · simpa [hunit] using halign

end PurePrivacy1694SBMRounding
