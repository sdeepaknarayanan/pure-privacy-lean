module

public import ListDecoding.DecoderMomentTransfer

/-! The degree-three local proof of the A.64 bias--variance decomposition. -/

@[expose] public section

open MvPolynomial SoS
open scoped BigOperators

namespace ListDecoding.CertificateBias

variable {σ ι : Type*}

/-- The directional inequality before averaging a single selector. -/
theorem local_biasVariance {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    {D : ℕ} {δ a : ℝ} (hδ : 0 ≤ δ) (hD : 3 ≤ D)
    (w y : MvPolynomial σ ℝ) (hw : w.totalDegree ≤ 1) (hy : y.totalDegree ≤ 1)
    (hPos : LocalCertificate L D w δ) (hCompl : LocalCertificate L D (1 - w) δ) :
    L w * a ^ 2 ≤ 2 * L (w * (y - C a) ^ 2) + 2 * L (y ^ 2) +
      δ * (coeffNorm1 (C a - 2 * y) ^ 2 + 2 * coeffNorm1 y ^ 2) := by
  have hForm : (C a - 2 * y).totalDegree ≤ 1 := by
    apply (totalDegree_sub _ _).trans
    apply max_le (by simp only [totalDegree_C, zero_le])
    have hTwo : (2 : MvPolynomial σ ℝ).totalDegree = 0 := by
      rw [← map_ofNat C]
      exact totalDegree_C _
    exact (totalDegree_mul _ _).trans (by simpa only [hTwo, zero_add] using hy)
  have hComplD : (1 - w).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (by simp) hw)
  have h1 := decoder_local_square_lower (p := C a - 2 * y) hδ hPos (by omega)
  have h2 := decoder_local_square_lower (p := y) hδ hCompl (by omega)
  have hPoly : w * (C a - 2 * y) ^ 2 + 2 * ((1 - w) * y ^ 2) =
      2 * (w * (y - C a) ^ 2) + 2 * y ^ 2 - C (a ^ 2) * w := by
    rw [map_pow]
    ring
  have h := congrArg L hPoly
  have hDouble (q : MvPolynomial σ ℝ) : L (2 * q) = 2 * L q := by rw [two_mul, map_add, two_mul]
  simp only [map_add, map_sub, hDouble, C_mul', map_smul, smul_eq_mul] at h
  linarith only [h, h1, h2]

/-- The overlap-normalized bias and the unnormalized variance combine
with the same explicit defect as the individual local inequality. -/
theorem overlap_biasVariance_of_local
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (I : Finset ι) (w : ι → σ)
    {D : ℕ} {δ a : ℝ} (hδ : 0 ≤ δ) (hD : 3 ≤ D) (hI : 0 < I.card)
    (y : MvPolynomial σ ℝ) (hy : y.totalDegree ≤ 1)
    (hPos : ∀ i ∈ I, LocalCertificate L D (X (w i)) δ)
    (hCompl : ∀ i ∈ I, LocalCertificate L D (1 - X (w i)) δ)
    (hOverlap : 0 < L (∑ i ∈ I, X (w i))) :
    let S : MvPolynomial σ ℝ := ∑ i ∈ I, X (w i)
    let overlap := L S / (I.card : ℝ)
    let bias := decoderConditionedFunctional L S ((y - C a) ^ 2)
    overlap * a ^ 2 ≤ 2 * overlap * bias + 2 * L (y ^ 2) +
      δ * (coeffNorm1 (C a - 2 * y) ^ 2 + 2 * coeffNorm1 y ^ 2) := by
  intro S overlap bias
  let E := δ * (coeffNorm1 (C a - 2 * y) ^ 2 + 2 * coeffNorm1 y ^ 2)
  let f := (y - C a) ^ 2
  have hEach (i : ι) (hi : i ∈ I) :
      L (X (w i)) * a ^ 2 ≤ 2 * L (X (w i) * f) + 2 * L (y ^ 2) + E :=
    local_biasVariance hδ hD (X (w i)) y (by simp) hy (hPos i hi) (hCompl i hi)
  have hSum := Finset.sum_le_sum (s := I) hEach
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, nsmul_eq_mul] at hSum
  have hVals : L S = ∑ i ∈ I, L (X (w i)) := by unfold S; rw [map_sum]
  have hBias : L (S * f) = ∑ i ∈ I, L (X (w i) * f) := by
    unfold S
    rw [Finset.sum_mul, map_sum]
  change 0 < L S at hOverlap
  have hm : 0 < (I.card : ℝ) := by exact_mod_cast hI
  have hScale : overlap * bias = L (S * f) / (I.card : ℝ) := by
    change L S / (I.card : ℝ) * (L (S * f) / L S) = _
    field_simp
  rw [← hVals, ← hBias] at hSum
  change (L S / (I.card : ℝ)) * a ^ 2 ≤ 2 * overlap * bias + 2 * L (y ^ 2) + E
  rw [mul_assoc, hScale]
  have hMain : ((L S / (I.card : ℝ)) * a ^ 2) * (I.card : ℝ) =
      L S * a ^ 2 := by field_simp
  have hSide :
      (2 * (L (S * f) / (I.card : ℝ)) + 2 * L (y ^ 2) + E) * (I.card : ℝ) =
        2 * L (S * f) + (I.card : ℝ) * (2 * L (y ^ 2)) + (I.card : ℝ) * E := by field_simp
  apply (mul_le_mul_iff_of_pos_right hm).mp
  rw [hMain, hSide]
  linarith only [hSum]

end ListDecoding.CertificateBias
