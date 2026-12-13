module

public import ListDecoding.CertificateMomentMatrices
public import ListDecoding.CertificateMomentFacts

/-! Directional evaluation of the actual covariance Gram rows. -/

@[expose] public section

open Matrix MvPolynomial SoS SoS.Solver
open ListDecoding.CertificateMomentMatrices ListDecoding.CertificateMomentFacts
open scoped BigOperators

namespace ListDecoding.RawCertificate

private theorem sum_map_range' {β : Type*} [AddCommMonoid β] (n : ℕ) (f : ℕ → β) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  rw [Coords.sum_map_getElem]
  exact Fintype.sum_equiv (finCongr List.length_range) _ _ fun i => by simp

theorem Layout.covariance_lt_size (a : Layout) (i j : Fin a.dimension) :
    a.covariance i j < a.size := by
  have h : (i : ℕ) * a.dimension + j < a.dimension ^ 2 := by
    calc
      _ < (i : ℕ) * a.dimension + a.dimension := Nat.add_lt_add_left j.isLt _
      _ = ((i : ℕ) + 1) * a.dimension := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ i.isLt
  unfold Layout.covariance Layout.size
  omega

/-- Auxiliary covariance factor coordinates in the main score layout. -/
noncomputable def scoreCovarianceFactor (a : Layout) (i j : Fin a.dimension) :
    MvPolynomial (Fin a.size) ℝ := X ⟨a.covariance i j, a.covariance_lt_size i j⟩

/-- One actual row of the main covariance Gram system. -/
def scoreCovarianceRow (a : Layout) (m κ : ℚ) (i j : Fin a.dimension) : RawPoly :=
  let moment := (List.range a.records).flatMap fun k =>
    mul a.size (deviation a a.size k i) (deviation a a.size k j)
  let gram := (List.range a.dimension).flatMap fun k =>
    mul a.size (indeterminate a.size (a.covariance i k)) (indeterminate a.size (a.covariance j k))
  sub (sub (constant a.size (if (i : ℕ) = j then κ else 0)) (scale (1 / m) moment)) gram

theorem scoreCovarianceRow_mem (a : Layout) (m κ : ℚ) (i j : Fin a.dimension) :
    scoreCovarianceRow a m κ i j ∈ covarianceEquations a m κ := by
  unfold covarianceEquations
  apply List.mem_flatMap.mpr
  refine ⟨i, List.mem_range.mpr i.isLt, List.mem_map.mpr ⟨j, List.mem_range.mpr j.isLt, rfl⟩⟩

set_option maxHeartbeats 3000000 in
theorem scoreCovarianceRow_poly (a : Layout) (m κ : ℚ) (i j : Fin a.dimension) :
    (scoreCovarianceRow a m κ i j).toPoly a.size =
      (if i = j then C (κ : ℝ) else 0) -
      C ((m : ℝ)⁻¹) * ∑ k : Fin a.records, scoreDeviation a k i * scoreDeviation a k j -
      ∑ k : Fin a.dimension, scoreCovarianceFactor a i k * scoreCovarianceFactor a j k := by
  unfold scoreCovarianceRow
  simp only [toPoly_sub, toPoly_constant, toPoly_scale, MaxCut.toPoly_flatMap, sum_map_range']
  congr 1
  · congr 1
    · by_cases h : i = j
      · subst j; simp
      · have h' : (i : ℕ) ≠ j := fun he => h (Fin.ext he)
        simp [h, h']
    · congr 1
      · simp
      · apply Finset.sum_congr rfl
        intro k _
        simp only [toPoly_mul, deviation, toPoly_sub, scoreDeviation]
        rw [toPoly_indeterminate (⟨a.y k i, a.y_lt_size k.isLt i.isLt⟩ : Fin a.size),
          toPoly_indeterminate (⟨a.mean i, a.mean_lt_size i.isLt⟩ : Fin a.size),
          toPoly_indeterminate (⟨a.y k j, a.y_lt_size k.isLt j.isLt⟩ : Fin a.size),
          toPoly_indeterminate (⟨a.mean j, a.mean_lt_size j.isLt⟩ : Fin a.size)]
  · apply Finset.sum_congr rfl
    intro k _
    simp only [toPoly_mul, scoreCovarianceFactor]
    rw [toPoly_indeterminate (⟨a.covariance i k, a.covariance_lt_size i k⟩ : Fin a.size),
      toPoly_indeterminate (⟨a.covariance j k, a.covariance_lt_size j k⟩ : Fin a.size)]

private theorem covarianceRow_degree (a : Layout) (m κ : ℚ) (i j : Fin a.dimension) :
    ((scoreCovarianceRow a m κ i j).toPoly a.size).totalDegree ≤ 2 := by
  rw [scoreCovarianceRow_poly]
  have hD₁ : (∑ k : Fin a.records, scoreDeviation a k i * scoreDeviation a k j).totalDegree ≤ 2 := by
    apply totalDegree_finsetSum_le
    intro k _
    exact (totalDegree_mul _ _).trans (add_le_add (scoreDeviation_degree a k i)
      (scoreDeviation_degree a k j))
  have hD₂ : (∑ k : Fin a.dimension,
      scoreCovarianceFactor a i k * scoreCovarianceFactor a j k).totalDegree ≤ 2 := by
    apply totalDegree_finsetSum_le
    intro k _
    exact (totalDegree_mul _ _).trans (by simp [scoreCovarianceFactor])
  have hD₀ : (if i = j then C (κ : ℝ) else (0 : MvPolynomial (Fin a.size) ℝ)).totalDegree ≤ 2 := by
    split <;> simp
  exact (totalDegree_sub _ _).trans
    (max_le ((totalDegree_sub _ _).trans (max_le hD₀ ((totalDegree_C_mul_le _ _).trans hD₁))) hD₂)

private theorem sumSquares_expansion {σ J : Type*} [Fintype J] {d : ℕ}
    (p : J → Fin d → MvPolynomial σ ℝ) (u : Fin d → ℝ) :
    (∑ i, ∑ j, C (u i * u j) * ∑ k, p k i * p k j) =
      ∑ k, polynomialDirection (p k) u ^ 2 := by
  simp only [Finset.mul_sum]
  calc
    _ = ∑ i, ∑ k, ∑ j, C (u i * u j) * (p k i * p k j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ i, ∑ j, C (u i * u j) * (p k i * p k j) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [polynomialDirection, pow_two, Finset.sum_mul, Finset.mul_sum, C_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem covarianceRow_direction (a : Layout) (m κ : ℚ) (u : Fin a.dimension → ℝ)
    (hu : u ⬝ᵥ u = 1) :
    (∑ i, ∑ j, C (u i * u j) * (scoreCovarianceRow a m κ i j).toPoly a.size) =
      C (κ : ℝ) - C ((m : ℝ)⁻¹) * (∑ i : Fin a.records, polynomialDirection (scoreDeviation a i) u ^ 2) -
      ∑ k : Fin a.dimension, polynomialDirection (fun j => scoreCovarianceFactor a j k) u ^ 2 := by
  have hDiag : (∑ i, ∑ j, C (u i * u j) * (if i = j then C (κ : ℝ) else 0)) =
      (C (κ : ℝ) : MvPolynomial (Fin a.size) ℝ) := by
    classical
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.sum_mul, ← map_sum, ← dotProduct, hu, map_one, one_mul]
  have hMoment :
      (∑ i, ∑ j, C (u i * u j) *
        (C ((m : ℝ)⁻¹) * ∑ k : Fin a.records, scoreDeviation a k i * scoreDeviation a k j)) =
      C ((m : ℝ)⁻¹) * ∑ k : Fin a.records, polynomialDirection (scoreDeviation a k) u ^ 2 := by
    rw [← sumSquares_expansion (scoreDeviation a) u]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp only [scoreCovarianceRow_poly, mul_sub, Finset.sum_sub_distrib, hDiag, hMoment]
  rw [sumSquares_expansion (fun k j => scoreCovarianceFactor a j k) u]

/-- Finite directional covariance from the two raw Gram rows. This is the
unweighted covariance bound used in the fourth W fact. -/
theorem scoreCovariance_sum_le (a : Layout) (m κ : ℚ) (hm : 0 < m)
    (L : MvPolynomial (Fin a.size) ℝ →ₗ[ℝ] ℝ) (D : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hD : 2 ≤ D) (hOne : L 1 = 1) (hPos : LocalCertificate L D 1 δ)
    (hRows : ∀ g ∈ covarianceEquations a m κ,
      LocalCertificate L D (g.toPoly a.size) δ ∧ LocalCertificate L D (-(g.toPoly a.size)) δ)
    (u : Fin a.dimension → ℝ) (hu : u ⬝ᵥ u = 1) :
    L (∑ i : Fin a.records, polynomialDirection (scoreDeviation a i) u ^ 2) ≤
      (m : ℝ) * (κ : ℝ) + (m : ℝ) * (δ * (a.dimension : ℝ) ^ 2 + δ * (a.dimension : ℝ) ^ 3) := by
  let g (ij : Fin a.dimension × Fin a.dimension) :=
    (scoreCovarianceRow a m κ ij.1 ij.2).toPoly a.size
  let v (ij : Fin a.dimension × Fin a.dimension) := u ij.1 * u ij.2
  have hRows' (ij : Fin a.dimension × Fin a.dimension) :=
    hRows _ (scoreCovarianceRow_mem a m κ ij.1 ij.2)
  have hAbs := weightedEquation_sq_abs g v 1 (fun ij => (hRows' ij).1) (fun ij => (hRows' ij).2) (by
    intro ij
    simp only [totalDegree_one, mul_zero, add_zero]
    exact (covarianceRow_degree a m κ ij.1 ij.2).trans hD)
  simp only [one_pow, mul_one, coeffNorm_one] at hAbs
  have hu₁ (i : Fin a.dimension) : |u i| ≤ 1 := by
    rw [← Real.sqrt_one, ← hu, ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    rw [ListDecoding.PSDRepair.dot_self_eq_sum]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)
  have hSum : (∑ ij, |v ij|) ≤ (a.dimension : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin a.dimension × Fin a.dimension, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro ij _
        unfold v
        rw [abs_mul]
        simpa only [one_mul] using mul_le_mul (hu₁ ij.1) (hu₁ ij.2) (abs_nonneg _) zero_le_one
      _ = _ := by simp [pow_two]
  have hBound := hAbs.trans (mul_le_mul_of_nonneg_left hSum hδ)
  rw [Fintype.sum_prod_type] at hBound
  change |L (∑ i, ∑ j, C (u i * u j) * (scoreCovarianceRow a m κ i j).toPoly a.size)| ≤ _ at hBound
  rw [covarianceRow_direction a m κ u hu] at hBound
  let P := ∑ i : Fin a.records, polynomialDirection (scoreDeviation a i) u ^ 2
  let U (k : Fin a.dimension) := polynomialDirection (fun j => scoreCovarianceFactor a j k) u
  have hLocal (k : Fin a.dimension) : -(δ * (a.dimension : ℝ) ^ 2) ≤ L (U k ^ 2) := by
    have hD₁ := polynomialDirection_degree (fun j => scoreCovarianceFactor a j k) u
      (b := 1) (by intro j; simp [scoreCovarianceFactor])
    have hN := polynomialDirection_norm (fun j => scoreCovarianceFactor a j k) u
      (B := 1) (by intro j; simp [scoreCovarianceFactor])
    rw [hu, Real.sqrt_one, mul_one, mul_one] at hN
    have h := decoder_local_square_lower (p := U k) hδ hPos (by
      simp only [totalDegree_one]
      change (U k).totalDegree ≤ 1 at hD₁
      omega)
    rw [one_mul] at h
    change coeffNorm1 (U k) ≤ _ at hN
    have hn := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (coeffNorm1_nonneg _) hN 2) hδ
    linarith only [h, hn]
  have hGram : -(δ * (a.dimension : ℝ) ^ 3) ≤ L (∑ k, U k ^ 2) := by
    rw [map_sum]
    have h := Finset.sum_le_sum (s := Finset.univ) fun k _ => hLocal k
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    linarith only [h]
  have hConst : L (C (κ : ℝ)) = (κ : ℝ) := by
    rw [← mul_one (C (κ : ℝ)), C_mul', map_smul, hOne, smul_eq_mul, mul_one]
  change |L (C (κ : ℝ) - C ((m : ℝ)⁻¹) * P - ∑ k, U k ^ 2)| ≤ _ at hBound
  simp only [map_sub, hConst, C_mul', map_smul, smul_eq_mul] at hBound
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hM := mul_le_mul_of_nonneg_left (abs_le.mp hBound).1 hm'.le
  have hInv : (m : ℝ) * ((κ : ℝ) - (m : ℝ)⁻¹ * L P - L (∑ k, U k ^ 2)) =
    (m : ℝ) * (κ : ℝ) - L P - (m : ℝ) * L (∑ k, U k ^ 2) := by field_simp
  rw [hInv] at hM
  change L P ≤ _
  linarith only [hM, mul_le_mul_of_nonneg_left hGram hm'.le]

end ListDecoding.RawCertificate
