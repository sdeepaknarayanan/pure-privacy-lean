module

public import ListDecoding.CertificateMomentMatrices
public import ListDecoding.CertificateMomentFacts

/-! Readout of the mean radius and directional agreement rows. -/

@[expose] public section

open Matrix MvPolynomial SoS SoS.Solver
open ListDecoding.CertificateMomentMatrices ListDecoding.CertificateMomentFacts
open scoped BigOperators

namespace ListDecoding

theorem LocalCertificate.relax {σ : Type*} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    {D D' : ℕ} {g : MvPolynomial σ ℝ} {δ δ' : ℝ} (h : LocalCertificate L D g δ)
    (hD : D' ≤ D) (hδ : δ ≤ δ') : LocalCertificate L D' g δ' := by
  intro p hp
  exact (neg_le_neg (mul_le_mul_of_nonneg_right hδ (sq_nonneg _))).trans (h p (hp.trans hD))

namespace RawCertificate

/-- The selector indices in the concrete raw layout. -/
def scoreWeightIndex (a : Layout) (i : Fin a.records) : Fin a.size :=
  ⟨i, a.weight_lt_size i.isLt⟩

theorem scoreWeight_eq_X (a : Layout) (i : Fin a.records) : scoreWeight a i = X (scoreWeightIndex a i) :=
  rfl

/-- The data column matrix used in the score analysis. -/
noncomputable def scoreDataMatrix (a : Layout) (data : ℕ → ℕ → ℚ) :
    Matrix (Fin a.dimension) (Fin a.records) ℝ := fun j i => (data i j : ℝ)

theorem scoreDataMatrix_projection (a : Layout) (data : ℕ → ℕ → ℚ)
    (u : Fin a.dimension → ℝ) (i : Fin a.records) :
    ((scoreDataMatrix a data)ᵀ *ᵥ u) i = ∑ j : Fin a.dimension, (data i j : ℝ) * u j := rfl

private theorem sum_map_range' {β : Type*} [AddCommMonoid β] (n : ℕ) (f : ℕ → β) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  rw [Coords.sum_map_getElem]
  exact Fintype.sum_equiv (finCongr List.length_range) _ _ fun i => by simp

/-- Mean and record coordinates in the actual main solver layout. -/
noncomputable def scoreMean (a : Layout) (j : Fin a.dimension) : MvPolynomial (Fin a.size) ℝ :=
  X ⟨a.mean j, a.mean_lt_size j.isLt⟩

noncomputable def scoreRecord (a : Layout) (i : Fin a.records) (j : Fin a.dimension) :
    MvPolynomial (Fin a.size) ℝ := X ⟨a.y i j, a.y_lt_size i.isLt j.isLt⟩

theorem scoreDeviation_eq (a : Layout) (i : Fin a.records) (j : Fin a.dimension) :
    scoreDeviation a i j = scoreRecord a i j - scoreMean a j := rfl

theorem scoreDirection_deviation (a : Layout) (i : Fin a.records) (u : Fin a.dimension → ℝ) :
    polynomialDirection (scoreDeviation a i) u =
      polynomialDirection (scoreRecord a i) u - polynomialDirection (scoreMean a) u := by
  simp only [polynomialDirection, scoreDeviation_eq, mul_sub, Finset.sum_sub_distrib]

theorem scoreMean_radius (a : Layout) (R : ℚ) :
    (meanRadius a R).toPoly a.size = C ((R : ℝ) ^ 2) - ∑ j, scoreMean a j ^ 2 := by
  unfold meanRadius
  simp only [toPoly_sub, toPoly_constant, Rat.cast_pow, MaxCut.toPoly_flatMap, sum_map_range']
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [toPoly_pow]
  exact congrArg (fun t : MvPolynomial (Fin a.size) ℝ => t ^ 2) (toPoly_indeterminate
    (⟨a.mean j, a.mean_lt_size j.isLt⟩ : Fin a.size))

theorem scoreMean_trace_le (a : Layout) (R : ℚ) (L : MvPolynomial (Fin a.size) ℝ →ₗ[ℝ] ℝ)
    (D : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hD : 2 ≤ D) (hOne : L 1 = 1)
    (hRadius : LocalCertificate L D ((meanRadius a R).toPoly a.size) δ) :
    Matrix.trace (secondMoment L (scoreMean a)) ≤ (R : ℝ) ^ 2 + δ := by
  rw [scoreMean_radius] at hRadius
  have hDegree : (C ((R : ℝ) ^ 2) - ∑ j, scoreMean a j ^ 2).totalDegree ≤ 2 := by
    apply (totalDegree_sub _ _).trans
    apply max_le (by simp only [totalDegree_C, Nat.zero_le])
    apply totalDegree_finsetSum_le
    intro j _
    have h : (scoreMean a j).totalDegree ≤ 1 := by simp [scoreMean]
    exact totalDegree_pow_le_of_le 2 h
  have h := decoder_local_square_lower hδ hRadius (p := 1) (by simp only [totalDegree_one, mul_zero, add_zero]; omega)
  rw [one_pow, coeffNorm1_one, one_pow, mul_one, mul_one, map_sub] at h
  have hConst : L (C ((R : ℝ) ^ 2)) = (R : ℝ) ^ 2 := by
    rw [← mul_one (C ((R : ℝ) ^ 2)), C_mul', map_smul, hOne, smul_eq_mul, mul_one]
  rw [hConst] at h
  rw [secondMoment_trace]
  linarith only [h]

set_option maxHeartbeats 2000000 in
/-- Directional agreement follows from the finite coordinate rows. The loss
of two degrees covers the largest coordinate row, including cancellations. -/
theorem scoreAgreement_direction (a : Layout) (data : ℕ → ℕ → ℚ)
    (L : MvPolynomial (Fin a.size) ℝ →ₗ[ℝ] ℝ) (D D' : ℕ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hD : D' + 2 ≤ D)
    (hRows : ∀ g ∈ agreementEquations a data,
      LocalCertificate L D (g.toPoly a.size) δ ∧ LocalCertificate L D (-(g.toPoly a.size)) δ)
    (i : Fin a.records) (u : Fin a.dimension → ℝ) (hu : u ⬝ᵥ u = 1) :
    let q := scoreWeight a i * (polynomialDirection (scoreRecord a i) u -
      C (∑ j : Fin a.dimension, (data i j : ℝ) * u j))
    LocalCertificate L D' q (δ * (a.dimension : ℝ)) ∧
      LocalCertificate L D' (-q) (δ * (a.dimension : ℝ)) := by
  intro q
  let g (j : Fin a.dimension) := scoreWeight a i * (scoreRecord a i j - C (data i j : ℝ))
  have hG (j : Fin a.dimension) :
      LocalCertificate L D (g j) δ ∧ LocalCertificate L D (-g j) δ := by
    let row := mul a.size (indeterminate a.size i)
      (sub (constant a.size (data i j)) (indeterminate a.size (a.y i j)))
    have hmem : row ∈ agreementEquations a data := by
      unfold agreementEquations
      exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr i.isLt,
        List.mem_map.mpr ⟨j, List.mem_range.mpr j.isLt, rfl⟩⟩
    have h := hRows row hmem
    have hp : row.toPoly a.size = -g j := by
      unfold row g scoreWeight scoreRecord
      rw [toPoly_mul, toPoly_sub, toPoly_constant]
      rw [toPoly_indeterminate (⟨i, a.weight_lt_size i.isLt⟩ : Fin a.size),
        toPoly_indeterminate (⟨a.y i j, a.y_lt_size i.isLt j.isLt⟩ : Fin a.size)]
      ring
    rw [hp, neg_neg] at h
    exact ⟨h.2, h.1⟩
  have hGdeg (j : Fin a.dimension) : (g j).totalDegree ≤ 2 := by
    unfold g
    have hW : (scoreWeight a i).totalDegree ≤ 1 := by simp [scoreWeight]
    have hR : (scoreRecord a i j - C (data i j : ℝ)).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (by simp [scoreRecord])
    exact (totalDegree_mul _ _).trans (add_le_add hW hR)
  have hEq : q = ∑ j, C (u j) * g j := by
    unfold q g polynomialDirection
    rw [map_sum, mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp only [mul_sub, C_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hSum : (∑ j, |u j|) ≤ (a.dimension : ℝ) := by
    have h (j : Fin a.dimension) : |u j| ≤ 1 := by
      rw [← Real.sqrt_one, ← hu, ← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      rw [ListDecoding.PSDRepair.dot_self_eq_sum]
      exact Finset.single_le_sum (fun l _ => sq_nonneg (u l)) (Finset.mem_univ j)
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun j _ => h j)
  have hTest (f : MvPolynomial (Fin a.size) ℝ) (hf : 2 * f.totalDegree ≤ D') :
      |L (q * f ^ 2)| ≤ δ * (a.dimension : ℝ) * coeffNorm f ^ 2 := by
    rw [hEq]
    have h := weightedEquation_sq_abs g u f (fun j => (hG j).1) (fun j => (hG j).2)
      (fun j => by have hj := hGdeg j; omega)
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSum hδ) (sq_nonneg _))
  constructor
  · intro f hf
    exact (abs_le.mp (hTest f (by omega))).1
  · intro f hf
    rw [neg_mul, map_neg]
    linarith only [(abs_le.mp (hTest f (by omega))).2]

end RawCertificate
end ListDecoding
