module

public import ListDecoding.CertificateVariance
public import ListDecoding.CertificateWeightVariance

/-! Directional variance domination from the concrete raw agreement rows. -/

@[expose] public section

open Matrix MvPolynomial SoS
open ListDecoding.CertificateMomentMatrices ListDecoding.CertificateMomentFacts
open ListDecoding.CertificateTraceIntegration ListDecoding.CertificateVariance ListDecoding.PSDRepair
open scoped BigOperators

namespace ListDecoding.RawCertificate

theorem polynomialDirection_residualVector {σ : Type*} {n d : ℕ}
    (w : Fin n → MvPolynomial σ ℝ) (z : Fin n → Fin d → MvPolynomial σ ℝ)
    (m : ℝ) (u : Fin d → ℝ) :
    polynomialDirection (residualVector w z m) u =
      C m⁻¹ * ∑ i, w i * polynomialDirection (z i) u := by
  unfold polynomialDirection residualVector
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

set_option maxHeartbeats 3000000 in
/-- The unshifted variance domination from the concrete lower-cardinality
and coordinate agreement rows, with the normalized slack absorbed. -/
theorem scoreVariance_direction_of_local (a : Layout) (data : ℕ → ℕ → ℚ) (m : ℚ)
    (L : MvPolynomial (Fin a.size) ℝ →ₗ[ℝ] ℝ) (D : ℕ)
    {δ c k A e : ℝ} (hA : 2 ≤ A) (hn : (a.records : ℝ) ≤ A) (hd : (a.dimension : ℝ) ≤ A)
    (hm : 1 ≤ (m : ℝ)) (hmA : (m : ℝ) ≤ A) (hk₀ : 0 ≤ k) (hk : k ≤ (m : ℝ))
    (hδ : 0 ≤ δ) (hc₀ : 0 ≤ c) (hc : c ≤ δ * A ^ 2)
    (hE : δ * A ^ 16 ≤ e) (hD : 8 ≤ D)
    (hX : ∀ i : Fin a.records, ∑ j : Fin a.dimension, (data i j : ℝ) ^ 2 ≤ A ^ 2)
    (hPos : LocalCertificate L D 1 δ)
    (hCard : LocalCertificate L D ((∑ i, scoreWeight a i) - C k) c)
    (hAgree : ∀ g ∈ agreementEquations a data,
      LocalCertificate L D (g.toPoly a.size) δ ∧ LocalCertificate L D (-(g.toPoly a.size)) δ)
    (u : Fin a.dimension → ℝ) (hu : u ⬝ᵥ u = 1) :
    let W := weightMoment L (scoreWeightIndex a)
    let M := secondMoment L (scoreMean a)
    let Xi := secondMoment L (residualVector (scoreWeight a) (scoreDeviation a) (m : ℝ))
    let X := scoreDataMatrix a data
    (k / (m : ℝ)) ^ 2 * quad M u ≤
      2 * quad Xi u + 2 * ((m : ℝ) ^ 2)⁻¹ * quad (X * W * Xᵀ) u + e := by
  let w := scoreWeight a
  let Y := fun i => polynomialDirection (scoreRecord a i) u
  let y := polynomialDirection (scoreMean a) u
  let v := (scoreDataMatrix a data)ᵀ *ᵥ u
  let S := ∑ i, w i
  let U := S * y
  let q := ∑ i, w i * (y - Y i)
  let b := ∑ i, w i * C (v i)
  let ε := δ * A
  let D' := D - 2
  have hA₀ : 0 ≤ A := by positivity
  have hm₀ : (0 : ℝ) < m := by positivity
  have hδε : δ ≤ ε := by
    unfold ε
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ A by linarith) hδ
    simpa only [mul_one] using h
  have hε₀ : 0 ≤ ε := by unfold ε; positivity
  have hwd (i : Fin a.records) : (w i).totalDegree ≤ 1 := by simp [w, scoreWeight]
  have hwB (i : Fin a.records) : coeffNorm1 (w i) ≤ 1 := by simp [w, scoreWeight]
  have hYd (i : Fin a.records) : (Y i).totalDegree ≤ 1 :=
    polynomialDirection_degree _ _ (fun j => by simp [scoreRecord])
  have hyd : y.totalDegree ≤ 1 :=
    polynomialDirection_degree _ _ (fun j => by simp [scoreMean])
  have hAgreement (i : Fin a.records) :
      LocalCertificate L D' (w i * (Y i - C (v i))) ε ∧
      LocalCertificate L D' (-(w i * (Y i - C (v i)))) ε := by
    have h := scoreAgreement_direction a data L D D' hδ (by unfold D'; omega) hAgree i u hu
    have hv : v i = ∑ j : Fin a.dimension, (data i j : ℝ) * u j :=
      scoreDataMatrix_projection a data u i
    change LocalCertificate L D' (w i * (Y i - C (v i))) ε ∧
      LocalCertificate L D' (-(w i * (Y i - C (v i)))) ε
    rw [hv]
    have hδD := mul_le_mul_of_nonneg_left hd hδ
    exact ⟨h.1.relax le_rfl hδD, h.2.relax le_rfl hδD⟩
  have hDir := momentDecomposition_of_local hε₀ hc₀ hk₀ (by unfold D'; omega) w Y y v hwd hYd hyd
    (hPos.relax (by unfold D'; omega) hδε) (hCard.relax (by unfold D'; omega) le_rfl)
    (fun i => (hAgreement i).1) (fun i => (hAgreement i).2)
  let defect := ε * (coeffNorm1 ((S - C k) * y) ^ 2 +
    (a.records : ℝ) * (coeffNorm1 (U + (q + b)) ^ 2 + 1) + coeffNorm1 (q - b) ^ 2) +
    2 * k * c * coeffNorm1 y ^ 2
  change k ^ 2 * L (y ^ 2) ≤ 2 * L (q ^ 2) + 2 * L (b ^ 2) + defect at hDir
  have hyB : coeffNorm1 y ≤ A := by
    have h := polynomialDirection_norm (scoreMean a) u (B := 1) (by intro i; simp [scoreMean])
    rw [hu, Real.sqrt_one, mul_one, mul_one] at h
    exact h.trans hd
  have hYB (i : Fin a.records) : coeffNorm1 (Y i) ≤ A := by
    have h := polynomialDirection_norm (scoreRecord a i) u (B := 1) (by intro i; simp [scoreRecord])
    rw [hu, Real.sqrt_one, mul_one, mul_one] at h
    exact h.trans hd
  have hS : coeffNorm1 S ≤ A := by
    have h := coeffNorm1_sum_le_card_mul Finset.univ w (fun i _ => hwB i)
    simp only [Finset.card_univ, Fintype.card_fin, mul_one] at h
    exact h.trans hn
  have hA₂ : 2 * A ≤ A ^ 2 := by simpa only [pow_two] using mul_le_mul_of_nonneg_right hA hA₀
  have hU : coeffNorm1 U ≤ A ^ 2 := by
    simpa only [pow_two] using coeffNorm1_mul_le_of_le hS hyB
  have hQ : coeffNorm1 q ≤ A ^ 3 := by
    have hN (i : Fin a.records) (_ : i ∈ Finset.univ) : coeffNorm1 (w i * (y - Y i)) ≤ A ^ 2 := by
      have hBounds : coeffNorm1 (y - Y i) ≤ A ^ 2 :=
        (coeffNorm1_sub_le_of_le hyB (hYB i)).trans (by linarith only [hA₂])
      simpa only [one_mul] using coeffNorm1_mul_le_of_le (hwB i) hBounds
    have hh := coeffNorm1_sum_le_card_mul Finset.univ (fun i => w i * (y - Y i)) hN
    simp only [Finset.card_univ, Fintype.card_fin] at hh
    have h := hh.trans (mul_le_mul_of_nonneg_right hn (sq_nonneg _))
    exact h.trans_eq (by ring)
  have hB : coeffNorm1 b ≤ A ^ 3 := by
    have hN (i : Fin a.records) (_ : i ∈ Finset.univ) : coeffNorm1 (w i * C (v i)) ≤ A ^ 2 := by
      have hv := scoreDataMatrix_projection_abs_le a data u hu hA₀ hd hX i
      rw [← coeffNorm1_C (σ := Fin a.size)] at hv
      simpa only [one_mul] using coeffNorm1_mul_le_of_le (hwB i) hv
    have hh := coeffNorm1_sum_le_card_mul Finset.univ (fun i => w i * C (v i)) hN
    simp only [Finset.card_univ, Fintype.card_fin] at hh
    have h := hh.trans (mul_le_mul_of_nonneg_right hn (sq_nonneg _))
    exact h.trans_eq (by ring)
  have hCount : coeffNorm1 ((S - C k) * y) ≤ A ^ 3 := by
    have hkA := hk.trans hmA
    have hC : coeffNorm1 (C k : MvPolynomial (Fin a.size) ℝ) ≤ A := by
      rwa [coeffNorm1_C, abs_of_nonneg hk₀]
    have hSC : coeffNorm1 (S - C k) ≤ A ^ 2 :=
      (coeffNorm1_sub_le_of_le hS hC).trans (by linarith only [hA₂])
    exact (coeffNorm1_mul_le_of_le hSC hyB).trans_eq (by ring)
  have hCenter : coeffNorm1 (U + (q + b)) ≤ A ^ 5 := by
    have h := coeffNorm1_add_le_of_le hU (coeffNorm1_add_le_of_le hQ hB)
    have h2 := mul_le_mul_of_nonneg_right hA₂ hA₀
    have h4 : (3 : ℝ) ≤ A ^ 2 := by nlinarith only [hA, sq_nonneg (A - 2)]
    have hM := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ A ^ 3)
    have hA23 := pow_le_pow_right₀ (by linarith : 1 ≤ A) (by decide : 2 ≤ 3)
    nlinarith only [h, hM, hA23]
  have hDiff : coeffNorm1 (q - b) ≤ A ^ 4 := by
    have h := coeffNorm1_sub_le_of_le hQ hB
    have hh := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ A ^ 3)
    nlinarith only [h, hh]
  have hA₁ : 1 ≤ A := by linarith
  have hSmall {i j : ℕ} (h : i ≤ j) : δ * A ^ i ≤ δ * A ^ j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA₁ h) hδ
  have hδ12 : defect ≤ 5 * (δ * A ^ 12) := by
    have h1 : ε * coeffNorm1 ((S - C k) * y) ^ 2 ≤ δ * A ^ 7 := by
      calc _ ≤ ε * (A ^ 3) ^ 2 := by gcongr
           _ = _ := by unfold ε; ring
    have h2 : ε * (a.records : ℝ) * coeffNorm1 (U + (q + b)) ^ 2 ≤ δ * A ^ 12 := by
      calc _ ≤ ε * A * (A ^ 5) ^ 2 := by gcongr
           _ = _ := by unfold ε; ring
    have h3 : ε * (a.records : ℝ) ≤ δ * A ^ 2 := by
      calc _ ≤ ε * A := by gcongr
           _ = _ := by unfold ε; ring
    have h4 : ε * coeffNorm1 (q - b) ^ 2 ≤ δ * A ^ 9 := by
      calc _ ≤ ε * (A ^ 4) ^ 2 := by gcongr
           _ = _ := by unfold ε; ring
    have h5 : 2 * k * c * coeffNorm1 y ^ 2 ≤ δ * A ^ 6 := by
      have hkA := hk.trans hmA
      calc _ ≤ A * A * (δ * A ^ 2) * A ^ 2 := by gcongr
           _ = _ := by ring
    unfold defect
    linarith only [h1.trans (hSmall (j := 12) (by decide)), h2, h3.trans (hSmall (j := 12) (by decide)),
      h4.trans (hSmall (j := 12) (by decide)), h5.trans (hSmall (j := 12) (by decide))]
  have hDefect : defect ≤ e := by
    have h5 : (5 : ℝ) ≤ A ^ 4 := by
      calc _ ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
           _ ≤ _ := pow_le_pow_left₀ (by norm_num) hA _
    calc
      _ ≤ 5 * (δ * A ^ 12) := hδ12
      _ ≤ A ^ 4 * (δ * A ^ 12) := by gcongr
      _ = δ * A ^ 16 := by ring
      _ ≤ _ := hE
  have hXi : polynomialDirection (residualVector w (scoreDeviation a) (m : ℝ)) u = -(C ((m : ℝ)⁻¹) * q) := by
    rw [polynomialDirection_residualVector]
    simp_rw [scoreDirection_deviation, show ∀ i, polynomialDirection (scoreRecord a i) u = Y i by intro i; rfl]
    unfold q y
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hXiQ : quad (secondMoment L (residualVector w (scoreDeviation a) (m : ℝ))) u =
      ((m : ℝ) ^ 2)⁻¹ * L (q ^ 2) := by
    rw [secondMoment_quad, hXi, neg_sq, mul_pow, ← C_pow, C_mul', map_smul, smul_eq_mul, inv_pow]
  have hDataQ : quad (scoreDataMatrix a data * weightMoment L (scoreWeightIndex a) *
      (scoreDataMatrix a data)ᵀ) u = L (b ^ 2) := by
    rw [quad_congr]
    change quad (secondMoment L w) v = L (b ^ 2)
    rw [secondMoment_quad]
    congr 2
    unfold polynomialDirection b
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hmSq : 0 < (m : ℝ) ^ 2 := by positivity
  have hE₀ : 0 ≤ e := (by positivity : 0 ≤ δ * A ^ 16).trans hE
  have hD2 : defect ≤ (m : ℝ) ^ 2 * e :=
    hDefect.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hm) hE₀)
  dsimp only
  rw [hXiQ, hDataQ, secondMoment_quad]
  change (k / (m : ℝ)) ^ 2 * L (y ^ 2) ≤
    2 * (((m : ℝ) ^ 2)⁻¹ * L (q ^ 2)) + 2 * ((m : ℝ) ^ 2)⁻¹ * L (b ^ 2) + e
  apply (mul_le_mul_iff_of_pos_right hmSq).mp
  have hScale : (k / (m : ℝ)) ^ 2 * L (y ^ 2) * (m : ℝ) ^ 2 = k ^ 2 * L (y ^ 2) := by
    field_simp
  have hScale' (x : ℝ) : (2 * ((m : ℝ) ^ 2)⁻¹ * x) * (m : ℝ) ^ 2 = 2 * x := by
    field_simp
  rw [← mul_assoc 2, hScale, add_mul, add_mul, hScale', hScale']
  linarith only [hDir, hD2]

end ListDecoding.RawCertificate
