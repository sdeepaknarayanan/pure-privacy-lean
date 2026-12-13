module

public import ListDecoding.CertificateLocalRows
public import ListDecoding.CertificateCovarianceRows

/-! The fourth weight-moment inequality from actual raw covariance and agreement rows. -/

@[expose] public section

open Matrix MvPolynomial SoS
open ListDecoding.CertificateMomentFacts ListDecoding.CertificateMomentMatrices
open scoped BigOperators

namespace ListDecoding.RawCertificate

private theorem sum_le_count_mul {n : ℕ} (f : Fin n → ℝ) (x : ℝ) (h : ∀ i, f i ≤ x) :
    (∑ i, f i) ≤ (n : ℝ) * x := by
  calc
    _ ≤ ∑ _ : Fin n, x := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp [nsmul_eq_mul]

theorem scoreDataMatrix_projection_abs_le (a : Layout) (data : ℕ → ℕ → ℚ)
    (u : Fin a.dimension → ℝ) (hu : u ⬝ᵥ u = 1)
    {A : ℝ} (hA : 0 ≤ A) (hd : (a.dimension : ℝ) ≤ A)
    (hX : ∀ i : Fin a.records, ∑ j : Fin a.dimension, (data i j : ℝ) ^ 2 ≤ A ^ 2)
    (i : Fin a.records) : |((scoreDataMatrix a data)ᵀ *ᵥ u) i| ≤ A ^ 2 := by
  rw [scoreDataMatrix_projection]
  have hu₁ (j : Fin a.dimension) : |u j| ≤ 1 := by
    rw [← Real.sqrt_one, ← hu, ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    rw [ListDecoding.PSDRepair.dot_self_eq_sum]
    exact Finset.single_le_sum (fun l _ => sq_nonneg (u l)) (Finset.mem_univ j)
  have hX' (j : Fin a.dimension) : |(data i j : ℝ)| ≤ A := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hA]
    apply Real.sqrt_le_sqrt
    exact (Finset.single_le_sum (f := fun l : Fin a.dimension => (data i l : ℝ) ^ 2)
      (fun l _ => sq_nonneg _) (Finset.mem_univ j)).trans (hX i)
  calc
    _ ≤ ∑ j : Fin a.dimension, |(data i j : ℝ) * u j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ (a.dimension : ℝ) * A := sum_le_count_mul _ _ (fun j => by
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul (hX' j) (hu₁ j) (abs_nonneg _) hA)
    _ ≤ A ^ 2 := by simpa only [pow_two] using mul_le_mul_of_nonneg_right hd hA

set_option maxHeartbeats 2000000 in
/-- The raw agreement, Booleanity, cardinality and covariance rows give W4
with an explicit polynomial envelope for the local residual. -/
theorem scoreWeightCovariance_of_local (a : Layout) (data : ℕ → ℕ → ℚ) (m κ : ℚ)
    (L : MvPolynomial (Fin a.size) ℝ →ₗ[ℝ] ℝ) (D : ℕ) {δ c A e : ℝ}
    (hA : 2 ≤ A) (hn : (a.records : ℝ) ≤ A) (hd : (a.dimension : ℝ) ≤ A)
    (hm : 1 ≤ (m : ℝ)) (hmA : (m : ℝ) ≤ A)
    (hδ : 0 ≤ δ) (hc : 0 ≤ c) (hcA : c ≤ δ * A ^ 2)
    (hE : δ * A ^ 20 ≤ e) (hD : 10 ≤ D) (hOne : L 1 = 1)
    (hX : ∀ i : Fin a.records, ∑ j : Fin a.dimension, (data i j : ℝ) ^ 2 ≤ A ^ 2)
    (hPos : LocalCertificate L D 1 δ)
    (hCard : LocalCertificate L D (C (m : ℝ) - ∑ i, scoreWeight a i) c)
    (hBool : ∀ i, LocalCertificate L D (scoreWeight a i ^ 2 - scoreWeight a i) δ)
    (hBool' : ∀ i, LocalCertificate L D (-(scoreWeight a i ^ 2 - scoreWeight a i)) δ)
    (hCompl : ∀ i, LocalCertificate L D (1 - scoreWeight a i) δ)
    (hAgree : ∀ g ∈ agreementEquations a data,
      LocalCertificate L D (g.toPoly a.size) δ ∧ LocalCertificate L D (-(g.toPoly a.size)) δ)
    (hCov : ∀ g ∈ covarianceEquations a m κ,
      LocalCertificate L D (g.toPoly a.size) δ ∧ LocalCertificate L D (-(g.toPoly a.size)) δ)
    (u : Fin a.dimension → ℝ) (hu : u ⬝ᵥ u = 1) :
    let W := weightMoment L (scoreWeightIndex a)
    let X := scoreDataMatrix a data
    (1 / (2 * (m : ℝ) ^ 2)) * (∑ i, ∑ l, W i l *
      ((Xᵀ *ᵥ u) i - (Xᵀ *ᵥ u) l) ^ 2) ≤ (κ : ℝ) + e := by
  let w := scoreWeightIndex a
  let p := scoreWeight a
  let y := polynomialDirection (scoreMean a) u
  let z := fun i => polynomialDirection (scoreDeviation a i) u
  let value := (scoreDataMatrix a data)ᵀ *ᵥ u
  let S := ∑ i, p i
  let ε := δ * A
  let D' := D - 2
  have hA₀ : 0 ≤ A := by positivity
  have hA₁ : 1 ≤ A := by linarith
  have hm₀ : (0 : ℝ) < m := by positivity
  have hmQ : 0 < m := by exact_mod_cast hm₀
  have hδε : δ ≤ ε := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hA₁ hδ
  have hε₀ : 0 ≤ ε := by unfold ε; positivity
  have hv (i : Fin a.records) : |value i| ≤ A ^ 2 :=
    scoreDataMatrix_projection_abs_le a data u hu hA₀ hd hX i
  have hyD : y.totalDegree ≤ 1 :=
    polynomialDirection_degree _ _ (fun j => by simp [scoreMean])
  have hzD (i : Fin a.records) : (z i).totalDegree ≤ 1 :=
    polynomialDirection_degree _ _ (scoreDeviation_degree a i)
  have hzB (i : Fin a.records) : coeffNorm1 (z i) ≤ A ^ 2 := by
    have h := polynomialDirection_norm (scoreDeviation a i) u (scoreDeviation_norm a i)
    rw [hu, Real.sqrt_one, one_mul] at h
    exact h.trans (by
      simpa only [pow_two] using mul_le_mul hd hA (by norm_num : (0 : ℝ) ≤ 2) hA₀)
  have hCov' : L (∑ i, z i ^ 2) ≤ (m : ℝ) * (κ : ℝ) + δ * A ^ 5 := by
    have hBudget : (m : ℝ) * (δ * (a.dimension : ℝ) ^ 2 + δ * (a.dimension : ℝ) ^ 3) ≤
        δ * A ^ 5 := by
      calc
        _ ≤ A * (δ * A ^ 2 + δ * A ^ 3) := by gcongr
        _ ≤ A * (δ * A ^ 3 + δ * A ^ 3) := by
          have hh := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA₁ (by decide : 2 ≤ 3)) hδ
          exact mul_le_mul_of_nonneg_left (add_le_add hh le_rfl) hA₀
        _ ≤ A * (A * (δ * A ^ 3)) := by
          rw [← two_mul]
          gcongr
        _ = _ := by ring
    exact (scoreCovariance_sum_le a m κ hmQ L D hδ (by omega) hOne hPos hCov u hu).trans
      (add_le_add le_rfl hBudget)
  have hAgree' (i : Fin a.records) :
      LocalCertificate L D' (p i * (z i + y - C (value i))) ε ∧
      LocalCertificate L D' (-(p i * (z i + y - C (value i)))) ε := by
    have h := scoreAgreement_direction a data L D D' hδ (by unfold D'; omega) hAgree i u hu
    have hEq : z i + y = polynomialDirection (scoreRecord a i) u := by
      unfold z y
      rw [scoreDirection_deviation, sub_add_cancel]
    have hval : value i = ∑ j : Fin a.dimension, (data i j : ℝ) * u j :=
      scoreDataMatrix_projection a data u i
    rw [hEq, hval]
    have hdδ := mul_le_mul_of_nonneg_left hd hδ
    exact ⟨h.1.relax le_rfl hdδ, h.2.relax le_rfl hdδ⟩
  have hRaw := weightMoment_pairVariance_le L w z y value hm₀ hε₀ hc (by unfold D'; omega)
    hzD hyD (hPos.relax (by unfold D'; omega) hδε) (hCard.relax (by unfold D'; omega) le_rfl)
    (fun i => (hBool i).relax (by unfold D'; omega) hδε)
    (fun i => (hBool' i).relax (by unfold D'; omega) hδε)
    (fun i => (hCompl i).relax (by unfold D'; omega) hδε)
    (fun i => (hAgree' i).1) (fun i => (hAgree' i).2) hCov'
  let f := fun i j => C (value i - value j) + (z i - z j)
  let ePair := ∑ i, ∑ j, (ε * (coeffNorm1 (p i * f i j) ^ 2 + 1) +
    ε * (coeffNorm1 (p j * f i j) ^ 2 + 1))
  let eCard := ∑ i, (c * coeffNorm1 (p i * z i) ^ 2 +
    ε * (coeffNorm1 ((C (m : ℝ) - S) * z i ^ 2) ^ 2 + 1))
  let eDrop := ∑ i, ε * coeffNorm1 (z i) ^ 2
  let eSquare := ε * coeffNorm1 (∑ i, p i * z i) ^ 2
  have hRpow {i j : ℕ} (h : i ≤ j) : δ * A ^ i ≤ δ * A ^ j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA₁ h) hδ
  have hfB (i j : Fin a.records) : coeffNorm1 (f i j) ≤ A ^ 4 := by
    have hh := coeffNorm1_add_le (C (value i - value j)) (z i - z j)
    rw [coeffNorm1_C] at hh
    have h1 := abs_sub (value i) (value j)
    have h2 := coeffNorm1_sub_le (z i) (z j)
    have h4 : (4 : ℝ) ≤ A ^ 2 := by nlinarith only [hA, sq_nonneg (A - 2)]
    have hB := mul_le_mul_of_nonneg_right h4 (sq_nonneg A)
    change coeffNorm1 (C (value i - value j) + (z i - z j)) ≤ _
    nlinarith only [hh, h1, h2, hv i, hv j, hzB i, hzB j, hB]
  have hpB (i : Fin a.records) : coeffNorm1 (p i) ≤ 1 := by simp [p, scoreWeight]
  have hSD : coeffNorm1 S ≤ A := by
    unfold S
    have hh : coeffNorm1 (∑ i, p i) ≤ (a.records : ℝ) := by
      simpa only [Finset.card_univ, Fintype.card_fin, mul_one] using
        coeffNorm1_sum_le_card_mul Finset.univ p (fun i _ => hpB i)
    exact hh.trans hn
  have hSubset : coeffNorm1 (C (m : ℝ) - S) ≤ A ^ 2 := by
    have hh := coeffNorm1_sub_le (C (m : ℝ)) S
    rw [coeffNorm1_C, abs_of_pos hm₀] at hh
    have hA₂ := mul_le_mul_of_nonneg_right hA hA₀
    nlinarith only [hh, hSD, hmA, hA₂]
  have hPair : ePair ≤ δ * A ^ 13 := by
    have h1 (i j : Fin a.records) :
        ε * (coeffNorm1 (p i * f i j) ^ 2 + 1) ≤ δ * A ^ 10 := by
      have hn : coeffNorm1 (p i * f i j) ≤ A ^ 4 := by
        simpa only [one_mul] using coeffNorm1_mul_le_of_le (hpB i) (hfB i j)
      have hh := pow_le_pow_left₀ (coeffNorm1_nonneg _) hn 2
      rw [← pow_mul] at hh
      have h8 : 1 ≤ A ^ 8 := one_le_pow₀ hA₁
      calc
        _ ≤ ε * (A ^ 8 + A ^ 8) := by gcongr
        _ ≤ ε * (A * A ^ 8) := by rw [← two_mul]; gcongr
        _ = _ := by unfold ε; ring
    have h2 (i j : Fin a.records) :
        ε * (coeffNorm1 (p i * f i j) ^ 2 + 1) + ε * (coeffNorm1 (p j * f i j) ^ 2 + 1) ≤
          δ * A ^ 11 := by
      have hn : coeffNorm1 (p j * f i j) ≤ A ^ 4 := by
        simpa only [one_mul] using coeffNorm1_mul_le_of_le (hpB j) (hfB i j)
      have hh := pow_le_pow_left₀ (coeffNorm1_nonneg _) hn 2
      rw [← pow_mul] at hh
      have h8 : 1 ≤ A ^ 8 := one_le_pow₀ hA₁
      have h' : ε * (coeffNorm1 (p j * f i j) ^ 2 + 1) ≤ δ * A ^ 10 := by
        calc
          _ ≤ ε * (A ^ 8 + A ^ 8) := by gcongr
          _ ≤ ε * (A * A ^ 8) := by rw [← two_mul]; gcongr
          _ = _ := by unfold ε; ring
      calc
        _ ≤ 2 * (δ * A ^ 10) := by linarith only [h1 i j, h']
        _ ≤ A * (δ * A ^ 10) := by gcongr
        _ = _ := by ring
    unfold ePair
    calc
      _ ≤ (a.records : ℝ) * ((a.records : ℝ) * (δ * A ^ 11)) :=
        sum_le_count_mul _ _ (fun i => sum_le_count_mul _ _ (h2 i))
      _ ≤ A * (A * (δ * A ^ 11)) := by gcongr
      _ = _ := by ring
  have hCardE : eCard ≤ δ * A ^ 16 := by
    have hsum (i : Fin a.records) :
        c * coeffNorm1 (p i * z i) ^ 2 + ε * (coeffNorm1 ((C (m : ℝ) - S) * z i ^ 2) ^ 2 + 1) ≤
          δ * A ^ 15 := by
      have hn : coeffNorm1 (p i * z i) ≤ A ^ 2 := by
        simpa only [one_mul] using coeffNorm1_mul_le_of_le (hpB i) (hzB i)
      have hnn := coeffNorm1_mul_le_of_le hSubset (coeffNorm1_pow_le_of_le (hzB i) 2)
      have h1 := pow_le_pow_left₀ (coeffNorm1_nonneg _) hn 2
      have h2 := pow_le_pow_left₀ (coeffNorm1_nonneg _) hnn 2
      have h1' : c * coeffNorm1 (p i * z i) ^ 2 ≤ δ * A ^ 6 := by
        calc _ ≤ (δ * A ^ 2) * (A ^ 2) ^ 2 := by gcongr
             _ = _ := by ring
      have h2' : ε * (coeffNorm1 ((C (m : ℝ) - S) * z i ^ 2) ^ 2 + 1) ≤ δ * A ^ 14 := by
        have h12 : 1 ≤ A ^ 12 := one_le_pow₀ hA₁
        have h2'' : coeffNorm1 ((C (m : ℝ) - S) * z i ^ 2) ^ 2 ≤ A ^ 12 :=
          h2.trans_eq (by ring)
        calc
          _ ≤ ε * (A ^ 12 + A ^ 12) := by gcongr
          _ ≤ ε * (A * A ^ 12) := by rw [← two_mul]; gcongr
          _ = _ := by unfold ε; ring
      calc
        _ ≤ 2 * (δ * A ^ 14) := by linarith only [h1'.trans (hRpow (j := 14) (by decide)), h2']
        _ ≤ A * (δ * A ^ 14) := by gcongr
        _ = _ := by ring
    unfold eCard
    calc
      _ ≤ (a.records : ℝ) * (δ * A ^ 15) := sum_le_count_mul _ _ hsum
      _ ≤ A * (δ * A ^ 15) := by gcongr
      _ = _ := by ring
  have hDrop : eDrop ≤ δ * A ^ 6 := by
    unfold eDrop
    calc
      _ ≤ (a.records : ℝ) * (ε * (A ^ 2) ^ 2) := sum_le_count_mul _ _ (fun i => by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (coeffNorm1_nonneg _) (hzB i) 2) hε₀)
      _ ≤ A * (ε * (A ^ 2) ^ 2) := by gcongr
      _ = _ := by unfold ε; ring
  have hSquare : eSquare ≤ δ * A ^ 7 := by
    have hh := coeffNorm1_sum_le_card_mul Finset.univ (fun i => p i * z i) (b := A ^ 2)
      (fun i _ => by simpa only [one_mul] using coeffNorm1_mul_le_of_le (hpB i) (hzB i))
    simp only [Finset.card_univ, Fintype.card_fin] at hh
    have hn := hh.trans (mul_le_mul_of_nonneg_right hn (sq_nonneg _))
    unfold eSquare
    calc
      _ ≤ ε * (A * A ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (coeffNorm1_nonneg _) hn 2) hε₀
      _ = _ := by unfold ε; ring
  have hCovDrop : (m : ℝ) * (δ * A ^ 5 + eDrop) ≤ 2 * (δ * A ^ 16) := by
    calc
      _ ≤ A * (δ * A ^ 6 + δ * A ^ 6) := by
        exact mul_le_mul hmA (add_le_add (hRpow (by decide)) hDrop) (by unfold eDrop; positivity) hA₀
      _ = 2 * (δ * A ^ 7) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hRpow (by decide)) (by norm_num)
  have hNum : ePair + 2 * eCard + 2 * (m : ℝ) * (δ * A ^ 5 + eDrop) + 2 * eSquare ≤ δ * A ^ 20 := by
    have h9 : (9 : ℝ) ≤ A ^ 4 := by
      calc _ ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
           _ ≤ _ := pow_le_pow_left₀ (by norm_num) hA _
    calc
      _ ≤ 9 * (δ * A ^ 16) := by
        linarith only [hPair.trans (hRpow (j := 16) (by decide)), hCardE, hCovDrop,
          hSquare.trans (hRpow (j := 16) (by decide))]
      _ ≤ A ^ 4 * (δ * A ^ 16) := by gcongr
      _ = _ := by ring
  have hDen : 1 ≤ 2 * (m : ℝ) ^ 2 := by have h := one_le_pow₀ hm (n := 2); linarith only [h]
  have hE₀ : 0 ≤ e := (by positivity : 0 ≤ δ * A ^ 20).trans hE
  have hDiv : (ePair + 2 * eCard + 2 * (m : ℝ) * (δ * A ^ 5 + eDrop) + 2 * eSquare) /
      (2 * (m : ℝ) ^ 2) ≤ e := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (m : ℝ) ^ 2)).mpr
    exact hNum.trans (hE.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hDen hE₀))
  change (∑ i, ∑ j, weightMoment L w i j * (value i - value j) ^ 2) /
      (2 * (m : ℝ) ^ 2) ≤ (κ : ℝ) +
      (ePair + 2 * eCard + 2 * (m : ℝ) * (δ * A ^ 5 + eDrop) + 2 * eSquare) / (2 * (m : ℝ) ^ 2) at hRaw
  simpa only [div_eq_mul_inv, one_mul, mul_comm] using hRaw.trans (add_le_add le_rfl hDiv)

end ListDecoding.RawCertificate
