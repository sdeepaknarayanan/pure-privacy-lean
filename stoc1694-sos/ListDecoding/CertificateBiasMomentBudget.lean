module

public import ListDecoding.CertificateBiasMoment
public import ListDecoding.CertificateBiasBudgets
public import ListDecoding.CertificateWeightVariance

/-! Public coefficient envelopes for the normalized A.64 high moment. -/

@[expose] public section

open Matrix MvPolynomial SoS
open ListDecoding.CertificateMomentMatrices ListDecoding.CertificateBiasMoment
open ListDecoding.CertificateUtility
open scoped BigOperators

namespace ListDecoding.RawCertificate

private theorem powerDifferenceMultiplier_norm {σ : Type*} (x q : MvPolynomial σ ℝ) (t : ℕ)
    {A : ℝ} (hA : 2 ≤ A) (ht : 1 ≤ t) (htA : (t : ℝ) ≤ A)
    (hx : coeffNorm1 x ≤ A ^ 4) (hq : coeffNorm1 q ≤ A ^ 4) :
    coeffNorm1 (powerDifferenceMultiplier x q t) ≤ A ^ (4 * t) := by
  unfold powerDifferenceMultiplier
  have hEach (i : ℕ) (hi : i ∈ Finset.range t) :
      coeffNorm1 (x ^ i * q ^ (t - 1 - i)) ≤ (A ^ 4) ^ (t - 1) := by
    have hi' := Finset.mem_range.mp hi
    refine (coeffNorm1_mul_le_of_le (coeffNorm1_pow_le_of_le hx i)
      (coeffNorm1_pow_le_of_le hq (t - 1 - i))).trans_eq ?_
    rw [← pow_add, show i + (t - 1 - i) = t - 1 by omega]
  have h := coeffNorm1_sum_le_card_mul (Finset.range t) (fun i => x ^ i * q ^ (t - 1 - i)) hEach
  rw [Finset.card_range] at h
  have hA₁ : 1 ≤ A := by linarith
  calc
    _ ≤ (t : ℝ) * (A ^ 4) ^ (t - 1) := h
    _ ≤ A * (A ^ 4) ^ (t - 1) := mul_le_mul_of_nonneg_right htA (by positivity)
    _ = A ^ (1 + 4 * (t - 1)) := by rw [← pow_mul, pow_add, pow_one]
    _ ≤ _ := pow_le_pow_right₀ hA₁ (by omega)

/-- One sample's numerical high-moment defect. -/
theorem localBiasMoment_defect_le {σ : Type*} (x q z : MvPolynomial σ ℝ) (k : ℕ)
    {A ε b : ℝ} (hA : 2 ≤ A) (hε : 0 ≤ ε) (htA : ((2 * k + 2 : ℕ) : ℝ) ≤ A)
    (hx : coeffNorm1 x ≤ A ^ 4) (hq : coeffNorm1 q ≤ A ^ 4)
    (hz : coeffNorm1 z ≤ A ^ 4) (hb : |b| ≤ A ^ 4) :
    let t := 2 * k + 2
    ε * (coeffNorm1 (powerDifferenceMultiplier x q t) ^ 2 + 1) +
      ε * (2 : ℝ) ^ (4 * (k + 1)) * (A ^ 4) ^ t +
      (2 : ℝ) ^ (2 * k + 1) * ε * (b ^ t + coeffNorm1 (z ^ (k + 1)) ^ 2) ≤
      ε * A ^ (10 * t) := by
  intro t
  have hA₀ : 0 ≤ A := by positivity
  have hA₁ : 1 ≤ A := by linarith
  have ht : 2 ≤ t := by unfold t; omega
  have hm := powerDifferenceMultiplier_norm x q t hA (by omega) htA hx hq
  have hM2 := pow_le_pow_left₀ (coeffNorm1_nonneg _) hm 2
  have hAgreement : ε * (coeffNorm1 (powerDifferenceMultiplier x q t) ^ 2 + 1) ≤
      ε * A ^ (8 * t + 1) := by
    have hh : coeffNorm1 (powerDifferenceMultiplier x q t) ^ 2 ≤ A ^ (8 * t) := by
      rw [← pow_mul, show 4 * t * 2 = 8 * t by omega] at hM2
      exact hM2
    have h1 : 1 ≤ A ^ (8 * t) := one_le_pow₀ hA₁
    calc
      _ ≤ ε * (A ^ (8 * t) + A ^ (8 * t)) := by gcongr
      _ ≤ ε * (A * A ^ (8 * t)) := by rw [← two_mul]; gcongr
      _ = _ := by rw [pow_succ']
  have hTriangle : ε * (2 : ℝ) ^ (4 * (k + 1)) * (A ^ 4) ^ t ≤ ε * A ^ (6 * t) := by
    have hExp : 4 * (k + 1) = 2 * t := by unfold t; omega
    calc
      _ ≤ ε * A ^ (2 * t) * (A ^ 4) ^ t := by rw [hExp]; gcongr
      _ = _ := by rw [← pow_mul, mul_assoc, ← pow_add]; congr 2; omega
  have hDrop : (2 : ℝ) ^ (2 * k + 1) * ε * (b ^ t + coeffNorm1 (z ^ (k + 1)) ^ 2) ≤
      ε * A ^ (5 * t + 1) := by
    have hCoefficient : (2 : ℝ) ^ (2 * k + 1) ≤ A ^ t :=
      (pow_le_pow_left₀ (by norm_num) hA _).trans (pow_le_pow_right₀ hA₁ (by unfold t; omega))
    have hZ := pow_le_pow_left₀ (coeffNorm1_nonneg _) (coeffNorm1_pow_le_of_le hz (k + 1)) 2
    rw [← pow_mul, ← pow_mul, show (k + 1) * 2 = t by unfold t; omega] at hZ
    have hB : b ^ t ≤ A ^ (4 * t) := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hb t
      rw [← abs_pow, ← pow_mul] at h
      exact (le_abs_self _).trans h
    have hNonneg : 0 ≤ b ^ t := by
      have hEven : Even t := ⟨k + 1, by unfold t; omega⟩
      exact hEven.pow_nonneg _
    calc
      _ ≤ A ^ t * ε * (A ^ (4 * t) + A ^ (4 * t)) := by gcongr
      _ ≤ A ^ t * ε * (A * A ^ (4 * t)) := by rw [← two_mul]; gcongr
      _ = _ := by
        rw [pow_succ, show 5 * t = t + 4 * t by omega, pow_add]
        ring
  have grow {i l : ℕ} (h : i ≤ l) : ε * A ^ i ≤ ε * A ^ l :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA₁ h) hε
  have h3 : (3 : ℝ) ≤ A ^ 2 := by nlinarith only [hA, sq_nonneg (A - 2)]
  calc
    _ ≤ 3 * (ε * A ^ (8 * t + 1)) := by
      linarith only [hAgreement, hTriangle.trans (grow (by omega : 6 * t ≤ 8 * t + 1)),
        hDrop.trans (grow (by omega : 5 * t + 1 ≤ 8 * t + 1))]
    _ ≤ A ^ 2 * (ε * A ^ (8 * t + 1)) := by gcongr
    _ = ε * A ^ (8 * t + 3) := by
      rw [show 8 * t + 3 = (8 * t + 1) + 2 by omega, pow_add]
      ring
    _ ≤ _ := grow (by omega)

set_option maxHeartbeats 3000000 in
/-- The normalized high-moment bound from the actual score rows and the
plausible mean's empirical moment test. -/
theorem scoreHighMoment_of_local (a : Layout) (data : ℕ → ℕ → ℚ)
    (m cap gramScale : ℚ) (k C₀ D : ℕ) (hOrder : a.order = 2 * k + 2)
    (L : MvPolynomial (Fin a.size) ℝ →ₗ[ℝ] ℝ) {α j δ A e : ℝ}
    (hα : 0 < α) (hA : 2 ≤ A) (hN : (a.records : ℝ) ≤ A) (hd : (a.dimension : ℝ) + 1 ≤ A)
    (hT : (a.order : ℝ) ≤ A) (hm : 1 ≤ (m : ℝ)) (hmA : (m : ℝ) ≤ A)
    (hδ : 0 ≤ δ) (he : δ * A ^ ((C₀ + 20) * a.order) ≤ e)
    (_hcap₀ : (0 : ℝ) ≤ cap)
    (hcap : (cap : ℝ) ≤ (a.order : ℝ) ^ ((a.order : ℝ) / 2) * α ^ (1 - j))
    (hG₀ : 0 ≤ gramScale) (hG : (gramScale : ℝ) ≤ A ^ (C₀ * a.order))
    (hD : 6 * a.order ≤ D) (hOne : L 1 = 1) (hPos : LocalCertificate L D 1 δ)
    (hSelect : ∀ i, LocalCertificate L D (scoreWeight a i) δ)
    (hCompl : ∀ i, LocalCertificate L D (1 - scoreWeight a i) δ)
    (hAgree : ∀ g ∈ agreementEquations a data,
      LocalCertificate L D (g.toPoly a.size) δ ∧ LocalCertificate L D (-(g.toPoly a.size)) δ)
    (hRows : ∀ g ∈ momentEquations a m cap gramScale,
      LocalCertificate L D (g.toPoly a.size) δ ∧ LocalCertificate L D (-(g.toPoly a.size)) δ)
    (hX : ∀ i : Fin a.records, ∑ l : Fin a.dimension, (data i l : ℝ) ^ 2 ≤ A ^ 2)
    (I : Finset (Fin a.records)) (hI : (I.card : ℝ) = (m : ℝ))
    (hOverlap : α / 2 < L (∑ i ∈ I, scoreWeight a i) / (m : ℝ))
    (y u : Fin a.dimension → ℝ) (hu : u ⬝ᵥ u = 1) (hy : ∑ l, (y l) ^ 2 ≤ A ^ 2)
    (hEmp : (∑ i ∈ I, (((scoreDataMatrix a data)ᵀ *ᵥ u) i - y ⬝ᵥ u) ^ a.order) ≤
      (m : ℝ) * (cap : ℝ)) :
    let L' := decoderConditionedFunctional L (∑ i ∈ I, scoreWeight a i)
    L' ((polynomialDirection (scoreMean a) u - C (y ⬝ᵥ u)) ^ a.order) ≤
      normalizedMomentCap α a.order j + 2 * e / α := by
  let t := a.order
  let w := scoreWeightIndex a
  let Y := polynomialDirection (scoreMean a) u
  let a₀ := y ⬝ᵥ u
  let x := Y - C a₀
  let z := fun i => polynomialDirection (scoreDeviation a i) u
  let value := (scoreDataMatrix a data)ᵀ *ᵥ u
  let b := fun i => value i - a₀
  let S := ∑ i ∈ I, scoreWeight a i
  let ε := δ * A
  let D' := D - 2
  let Γ := δ * A ^ ((C₀ + 8) * t)
  let B := A ^ 4
  have ht : 2 ≤ a.order := by omega
  have hm₀ : (0 : ℝ) < m := by positivity
  have hmQ : 0 < m := by exact_mod_cast hm₀
  have hA₀ : 0 ≤ A := by positivity
  have hA₁ : 1 ≤ A := by linarith
  have he₀ : 0 ≤ e := (by positivity : 0 ≤ δ * A ^ ((C₀ + 20) * a.order)).trans he
  have hδε : δ ≤ ε := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hA₁ hδ
  have hε₀ : 0 ≤ ε := by unfold ε; positivity
  have hDim : (a.dimension : ℝ) ≤ A := by linarith
  have hI₀ : 0 < I.card := by exact_mod_cast (show (0 : ℝ) < I.card by rwa [hI])
  have hu₁ (l : Fin a.dimension) : |u l| ≤ 1 := by
    rw [← Real.sqrt_one, ← hu, ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    rw [ListDecoding.PSDRepair.dot_self_eq_sum]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ l)
  have hYd : Y.totalDegree ≤ 1 :=
    polynomialDirection_degree _ _ (fun l => by simp [scoreMean])
  have hZd (i : Fin a.records) : (z i).totalDegree ≤ 1 :=
    polynomialDirection_degree _ _ (scoreDeviation_degree a i)
  have hZB' (i : Fin a.records) : coeffNorm1 (z i) ≤ A ^ 2 := by
    have h := polynomialDirection_norm (scoreDeviation a i) u (scoreDeviation_norm a i)
    rw [hu, Real.sqrt_one, one_mul] at h
    exact h.trans (by
      simpa only [pow_two] using mul_le_mul hDim hA (by norm_num : (0 : ℝ) ≤ 2) hA₀)
  have hZB (i : Fin a.records) : coeffNorm1 (z i) ≤ B :=
    (hZB' i).trans (pow_le_pow_right₀ hA₁ (by decide))
  have hXB : coeffNorm1 x ≤ B :=
    ((scoreBiasNorms a y u hu hA hDim hy).2.1).trans (pow_le_pow_right₀ hA₁ (by decide))
  have hDiff (i : Fin a.records) : |b i| ≤ 2 * A ^ 2 := by
    have hv := scoreDataMatrix_projection_abs_le a data u hu hA₀ hDim hX i
    have hdot := unit_dot_bound y u hu hA₀ hDim hy
    exact (abs_sub _ _).trans (by linarith only [hv, hdot])
  have hBound : 3 * A ^ 2 ≤ A ^ 4 := by
    have h3 : (3 : ℝ) ≤ A ^ 2 := by nlinarith only [hA, sq_nonneg (A - 2)]
    have h := mul_le_mul_of_nonneg_right h3 (sq_nonneg A)
    nlinarith only [h]
  have hDiffB (i : Fin a.records) : |b i| ≤ B := by
    exact (hDiff i).trans (by unfold B; linarith only [hBound, sq_nonneg A])
  have hChoice (i : Fin a.records) : coeffNorm1 (C (b i) - z i) ≤ B := by
    have hδ := coeffNorm1_sub_le (C (b i)) (z i)
    rw [coeffNorm1_C] at hδ
    have hh := hδ.trans (add_le_add (hDiff i) (hZB' i))
    unfold B
    linarith only [hh, hBound]
  have hAgr (i : Fin a.records) :
      LocalCertificate L D' (scoreWeight a i * (z i + Y - C (value i))) ε ∧
      LocalCertificate L D' (-(scoreWeight a i * (z i + Y - C (value i)))) ε := by
    have h := scoreAgreement_direction a data L D D' hδ (by unfold D'; omega) hAgree i u hu
    have hEq : z i + Y = polynomialDirection (scoreRecord a i) u := by
      unfold z Y
      rw [scoreDirection_deviation, sub_add_cancel]
    rw [hEq, show value i = ∑ l : Fin a.dimension, (data i l : ℝ) * u l from
      scoreDataMatrix_projection a data u i]
    have hSl := mul_le_mul_of_nonneg_left hDim hδ
    exact ⟨h.1.relax le_rfl hSl, h.2.relax le_rfl hSl⟩
  have ht' : ((2 * k + 2 : ℕ) : ℝ) ≤ A := by rwa [← hOrder]
  have hSelected (i : Fin a.records) (_hi : i ∈ I) :
      L (X (w i) * x ^ (2 * k + 2)) ≤ (2 : ℝ) ^ (2 * k + 1) *
        (b i ^ (2 * k + 2) + L (z i ^ (2 * k + 2))) + ε * A ^ (10 * (2 * k + 2)) := by
    have h := localBiasMoment (L := L) (D := D') (k := k) (B := B) (a := value i) (a₀ := a₀)
      hε₀ (by unfold D'; omega) hOne (scoreWeight a i) Y (z i) (by simp [scoreWeight]) hYd (hZd i)
      (hZB i) (hDiffB i) ((hSelect i).relax (by unfold D'; omega) hδε)
      ((hCompl i).relax (by unfold D'; omega) hδε) (hAgr i).1 (hAgr i).2
    have hb := localBiasMoment_defect_le x (C (b i) - z i) (z i) k hA hε₀ ht'
      hXB (hChoice i) (hZB i) (hDiffB i)
    change L (X (w i) * x ^ (2 * k + 2)) ≤ _ at h
    linarith only [h, hb]
  have hGram :
      L (∑ i, z i ^ (2 * k + 2)) ≤ (m : ℝ) * (cap : ℝ) + Γ := by
    let v : Fin a.dimension → MvPolynomial (Fin a.size) ℝ := fun l => C (u l)
    have hvD (l : Fin a.dimension) : (v l).totalDegree ≤ 0 := by simp only [v, totalDegree_C, le_refl]
    have hvB (l : Fin a.dimension) : coeffNorm1 (v l) ≤ 1 := by simpa only [v, coeffNorm1_C] using hu₁ l
    have h := scoreMoment_sum_le a m cap gramScale hmQ (⟨k + 1, by omega⟩ : Even a.order)
      v L 0 D hδ hG₀ hPos hvD hvB (by omega) (fun g hg => ⟨(hRows g hg).1, (hRows g hg).2,
        by have h := scoreMomentRow_degree a m cap gramScale ht g hg; omega⟩)
    have hBound := scoreMoment_defect_le a C₀ (by omega) hA hd hm₀.le hmA hδ
      (by exact_mod_cast hG₀) hG (by norm_num : (0 : ℝ) ≤ 1) (one_le_pow₀ hA₁ : (1 : ℝ) ≤ A ^ 2)
    have hNorm : (∑ l, v l ^ 2) = 1 := by
      unfold v
      simp only [← C_pow, ← map_sum, ← ListDecoding.PSDRepair.dot_self_eq_sum, hu, map_one]
    have hDir (i : Fin a.records) : (∑ l, scoreDeviation a i l * v l) = z i := by
      unfold v z polynomialDirection
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    simp only [hNorm, one_pow, hOne, mul_one, hDir] at h
    simp only [one_pow, mul_one] at hBound
    rw [← hOrder]
    exact h.trans (add_le_add le_rfl hBound)
  let K := (cap : ℝ) + Γ / (m : ℝ)
  have hΓ₀ : 0 ≤ Γ := by unfold Γ; positivity
  have hExpanded : (m : ℝ) * K = (m : ℝ) * (cap : ℝ) + Γ := by
    unfold K
    field_simp
  have hOutside : L (∑ i, z i ^ (2 * k + 2)) ≤ (I.card : ℝ) * K := by
    rw [hI, hExpanded]
    exact hGram
  have hData : (∑ i ∈ I, b i ^ (2 * k + 2)) ≤ (I.card : ℝ) * K := by
    rw [hI, hExpanded, ← hOrder]
    exact hEmp.trans (le_add_of_nonneg_right hΓ₀)
  have hNum := biasMoment_numerator L I hI₀ w z x b (fun _ => ε * A ^ (10 * (2 * k + 2)))
    (k := k) (by omega) hε₀ hZd (hPos.relax le_rfl hδε) hOutside hData hSelected
  rw [← hOrder, hI] at hNum
  let extra := ((∑ _i ∈ I, ε * A ^ (10 * t)) +
    (2 : ℝ) ^ (2 * k + 1) * ∑ i ∈ Iᶜ, ε * coeffNorm1 (z i ^ (k + 1)) ^ 2) / (m : ℝ)
  have hNum' : L (S * x ^ t) / (m : ℝ) ≤ (2 : ℝ) ^ t * K + extra := hNum
  have grow {i j : ℕ} (h : i ≤ j) : δ * A ^ i ≤ δ * A ^ j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA₁ h) hδ
  have htNat : 2 ≤ t := ht
  have hPow : (2 : ℝ) ^ (2 * k + 1) ≤ A ^ t :=
    (pow_le_pow_left₀ (by norm_num) hA _).trans (pow_le_pow_right₀ hA₁ (by unfold t; omega))
  have hOutsideE : (∑ i ∈ Iᶜ, ε * coeffNorm1 (z i ^ (k + 1)) ^ 2) ≤ δ * A ^ (4 * t + 2) := by
    have hPer (i : Fin a.records) :
        ε * coeffNorm1 (z i ^ (k + 1)) ^ 2 ≤ ε * A ^ (4 * t) := by
      have h := pow_le_pow_left₀ (coeffNorm1_nonneg _) (coeffNorm1_pow_le_of_le (hZB i) (k + 1)) 2
      unfold B at h
      rw [← pow_mul, ← pow_mul, show (k + 1) * 2 = t by unfold t; omega] at h
      exact mul_le_mul_of_nonneg_left h hε₀
    calc
      _ ≤ ∑ _i ∈ Iᶜ, ε * A ^ (4 * t) := Finset.sum_le_sum fun i _ => hPer i
      _ = ((Iᶜ).card : ℝ) * (ε * A ^ (4 * t)) := by simp [nsmul_eq_mul]
      _ ≤ A * (ε * A ^ (4 * t)) := by
        have ht : (((Iᶜ).card : ℕ) : ℝ) ≤ a.records := by
          exact_mod_cast (show (Iᶜ).card ≤ a.records by simpa using Finset.card_le_univ (Iᶜ))
        gcongr
        exact ht.trans hN
      _ = _ := by unfold ε; rw [pow_add]; ring
  have hSelectedE : (∑ _i ∈ I, ε * A ^ (10 * t)) ≤ δ * A ^ (10 * t + 2) := by
    calc
      _ = (m : ℝ) * (ε * A ^ (10 * t)) := by rw [Finset.sum_const, nsmul_eq_mul, hI]
      _ ≤ A * (ε * A ^ (10 * t)) := by gcongr
      _ = _ := by unfold ε; rw [pow_add]; ring
  have hOutsideE' : (2 : ℝ) ^ (2 * k + 1) * (∑ i ∈ Iᶜ, ε * coeffNorm1 (z i ^ (k + 1)) ^ 2) ≤
      δ * A ^ (10 * t + 2) := by
    calc
      _ ≤ A ^ t * (δ * A ^ (4 * t + 2)) := by gcongr
      _ = δ * A ^ (5 * t + 2) := by
        rw [show 5 * t + 2 = t + (4 * t + 2) by omega, pow_add]
        ring
      _ ≤ _ := grow (by omega)
  have hExtra : extra ≤ δ * A ^ (12 * t) := by
    unfold extra
    apply (div_le_iff₀ hm₀).mpr
    have h0 : 0 ≤ δ * A ^ (12 * t) := by positivity
    calc
      _ ≤ 2 * (δ * A ^ (10 * t + 2)) := by linarith only [hSelectedE, hOutsideE']
      _ ≤ A * (δ * A ^ (10 * t + 2)) := by gcongr
      _ = δ * A ^ (10 * t + 3) := by
        rw [show 10 * t + 3 = 10 * t + 2 + 1 by omega, pow_succ A (10 * t + 2)]
        ring
      _ ≤ δ * A ^ (12 * t) := grow (by omega)
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hm h0
  have hΓTerm : (2 : ℝ) ^ t * (Γ / (m : ℝ)) ≤ δ * A ^ ((C₀ + 9) * t) := by
    calc
      _ ≤ A ^ t * Γ := mul_le_mul (pow_le_pow_left₀ (by norm_num) hA _)
        (div_le_self hΓ₀ hm) (by positivity) (by positivity)
      _ = _ := by
        unfold Γ
        rw [show (C₀ + 9) * t = t + (C₀ + 8) * t by ring, pow_add]
        ring
  have hTotal : L (S * x ^ t) / (m : ℝ) ≤ (2 : ℝ) ^ t * (cap : ℝ) + e := by
    have hL : (2 : ℝ) ^ t * (Γ / (m : ℝ)) + extra ≤ e := by
      have hΓ' := hΓTerm.trans (grow (Nat.mul_le_mul_right t (show C₀ + 9 ≤ C₀ + 12 by omega)))
      have hExtra' := hExtra.trans (grow (Nat.mul_le_mul_right t (show 12 ≤ C₀ + 12 by omega)))
      calc
        _ ≤ 2 * (δ * A ^ ((C₀ + 12) * t)) := by linarith only [hΓ', hExtra']
        _ ≤ A * (δ * A ^ ((C₀ + 12) * t)) := by gcongr
        _ = δ * A ^ ((C₀ + 12) * t + 1) := by rw [pow_add, pow_one]; ring
        _ ≤ _ := (grow (j := (C₀ + 20) * t) (by rw [Nat.add_mul, Nat.add_mul]; omega)).trans he
    unfold K at hNum'
    linarith only [hNum', hL]
  have hCapBound : (2 : ℝ) ^ t * (cap : ℝ) ≤ normalizedMomentCap α t j * (α / 2) := by
    have h := mul_le_mul_of_nonneg_left hcap (by positivity : 0 ≤ (2 : ℝ) ^ t)
    unfold normalizedMomentCap
    rw [sub_eq_add_neg, Real.rpow_add hα, Real.rpow_one] at h
    rw [pow_add]
    have hp : 0 ≤ (2 : ℝ) ^ t * (t : ℝ) ^ ((t : ℝ) / 2) * (α * α ^ (-j)) := by positivity
    linarith only [h, hp]
  let overlap := L S / (m : ℝ)
  have hOverlap₀ : 0 < overlap := (by positivity : 0 < α / 2).trans hOverlap
  have hS₀ : 0 < L S := (div_pos_iff_of_pos_right hm₀).mp hOverlap₀
  have h := normalizedMoment_le hα hOverlap (by unfold normalizedMomentCap; positivity) he₀
    (hTotal.trans (add_le_add hCapBound le_rfl))
  change L (S * x ^ t) / (m : ℝ) / overlap ≤ _ at h
  have hMap : L (S * x ^ t) / (m : ℝ) / overlap = decoderConditionedFunctional L S (x ^ t) := by
    change L (S * x ^ t) / (m : ℝ) / (L S / (m : ℝ)) = L (S * x ^ t) / L S
    field_simp
  rw [hMap] at h
  exact h

end ListDecoding.RawCertificate
