module

public import ListDecoding.CertificateLocalRows

/-! Uniform numerical budgets for the local bias and Hölder tests. -/

@[expose] public section

open Matrix MvPolynomial SoS ListDecoding.CertificateMomentMatrices ListDecoding.CertificateUtility
open scoped BigOperators

namespace ListDecoding.RawCertificate

theorem unit_dot_bound {d : ℕ} (y u : Fin d → ℝ) (hu : u ⬝ᵥ u = 1)
    {A : ℝ} (hA : 0 ≤ A) (hd : (d : ℝ) ≤ A) (hy : ∑ j, (y j) ^ 2 ≤ A ^ 2) :
    |y ⬝ᵥ u| ≤ A ^ 2 := by
  have hu₁ (j : Fin d) : |u j| ≤ 1 := by
    rw [← Real.sqrt_one, ← hu, ← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    rw [ListDecoding.PSDRepair.dot_self_eq_sum]
    exact Finset.single_le_sum (fun l _ => sq_nonneg (u l)) (Finset.mem_univ j)
  have hy₁ (j : Fin d) : |y j| ≤ A := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hA]
    apply Real.sqrt_le_sqrt
    exact (Finset.single_le_sum (fun l _ => sq_nonneg (y l)) (Finset.mem_univ j)).trans hy
  unfold dotProduct
  calc
    _ ≤ ∑ j, |y j * u j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin d, A := Finset.sum_le_sum (fun j _ => by
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul (hy₁ j) (hu₁ j) (abs_nonneg _) hA)
    _ = (d : ℝ) * A := by simp [nsmul_eq_mul]
    _ ≤ _ := by simpa only [pow_two] using mul_le_mul_of_nonneg_right hd hA

theorem scoreBiasNorms (a : Layout) (y u : Fin a.dimension → ℝ) (hu : u ⬝ᵥ u = 1)
    {A : ℝ} (hA : 2 ≤ A) (hd : (a.dimension : ℝ) ≤ A) (hy : ∑ j, (y j) ^ 2 ≤ A ^ 2) :
    let z := polynomialDirection (scoreMean a) u
    coeffNorm1 z ≤ A ∧
      coeffNorm1 (z - C (y ⬝ᵥ u)) ≤ A ^ 3 ∧
      coeffNorm1 (C (y ⬝ᵥ u) - 2 * z) ≤ A ^ 3 := by
  intro z
  have hA₀ : 0 ≤ A := by positivity
  have hdot := unit_dot_bound y u hu hA₀ hd hy
  have hz : coeffNorm1 z ≤ A := by
    have h := polynomialDirection_norm (scoreMean a) u (B := 1) (by intro i; simp [scoreMean])
    rw [hu, Real.sqrt_one, mul_one, mul_one] at h
    exact h.trans hd
  have hC : coeffNorm1 (C (y ⬝ᵥ u) : MvPolynomial (Fin a.size) ℝ) ≤ A ^ 2 := by
    rwa [coeffNorm1_C]
  have hA₂ : 2 * A ≤ A ^ 2 := by simpa only [pow_two] using mul_le_mul_of_nonneg_right hA hA₀
  have hA₃ : 2 * A ^ 2 ≤ A ^ 3 := by
    have h := mul_le_mul_of_nonneg_right hA (sq_nonneg A)
    nlinarith only [h]
  have h₂z : coeffNorm1 (2 * z) ≤ 2 * A := by
    have hz' := coeffNorm1_C_mul (2 : ℝ) z
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), map_ofNat] at hz'
    rw [hz']
    exact mul_le_mul_of_nonneg_left hz (by norm_num)
  refine ⟨hz, ?_, ?_⟩
  · have h := coeffNorm1_sub_le_of_le hz hC
    linarith only [h, hA₂, hA₃, hA₀]
  · linarith only [coeffNorm1_sub_le_of_le hC h₂z, hA₂, hA₃]

theorem scoreBiasDefect_le (a : Layout) (y u : Fin a.dimension → ℝ) (hu : u ⬝ᵥ u = 1)
    {A δ : ℝ} (hA : 2 ≤ A) (hd : (a.dimension : ℝ) ≤ A)
    (hy : ∑ j, (y j) ^ 2 ≤ A ^ 2) (hδ : 0 ≤ δ) :
    δ * (coeffNorm1 (C (y ⬝ᵥ u) - 2 * polynomialDirection (scoreMean a) u) ^ 2 +
      2 * coeffNorm1 (polynomialDirection (scoreMean a) u) ^ 2) ≤ δ * A ^ 8 := by
  obtain ⟨hL, _, hB⟩ := scoreBiasNorms a y u hu hA hd hy
  have hA₁ : 1 ≤ A := by linarith
  have h6 : A ^ 2 ≤ A ^ 6 := pow_le_pow_right₀ hA₁ (by decide)
  have h4 : (3 : ℝ) ≤ A ^ 2 := by nlinarith only [hA, sq_nonneg (A - 2)]
  have hL' := pow_le_pow_left₀ (coeffNorm1_nonneg _) hL 2
  have hB' := pow_le_pow_left₀ (coeffNorm1_nonneg _) hB 2
  have h : A ^ 6 + 2 * A ^ 2 ≤ A ^ 8 := by
    have hh := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ A ^ 6)
    nlinarith only [h6, hh]
  exact mul_le_mul_of_nonneg_left (by nlinarith only [hL', hB', h]) hδ

/-- The exact Hölder test defect is covered by the same public envelope.
The scale and overlap conditions are the ones used by the source proof. -/
theorem holderDefect_le {d t k : ℕ} (hd : 0 < d) (ht : 2 ≤ t) (htk : t = 2 * k + 2)
    {α η R e A j z δ overlap Bx : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hη : 0 < η) (hR : 1 ≤ R) (he : 0 ≤ e)
    (hN3 : e ≤ (α * min η 1 / (100 * d * R ^ 2)) ^ t)
    (hA : 2 ≤ A) (hTi : (t : ℝ) ≤ A) (hηA : η ≤ A)
    (hαI : α⁻¹ ≤ A) (hηI : η⁻¹ ≤ A) (_hj : 0 ≤ j) (hj₂ : j ≤ 2)
    (hδ : 0 ≤ δ) (ho : α / 2 < overlap) (hBx : 0 ≤ Bx) (hX : Bx ≤ A ^ 3)
    (hz : z ≤ normalizedMomentCap α t j + 2 * e / α) :
    let l := holderParameter t η z
    let B := max 1 ((Real.sqrt l)⁻¹ * Bx)
    4 * (δ / overlap) * ((k : ℝ) + 1) * l * B ^ t ≤ δ * A ^ (14 * t) := by
  intro l B
  have hA₀ : 0 ≤ A := by positivity
  have hA₁ : 1 ≤ A := by linarith
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have ht₀ : (0 : ℝ) < t := by linarith
  have hl₀ : 0 < l := (by positivity : 0 < η / 100).trans_le (le_max_right _ _)
  have hCap₀ : 0 ≤ normalizedMomentCap α t j := by unfold normalizedMomentCap; positivity
  have hPow₀ : 0 ≤ (2 : ℝ) / t := by positivity
  have hPow₁ : (2 : ℝ) / t ≤ 1 := (div_le_one₀ ht₀).mpr htR
  have hzPow : (max z 0) ^ (2 / (t : ℝ)) ≤ 16 * errorScale α t j + 1 / 5000 := by
    have h := Real.rpow_le_rpow (le_max_right z 0) (max_le hz (by positivity)) hPow₀
    have h1 := Real.rpow_add_le_add_rpow hCap₀ (by positivity : 0 ≤ 2 * e / α) hPow₀ hPow₁
    obtain ⟨_, h2⟩ := n3_biasVariance_small hd ht hα hα₁ hη.le hR he hN3
    exact (h.trans h1).trans (add_le_add (normalizedMomentCap_rpow_le hα ht) h2)
  have hScale : errorScale α t j ≤ A ^ 3 := by
    have hαI₁ : 1 ≤ α⁻¹ := by
      simpa only [one_div] using (one_le_div₀ hα).mpr hα₁
    have hExponent : 2 * j / (t : ℝ) ≤ 2 := (div_le_iff₀ ht₀).mpr (by linarith only [hj₂, htR])
    have h := Real.rpow_le_rpow_of_exponent_le hαI₁ hExponent
    rw [Real.rpow_two] at h
    have hP := h.trans (pow_le_pow_left₀ (by positivity) hαI 2)
    unfold errorScale
    rw [neg_div, Real.rpow_neg_eq_inv_rpow]
    calc
      _ ≤ A * A ^ 2 := mul_le_mul hTi hP (by positivity) hA₀
      _ = _ := by ring
  have hl : l ≤ A ^ 8 := by
    have h17 : (17 : ℝ) ≤ A ^ 5 := by
      calc _ ≤ (2 : ℝ) ^ (5 : ℕ) := by norm_num
           _ ≤ _ := pow_le_pow_left₀ (by norm_num) hA _
    have h := mul_le_mul_of_nonneg_right h17 (by positivity : 0 ≤ A ^ 3)
    have hA3 : 1 ≤ A ^ 3 := one_le_pow₀ hA₁
    apply max_le
    · nlinarith only [h, hA3, hScale, hzPow]
    · have hA8 := pow_le_pow_right₀ hA₁ (by decide : 1 ≤ 8)
      rw [pow_one] at hA8
      linarith only [hηA, hA8, hη.le]
  have hlInv : l⁻¹ ≤ A ^ 8 := by
    have hMin : η / 100 ≤ l := le_max_right _ _
    have h100 : (100 : ℝ) ≤ A ^ 7 := by
      calc _ ≤ (2 : ℝ) ^ (7 : ℕ) := by norm_num
           _ ≤ _ := pow_le_pow_left₀ (by norm_num) hA _
    calc
      _ ≤ (η / 100)⁻¹ := (inv_le_inv₀ hl₀ (by positivity)).mpr (by exact hMin)
      _ = 100 * η⁻¹ := by ring
      _ ≤ A ^ 7 * A := mul_le_mul h100 hηI (by positivity) (by positivity)
      _ = _ := by ring
  have hSqrtInv : (Real.sqrt l)⁻¹ ≤ A ^ 4 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [inv_pow, Real.sq_sqrt hl₀.le, ← pow_mul]
    exact hlInv
  have hB : B ≤ A ^ 7 := by
    refine max_le (one_le_pow₀ hA₁) ?_
    calc
      _ ≤ A ^ 4 * A ^ 3 := mul_le_mul hSqrtInv hX hBx (by positivity)
      _ = _ := by ring
  have ho₀ : 0 < overlap := (by positivity : 0 < α / 2).trans ho
  have hδo : δ / overlap ≤ δ * A ^ 2 := by
    calc
      _ ≤ δ / (α / 2) := div_le_div_of_nonneg_left hδ (by positivity) ho.le
      _ = δ * (2 * α⁻¹) := by ring
      _ ≤ δ * A ^ 2 := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hA hαI (by positivity) hA₀) hδ
  have hFour : (4 : ℝ) ≤ A ^ 2 := by nlinarith only [hA, sq_nonneg (A - 2)]
  have hK : (k : ℝ) + 1 ≤ A := by
    have hEq : (t : ℝ) = 2 * ((k : ℝ) + 1) := by rw [htk]; push_cast; ring
    linarith only [hEq, hTi, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  calc
    _ ≤ A ^ 2 * (δ * A ^ 2) * A * A ^ 8 * (A ^ 7) ^ t := by gcongr
    _ = δ * A ^ (7 * t + 13) := by rw [pow_add, pow_mul A 7]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA₁ (by omega)) hδ

end ListDecoding.RawCertificate
