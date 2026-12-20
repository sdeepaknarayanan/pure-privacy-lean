module

public import ListDecoding.CertificateSubstitution
public import ListDecoding.DecoderJensen

/-! Residual transfer for the numerical decoder's local moment constraints. -/

@[expose] public section

namespace ListDecoding

open MvPolynomial SoS Finset
open scoped BigOperators

noncomputable section

/-- We can bound the local matrix defect by the larger coefficient one-norm. -/
theorem decoder_local_square_lower {σ : Type*}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {D : ℕ} {g p : MvPolynomial σ ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (h : LocalCertificate L D g δ) (hdeg : g.totalDegree + 2 * p.totalDegree ≤ D) :
    -(δ * coeffNorm1 p ^ 2) ≤ L (g * p ^ 2) := by
  have hn := pow_le_pow_left₀ (coeffNorm_nonneg p) (coeffNorm_le_coeffNorm1 p) 2
  exact (neg_le_neg (mul_le_mul_of_nonneg_left hn hδ)).trans (h p hdeg)

/-- Paired local rows control the value of an equality multiplied by a square. -/
theorem decoder_local_eq_sq_abs {σ : Type*}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {D : ℕ} {g p : MvPolynomial σ ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (h : LocalCertificate L D g δ) (h' : LocalCertificate L D (-g) δ)
    (hdeg : g.totalDegree + 2 * p.totalDegree ≤ D) :
    |L (g * p ^ 2)| ≤ δ * coeffNorm1 p ^ 2 := by
  have hp := decoder_local_square_lower hδ h hdeg
  have hq := decoder_local_square_lower (p := p) hδ h' (by simpa using hdeg)
  rw [neg_mul, map_neg] at hq
  exact abs_le.mpr ⟨hp, by linarith only [hq]⟩

/-- Polarization transfers a local equality row to an arbitrary multiplier.
It matches the doubled multiplier degree in the paper's residual transfer. -/
theorem decoder_local_eq_mul_abs {σ : Type*}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {D : ℕ} {g p : MvPolynomial σ ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (h : LocalCertificate L D g δ) (h' : LocalCertificate L D (-g) δ)
    (hdeg : g.totalDegree + 2 * p.totalDegree ≤ D) :
    |L (g * p)| ≤ δ * (coeffNorm1 p ^ 2 + 1) := by
  let u := C (1 / 2 : ℝ) * (p + 1)
  let v := C (1 / 2 : ℝ) * (p - 1)
  have hdu : u.totalDegree ≤ p.totalDegree := by
    refine (totalDegree_C_mul_le _ _).trans ((totalDegree_add _ _).trans ?_)
    simp
  have hdv : v.totalDegree ≤ p.totalDegree := by
    refine (totalDegree_C_mul_le _ _).trans ((totalDegree_sub _ _).trans ?_)
    simp
  have hnu : coeffNorm1 u ≤ (coeffNorm1 p + 1) / 2 := by
    dsimp [u]
    rw [coeffNorm1_C_mul, abs_of_nonneg (by norm_num)]
    have hn := coeffNorm1_add_le p (1 : MvPolynomial σ ℝ)
    rw [coeffNorm1_one] at hn
    linarith only [hn]
  have hnv : coeffNorm1 v ≤ (coeffNorm1 p + 1) / 2 := by
    dsimp [v]
    rw [coeffNorm1_C_mul, abs_of_nonneg (by norm_num)]
    have hn := coeffNorm1_sub_le p (1 : MvPolynomial σ ℝ)
    rw [coeffNorm1_one] at hn
    linarith only [hn]
  have habs_u := decoder_local_eq_sq_abs (p := u) hδ h h' (by omega)
  have habs_v := decoder_local_eq_sq_abs (p := v) hδ h h' (by omega)
  have hpol : g * p = g * u ^ 2 - g * v ^ 2 := by
    dsimp [u, v]
    have hc : (C (1 / 2 : ℝ) : MvPolynomial σ ℝ) * 2 = 1 := by
      rw [← map_ofNat C, ← C_mul]
      norm_num
    linear_combination -(g * p) * (C (1 / 2 : ℝ) * 2 + 1) * hc
  rw [hpol, map_sub]
  have hu2 := pow_le_pow_left₀ (coeffNorm1_nonneg _) hnu 2
  have hv2 := pow_le_pow_left₀ (coeffNorm1_nonneg _) hnv 2
  have hsum : coeffNorm1 u ^ 2 + coeffNorm1 v ^ 2 ≤ coeffNorm1 p ^ 2 + 1 := by
    nlinarith only [hu2, hv2, sq_nonneg (coeffNorm1 p - 1)]
  exact (abs_sub _ _).trans
    (by nlinarith only [habs_u, habs_v, mul_le_mul_of_nonneg_left hsum hδ])

/-- Approximate Booleanity converts one selector times a square into an ordinary square. -/
theorem decoder_local_bool_sq_lower {σ : Type*}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {D : ℕ} {w p : MvPolynomial σ ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hpos : LocalCertificate L D 1 δ)
    (hbool : LocalCertificate L D (w ^ 2 - w) δ)
    (hbool' : LocalCertificate L D (-(w ^ 2 - w)) δ)
    (hw : w.totalDegree ≤ 1) (hw₁ : coeffNorm1 w ≤ 1)
    (hdeg : 2 + 2 * p.totalDegree ≤ D) :
    -(2 * δ * coeffNorm1 p ^ 2) ≤ L (w * p ^ 2) := by
  have ha := totalDegree_mul w p
  have hb : (w ^ 2 - w).totalDegree ≤ 2 := by
    exact (totalDegree_sub _ _).trans
      (max_le (by simpa using totalDegree_pow_le_of_le 2 hw) (hw.trans (by decide)))
  have hp := decoder_local_square_lower (p := w * p) hδ hpos
    (by simp only [totalDegree_one]; omega)
  rw [one_mul] at hp
  have hq := decoder_local_eq_sq_abs (p := p) hδ hbool hbool' (by omega)
  have hnorm : coeffNorm1 (w * p) ≤ coeffNorm1 p := by
    simpa using coeffNorm1_mul_le_of_le hw₁ (le_rfl : coeffNorm1 p ≤ coeffNorm1 p)
  have hnorm₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (coeffNorm1_nonneg _) hnorm 2) hδ
  have hc : w * p ^ 2 = (w * p) ^ 2 - (w ^ 2 - w) * p ^ 2 := by ring
  rw [hc, map_sub]
  linarith only [hp, (abs_le.mp hq).2, hnorm₂]

/-- Weighted scalar Jensen follows directly from the solver's local Boolean rows. -/
theorem decoder_weightedJensen_of_local {σ : Type*} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    {D : ℕ} (w z : MvPolynomial σ ℝ) (k : ℕ) {B δ : ℝ}
    (hv : 0 < L w) (hδ : 0 ≤ δ) (hpos : LocalCertificate L D 1 δ)
    (hbool : LocalCertificate L D (w ^ 2 - w) δ)
    (hbool' : LocalCertificate L D (-(w ^ 2 - w)) δ)
    (hw : w.totalDegree ≤ 1) (hw₁ : coeffNorm1 w ≤ 1)
    (hz : z.totalDegree ≤ 1) (hzB : coeffNorm1 z ≤ B)
    (hmean : |decoderConditionedFunctional L w z| ≤ B) (hdeg : 2 + 2 * (k + 1) ≤ D) :
    L w * (decoderConditionedFunctional L w z) ^ (2 * k + 2) ≤
      L (w * z ^ (2 * k + 2)) + 8 * δ * ((k + 1 : ℕ) : ℝ) ^ 2 * B ^ (2 * k + 2) := by
  have hp : ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ k + 1 →
      -(δ * 1 * coeffNorm1 p ^ 2) ≤ L ((w * p) ^ 2) := by
    intro p hp
    have hd := totalDegree_mul w p
    have h := decoder_local_square_lower (p := w * p) hδ hpos
      (by simp only [totalDegree_one]; omega)
    rw [one_mul] at h
    have hn : coeffNorm1 (w * p) ≤ coeffNorm1 p := by
      simpa only [one_mul] using coeffNorm1_mul_le_of_le hw₁ (le_rfl : coeffNorm1 p ≤ coeffNorm1 p)
    rw [mul_one]
    exact (neg_le_neg (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (coeffNorm1_nonneg _) hn 2) hδ)).trans h
  have hh : ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ k + 1 →
      |L (w * p ^ 2) - L ((w * p) ^ 2)| ≤ δ * 1 * coeffNorm1 p ^ 2 := by
    intro p hp
    have hd : (w ^ 2 - w).totalDegree ≤ 2 :=
      (totalDegree_sub _ _).trans
        (max_le (by simpa using totalDegree_pow_le_of_le 2 hw) (hw.trans (by decide)))
    have h := decoder_local_eq_sq_abs (p := p) hδ hbool hbool' (by omega)
    have hpol : w * p ^ 2 - (w * p) ^ 2 = -((w ^ 2 - w) * p ^ 2) := by ring
    rw [← map_sub, hpol, map_neg, abs_neg, mul_one]
    exact h
  have h := decoder_weightedJensen_numerator L w z k hv hδ (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 1) hz hzB hmean hp hh
  convert h using 1
  ring

/-- A bounded linear multiplier times a square can be polarized without increasing
the degree beyond the ordinary localizing allowance for one extra variable. -/
theorem decoder_local_eq_linear_sq_abs {σ : Type*}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {D : ℕ} {g a p : MvPolynomial σ ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (h : LocalCertificate L D g δ) (h' : LocalCertificate L D (-g) δ)
    (ha : a.totalDegree ≤ 1) (ha₁ : coeffNorm1 a ≤ 2)
    (hdeg : g.totalDegree + 2 * (p.totalDegree + 1) ≤ D) :
    |L (g * (a * p ^ 2))| ≤ 5 * δ * coeffNorm1 p ^ 2 := by
  let u := C (1 / 2 : ℝ) * (a + 1) * p
  let v := C (1 / 2 : ℝ) * (a - 1) * p
  have hu : (C (1 / 2 : ℝ) * (a + 1)).totalDegree ≤ 1 :=
    (totalDegree_C_mul_le _ _).trans ((totalDegree_add _ _).trans (by simp [ha]))
  have hv : (C (1 / 2 : ℝ) * (a - 1)).totalDegree ≤ 1 :=
    (totalDegree_C_mul_le _ _).trans ((totalDegree_sub _ _).trans (by simp [ha]))
  have hdu : u.totalDegree ≤ p.totalDegree + 1 :=
    (totalDegree_mul _ _).trans (by omega)
  have hdv : v.totalDegree ≤ p.totalDegree + 1 :=
    (totalDegree_mul _ _).trans (by omega)
  have hnu : coeffNorm1 u ≤ (3 / 2 : ℝ) * coeffNorm1 p := by
    apply coeffNorm1_mul_le_of_le _ le_rfl
    rw [coeffNorm1_C_mul, abs_of_nonneg (by norm_num)]
    have h := coeffNorm1_add_le a (1 : MvPolynomial σ ℝ)
    rw [coeffNorm1_one] at h
    linarith only [h, ha₁]
  have hnv : coeffNorm1 v ≤ (3 / 2 : ℝ) * coeffNorm1 p := by
    apply coeffNorm1_mul_le_of_le _ le_rfl
    rw [coeffNorm1_C_mul, abs_of_nonneg (by norm_num)]
    have h := coeffNorm1_sub_le a (1 : MvPolynomial σ ℝ)
    rw [coeffNorm1_one] at h
    linarith only [h, ha₁]
  have hu2 := pow_le_pow_left₀ (coeffNorm1_nonneg _) hnu 2
  have hv2 := pow_le_pow_left₀ (coeffNorm1_nonneg _) hnv 2
  have hNu := mul_le_mul_of_nonneg_left hu2 hδ
  have hNv := mul_le_mul_of_nonneg_left hv2 hδ
  have huR := decoder_local_eq_sq_abs (p := u) hδ h h' (by omega)
  have hvR := decoder_local_eq_sq_abs (p := v) hδ h h' (by omega)
  have heq : g * (a * p ^ 2) = g * u ^ 2 - g * v ^ 2 := by
    dsimp [u, v]
    have hc : (C (1 / 2 : ℝ) : MvPolynomial σ ℝ) * 2 = 1 := by
      rw [← map_ofNat C, ← C_mul]
      norm_num
    linear_combination -(g * a * p ^ 2) * (C (1 / 2 : ℝ) * 2 + 1) * hc
  rw [heq, map_sub]
  exact (abs_sub _ _).trans
    (by nlinarith only [hNu, hNv, huR, hvR, mul_nonneg hδ (sq_nonneg (coeffNorm1 p))])

/-- Products of two approximate Boolean selectors are nonnegative on squares
up to a controlled defect. A selector can also be the complement of a weight. -/
theorem decoder_local_bool_product_sq_lower {σ : Type*}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {D : ℕ} {u v p : MvPolynomial σ ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hpos : LocalCertificate L D 1 δ)
    (hu : LocalCertificate L D (u ^ 2 - u) δ)
    (hu' : LocalCertificate L D (-(u ^ 2 - u)) δ)
    (hv : LocalCertificate L D (v ^ 2 - v) δ)
    (hv' : LocalCertificate L D (-(v ^ 2 - v)) δ)
    (hdu : u.totalDegree ≤ 1) (hdv : v.totalDegree ≤ 1)
    (hnu : coeffNorm1 u ≤ 2) (hnv : coeffNorm1 v ≤ 2)
    (hdeg : 4 + 2 * p.totalDegree ≤ D) :
    -(25 * δ * coeffNorm1 p ^ 2) ≤ L (u * v * p ^ 2) := by
  have hdeg₁ := totalDegree_mul v p
  have hdeg₂ := totalDegree_mul u (v * p)
  have hdu' : (u ^ 2 - u).totalDegree ≤ 2 :=
    (totalDegree_sub _ _).trans
      (max_le (by simpa using totalDegree_pow_le_of_le 2 hdu) (hdu.trans (by decide)))
  have hdv' : (v ^ 2 - v).totalDegree ≤ 2 :=
    (totalDegree_sub _ _).trans
      (max_le (by simpa using totalDegree_pow_le_of_le 2 hdv) (hdv.trans (by decide)))
  have hp := decoder_local_square_lower (p := u * (v * p)) hδ hpos
    (by simp only [totalDegree_one]; omega)
  rw [one_mul] at hp
  have hu0 := decoder_local_eq_sq_abs (p := v * p) hδ hu hu' (by omega)
  have hv0 := decoder_local_eq_linear_sq_abs (p := p) hδ hv hv' hdu hnu (by omega)
  have hn₁ : coeffNorm1 (v * p) ≤ 2 * coeffNorm1 p :=
    coeffNorm1_mul_le_of_le hnv le_rfl
  have hn₂ : coeffNorm1 (u * (v * p)) ≤ 4 * coeffNorm1 p := by
    refine (coeffNorm1_mul_le_of_le hnu hn₁).trans_eq ?_
    ring
  have hn₁' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (coeffNorm1_nonneg _) hn₁ 2) hδ
  have hn₂' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (coeffNorm1_nonneg _) hn₂ 2) hδ
  have hpoly : u * v * p ^ 2 = (u * (v * p)) ^ 2 -
      (u ^ 2 - u) * (v * p) ^ 2 - (v ^ 2 - v) * (u * p ^ 2) := by ring
  rw [hpoly, map_sub, map_sub]
  nlinarith only [hp, (abs_le.mp hu0).2, (abs_le.mp hv0).2, hn₁', hn₂']

/-- A substituted moment identity written as explicit squares and equality multiples
can be evaluated after multiplication by a Boolean selector. -/
theorem decoder_local_substituted_moment_lower {σ ι κ : Type*}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {D : ℕ} {w M : MvPolynomial σ ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hpos : LocalCertificate L D 1 δ)
    (hbool : LocalCertificate L D (w ^ 2 - w) δ)
    (hbool' : LocalCertificate L D (-(w ^ 2 - w)) δ)
    (hw : w.totalDegree ≤ 1) (hw₁ : coeffNorm1 w ≤ 1)
    (S : Finset ι) (E : Finset κ) (a : ι → ℝ)
    (p : ι → MvPolynomial σ ℝ) (g q : κ → MvPolynomial σ ℝ)
    (hM : M = (∑ i ∈ S, C (a i) * p i ^ 2) + ∑ j ∈ E, g j * q j)
    (hp : ∀ i ∈ S, 0 ≤ a i ∧ 2 + 2 * (p i).totalDegree ≤ D)
    (he : ∀ j ∈ E, LocalCertificate L D (g j) δ ∧ LocalCertificate L D (-(g j)) δ ∧
      (g j).totalDegree + 2 * ((q j).totalDegree + 1) ≤ D) :
    -(2 * δ * (∑ i ∈ S, a i * coeffNorm1 (p i) ^ 2) +
      δ * ∑ j ∈ E, (coeffNorm1 (q j) ^ 2 + 1)) ≤ L (w * M) := by
  have hlin (c : ℝ) (z : MvPolynomial σ ℝ) : L (C c * z) = c * L z := by
    rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
  have hsTerm (i : ι) (hi : i ∈ S) :
      -(2 * δ * (a i * coeffNorm1 (p i) ^ 2)) ≤ L (w * (C (a i) * p i ^ 2)) := by
    obtain ⟨ha, hd⟩ := hp i hi
    rw [show w * (C (a i) * p i ^ 2) = C (a i) * (w * p i ^ 2) by ring, hlin]
    have h := decoder_local_bool_sq_lower hδ hpos hbool hbool' hw hw₁ hd
    nlinarith only [mul_le_mul_of_nonneg_left h ha]
  have heTerm (j : κ) (hj : j ∈ E) :
      -(δ * (coeffNorm1 (q j) ^ 2 + 1)) ≤ L (w * (g j * q j)) := by
    obtain ⟨hg, hg', hd⟩ := he j hj
    have hh := totalDegree_mul w (q j)
    have h := decoder_local_eq_mul_abs (p := w * q j) hδ hg hg' (by omega)
    have hn : coeffNorm1 (w * q j) ≤ coeffNorm1 (q j) := by
      simpa only [one_mul] using coeffNorm1_mul_le_of_le hw₁
        (le_rfl : coeffNorm1 (q j) ≤ coeffNorm1 (q j))
    have hb := mul_le_mul_of_nonneg_left
      (add_le_add_right (pow_le_pow_left₀ (coeffNorm1_nonneg _) hn 2) (1 : ℝ)) hδ
    rw [show w * (g j * q j) = g j * (w * q j) by ring]
    linarith only [hb, (abs_le.mp h).1]
  have hs := Finset.sum_le_sum hsTerm
  have he' := Finset.sum_le_sum heTerm
  simp only [Finset.sum_neg_distrib, ← Finset.mul_sum] at hs he'
  calc
    _ ≤ (∑ i ∈ S, L (w * (C (a i) * p i ^ 2))) + ∑ j ∈ E, L (w * (g j * q j)) := by
      linarith only [hs, he']
    _ = L (w * M) := by simp only [hM, mul_add, Finset.mul_sum, map_add, map_sum]

end

end ListDecoding
