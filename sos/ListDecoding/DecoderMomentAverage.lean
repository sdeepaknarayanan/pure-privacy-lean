module

public import ListDecoding.DecoderMomentTransfer

/-! Finite summation and quantitative absorption in the numerical moment argument. -/

@[expose] public section

namespace ListDecoding

open MvPolynomial SoS Finset
open scoped BigOperators

noncomputable section

/-- The mean of the polynomial weights on the certified inliers. -/
def decoderInlierWeight {σ ι : Type*} (I : Finset ι)
    (w : ι → MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  C ((I.card : ℝ)⁻¹) * ∑ i ∈ I, w i

theorem decoder_inlier_average_eval {σ ι : Type*}
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (I : Finset ι)
    (w : ι → MvPolynomial σ ℝ) (P : MvPolynomial σ ℝ) :
    L (decoderInlierWeight I w * P) = (I.card : ℝ)⁻¹ * ∑ i ∈ I, L (w i * P) := by
  rw [decoderInlierWeight, mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul,
    Finset.sum_mul, map_sum]

/-- Summing the localized approximate triangle and moment bounds gives the
quadratic upper bound on the inlier average, before application of positivity. -/
theorem decoder_np_product_bound {σ ι : Type*} [DecidableEq ι]
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (I S : Finset ι)
    (w f g : ι → MvPolynomial σ ℝ) (P : MvPolynomial σ ℝ)
    {scale K εtriangle εoutside εdrop εchosen εclean : ℝ}
    (hI : I.Nonempty) (hIS : I ⊆ S) (hscale : 0 ≤ scale)
    (htriangle : ∀ j ∈ I, ∀ i ∈ I,
      L (w j * w i * P ^ 2) ≤
        scale * (L (w j * w i * f i) + L (w j * w i * g i)) + εtriangle)
    (houtside : ∀ j ∈ I, ∀ i ∈ S \ I, -εoutside ≤ L (w j * w i * f i))
    (hdrop : ∀ j ∈ I, ∀ i ∈ I, -εdrop ≤ L (w j * (1 - w i) * g i))
    (hchosen : ∀ j ∈ I,
      (I.card : ℝ)⁻¹ * (∑ i ∈ S, L (w j * w i * f i)) ≤ K * L (w j * P) + εchosen)
    (hclean : ∀ j ∈ I,
      (I.card : ℝ)⁻¹ * (∑ i ∈ I, L (w j * g i)) ≤ K * L (w j * P) + εclean) :
    L ((decoderInlierWeight I w * P) ^ 2) ≤
      (2 * scale * K) * L (decoderInlierWeight I w * P) +
        εtriangle + scale * (((S \ I).card : ℝ) / I.card * εoutside +
          εdrop + εchosen + εclean) := by
  let k : ℝ := I.card
  let u := decoderInlierWeight I w
  let E := εtriangle + scale * (((S \ I).card : ℝ) / k * εoutside +
    εdrop + εchosen + εclean)
  have hk : 0 < k := by
    dsimp [k]
    exact_mod_cast hI.card_pos
  have hki : k⁻¹ * k = 1 := inv_mul_cancel₀ hk.ne'
  have hv (j : ι) (hj : j ∈ I) : L (w j * (u * P ^ 2)) ≤
      (2 * scale * K) * L (w j * P) + E := by
    have hnormalize (Q : MvPolynomial σ ℝ) :
        L (w j * (u * Q)) = k⁻¹ * ∑ i ∈ I, L (w j * w i * Q) := by
      rw [show w j * (u * Q) = u * (w j * Q) by ring, decoder_inlier_average_eval]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      ring
    have hT := Finset.sum_le_sum (htriangle j hj)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hT
    have hF := Finset.sum_le_sum (houtside j hj)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_neg] at hF
    have hFsum := Finset.sum_sdiff hIS (f := fun i => L (w j * w i * f i))
    have hFbound : (∑ i ∈ I, L (w j * w i * f i)) ≤
        (∑ i ∈ S, L (w j * w i * f i)) + ((S \ I).card : ℝ) * εoutside := by
      linarith only [hF, hFsum]
    have hGS : ∀ i ∈ I, L (w j * w i * g i) ≤ L (w j * g i) + εdrop := by
      intro i hi
      have h := hdrop j hj i hi
      rw [show w j * (1 - w i) * g i = w j * g i - w j * w i * g i by ring, map_sub] at h
      linarith only [h]
    have hG := Finset.sum_le_sum hGS
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hG
    change _ ≤ scale * ((∑ i ∈ I, L (w j * w i * f i)) +
        (∑ i ∈ I, L (w j * w i * g i))) + k * εtriangle at hT
    have hT' := mul_le_mul_of_nonneg_left hT (inv_nonneg.mpr hk.le)
    have hF' := mul_le_mul_of_nonneg_left hFbound (inv_nonneg.mpr hk.le)
    have hG' := mul_le_mul_of_nonneg_left hG (inv_nonneg.mpr hk.le)
    have hC := hchosen j hj
    have hD := hclean j hj
    change k⁻¹ * _ ≤ _ at hC hD
    change (∑ i ∈ I, L (w j * w i * g i)) ≤ _ + k * εdrop at hG
    have hkDrop : k⁻¹ * (k * εdrop) = εdrop := by rw [← mul_assoc, hki, one_mul]
    have hkTriangle : k⁻¹ * (k * εtriangle) = εtriangle := by rw [← mul_assoc, hki, one_mul]
    have hsum :
        k⁻¹ * (∑ i ∈ I, L (w j * w i * f i)) +
          k⁻¹ * (∑ i ∈ I, L (w j * w i * g i)) ≤
        2 * K * L (w j * P) + ((S \ I).card : ℝ) / k * εoutside +
          εdrop + εchosen + εclean := by
      rw [mul_add] at hF' hG'
      rw [show (I.card : ℝ) = k by rfl, hkDrop] at hG'
      rw [div_eq_mul_inv]
      nlinarith only [hF', hG', hC, hD]
    have hs := mul_le_mul_of_nonneg_left hsum hscale
    rw [hnormalize]
    dsimp [E]
    rw [mul_add, hkTriangle] at hT'
    nlinarith only [hT', hs]
  have hvsum := Finset.sum_le_sum hv
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hvsum
  change _ ≤ _ + k * E at hvsum
  have hvsum' := mul_le_mul_of_nonneg_left hvsum (inv_nonneg.mpr hk.le)
  have hE : k⁻¹ * (k * E) = E := by rw [← mul_assoc, hki, one_mul]
  have hidentity : (u * P) ^ 2 = u * (u * P ^ 2) := by ring
  have htarget : L ((u * P) ^ 2) ≤ (2 * scale * K) * L (u * P) + E := by
    rw [hidentity]
    change L (decoderInlierWeight I w * (u * P ^ 2)) ≤
      (2 * scale * K) * L (decoderInlierWeight I w * P) + E
    rw [decoder_inlier_average_eval, decoder_inlier_average_eval]
    rw [mul_add, hE] at hvsum'
    change k⁻¹ * _ ≤ _ * (k⁻¹ * _) + _
    nlinarith only [hvsum']
  simpa only [u, E, k, add_assoc] using htarget

/-- The real scalar conclusion of an approximate Cauchy–Schwarz bound. -/
theorem decoder_le_scale_add_sqrt {x K E : ℝ} (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hx : x ^ 2 ≤ K * x + E) : x ≤ K + Real.sqrt E := by
  by_contra! h
  have hs := Real.sqrt_nonneg E
  have hs₂ := Real.sq_sqrt hE
  have hx₀ : 0 < x := by linarith only [h, hK, hs]
  have hx₁ : Real.sqrt E < x - K := by linarith only [h]
  have hp := mul_lt_mul_of_pos_left hx₁ hx₀
  have hst : Real.sqrt E ≤ x := by linarith only [h, hK]
  have hp' := mul_le_mul_of_nonneg_right hst hs
  nlinarith only [hp, hp', hs₂, hx]

/-- Local positivity gives approximate Cauchy–Schwarz for a single polynomial. -/
theorem decoder_local_mean_square {σ : Type*}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {D : ℕ} {δ : ℝ}
    (hn : L 1 = 1) (hδ : 0 ≤ δ) (hpos : LocalCertificate L D 1 δ)
    (H : MvPolynomial σ ℝ) (hdeg : 2 * H.totalDegree ≤ D) :
    (L H) ^ 2 ≤ L (H ^ 2) + 2 * δ * (coeffNorm1 H ^ 2 + (L H) ^ 2) := by
  let a := L H
  let p := H - C a
  have hdp : p.totalDegree ≤ H.totalDegree := by
    exact (totalDegree_sub _ _).trans (by simp)
  have hp := decoder_local_square_lower (p := p) hδ hpos
    (by simp only [totalDegree_one]; omega)
  rw [one_mul] at hp
  have hn₁ : coeffNorm1 p ≤ coeffNorm1 H + |a| := by
    simpa only [p, coeffNorm1_C] using coeffNorm1_sub_le H (C a)
  have hn₂ := pow_le_pow_left₀ (coeffNorm1_nonneg p) hn₁ 2
  have hn₃ : (coeffNorm1 H + |a|) ^ 2 ≤ 2 * (coeffNorm1 H ^ 2 + a ^ 2) := by
    nlinarith only [sq_nonneg (coeffNorm1 H - |a|), sq_abs a]
  have heval (r : ℝ) (q : MvPolynomial σ ℝ) : L (C r * q) = r * L q := by
    rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
  have hc : L (C (a ^ 2)) = a ^ 2 := by
    rw [← mul_one (C (a ^ 2)), heval, hn, mul_one]
  have hp_eq : p ^ 2 = H ^ 2 - C (2 * a) * H + C (a ^ 2) := by
    dsimp [p]
    rw [map_mul, map_ofNat, map_pow]
    ring
  rw [hp_eq, map_add, map_sub, heval, hc] at hp
  change _ ≤ _ - (2 * a) * a + _ at hp
  have hb := mul_le_mul_of_nonneg_left (hn₂.trans hn₃) hδ
  change a ^ 2 ≤ _ + 2 * δ * (_ + a ^ 2)
  nlinarith only [hp, hb]

/-- Absorb the quadratic contribution of the local defect without requiring any
a priori estimate on the moment being bounded. -/
theorem decoder_np_mean_bound {σ : Type*}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {D : ℕ} {δ K E : ℝ}
    (hn : L 1 = 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 4)
    (hpos : LocalCertificate L D 1 δ)
    (H : MvPolynomial σ ℝ) (hdeg : 2 * H.totalDegree ≤ D)
    (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hprod : L (H ^ 2) ≤ K * L H + E) :
    L H ≤ K + 4 * δ * K + Real.sqrt (2 * (E + 2 * δ * coeffNorm1 H ^ 2)) := by
  let d := 1 - 2 * δ
  let e := E + 2 * δ * coeffNorm1 H ^ 2
  have hd : 0 < d := by dsimp [d]; linarith only [hδ']
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hsq := decoder_local_mean_square hn hδ hpos H hdeg
  have hquad : d * (L H) ^ 2 ≤ K * L H + e := by
    dsimp [d, e]
    nlinarith only [hsq, hprod]
  have hdiv : (L H) ^ 2 ≤ K / d * L H + e / d := by
    rw [show K / d * L H = (K * L H) / d by ring, ← add_div]
    exact (le_div_iff₀ hd).mpr (by simpa only [mul_comm] using hquad)
  have hK' : K / d ≤ K + 4 * δ * K := by
    apply (div_le_iff₀ hd).mpr
    have hterm : 0 ≤ (1 - 4 * δ) * (2 * δ * K) :=
      mul_nonneg (by linarith only [hδ']) (by positivity)
    dsimp [d]
    nlinarith only [hterm]
  have he' : e / d ≤ 2 * e := by
    apply (div_le_iff₀ hd).mpr
    have hterm : 0 ≤ (1 - 4 * δ) * e :=
      mul_nonneg (by linarith only [hδ']) he
    dsimp [d]
    nlinarith only [hterm]
  exact (decoder_le_scale_add_sqrt (div_nonneg hK hd.le) (div_nonneg he hd.le) hdiv).trans
    (add_le_add hK' (Real.sqrt_le_sqrt he'))

/-- With the source precision `δ = h²`, the approximate moment bound loses only
one power of `h`. -/
theorem decoder_np_mean_bound_sq_precision {σ : Type*}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {D : ℕ} {h K E : ℝ}
    (hn : L 1 = 1) (hh : 0 ≤ h) (hh' : h ≤ 1 / 2)
    (hpos : LocalCertificate L D 1 (h ^ 2))
    (H : MvPolynomial σ ℝ) (hdeg : 2 * H.totalDegree ≤ D)
    (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hprod : L (H ^ 2) ≤ K * L H + h ^ 2 * E) :
    L H ≤ K + h * (4 * K + Real.sqrt (2 * (E + 2 * coeffNorm1 H ^ 2))) := by
  have hh₂ : h ^ 2 ≤ 1 / 4 := by nlinarith only [hh, hh', mul_nonneg hh (show 0 ≤ 1 / 2 - h by linarith)]
  have hprec := decoder_np_mean_bound hn (sq_nonneg h) hh₂ hpos H hdeg hK
    (mul_nonneg (sq_nonneg h) hE) hprod
  rw [show (2 * (h ^ 2 * E + 2 * h ^ 2 * coeffNorm1 H ^ 2)) =
      h ^ 2 * (2 * (E + 2 * coeffNorm1 H ^ 2)) by ring,
    Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh] at hprec
  have hh₃ : h ^ 2 ≤ h := by linarith only [mul_nonneg hh (show 0 ≤ 1 - h by linarith)]
  have hterm := mul_le_mul_of_nonneg_right hh₃ hK
  nlinarith only [hprec, hterm]

/-- Summing the retained numerator bounds and charging for discarded negative
terms yields the third decoder estimate with an explicit total error. -/
theorem decoder_retained_numerator_sum_le {σ ι : Type*} [DecidableEq ι]
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (I J : Finset ι)
    (w : ι → MvPolynomial σ ℝ) (P : MvPolynomial σ ℝ) (u : ι → ℝ)
    {K E Eret Edrop : ℝ}
    (hI : I.Nonempty) (hmean : L (decoderInlierWeight I w * P) ≤ K + E)
    (hret : ∀ i ∈ I ∩ J, u i ≤ L (w i * P) + Eret)
    (hdrop : ∀ i ∈ I \ (I ∩ J), -Edrop ≤ L (w i * P)) :
    (∑ i ∈ I ∩ J, u i) ≤ (I.card : ℝ) * K +
      (I.card : ℝ) * E + ((I ∩ J).card : ℝ) * Eret +
      ((I \ (I ∩ J)).card : ℝ) * Edrop := by
  have hk : (0 : ℝ) < I.card := by exact_mod_cast hI.card_pos
  have hret' := Finset.sum_le_sum hret
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hret'
  have hdrop' := Finset.sum_le_sum hdrop
  simp only [Finset.sum_const, nsmul_eq_mul, mul_neg] at hdrop'
  have hsplit := Finset.sum_sdiff (Finset.inter_subset_left : I ∩ J ⊆ I)
    (f := fun i => L (w i * P))
  rw [decoder_inlier_average_eval, ← div_eq_inv_mul, div_le_iff₀ hk] at hmean
  nlinarith only [hret', hdrop', hsplit, hmean]

end

end ListDecoding
