module

public import ListDecoding.Statement

/-! The total retained weight and overlap estimates for the numerical block decoder. -/

@[expose] public section

namespace ListDecoding

open scoped BigOperators
open Finset

noncomputable section

/-- The exact indicator vector used by the feasible point-mass competitor. -/
def decoderIndicator {m : ℕ} (I : Finset (Fin m)) (i : Fin m) : ℝ :=
  if i ∈ I then 1 else 0

/-- The convex competitor contracts the outer residual tolerance to the inner tolerance. -/
theorem decoder_mixture_tolerance {h : ℝ} (hh : 0 ≤ h) :
    (1 - h) * (h ^ 2 + h ^ 4) ≤ h ^ 2 - h ^ 4 := by
  nlinarith only [mul_nonneg (pow_nonneg hh 3) (sq_nonneg (1 - h))]

/-- An affine equality residual vanishes at the exact witness and contracts under mixing. -/
theorem decoder_mixture_eq_residual {h r : ℝ} (hh : 0 ≤ h) (hh₁ : h ≤ 1)
    (hr : |r| ≤ h ^ 2 + h ^ 4) :
    |(1 - h) * r| ≤ h ^ 2 - h ^ 4 := by
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hh₁)]
  exact (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hh₁)).trans
    (decoder_mixture_tolerance hh)

/-- A one-sided affine inequality residual is allowed to have arbitrary nonnegative slack
at the exact witness. -/
theorem decoder_mixture_ineq_residual {h r w : ℝ} (hh : 0 ≤ h) (hh₁ : h ≤ 1)
    (hr : -(h ^ 2 + h ^ 4) ≤ r) (hw : 0 ≤ w) :
    -(h ^ 2 - h ^ 4) ≤ (1 - h) * r + h * w := by
  have hg := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hh₁)
  nlinarith only [hg, decoder_mixture_tolerance hh, mul_nonneg hh hw]

/-- Approximate Booleanity and positivity of the two indicated squares control a weight. -/
theorem decoder_weight_bounds_of_booleanity {η v q : ℝ}
    (hsq : -η ≤ q) (hshift : -2 * η ≤ 1 - 2 * v + q)
    (hbool : |q - v| ≤ η) : -2 * η ≤ v ∧ v ≤ 1 + 3 * η := by
  obtain ⟨hl, hu⟩ := abs_le.mp hbool
  exact ⟨by linarith only [hsq, hu], by linarith only [hshift, hu]⟩

private theorem decoder_power_error_le {h : ℝ} (hh : 0 ≤ h) (hsmall : h ≤ 1 / 4) :
    h ^ 2 + h ^ 4 ≤ 2 * h ^ 2 := by
  have h₁ : h ≤ 1 := by linarith
  have h₂ : h ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hh h₁ 2
  nlinarith only [mul_nonneg (sq_nonneg h) (sub_nonneg.mpr h₂)]

/-- At outer tolerance `h²+h⁴`, the source bounds are `-4h²` and `1+6h²`. -/
theorem decoder_weight_bounds_outer {h v q : ℝ} (hh : 0 ≤ h) (hsmall : h ≤ 1 / 4)
    (hsq : -(h ^ 2 + h ^ 4) ≤ q)
    (hshift : -2 * (h ^ 2 + h ^ 4) ≤ 1 - 2 * v + q)
    (hbool : |q - v| ≤ h ^ 2 + h ^ 4) :
    -4 * h ^ 2 ≤ v ∧ v ≤ 1 + 6 * h ^ 2 := by
  obtain ⟨hl, hu⟩ := decoder_weight_bounds_of_booleanity hsq hshift hbool
  have he := decoder_power_error_le hh hsmall
  exact ⟨by linarith only [hl, he], by linarith only [hu, he]⟩

/-- Near minimality tested against the source's convex competitor yields its exact overlap
inequality, before any coordinatewise estimates. -/
theorem decoder_mixture_overlap {m : ℕ} (v w : Fin m → ℝ) {h : ℝ} (hh : 0 < h)
    (hopt : (∑ i, v i ^ 2) ≤ (∑ i, ((1 - h) * v i + h * w i) ^ 2) + h ^ 4) :
    (∑ i, v i ^ 2) - h / 2 * (∑ i, (w i - v i) ^ 2) - h ^ 4 / (2 * h) ≤
      ∑ i, v i * w i := by
  have hexpand (i : Fin m) : ((1 - h) * v i + h * w i) ^ 2 =
      v i ^ 2 + 2 * h * (v i * w i - v i ^ 2) + h ^ 2 * (w i - v i) ^ 2 := by ring
  simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hopt
  have h2h : 0 < 2 * h := by positivity
  apply le_of_mul_le_mul_left _ h2h
  rw [mul_sub, mul_sub, mul_comm (2 * h) (h ^ 4 / (2 * h)),
    div_mul_cancel₀ _ h2h.ne']
  nlinarith only [hopt]

/-- Retain exactly the weights at or above the square-root threshold. -/
def decoderRetained {m : ℕ} (h : ℝ) (v : Fin m → ℝ) : Finset (Fin m) := by
  classical exact univ.filter fun i => h ≤ v i

@[simp] theorem mem_decoderRetained {m : ℕ} {h : ℝ} {v : Fin m → ℝ} {i : Fin m} :
    i ∈ decoderRetained h v ↔ h ≤ v i := by
  classical simp [decoderRetained]

/-- At most `m h` total absolute weight can be discarded from any subset. -/
theorem decoder_retention_change_le {m : ℕ} {h : ℝ} (hh : 0 ≤ h) (hsmall : h ≤ 1 / 4)
    (v : Fin m → ℝ) (hlo : ∀ i, -4 * h ^ 2 ≤ v i) (I : Finset (Fin m)) :
    |(∑ i ∈ I ∩ decoderRetained h v, v i) - ∑ i ∈ I, v i| ≤ (m : ℝ) * h := by
  let J := decoderRetained h v
  let unretained := I \ J
  change |(∑ i ∈ I ∩ J, v i) - ∑ i ∈ I, v i| ≤ _
  have hset : I \ (I ∩ J) = unretained := by
    ext i
    simp [unretained]
  have hsplit : (∑ i ∈ unretained, v i) + (∑ i ∈ I ∩ J, v i) = ∑ i ∈ I, v i := by
    rw [← hset]
    exact Finset.sum_sdiff Finset.inter_subset_left
  have hdiff : (∑ i ∈ I ∩ J, v i) - ∑ i ∈ I, v i = -(∑ i ∈ unretained, v i) := by
    linarith only [hsplit]
  have hh2 : 4 * h ^ 2 ≤ h := by
    nlinarith only [mul_nonneg hh (show 0 ≤ 1 - 4 * h by linarith)]
  have hcard : (unretained.card : ℝ) ≤ m := by
    exact_mod_cast (show unretained.card ≤ m by simpa using Finset.card_le_univ unretained)
  rw [hdiff, abs_neg]
  calc
    _ ≤ ∑ i ∈ unretained, |v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ unretained, h := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hnot : ¬ h ≤ v i := fun hv => (Finset.mem_sdiff.mp hi).2 (mem_decoderRetained.mpr hv)
      exact abs_le.mpr ⟨by linarith only [hlo i, hh2], (lt_of_not_ge hnot).le⟩
    _ = (unretained.card : ℝ) * h := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hh

private theorem decoder_squared_norm_lower {m : ℕ} {h : ℝ} (hm : 0 < m)
    (v : Fin m → ℝ) (I : Finset (Fin m))
    (hcard : |(∑ i, v i) - (I.card : ℝ)| ≤ 2 * (m : ℝ) * h ^ 2) :
    ((I.card : ℝ) / m) * I.card - 4 * (m : ℝ) * h ^ 2 ≤ ∑ i, v i ^ 2 := by
  let k : ℝ := I.card
  let a := k / (m : ℝ)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have ha : 0 ≤ a := by dsimp [a, k]; positivity
  have hk : k ≤ (m : ℝ) := by
    dsimp [k]
    exact_mod_cast (show I.card ≤ m by simpa using Finset.card_le_univ I)
  have ha₁ : a ≤ 1 := (div_le_one₀ hm').2 hk
  have hak : a * (m : ℝ) = k := div_mul_cancel₀ _ hm'.ne'
  have hmulk : a ^ 2 * (m : ℝ) = a * k := by rw [pow_two, mul_assoc, hak]
  have hsum₀ := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin m))) fun i _ => sq_nonneg (v i - a)
  have hsq (i : Fin m) : (v i - a) ^ 2 = v i ^ 2 - 2 * a * v i + a ^ 2 := by ring
  simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hsum₀
  have hsum : k - 2 * (m : ℝ) * h ^ 2 ≤ ∑ i, v i := by linarith only [(abs_le.mp hcard).1]
  have hlow := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 * a by positivity)
  have he := mul_le_mul_of_nonneg_right ha₁ (show 0 ≤ 4 * (m : ℝ) * h ^ 2 by positivity)
  change a * k - 4 * (m : ℝ) * h ^ 2 ≤ _
  nlinarith only [hlow, hsum₀, hmulk, he]

/-- The first two numerical decoder estimates with explicit errors, before loosening to
the paper's common error bound. -/
theorem decoder_retention_overlap_estimates {m : ℕ} (hm : 0 < m) (I : Finset (Fin m))
    (v : Fin m → ℝ) {h : ℝ} (hh : 0 < h) (hsmall : h ≤ 1 / 4)
    (hw : ∀ i, -4 * h ^ 2 ≤ v i ∧ v i ≤ 1 + 6 * h ^ 2)
    (hcard : |(∑ i, v i) - (I.card : ℝ)| ≤ 2 * (m : ℝ) * h ^ 2)
    (hopt : (∑ i, v i ^ 2) ≤
      (∑ i, ((1 - h) * v i + h * decoderIndicator I i) ^ 2) + h ^ 4) :
    |(∑ i ∈ decoderRetained h v, v i) - (I.card : ℝ)| ≤ 2 * (m : ℝ) * h ∧
      ((I.card : ℝ) / m) * I.card - 5 * (m : ℝ) * h ≤
        ∑ i ∈ I ∩ decoderRetained h v, v i := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hh2 : 4 * h ^ 2 ≤ h := by
    nlinarith only [mul_nonneg hh.le (show 0 ≤ 1 - 4 * h by linarith)]
  have hm2 := mul_le_mul_of_nonneg_left hh2 (show 0 ≤ (m : ℝ) by positivity)
  have hfull := decoder_retention_change_le hh.le hsmall v (fun i => (hw i).1) univ
  simp only [Finset.univ_inter] at hfull
  constructor
  · have habs : (∑ i ∈ decoderRetained h v, v i) - (I.card : ℝ) =
        ((∑ i ∈ decoderRetained h v, v i) - ∑ i, v i) + ((∑ i, v i) - (I.card : ℝ)) := by ring
    rw [habs]
    refine (abs_add_le _ _).trans ?_
    nlinarith only [hfull, hcard, hm2]
  · let w := decoderIndicator I
    have hs : ∑ i, v i * w i = ∑ i ∈ I, v i := by
      simp only [w, decoderIndicator, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
    have hgap : (∑ i, (w i - v i) ^ 2) ≤ 4 * (m : ℝ) := by
      calc
        _ ≤ ∑ _ : Fin m, (4 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hwlo : 0 ≤ w i := by dsimp [w, decoderIndicator]; split <;> norm_num
          have hwhi : w i ≤ 1 := by dsimp [w, decoderIndicator]; split <;> norm_num
          obtain ⟨hvi, hvi'⟩ := hw i
          have ha : |w i - v i| ≤ 2 := abs_le.mpr ⟨by linarith only [hwlo, hvi', hh2, hsmall],
            by linarith only [hwhi, hvi, hh2, hsmall]⟩
          have hb := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mpr ha
          norm_num [sq_abs] at hb
          exact hb
        _ = _ := by simp [nsmul_eq_mul, mul_comm]
    have hmix := decoder_mixture_overlap v w hh hopt
    rw [hs] at hmix
    have hbf : h ^ 4 / (2 * h) = h ^ 3 / 2 := by field_simp
    rw [hbf] at hmix
    have hcube : h ^ 3 ≤ (m : ℝ) * h := by
      have hs : h ^ 2 ≤ 1 := by nlinarith only [hh2, hsmall]
      nlinarith only [mul_le_mul_of_nonneg_right (hs.trans hm') hh.le]
    have hgap' := mul_le_mul_of_nonneg_left hgap (show 0 ≤ h / 2 by positivity)
    have hcard' := decoder_squared_norm_lower hm v I hcard
    have habs := decoder_retention_change_le hh.le hsmall v (fun i => (hw i).1) I
    nlinarith only [hmix, hgap', hcard', (abs_le.mp habs).1, hm2, hcube,
      mul_nonneg (show 0 ≤ (m : ℝ) by positivity) hh.le]

/-- The stated estimates directly from the outer Booleanity and cardinality tolerances. -/
theorem decoder_retention_overlap_of_booleanity {m : ℕ} (hm : 0 < m)
    (I : Finset (Fin m)) (v q : Fin m → ℝ) {h E : ℝ} (hh : 0 < h) (hsmall : h ≤ 1 / 4)
    (hbudget : 5 * (m : ℝ) * h ≤ E)
    (hsq : ∀ i, -(h ^ 2 + h ^ 4) ≤ q i)
    (hshift : ∀ i, -2 * (h ^ 2 + h ^ 4) ≤ 1 - 2 * v i + q i)
    (hbool : ∀ i, |q i - v i| ≤ h ^ 2 + h ^ 4)
    (hcard : |(∑ i, v i) - (I.card : ℝ)| ≤ (m : ℝ) * (h ^ 2 + h ^ 4))
    (hopt : (∑ i, v i ^ 2) ≤
      (∑ i, ((1 - h) * v i + h * decoderIndicator I i) ^ 2) + h ^ 4) :
    |(∑ i ∈ decoderRetained h v, v i) - (I.card : ℝ)| ≤ E ∧
      ((I.card : ℝ) / m) * I.card - E ≤ ∑ i ∈ I ∩ decoderRetained h v, v i := by
  have hpow := mul_le_mul_of_nonneg_left (decoder_power_error_le hh.le hsmall)
    (show 0 ≤ (m : ℝ) by positivity)
  have he : |(∑ i, v i) - (I.card : ℝ)| ≤ 2 * (m : ℝ) * h ^ 2 := by
    nlinarith only [hcard, hpow]
  have hw (i : Fin m) := decoder_weight_bounds_outer hh.le hsmall (hsq i) (hshift i) (hbool i)
  obtain ⟨hW, hI⟩ := decoder_retention_overlap_estimates hm I v hh hsmall hw he hopt
  exact ⟨by linarith only [hW, hbudget, mul_nonneg (show 0 ≤ (m : ℝ) by positivity) hh.le],
    by linarith only [hI, hbudget]⟩

/-- The retained denominator loses at most one square root of tolerance. -/
theorem decoder_conditioning_residual {h v C err : ℝ}
    (hh : 0 < h) (hv : h ≤ v) (hC : 0 ≤ C) (he : |err| ≤ h ^ 2 * C) :
    |err / v| ≤ h * C := by
  have hv' : 0 < v := hh.trans_le hv
  rw [abs_div, abs_of_pos hv', div_le_iff₀ hv']
  have hmul := mul_le_mul_of_nonneg_left hv (mul_nonneg hh.le hC)
  nlinarith only [he, hmul]

/-- Booleanity compares a multiplied functional to a square; the retained denominator
then transfers the resulting additive lower bound to the conditioned functional. -/
theorem decoder_conditioned_lower {h v A B x y : ℝ}
    (hh : 0 < h) (hv : h ≤ v) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hsquare : -(h ^ 2 * A) ≤ y) (hbool : |x - y| ≤ h ^ 2 * B) :
    -(h * (A + B)) ≤ x / v := by
  have hv' : 0 < v := hh.trans_le hv
  rw [le_div_iff₀ hv']
  have hm := mul_le_mul_of_nonneg_left hv (mul_nonneg hh.le (add_nonneg hA hB))
  nlinarith only [hm, hsquare, (abs_le.mp hbool).1]

/-- The repaired two-by-two principal forms give the conditioned Schur norm bound. -/
theorem decoder_conditioned_normSq_le {d : ℕ} (c : Vec d) (diagonal : Fin d → ℝ)
    {e : ℝ} (he : 0 ≤ e)
    (hpsd : ∀ j x y, 0 ≤ (1 + e) * x ^ 2 + 2 * c j * x * y + (diagonal j + e) * y ^ 2) :
    ‖c‖ ^ 2 ≤ (1 + e) * ((∑ j, diagonal j) + (d : ℝ) * e) := by
  have hh : 0 < 1 + e := by linarith
  have hcoord (j : Fin d) : c j ^ 2 ≤ (1 + e) * (diagonal j + e) := by
    have hp := hpsd j (-c j / (1 + e)) 1
    have heq : (1 + e) * (-c j / (1 + e)) ^ 2 +
        2 * c j * (-c j / (1 + e)) * 1 + (diagonal j + e) * (1 : ℝ) ^ 2 =
        diagonal j + e - c j ^ 2 / (1 + e) := by
      field_simp
      ring
    rw [heq] at hp
    exact ((div_le_iff₀ hh).1 (sub_nonneg.mp hp)).trans_eq (mul_comm _ _)
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ j, (1 + e) * (diagonal j + e) := Finset.sum_le_sum fun j _ => hcoord j
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]

/-- The conditioned candidate has norm at most `2B` under the source's trace and PSD repairs. -/
theorem decoder_conditioned_norm_le {n d : ℕ} (c : Vec d) (diagonal : Fin d → ℝ)
    {B R e e' : ℝ} (hB : 1 ≤ B) (hn : (n : ℝ) ≤ B) (hd : (d : ℝ) ≤ B)
    (hR : 0 ≤ R) (hRB : R ≤ B) (he : 0 ≤ e) (he' : e ≤ 1 / 100)
    (he'' : e' ≤ 1 / 100)
    (htrace : (∑ j, diagonal j) ≤ (n : ℝ) + R ^ 2 + 1 + e')
    (hpsd : ∀ j x y, 0 ≤ (1 + e) * x ^ 2 + 2 * c j * x * y + (diagonal j + e) * y ^ 2) :
    ‖c‖ ≤ 2 * B := by
  have hBb : B ≤ B ^ 2 := by
    nlinarith only [mul_nonneg (by linarith : 0 ≤ B) (sub_nonneg.mpr hB)]
  have hB1 : 1 ≤ B ^ 2 := hB.trans hBb
  have hR2 := pow_le_pow_left₀ hR hRB 2
  have hde := mul_le_mul hd he' he (by linarith : 0 ≤ B)
  have hin : (∑ j, diagonal j) + (d : ℝ) * e ≤ (302 / 100 : ℝ) * B ^ 2 := by
    nlinarith only [htrace, he'', hn.trans hBb, hR2, hB1, hde, hBb]
  have hfactor : 1 + e ≤ (101 / 100 : ℝ) := by linarith
  have hsquare := decoder_conditioned_normSq_le c diagonal he hpsd
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  calc
    _ ≤ (1 + e) * ((∑ j, diagonal j) + (d : ℝ) * e) := hsquare
    _ ≤ (1 + e) * ((302 / 100 : ℝ) * B ^ 2) :=
      mul_le_mul_of_nonneg_left hin (by positivity)
    _ ≤ (101 / 100 : ℝ) * ((302 / 100 : ℝ) * B ^ 2) :=
      mul_le_mul_of_nonneg_right hfactor (by positivity)
    _ ≤ _ := by nlinarith only [sq_nonneg B]

/-- The epigraph cap is large enough for both the approximate weights and their
mixture with the exact indicator witness. -/
theorem decoder_competitor_epigraph_le {m n : ℕ} (hmn : m ≤ n)
    (I : Finset (Fin m)) (v : Fin m → ℝ) {h : ℝ} (hh : 0 ≤ h) (hsmall : h ≤ 1 / 4)
    (hw : ∀ i, -4 * h ^ 2 ≤ v i ∧ v i ≤ 1 + 6 * h ^ 2) :
    (∑ i, ((1 - h) * v i + h * decoderIndicator I i) ^ 2) ≤ 2 * (n : ℝ) := by
  have hsub : 0 ≤ 1 - h := by linarith
  have hsmall2 : h ^ 2 ≤ 1 / 16 := by
    have hs := pow_le_pow_left₀ hh hsmall 2
    norm_num at hs
    exact hs
  have hnm : (m : ℝ) ≤ n := by exact_mod_cast hmn
  calc
    _ ≤ ∑ _ : Fin m, (2 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      let b := decoderIndicator I i
      have hb₀ : 0 ≤ b := by dsimp [b, decoderIndicator]; split <;> norm_num
      have hb₁ : b ≤ 1 := by dsimp [b, decoderIndicator]; split <;> norm_num
      have hlo : -(11 / 8 : ℝ) ≤ v i := by linarith only [(hw i).1, hsmall2]
      have hhi : v i ≤ (11 / 8 : ℝ) := by linarith only [(hw i).2, hsmall2]
      have hl := mul_le_mul_of_nonneg_left hlo hsub
      have hu := mul_le_mul_of_nonneg_left hhi hsub
      have hl' := mul_nonneg hh hb₀
      have hu' := mul_le_mul_of_nonneg_left hb₁ hh
      have habs : |(1 - h) * v i + h * b| ≤ (11 / 8 : ℝ) :=
        abs_le.mpr ⟨by nlinarith only [hl, hl', hh], by nlinarith only [hu, hu', hh]⟩
      have hs := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at hs
      exact hs.trans (by norm_num)
    _ = 2 * (m : ℝ) := by simp [nsmul_eq_mul, mul_comm]
    _ ≤ 2 * (n : ℝ) := mul_le_mul_of_nonneg_left hnm (by norm_num)

/-- A polynomial-sized public precision factor absorbs the explicit overlap loss. -/
theorem decoder_retention_budget {m C₀ t : ℕ} {B h : ℝ} (hB : 2 ≤ B)
    (hm : (m : ℝ) ≤ B) (hpower : 4 ≤ C₀ * t) (hh : 0 ≤ h) :
    5 * (m : ℝ) * h ≤ h * B ^ (C₀ * t) := by
  have hB' : 0 ≤ B := by linarith
  have h3 : (5 : ℝ) ≤ B ^ 3 := by
    exact (by norm_num : (5 : ℝ) ≤ 2 ^ (3 : ℕ)).trans
      (pow_le_pow_left₀ (by norm_num) hB _)
  have hmul : 5 * (m : ℝ) ≤ B ^ 4 := by
    calc
      _ ≤ 5 * B := mul_le_mul_of_nonneg_left hm (by norm_num)
      _ ≤ B ^ 3 * B := mul_le_mul_of_nonneg_right h3 hB'
      _ = _ := (pow_succ _ _).symm
  have hBpow := pow_le_pow_right₀ (by linarith : 1 ≤ B) hpower
  simpa only [mul_comm h] using mul_le_mul_of_nonneg_right (hmul.trans hBpow) hh

end

end ListDecoding
