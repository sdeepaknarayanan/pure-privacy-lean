module

public import ListDecoding.RepairedSpectral
public import ListDecoding.NumericalDecode
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Bias and variance with numerical certificates

This file formalizes the scalar replacement for pseudoexpectation Hölder
and the final bias--variance calculation of `thm:certutility`.
The model multiplier is one for additive contamination and two for strong
contamination. The input directional inequalities are the three results
where the paper invokes bounded-coefficient SoS transfer.
-/

@[expose] public section

open Matrix MaxCut
open scoped BigOperators

namespace ListDecoding.CertificateUtility

open ListDecoding.PSDRepair
open ListDecoding.StableRecovery
open ListDecoding.RepairedSpectral

variable {d k : ℕ}

/-- Squared-error scale `t α^(-2j/t)`, with `j = 1` or `j = 2`. -/
noncomputable def errorScale (α : ℝ) (t : ℕ) (j : ℝ) : ℝ :=
  (t : ℝ) * α ^ (-(2 * j) / (t : ℝ))

/-- The unslacked (t)-th moment bound after normalizing by overlap. -/
noncomputable def normalizedMomentCap (α : ℝ) (t : ℕ) (j : ℝ) : ℝ :=
  (2 : ℝ) ^ (t + 2) * (t : ℝ) ^ ((t : ℝ) / 2) * α ^ (-j)

/-- The truncation parameter in the univariate Hölder certificate. -/
noncomputable def holderParameter (t : ℕ) (η z : ℝ) : ℝ :=
  max ((max z 0) ^ (2 / (t : ℝ))) (η / 100)

private theorem orderPower {t : ℕ} (ht : 2 ≤ t) : 0 < (2 : ℝ) / t ∧ (2 : ℝ) / t ≤ 1 := by
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have ht₀ : (0 : ℝ) < t := by linarith
  exact ⟨div_pos (by norm_num) ht₀, (div_le_one₀ ht₀).mpr htR⟩

private theorem reciprocalPowers {t : ℕ} (ht : 2 ≤ t) :
    (2 / (t : ℝ)) * ((t : ℝ) / 2) = 1 ∧ ((t : ℝ) / 2) * (2 / (t : ℝ)) = 1 := by
  have ht₀ : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
  constructor <;> field_simp

theorem errorScale_ge_two {α j : ℝ} {t : ℕ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (ht : 2 ≤ t) (hj : 0 ≤ j) : 2 ≤ errorScale α t j := by
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hαpow : 1 ≤ α ^ (-(2 * j) / (t : ℝ)) := by
    rw [← Real.rpow_zero α]
    apply Real.rpow_le_rpow_of_exponent_ge hα hα₁
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg t)
  exact htR.trans (by
    unfold errorScale
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hαpow (Nat.cast_nonneg t : (0 : ℝ) ≤ t))

theorem normalizedMomentCap_rpow_le {α j : ℝ} {t : ℕ} (hα : 0 < α) (ht : 2 ≤ t) :
    (normalizedMomentCap α t j) ^ (2 / (t : ℝ)) ≤ 16 * errorScale α t j := by
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have ht₀ : (0 : ℝ) < t := by linarith
  have hE : ((t : ℝ) + 2) * (2 / (t : ℝ)) ≤ 4 := by
    have hh := (div_le_iff₀ ht₀).mpr (show (2 : ℝ) ≤ 1 * t by linarith)
    have he : ((t : ℝ) + 2) * (2 / (t : ℝ)) = 2 + 2 * (2 / (t : ℝ)) := by
      field_simp
    rw [he]
    linarith
  have hf : (2 : ℝ) ^ (((t : ℝ) + 2) * (2 / (t : ℝ))) ≤ 16 := by
    calc
      _ ≤ (2 : ℝ) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hE
      _ = _ := by norm_num
  have htq := (reciprocalPowers ht).2
  unfold normalizedMomentCap errorScale
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hα.le, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by positivity), Nat.cast_add, Nat.cast_ofNat, htq, Real.rpow_one]
  rw [show -j * (2 / (t : ℝ)) = -(2 * j) / (t : ℝ) by ring, mul_assoc]
  exact mul_le_mul_of_nonneg_right hf (by positivity)

/-- An unnormalized high-moment estimate transfers across the overlap division. -/
theorem normalizedMoment_le {α overlap cap e z : ℝ}
    (hα : 0 < α) (hoverlap : α / 2 < overlap) (hcap : 0 ≤ cap) (he : 0 ≤ e)
    (hz : z ≤ cap * (α / 2) + e) :
    z / overlap ≤ cap + 2 * e / α := by
  have ha₂ : 0 < α / 2 := by positivity
  have ho : 0 < overlap := ha₂.trans hoverlap
  calc
    _ ≤ (cap * (α / 2) + e) / overlap := div_le_div_of_nonneg_right hz ho.le
    _ ≤ (cap * (α / 2) + e) / (α / 2) :=
      div_le_div_of_nonneg_left (by positivity) ha₂ hoverlap.le
    _ = _ := by field_simp

/-- The sum-of-squares Hölder inequality, after evaluation with error `e`. -/
theorem holderSecondMoment_le {t : ℕ} (ht : 2 ≤ t) {η z b e : ℝ} (hη : 0 < η)
    (hHolder : let l := holderParameter t η z
      b ≤ (2 / (t : ℝ)) * l ^ (1 - (t : ℝ) / 2) * z + (1 - 2 / (t : ℝ)) * l + e) :
    b ≤ (max z 0) ^ (2 / (t : ℝ)) + η / 100 + e := by
  let l := holderParameter t η z
  have hl : 0 < l := (by positivity : 0 < η / 100).trans_le (le_max_right _ _)
  have hc := orderPower ht
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hz : z ≤ l ^ ((t : ℝ) / 2) := by
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg (le_max_right z 0) (2 / (t : ℝ)))
      (show (max z 0) ^ (2 / (t : ℝ)) ≤ l from le_max_left _ _) (by positivity : 0 ≤ (t : ℝ) / 2)
    rw [← Real.rpow_mul (le_max_right z 0), (reciprocalPowers ht).1, Real.rpow_one] at hh
    exact (le_max_left _ _).trans hh
  have hprod : l ^ (1 - (t : ℝ) / 2) * z ≤ l := by
    calc
      _ ≤ l ^ (1 - (t : ℝ) / 2) * l ^ ((t : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg hl.le _)
      _ = l := by rw [← Real.rpow_add hl, sub_add_cancel, Real.rpow_one]
  have hlinear := mul_le_mul_of_nonneg_left hprod hc.1.le
  change b ≤ (2 / (t : ℝ)) * l ^ (1 - (t : ℝ) / 2) * z + (1 - 2 / (t : ℝ)) * l + e at hHolder
  have hb : b ≤ l + e := by linarith only [hHolder, hlinear]
  have hsum : l ≤ (max z 0) ^ (2 / (t : ℝ)) + η / 100 := by
    apply max_le
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (Real.rpow_nonneg (le_max_right z 0) _)
  linarith only [hb, hsum]

/-- The normalized certificate bias, with the three exact numerical losses. -/
theorem normalizedBias_le {α j η z b e : ℝ} {t : ℕ} (hα : 0 < α) (ht : 2 ≤ t)
    (hη : 0 < η) (he : 0 ≤ e)
    (hz : z ≤ normalizedMomentCap α t j + 2 * e / α)
    (hHolder : let l := holderParameter t η z
      b ≤ (2 / (t : ℝ)) * l ^ (1 - (t : ℝ) / 2) * z + (1 - 2 / (t : ℝ)) * l + e) :
    b ≤ 16 * errorScale α t j + η / 100 + e + (2 * e / α) ^ (2 / (t : ℝ)) := by
  have hcap : 0 ≤ normalizedMomentCap α t j := by unfold normalizedMomentCap; positivity
  have hc := orderPower ht
  have hx : (max z 0) ^ (2 / (t : ℝ)) ≤
      (normalizedMomentCap α t j) ^ (2 / (t : ℝ)) + (2 * e / α) ^ (2 / (t : ℝ)) :=
    (Real.rpow_le_rpow (le_max_right z 0) (max_le hz (by positivity)) hc.1.le).trans
      (Real.rpow_add_le_add_rpow hcap (by positivity) hc.1.le hc.2)
  linarith only [holderSecondMoment_le ht hη hHolder, hx, normalizedMomentCap_rpow_le (j := j) hα ht]

/-- The approximate directional bias--variance inequality after division by overlap. -/
theorem overlap_biasVariance {α o a b v e : ℝ} (hα : 0 < α) (ho : α / 2 < o)
    (he : 0 ≤ e) (hv : 0 ≤ v + e)
    (hRaw : o * a ^ 2 ≤ 2 * o * b + 2 * v + e) :
    a ^ 2 ≤ 2 * b + (4 / α) * (v + e) + (4 / α) * e := by
  have hhalf : 0 < α / 2 := by positivity
  have hpos : 0 < o := hhalf.trans ho
  have hh : a ^ 2 - 2 * b ≤ (2 * (v + e) + 2 * e) / o := by
    apply (le_div_iff₀ hpos).mpr
    nlinarith only [hRaw, he]
  have hg : (2 * (v + e) + 2 * e) / o ≤ (2 * (v + e) + 2 * e) / (α / 2) :=
    div_le_div_of_nonneg_left (by positivity) hhalf ho.le
  have heq : (2 * (v + e) + 2 * e) / (α / 2) = (4 / α) * (v + e) + (4 / α) * e := by ring
  linarith only [hh, hg, heq]

/-- Two smallness estimates from N3 at the scale used by the last bias/variance
calculation. Keeping the factor `α` in the dimension bound avoids a small-fraction
loss when dividing by the overlap. -/
theorem n3_biasVariance_small (hd : 0 < d) {t : ℕ} (ht : 2 ≤ t)
    {α η R e : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (hη : 0 ≤ η) (hR : 1 ≤ R)
    (he : 0 ≤ e) (hN3 : e ≤ (α * min η 1 / (100 * d * R ^ 2)) ^ t) :
    (d : ℝ) * e ≤ α / 10000 ∧ (2 * e / α) ^ (2 / (t : ℝ)) ≤ 1 / 5000 := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hR₂ : 1 ≤ R ^ 2 := by nlinarith only [hR, sq_nonneg (R - 1)]
  let u := α * min η 1 / (100 * (d : ℝ) * R ^ 2)
  have hu₀ : 0 ≤ u := div_nonneg (mul_nonneg hα.le (le_min hη zero_le_one)) (by positivity)
  have huBound : u ≤ α / (100 * (d : ℝ) * R ^ 2) := by
    have hmin : α * min η 1 ≤ α := by simpa using mul_le_mul_of_nonneg_left (min_le_right η 1) hα.le
    exact div_le_div_of_nonneg_right hmin (by positivity)
  have huD : u * (d : ℝ) ≤ α / 100 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 100 * (d : ℝ) * R ^ 2)).mp huBound
    have hmono := mul_le_mul_of_nonneg_left hR₂ (by positivity : 0 ≤ u * (100 * (d : ℝ)))
    nlinarith only [hh, hmono]
  have hu : u ≤ 1 / 100 := by
    have hD := mul_le_mul_of_nonneg_left hdR hu₀
    linarith only [hD, huD, hα₁]
  have huSqD : (d : ℝ) * u ^ 2 ≤ α / 10000 := by
    have hh := mul_le_mul huD hu hu₀ (by positivity : 0 ≤ α / 100)
    nlinarith only [hh]
  have huSq : u ^ 2 ≤ α / 10000 := by
    have hh := mul_le_mul_of_nonneg_right hdR (sq_nonneg u)
    linarith only [hh, huSqD]
  have hE : e ≤ u ^ 2 := by
    have hpow : u ^ (t - 2) ≤ 1 := pow_le_one₀ hu₀ (hu.trans (by norm_num))
    change e ≤ u ^ t at hN3
    rw [show t = 2 + (t - 2) by omega, pow_add] at hN3
    exact hN3.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (sq_nonneg u))
  refine ⟨(mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg d)).trans huSqD, ?_⟩
  let p := 2 / (t : ℝ)
  have hp := orderPower ht
  have h₂a : 1 ≤ (2 / α : ℝ) := (le_div_iff₀ hα).mpr (by linarith only [hα₁])
  have ht₀ : (0 : ℝ) < t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast ht)
  have hPow : ((2 : ℝ) / α) ^ p ≤ (2 : ℝ) / α := by
    rw [← Real.rpow_one (2 / α)] at h₂a ⊢
    rw [Real.rpow_one] at h₂a
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h₂a hp.2
  have hEu : 2 * e / α ≤ (2 / α) * u ^ t := by
    change e ≤ u ^ t at hN3
    have hh := mul_le_mul_of_nonneg_left hN3 (by positivity : 0 ≤ 2 / α)
    convert hh using 1
    ring
  change (2 * e / α) ^ p ≤ _
  calc
    _ ≤ ((2 / α) * u ^ t) ^ p := Real.rpow_le_rpow (by positivity) hEu hp.1.le
    _ = (2 / α) ^ p * u ^ 2 := by
      rw [Real.mul_rpow (by positivity) (pow_nonneg hu₀ _), ← Real.rpow_natCast u t,
        ← Real.rpow_mul hu₀, show (t : ℝ) * p = 2 by unfold p; field_simp,
        show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    _ ≤ (2 / α) * u ^ 2 := mul_le_mul_of_nonneg_right hPow (sq_nonneg _)
    _ ≤ (2 / α) * (α / 10000) := mul_le_mul_of_nonneg_left huSq (by positivity)
    _ = _ := by field_simp; norm_num

/-- The entire extra error in the conclusion of the approximate bias--variance
proof is at most one hundredth of the original squared-error scale. -/
theorem errorIncrement_le {α η e E root : ℝ} {t : ℕ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (he : 0 ≤ e) (hE : 2 ≤ E) (hη : 6 * η ≤ α * E) (hroot : 1 ≤ root)
    (hd : 0 < d) (hde : (d : ℝ) * e ≤ α / 10000)
    (hpow : (2 * e / α) ^ (2 / (t : ℝ)) ≤ 1 / 5000) :
    2 * (η / 100 + e + (2 * e / α) ^ (2 / (t : ℝ))) +
      (4 / α) * (2 * e + 4 * (d : ℝ) * e / root) ≤ E / 100 := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hE₀ : 0 ≤ E := by linarith
  have heD : e ≤ (d : ℝ) * e := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hdR he
  have heSmall : e ≤ 1 / 10000 := (heD.trans hde).trans
    (div_le_div_of_nonneg_right hα₁ (by norm_num))
  have hEta := mul_le_mul_of_nonneg_right hα₁ hE₀
  have hR : 4 * (d : ℝ) * e / root ≤ 4 * (d : ℝ) * e :=
    div_le_self (by positivity) hroot
  have hSum : 2 * e + 4 * (d : ℝ) * e / root ≤ 6 * (α / 10000) := by
    nlinarith only [heD, hde, hR]
  have hScaled := mul_le_mul_of_nonneg_left hSum (by positivity : 0 ≤ 4 / α)
  have heq : (4 / α) * (6 * (α / 10000)) = (24 / 10000 : ℝ) := by field_simp; norm_num
  rw [heq] at hScaled
  linarith only [heSmall, hpow, hEta, hη, hScaled, hE]

/-- If a rank is chosen with the squared rank lower bound, it meets both
the repaired spectral-tail condition and the decoder's singular-value scale. -/
theorem recoveryRank_lower {t s : ℕ} (ht : 2 ≤ t) {α c : ℝ} (hα : 0 < α)
    (hα₁ : α ≤ 1) (hc₀ : 0 ≤ c) (hc : 3 ≤ c ^ 2)
    (hs : c ^ 2 * α ^ (-4 + 4 / (t : ℝ)) ≤ (s : ℝ)) :
    3 / α ≤ (s : ℝ) ∧ c * α ^ (-2 + 2 / (t : ℝ)) ≤ Real.sqrt s := by
  have hp := orderPower ht
  have hpow : α ^ (-1 : ℝ) ≤ α ^ (-4 + 4 / (t : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_ge hα hα₁
    rw [show (4 : ℝ) / t = 2 * (2 / t) by ring]
    linarith only [hp.2]
  constructor
  · rw [Real.rpow_neg_one] at hpow
    calc
      _ = 3 * α⁻¹ := div_eq_mul_inv _ _
      _ ≤ c ^ 2 * α ^ (-4 + 4 / (t : ℝ)) :=
        mul_le_mul hc hpow (inv_nonneg.mpr hα.le) (sq_nonneg c)
      _ ≤ _ := hs
  · have hsq : (c * α ^ (-2 + 2 / (t : ℝ))) ^ 2 = c ^ 2 * α ^ (-4 + 4 / (t : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (α ^ (-2 + 2 / (t : ℝ))) 2,
        ← Real.rpow_mul hα.le]
      norm_num only [Nat.cast_ofNat]
      rw [show (-2 + 2 / (t : ℝ)) * 2 = -4 + 4 / (t : ℝ) by ring]
    exact (Real.le_sqrt (mul_nonneg hc₀ (Real.rpow_nonneg hα.le _))
      (Nat.cast_nonneg s)).mpr (hsq ▸ hs)

/-- The spectral tail term in numerical decoding, preserving its dimension
correction for the final estimate. -/
theorem tailContribution {α μ Q e root tail : ℝ} {t : ℕ}
    (hα : 0 < α) (hμ : 0 ≤ μ) (hroot : 0 < root)
    (hScale : 2 * Q * α ^ (-2 + 2 / (t : ℝ)) ≤ root)
    (hTail : tail ≤ Q * μ / α + (d : ℝ) * e) :
    2 * tail / root ≤ μ * α ^ (1 - 2 / (t : ℝ)) + 2 * (d : ℝ) * e / root := by
  have hprod : α ^ (-2 + 2 / (t : ℝ)) * α ^ (1 - 2 / (t : ℝ)) = α⁻¹ := by
    rw [← Real.rpow_add hα,
      show -2 + 2 / (t : ℝ) + (1 - 2 / (t : ℝ)) = -1 by ring, Real.rpow_neg_one]
  have hMono := mul_le_mul_of_nonneg_right hScale
    (mul_nonneg hμ (Real.rpow_nonneg hα.le (1 - 2 / (t : ℝ))))
  rw [show (2 * Q * α ^ (-2 + 2 / (t : ℝ))) * (μ * α ^ (1 - 2 / (t : ℝ))) =
      (2 * Q * μ) * (α ^ (-2 + 2 / (t : ℝ)) * α ^ (1 - 2 / (t : ℝ))) by ring,
    hprod, ← div_eq_mul_inv] at hMono
  apply (div_le_iff₀ hroot).mpr
  rw [add_mul, div_mul_cancel₀ _ hroot.ne']
  ring_nf at hTail hMono ⊢
  linarith only [hTail, hMono]

/-- The covariance cap yields the two theorem scales. The factor `101/100`
allows the approved rational upper approximation for the strong covariance cap. -/
theorem physicalScale_upper {α j μ : ℝ} {t : ℕ} (hα : 0 < α)
    (hμ : μ ≤ (101 / 100 : ℝ) * (t : ℝ) * α ^ (-(2 * (j - 1)) / (t : ℝ))) :
    μ * α ^ (1 - 2 / (t : ℝ)) ≤ (101 / 100 : ℝ) * (α * errorScale α t j) := by
  have hh := mul_le_mul_of_nonneg_right hμ (Real.rpow_nonneg hα.le (1 - 2 / (t : ℝ)))
  rw [mul_assoc, ← Real.rpow_add hα,
    show -(2 * (j - 1)) / (t : ℝ) + (1 - 2 / (t : ℝ)) =
      1 + -(2 * j) / (t : ℝ) by ring, Real.rpow_add hα, Real.rpow_one] at hh
  unfold errorScale
  convert hh using 1
  ring

/-- Combine the top eigenvalue, nuclear tail and error of the decoder. -/
theorem decodedVariance_le {α μ Q η e E root tail eig v : ℝ} {t : ℕ}
    (hα : 0 < α) (hμ : 0 ≤ μ) (hroot : 0 < root)
    (hE : 0 ≤ E)
    (hScale : 2 * Q * α ^ (-2 + 2 / (t : ℝ)) ≤ root)
    (hμScale : μ * α ^ (1 - 2 / (t : ℝ)) ≤ (101 / 100 : ℝ) * (α * E))
    (hη : 6 * η ≤ α * E) (hTop : eig ≤ μ * α ^ (1 - 2 / (t : ℝ)))
    (hTail : tail ≤ Q * μ / α + (d : ℝ) * e)
    (hDecoded : v ≤ eig + 2 * (37 * η / 4 + 2 * tail / root) + η / 16) :
    v ≤ (585 / 96 : ℝ) * (101 / 100) * (α * E) + 4 * (d : ℝ) * e / root := by
  have hcon := tailContribution hα hμ hroot hScale hTail
  have hEα := mul_nonneg hα.le hE
  ring_nf at hDecoded hcon hμScale hη hTop hEα ⊢
  linarith only [hDecoded, hcon, hμScale, hη, hTop, hEα]

/-- The certificate bias--variance combination in every direction orthogonal
to the decoded subspace. -/
theorem kernel_biasVariance_le {α η e E root overlap a b v : ℝ} {t : ℕ}
    (hα : 0 < α) (ho : α / 2 < overlap) (he : 0 ≤ e) (hv : 0 ≤ v + e)
    (hE : 2 ≤ E)
    (hRaw : overlap * a ^ 2 ≤ 2 * overlap * b + 2 * v + e)
    (hBias : b ≤ 16 * E + η / 100 + e + (2 * e / α) ^ (2 / (t : ℝ)))
    (hVariance : v ≤ (585 / 96 : ℝ) * (101 / 100) * (α * E) + 4 * (d : ℝ) * e / root)
    (hIncrement : 2 * (η / 100 + e + (2 * e / α) ^ (2 / (t : ℝ))) +
      (4 / α) * (2 * e + 4 * (d : ℝ) * e / root) ≤ E / 100) :
    a ^ 2 ≤ 58 * E := by
  have hBV := overlap_biasVariance hα ho he hv hRaw
  have hVar := mul_le_mul_of_nonneg_left hVariance (by positivity : 0 ≤ 4 / α)
  have hcancel : (4 / α) * ((585 / 96 : ℝ) * (101 / 100) * (α * E)) =
      (585 / 24 : ℝ) * (101 / 100) * E := by
    field_simp
    ring
  rw [mul_add, hcancel] at hVar
  rw [mul_add] at hBV hIncrement
  linarith only [hBV, hBias, hVar, hIncrement, hE]

/-- A uniform directional bound on the kernel of an orthogonal projector
bounds the Euclidean norm of its projection residual. -/
theorem projectionResidual_le_of_direction
    (P : Matrix (Fin d) (Fin d) ℝ) (hP : P.IsSymm) (hPP : P * P = P)
    (y : Fin d → ℝ) {E : ℝ} (hE : 0 ≤ E)
    (hDirection : ∀ v : Fin d → ℝ, v ⬝ᵥ v = 1 → P *ᵥ v = 0 → (y ⬝ᵥ v) ^ 2 ≤ 58 * E) :
    Real.sqrt (((1 - P) *ᵥ y) ⬝ᵥ ((1 - P) *ᵥ y)) ≤ 8 * Real.sqrt E := by
  let z := (1 - P) *ᵥ y
  change Real.sqrt (z ⬝ᵥ z) ≤ _
  by_cases hz : z = 0
  · simp [hz]
  have hzKernel : P *ᵥ z = 0 := by
    dsimp only [z]
    rw [Matrix.mulVec_mulVec, mul_sub, mul_one, hPP, sub_self, Matrix.zero_mulVec]
  have hzDot : 0 < z ⬝ᵥ z := by
    rw [dot_self_eq_sum]
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := Function.ne_iff.mp hz
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  let root := Real.sqrt (z ⬝ᵥ z)
  let v := root⁻¹ • z
  have hroot : 0 < root := Real.sqrt_pos.2 hzDot
  have hrootSq : root ^ 2 = z ⬝ᵥ z := Real.sq_sqrt hzDot.le
  have hvDot : v ⬝ᵥ v = 1 := by
    dsimp only [v]
    rw [smul_dotProduct, dotProduct_smul, ← hrootSq]
    simp only [smul_eq_mul]
    field_simp
  have hvKernel : P *ᵥ v = 0 := by
    rw [show v = root⁻¹ • z by rfl, Matrix.mulVec_smul, hzKernel, smul_zero]
  have hzFixed : (1 - P) *ᵥ z = z := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hzKernel, sub_zero]
  have hyz : y ⬝ᵥ z = z ⬝ᵥ z := by
    calc
      y ⬝ᵥ z = y ⬝ᵥ ((1 - P) *ᵥ z) := by rw [hzFixed]
      _ = z ⬝ᵥ z := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_sub,
          Matrix.transpose_one, hP.eq]
  have hyv : y ⬝ᵥ v = root := by
    rw [show v = root⁻¹ • z by rfl, dotProduct_smul, hyz, ← hrootSq]
    simp only [smul_eq_mul]
    field_simp
  have hbound := hDirection v hvDot hvKernel
  rw [hyv, hrootSq] at hbound
  have h64 : z ⬝ᵥ z ≤ 64 * E := by linarith only [hbound, hE]
  calc
    _ ≤ Real.sqrt (64 * E) := Real.sqrt_le_sqrt h64
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num)]
      have h8 := Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)
      norm_num at h8
      rw [h8]

theorem sqrt_errorScale {α j : ℝ} {t : ℕ} (hα : 0 < α) :
    Real.sqrt (errorScale α t j) = Real.sqrt t * α ^ (-j / (t : ℝ)) := by
  unfold errorScale
  rw [Real.sqrt_mul (Nat.cast_nonneg t), Real.sqrt_eq_rpow (α ^ (-(2 * j) / (t : ℝ))),
    ← Real.rpow_mul hα.le, show (-(2 * j) / (t : ℝ)) * (1 / 2) = -j / (t : ℝ) by ring]

/-- The diagonal repair contributes exactly the squared norm times its slack. -/
theorem quad_shift (M : Matrix (Fin d) (Fin d) ℝ) (e : ℝ) (v : Fin d → ℝ) :
    quad (M + e • 1) v = quad M v + e * (v ⬝ᵥ v) := by
  unfold quad
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]

/-- From evaluated certificate inequalities, repaired spectral bounds and the
decoder estimate to the additive and strong conclusions of Theorem A.64.
Use `j = 1, Q = 9, μ = t` or `j = 2, Q = 14, μ = κ`. -/
theorem certificateProjectionBound {t s r : ℕ} (hd : 0 < d) (ht : 2 ≤ t) (hs : 1 ≤ s)
    {α η e R j Q μ overlap : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (hη : 0 < η) (he : 0 ≤ e) (hR : 1 ≤ R) (hj : 0 ≤ j) (hμ : 0 ≤ μ)
    (hEta : 6 * η ≤ α * errorScale α t j)
    (hN3 : e ≤ (α * min η 1 / (100 * d * R ^ 2)) ^ t)
    (hOverlap : α / 2 < overlap)
    (hScale : 2 * Q * α ^ (-2 + 2 / (t : ℝ)) ≤ Real.sqrt s)
    (hMuScale : μ ≤ (101 / 100 : ℝ) * (t : ℝ) * α ^ (-(2 * (j - 1)) / (t : ℝ)))
    (P : Matrix (Fin d) (Fin d) ℝ) (hP : P.IsSymm) (hPP : P * P = P)
    (y : Fin d → ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian)
    (hMpos : IsPSD (M + e • (1 : Matrix (Fin d) (Fin d) ℝ)))
    (I : Finset (Fin d)) (hTail : nuclearTail hM I ≤ Q * μ / α + (d : ℝ) * e)
    (hTop : ∀ hi : r < Fintype.card (Fin d), hM.eigenvalues₀ ⟨r, hi⟩ ≤ μ * α ^ (1 - 2 / (t : ℝ)))
    (hDecode : ∀ v : Fin d → ℝ, v ⬝ᵥ v = 1 → P *ᵥ v = 0 →
      ∃ hi : r < Fintype.card (Fin d), quad M v ≤ hM.eigenvalues₀ ⟨r, hi⟩ +
        2 * (37 * η / 4 + 2 * nuclearTail hM I / Real.sqrt s) + η / 16)
    (bias moment : (Fin d → ℝ) → ℝ)
    (hBV : ∀ v, v ⬝ᵥ v = 1 → P *ᵥ v = 0 →
      overlap * (y ⬝ᵥ v) ^ 2 ≤ 2 * overlap * bias v + 2 * quad M v + e)
    (hMoment : ∀ v, v ⬝ᵥ v = 1 → P *ᵥ v = 0 →
      moment v ≤ normalizedMomentCap α t j + 2 * e / α)
    (hHolder : ∀ v, v ⬝ᵥ v = 1 → P *ᵥ v = 0 →
      let l := holderParameter t η (moment v)
      bias v ≤ (2 / (t : ℝ)) * l ^ (1 - (t : ℝ) / 2) * moment v + (1 - 2 / (t : ℝ)) * l + e) :
    Real.sqrt (((1 - P) *ᵥ y) ⬝ᵥ ((1 - P) *ᵥ y)) ≤ 8 * Real.sqrt t * α ^ (-j / (t : ℝ)) := by
  rw [mul_assoc, ← sqrt_errorScale hα]
  have hE := errorScale_ge_two hα hα₁ ht hj
  apply projectionResidual_le_of_direction P hP hPP y (by linarith only [hE])
  intro v hv hvNull
  obtain ⟨hi, hDecoded⟩ := hDecode v hv hvNull
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hRoot : 1 ≤ Real.sqrt (s : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hsR
  have hVariance := decodedVariance_le hα hμ (by positivity : 0 < Real.sqrt (s : ℝ))
    (by linarith only [hE] : 0 ≤ errorScale α t j) hScale (physicalScale_upper hα hMuScale)
    hEta (hTop hi) hTail hDecoded
  have hBV' := hBV v hv hvNull
  have hBias := normalizedBias_le hα ht hη he (hMoment v hv hvNull) (hHolder v hv hvNull)
  obtain ⟨hde, hpow⟩ := n3_biasVariance_small hd ht hα hα₁ hη.le hR he hN3
  have hIncrement := errorIncrement_le hα hα₁ he hE hEta hRoot hd hde hpow
  have hvpos : 0 ≤ quad M v + e := by
    have hp := hMpos.2 v
    change 0 ≤ quad (M + e • (1 : Matrix (Fin d) (Fin d) ℝ)) v at hp
    simpa only [quad_shift, hv, mul_one] using hp
  exact kernel_biasVariance_le hα hOverlap he hvpos hE hBV' hBias hVariance hIncrement

/-- The radius constraint and numerical PSD repair imply the decoder's
nuclear budget. -/
theorem nuclear_le_radius (hd : 0 < d) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) {e R : ℝ} (he : 0 ≤ e) (hR : 1 ≤ R) (hed : (d : ℝ) * e ≤ 1 / 10000)
    (hMpos : IsPSD (M + e • (1 : Matrix (Fin d) (Fin d) ℝ)))
    (hTrace : Matrix.trace M ≤ R ^ 2 + e) : nuclear hM ≤ 2 * R ^ 2 := by
  have hMlo (x : Fin d → ℝ) : (-e) * (x ⬝ᵥ x) ≤ quad M x := by
    have hp := hMpos.2 x
    change 0 ≤ quad (M + e • (1 : Matrix (Fin d) (Fin d) ℝ)) x at hp
    rw [quad_shift] at hp
    linarith only [hp]
  have hMhi (x : Fin d → ℝ) : quad M x ≤ frobNorm M * (x ⬝ᵥ x) :=
    (le_abs_self _).trans (ListDecoding.NumericalDecode.abs_quad_le_frob M x)
  unfold nuclear
  calc
    _ ≤ ∑ i, (hM.eigenvalues i + 2 * e) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := (eig_weighted_bounds hM hMlo hMhi i).1
      apply abs_le.mpr
      constructor <;> linarith only [hi, he]
    _ = Matrix.trace M + 2 * ((d : ℝ) * e) := by
      rw [Finset.sum_add_distrib, ← trace_specIdx' hM, specIdx_eigenvalues]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ 2 * R ^ 2 := by
      have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hE := mul_le_mul_of_nonneg_right hdR he
      have hR₂ : 1 ≤ R ^ 2 := by nlinarith only [hR, sq_nonneg (R - 1)]
      linarith only [hE, hR₂, hTrace, hed]

end ListDecoding.CertificateUtility
