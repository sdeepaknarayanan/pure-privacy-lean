module

public import ListDecoding.ScoreMixture
public import MaxCut.ParamTools
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Rational approximation of the A.69 weights

A Taylor polynomial is only evaluated at arguments of magnitude at most one. Larger
arguments are handled by division by an integer and powering. The logarithm of the
requested precision determines the Taylor length.
-/

@[expose] public section

namespace ListDecoding.ScoreMixture

/-- Number of Taylor terms sufficient for absolute error at most `δ`. -/
def expTerms (δ : ℚ) : ℕ := MaxCut.clogQ (4 / δ) + 1

theorem expTerms_error {δ : ℚ} (hδ : 0 < δ) :
    (MaxCut.expErr (expTerms δ) : ℝ) ≤ δ := by
  have hpow := MaxCut.le_two_pow_clogQ_real (4 / δ)
  push_cast at hpow
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  apply (MaxCut.expErr_le (show 1 ≤ expTerms δ by unfold expTerms; omega)).trans
  rw [expTerms, pow_succ]
  have hden : 0 < (2 : ℝ) ^ MaxCut.clogQ (4 / δ) * 2 := by positivity
  apply (div_le_iff₀ hden).mpr
  have hx := (div_le_iff₀ hδ').mp hpow
  nlinarith

/-- A rational approximate exponential with multiplicative tolerance `e^(±a)`. -/
def expWeight (a x : ℚ) : ℚ :=
  let scale := ⌈|x|⌉₊ + 1
  let y := x / scale
  MaxCut.expSum (expTerms (a / (8 * scale))) y ^ scale

theorem expWeight_bounds {a x : ℚ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    ExpBounds (a : ℝ) a (expWeight a x : ℝ) (Real.exp x) := by
  let m := ⌈|x|⌉₊ + 1
  let y : ℚ := x / m
  let tol : ℚ := a / (8 * m)
  have hm : 0 < m := Nat.zero_lt_succ _
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hd : 0 < tol := by unfold tol; positivity
  have hy : |(y : ℝ)| ≤ 1 := by
    have hs := Nat.le_ceil |x|
    have hx : |x| ≤ (m : ℚ) := by unfold m; push_cast; linarith
    have hyq : |y| ≤ 1 := by
      unfold y
      rw [abs_div, abs_of_nonneg (show (0 : ℚ) ≤ (m : ℚ) by positivity), div_le_one₀ (by positivity)]
      exact hx
    exact_mod_cast hyq
  have hfloor : (1/4 : ℝ) ≤ Real.exp y := by
    apply le_trans _ (Real.exp_le_exp.mpr ((abs_le.mp hy).1))
    rw [Real.exp_neg]
    have hi := inv_anti₀ (by positivity : 0 < Real.exp 1)
      (Real.exp_one_lt_three.le.trans (by norm_num : (3 : ℝ) ≤ 4))
    simpa using hi
  have habs := (MaxCut.abs_exp_sub_expSum_le (N := expTerms tol)
      (Nat.zero_lt_succ _) hy).trans (expTerms_error hd)
  let γ : ℝ := (a : ℝ) / (2 * m)
  have hγ : 0 ≤ γ := by unfold γ; positivity
  have hγ₁ : γ ≤ 1/2 := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have ha' : (a : ℝ) ≤ 1 := by exact_mod_cast ha₁
    unfold γ
    apply (div_le_iff₀ (by positivity : 0 < 2 * (m : ℝ))).mpr
    linarith
  have hbound : (tol : ℝ) ≤ γ * Real.exp y := by
    have h := mul_le_mul_of_nonneg_left hfloor hγ
    calc
      _ = γ * (1 / 4) := by unfold tol γ; push_cast; ring
      _ ≤ _ := h
  have hh := abs_le.mp (habs.trans hbound)
  have hz : ExpBounds (2 * γ) (2 * γ) (MaxCut.expSum (expTerms tol) y : ℝ) (Real.exp y) := by
    apply relative_bounds hγ hγ₁ (Real.exp_nonneg _)
    · linarith
    · linarith
  have hlow : 0 ≤ Real.exp (-(2 * γ)) * Real.exp y := by positivity
  have hnon := hlow.trans hz.1
  have h₁ := pow_le_pow_left₀ hlow hz.1 m
  have h₂ := pow_le_pow_left₀ hnon hz.2 m
  have hae : (m : ℝ) * (2 * γ) = (a : ℝ) := by unfold γ; field_simp
  have hye : (m : ℝ) * (y : ℝ) = (x : ℝ) := by unfold y; push_cast; field_simp
  have hw : (expWeight a x : ℝ) = (MaxCut.expSum (expTerms tol) y : ℝ) ^ m := by
    simp only [expWeight, Rat.cast_pow, y, tol, m]
  rw [mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, hye,
    mul_neg, hae, ← hw] at h₁
  rw [mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, hye, hae, ← hw] at h₂
  exact ⟨h₁, h₂⟩


private theorem oneMinusExp_lower {y : ℝ} (hy : 0 ≤ y) (hy₁ : y ≤ 1) :
    y / 2 ≤ 1 - Real.exp (-y) := by
  have h := Real.add_one_le_exp y
  have ht : 0 < 1 + y := by positivity
  have hiz := inv_anti₀ ht (by linarith : 1 + y ≤ Real.exp y)
  rw [Real.exp_neg]
  have h₁ : y / 2 ≤ 1 - (1 + y)⁻¹ := by
    have hf : (y / 2) * (1 + y) ≤ y := by nlinarith [mul_le_mul_of_nonneg_left hy₁ hy]
    have he := (le_div_iff₀ ht).2 hf
    have hdiff : y / (1 + y) = 1 - (1 + y)⁻¹ := by field_simp; ring
    rwa [← hdiff]
  linarith

/-- Approximate the small difference (1-e^{-y}) by requiring absolute Taylor precision
proportional to (y). -/
def oneMinusExpWeight (a y : ℚ) : ℚ :=
  1 - MaxCut.expSum (expTerms (a * y / 4)) (-y)

theorem oneMinusExpWeight_bounds {a y : ℚ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hy : 0 < y) (hy₁ : y ≤ 1) :
    ExpBounds (a : ℝ) a (oneMinusExpWeight a y : ℝ) (1 - Real.exp (-y)) := by
  have hy' : 0 < (y : ℝ) := by exact_mod_cast hy
  have hy₁' : (y : ℝ) ≤ 1 := by exact_mod_cast hy₁
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have ha₁' : (a : ℝ) ≤ 1 := by exact_mod_cast ha₁
  have harg : |((-y : ℚ) : ℝ)| ≤ 1 := by
    rw [Rat.cast_neg, abs_neg, abs_of_pos hy']
    exact hy₁'
  have h := (MaxCut.abs_exp_sub_expSum_le (N := expTerms (a * y / 4))
    (Nat.zero_lt_succ _) harg).trans (expTerms_error (by positivity))
  have hfloor := oneMinusExp_lower hy'.le hy₁'
  have hErr : |(oneMinusExpWeight a y : ℝ) - (1 - Real.exp (-y))| ≤
      (a : ℝ) / 2 * (1 - Real.exp (-y)) := by
    unfold oneMinusExpWeight
    push_cast
    rw [show 1 - (MaxCut.expSum (expTerms (a * y / 4)) (-y) : ℝ) - (1 - Real.exp (-y)) =
      Real.exp (-y) - (MaxCut.expSum (expTerms (a * y / 4)) (-y) : ℝ) by ring]
    push_cast at h
    apply h.trans
    nlinarith [mul_le_mul_of_nonneg_left hfloor ha'.le]
  have habs := abs_le.mp hErr
  have hh := relative_bounds (show (0 : ℝ) ≤ a / 2 by positivity)
    (by linarith : (a : ℝ) / 2 ≤ 1 / 2) (by linarith : 0 ≤ 1 - Real.exp (-y))
    (show (1 - (a : ℝ) / 2) * (1 - Real.exp (-y)) ≤ (oneMinusExpWeight a y : ℝ) by linarith)
    (show (oneMinusExpWeight a y : ℝ) ≤ (1 + (a : ℝ) / 2) * (1 - Real.exp (-y)) by linarith)
  convert hh <;> ring

/-- The baseline weight is formed by reciprocating a positive rational approximation. -/
def baselineWeight (a lam : ℚ) : ℚ := (oneMinusExpWeight a lam)⁻¹

/-- A nonfinal threshold uses the stable product formula; the top threshold uses only
its exponential. -/
def thresholdWeight (a lam ζ T : ℚ) (k : ℕ) (last : Bool) : ℚ :=
  expWeight (a / 2) (lam * (k - T)) *
    if last then 1 else oneMinusExpWeight (a / 2) ζ

theorem thresholdWeight_bounds {a lam ζ T : ℚ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hζ : 0 < ζ) (hζ₁ : ζ ≤ 1) (k : ℕ) (last : Bool) :
    ExpBounds (a : ℝ) a (thresholdWeight a lam ζ T k last : ℝ)
      (Real.exp ((lam : ℝ) * ((k : ℝ) - T)) * (if last then 1 else 1 - Real.exp (-ζ))) := by
  have hx := expWeight_bounds (a := a / 2) (x := lam * (k - T))
    (by positivity) (by linarith)
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  cases last
  · have hsmall := oneMinusExpWeight_bounds (a := a / 2) (by positivity) (by linarith) hζ hζ₁
    have hζ' : 0 < (ζ : ℝ) := by exact_mod_cast hζ
    have hmin := oneMinusExp_lower hζ'.le (by exact_mod_cast hζ₁)
    have hmul := hx.mul hsmall (Real.exp_nonneg _) (by linarith : 0 ≤ 1 - Real.exp (-ζ))
    convert hmul using 1 <;> push_cast <;> simp [thresholdWeight]
  · simp only [thresholdWeight, ite_true, mul_one]
    push_cast at hx
    exact hx.mono (Real.exp_nonneg _) (by linarith) (by linarith)

end ListDecoding.ScoreMixture
