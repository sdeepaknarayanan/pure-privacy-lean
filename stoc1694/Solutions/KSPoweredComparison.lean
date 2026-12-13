import Solutions.KSGaussianEnvelope

/-! Lemma 8.12: the normalized sum of component powers and power of their sum.
The input normalizer is required only for the power of the sum; the other is derived.
These are actual probability measures, and the sharp factor is `2^(1-α)`. -/

set_option autoImplicit false

namespace PurePrivacy1694.KS.PoweredComparison

open MeasureTheory Powered GaussianEnvelope
open scoped ENNReal

noncomputable section

theorem two_power_bounds (a b α : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    (a + b) ^ α ≤ a ^ α + b ^ α ∧
      a ^ α + b ^ α ≤ (2 : ℝ) ^ (1 - α) * (a + b) ^ α := by
  constructor
  · exact Real.rpow_add_le_add_rpow ha hb hα hα1
  · have hc := (Real.concaveOn_rpow hα hα1).2 ha hb
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
    simp only [smul_eq_mul] at hc
    have hid : ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) ^ α =
        (1 / 2 : ℝ) ^ α * (a + b) ^ α := by
      rw [show (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (1 / 2 : ℝ) * (a + b) by ring,
        Real.mul_rpow (by norm_num) (add_nonneg ha hb)]
    have hfactor : (2 : ℝ) ^ (1 - α) = 2 * (1 / 2 : ℝ) ^ α := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one, Real.div_rpow (by norm_num) (by norm_num),
        Real.one_rpow]
      ring
    rw [hid] at hc
    rw [hfactor]
    linarith

variable {Ω : Type*} [MeasurableSpace Ω]

def sumPoweredDensity (α : ℝ) (a b : Ω → ℝ) (x : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal ((a x) ^ α + (b x) ^ α)

def poweredSumDensity (α : ℝ) (a b : Ω → ℝ) (x : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal ((a x + b x) ^ α)

omit [MeasurableSpace Ω] in
theorem powered_density_bounds (α : ℝ) (a b : Ω → ℝ) (x : Ω)
    (ha : 0 ≤ a x) (hb : 0 ≤ b x) (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    poweredSumDensity α a b x ≤ sumPoweredDensity α a b x ∧
    sumPoweredDensity α a b x ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 - α)) * poweredSumDensity α a b x := by
  obtain ⟨hl, hu⟩ := two_power_bounds (a x) (b x) α ha hb hα hα1
  constructor
  · exact ENNReal.ofReal_le_ofReal hl
  · simpa only [sumPoweredDensity, poweredSumDensity,
      ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 - α))] using ENNReal.ofReal_le_ofReal hu

theorem sumPowered_normalizer (μ : Measure Ω) (α : ℝ) (a b : Ω → ℝ)
    (ha : ∀ᵐ x ∂μ, 0 ≤ a x) (hb : ∀ᵐ x ∂μ, 0 ≤ b x) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (h0 : densityNormalizer μ (poweredSumDensity α a b) ≠ 0)
    (htop : densityNormalizer μ (poweredSumDensity α a b) ≠ ∞) :
    densityNormalizer μ (sumPoweredDensity α a b) ≠ 0 ∧
    densityNormalizer μ (sumPoweredDensity α a b) ≠ ∞ := by
  have hlo : densityNormalizer μ (poweredSumDensity α a b) ≤
      densityNormalizer μ (sumPoweredDensity α a b) := by
    apply lintegral_mono_ae
    filter_upwards [ha, hb] with x hx hx'
    exact (powered_density_bounds α a b x hx hx' hα hα1).1
  have hup : densityNormalizer μ (sumPoweredDensity α a b) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (1 - α)) * densityNormalizer μ (poweredSumDensity α a b) := by
    apply le_trans (lintegral_mono_ae ?_)
      (le_of_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top))
    filter_upwards [ha, hb] with x hx hx'
    exact (powered_density_bounds α a b x hx hx' hα hα1).2
  exact ⟨ne_bot_of_le_ne_bot h0 hlo,
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop) hup⟩

def localizedLaw (μ : Measure Ω) (α : ℝ) (a b : Ω → ℝ)
    (h0 : densityNormalizer μ (poweredSumDensity α a b) ≠ 0)
    (htop : densityNormalizer μ (poweredSumDensity α a b) ≠ ∞) : ProbabilityMeasure Ω :=
  normalizedDensity μ (poweredSumDensity α a b) h0 htop

def symmetrizedLaw (μ : Measure Ω) (α : ℝ) (a b : Ω → ℝ)
    (ha : ∀ᵐ x ∂μ, 0 ≤ a x) (hb : ∀ᵐ x ∂μ, 0 ≤ b x) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (h0 : densityNormalizer μ (poweredSumDensity α a b) ≠ 0)
    (htop : densityNormalizer μ (poweredSumDensity α a b) ≠ ∞) : ProbabilityMeasure Ω :=
  normalizedDensity μ (sumPoweredDensity α a b)
    (sumPowered_normalizer μ α a b ha hb hα hα1 h0 htop).1
    (sumPowered_normalizer μ α a b ha hb hα hα1 h0 htop).2

/-- Equation (8.39) for every measurable event, including α=0 and α=1. -/
theorem powered_laws_comparison (μ : Measure Ω) (α : ℝ) (a b : Ω → ℝ)
    (ha : ∀ᵐ x ∂μ, 0 ≤ a x) (hb : ∀ᵐ x ∂μ, 0 ≤ b x) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (h0 : densityNormalizer μ (poweredSumDensity α a b) ≠ 0)
    (htop : densityNormalizer μ (poweredSumDensity α a b) ≠ ∞)
    (A : Set Ω) (hA : MeasurableSet A) :
    (symmetrizedLaw μ α a b ha hb hα hα1 h0 htop : Measure Ω).real A ≤
      (2 : ℝ) ^ (1 - α) * (localizedLaw μ α a b h0 htop : Measure Ω).real A ∧
    (localizedLaw μ α a b h0 htop : Measure Ω).real A ≤
      (2 : ℝ) ^ (1 - α) * (symmetrizedLaw μ α a b ha hb hα hα1 h0 htop : Measure Ω).real A := by
  have hh : ∀ᵐ x ∂μ,
      poweredSumDensity α a b x ≤ sumPoweredDensity α a b x ∧
      sumPoweredDensity α a b x ≤
        ENNReal.ofReal ((2 : ℝ) ^ (1 - α)) * poweredSumDensity α a b x := by
    filter_upwards [ha, hb] with x hx hx'
    exact powered_density_bounds α a b x hx hx' hα hα1
  obtain ⟨hf0, hftop⟩ := sumPowered_normalizer μ α a b ha hb hα hα1 h0 htop
  have hforward := normalizedDensity_event_le_two_constants μ _ _
    (ENNReal.ofReal ((2 : ℝ) ^ (1 - α))) 1 ENNReal.ofReal_ne_top (by simp)
    hf0 hftop h0 htop (hh.mono fun _ h => h.2) (by simpa using hh.mono (fun _ h => h.1)) A hA
  have hbackward := normalizedDensity_event_le_two_constants μ _ _
    1 (ENNReal.ofReal ((2 : ℝ) ^ (1 - α))) (by simp) ENNReal.ofReal_ne_top
    h0 htop hf0 hftop (by simpa using hh.mono (fun _ h => h.1)) (hh.mono fun _ h => h.2) A hA
  simp only [one_mul, mul_one] at hforward hbackward
  constructor
  · have h := ENNReal.toReal_mono (by finiteness) hforward
    simpa only [symmetrizedLaw, localizedLaw, measureReal_def, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 - α))] using h
  · have h := ENNReal.toReal_mono (by finiteness) hbackward
    simpa only [symmetrizedLaw, localizedLaw, measureReal_def, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 - α))] using h

omit [MeasurableSpace Ω] in
/-- This sum density is exactly the density used by the previous powered-component law. -/
theorem sumPoweredDensity_eq_poweredDensity (α : ℝ) (J : Bool → Ω → ℝ) :
    sumPoweredDensity α (J true) (J false) = poweredDensity α J := by
  funext x
  simp [sumPoweredDensity, poweredDensity, poweredSignSum, add_comm]

/-- The comparison concerns the existing component-law construction, not a separate
unrelated distribution. Reflection identifies its normalizer with 2Z+ upstream. -/
theorem symmetrizedLaw_eq_poweredComponentLaw (μ : Measure Ω) (α : ℝ) (J : Bool → Ω → ℝ)
    (ha : ∀ᵐ x ∂μ, 0 ≤ J true x) (hb : ∀ᵐ x ∂μ, 0 ≤ J false x)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (h0 : densityNormalizer μ (poweredSumDensity α (J true) (J false)) ≠ 0)
    (htop : densityNormalizer μ (poweredSumDensity α (J true) (J false)) ≠ ∞)
    (hP0 : densityNormalizer μ (poweredDensity α J) ≠ 0)
    (hPtop : densityNormalizer μ (poweredDensity α J) ≠ ∞) :
    symmetrizedLaw μ α (J true) (J false) ha hb hα hα1 h0 htop =
      poweredComponentLaw μ α J hP0 hPtop := by
  simp only [symmetrizedLaw, poweredComponentLaw, sumPoweredDensity_eq_poweredDensity]

/-- The literal two-sided form of equation (8.39), for the constructed probability laws. -/
theorem lemma8_17 (μ : Measure Ω) (α : ℝ) (a b : Ω → ℝ)
    (ha : ∀ᵐ x ∂μ, 0 ≤ a x) (hb : ∀ᵐ x ∂μ, 0 ≤ b x) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (h0 : densityNormalizer μ (poweredSumDensity α a b) ≠ 0)
    (htop : densityNormalizer μ (poweredSumDensity α a b) ≠ ∞)
    (A : Set Ω) (hA : MeasurableSet A) :
    (2 : ℝ) ^ (α - 1) * (localizedLaw μ α a b h0 htop : Measure Ω).real A ≤
        (symmetrizedLaw μ α a b ha hb hα hα1 h0 htop : Measure Ω).real A ∧
    (symmetrizedLaw μ α a b ha hb hα hα1 h0 htop : Measure Ω).real A ≤
      (2 : ℝ) ^ (1 - α) * (localizedLaw μ α a b h0 htop : Measure Ω).real A := by
  obtain ⟨hf, hb'⟩ := powered_laws_comparison μ α a b ha hb hα hα1 h0 htop A hA
  have hcancel : (2 : ℝ) ^ (α - 1) * (2 : ℝ) ^ (1 - α) = 1 := by
    rw [← Real.rpow_add (by norm_num), show α - 1 + (1 - α) = 0 by ring, Real.rpow_zero]
  constructor
  · calc
      _ ≤ (2 : ℝ) ^ (α - 1) * ((2 : ℝ) ^ (1 - α) *
          (symmetrizedLaw μ α a b ha hb hα hα1 h0 htop : Measure Ω).real A) :=
        mul_le_mul_of_nonneg_left hb' (Real.rpow_nonneg (by norm_num) _)
      _ = _ := by rw [← mul_assoc, hcancel, one_mul]
  · exact hf

/-- Pointwise density value of a normalized measure, relative to its output base. -/
def normalizedValue (μ : Measure Ω) (f : Ω → ℝ≥0∞) (x : Ω) : ℝ≥0∞ :=
  (densityNormalizer μ f)⁻¹ * f x

/-- The pointwise counterpart of the two-constant normalized event comparison. -/
theorem normalizedValue_le (μ : Measure Ω) (f g : Ω → ℝ≥0∞) (C D : ℝ≥0∞)
    (hD : D ≠ ∞)
    (hf0 : densityNormalizer μ f ≠ 0) (hftop : densityNormalizer μ f ≠ ∞)
    (hg0 : densityNormalizer μ g ≠ 0) (hgtop : densityNormalizer μ g ≠ ∞)
    (hgf : ∀ᵐ y ∂μ, g y ≤ D * f y) (x : Ω) (hfg : f x ≤ C * g x) :
    normalizedValue μ f x ≤ (D * C) * normalizedValue μ g x := by
  have hZ : densityNormalizer μ g ≤ D * densityNormalizer μ f :=
    (lintegral_mono_ae hgf).trans_eq (lintegral_const_mul' D f hD)
  have hratio : (densityNormalizer μ f)⁻¹ * densityNormalizer μ g ≤ D := by
    apply (ENNReal.inv_mul_le_iff hf0 hftop).mpr
    simpa only [mul_comm] using hZ
  have hback : (densityNormalizer μ f)⁻¹ ≤ D * (densityNormalizer μ g)⁻¹ := by
    calc
      _ = ((densityNormalizer μ f)⁻¹ * densityNormalizer μ g) *
          (densityNormalizer μ g)⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel hg0 hgtop, mul_one]
      _ ≤ _ := mul_le_mul' hratio le_rfl
  unfold normalizedValue
  calc
    _ ≤ (D * (densityNormalizer μ g)⁻¹) * (C * g x) := mul_le_mul' hback hfg
    _ = _ := by ring

/-- Equation (8.39) pointwise, with the normalizers of the constructed laws.
Only nonnegativity at the selected point and almost everywhere is needed. -/
theorem lemma8_17_density (μ : Measure Ω) (α : ℝ) (a b : Ω → ℝ)
    (ha : ∀ᵐ y ∂μ, 0 ≤ a y) (hb : ∀ᵐ y ∂μ, 0 ≤ b y) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (h0 : densityNormalizer μ (poweredSumDensity α a b) ≠ 0)
    (htop : densityNormalizer μ (poweredSumDensity α a b) ≠ ∞)
    (x : Ω) (hax : 0 ≤ a x) (hbx : 0 ≤ b x) :
    (2 : ℝ) ^ (α - 1) * (normalizedValue μ (poweredSumDensity α a b) x).toReal ≤
        (normalizedValue μ (sumPoweredDensity α a b) x).toReal ∧
    (normalizedValue μ (sumPoweredDensity α a b) x).toReal ≤
      (2 : ℝ) ^ (1 - α) * (normalizedValue μ (poweredSumDensity α a b) x).toReal := by
  have hh : ∀ᵐ y ∂μ,
      poweredSumDensity α a b y ≤ sumPoweredDensity α a b y ∧
      sumPoweredDensity α a b y ≤
        ENNReal.ofReal ((2 : ℝ) ^ (1 - α)) * poweredSumDensity α a b y := by
    filter_upwards [ha, hb] with y hy hy'
    exact powered_density_bounds α a b y hy hy' hα hα1
  obtain ⟨hl, hu⟩ := powered_density_bounds α a b x hax hbx hα hα1
  obtain ⟨hf0, hftop⟩ := sumPowered_normalizer μ α a b ha hb hα hα1 h0 htop
  have hf := normalizedValue_le μ _ _ (ENNReal.ofReal ((2 : ℝ) ^ (1 - α))) 1
    (by simp) hf0 hftop h0 htop (by simpa using hh.mono (fun _ h => h.1)) x hu
  have hr := normalizedValue_le μ _ _ 1 (ENNReal.ofReal ((2 : ℝ) ^ (1 - α)))
    ENNReal.ofReal_ne_top h0 htop hf0 hftop (hh.mono fun _ h => h.2) x (by simpa using hl)
  simp only [one_mul, mul_one] at hf hr
  have hfn : normalizedValue μ (sumPoweredDensity α a b) x ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hf0) ENNReal.ofReal_ne_top
  have hgn : normalizedValue μ (poweredSumDensity α a b) x ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr h0) ENNReal.ofReal_ne_top
  have hfr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgn) hf
  have hrr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfn) hr
  simp only [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 - α))] at hfr hrr
  have hcancel : (2 : ℝ) ^ (α - 1) * (2 : ℝ) ^ (1 - α) = 1 := by
    rw [← Real.rpow_add (by norm_num), show α - 1 + (1 - α) = 0 by ring, Real.rpow_zero]
  constructor
  · calc
      _ ≤ (2 : ℝ) ^ (α - 1) * ((2 : ℝ) ^ (1 - α) *
          (normalizedValue μ (sumPoweredDensity α a b) x).toReal) :=
        mul_le_mul_of_nonneg_left hrr (Real.rpow_nonneg (by norm_num) _)
      _ = _ := by rw [← mul_assoc, hcancel, one_mul]
  · exact hfr

end

end PurePrivacy1694.KS.PoweredComparison
