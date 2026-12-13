import Solutions.PrivacyExtension

/-!
# Fractional powering and normalization in Lemma 8.15

The output laws are normalized `withDensity` probability measures on an arbitrary
base measure (in the application, volume restricted to the public output ball).
Component comparisons are raised to the real power, a sign permutation is removed
by summation, and normalization incurs exactly the second comparison factor.

The file also proves the unit-center Gaussian kernel comparison (8.40) and the
algebraic restoration of discarded common-domain tails (8.42). It does not prove
the latent tail bounds, smooth decoder/RIP geometry, or the sampler density envelope.
Positivity and finiteness of the powered normalizers remain explicit hypotheses.
-/

set_option autoImplicit false

namespace PurePrivacy1694.KS.Powered

open MeasureTheory
open scoped BigOperators ENNReal RealInnerProductSpace

noncomputable section

section GaussianKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Gaussian kernel without its common normalizing constant, which cancels in ratios. -/
def gaussianKernel (κ : ℝ) (y u : E) : ℝ := Real.exp (-κ * ‖y - u‖ ^ 2 / 2)

/-- Equation (8.40), with `κ = n/σ²`: unit center norms cancel exactly. -/
theorem gaussianKernel_unit_ratio (κ R : ℝ) (y u v : E)
    (hκ : 0 ≤ κ) (hy : ‖y‖ ≤ R) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    gaussianKernel κ y u ≤ Real.exp (2 * κ * R) * gaussianKernel κ y v := by
  have hinner : ⟪y, u - v⟫ ≤ 2 * R := by
    calc
      _ ≤ ‖y‖ * ‖u - v‖ := real_inner_le_norm _ _
      _ ≤ ‖y‖ * (‖u‖ + ‖v‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg y)
      _ ≤ 2 * R := by rw [hu, hv]; nlinarith
  have hdiff : -κ * ‖y - u‖ ^ 2 / 2 =
      κ * ⟪y, u - v⟫ + (-κ * ‖y - v‖ ^ 2 / 2) := by
    rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right, hu, hv]
    ring
  unfold gaussianKernel
  rw [hdiff, Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  nlinarith

end GaussianKernel

/-- Restoring nonnegative discarded parts gives the common-domain comparison (8.42). -/
theorem restore_common_domain (I J I' J' c t : ℝ)
    (ht : 0 ≤ t)
    (hJ : J ≤ (1 + t) * I) (hJ' : I' ≤ J') (hcommon : I ≤ Real.exp c * I') :
    J ≤ (Real.exp c * (1 + t)) * J' := by
  calc
    J ≤ (1 + t) * I := hJ
    _ ≤ (1 + t) * (Real.exp c * I') := mul_le_mul_of_nonneg_left hcommon (by linarith)
    _ = (Real.exp c * (1 + t)) * I' := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hJ' (by positivity)

section Normalization

variable {Ω : Type*} [MeasurableSpace Ω]

def densityNormalizer (μ : Measure Ω) (f : Ω → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ x, f x ∂μ

/-- Normalize an actual density measure, with its necessary nonzero/finite mass hypotheses. -/
def normalizedDensity (μ : Measure Ω) (f : Ω → ℝ≥0∞)
    (h0 : densityNormalizer μ f ≠ 0) (htop : densityNormalizer μ f ≠ ∞) : ProbabilityMeasure Ω :=
  ⟨(densityNormalizer μ f)⁻¹ • μ.withDensity f, by
    constructor
    rw [Measure.smul_apply, withDensity_apply f MeasurableSet.univ, Measure.restrict_univ]
    exact ENNReal.inv_mul_cancel h0 htop⟩

theorem normalizedDensity_apply (μ : Measure Ω) (f : Ω → ℝ≥0∞)
    (h0 : densityNormalizer μ f ≠ 0) (htop : densityNormalizer μ f ≠ ∞)
    (A : Set Ω) (hA : MeasurableSet A) :
    (normalizedDensity μ f h0 htop : Measure Ω) A =
      (densityNormalizer μ f)⁻¹ * ∫⁻ x in A, f x ∂μ := by
  change ((densityNormalizer μ f)⁻¹ • μ.withDensity f) A = _
  rw [Measure.smul_apply, withDensity_apply f hA]
  rfl

/-- Two-sided unnormalized density comparison incurs two factors after normalization. -/
theorem normalizedDensity_event_le (μ : Measure Ω) (f g : Ω → ℝ≥0∞) (C : ℝ≥0∞)
    (hC : C ≠ ∞)
    (hf0 : densityNormalizer μ f ≠ 0) (hftop : densityNormalizer μ f ≠ ∞)
    (hg0 : densityNormalizer μ g ≠ 0) (hgtop : densityNormalizer μ g ≠ ∞)
    (hfg : ∀ᵐ x ∂μ, f x ≤ C * g x) (hgf : ∀ᵐ x ∂μ, g x ≤ C * f x)
    (A : Set Ω) (hA : MeasurableSet A) :
    (normalizedDensity μ f hf0 hftop : Measure Ω) A ≤
      (C * C) * (normalizedDensity μ g hg0 hgtop : Measure Ω) A := by
  have hZ : densityNormalizer μ g ≤ C * densityNormalizer μ f := by
    unfold densityNormalizer
    exact (lintegral_mono_ae hgf).trans_eq (lintegral_const_mul' C f hC)
  have hratio : (densityNormalizer μ f)⁻¹ * densityNormalizer μ g ≤ C := by
    apply (ENNReal.inv_mul_le_iff hf0 hftop).mpr
    simpa only [mul_comm] using hZ
  have hback : (densityNormalizer μ f)⁻¹ ≤ C * (densityNormalizer μ g)⁻¹ := by
    calc
      _ = ((densityNormalizer μ f)⁻¹ * densityNormalizer μ g) *
          (densityNormalizer μ g)⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel hg0 hgtop, mul_one]
      _ ≤ _ := mul_le_mul' hratio le_rfl
  have hset : (∫⁻ x in A, f x ∂μ) ≤ C * ∫⁻ x in A, g x ∂μ := by
    exact (lintegral_mono_ae (ae_restrict_of_ae hfg)).trans_eq (lintegral_const_mul' C g hC)
  rw [normalizedDensity_apply μ f hf0 hftop A hA, normalizedDensity_apply μ g hg0 hgtop A hA]
  calc
    _ ≤ (C * (densityNormalizer μ g)⁻¹) * (C * ∫⁻ x in A, g x ∂μ) :=
      mul_le_mul' hback hset
    _ = _ := by ring

theorem normalizedDensity_real_event_le (μ : Measure Ω) (f g : Ω → ℝ≥0∞) (k : ℝ)
    (hf0 : densityNormalizer μ f ≠ 0) (hftop : densityNormalizer μ f ≠ ∞)
    (hg0 : densityNormalizer μ g ≠ 0) (hgtop : densityNormalizer μ g ≠ ∞)
    (hfg : ∀ᵐ x ∂μ, f x ≤ ENNReal.ofReal (Real.exp k) * g x)
    (hgf : ∀ᵐ x ∂μ, g x ≤ ENNReal.ofReal (Real.exp k) * f x)
    (A : Set Ω) (hA : MeasurableSet A) :
    (normalizedDensity μ f hf0 hftop : Measure Ω).real A ≤
      Real.exp (2 * k) * (normalizedDensity μ g hg0 hgtop : Measure Ω).real A := by
  have he := normalizedDensity_event_le μ f g (ENNReal.ofReal (Real.exp k))
    ENNReal.ofReal_ne_top hf0 hftop hg0 hgtop hfg hgf A hA
  have hfin : (ENNReal.ofReal (Real.exp k) * ENNReal.ofReal (Real.exp k)) *
      (normalizedDensity μ g hg0 hgtop : Measure Ω) A ≠ ∞ := by finiteness
  have hr := ENNReal.toReal_mono hfin he
  have hexp : Real.exp (2 * k) = Real.exp k * Real.exp k := by
    rw [show 2 * k = k + k by ring, Real.exp_add]
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos k).le,
    hexp] using hr

/-- A measure-preserving reflection leaves the component normalizer unchanged. -/
theorem densityNormalizer_reflection (μ : Measure Ω) (r : Ω → Ω) (f : Ω → ℝ≥0∞)
    (hr : MeasurePreserving r μ μ) (hf : Measurable f) :
    densityNormalizer μ (fun x => f (r x)) = densityNormalizer μ f :=
  hr.lintegral_comp hf

/-- The latent Gibbs law itself, defined by normalization of its exponential density. -/
def gibbsLaw (μ : Measure Ω) (score : Ω → ℝ)
    (h0 : densityNormalizer μ (fun x => ENNReal.ofReal (Real.exp (score x))) ≠ 0)
    (htop : densityNormalizer μ (fun x => ENNReal.ofReal (Real.exp (score x))) ≠ ∞) :
    ProbabilityMeasure Ω :=
  normalizedDensity μ (fun x => ENNReal.ofReal (Real.exp (score x))) h0 htop

/-- Score sensitivity implies the latent `2c` privacy used before (8.39).
This is a theorem about the constructed Gibbs probability measures. -/
theorem gibbsLaw_private_of_score_sensitivity {D : Type*} (adj : D → D → Prop)
    (μ : Measure Ω) (score : D → Ω → ℝ) (c : ℝ)
    (h0 : ∀ d, densityNormalizer μ (fun x => ENNReal.ofReal (Real.exp (score d x))) ≠ 0)
    (htop : ∀ d, densityNormalizer μ (fun x => ENNReal.ofReal (Real.exp (score d x))) ≠ ∞)
    (hsens : ∀ d d', adj d d' → ∀ᵐ x ∂μ, |score d x - score d' x| ≤ c) :
    PurePrivacy1694.PureDP adj (2 * c) (fun d => gibbsLaw μ (score d) (h0 d) (htop d)) := by
  intro d d' hadj A hA
  apply normalizedDensity_real_event_le μ _ _ c (h0 d) (htop d) (h0 d') (htop d') _ _ A hA
  · filter_upwards [hsens d d' hadj] with x hx
    have h : Real.exp (score d x) ≤ Real.exp c * Real.exp (score d' x) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith [(abs_le.mp hx).2]
    simpa only [ENNReal.ofReal_mul (Real.exp_pos c).le] using ENNReal.ofReal_le_ofReal h
  · filter_upwards [hsens d d' hadj] with x hx
    have h : Real.exp (score d' x) ≤ Real.exp c * Real.exp (score d x) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith [(abs_le.mp hx).1]
    simpa only [ENNReal.ofReal_mul (Real.exp_pos c).le] using ENNReal.ofReal_le_ofReal h

end Normalization

section PoweredComponents

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Sum of powered positive and negative component densities, before normalization. -/
def poweredSignSum (α : ℝ) (J : Bool → Ω → ℝ) (x : Ω) : ℝ := ∑ b, (J b x) ^ α

omit [MeasurableSpace Ω] in
theorem poweredSignSum_nonneg (α : ℝ) (J : Bool → Ω → ℝ)
    (hJ : ∀ b x, 0 ≤ J b x) (x : Ω) : 0 ≤ poweredSignSum α J x := by
  exact Finset.sum_nonneg (fun b _ => Real.rpow_nonneg (hJ b x) α)

omit [MeasurableSpace Ω] in
/-- Fractional powering scales the logarithmic comparison, and summation removes
any fixed permutation of the two component orientations. -/
theorem poweredSignSum_compare (α c t : ℝ) (J K : Bool → Ω → ℝ) (e : Bool ≃ Bool)
    (hα : 0 ≤ α) (ht : 0 ≤ t) (hJ : ∀ b x, 0 ≤ J b x) (hK : ∀ b x, 0 ≤ K b x)
    (x : Ω) (hcomp : ∀ b, J b x ≤ (Real.exp c * (1 + t)) * K (e b) x) :
    poweredSignSum α J x ≤ Real.exp (α * (c + Real.log (1 + t))) * poweredSignSum α K x := by
  have hfactor : Real.exp c * (1 + t) = Real.exp (c + Real.log (1 + t)) := by
    rw [Real.exp_add, Real.exp_log (by linarith : 0 < 1 + t)]
  have hp (b : Bool) : (J b x) ^ α ≤
      Real.exp (α * (c + Real.log (1 + t))) * (K (e b) x) ^ α := by
    have h := Real.rpow_le_rpow (hJ b x) (hcomp b) hα
    rw [hfactor, Real.mul_rpow (Real.exp_pos _).le (hK (e b) x), ← Real.exp_mul] at h
    simpa only [mul_comm α (c + Real.log (1 + t))] using h
  unfold poweredSignSum
  calc
    _ ≤ ∑ b, Real.exp (α * (c + Real.log (1 + t))) * (K (e b) x) ^ α :=
      Finset.sum_le_sum (fun b _ => hp b)
    _ = Real.exp (α * (c + Real.log (1 + t))) * ∑ b, (K (e b) x) ^ α :=
      (Finset.mul_sum _ _ _).symm
    _ = _ := by rw [e.sum_comp (fun b => (K b x) ^ α)]

def poweredDensity (α : ℝ) (J : Bool → Ω → ℝ) (x : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal (poweredSignSum α J x)

/-- With reflected components on a reflection-invariant output measure, the sum's
normalizer is exactly `2 Z⁺`, identifying the law with equation (8.37). -/
theorem poweredDensity_normalizer_eq_two (μ : Measure Ω) (α : ℝ)
    (J : Bool → Ω → ℝ) (r : Ω → Ω) (hJ : ∀ b x, 0 ≤ J b x)
    (hr : MeasurePreserving r μ μ)
    (hmeas : Measurable (fun x => ENNReal.ofReal ((J true x) ^ α)))
    (hreflect : ∀ x, J false x = J true (r x)) :
    densityNormalizer μ (poweredDensity α J) =
      2 * densityNormalizer μ (fun x => ENNReal.ofReal ((J true x) ^ α)) := by
  have hfun : poweredDensity α J = fun x =>
      ENNReal.ofReal ((J true x) ^ α) + ENNReal.ofReal ((J true (r x)) ^ α) := by
    funext x
    simp only [poweredDensity, poweredSignSum, Fintype.sum_bool, hreflect]
    exact ENNReal.ofReal_add (Real.rpow_nonneg (hJ true x) α)
      (Real.rpow_nonneg (hJ true (r x)) α)
  unfold densityNormalizer
  rw [hfun, lintegral_add_left hmeas, hr.lintegral_comp hmeas, two_mul]

def poweredComponentLaw (μ : Measure Ω) (α : ℝ) (J : Bool → Ω → ℝ)
    (h0 : densityNormalizer μ (poweredDensity α J) ≠ 0)
    (htop : densityNormalizer μ (poweredDensity α J) ≠ ∞) : ProbabilityMeasure Ω :=
  normalizedDensity μ (poweredDensity α J) h0 htop

/-- The distributional normalization step of Lemma 8.15, from (8.42).
`μ` may be volume restricted to the common public output ball. -/
theorem poweredComponentLaw_event_private (μ : Measure Ω) (α c t : ℝ)
    (J K : Bool → Ω → ℝ) (e : Bool ≃ Bool) (hα : 0 ≤ α) (ht : 0 ≤ t)
    (hJ : ∀ b x, 0 ≤ J b x) (hK : ∀ b x, 0 ≤ K b x)
    (hJ0 : densityNormalizer μ (poweredDensity α J) ≠ 0)
    (hJtop : densityNormalizer μ (poweredDensity α J) ≠ ∞)
    (hK0 : densityNormalizer μ (poweredDensity α K) ≠ 0)
    (hKtop : densityNormalizer μ (poweredDensity α K) ≠ ∞)
    (hJK : ∀ᵐ x ∂μ, ∀ b, J b x ≤ (Real.exp c * (1 + t)) * K (e b) x)
    (hKJ : ∀ᵐ x ∂μ, ∀ b, K (e b) x ≤ (Real.exp c * (1 + t)) * J b x)
    (A : Set Ω) (hA : MeasurableSet A) :
    (poweredComponentLaw μ α J hJ0 hJtop : Measure Ω).real A ≤
      Real.exp (2 * (α * (c + Real.log (1 + t)))) *
        (poweredComponentLaw μ α K hK0 hKtop : Measure Ω).real A := by
  apply normalizedDensity_real_event_le μ _ _ (α * (c + Real.log (1 + t)))
    hJ0 hJtop hK0 hKtop _ _ A hA
  · filter_upwards [hJK] with x hx
    have h := ENNReal.ofReal_le_ofReal (poweredSignSum_compare α c t J K e hα ht hJ hK x hx)
    simpa only [poweredDensity, ENNReal.ofReal_mul (Real.exp_pos _).le] using h
  · filter_upwards [hKJ] with x hx
    have hcomp : ∀ b, K b x ≤ (Real.exp c * (1 + t)) * J (e.symm b) x := by
      intro b
      simpa only [e.apply_symm_apply] using hx (e.symm b)
    have h := ENNReal.ofReal_le_ofReal
      (poweredSignSum_compare α c t K J e.symm hα ht hK hJ x hcomp)
    simpa only [poweredDensity, ENNReal.ofReal_mul (Real.exp_pos _).le] using h

/-- Family version: no privacy conclusion is assumed for the normalized powered laws. -/
theorem poweredComponentLaw_private {D : Type*} (adj : D → D → Prop)
    (μ : Measure Ω) (α c t : ℝ) (J : D → Bool → Ω → ℝ) (hα : 0 ≤ α) (ht : 0 ≤ t)
    (hJ : ∀ d b x, 0 ≤ J d b x)
    (h0 : ∀ d, densityNormalizer μ (poweredDensity α (J d)) ≠ 0)
    (htop : ∀ d, densityNormalizer μ (poweredDensity α (J d)) ≠ ∞)
    (halign : ∀ d d', adj d d' → ∃ e : Bool ≃ Bool,
      (∀ᵐ x ∂μ, ∀ b, J d b x ≤ (Real.exp c * (1 + t)) * J d' (e b) x) ∧
      (∀ᵐ x ∂μ, ∀ b, J d' (e b) x ≤ (Real.exp c * (1 + t)) * J d b x)) :
    PurePrivacy1694.PureDP adj (2 * (α * (c + Real.log (1 + t))))
      (fun d => poweredComponentLaw μ α (J d) (h0 d) (htop d)) := by
  intro d d' hadj A hA
  obtain ⟨e, hforward, hback⟩ := halign d d' hadj
  exact poweredComponentLaw_event_private μ α c t (J d) (J d') e hα ht
    (hJ d) (hJ d') (h0 d) (htop d) (h0 d') (htop d') hforward hback A hA

end PoweredComponents

end
end PurePrivacy1694.KS.Powered
