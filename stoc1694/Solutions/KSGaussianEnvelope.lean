import Solutions.KSPoweredPrivacy

/-!
# Gaussian reference comparison in Lemma 8.21

The symmetric Gaussian kernel is integrated against an actual latent probability
measure and then powered and normalized on a fixed output domain. Unit centers
imply an exact cosh factor. Its range [1, exp(κR)] gives the single normalization
factor exp(ακR), with κ = n/σ². The reference density differs from the centered
Gaussian exp(−ακ‖y‖²/2) only by a positive global constant.

No sampler approximation, localization estimate, or random RIP assertion is
assumed to have been established here.
-/

set_option autoImplicit false

namespace PurePrivacy1694.KS.GaussianEnvelope

open MeasureTheory Powered
open scoped ENNReal RealInnerProductSpace

noncomputable section

section Normalization

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Different upper and lower density factors multiply after normalization. -/
theorem normalizedDensity_event_le_two_constants
    (μ : Measure Ω) (f g : Ω → ℝ≥0∞) (C D : ℝ≥0∞) (hC : C ≠ ∞) (hD : D ≠ ∞)
    (hf0 : densityNormalizer μ f ≠ 0) (hftop : densityNormalizer μ f ≠ ∞)
    (hg0 : densityNormalizer μ g ≠ 0) (hgtop : densityNormalizer μ g ≠ ∞)
    (hfg : ∀ᵐ x ∂μ, f x ≤ C * g x) (hgf : ∀ᵐ x ∂μ, g x ≤ D * f x)
    (A : Set Ω) (hA : MeasurableSet A) :
    (normalizedDensity μ f hf0 hftop : Measure Ω) A ≤
      (D * C) * (normalizedDensity μ g hg0 hgtop : Measure Ω) A := by
  have hZ : densityNormalizer μ g ≤ D * densityNormalizer μ f := by
    unfold densityNormalizer
    exact (lintegral_mono_ae hgf).trans_eq (lintegral_const_mul' D f hD)
  have hratio : (densityNormalizer μ f)⁻¹ * densityNormalizer μ g ≤ D := by
    apply (ENNReal.inv_mul_le_iff hf0 hftop).mpr
    simpa only [mul_comm] using hZ
  have hback : (densityNormalizer μ f)⁻¹ ≤ D * (densityNormalizer μ g)⁻¹ := by
    calc
      _ = ((densityNormalizer μ f)⁻¹ * densityNormalizer μ g) *
          (densityNormalizer μ g)⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel hg0 hgtop, mul_one]
      _ ≤ _ := mul_le_mul' hratio le_rfl
  have hset : (∫⁻ x in A, f x ∂μ) ≤ C * ∫⁻ x in A, g x ∂μ :=
    (lintegral_mono_ae (ae_restrict_of_ae hfg)).trans_eq (lintegral_const_mul' C g hC)
  rw [normalizedDensity_apply μ f hf0 hftop A hA, normalizedDensity_apply μ g hg0 hgtop A hA]
  calc
    _ ≤ (D * (densityNormalizer μ g)⁻¹) * (C * ∫⁻ x in A, g x ∂μ) :=
      mul_le_mul' hback hset
    _ = _ := by ring

/-- A common positive finite global density factor has no effect on the law. -/
theorem normalizedDensity_eq_of_scale
    (μ : Measure Ω) (f g : Ω → ℝ≥0∞) (c : ℝ≥0∞) (hc0 : c ≠ 0) (hctop : c ≠ ∞)
    (hf0 : densityNormalizer μ f ≠ 0) (hftop : densityNormalizer μ f ≠ ∞)
    (hg0 : densityNormalizer μ g ≠ 0) (hgtop : densityNormalizer μ g ≠ ∞)
    (hfg : ∀ x, f x = c * g x) :
    normalizedDensity μ f hf0 hftop = normalizedDensity μ g hg0 hgtop := by
  have hZ : densityNormalizer μ f = c * densityNormalizer μ g := by
    unfold densityNormalizer
    simp_rw [hfg]
    exact lintegral_const_mul' c g hctop
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro A hA
  rw [normalizedDensity_apply μ f hf0 hftop A hA,
    normalizedDensity_apply μ g hg0 hgtop A hA, hZ]
  simp_rw [hfg]
  rw [lintegral_const_mul' c g hctop, ENNReal.mul_inv (Or.inl hc0) (Or.inl hctop)]
  calc
    _ = (c⁻¹ * c) * ((densityNormalizer μ g)⁻¹ * ∫⁻ x in A, g x ∂μ) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel hc0 hctop, one_mul]

end Normalization

section Gaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Gaussian pair's positive baseline for unit centers. -/
def pairBaseline (κ : ℝ) (y : E) : ℝ := 2 * Real.exp (-κ * (‖y‖ ^ 2 + 1) / 2)

theorem gaussianPair_eq_cosh (κ : ℝ) (y u : E) (hu : ‖u‖ = 1) :
    gaussianKernel κ y u + gaussianKernel κ y (-u) =
      pairBaseline κ y * Real.cosh (κ * ⟪y, u⟫) := by
  have hp : -κ * ‖y - u‖ ^ 2 / 2 =
      -κ * (‖y‖ ^ 2 + 1) / 2 + κ * ⟪y, u⟫ := by
    rw [norm_sub_sq_real, hu]; ring
  have hm : -κ * ‖y - -u‖ ^ 2 / 2 =
      -κ * (‖y‖ ^ 2 + 1) / 2 + -(κ * ⟪y, u⟫) := by
    rw [norm_sub_sq_real, norm_neg, inner_neg_right, hu]; ring
  unfold gaussianKernel pairBaseline
  rw [hp, hm, Real.exp_add, Real.exp_add, Real.cosh_eq]
  ring

theorem cosh_inner_le_exp (κ R : ℝ) (y u : E)
    (hκ : 0 ≤ κ) (hy : ‖y‖ ≤ R) (hu : ‖u‖ = 1) :
    Real.cosh (κ * ⟪y, u⟫) ≤ Real.exp (κ * R) := by
  have hi : |⟪y, u⟫| ≤ R := by
    calc
      _ ≤ ‖y‖ * ‖u‖ := abs_real_inner_le_norm _ _
      _ ≤ R := by simpa [hu] using hy
  have hp : κ * ⟪y, u⟫ ≤ κ * R := mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hi) hκ
  have hm : -(κ * ⟪y, u⟫) ≤ κ * R := by
    have h := mul_le_mul_of_nonneg_left (le_trans (neg_le_abs _) hi) hκ
    nlinarith
  rw [Real.cosh_eq]
  linarith [Real.exp_le_exp.mpr hp, Real.exp_le_exp.mpr hm]

/-- Exact lower and upper kernel bounds, before any latent integration. -/
theorem gaussianPair_bounds (κ R : ℝ) (y u : E)
    (hκ : 0 ≤ κ) (hy : ‖y‖ ≤ R) (hu : ‖u‖ = 1) :
    pairBaseline κ y ≤ gaussianKernel κ y u + gaussianKernel κ y (-u) ∧
    gaussianKernel κ y u + gaussianKernel κ y (-u) ≤
      Real.exp (κ * R) * pairBaseline κ y := by
  rw [gaussianPair_eq_cosh κ y u hu]
  have hb : 0 ≤ pairBaseline κ y := by unfold pairBaseline; positivity
  constructor
  · simpa using mul_le_mul_of_nonneg_left (Real.one_le_cosh (κ * ⟪y, u⟫)) hb
  · simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left (cosh_inner_le_exp κ R y u hκ hy hu) hb

variable {Z : Type*} [MeasurableSpace Z]

/-- An actual symmetric Gaussian mixture, omitting its common Gaussian constant. -/
def gaussianMixture (ν : Measure Z) (κ : ℝ) (u : Z → E) (y : E) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (gaussianKernel κ y (u z) + gaussianKernel κ y (-u z)) ∂ν

theorem gaussianMixture_bounds (ν : Measure Z) [IsProbabilityMeasure ν]
    (κ R : ℝ) (u : Z → E) (hunit : ∀ᵐ z ∂ν, ‖u z‖ = 1)
    (hκ : 0 ≤ κ) (y : E) (hy : ‖y‖ ≤ R) :
    ENNReal.ofReal (pairBaseline κ y) ≤ gaussianMixture ν κ u y ∧
    gaussianMixture ν κ u y ≤
      ENNReal.ofReal (Real.exp (κ * R)) * ENNReal.ofReal (pairBaseline κ y) := by
  constructor
  · calc
      _ = ∫⁻ _z, ENNReal.ofReal (pairBaseline κ y) ∂ν := by simp
      _ ≤ _ := lintegral_mono_ae (by
        filter_upwards [hunit] with z hz
        exact ENNReal.ofReal_le_ofReal (gaussianPair_bounds κ R y (u z) hκ hy hz).1)
  · calc
      _ ≤ ∫⁻ _z, ENNReal.ofReal (Real.exp (κ * R) * pairBaseline κ y) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hunit] with z hz
        exact ENNReal.ofReal_le_ofReal (gaussianPair_bounds κ R y (u z) hκ hy hz).2
      _ = _ := by simp [ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- Powered reference density; a harmless global factor keeps the envelope sharp. -/
def referenceDensity (α κ : ℝ) (y : E) : ℝ≥0∞ := ENNReal.ofReal (pairBaseline κ y) ^ α

/-- The centered Gaussian density in equation (8.52). -/
def centeredDensity (α κ : ℝ) (y : E) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-α * κ * ‖y‖ ^ 2 / 2))

omit [InnerProductSpace ℝ E] in
theorem referenceDensity_eq_scaled_centered (α κ : ℝ) (y : E) :
    referenceDensity α κ y =
      ENNReal.ofReal ((2 * Real.exp (-κ / 2)) ^ α) * centeredDensity α κ y := by
  have hb : pairBaseline κ y =
      (2 * Real.exp (-κ / 2)) * Real.exp (-κ * ‖y‖ ^ 2 / 2) := by
    unfold pairBaseline
    rw [show -κ * (‖y‖ ^ 2 + 1) / 2 = -κ / 2 + (-κ * ‖y‖ ^ 2 / 2) by ring,
      Real.exp_add]
    ring
  unfold referenceDensity centeredDensity
  rw [ENNReal.ofReal_rpow_of_pos (by unfold pairBaseline; positivity), hb,
    Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
    ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
  congr 3
  ring

def poweredMixtureDensity (ν : Measure Z) (α κ : ℝ) (u : Z → E) (y : E) : ℝ≥0∞ :=
  gaussianMixture ν κ u y ^ α

theorem poweredMixtureDensity_bounds (ν : Measure Z) [IsProbabilityMeasure ν]
    (α κ R : ℝ) (u : Z → E) (hunit : ∀ᵐ z ∂ν, ‖u z‖ = 1)
    (hα : 0 ≤ α) (hκ : 0 ≤ κ) (y : E) (hy : ‖y‖ ≤ R) :
    referenceDensity α κ y ≤ poweredMixtureDensity ν α κ u y ∧
    poweredMixtureDensity ν α κ u y ≤
      ENNReal.ofReal (Real.exp (α * κ * R)) * referenceDensity α κ y := by
  obtain ⟨hl, hu⟩ := gaussianMixture_bounds ν κ R u hunit hκ y hy
  constructor
  · exact ENNReal.rpow_le_rpow hl hα
  · have hp := ENNReal.rpow_le_rpow hu hα
    rw [ENNReal.mul_rpow_of_nonneg _ _ hα,
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul] at hp
    simpa only [poweredMixtureDensity, referenceDensity,
      show κ * R * α = α * κ * R by ring] using hp

end Gaussian

section Laws

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [MeasurableSpace Z]

/-- The reference law is public: it has no decoder or latent-law argument. -/
def gaussianReferenceLaw (μ : Measure E) (α κ : ℝ)
    (h0 : densityNormalizer μ (referenceDensity α κ) ≠ 0)
    (htop : densityNormalizer μ (referenceDensity α κ) ≠ ∞) : ProbabilityMeasure E :=
  normalizedDensity μ (referenceDensity α κ) h0 htop

omit [InnerProductSpace ℝ E] in
/-- This is exactly the normalized centered Gaussian density (8.52). -/
theorem gaussianReferenceLaw_eq_centered (μ : Measure E) (α κ : ℝ)
    (h0 : densityNormalizer μ (referenceDensity α κ) ≠ 0)
    (htop : densityNormalizer μ (referenceDensity α κ) ≠ ∞)
    (hc0 : densityNormalizer μ (centeredDensity α κ) ≠ 0)
    (hctop : densityNormalizer μ (centeredDensity α κ) ≠ ∞) :
    gaussianReferenceLaw μ α κ h0 htop =
      normalizedDensity μ (centeredDensity α κ) hc0 hctop := by
  apply normalizedDensity_eq_of_scale μ _ _ (ENNReal.ofReal ((2 * Real.exp (-κ / 2)) ^ α))
    (by positivity) ENNReal.ofReal_ne_top h0 htop hc0 hctop
  exact referenceDensity_eq_scaled_centered α κ

/-- Unit centers and a bounded output domain establish the data-dependent
normalizer's positivity and finiteness from the public reference normalizer. -/
theorem poweredMixture_normalizer (μ : Measure E) (ν : Measure Z) [IsProbabilityMeasure ν]
    (α κ R : ℝ) (u : Z → E) (hunit : ∀ᵐ z ∂ν, ‖u z‖ = 1)
    (hα : 0 ≤ α) (hκ : 0 ≤ κ) (hball : ∀ᵐ y ∂μ, ‖y‖ ≤ R)
    (h0 : densityNormalizer μ (referenceDensity α κ) ≠ 0)
    (htop : densityNormalizer μ (referenceDensity α κ) ≠ ∞) :
    densityNormalizer μ (poweredMixtureDensity ν α κ u) ≠ 0 ∧
    densityNormalizer μ (poweredMixtureDensity ν α κ u) ≠ ∞ := by
  have hl : densityNormalizer μ (referenceDensity α κ) ≤
      densityNormalizer μ (poweredMixtureDensity ν α κ u) := by
    apply lintegral_mono_ae
    filter_upwards [hball] with y hy
    exact (poweredMixtureDensity_bounds ν α κ R u hunit hα hκ y hy).1
  have hu : densityNormalizer μ (poweredMixtureDensity ν α κ u) ≤
      ENNReal.ofReal (Real.exp (α * κ * R)) * densityNormalizer μ (referenceDensity α κ) := by
    apply le_trans (lintegral_mono_ae ?_)
      (le_of_eq (lintegral_const_mul' (ENNReal.ofReal (Real.exp (α * κ * R)))
        (referenceDensity α κ) ENNReal.ofReal_ne_top))
    filter_upwards [hball] with y hy
    exact (poweredMixtureDensity_bounds ν α κ R u hunit hα hκ y hy).2
  constructor
  · exact ne_bot_of_le_ne_bot h0 hl
  · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop) hu

/-- The actual full Gaussian mixture, powered and renormalized on the public domain. -/
def poweredGaussianLaw (μ : Measure E) (ν : Measure Z) [IsProbabilityMeasure ν]
    (α κ R : ℝ) (u : Z → E) (hunit : ∀ᵐ z ∂ν, ‖u z‖ = 1)
    (hα : 0 ≤ α) (hκ : 0 ≤ κ) (hball : ∀ᵐ y ∂μ, ‖y‖ ≤ R)
    (h0 : densityNormalizer μ (referenceDensity α κ) ≠ 0)
    (htop : densityNormalizer μ (referenceDensity α κ) ≠ ∞) : ProbabilityMeasure E :=
  normalizedDensity μ (poweredMixtureDensity ν α κ u)
    (poweredMixture_normalizer μ ν α κ R u hunit hα hκ hball h0 htop).1
    (poweredMixture_normalizer μ ν α κ R u hunit hα hκ hball h0 htop).2

/-- Lemma 8.21's sharp envelope on every measurable event. The normalization
cost is one factor, because the pre-normalization tilt lies in [1, exp(ακR)]. -/
theorem poweredGaussianLaw_envelope (μ : Measure E) (ν : Measure Z) [IsProbabilityMeasure ν]
    (α κ R : ℝ) (u : Z → E) (hunit : ∀ᵐ z ∂ν, ‖u z‖ = 1)
    (hα : 0 ≤ α) (hκ : 0 ≤ κ) (hball : ∀ᵐ y ∂μ, ‖y‖ ≤ R)
    (h0 : densityNormalizer μ (referenceDensity α κ) ≠ 0)
    (htop : densityNormalizer μ (referenceDensity α κ) ≠ ∞)
    (A : Set E) (hA : MeasurableSet A) :
    (poweredGaussianLaw μ ν α κ R u hunit hα hκ hball h0 htop : Measure E).real A ≤
        Real.exp (α * κ * R) * (gaussianReferenceLaw μ α κ h0 htop : Measure E).real A ∧
    (gaussianReferenceLaw μ α κ h0 htop : Measure E).real A ≤
        Real.exp (α * κ * R) *
          (poweredGaussianLaw μ ν α κ R u hunit hα hκ hball h0 htop : Measure E).real A := by
  have hb : ∀ᵐ y ∂μ,
      referenceDensity α κ y ≤ poweredMixtureDensity ν α κ u y ∧
      poweredMixtureDensity ν α κ u y ≤
        ENNReal.ofReal (Real.exp (α * κ * R)) * referenceDensity α κ y := by
    filter_upwards [hball] with y hy
    exact poweredMixtureDensity_bounds ν α κ R u hunit hα hκ y hy
  obtain ⟨hf0, hftop⟩ := poweredMixture_normalizer μ ν α κ R u hunit hα hκ hball h0 htop
  have hforward := normalizedDensity_event_le_two_constants μ
    (poweredMixtureDensity ν α κ u) (referenceDensity α κ)
    (ENNReal.ofReal (Real.exp (α * κ * R))) 1 ENNReal.ofReal_ne_top (by simp)
    hf0 hftop h0 htop (hb.mono fun _ h => h.2) (by simpa using hb.mono (fun _ h => h.1)) A hA
  have hbackward := normalizedDensity_event_le_two_constants μ
    (referenceDensity α κ) (poweredMixtureDensity ν α κ u)
    1 (ENNReal.ofReal (Real.exp (α * κ * R))) (by simp) ENNReal.ofReal_ne_top
    h0 htop hf0 hftop (by simpa using hb.mono (fun _ h => h.1)) (hb.mono fun _ h => h.2) A hA
  simp only [one_mul, mul_one] at hforward hbackward
  constructor
  · have hreal := ENNReal.toReal_mono (by finiteness) hforward
    simpa only [poweredGaussianLaw, gaussianReferenceLaw, measureReal_def, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le] using hreal
  · have hreal := ENNReal.toReal_mono (by finiteness) hbackward
    simpa only [poweredGaussianLaw, gaussianReferenceLaw, measureReal_def, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le] using hreal

end Laws

section DirectMixturePrivacy

variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]

/-- Integrate a common nonnegative output kernel using unnormalized latent Gibbs
weights. In Lemma 8.21 the kernel is the sum of the two unit-center Gaussians. -/
def weightedMixture (ν : Measure Z) (score : Z → ℝ) (K : Z → Ω → ℝ≥0∞) (y : Ω) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (Real.exp (score z)) * K z y ∂ν

omit [MeasurableSpace Ω] in
/-- The latent normalizer is not introduced, so score sensitivity costs only c. -/
theorem weightedMixture_compare (ν : Measure Z) (score score' : Z → ℝ)
    (K : Z → Ω → ℝ≥0∞) (c : ℝ) (hscore : ∀ᵐ z ∂ν, score z ≤ c + score' z) (y : Ω) :
    weightedMixture ν score K y ≤
      ENNReal.ofReal (Real.exp c) * weightedMixture ν score' K y := by
  unfold weightedMixture
  apply le_trans (lintegral_mono_ae ?_)
    (le_of_eq (lintegral_const_mul' (ENNReal.ofReal (Real.exp c))
      (fun z => ENNReal.ofReal (Real.exp (score' z)) * K z y) ENNReal.ofReal_ne_top))
  filter_upwards [hscore] with z hz
  have he : ENNReal.ofReal (Real.exp (score z)) ≤
      ENNReal.ofReal (Real.exp c) * ENNReal.ofReal (Real.exp (score' z)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos c).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hz)
  exact (mul_le_mul' he le_rfl).trans_eq (mul_assoc _ _ _)

def poweredWeightedDensity (ν : Measure Z) (α : ℝ) (score : Z → ℝ)
    (K : Z → Ω → ℝ≥0∞) (y : Ω) : ℝ≥0∞ := weightedMixture ν score K y ^ α

omit [MeasurableSpace Ω] in
theorem poweredWeightedDensity_compare (ν : Measure Z) (α c : ℝ) (hα : 0 ≤ α)
    (score score' : Z → ℝ) (K : Z → Ω → ℝ≥0∞)
    (hscore : ∀ᵐ z ∂ν, score z ≤ c + score' z) (y : Ω) :
    poweredWeightedDensity ν α score K y ≤
      ENNReal.ofReal (Real.exp (α * c)) * poweredWeightedDensity ν α score' K y := by
  have hp := ENNReal.rpow_le_rpow (weightedMixture_compare ν score score' K c hscore y) hα
  rw [ENNReal.mul_rpow_of_nonneg _ _ hα,
    ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul] at hp
  simpa only [poweredWeightedDensity, mul_comm c α] using hp

/-- The powered common-kernel mixture on any fixed output domain. -/
def poweredWeightedLaw (μ : Measure Ω) (ν : Measure Z) (α : ℝ) (score : Z → ℝ)
    (K : Z → Ω → ℝ≥0∞)
    (h0 : densityNormalizer μ (poweredWeightedDensity ν α score K) ≠ 0)
    (htop : densityNormalizer μ (poweredWeightedDensity ν α score K) ≠ ∞) : ProbabilityMeasure Ω :=
  normalizedDensity μ (poweredWeightedDensity ν α score K) h0 htop

/-- The privacy part of Lemma 8.21. With score nβF, c=βΔ, the exact
privacy loss is 2αβΔ on both the full output space and any fixed public ball. -/
theorem poweredWeightedLaw_private {D : Type*} (adj : D → D → Prop)
    (μ : Measure Ω) (ν : Measure Z) (α c : ℝ) (hα : 0 ≤ α)
    (score : D → Z → ℝ) (K : Z → Ω → ℝ≥0∞)
    (h0 : ∀ d, densityNormalizer μ (poweredWeightedDensity ν α (score d) K) ≠ 0)
    (htop : ∀ d, densityNormalizer μ (poweredWeightedDensity ν α (score d) K) ≠ ∞)
    (hsens : ∀ d d', adj d d' → ∀ᵐ z ∂ν, |score d z - score d' z| ≤ c) :
    PurePrivacy1694.PureDP adj (2 * (α * c))
      (fun d => poweredWeightedLaw μ ν α (score d) K (h0 d) (htop d)) := by
  intro d d' hadj A hA
  apply normalizedDensity_real_event_le μ _ _ (α * c)
    (h0 d) (htop d) (h0 d') (htop d') _ _ A hA
  · exact Filter.Eventually.of_forall (fun y => poweredWeightedDensity_compare ν α c hα
      (score d) (score d') K (by
        filter_upwards [hsens d d' hadj] with z hz
        linarith [(abs_le.mp hz).2]) y)
  · exact Filter.Eventually.of_forall (fun y => poweredWeightedDensity_compare ν α c hα
      (score d') (score d) K (by
        filter_upwards [hsens d d' hadj] with z hz
        linarith [(abs_le.mp hz).1]) y)

omit [MeasurableSpace Ω] in
/-- Integrating against the normalized latent Gibbs law introduces only its one
common scalar, which is independent of the output location. -/
theorem gibbsMixture_eq_scaled (ν : Measure Z) (score : Z → ℝ) (K : Z → Ω → ℝ≥0∞)
    (hs : Measurable (fun z => ENNReal.ofReal (Real.exp (score z))))
    (hK : ∀ y, Measurable (fun z => K z y))
    (h0 : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (score z))) ≠ 0)
    (htop : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (score z))) ≠ ∞)
    (y : Ω) :
    (∫⁻ z, K z y ∂(gibbsLaw ν score h0 htop : Measure Z)) =
      (densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (score z))))⁻¹ *
        weightedMixture ν score K y := by
  change (∫⁻ z, K z y ∂((densityNormalizer ν
      (fun z => ENNReal.ofReal (Real.exp (score z))))⁻¹ •
        ν.withDensity (fun z => ENNReal.ofReal (Real.exp (score z))))) = _
  rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul ν hs (hK y)]
  rfl

/-- Powering and normalizing cancels the latent Gibbs normalizer exactly.
Consequently the direct 2αc privacy proof describes the normalized-latent mixture too. -/
theorem poweredGibbsMixture_normalization_cancel (μ : Measure Ω) (ν : Measure Z)
    (α : ℝ) (hα : 0 ≤ α) (score : Z → ℝ) (K : Z → Ω → ℝ≥0∞)
    (hs : Measurable (fun z => ENNReal.ofReal (Real.exp (score z))))
    (hK : ∀ y, Measurable (fun z => K z y))
    (hZ0 : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (score z))) ≠ 0)
    (hZtop : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (score z))) ≠ ∞)
    (hf0 : densityNormalizer μ
      (fun y => (∫⁻ z, K z y ∂(gibbsLaw ν score hZ0 hZtop : Measure Z)) ^ α) ≠ 0)
    (hftop : densityNormalizer μ
      (fun y => (∫⁻ z, K z y ∂(gibbsLaw ν score hZ0 hZtop : Measure Z)) ^ α) ≠ ∞)
    (hg0 : densityNormalizer μ (poweredWeightedDensity ν α score K) ≠ 0)
    (hgtop : densityNormalizer μ (poweredWeightedDensity ν α score K) ≠ ∞) :
    normalizedDensity μ
      (fun y => (∫⁻ z, K z y ∂(gibbsLaw ν score hZ0 hZtop : Measure Z)) ^ α) hf0 hftop =
      poweredWeightedLaw μ ν α score K hg0 hgtop := by
  let Z := densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (score z)))
  have hinv0 : Z⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hZtop
  have hinvtop : Z⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hZ0
  have hc0 : (Z⁻¹) ^ α ≠ 0 := by
    simp only [ne_eq, ENNReal.rpow_eq_zero_iff, hinv0, hinvtop, false_and, false_or, not_false_eq_true]
  apply normalizedDensity_eq_of_scale μ _ _ ((Z⁻¹) ^ α) hc0
    (ENNReal.rpow_ne_top_of_nonneg hα hinvtop) hf0 hftop hg0 hgtop
  intro y
  rw [gibbsMixture_eq_scaled ν score K hs hK hZ0 hZtop y,
    ENNReal.mul_rpow_of_nonneg _ _ hα]
  rfl

/-- Removing the finite positive latent scaling also transfers existence of the
output normalizer. This avoids requiring an extra data-dependent integrability premise. -/
theorem poweredWeighted_normalizer_of_gibbs (μ : Measure Ω) (ν : Measure Z)
    (α : ℝ) (hα : 0 ≤ α) (score : Z → ℝ) (K : Z → Ω → ℝ≥0∞)
    (hs : Measurable (fun z => ENNReal.ofReal (Real.exp (score z))))
    (hK : ∀ y, Measurable (fun z => K z y))
    (hZ0 : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (score z))) ≠ 0)
    (hZtop : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (score z))) ≠ ∞)
    (hf0 : densityNormalizer μ
      (fun y => (∫⁻ z, K z y ∂(gibbsLaw ν score hZ0 hZtop : Measure Z)) ^ α) ≠ 0)
    (hftop : densityNormalizer μ
      (fun y => (∫⁻ z, K z y ∂(gibbsLaw ν score hZ0 hZtop : Measure Z)) ^ α) ≠ ∞) :
    densityNormalizer μ (poweredWeightedDensity ν α score K) ≠ 0 ∧
    densityNormalizer μ (poweredWeightedDensity ν α score K) ≠ ∞ := by
  let L := densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (score z)))
  have hinv0 : L⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hZtop
  have hinvtop : L⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hZ0
  have hc0 : (L⁻¹) ^ α ≠ 0 := by
    simp only [ne_eq, ENNReal.rpow_eq_zero_iff, hinv0, hinvtop, false_and, false_or, not_false_eq_true]
  have hctop : (L⁻¹) ^ α ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hα hinvtop
  have heq : densityNormalizer μ
      (fun y => (∫⁻ z, K z y ∂(gibbsLaw ν score hZ0 hZtop : Measure Z)) ^ α) =
      (L⁻¹) ^ α * densityNormalizer μ (poweredWeightedDensity ν α score K) := by
    unfold densityNormalizer
    simp_rw [gibbsMixture_eq_scaled ν score K hs hK hZ0 hZtop,
      ENNReal.mul_rpow_of_nonneg _ _ hα]
    exact lintegral_const_mul' _ _ hctop
  constructor
  · intro hg
    apply hf0
    rw [heq, hg, mul_zero]
  · intro hg
    apply hftop
    rw [heq, hg, ENNReal.mul_top hc0]

/-- The direct mixture privacy theorem applies to the actual normalized latent
Gibbs law: its normalizer cancels, so no additional latent privacy loss is paid. -/
theorem poweredNormalizedGibbsLaw_private {D : Type*} (adj : D → D → Prop)
    (μ : Measure Ω) (ν : Measure Z) (α c : ℝ) (hα : 0 ≤ α)
    (score : D → Z → ℝ) (K : Z → Ω → ℝ≥0∞)
    (hs : ∀ d, Measurable (fun z => ENNReal.ofReal (Real.exp (score d z))))
    (hK : ∀ y, Measurable (fun z => K z y))
    (hZ0 : ∀ d, densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (score d z))) ≠ 0)
    (hZtop : ∀ d, densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (score d z))) ≠ ∞)
    (hf0 : ∀ d, densityNormalizer μ
      (fun y => (∫⁻ z, K z y ∂(gibbsLaw ν (score d) (hZ0 d) (hZtop d) : Measure Z)) ^ α) ≠ 0)
    (hftop : ∀ d, densityNormalizer μ
      (fun y => (∫⁻ z, K z y ∂(gibbsLaw ν (score d) (hZ0 d) (hZtop d) : Measure Z)) ^ α) ≠ ∞)
    (hsens : ∀ d d', adj d d' → ∀ᵐ z ∂ν, |score d z - score d' z| ≤ c) :
    PurePrivacy1694.PureDP adj (2 * (α * c))
      (fun d => normalizedDensity μ
        (fun y => (∫⁻ z, K z y ∂(gibbsLaw ν (score d) (hZ0 d) (hZtop d) : Measure Z)) ^ α)
        (hf0 d) (hftop d)) := by
  have hn d := poweredWeighted_normalizer_of_gibbs μ ν α hα (score d) K
    (hs d) hK (hZ0 d) (hZtop d) (hf0 d) (hftop d)
  have hp := poweredWeightedLaw_private adj μ ν α c hα score K
    (fun d => (hn d).1) (fun d => (hn d).2) hsens
  intro d d' hadj A hA
  dsimp only
  rw [poweredGibbsMixture_normalization_cancel μ ν α hα (score d) K
      (hs d) hK (hZ0 d) (hZtop d) (hf0 d) (hftop d) (hn d).1 (hn d).2,
    poweredGibbsMixture_normalization_cancel μ ν α hα (score d') K
      (hs d') hK (hZ0 d') (hZtop d') (hf0 d') (hftop d') (hn d').1 (hn d').2]
  exact hp d d' hadj A hA

end DirectMixturePrivacy

section GaussianPrivacy

variable {D Z E : Type*} [MeasurableSpace Z] [MeasurableSpace E]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The full ball-restricted Gaussian comparison law in Lemma 8.21 is 2αc-private.
The only output-normalizer hypotheses concern the public reference. Latent score
sensitivity, decoder measurability and its unit norm are explicit source premises. -/
theorem poweredGaussianLaw_private (adj : D → D → Prop)
    (μ : Measure E) (ν : Measure Z) (α κ R c : ℝ) (hα : 0 ≤ α) (hκ : 0 ≤ κ)
    (score : D → Z → ℝ) (u : Z → E)
    (hs : ∀ d, Measurable (fun z => ENNReal.ofReal (Real.exp (score d z))))
    (hK : ∀ y, Measurable (fun z => ENNReal.ofReal
      (gaussianKernel κ y (u z) + gaussianKernel κ y (-u z))))
    (hunit : ∀ z, ‖u z‖ = 1)
    (hZ0 : ∀ d, densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (score d z))) ≠ 0)
    (hZtop : ∀ d, densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (score d z))) ≠ ∞)
    (hball : ∀ᵐ y ∂μ, ‖y‖ ≤ R)
    (h0 : densityNormalizer μ (referenceDensity α κ) ≠ 0)
    (htop : densityNormalizer μ (referenceDensity α κ) ≠ ∞)
    (hsens : ∀ d d', adj d d' → ∀ᵐ z ∂ν, |score d z - score d' z| ≤ c) :
    PurePrivacy1694.PureDP adj (2 * (α * c))
      (fun d => poweredGaussianLaw μ (gibbsLaw ν (score d) (hZ0 d) (hZtop d) : Measure Z)
        α κ R u (Filter.Eventually.of_forall hunit) hα hκ hball h0 htop) := by
  have hn d := poweredMixture_normalizer μ
    (gibbsLaw ν (score d) (hZ0 d) (hZtop d) : Measure Z)
    α κ R u (Filter.Eventually.of_forall hunit) hα hκ hball h0 htop
  exact poweredNormalizedGibbsLaw_private adj μ ν α c hα score
    (fun z y => ENNReal.ofReal (gaussianKernel κ y (u z) + gaussianKernel κ y (-u z)))
    hs hK hZ0 hZtop (fun d => (hn d).1) (fun d => (hn d).2) hsens

end GaussianPrivacy

end

end PurePrivacy1694.KS.GaussianEnvelope
