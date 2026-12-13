import Mathlib
import Solutions.KSGaussianEnvelope
import Solutions.KSBallRounding
import Solutions.KSWeakRecovery
import Solutions.KSPublicParams
import Solutions.KSFailureBound
import Solutions.PrivacyExtensionUtility
import Solutions.KSFiniteRepair
import Solutions.KSLocalization
import Solutions.KSLemma8_13

set_option autoImplicit false

/-!
# Utility of the powered law: Lemma 4.2, Lemma 8.18 and the count (A.62) (work package WP-G)

Source: STOC 2027 submission 1694, Lemma 4.2 (printed p.25, (4.1)–(4.7)), Lemma 8.18
"Utility of the full powered distribution" (printed p.79) and the utility part of the proof of
Proposition A.23 and Theorem 8.1, equation (A.62) (printed p.251), as in the submitted TeX at
commit `eb5d2df`.

1. **Lemma 4.2** (`flattenedSmoothedLaw`, `lemma4_2_norm_tail`, `lemma4_2`,
   `lemma4_2_normalized`). For a probability law `P` on the unit ball of `ℝⁿ`, `q` is the density
   of `U + W`, `W ~ N(0, σ²I/n)` (kept without its Gaussian constant, which cancels), and the
   flattened law has density `∝ q^θ` on all of `ℝⁿ`. The normalizer bound (4.2) uses Hölder in the
   form `∫ f^θ ≤ (∫ f)^θ`; the norm tail (4.3) compares with the Gaussian `exp(-θn‖y‖²/(8σ²))`
   instead of a `χ²` variable, with the same final bound `2ⁿe^{-2n} ≤ e^{-n}`. The alignment bound
   (4.5) is proved by translation instead of the monotone-likelihood-ratio argument: for centers
   with `⟪u, v₀⟫ ≥ a` and `⟪y, v₀⟫ ≤ a/2`, the kernel at `y` is at most `e^{-na²/(8σ²)}` times the
   kernel at `y + (a/2)v₀`, and Lebesgue measure is translation invariant. This gives the paper's
   constant without differentiating under the integral. The good and bad components are handled
   as unnormalized restrictions of `P`, so no conditional densities are needed. The hypotheses are
   weaker than printed: `0 < θ ≤ 1`, `0 ≤ β < 1` and `a > 0`.
2. **Lemma 8.18** (`comparisonBallLaw`, `roundingKernel`, `roundedLaw`, `lemma8_18`,
   `lemma8_18_exponential`, `lemma8_18_params`, `lemma8_18_latent`). The comparison law
   `p_G^{B_R}` is `GaussianEnvelope.poweredGaussianLaw` on the ball `B_R` (its normalizer
   hypotheses are discharged here). It is compared with Lemma 4.2 for the randomly signed decoder
   law (`comparisonBallLaw_le`, the factor `(1 - e^{-n})⁻¹`), and the rounding step is
   `KS1694BallRounding.ball_rounding_failure` in the A.23 form (`M = 16R²/t_b`, threshold
   `a_* = t_b/(32M)`). The rounded law is the genuine composition `p.bind roundingKernel`
   (the kernel is proved measurable). `lemma8_18_latent` instantiates the latent law of
   Lemma 8.12 (`lemma8_12_params`) and the signal bound of Lemma 8.13 (`lemma8_13_signal`) for a
   measurable unit decoder that is a top eigenvector on `B_G`; the inequality
   `|⟪w_G, v*⟫| ≥ √(b - ν)` (first step of (8.28)) is a hypothesis there.
3. **(A.62)** (`a62_term2`, `a62_inner_loss`, `outerConstant_bounds`, `a62_extension_loss`,
   `a62_utility_count`). Terms 2–6 are derived from the paper's mixture identities and the public
   margins; the inputs not yet proved in Lean enter as hypotheses with exactly the paper's
   bounds: the useful-graph failure `C_g e^{-c_g n}` (Lemma A.25), the simulation error
   `2^{-30n}` (Lemma A.35), the depth bound `d̃ ≥ hn/(8Δ)` (Lemma A.25), the inner TV bound
   (A.52) (which rests on (A.50)), and term 2 itself, which `a62_term2` proves per sketch from the
   envelope (A.42) with Lemmas 8.16 and 8.17 as a hypothesis.
-/

namespace PurePrivacy1694.KSUtility

open MeasureTheory
open scoped ENNReal RealInnerProductSpace
open PurePrivacy1694.KS.Powered

noncomputable section

section Smoothing

variable {n : ℕ}

/-- The density of `U + W`, `W ~ N(0, σ²I/n)`, up to the Gaussian constant, with `κ = n/σ²`. -/
def smoothedDensity (P : Measure (EuclideanSpace ℝ (Fin n))) (κ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal (gaussianKernel κ y u) ∂P

private theorem measurable_kernel (κ : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      ENNReal.ofReal (gaussianKernel κ p.1 p.2)) := by
  apply ENNReal.measurable_ofReal.comp
  apply Continuous.measurable
  unfold gaussianKernel
  fun_prop

/-- The smoothed density is measurable in the output point. -/
theorem measurable_smoothedDensity (P : Measure (EuclideanSpace ℝ (Fin n))) [SFinite P]
    (κ : ℝ) : Measurable (smoothedDensity P κ) :=
  (measurable_kernel κ).lintegral_prod_right'

private theorem kernel_le (κ : ℝ) (hκ : 0 ≤ κ) (y u : EuclideanSpace ℝ (Fin n))
    (hu : ‖u‖ ≤ 1) :
    gaussianKernel κ y u ≤ Real.exp (-κ * (max (‖y‖ - 1) 0) ^ 2 / 2) := by
  unfold gaussianKernel
  apply Real.exp_le_exp.mpr
  have h1 : max (‖y‖ - 1) 0 ≤ ‖y - u‖ :=
    max_le (by linarith [norm_sub_norm_le y u]) (norm_nonneg _)
  have h2 : (max (‖y‖ - 1) 0) ^ 2 ≤ ‖y - u‖ ^ 2 := pow_le_pow_left₀ (le_max_right _ _) h1 2
  nlinarith

private theorem kernel_ge (κ : ℝ) (hκ : 0 ≤ κ) (y u : EuclideanSpace ℝ (Fin n))
    (hu : ‖u‖ ≤ 1) :
    Real.exp (-κ * (‖y‖ + 1) ^ 2 / 2) ≤ gaussianKernel κ y u := by
  unfold gaussianKernel
  apply Real.exp_le_exp.mpr
  have h1 : ‖y - u‖ ≤ ‖y‖ + 1 := (norm_sub_le y u).trans (by linarith)
  have h2 : ‖y - u‖ ^ 2 ≤ (‖y‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith

private theorem smoothedDensity_le (P : Measure (EuclideanSpace ℝ (Fin n))) (κ : ℝ)
    (hκ : 0 ≤ κ) (hP : ∀ᵐ u ∂P, ‖u‖ ≤ 1) (y : EuclideanSpace ℝ (Fin n)) :
    smoothedDensity P κ y ≤
      P Set.univ * ENNReal.ofReal (Real.exp (-κ * (max (‖y‖ - 1) 0) ^ 2 / 2)) := by
  calc smoothedDensity P κ y
      ≤ ∫⁻ _u, ENNReal.ofReal (Real.exp (-κ * (max (‖y‖ - 1) 0) ^ 2 / 2)) ∂P := by
        apply lintegral_mono_ae
        filter_upwards [hP] with u hu
        exact ENNReal.ofReal_le_ofReal (kernel_le κ hκ y u hu)
    _ = _ := by rw [lintegral_const, mul_comm]

private theorem smoothedDensity_ge (P : Measure (EuclideanSpace ℝ (Fin n))) (κ : ℝ)
    (hκ : 0 ≤ κ) (hP : ∀ᵐ u ∂P, ‖u‖ ≤ 1) (y : EuclideanSpace ℝ (Fin n)) :
    P Set.univ * ENNReal.ofReal (Real.exp (-κ * (‖y‖ + 1) ^ 2 / 2)) ≤
      smoothedDensity P κ y := by
  calc P Set.univ * ENNReal.ofReal (Real.exp (-κ * (‖y‖ + 1) ^ 2 / 2))
      = ∫⁻ _u, ENNReal.ofReal (Real.exp (-κ * (‖y‖ + 1) ^ 2 / 2)) ∂P := by
        rw [lintegral_const, mul_comm]
    _ ≤ smoothedDensity P κ y := by
        apply lintegral_mono_ae
        filter_upwards [hP] with u hu
        exact ENNReal.ofReal_le_ofReal (kernel_ge κ hκ y u hu)

private theorem smoothedDensity_add (P Q : Measure (EuclideanSpace ℝ (Fin n))) (κ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    smoothedDensity (P + Q) κ y = smoothedDensity P κ y + smoothedDensity Q κ y :=
  lintegral_add_measure _ _ _

private theorem lintegral_gaussian_norm (b : ℝ) (hb : 0 < b) :
    ∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (Real.exp (-b * ‖y‖ ^ 2)) =
      ENNReal.ofReal ((Real.pi / b) ^ ((n : ℝ) / 2)) := by
  have hI := GaussianFourier.integral_rexp_neg_mul_sq_norm
    (V := EuclideanSpace ℝ (Fin n)) hb
  rw [finrank_euclideanSpace_fin] at hI
  have hpos : 0 < (Real.pi / b) ^ ((n : ℝ) / 2) :=
    Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin n) => Real.exp (-b * ‖y‖ ^ 2)) :=
    Integrable.of_integral_ne_zero (by rw [hI]; exact hpos.ne')
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le)), hI]

private theorem lintegral_kernel (κ : ℝ) (hκ : 0 < κ) (u : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ y, ENNReal.ofReal (gaussianKernel κ y u) =
      ENNReal.ofReal ((2 * Real.pi / κ) ^ ((n : ℝ) / 2)) := by
  have h := lintegral_sub_right_eq_self (μ := volume)
    (fun y : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (Real.exp (-(κ / 2) * ‖y‖ ^ 2))) u
  have heq : (fun y => ENNReal.ofReal (gaussianKernel κ y u)) =
      fun y => ENNReal.ofReal (Real.exp (-(κ / 2) * ‖y - u‖ ^ 2)) := by
    funext y
    unfold gaussianKernel
    congr 2
    ring
  rw [heq, h, lintegral_gaussian_norm (κ / 2) (by positivity)]
  congr 2
  field_simp

private theorem kernel_rpow (κ θ : ℝ) (hθ : 0 ≤ θ) (y u : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal (gaussianKernel κ y u) ^ θ = ENNReal.ofReal (gaussianKernel (θ * κ) y u) := by
  unfold gaussianKernel
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hθ, ← Real.exp_mul]
  congr 2
  ring

private theorem jensen_rpow {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (f : α → ℝ≥0∞) (hf : AEMeasurable f P) :
    ∫⁻ u, f u ^ θ ∂P ≤ (∫⁻ u, f u ∂P) ^ θ := by
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := P) (g := fun _ => (1 : ℝ≥0∞)) hf
    aemeasurable_const hθ0 (by linarith : 0 ≤ 1 - θ) (by ring : θ + (1 - θ) = 1)
  simpa [ENNReal.one_rpow, lintegral_const, measure_univ] using h

/-- The normalizer lower bound (4.2) of the proof of Lemma 4.2, without the Gaussian constant. -/
private theorem normalizer_ge (P : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P] (κ θ : ℝ) (hκ : 0 < κ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ENNReal.ofReal ((2 * Real.pi / (θ * κ)) ^ ((n : ℝ) / 2)) ≤
      ∫⁻ y, smoothedDensity P κ y ^ θ := by
  have hmeas : AEMeasurable (Function.uncurry fun (u y : EuclideanSpace ℝ (Fin n)) =>
      ENNReal.ofReal (gaussianKernel (θ * κ) y u)) (P.prod volume) := by
    apply Measurable.aemeasurable
    change Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      ENNReal.ofReal (gaussianKernel (θ * κ) p.2 p.1))
    apply ENNReal.measurable_ofReal.comp
    apply Continuous.measurable
    unfold gaussianKernel
    fun_prop
  set G : ℝ≥0∞ := ENNReal.ofReal ((2 * Real.pi / (θ * κ)) ^ ((n : ℝ) / 2)) with hG
  have h1 : G = ∫⁻ _u, G ∂P := by rw [lintegral_const, measure_univ, mul_one]
  have h2 : (∫⁻ _u, G ∂P) =
      ∫⁻ u, (∫⁻ y, ENNReal.ofReal (gaussianKernel (θ * κ) y u) ∂volume) ∂P := by
    apply lintegral_congr
    intro u
    rw [lintegral_kernel (θ * κ) (mul_pos hθ0 hκ) u]
  have h3 : (∫⁻ u, (∫⁻ y, ENNReal.ofReal (gaussianKernel (θ * κ) y u) ∂volume) ∂P) =
      ∫⁻ y, (∫⁻ u, ENNReal.ofReal (gaussianKernel (θ * κ) y u) ∂P) ∂volume :=
    lintegral_lintegral_swap hmeas
  have h4 : (∫⁻ y, (∫⁻ u, ENNReal.ofReal (gaussianKernel (θ * κ) y u) ∂P) ∂volume) ≤
      ∫⁻ y, smoothedDensity P κ y ^ θ := by
    apply lintegral_mono
    intro y
    have hj := jensen_rpow P θ hθ0.le hθ1 (fun u => ENNReal.ofReal (gaussianKernel κ y u))
      ((measurable_kernel κ).comp (measurable_const.prodMk measurable_id)).aemeasurable
    simp only [kernel_rpow κ θ hθ0.le y] at hj
    exact hj
  rw [h1, h2, h3]
  exact h4

private theorem tail_lintegral (P : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P] (hP : ∀ᵐ u ∂P, ‖u‖ ≤ 1) (κ θ ρ : ℝ) (hκ : 0 < κ) (hθ0 : 0 < θ)
    (hρ : 4 ≤ ρ) :
    ∫⁻ y in {y : EuclideanSpace ℝ (Fin n) | ρ < ‖y‖}, smoothedDensity P κ y ^ θ ≤
      ENNReal.ofReal (Real.exp (-(θ * κ) * ρ ^ 2 / 8) *
        (Real.pi / (θ * κ / 8)) ^ ((n : ℝ) / 2)) := by
  have hpt : ∀ y ∈ {y : EuclideanSpace ℝ (Fin n) | ρ < ‖y‖}, smoothedDensity P κ y ^ θ ≤
      ENNReal.ofReal (Real.exp (-(θ * κ) * ρ ^ 2 / 8)) *
        ENNReal.ofReal (Real.exp (-(θ * κ / 8) * ‖y‖ ^ 2)) := by
    intro y hy
    have hy : ρ < ‖y‖ := hy
    have h1 := smoothedDensity_le P κ hκ.le hP y
    rw [measure_univ, one_mul, max_eq_left (by linarith)] at h1
    calc smoothedDensity P κ y ^ θ
        ≤ ENNReal.ofReal (Real.exp (-κ * (‖y‖ - 1) ^ 2 / 2)) ^ θ :=
          ENNReal.rpow_le_rpow h1 hθ0.le
      _ = ENNReal.ofReal (Real.exp (-κ * (‖y‖ - 1) ^ 2 / 2 * θ)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hθ0.le, ← Real.exp_mul]
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          have hr1 : ‖y‖ ^ 2 / 2 ≤ (‖y‖ - 1) ^ 2 := by
            nlinarith [mul_nonneg (sub_nonneg.mpr (show 4 ≤ ‖y‖ by linarith)) (norm_nonneg y)]
          have hr2 : ρ ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (by linarith) hy.le 2
          have hk : 0 ≤ θ * κ * ((‖y‖ - 1) ^ 2 / 2 - ρ ^ 2 / 8 - ‖y‖ ^ 2 / 8) :=
            mul_nonneg (mul_pos hθ0 hκ).le (by linarith)
          nlinarith
  calc ∫⁻ y in {y : EuclideanSpace ℝ (Fin n) | ρ < ‖y‖}, smoothedDensity P κ y ^ θ
      ≤ ∫⁻ y in {y : EuclideanSpace ℝ (Fin n) | ρ < ‖y‖},
          ENNReal.ofReal (Real.exp (-(θ * κ) * ρ ^ 2 / 8)) *
            ENNReal.ofReal (Real.exp (-(θ * κ / 8) * ‖y‖ ^ 2)) :=
        setLIntegral_mono' (measurableSet_lt measurable_const measurable_norm) hpt
    _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (-(θ * κ) * ρ ^ 2 / 8)) *
          ENNReal.ofReal (Real.exp (-(θ * κ / 8) * ‖y‖ ^ 2)) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (Real.exp (-(θ * κ) * ρ ^ 2 / 8)) *
          ∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (Real.exp (-(θ * κ / 8) * ‖y‖ ^ 2)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := by
        rw [lintegral_gaussian_norm _ (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]

private theorem normalizer_lt_top (P : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P] (hP : ∀ᵐ u ∂P, ‖u‖ ≤ 1) (κ θ : ℝ) (hκ : 0 < κ) (hθ0 : 0 < θ) :
    ∫⁻ y, smoothedDensity P κ y ^ θ < ∞ := by
  have hpt : ∀ y : EuclideanSpace ℝ (Fin n), smoothedDensity P κ y ^ θ ≤
      ENNReal.ofReal (Real.exp (θ * κ / 2)) *
        ENNReal.ofReal (Real.exp (-(θ * κ / 4) * ‖y‖ ^ 2)) := by
    intro y
    have h1 := smoothedDensity_le P κ hκ.le hP y
    rw [measure_univ, one_mul] at h1
    calc smoothedDensity P κ y ^ θ
        ≤ ENNReal.ofReal (Real.exp (-κ * (max (‖y‖ - 1) 0) ^ 2 / 2)) ^ θ :=
          ENNReal.rpow_le_rpow h1 hθ0.le
      _ = ENNReal.ofReal (Real.exp (-κ * (max (‖y‖ - 1) 0) ^ 2 / 2 * θ)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hθ0.le, ← Real.exp_mul]
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          have hm : ‖y‖ ^ 2 / 2 - 1 ≤ (max (‖y‖ - 1) 0) ^ 2 := by
            rcases le_total 1 ‖y‖ with h | h
            · rw [max_eq_left (by linarith)]
              nlinarith [sq_nonneg (‖y‖ - 2)]
            · rw [max_eq_right (by linarith)]
              nlinarith [norm_nonneg y]
          have hk : 0 ≤ θ * κ * ((max (‖y‖ - 1) 0) ^ 2 - (‖y‖ ^ 2 / 2 - 1)) :=
            mul_nonneg (mul_pos hθ0 hκ).le (by linarith)
          nlinarith
  calc ∫⁻ y, smoothedDensity P κ y ^ θ
      ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (θ * κ / 2)) *
          ENNReal.ofReal (Real.exp (-(θ * κ / 4) * ‖y‖ ^ 2)) := lintegral_mono hpt
    _ = ENNReal.ofReal (Real.exp (θ * κ / 2)) *
          ∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (Real.exp (-(θ * κ / 4) * ‖y‖ ^ 2)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ∞ := by
        rw [lintegral_gaussian_norm _ (by positivity)]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private theorem normalizer_ne_zero (P : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P] (κ θ : ℝ) (hκ : 0 < κ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∫⁻ y, smoothedDensity P κ y ^ θ ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _))
    (normalizer_ge P κ θ hκ hθ0 hθ1))

/-- The flattened smoothed law of Lemma 4.2 (`Amp`, printed p.25): the probability density
proportional to `q^θ` on `ℝⁿ`, where `q` is the density of `U + W`, `U ~ P`, `W ~ N(0, σ²I/n)`. -/
def flattenedSmoothedLaw (P : Measure (EuclideanSpace ℝ (Fin n))) (θ σ : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  (∫⁻ y, smoothedDensity P ((n : ℝ) / σ ^ 2) y ^ θ)⁻¹ •
    volume.withDensity (fun y => smoothedDensity P ((n : ℝ) / σ ^ 2) y ^ θ)

/-- Events of the flattened smoothed law are normalized integrals of `q^θ`. -/
theorem flattenedSmoothedLaw_apply (P : Measure (EuclideanSpace ℝ (Fin n))) (θ σ : ℝ)
    (A : Set (EuclideanSpace ℝ (Fin n))) (hA : MeasurableSet A) :
    flattenedSmoothedLaw P θ σ A =
      (∫⁻ y, smoothedDensity P ((n : ℝ) / σ ^ 2) y ^ θ)⁻¹ *
        ∫⁻ y in A, smoothedDensity P ((n : ℝ) / σ ^ 2) y ^ θ := by
  rw [flattenedSmoothedLaw, Measure.smul_apply, withDensity_apply _ hA, smul_eq_mul]

/-- For a probability law on the unit ball, `0 < θ ≤ 1` and `σ > 0`, the flattened smoothed law
is a probability measure: its normalizer is positive and finite. -/
theorem flattenedSmoothedLaw_isProbability (hn : 0 < n) (P : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P] (hP : ∀ᵐ u ∂P, ‖u‖ ≤ 1) (θ σ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hσ : 0 < σ) : IsProbabilityMeasure (flattenedSmoothedLaw P θ σ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hκ : (0 : ℝ) < (n : ℝ) / σ ^ 2 := by positivity
  constructor
  rw [flattenedSmoothedLaw_apply P θ σ _ MeasurableSet.univ, Measure.restrict_univ]
  exact ENNReal.inv_mul_cancel (normalizer_ne_zero P _ θ hκ hθ0 hθ1)
    (normalizer_lt_top P hP _ θ hκ hθ0).ne

/-- Equation (4.3) of Lemma 4.2: the flattened smoothed law puts mass at most `e^{-n}` outside
every radius `ρ ≥ 4` with `θρ² ≥ 16σ²`, in particular outside `4 max{1, σ/√θ}`. -/
theorem lemma4_2_norm_tail (hn : 0 < n) (P : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P] (hP : ∀ᵐ u ∂P, ‖u‖ ≤ 1) (θ σ ρ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hσ : 0 < σ) (hρ4 : 4 ≤ ρ) (hρσ : 16 * σ ^ 2 ≤ θ * ρ ^ 2) :
    flattenedSmoothedLaw P θ σ {y | ρ < ‖y‖} ≤ ENNReal.ofReal (Real.exp (-n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set κ : ℝ := (n : ℝ) / σ ^ 2 with hκdef
  have hκ : 0 < κ := by positivity
  set G : ℝ := (2 * Real.pi / (θ * κ)) ^ ((n : ℝ) / 2) with hGdef
  have hG : 0 < G := Real.rpow_pos_of_pos (by positivity) _
  have hZ := normalizer_ge P κ θ hκ hθ0 hθ1
  have hT := tail_lintegral P hP κ θ ρ hκ hθ0 hρ4
  have hH : (Real.pi / (θ * κ / 8)) ^ ((n : ℝ) / 2) = 2 ^ n * G := by
    have h4 : Real.pi / (θ * κ / 8) = 4 * (2 * Real.pi / (θ * κ)) := by
      field_simp
      ring
    rw [h4, Real.mul_rpow (by norm_num) (by positivity)]
    congr 1
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      show (2 : ℝ) * ((n : ℝ) / 2) = ((n : ℕ) : ℝ) by ring, Real.rpow_natCast]
  have hexp : Real.exp (-(θ * κ) * ρ ^ 2 / 8) * 2 ^ n ≤ Real.exp (-n) := by
    have h16 : 16 ≤ θ * ρ ^ 2 / σ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hθκ : θ * κ * ρ ^ 2 = n * (θ * ρ ^ 2 / σ ^ 2) := by
      rw [hκdef]
      field_simp
    have h1 : -(θ * κ) * ρ ^ 2 / 8 ≤ -2 * n := by
      have := mul_le_mul_of_nonneg_left h16 hn0.le
      nlinarith
    have h2 : (2 : ℝ) ^ n ≤ Real.exp n := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) he n
        _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]
    calc Real.exp (-(θ * κ) * ρ ^ 2 / 8) * 2 ^ n ≤ Real.exp (-2 * n) * Real.exp n :=
          mul_le_mul (Real.exp_le_exp.mpr h1) h2 (by positivity) (Real.exp_pos _).le
      _ = Real.exp (-n) := by rw [← Real.exp_add]; congr 1; ring
  rw [flattenedSmoothedLaw_apply P θ σ _ (measurableSet_lt measurable_const measurable_norm)]
  calc (∫⁻ y, smoothedDensity P κ y ^ θ)⁻¹ *
        ∫⁻ y in {y : EuclideanSpace ℝ (Fin n) | ρ < ‖y‖}, smoothedDensity P κ y ^ θ
      ≤ (ENNReal.ofReal G)⁻¹ *
          ENNReal.ofReal (Real.exp (-(θ * κ) * ρ ^ 2 / 8) * (2 ^ n * G)) :=
        mul_le_mul' (ENNReal.inv_le_inv.mpr hZ) (hT.trans_eq (by rw [hH]))
    _ = ENNReal.ofReal (Real.exp (-(θ * κ) * ρ ^ 2 / 8) * 2 ^ n) := by
        rw [← ENNReal.ofReal_inv_of_pos hG, ← ENNReal.ofReal_mul (inv_nonneg.mpr hG.le)]
        congr 1
        field_simp
    _ ≤ ENNReal.ofReal (Real.exp (-n)) := ENNReal.ofReal_le_ofReal hexp

private theorem kernel_shift (κ a : ℝ) (hκ : 0 ≤ κ) (ha : 0 ≤ a)
    (v₀ y u : EuclideanSpace ℝ (Fin n)) (hv : ‖v₀‖ = 1)
    (hu : a ≤ ⟪u, v₀⟫) (hy : ⟪y, v₀⟫ ≤ a / 2) :
    gaussianKernel κ y u ≤
      Real.exp (-κ * a ^ 2 / 8) * gaussianKernel κ (y + (a / 2) • v₀) u := by
  unfold gaussianKernel
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hexp : ‖y + (a / 2) • v₀ - u‖ ^ 2 = ‖y - u‖ ^ 2 + a * ⟪y - u, v₀⟫ + a ^ 2 / 4 := by
    rw [show y + (a / 2) • v₀ - u = (y - u) + (a / 2) • v₀ by abel, norm_add_sq_real,
      real_inner_smul_right, norm_smul, hv, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have hin : ⟪y - u, v₀⟫ = ⟪y, v₀⟫ - ⟪u, v₀⟫ := inner_sub_left _ _ _
  have hneg : a * ⟪y - u, v₀⟫ ≤ -(a ^ 2 / 2) := by
    rw [hin]
    nlinarith [mul_le_mul_of_nonneg_left (show ⟪y, v₀⟫ - ⟪u, v₀⟫ ≤ -(a / 2) by linarith) ha]
  have hkey : ‖y + (a / 2) • v₀ - u‖ ^ 2 + a ^ 2 / 4 ≤ ‖y - u‖ ^ 2 := by linarith
  have := mul_le_mul_of_nonneg_left hkey hκ
  linarith

private theorem smoothed_shift (P : Measure (EuclideanSpace ℝ (Fin n))) (κ a θ : ℝ)
    (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hθ : 0 ≤ θ) (v₀ : EuclideanSpace ℝ (Fin n)) (hv : ‖v₀‖ = 1)
    (hP : ∀ᵐ u ∂P, a ≤ ⟪u, v₀⟫) (y : EuclideanSpace ℝ (Fin n)) (hy : ⟪y, v₀⟫ ≤ a / 2) :
    smoothedDensity P κ y ^ θ ≤ ENNReal.ofReal (Real.exp (-(θ * κ * a ^ 2) / 8)) *
      smoothedDensity P κ (y + (a / 2) • v₀) ^ θ := by
  have h : smoothedDensity P κ y ≤
      ENNReal.ofReal (Real.exp (-κ * a ^ 2 / 8)) * smoothedDensity P κ (y + (a / 2) • v₀) := by
    unfold smoothedDensity
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hP] with u hu
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (kernel_shift κ a hκ ha v₀ y u hv hu hy)
  calc smoothedDensity P κ y ^ θ
      ≤ (ENNReal.ofReal (Real.exp (-κ * a ^ 2 / 8)) *
          smoothedDensity P κ (y + (a / 2) • v₀)) ^ θ := ENNReal.rpow_le_rpow h hθ
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hθ,
          ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hθ, ← Real.exp_mul]
        congr 3
        ring

private theorem setLIntegral_le_of_shift (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (S : Set (EuclideanSpace ℝ (Fin n))) (hS : MeasurableSet S) (K : ℝ≥0∞) (hK : K ≠ ∞)
    (w : EuclideanSpace ℝ (Fin n)) (h : ∀ y ∈ S, f y ≤ K * f (y + w)) :
    ∫⁻ y in S, f y ≤ K * ∫⁻ y, f y :=
  calc ∫⁻ y in S, f y ≤ ∫⁻ y in S, K * f (y + w) := setLIntegral_mono' hS h
    _ ≤ ∫⁻ y, K * f (y + w) := setLIntegral_le_lintegral _ _
    _ = K * ∫⁻ y, f (y + w) := lintegral_const_mul' _ _ hK
    _ = K * ∫⁻ y, f y := by rw [lintegral_add_right_eq_self f w]

private theorem rpow_add_rpow_le_two (a b : ℝ≥0∞) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    a ^ θ + b ^ θ ≤ (2 : ℝ≥0∞) ^ (1 - θ) * (a + b) ^ θ := by
  have hp : 1 ≤ 1 / θ := by rw [le_div_iff₀ hθ0]; linarith
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow (a ^ θ) (b ^ θ) hp
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hθ0.ne', ENNReal.rpow_one,
    ENNReal.rpow_one] at h
  have h2 := ENNReal.rpow_le_rpow h hθ0.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hθ0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hθ0.le, ← ENNReal.rpow_mul,
    show (1 / θ - 1) * θ = 1 - θ by rw [sub_mul, one_div_mul_cancel hθ0.ne', one_mul]] at h2

private theorem bad_le_good (Pb Pg : Measure (EuclideanSpace ℝ (Fin n))) (κ ρ β : ℝ)
    (hκ : 0 ≤ κ) (hρ : 1 ≤ ρ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hPb : ∀ᵐ u ∂Pb, ‖u‖ ≤ 1) (hPg : ∀ᵐ u ∂Pg, ‖u‖ ≤ 1)
    (hb : Pb Set.univ ≤ ENNReal.ofReal β) (hg : ENNReal.ofReal (1 - β) ≤ Pg Set.univ)
    (y : EuclideanSpace ℝ (Fin n)) (hy : ‖y‖ ≤ ρ) :
    smoothedDensity Pb κ y ≤
      ENNReal.ofReal (β / (1 - β) * Real.exp (2 * κ * ρ)) * smoothedDensity Pg κ y := by
  have e1 := smoothedDensity_le Pb κ hκ hPb y
  have e2 := smoothedDensity_ge Pg κ hκ hPg y
  have h1β : 0 < 1 - β := by linarith
  have hreal : β * Real.exp (-κ * (max (‖y‖ - 1) 0) ^ 2 / 2) ≤
      β / (1 - β) * Real.exp (2 * κ * ρ) * ((1 - β) * Real.exp (-κ * (‖y‖ + 1) ^ 2 / 2)) := by
    have hrw : β / (1 - β) * Real.exp (2 * κ * ρ) *
        ((1 - β) * Real.exp (-κ * (‖y‖ + 1) ^ 2 / 2)) =
        β * Real.exp (2 * κ * ρ + -κ * (‖y‖ + 1) ^ 2 / 2) := by
      rw [Real.exp_add]
      field_simp
    rw [hrw]
    apply mul_le_mul_of_nonneg_left _ hβ0
    apply Real.exp_le_exp.mpr
    have hm : (‖y‖ + 1) ^ 2 - (max (‖y‖ - 1) 0) ^ 2 ≤ 4 * ρ := by
      rcases le_total 1 ‖y‖ with h | h
      · rw [max_eq_left (by linarith)]
        nlinarith
      · rw [max_eq_right (by linarith)]
        nlinarith [norm_nonneg y]
    nlinarith [mul_le_mul_of_nonneg_left hm hκ]
  calc smoothedDensity Pb κ y
      ≤ Pb Set.univ * ENNReal.ofReal (Real.exp (-κ * (max (‖y‖ - 1) 0) ^ 2 / 2)) := e1
    _ ≤ ENNReal.ofReal β * ENNReal.ofReal (Real.exp (-κ * (max (‖y‖ - 1) 0) ^ 2 / 2)) := by
        gcongr
    _ = ENNReal.ofReal (β * Real.exp (-κ * (max (‖y‖ - 1) 0) ^ 2 / 2)) :=
        (ENNReal.ofReal_mul hβ0).symm
    _ ≤ ENNReal.ofReal (β / (1 - β) * Real.exp (2 * κ * ρ) *
          ((1 - β) * Real.exp (-κ * (‖y‖ + 1) ^ 2 / 2))) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (β / (1 - β) * Real.exp (2 * κ * ρ)) *
          (ENNReal.ofReal (1 - β) * ENNReal.ofReal (Real.exp (-κ * (‖y‖ + 1) ^ 2 / 2))) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul h1β.le]
    _ ≤ ENNReal.ofReal (β / (1 - β) * Real.exp (2 * κ * ρ)) *
          (Pg Set.univ * ENNReal.ofReal (Real.exp (-κ * (‖y‖ + 1) ^ 2 / 2))) := by
        gcongr
    _ ≤ _ := by gcongr

private theorem continuous_inner_left' (v₀ : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun u : EuclideanSpace ℝ (Fin n) => ⟪u, v₀⟫) := by fun_prop

/-- The good-component estimate behind (4.5)–(4.7): on `{|⟪y,v₀⟫| < a/2, ‖y‖ ≤ ρ}` the integral
of `q^θ` is at most `A 2^{1-θ} exp(-θκa²/8)` times the normalizer. -/
private theorem good_event_lintegral (P : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P] (hP : ∀ᵐ u ∂P, ‖u‖ ≤ 1) (v₀ : EuclideanSpace ℝ (Fin n))
    (hv₀ : ‖v₀‖ = 1) (a β θ κ ρ : ℝ) (ha : 0 < a) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) (hκ : 0 < κ) (hρ : 1 ≤ ρ)
    (hgood : ENNReal.ofReal (1 - β) ≤ P {u | a ≤ |⟪u, v₀⟫|}) :
    ∫⁻ y in {y | |⟪y, v₀⟫| < a / 2} ∩ {y | ‖y‖ ≤ ρ}, smoothedDensity P κ y ^ θ ≤
      ENNReal.ofReal ((1 + β / (1 - β) * Real.exp (2 * κ * ρ)) ^ θ *
        Real.exp (-(θ * κ * a ^ 2) / 8) * 2 ^ (1 - θ)) * ∫⁻ y, smoothedDensity P κ y ^ θ := by
  have hcont := continuous_inner_left' v₀
  set pos : Set (EuclideanSpace ℝ (Fin n)) := {u | a ≤ ⟪u, v₀⟫} with hpos
  set neg : Set (EuclideanSpace ℝ (Fin n)) := {u | ⟪u, v₀⟫ ≤ -a} with hneg
  set good : Set (EuclideanSpace ℝ (Fin n)) := {u | a ≤ |⟪u, v₀⟫|} with hgoodset
  have hposm : MeasurableSet pos := measurableSet_le measurable_const hcont.measurable
  have hnegm : MeasurableSet neg := measurableSet_le hcont.measurable measurable_const
  have hgoodm : MeasurableSet good :=
    measurableSet_le measurable_const (continuous_abs.comp hcont).measurable
  have hgood_eq : good = pos ∪ neg := by
    ext u
    simp only [hgoodset, hpos, hneg, Set.mem_ofPred_eq, Set.mem_union, le_abs']
    tauto
  have hdisj : Disjoint pos neg := by
    rw [Set.disjoint_left]
    intro u hu hu'
    have h1 : a ≤ ⟪u, v₀⟫ := hu
    have h2 : ⟪u, v₀⟫ ≤ -a := hu'
    linarith
  set Ppos := P.restrict pos
  set Pneg := P.restrict neg
  set Pgood := P.restrict good
  set Pbad := P.restrict goodᶜ
  have hPgood : Pgood = Ppos + Pneg := by
    show P.restrict good = P.restrict pos + P.restrict neg
    rw [hgood_eq]
    exact Measure.restrict_union hdisj hnegm
  have hPsplit : P = Pgood + Pbad := (Measure.restrict_add_restrict_compl hgoodm).symm
  have hsplit : ∀ y, smoothedDensity P κ y = smoothedDensity Pgood κ y + smoothedDensity Pbad κ y := by
    intro y
    conv_lhs => rw [hPsplit]
    exact smoothedDensity_add _ _ κ y
  have hgsplit : ∀ y, smoothedDensity Pgood κ y = smoothedDensity Ppos κ y + smoothedDensity Pneg κ y := by
    intro y
    rw [hPgood]
    exact smoothedDensity_add _ _ κ y
  have hb : Pbad Set.univ ≤ ENNReal.ofReal β := by
    rw [Measure.restrict_apply_univ, prob_compl_eq_one_sub hgoodm, tsub_le_iff_right]
    calc (1 : ℝ≥0∞) = ENNReal.ofReal β + ENNReal.ofReal (1 - β) := by
          rw [← ENNReal.ofReal_add hβ0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal β + P good := by gcongr
  have hg : ENNReal.ofReal (1 - β) ≤ Pgood Set.univ := by
    rw [Measure.restrict_apply_univ]
    exact hgood
  set A : ℝ := (1 + β / (1 - β) * Real.exp (2 * κ * ρ)) ^ θ with hA
  set K : ℝ := Real.exp (-(θ * κ * a ^ 2) / 8) with hK
  set T : Set (EuclideanSpace ℝ (Fin n)) := {y | |⟪y, v₀⟫| < a / 2} ∩ {y | ‖y‖ ≤ ρ} with hT
  have hTm : MeasurableSet T :=
    (measurableSet_lt (continuous_abs.comp hcont).measurable measurable_const).inter
      (measurableSet_le measurable_norm measurable_const)
  set gp := fun y => smoothedDensity Ppos κ y ^ θ with hgp
  set gn := fun y => smoothedDensity Pneg κ y ^ θ with hgn
  have hgpm : Measurable gp := (measurable_smoothedDensity Ppos κ).pow_const θ
  have hgnm : Measurable gn := (measurable_smoothedDensity Pneg κ).pow_const θ
  -- pointwise comparison with the good component on the ball
  have hpt : ∀ y ∈ T, smoothedDensity P κ y ^ θ ≤ ENNReal.ofReal A * (gp y + gn y) := by
    intro y hy
    have hyρ : ‖y‖ ≤ ρ := hy.2
    have hbad := bad_le_good Pbad Pgood κ ρ β hκ.le hρ hβ0 hβ1 (ae_restrict_of_ae hP)
      (ae_restrict_of_ae hP) hb hg y hyρ
    have hB0 : 0 ≤ β / (1 - β) * Real.exp (2 * κ * ρ) :=
      mul_nonneg (div_nonneg hβ0 (by linarith)) (Real.exp_pos _).le
    calc smoothedDensity P κ y ^ θ
        = (smoothedDensity Pgood κ y + smoothedDensity Pbad κ y) ^ θ := by rw [hsplit]
      _ ≤ (smoothedDensity Pgood κ y + ENNReal.ofReal (β / (1 - β) * Real.exp (2 * κ * ρ)) *
            smoothedDensity Pgood κ y) ^ θ := by gcongr
      _ = ENNReal.ofReal A * smoothedDensity Pgood κ y ^ θ := by
          rw [show smoothedDensity Pgood κ y + ENNReal.ofReal (β / (1 - β) *
              Real.exp (2 * κ * ρ)) * smoothedDensity Pgood κ y =
              ENNReal.ofReal (1 + β / (1 - β) * Real.exp (2 * κ * ρ)) *
                smoothedDensity Pgood κ y by
            rw [ENNReal.ofReal_add zero_le_one hB0, ENNReal.ofReal_one, add_mul, one_mul],
            ENNReal.mul_rpow_of_nonneg _ _ hθ0.le, ENNReal.ofReal_rpow_of_nonneg (by linarith) hθ0.le]
      _ ≤ ENNReal.ofReal A * (gp y + gn y) := by
          gcongr
          rw [hgsplit]
          exact ENNReal.rpow_add_le_add_rpow _ _ hθ0.le hθ1
  -- the shifts
  have hshp : ∫⁻ y in T, gp y ≤ ENNReal.ofReal K * ∫⁻ y, gp y := by
    apply setLIntegral_le_of_shift gp T hTm _ ENNReal.ofReal_ne_top ((a / 2) • v₀)
    intro y hy
    have hy' : ⟪y, v₀⟫ ≤ a / 2 := (le_abs_self _).trans hy.1.le
    exact smoothed_shift Ppos κ a θ hκ.le ha.le hθ0.le v₀ hv₀ (ae_restrict_mem hposm) y hy'
  have hshn : ∫⁻ y in T, gn y ≤ ENNReal.ofReal K * ∫⁻ y, gn y := by
    apply setLIntegral_le_of_shift gn T hTm _ ENNReal.ofReal_ne_top ((a / 2) • (-v₀))
    intro y hy
    have hy' : ⟪y, -v₀⟫ ≤ a / 2 := by
      rw [inner_neg_right]
      exact (neg_le_abs _).trans hy.1.le
    have hPn : ∀ᵐ u ∂Pneg, a ≤ ⟪u, -v₀⟫ := by
      filter_upwards [ae_restrict_mem hnegm] with u hu
      have hu' : ⟪u, v₀⟫ ≤ -a := hu
      rw [inner_neg_right]
      linarith
    exact smoothed_shift Pneg κ a θ hκ.le ha.le hθ0.le (-v₀) (by rw [norm_neg, hv₀]) hPn y hy'
  -- the two components against the normalizer
  have hcomp : (∫⁻ y, gp y) + ∫⁻ y, gn y ≤
      (2 : ℝ≥0∞) ^ (1 - θ) * ∫⁻ y, smoothedDensity P κ y ^ θ := by
    have e1 : (∫⁻ y, gp y) + ∫⁻ y, gn y = ∫⁻ y, (gp y + gn y) := (lintegral_add_left hgpm gn).symm
    rw [e1, ← lintegral_const_mul' _ _
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top)]
    apply lintegral_mono
    intro y
    calc gp y + gn y ≤ (2 : ℝ≥0∞) ^ (1 - θ) *
          (smoothedDensity Ppos κ y + smoothedDensity Pneg κ y) ^ θ :=
          rpow_add_rpow_le_two _ _ θ hθ0 hθ1
      _ ≤ (2 : ℝ≥0∞) ^ (1 - θ) * smoothedDensity P κ y ^ θ := by
          gcongr
          rw [← hgsplit, hsplit]
          exact le_self_add
  have htwo : (2 : ℝ≥0∞) ^ (1 - θ) = ENNReal.ofReal ((2 : ℝ) ^ (1 - θ)) := by
    rw [← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hA0 : 0 ≤ A := Real.rpow_nonneg (by
    have : 0 ≤ β / (1 - β) * Real.exp (2 * κ * ρ) :=
      mul_nonneg (div_nonneg hβ0 (by linarith)) (Real.exp_pos _).le
    linarith) _
  calc ∫⁻ y in T, smoothedDensity P κ y ^ θ
      ≤ ∫⁻ y in T, ENNReal.ofReal A * (gp y + gn y) := setLIntegral_mono' hTm hpt
    _ = ENNReal.ofReal A * ((∫⁻ y in T, gp y) + ∫⁻ y in T, gn y) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        exact lintegral_add_left hgpm gn
    _ ≤ ENNReal.ofReal A * (ENNReal.ofReal K * (∫⁻ y, gp y) + ENNReal.ofReal K * ∫⁻ y, gn y) := by
        gcongr
    _ = ENNReal.ofReal A * ENNReal.ofReal K * ((∫⁻ y, gp y) + ∫⁻ y, gn y) := by ring
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal K *
          ((2 : ℝ≥0∞) ^ (1 - θ) * ∫⁻ y, smoothedDensity P κ y ^ θ) := by gcongr
    _ = _ := by
        rw [htwo, ← mul_assoc, ← ENNReal.ofReal_mul hA0, ← ENNReal.ofReal_mul
          (mul_nonneg hA0 (Real.exp_pos _).le)]

/-- **Lemma 4.2** (smoothing and flattening with an arbitrary smoothing parameter, printed p.25):
if `P` lives on the unit ball and puts mass `≥ 1 - β` on `{a ≤ |⟪u, v₀⟫|}`, then the flattened
smoothed law puts mass at most `e^{-n} + 2 A_σ e^{-θna²/(8σ²)}` on
`{‖y‖ > 4 max{1, σ/√θ}} ∪ {|⟪y, v₀⟫| < a/2}`. -/
theorem lemma4_2 (hn : 0 < n) (P : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P]
    (hP : ∀ᵐ u ∂P, ‖u‖ ≤ 1) (v₀ : EuclideanSpace ℝ (Fin n)) (hv₀ : ‖v₀‖ = 1)
    (a β θ σ : ℝ) (ha : 0 < a) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hσ : 0 < σ) (hgood : 1 - β ≤ P.real {u | a ≤ |⟪u, v₀⟫|}) :
    (flattenedSmoothedLaw P θ σ).real
        {y | 4 * max 1 (σ / Real.sqrt θ) < ‖y‖ ∨ |⟪y, v₀⟫| < a / 2} ≤
      Real.exp (-n) + 2 * (1 + β / (1 - β) *
          Real.exp (8 * n / σ ^ 2 * max 1 (σ / Real.sqrt θ))) ^ θ *
        Real.exp (-(θ * n * a ^ 2) / (8 * σ ^ 2)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have := flattenedSmoothedLaw_isProbability hn P hP θ σ hθ0 hθ1 hσ
  set X := max 1 (σ / Real.sqrt θ) with hX
  set ρ := 4 * X with hρ
  set κ : ℝ := (n : ℝ) / σ ^ 2 with hκdef
  have hκ : 0 < κ := by positivity
  have hX1 : 1 ≤ X := le_max_left _ _
  have hρ4 : 4 ≤ ρ := by rw [hρ]; linarith
  have hρσ : 16 * σ ^ 2 ≤ θ * ρ ^ 2 := by
    have hs : σ / Real.sqrt θ ≤ X := le_max_right _ _
    have hs0 : 0 ≤ σ / Real.sqrt θ := by positivity
    have hsq : (σ / Real.sqrt θ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hs0 hs 2
    rw [div_pow, Real.sq_sqrt hθ0.le, div_le_iff₀ hθ0] at hsq
    rw [hρ]
    nlinarith
  have hcont := continuous_inner_left' v₀
  have hgood' : ENNReal.ofReal (1 - β) ≤ P {u | a ≤ |⟪u, v₀⟫|} :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr hgood
  have hTm : MeasurableSet ({y | |⟪y, v₀⟫| < a / 2} ∩ {y | ‖y‖ ≤ ρ} :
      Set (EuclideanSpace ℝ (Fin n))) :=
    (measurableSet_lt (continuous_abs.comp hcont).measurable measurable_const).inter
      (measurableSet_le measurable_norm measurable_const)
  have htail := lemma4_2_norm_tail hn P hP θ σ ρ hθ0 hθ1 hσ hρ4 hρσ
  have hZ0 := normalizer_ne_zero P κ θ hκ hθ0 hθ1
  have hZtop := (normalizer_lt_top P hP κ θ hκ hθ0).ne
  set c : ℝ := (1 + β / (1 - β) * Real.exp (2 * κ * ρ)) ^ θ *
      Real.exp (-(θ * κ * a ^ 2) / 8) * 2 ^ (1 - θ) with hc
  have hgoodT : flattenedSmoothedLaw P θ σ ({y | |⟪y, v₀⟫| < a / 2} ∩ {y | ‖y‖ ≤ ρ}) ≤
      ENNReal.ofReal c := by
    rw [flattenedSmoothedLaw_apply P θ σ _ hTm]
    have h := good_event_lintegral P hP v₀ hv₀ a β θ κ ρ ha hβ0 hβ1 hθ0 hθ1 hκ
      (by linarith) hgood'
    calc (∫⁻ y, smoothedDensity P κ y ^ θ)⁻¹ *
          ∫⁻ y in {y | |⟪y, v₀⟫| < a / 2} ∩ {y | ‖y‖ ≤ ρ}, smoothedDensity P κ y ^ θ
        ≤ (∫⁻ y, smoothedDensity P κ y ^ θ)⁻¹ *
            (ENNReal.ofReal c * ∫⁻ y, smoothedDensity P κ y ^ θ) := by gcongr
      _ = ENNReal.ofReal c := by
          rw [mul_comm, mul_assoc, ENNReal.mul_inv_cancel hZ0 hZtop, mul_one]
  have hsub : {y : EuclideanSpace ℝ (Fin n) | ρ < ‖y‖ ∨ |⟪y, v₀⟫| < a / 2} ⊆
      {y | ρ < ‖y‖} ∪ ({y | |⟪y, v₀⟫| < a / 2} ∩ {y | ‖y‖ ≤ ρ}) := by
    intro y hy
    rcases lt_or_ge ρ ‖y‖ with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hy.resolve_left (not_lt.mpr h), h⟩
  have hmeasure : flattenedSmoothedLaw P θ σ
      {y | ρ < ‖y‖ ∨ |⟪y, v₀⟫| < a / 2} ≤
      ENNReal.ofReal (Real.exp (-n)) + ENNReal.ofReal c :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add htail hgoodT))
  have hc0 : 0 ≤ c := by positivity
  have hreal : (flattenedSmoothedLaw P θ σ).real {y | ρ < ‖y‖ ∨ |⟪y, v₀⟫| < a / 2} ≤
      Real.exp (-n) + c := by
    rw [measureReal_def]
    have := ENNReal.toReal_mono (by finiteness) hmeasure
    rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal hc0] at this
  refine hreal.trans ?_
  have h2 : (2 : ℝ) ^ (1 - θ) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 2)
  have hexp1 : 2 * κ * ρ = 8 * n / σ ^ 2 * X := by rw [hκdef, hρ]; ring
  have hexp2 : -(θ * κ * a ^ 2) / 8 = -(θ * n * a ^ 2) / (8 * σ ^ 2) := by
    rw [hκdef]; field_simp
  rw [hc, hexp1, hexp2]
  have hA0 : 0 ≤ (1 + β / (1 - β) * Real.exp (8 * n / σ ^ 2 * X)) ^ θ := by
    apply Real.rpow_nonneg
    have : 0 ≤ β / (1 - β) * Real.exp (8 * n / σ ^ 2 * X) :=
      mul_nonneg (div_nonneg hβ0 (by linarith)) (Real.exp_pos _).le
    linarith
  have hE0 := (Real.exp_pos (-(θ * n * a ^ 2) / (8 * σ ^ 2))).le
  nlinarith [mul_nonneg hA0 hE0]

/-- Lemma 4.2 in its printed form (4.1), for the normalized output: `|⟪Y/‖Y‖, v₀⟫| ≥ (a/8) min{1, √θ/σ}` except with
probability at most `e^{-n} + 2 A_σ e^{-θna²/(8σ²)}`. -/
theorem lemma4_2_normalized (hn : 0 < n) (P : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P] (hP : ∀ᵐ u ∂P, ‖u‖ ≤ 1) (v₀ : EuclideanSpace ℝ (Fin n))
    (hv₀ : ‖v₀‖ = 1) (a β θ σ : ℝ) (ha : 0 < a) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) (hσ : 0 < σ) (hgood : 1 - β ≤ P.real {u | a ≤ |⟪u, v₀⟫|}) :
    (flattenedSmoothedLaw P θ σ).real
        {y | |⟪‖y‖⁻¹ • y, v₀⟫| < a / 8 * min 1 (Real.sqrt θ / σ)} ≤
      Real.exp (-n) + 2 * (1 + β / (1 - β) *
          Real.exp (8 * n / σ ^ 2 * max 1 (σ / Real.sqrt θ))) ^ θ *
        Real.exp (-(θ * n * a ^ 2) / (8 * σ ^ 2)) := by
  have := flattenedSmoothedLaw_isProbability hn P hP θ σ hθ0 hθ1 hσ
  refine le_trans (measureReal_mono ?_) (lemma4_2 hn P hP v₀ hv₀ a β θ σ ha hβ0 hβ1 hθ0 hθ1 hσ hgood)
  intro y hy
  have hy : |⟪‖y‖⁻¹ • y, v₀⟫| < a / 8 * min 1 (Real.sqrt θ / σ) := hy
  by_contra hcon
  simp only [Set.mem_ofPred_eq, not_or, not_lt] at hcon
  obtain ⟨hnorm, hinner⟩ := hcon
  set X := max 1 (σ / Real.sqrt θ) with hX
  have hX1 : 1 ≤ X := le_max_left _ _
  have hsθ : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ0
  -- `min 1 (√θ/σ) = 1/X`
  have hmin : min 1 (Real.sqrt θ / σ) = 1 / X := by
    rw [hX]
    rcases le_total 1 (σ / Real.sqrt θ) with h | h
    · rw [max_eq_right h, min_eq_right, one_div_div]
      rw [div_le_one hσ]
      rwa [le_div_iff₀ hsθ, one_mul] at h
    · rw [max_eq_left h, min_eq_left, div_one]
      rw [le_div_iff₀ hσ, one_mul]
      rwa [div_le_one hsθ] at h
  have hy0 : 0 < ‖y‖ := by
    by_contra h0
    have : y = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg y))
    rw [this, inner_zero_left, abs_zero] at hinner
    linarith
  rw [real_inner_smul_left, abs_mul, abs_inv, abs_norm, hmin] at hy
  have h1 : a / 2 / (4 * X) ≤ ‖y‖⁻¹ * |⟪y, v₀⟫| := by
    rw [div_le_iff₀ (by positivity)]
    rw [inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hy0]
    nlinarith [abs_nonneg ⟪y, v₀⟫]
  have h2 : a / 2 / (4 * X) = a / 8 * (1 / X) := by field_simp; ring
  linarith

end Smoothing

section Lemma8_18

open KS1694Rounding KS1694BallRounding PurePrivacy1694.KS.GaussianEnvelope ProbabilityTheory

variable {n : ℕ} {Z : Type*} [MeasurableSpace Z]

/-- The law of `S φ(Z)` for `Z ~ ν` and an independent uniform sign `S`: the randomly signed
unit-vector decoder of Lemma 8.18. -/
def signedDecoderLaw (ν : Measure Z) (φ : Z → EuclideanSpace ℝ (Fin n)) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  (2 : ℝ≥0∞)⁻¹ • (ν.map φ + ν.map (fun z => -φ z))

/-- The randomly signed decoder law is a probability measure. -/
theorem signedDecoderLaw_isProbability (ν : Measure Z) [IsProbabilityMeasure ν]
    (φ : Z → EuclideanSpace ℝ (Fin n)) (hφ : Measurable φ) :
    IsProbabilityMeasure (signedDecoderLaw ν φ) := by
  have hφn : Measurable (fun z => -φ z) := hφ.neg
  constructor
  rw [signedDecoderLaw, Measure.smul_apply, Measure.add_apply,
    Measure.map_apply hφ MeasurableSet.univ, Measure.map_apply hφn MeasurableSet.univ,
    Set.preimage_univ, Set.preimage_univ, measure_univ, smul_eq_mul, one_add_one_eq_two,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

private theorem signedDecoderLaw_unit (ν : Measure Z) (φ : Z → EuclideanSpace ℝ (Fin n))
    (hφ : Measurable φ) (hφ1 : ∀ z, ‖φ z‖ = 1) :
    ∀ᵐ u ∂(signedDecoderLaw ν φ), ‖u‖ ≤ 1 := by
  have hS : MeasurableSet {u : EuclideanSpace ℝ (Fin n) | ¬ ‖u‖ ≤ 1} :=
    (measurableSet_le measurable_norm measurable_const).compl
  have hφn : Measurable (fun z => -φ z) := hφ.neg
  rw [ae_iff, signedDecoderLaw, Measure.smul_apply, Measure.add_apply,
    Measure.map_apply hφ hS, Measure.map_apply hφn hS]
  have h1 : φ ⁻¹' {u | ¬ ‖u‖ ≤ 1} = ∅ := by
    ext z
    simp [hφ1 z]
  have h2 : (fun z => -φ z) ⁻¹' {u | ¬ ‖u‖ ≤ 1} = ∅ := by
    ext z
    simp [hφ1 z]
  rw [h1, h2]
  simp

private theorem signedDecoderLaw_good (ν : Measure Z) [IsProbabilityMeasure ν]
    (φ : Z → EuclideanSpace ℝ (Fin n)) (hφ : Measurable φ) (v : EuclideanSpace ℝ (Fin n))
    (a β : ℝ) (hβ : 0 ≤ β) (Bg : Set Z) (hBm : MeasurableSet Bg)
    (hBc : ν Bgᶜ ≤ ENNReal.ofReal β) (hsig : ∀ z ∈ Bg, a ≤ |⟪φ z, v⟫|) :
    1 - β ≤ (signedDecoderLaw ν φ).real {u | a ≤ |⟪u, v⟫|} := by
  have := signedDecoderLaw_isProbability ν φ hφ
  have hG : MeasurableSet {u : EuclideanSpace ℝ (Fin n) | a ≤ |⟪u, v⟫|} :=
    measurableSet_le measurable_const (continuous_abs.comp (continuous_inner_left' v)).measurable
  have hpre1 : Bg ⊆ φ ⁻¹' {u | a ≤ |⟪u, v⟫|} := fun z hz => hsig z hz
  have hpre2 : Bg ⊆ (fun z => -φ z) ⁻¹' {u | a ≤ |⟪u, v⟫|} := by
    intro z hz
    show a ≤ |⟪-φ z, v⟫|
    rw [inner_neg_left, abs_neg]
    exact hsig z hz
  have hφn : Measurable (fun z => -φ z) := hφ.neg
  have hνB : ENNReal.ofReal (1 - β) ≤ ν Bg := by
    calc ENNReal.ofReal (1 - β) = 1 - ENNReal.ofReal β := by
          rw [ENNReal.ofReal_sub _ hβ, ENNReal.ofReal_one]
      _ ≤ 1 - ν Bgᶜ := tsub_le_tsub_left hBc 1
      _ = ν Bg := by rw [← prob_compl_eq_one_sub hBm.compl, compl_compl]
  have hmass : ν Bg ≤ signedDecoderLaw ν φ {u | a ≤ |⟪u, v⟫|} := by
    rw [signedDecoderLaw, Measure.smul_apply, Measure.add_apply, Measure.map_apply hφ hG,
      Measure.map_apply hφn hG, smul_eq_mul]
    calc ν Bg = (2 : ℝ≥0∞)⁻¹ * (ν Bg + ν Bg) := by
          rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
            one_mul]
      _ ≤ _ := by gcongr
  rw [measureReal_def]
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp (hνB.trans hmass)

private theorem gaussianMixture_eq (ν : Measure Z) (φ : Z → EuclideanSpace ℝ (Fin n))
    (hφ : Measurable φ) (κ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    gaussianMixture ν κ φ y = 2 * smoothedDensity (signedDecoderLaw ν φ) κ y := by
  have hk : Measurable (fun u : EuclideanSpace ℝ (Fin n) =>
      ENNReal.ofReal (gaussianKernel κ y u)) := by
    apply ENNReal.measurable_ofReal.comp
    apply Continuous.measurable
    unfold gaussianKernel
    fun_prop
  have hφn : Measurable (fun z => -φ z) := hφ.neg
  have e1 : smoothedDensity (signedDecoderLaw ν φ) κ y = (2 : ℝ≥0∞)⁻¹ *
      ((∫⁻ z, ENNReal.ofReal (gaussianKernel κ y (φ z)) ∂ν) +
        ∫⁻ z, ENNReal.ofReal (gaussianKernel κ y (-φ z)) ∂ν) := by
    unfold smoothedDensity signedDecoderLaw
    rw [lintegral_smul_measure, lintegral_add_measure, lintegral_map hk hφ, lintegral_map hk hφn,
      smul_eq_mul]
  have e2 : gaussianMixture ν κ φ y =
      (∫⁻ z, ENNReal.ofReal (gaussianKernel κ y (φ z)) ∂ν) +
        ∫⁻ z, ENNReal.ofReal (gaussianKernel κ y (-φ z)) ∂ν := by
    have hm : Measurable (fun z => ENNReal.ofReal (gaussianKernel κ y (φ z))) := hk.comp hφ
    unfold gaussianMixture
    rw [← lintegral_add_left hm]
    apply lintegral_congr
    intro z
    exact ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le
  rw [e1, e2, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

private theorem measurable_referenceDensity (α κ : ℝ) :
    Measurable (referenceDensity (E := EuclideanSpace ℝ (Fin n)) α κ) := by
  apply Measurable.pow_const
  apply ENNReal.measurable_ofReal.comp
  apply Continuous.measurable
  unfold pairBaseline
  fun_prop

private theorem reference_normalizer_ne_zero (α κ R : ℝ) (hR : 0 < R) :
    densityNormalizer (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R))
      (referenceDensity α κ) ≠ 0 := by
  intro h
  rw [densityNormalizer, lintegral_eq_zero_iff (measurable_referenceDensity α κ)] at h
  have hpos : ∀ y : EuclideanSpace ℝ (Fin n), referenceDensity α κ y ≠ 0 := by
    intro y
    unfold referenceDensity pairBaseline
    exact (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity))
      ENNReal.ofReal_ne_top).ne'
  have hfalse : ∀ᵐ y ∂(volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)),
      False := by
    filter_upwards [h] with y hy
    exact hpos y hy
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at hfalse
  exact (Metric.measure_closedBall_pos volume (0 : EuclideanSpace ℝ (Fin n)) hR).ne' hfalse

private theorem reference_normalizer_ne_top (α κ R : ℝ) (hα : 0 ≤ α) (hκ : 0 ≤ κ) :
    densityNormalizer (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R))
      (referenceDensity α κ) ≠ ∞ := by
  have hle : ∀ y : EuclideanSpace ℝ (Fin n), referenceDensity α κ y ≤ ENNReal.ofReal 2 ^ α := by
    intro y
    unfold referenceDensity pairBaseline
    apply ENNReal.rpow_le_rpow _ hα
    apply ENNReal.ofReal_le_ofReal
    have : Real.exp (-κ * (‖y‖ ^ 2 + 1) / 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ κ * (‖y‖ ^ 2 + 1) := by positivity
      linarith
    linarith
  apply ne_top_of_le_ne_top (b := ∫⁻ _y, ENNReal.ofReal 2 ^ α ∂(volume.restrict
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)))
  · rw [lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hα ENNReal.ofReal_ne_top)
      measure_closedBall_lt_top.ne
  · exact lintegral_mono hle

/-- The full powered comparison law `p_G^{B_R}` of Lemma 8.18 (printed p.79): the `α`-th power
of the symmetric Gaussian mixture `∫ [φ_σ(y - φ(z)) + φ_σ(y + φ(z))] ν(dz)`, `φ_σ` the density of
`N(0, σ²I/n)`, restricted to the ball `B_R` and normalized. -/
def comparisonBallLaw (ν : Measure Z) [IsProbabilityMeasure ν]
    (φ : Z → EuclideanSpace ℝ (Fin n)) (hφ1 : ∀ z, ‖φ z‖ = 1) (α σ R : ℝ) (hα : 0 ≤ α)
    (hR : 0 < R) : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)) :=
  poweredGaussianLaw (volume.restrict (Metric.closedBall 0 R)) ν α ((n : ℝ) / σ ^ 2) R φ
    (Filter.Eventually.of_forall hφ1) hα (by positivity)
    (ae_restrict_of_forall_mem measurableSet_closedBall
      (fun y hy => by simpa using hy))
    (reference_normalizer_ne_zero α _ R hR)
    (reference_normalizer_ne_top α _ R hα (by positivity))

/-- Conditioning on `B_R`: every event of `p_G^{B_R}` has probability at most `(1 - e^{-n})⁻¹`
times its probability under the flattened smoothed law of the signed decoder on `ℝⁿ`. -/
theorem comparisonBallLaw_le (hn : 0 < n) (ν : Measure Z) [IsProbabilityMeasure ν]
    (φ : Z → EuclideanSpace ℝ (Fin n)) (hφ : Measurable φ) (hφ1 : ∀ z, ‖φ z‖ = 1)
    (α σ R : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hσ : 0 < σ) (hR : 0 < R) (hR4 : 4 ≤ R)
    (hRσ : 16 * σ ^ 2 ≤ α * R ^ 2) (A : Set (EuclideanSpace ℝ (Fin n))) (hA : MeasurableSet A) :
    (comparisonBallLaw ν φ hφ1 α σ R hα0.le hR : Measure _) A ≤
      (ENNReal.ofReal (1 - Real.exp (-n)))⁻¹ *
        flattenedSmoothedLaw (signedDecoderLaw ν φ) α σ A := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set κ : ℝ := (n : ℝ) / σ ^ 2 with hκdef
  have hκ : 0 < κ := by positivity
  set P := signedDecoderLaw ν φ with hPdef
  have := signedDecoderLaw_isProbability ν φ hφ
  have hPunit := signedDecoderLaw_unit ν φ hφ hφ1
  set B : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R with hB
  have hBm : MeasurableSet B := measurableSet_closedBall
  set f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun y => smoothedDensity P κ y ^ α with hf
  have hF : ∀ y, poweredMixtureDensity ν α κ φ y = (2 : ℝ≥0∞) ^ α * f y := by
    intro y
    rw [poweredMixtureDensity, gaussianMixture_eq ν φ hφ κ y,
      ENNReal.mul_rpow_of_nonneg _ _ hα0.le]
  have h2ne0 : (2 : ℝ≥0∞) ^ α ≠ 0 := (ENNReal.rpow_pos two_pos ENNReal.ofNat_ne_top).ne'
  have h2netop : (2 : ℝ≥0∞) ^ α ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hα0.le ENNReal.ofNat_ne_top
  set Zs := ∫⁻ y, f y with hZs
  set ZB := ∫⁻ y in B, f y with hZB
  set ZC := ∫⁻ y in Bᶜ, f y with hZC
  have hZs0 : Zs ≠ 0 := normalizer_ne_zero P κ α hκ hα0 hα1
  have hZstop : Zs ≠ ∞ := (normalizer_lt_top P hPunit κ α hκ hα0).ne
  -- the tail outside `B_R`
  have hcompl : Bᶜ = {y : EuclideanSpace ℝ (Fin n) | R < ‖y‖} := by
    ext y
    simp [hB, Metric.mem_closedBall, dist_zero_right, not_le]
  have htail := lemma4_2_norm_tail hn P hPunit α σ R hα0 hα1 hσ hR4 hRσ
  rw [← hcompl, flattenedSmoothedLaw_apply P α σ _ hBm.compl] at htail
  have hZC : ZC ≤ ENNReal.ofReal (Real.exp (-n)) * Zs := by
    have h1 : ZC = Zs * (Zs⁻¹ * ZC) := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel hZs0 hZstop, one_mul]
    rw [h1, mul_comm (ENNReal.ofReal _) Zs]
    gcongr
  have hsplit : ZB + ZC = Zs := lintegral_add_compl f hBm
  have hδ1 : Real.exp (-(n : ℝ)) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hZB : ENNReal.ofReal (1 - Real.exp (-n)) * Zs ≤ ZB := by
    have hfin : ENNReal.ofReal (Real.exp (-n)) * Zs ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZstop
    apply ENNReal.le_of_add_le_add_right hfin
    calc ENNReal.ofReal (1 - Real.exp (-n)) * Zs + ENNReal.ofReal (Real.exp (-n)) * Zs
        = Zs := by
          rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (Real.exp_pos _).le, sub_add_cancel,
            ENNReal.ofReal_one, one_mul]
      _ = ZB + ZC := hsplit.symm
      _ ≤ ZB + ENNReal.ofReal (Real.exp (-n)) * Zs := by gcongr
  have hc0 : ENNReal.ofReal (1 - Real.exp (-n)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    linarith
  -- the comparison law in terms of `f`
  rw [comparisonBallLaw, poweredGaussianLaw, normalizedDensity_apply _ _ _ _ A hA,
    flattenedSmoothedLaw_apply P α σ A hA]
  have hnorm : densityNormalizer (volume.restrict B) (poweredMixtureDensity ν α κ φ) =
      (2 : ℝ≥0∞) ^ α * ZB := by
    rw [densityNormalizer]
    simp_rw [hF]
    exact lintegral_const_mul' _ _ h2netop
  have hset : ∫⁻ y in A, poweredMixtureDensity ν α κ φ y ∂(volume.restrict B) ≤
      (2 : ℝ≥0∞) ^ α * ∫⁻ y in A, f y := by
    rw [Measure.restrict_restrict hA]
    simp_rw [hF]
    rw [lintegral_const_mul' _ _ h2netop]
    gcongr
    exact Set.inter_subset_left
  have hZBpos : ZB ≠ 0 := by
    intro h0
    rw [h0] at hZB
    exact (mul_ne_zero hc0 hZs0) (le_antisymm hZB zero_le)
  rw [hnorm, ENNReal.mul_inv (Or.inl h2ne0) (Or.inl h2netop)]
  calc ((2 : ℝ≥0∞) ^ α)⁻¹ * ZB⁻¹ *
        ∫⁻ y in A, poweredMixtureDensity ν α κ φ y ∂(volume.restrict B)
      ≤ ((2 : ℝ≥0∞) ^ α)⁻¹ * ZB⁻¹ * ((2 : ℝ≥0∞) ^ α * ∫⁻ y in A, f y) := by gcongr
    _ = ZB⁻¹ * ∫⁻ y in A, f y := by
        rw [mul_mul_mul_comm, ENNReal.inv_mul_cancel h2ne0 h2netop, one_mul]
    _ ≤ (ENNReal.ofReal (1 - Real.exp (-n)) * Zs)⁻¹ * ∫⁻ y in A, f y := by
        gcongr
    _ = (ENNReal.ofReal (1 - Real.exp (-n)))⁻¹ * (Zs⁻¹ * ∫⁻ y in A, f y) := by
        rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top), mul_assoc]

/-- The rounding kernel (8.34) at scale `M`: independent labels with
`Pr(x̂ᵢ = 1 | y) = (1 + clip(√n yᵢ/M))/2`. -/
def roundingKernel (M : ℝ) (y : EuclideanSpace ℝ (Fin n)) : Measure (Fin n → Bool) :=
  ballRoundingLaw M (fun i => Real.sqrt n * y i)

private theorem measurable_bernoulli_singleton {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (p : X → unitInterval) (hp : Continuous p)
    (c : Bool) : Measurable (fun x => bernoulliMeasure true false (p x) {c}) := by
  classical
  have h : ∀ x, bernoulliMeasure true false (p x) {c} =
      if true ∈ ({c} : Set Bool) then
        (if false ∈ ({c} : Set Bool) then 1 else (unitInterval.toNNReal (p x) : ℝ≥0∞))
      else if false ∈ ({c} : Set Bool) then
        (unitInterval.toNNReal (unitInterval.symm (p x)) : ℝ≥0∞) else 0 :=
    fun x => bernoulliMeasure_apply (p x) (measurableSet_singleton c)
  simp_rw [h]
  split_ifs
  · exact measurable_const
  · exact measurable_coe_nnreal_ennreal.comp
      (unitInterval.toNNReal_continuous.comp hp).measurable
  · exact measurable_coe_nnreal_ennreal.comp
      (unitInterval.toNNReal_continuous.comp (unitInterval.continuous_symm.comp hp)).measurable
  · exact measurable_const

/-- The rounding kernel is measurable in `y`, so drawing `y` and rounding is a genuine law. -/
theorem measurable_roundingKernel (M : ℝ) : Measurable (roundingKernel (n := n) M) := by
  classical
  apply Measure.measurable_of_measurable_coe
  intro s _
  have hs : ∀ y, roundingKernel M y s = ∑ ω ∈ s.toFinset, roundingKernel M y {ω} := by
    intro y
    rw [sum_measure_singleton, Set.coe_toFinset]
  simp_rw [hs]
  refine Finset.measurable_sum _ (fun ω _ => ?_)
  have hpi : ∀ y, roundingKernel M y {ω} = ∏ i, coordinateLaw
      (fun j => clip (Real.sqrt n * y j / M)) (fun _ => clip_mem_Icc _) i {ω i} := by
    intro y
    unfold roundingKernel ballRoundingLaw roundingLaw ballBiases
    exact Measure.pi_singleton _ ω
  simp_rw [hpi]
  refine Finset.measurable_prod _ (fun i _ => ?_)
  unfold coordinateLaw
  apply measurable_bernoulli_singleton
  unfold biasProbability clip
  apply Continuous.subtype_mk
  fun_prop

/-- Drawing `y ~ p` and rounding it with the kernel (8.34). -/
def roundedLaw (p : Measure (EuclideanSpace ℝ (Fin n))) (M : ℝ) : Measure (Fin n → Bool) :=
  p.bind (roundingKernel M)

/-- Events of the rounded law are averages of the kernel. -/
theorem roundedLaw_apply (p : Measure (EuclideanSpace ℝ (Fin n))) (M : ℝ)
    (S : Set (Fin n → Bool)) (hS : MeasurableSet S) :
    roundedLaw p M S = ∫⁻ y, roundingKernel M y S ∂p :=
  Measure.bind_apply hS (measurable_roundingKernel M).aemeasurable

/-- Rounding preserves event domination: if `p̄ ≤ K p` on events, the rounded laws satisfy the
same bound (used for term 2 of (A.62)). -/
theorem roundedLaw_le_of_dominated (p q : Measure (EuclideanSpace ℝ (Fin n))) (K : ℝ≥0∞)
    (hdom : ∀ A, MeasurableSet A → p A ≤ K * q A) (M : ℝ) (S : Set (Fin n → Bool))
    (hS : MeasurableSet S) : roundedLaw p M S ≤ K * roundedLaw q M S := by
  have hle : p ≤ K • q := by
    rw [Measure.le_iff]
    intro A hA
    rw [Measure.smul_apply, smul_eq_mul]
    exact hdom A hA
  rw [roundedLaw_apply p M S hS, roundedLaw_apply q M S hS, ← smul_eq_mul,
    ← lintegral_smul_measure]
  exact lintegral_mono' hle le_rfl

private theorem inner_planted (x : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ∑ i, (Real.sqrt n * y i) * x i = n * ⟪y, normalizedPlanted x⟫ := by
  have hin : ⟪y, normalizedPlanted x⟫ = ∑ i, y i * (x i / Real.sqrt n) := by
    simp [PiLp.inner_apply, normalizedPlanted, mul_comm]
  rw [hin, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    exact i.elim0
  have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hpos)).ne'
  calc Real.sqrt n * y i * x i = (Real.sqrt n * Real.sqrt n) * (y i * (x i / Real.sqrt n)) := by
        field_simp
    _ = n * (y i * (x i / Real.sqrt n)) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]

private theorem rounding_good_point (hn : 0 < n) (R tb M b : ℝ) (hR : 0 < R) (htb : 0 < tb)
    (htbb : tb ≤ Real.sqrt b) (hM : M = 16 * R ^ 2 / tb) (x : Fin n → ℝ)
    (hx : ∀ i, x i = 1 ∨ x i = -1) (y : EuclideanSpace ℝ (Fin n)) (hy : ‖y‖ ≤ R)
    (hsig : Real.sqrt b / 8 ≤ |⟪y, normalizedPlanted x⟫|) :
    roundingKernel M y {ω | |overlap x ω| < signalThreshold tb M} ≤
      ENNReal.ofReal (Real.exp (-(n : ℝ) * tb ^ 2 / (2048 * M ^ 2))) := by
  have hcard : (Fintype.card (Fin n) : ℝ) = n := by simp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnorm : ∑ i, (Real.sqrt n * y i) ^ 2 ≤ (Fintype.card (Fin n) : ℝ) * R ^ 2 := by
    have h1 : ∑ i, (Real.sqrt n * y i) ^ 2 = n * ‖y‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [h1, hcard]
    have := pow_le_pow_left₀ (norm_nonneg y) hy 2
    nlinarith
  have hcorr : (Fintype.card (Fin n) : ℝ) * tb / 8 ≤ |∑ i, (Real.sqrt n * y i) * x i| := by
    rw [inner_planted, abs_mul, abs_of_pos hn0, hcard]
    have := mul_le_mul_of_nonneg_left (htbb.trans (by linarith [hsig] : Real.sqrt b ≤
      8 * |⟪y, normalizedPlanted x⟫|)) hn0.le
    linarith
  have h := ball_rounding_failure R tb M (fun i => Real.sqrt n * y i) x
    (by simpa using hn) hR htb hM hx hnorm hcorr
  rw [hcard] at h
  rw [roundingKernel, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal h

private theorem exp_neg_nine_le (n : ℕ) (hn : 0 < n) : Real.exp (-9 * n) ≤ 1 / 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := Real.add_one_le_exp (9 * (n : ℝ))
  rw [show -9 * (n : ℝ) = -(9 * n) by ring, Real.exp_neg, inv_eq_one_div,
    div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  linarith

/-- The factor `A_σ` of Lemma 4.2 in the proof of Lemma 8.18 (`θ = α`, `β = e^{-9n}`) is at most
two for every `n ≥ 1`, once `4 max{1, σ/√α} ≤ R` and `2R/σ² ≤ 9/2`. -/
private theorem Asigma_paper_le_two (α σ R : ℝ) (n : ℕ) (hn : 0 < n) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hσ : 0 < σ) (hRthr : 4 * max 1 (σ / Real.sqrt α) ≤ R)
    (hscale : 2 * R / σ ^ 2 ≤ 9 / 2) :
    (1 + Real.exp (-9 * n) / (1 - Real.exp (-9 * n)) *
      Real.exp (8 * n / σ ^ 2 * max 1 (σ / Real.sqrt α))) ^ α ≤ 2 := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hσ2 : 0 < σ ^ 2 := by positivity
  set X := max 1 (σ / Real.sqrt α) with hX
  have hE := exp_neg_nine_le n hn
  have hE0 := Real.exp_pos (-9 * (n : ℝ))
  have hexp : Real.exp (8 * n / σ ^ 2 * X) ≤ Real.exp (9 * n / 2) := by
    apply Real.exp_le_exp.mpr
    have h1 : 8 * X / σ ^ 2 ≤ 9 / 2 := by
      have : 8 * X / σ ^ 2 ≤ 2 * R / σ ^ 2 := by
        apply div_le_div_of_nonneg_right _ hσ2.le
        linarith
      linarith
    have h2 : 8 * n / σ ^ 2 * X = n * (8 * X / σ ^ 2) := by ring
    rw [h2]
    nlinarith
  have hratio : Real.exp (-9 * n) / (1 - Real.exp (-9 * n)) ≤ 2 * Real.exp (-9 * n) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hhalf : Real.exp (-9 * n) * Real.exp (9 * n / 2) ≤ 1 / 2 := by
    rw [← Real.exp_add]
    have h := Real.add_one_le_exp (9 * (n : ℝ) / 2)
    rw [show -9 * (n : ℝ) + 9 * n / 2 = -(9 * n / 2) by ring, Real.exp_neg, inv_eq_one_div,
      div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hB0 : 0 ≤ Real.exp (-9 * n) / (1 - Real.exp (-9 * n)) * Real.exp (8 * n / σ ^ 2 * X) :=
    mul_nonneg (div_nonneg hE0.le (by linarith)) (Real.exp_pos _).le
  have hB1 : Real.exp (-9 * n) / (1 - Real.exp (-9 * n)) * Real.exp (8 * n / σ ^ 2 * X) ≤ 1 := by
    calc _ ≤ (2 * Real.exp (-9 * n)) * Real.exp (9 * n / 2) :=
          mul_le_mul hratio hexp (Real.exp_pos _).le (by positivity)
      _ ≤ 1 := by linarith
  calc (1 + Real.exp (-9 * n) / (1 - Real.exp (-9 * n)) * Real.exp (8 * n / σ ^ 2 * X)) ^ α
      ≤ (2 : ℝ) ^ α := Real.rpow_le_rpow (by linarith) (by linarith) hα0.le
    _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
    _ = 2 := Real.rpow_one 2

/-- **Lemma 8.18** (utility of the full powered distribution, printed p.79): if the randomly signed
unit decoder has absolute correlation at least `√b/4` with `v* = x*/√n` except on a latent set of
mass `e^{-9n}`, then rounding a draw from `p_G^{B_R}` with the kernel (8.34) at scale
`M = 16R²/t_b` gives overlap below `a* = t_b/(32M)` with probability at most
`(e^{-n} + 4e^{-αnb/(128σ²)})/(1 - e^{-n}) + e^{-n t_b²/(2048M²)}`. -/
theorem lemma8_18 (hn : 0 < n) (ν : Measure Z) [IsProbabilityMeasure ν]
    (φ : Z → EuclideanSpace ℝ (Fin n)) (hφ : Measurable φ) (hφ1 : ∀ z, ‖φ z‖ = 1)
    (x : Fin n → ℝ) (hx : ∀ i, x i = 1 ∨ x i = -1) (b : ℝ) (hb : 0 < b)
    (Bg : Set Z) (hBm : MeasurableSet Bg) (hBc : ν Bgᶜ ≤ ENNReal.ofReal (Real.exp (-9 * n)))
    (hsig : ∀ z ∈ Bg, Real.sqrt b / 4 ≤ |⟪φ z, normalizedPlanted x⟫|)
    (α σ R tb M : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hσ : 0 < σ) (hR : 0 < R)
    (hRthr : 4 * max 1 (σ / Real.sqrt α) ≤ R) (hscale : 2 * R / σ ^ 2 ≤ 9 / 2)
    (htb : 0 < tb) (htbb : tb ≤ Real.sqrt b) (hM : M = 16 * R ^ 2 / tb) :
    (roundedLaw (comparisonBallLaw ν φ hφ1 α σ R hα0.le hR : Measure _) M).real
        {ω | |overlap x ω| < signalThreshold tb M} ≤
      (Real.exp (-n) + 4 * Real.exp (-(α * n * b) / (128 * σ ^ 2))) / (1 - Real.exp (-n)) +
        Real.exp (-(n : ℝ) * tb ^ 2 / (2048 * M ^ 2)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set P := signedDecoderLaw ν φ with hPdef
  have := signedDecoderLaw_isProbability ν φ hφ
  have hPunit := signedDecoderLaw_unit ν φ hφ hφ1
  have hflat := flattenedSmoothedLaw_isProbability hn P hPunit α σ hα0 hα1 hσ
  set vstar := normalizedPlanted x with hvstar
  have hv1 : ‖vstar‖ = 1 := KS1694Recovery.normalizedPlanted_norm hn x hx
  set X := max 1 (σ / Real.sqrt α) with hX
  have hX1 : 1 ≤ X := le_max_left _ _
  have hR4 : 4 ≤ R := by linarith
  have hRσ : 16 * σ ^ 2 ≤ α * R ^ 2 := by
    have hs : σ / Real.sqrt α ≤ X := le_max_right _ _
    have hs0 : 0 ≤ σ / Real.sqrt α := by positivity
    have hsq : (σ / Real.sqrt α) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hs0 hs 2
    rw [div_pow, Real.sq_sqrt hα0.le, div_le_iff₀ hα0] at hsq
    have hXR : X ^ 2 ≤ (R / 4) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  -- Lemma 4.2 with `θ = α`, `a = √b/4`, `β = e^{-9n}`
  set a := Real.sqrt b / 4 with ha
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have ha0 : 0 < a := by positivity
  set β := Real.exp (-9 * n) with hβ
  have hβ0 : 0 ≤ β := (Real.exp_pos _).le
  have hβ1 : β < 1 := by
    rw [hβ, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hgood := signedDecoderLaw_good ν φ hφ vstar a β hβ0 Bg hBm hBc hsig
  have h42 := lemma4_2 hn P hPunit vstar hv1 a β α σ ha0 hβ0 hβ1 hα0 hα1 hσ hgood
  have hA := Asigma_paper_le_two α σ R n hn hα0 hα1 hσ hRthr hscale
  set Ev : Set (EuclideanSpace ℝ (Fin n)) := {y | 4 * X < ‖y‖ ∨ |⟪y, vstar⟫| < a / 2}
    with hEvdef
  set F : ℝ := Real.exp (-n) + 4 * Real.exp (-(α * n * b) / (128 * σ ^ 2)) with hF
  have hEv : (flattenedSmoothedLaw P α σ).real Ev ≤ F := by
    refine h42.trans ?_
    have hK : -(α * n * a ^ 2) / (8 * σ ^ 2) = -(α * n * b) / (128 * σ ^ 2) := by
      rw [ha, div_pow, Real.sq_sqrt hb.le]
      field_simp
      ring
    rw [hK]
    have := mul_le_mul_of_nonneg_right hA (Real.exp_pos (-(α * n * b) / (128 * σ ^ 2))).le
    rw [hF]
    nlinarith
  -- the bad set of output points
  set badSet : Set (EuclideanSpace ℝ (Fin n)) :=
    {y | R < ‖y‖ ∨ |⟪y, vstar⟫| < Real.sqrt b / 8} with hbaddef
  have hbadm : MeasurableSet badSet :=
    (measurableSet_lt measurable_const measurable_norm).union
      (measurableSet_lt (continuous_abs.comp (continuous_inner_left' vstar)).measurable
        measurable_const)
  have hbadEv : badSet ⊆ Ev := by
    intro y hy
    rcases hy with h | h
    · exact Or.inl (by linarith)
    · refine Or.inr ?_
      rw [ha]
      linarith
  have hδ1 : Real.exp (-(n : ℝ)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hc : 0 < 1 - Real.exp (-(n : ℝ)) := by linarith
  set p : Measure (EuclideanSpace ℝ (Fin n)) :=
    ((comparisonBallLaw ν φ hφ1 α σ R hα0.le hR :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) : Measure (EuclideanSpace ℝ (Fin n)))
    with hpdef
  have hFlatEv : flattenedSmoothedLaw P α σ Ev ≤ ENNReal.ofReal F := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hEv
  have hpbad : p badSet ≤ ENNReal.ofReal ((1 - Real.exp (-(n : ℝ)))⁻¹ * F) := by
    calc p badSet ≤ (ENNReal.ofReal (1 - Real.exp (-n)))⁻¹ *
          flattenedSmoothedLaw P α σ badSet :=
          comparisonBallLaw_le hn ν φ hφ hφ1 α σ R hα0 hα1 hσ hR hR4 hRσ badSet hbadm
      _ ≤ (ENNReal.ofReal (1 - Real.exp (-n)))⁻¹ * ENNReal.ofReal F := by
          gcongr
          exact (measure_mono hbadEv).trans hFlatEv
      _ = _ := by
          rw [← ENNReal.ofReal_inv_of_pos hc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
  -- rounding
  set S : Set (Fin n → Bool) := {ω | |overlap x ω| < signalThreshold tb M} with hSdef
  have hSm : MeasurableSet S := (Set.toFinite S).measurableSet
  set eR : ℝ := Real.exp (-(n : ℝ) * tb ^ 2 / (2048 * M ^ 2)) with heR
  have hpt : ∀ y, roundingKernel M y S ≤ badSet.indicator 1 y + ENNReal.ofReal eR := by
    intro y
    by_cases hy : y ∈ badSet
    · rw [Set.indicator_of_mem hy, Pi.one_apply]
      have : IsProbabilityMeasure (roundingKernel M y) := by
        unfold roundingKernel
        infer_instance
      exact prob_le_one.trans le_self_add
    · rw [Set.indicator_of_notMem hy, zero_add]
      simp only [hbaddef, Set.mem_ofPred_eq, not_or, not_lt] at hy
      exact rounding_good_point hn R tb M b hR htb htbb hM x hx y hy.1 hy.2
  have hround : roundedLaw p M S ≤ ENNReal.ofReal ((1 - Real.exp (-(n : ℝ)))⁻¹ * F + eR) := by
    rw [roundedLaw_apply p M S hSm]
    calc ∫⁻ y, roundingKernel M y S ∂p
        ≤ ∫⁻ y, (badSet.indicator 1 y + ENNReal.ofReal eR) ∂p := lintegral_mono hpt
      _ = p badSet + ENNReal.ofReal eR := by
          rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hbadm,
            lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal ((1 - Real.exp (-(n : ℝ)))⁻¹ * F) + ENNReal.ofReal eR := by gcongr
      _ = _ := (ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le).symm
  rw [measureReal_def]
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hround).trans_eq ?_
  rw [div_eq_inv_mul]

/-- Lemma 8.18 in the form `C_u e^{-c_u n}`, with `C_u = 11` and
`c_u = min{1, αb/(128σ²), t_b²/(2048M²)}`. -/
theorem lemma8_18_exponential (hn : 0 < n) (ν : Measure Z) [IsProbabilityMeasure ν]
    (φ : Z → EuclideanSpace ℝ (Fin n)) (hφ : Measurable φ) (hφ1 : ∀ z, ‖φ z‖ = 1)
    (x : Fin n → ℝ) (hx : ∀ i, x i = 1 ∨ x i = -1) (b : ℝ) (hb : 0 < b)
    (Bg : Set Z) (hBm : MeasurableSet Bg) (hBc : ν Bgᶜ ≤ ENNReal.ofReal (Real.exp (-9 * n)))
    (hsig : ∀ z ∈ Bg, Real.sqrt b / 4 ≤ |⟪φ z, normalizedPlanted x⟫|)
    (α σ R tb M : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hσ : 0 < σ) (hR : 0 < R)
    (hRthr : 4 * max 1 (σ / Real.sqrt α) ≤ R) (hscale : 2 * R / σ ^ 2 ≤ 9 / 2)
    (htb : 0 < tb) (htbb : tb ≤ Real.sqrt b) (hM : M = 16 * R ^ 2 / tb) :
    (roundedLaw (comparisonBallLaw ν φ hφ1 α σ R hα0.le hR : Measure _) M).real
        {ω | |overlap x ω| < signalThreshold tb M} ≤
      11 * Real.exp (-(min 1 (min (α * b / (128 * σ ^ 2)) (tb ^ 2 / (2048 * M ^ 2)))) * n) := by
  have h := lemma8_18 hn ν φ hφ hφ1 x hx b hb Bg hBm hBc hsig α σ R tb M hα0 hα1 hσ hR hRthr
    hscale htb htbb hM
  refine h.trans ?_
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set cu := min 1 (min (α * b / (128 * σ ^ 2)) (tb ^ 2 / (2048 * M ^ 2))) with hcu
  have hc1 : cu ≤ 1 := min_le_left _ _
  have hc2 : cu ≤ α * b / (128 * σ ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : cu ≤ tb ^ 2 / (2048 * M ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
  set E := Real.exp (-cu * n) with hE
  have he1 : Real.exp (-(n : ℝ)) ≤ E := Real.exp_le_exp.mpr (by nlinarith)
  have he2 : Real.exp (-(α * n * b) / (128 * σ ^ 2)) ≤ E := by
    apply Real.exp_le_exp.mpr
    have : -(α * n * b) / (128 * σ ^ 2) = -(α * b / (128 * σ ^ 2)) * n := by ring
    rw [this]
    nlinarith
  have he3 : Real.exp (-(n : ℝ) * tb ^ 2 / (2048 * M ^ 2)) ≤ E := by
    apply Real.exp_le_exp.mpr
    have : -(n : ℝ) * tb ^ 2 / (2048 * M ^ 2) = -(tb ^ 2 / (2048 * M ^ 2)) * n := by ring
    rw [this]
    nlinarith
  have hδ : Real.exp (-(n : ℝ)) ≤ 1 / 2 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 := Real.add_one_le_exp (n : ℝ)
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hnum0 : 0 ≤ Real.exp (-(n : ℝ)) + 4 * Real.exp (-(α * n * b) / (128 * σ ^ 2)) := by
    positivity
  have hdiv : (Real.exp (-(n : ℝ)) + 4 * Real.exp (-(α * n * b) / (128 * σ ^ 2))) /
      (1 - Real.exp (-(n : ℝ))) ≤
      2 * (Real.exp (-(n : ℝ)) + 4 * Real.exp (-(α * n * b) / (128 * σ ^ 2))) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- Drawing from a probability law and rounding gives a probability law on labels. -/
theorem roundedLaw_isProbability (p : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure p]
    (M : ℝ) : IsProbabilityMeasure (roundedLaw p M) := by
  constructor
  rw [roundedLaw_apply p M _ MeasurableSet.univ]
  have h : ∀ y : EuclideanSpace ℝ (Fin n), roundingKernel (n := n) M y Set.univ = 1 := by
    intro y
    have : IsProbabilityMeasure (roundingKernel M y) := by
      unfold roundingKernel
      infer_instance
    exact measure_univ
  simp_rw [h]
  rw [lintegral_const, measure_univ, mul_one]

end Lemma8_18

section UtilityCount

open KS1694Rounding KS1694BallRounding PurePrivacy1694.KSParams

variable {n : ℕ} {Z : Type*} [MeasurableSpace Z]
variable {d γ ε : ℝ} {K L η : ℚ} {RIPConst : ℚ → ℕ → Prop}

/-- The rate `c_u = min{1, αb/(128σ²), t_b²/(2048M²)}` of Lemma 8.18 for the public parameters. -/
def utilityRate (prm : KSPublicParams d γ ε K L η RIPConst) : ℝ :=
  min 1 (min ((prm.α : ℝ) * prm.b / (128 * (prm.σ : ℝ) ^ 2))
    ((prm.tb : ℝ) ^ 2 / (2048 * (prm.M : ℝ) ^ 2)))

/-- The utility rate of Lemma 8.18 is positive. -/
theorem utilityRate_pos (prm : KSPublicParams d γ ε K L η RIPConst) : 0 < utilityRate prm := by
  unfold utilityRate
  have hα : (0 : ℝ) < prm.α := by exact_mod_cast prm.α_pos
  have hb : (0 : ℝ) < prm.b := by exact_mod_cast prm.b_pos
  have hσ : (0 : ℝ) < prm.σ := by
    have := prm.one_le_σ
    exact_mod_cast (by omega : 0 < prm.σ)
  have htb : (0 : ℝ) < prm.tb := by exact_mod_cast prm.tb_pos
  have hM : (0 : ℝ) < prm.M := by exact_mod_cast prm.M_pos
  exact lt_min one_pos (lt_min (by positivity) (by positivity))

/-- The public flattening power is nonnegative. -/
theorem params_α_nonneg (prm : KSPublicParams d γ ε K L η RIPConst) : (0 : ℝ) ≤ prm.α := by
  exact_mod_cast prm.α_pos.le

/-- The public output radius is positive. -/
theorem params_R_pos (prm : KSPublicParams d γ ε K L η RIPConst) : (0 : ℝ) < prm.R := by
  have := prm.four_le_R
  exact_mod_cast (by omega : 0 < prm.R)

/-- **Lemma 8.18 with the public parameters of (A.16)–(A.21)**: overlap below `a_*` with
probability at most `11 e^{-c_u n}`. -/
theorem lemma8_18_params (prm : KSPublicParams d γ ε K L η RIPConst) (hn : 0 < n)
    (ν : Measure Z) [IsProbabilityMeasure ν] (φ : Z → EuclideanSpace ℝ (Fin n))
    (hφ : Measurable φ) (hφ1 : ∀ z, ‖φ z‖ = 1) (x : Fin n → ℝ) (hx : ∀ i, x i = 1 ∨ x i = -1)
    (Bg : Set Z) (hBm : MeasurableSet Bg) (hBc : ν Bgᶜ ≤ ENNReal.ofReal (Real.exp (-9 * n)))
    (hsig : ∀ z ∈ Bg, Real.sqrt (prm.b : ℝ) / 4 ≤ |⟪φ z, normalizedPlanted x⟫|) :
    (roundedLaw (comparisonBallLaw ν φ hφ1 prm.α prm.σ prm.R (params_α_nonneg prm)
        (params_R_pos prm) : Measure _) prm.M).real {ω | |overlap x ω| < prm.aStar} ≤
      11 * Real.exp (-utilityRate prm * n) := by
  have hα0 : (0 : ℝ) < prm.α := by exact_mod_cast prm.α_pos
  have hα1 : (prm.α : ℝ) ≤ 1 := by
    have h := (Rat.cast_le (K := ℝ)).mpr prm.α_le_half
    push_cast at h
    linarith
  have hσ : (0 : ℝ) < prm.σ := by
    have := prm.one_le_σ
    exact_mod_cast (by omega : 0 < prm.σ)
  have hb : (0 : ℝ) < prm.b := by exact_mod_cast prm.b_pos
  have htb : (0 : ℝ) < prm.tb := by exact_mod_cast prm.tb_pos
  have hscale : 2 * (prm.R : ℝ) / (prm.σ : ℝ) ^ 2 ≤ 9 / 2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr prm.scale_one
    push_cast at h
    exact h
  have hM : (prm.M : ℝ) = 16 * (prm.R : ℝ) ^ 2 / prm.tb := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) prm.M_eq
    push_cast at h
    exact h
  have haStar : ((prm.aStar : ℚ) : ℝ) = signalThreshold prm.tb prm.M := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) prm.aStar_eq
    push_cast at h
    rw [h, signalThreshold]
  rw [haStar]
  exact lemma8_18_exponential hn ν φ hφ hφ1 x hx prm.b hb Bg hBm hBc hsig prm.α prm.σ prm.R
    prm.tb prm.M hα0 hα1 hσ (params_R_pos prm) prm.norm_threshold hscale htb prm.tb_le_sqrt_b hM

/-- Term 2 of (A.62): if the comparison law `p̄_{G,T}` is dominated on events by
`e^ξ 2^{1-α} (1+θ_n)^α p_G^{B_R}` (the cached-density comparison (A.42) with Lemmas 8.16 and
8.17), then its rounded failure probability is at most `2e^{2ξ} · 11 e^{-c_u n}` for `n ≥ n₀`. -/
theorem a62_term2 (prm : KSPublicParams d γ ε K L η RIPConst) (hn : prm.n0 ≤ n)
    (ν : Measure Z) [IsProbabilityMeasure ν] (φ : Z → EuclideanSpace ℝ (Fin n))
    (hφ : Measurable φ) (hφ1 : ∀ z, ‖φ z‖ = 1) (x : Fin n → ℝ) (hx : ∀ i, x i = 1 ∨ x i = -1)
    (Bg : Set Z) (hBm : MeasurableSet Bg) (hBc : ν Bgᶜ ≤ ENNReal.ofReal (Real.exp (-9 * n)))
    (hsig : ∀ z ∈ Bg, Real.sqrt (prm.b : ℝ) / 4 ≤ |⟪φ z, normalizedPlanted x⟫|)
    (pbar : Measure (EuclideanSpace ℝ (Fin n)))
    (henv : ∀ A, MeasurableSet A → pbar A ≤
      ENNReal.ofReal (Real.exp prm.ξ * (2 : ℝ) ^ (1 - (prm.α : ℝ)) * (1 + theta n) ^ (prm.α : ℝ)) *
        (comparisonBallLaw ν φ hφ1 prm.α prm.σ prm.R (params_α_nonneg prm)
          (params_R_pos prm) : Measure _) A) :
    (roundedLaw pbar prm.M).real {ω | |overlap x ω| < prm.aStar} ≤
      2 * Real.exp (2 * prm.ξ) * (11 * Real.exp (-utilityRate prm * n)) := by
  have hn0 : 0 < n := lt_of_lt_of_le (by have := prm.four_le_n0; omega) hn
  set p : Measure (EuclideanSpace ℝ (Fin n)) :=
    ((comparisonBallLaw ν φ hφ1 prm.α prm.σ prm.R (params_α_nonneg prm) (params_R_pos prm) :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) : Measure (EuclideanSpace ℝ (Fin n)))
    with hpdef
  set S : Set (Fin n → Bool) := {ω | |overlap x ω| < prm.aStar} with hS
  have hSm : MeasurableSet S := (Set.toFinite S).measurableSet
  set c : ℝ := Real.exp prm.ξ * (2 : ℝ) ^ (1 - (prm.α : ℝ)) * (1 + theta n) ^ (prm.α : ℝ) with hc
  have hc0 : 0 ≤ c := by
    have : 0 ≤ theta n := by unfold theta; positivity
    positivity
  have hdom := roundedLaw_le_of_dominated pbar p (ENNReal.ofReal c) henv prm.M S hSm
  have := roundedLaw_isProbability p prm.M
  have h18 := lemma8_18_params prm hn0 ν φ hφ hφ1 x hx Bg hBm hBc hsig
  have hreal : (roundedLaw pbar prm.M).real S ≤ c * (roundedLaw p prm.M).real S := by
    rw [measureReal_def, measureReal_def]
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      hdom
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0] at h
  have henvel := prm.utility_envelope n hn
  calc (roundedLaw pbar prm.M).real S ≤ c * (roundedLaw p prm.M).real S := hreal
    _ ≤ c * (11 * Real.exp (-utilityRate prm * n)) := mul_le_mul_of_nonneg_left h18 hc0
    _ ≤ _ := mul_le_mul_of_nonneg_right henvel (by positivity)

/-- Term 3 of (A.62), from (A.51)–(A.52): with `τ = e^{-10n}` and the exact repair weight
`λ_n = 2ⁿa_n/(e^{ε_p} - 1 + 2ⁿa_n)`, `a_n = (1 + e^{ε_a})τ`, the inner repair loss satisfies
`λ_n + (1-λ_n)τ ≤ C_ε̄ e^{-(10 - log 2)n}` with `C_ε̄ = 1 + (1 + e^{ε_a})/(e^{ε_p} - 1)`. -/
theorem a62_inner_loss (n : ℕ) (εa εp : ℝ) (hεp : 0 < εp) :
    KS.FiniteRepair.repairWeight (2 ^ n) εa εp (Real.exp (-10 * n)) +
        (1 - KS.FiniteRepair.repairWeight (2 ^ n) εa εp (Real.exp (-10 * n))) *
          Real.exp (-10 * n) ≤
      (1 + (1 + Real.exp εa) / (Real.exp εp - 1)) * Real.exp (-(10 - Real.log 2) * n) := by
  set τ := Real.exp (-10 * (n : ℝ)) with hτ
  set lam := KS.FiniteRepair.repairWeight (2 ^ n) εa εp τ with hlam
  obtain ⟨hl0, hl1⟩ := KS.FiniteRepair.repairWeight_mem (2 ^ n) εa εp τ hεp
    (Real.exp_pos _).le
  have he : 0 < Real.exp εp - 1 := by
    have h := Real.exp_lt_exp.mpr hεp
    simp only [Real.exp_zero] at h
    linarith
  set E := Real.exp (-(10 - Real.log 2) * n) with hE
  have hNτ : ((2 ^ n : ℕ) : ℝ) * τ = E := by
    rw [hτ, hE, Nat.cast_pow, Nat.cast_ofNat, ← Real.exp_log (by norm_num : (0 : ℝ) < 2),
      ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hτE : τ ≤ E := by
    rw [hτ, hE]
    apply Real.exp_le_exp.mpr
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hlamle : lam ≤ (1 + Real.exp εa) / (Real.exp εp - 1) * E := by
    rw [hlam, KS.FiniteRepair.repairWeight, ← hNτ]
    have hnum : 0 ≤ ((2 ^ n : ℕ) : ℝ) * (1 + Real.exp εa) * τ := by positivity
    calc ((2 ^ n : ℕ) : ℝ) * (1 + Real.exp εa) * τ /
          (Real.exp εp - 1 + ((2 ^ n : ℕ) : ℝ) * (1 + Real.exp εa) * τ)
        ≤ ((2 ^ n : ℕ) : ℝ) * (1 + Real.exp εa) * τ / (Real.exp εp - 1) :=
          div_le_div_of_nonneg_left hnum he (by linarith)
      _ = _ := by ring
  have h2 : (1 - lam) * τ ≤ E := by
    have : (1 - lam) * τ ≤ τ := by
      have hτ0 : 0 ≤ τ := (Real.exp_pos _).le
      nlinarith
    linarith
  calc lam + (1 - lam) * τ ≤ (1 + Real.exp εa) / (Real.exp εp - 1) * E + E := add_le_add hlamle h2
    _ = _ := by ring

/-- The outer domination constant `R_{2,n} = (1-λ_n)K_n + λ_n + (1-λ_n)τ_n^in 2ⁿ` of (A.55), with
`K_n = 4e^{b_σ n + 2ξ}` and `τ_n^in = e^{-10n}`. -/
def outerConstant (prm : KSPublicParams d γ ε K L η RIPConst) (n : ℕ) (lam : ℝ) : ℝ :=
  (1 - lam) * (4 * Real.exp (prm.bσ * n + 2 * prm.ξ)) +
    (lam + (1 - lam) * Real.exp (-10 * n) * 2 ^ n)

/-- (A.56): `1 ≤ R_{2,n} ≤ 5e^{b_σ n + 2ξ}` for every repair weight `λ_n ∈ [0, 1]`. -/
theorem outerConstant_bounds (prm : KSPublicParams d γ ε K L η RIPConst) (n : ℕ) (lam : ℝ)
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    1 ≤ outerConstant prm n lam ∧
      outerConstant prm n lam ≤ 5 * Real.exp (prm.bσ * n + 2 * prm.ξ) := by
  have hbσ : (0 : ℝ) ≤ prm.bσ := by exact_mod_cast prm.bσ_nonneg
  have hξ : (0 : ℝ) ≤ prm.ξ := by exact_mod_cast prm.ξ_pos.le
  have hK1 : 1 ≤ Real.exp (prm.bσ * n + 2 * prm.ξ) :=
    Real.one_le_exp (by positivity)
  have hτ : 0 ≤ Real.exp (-10 * (n : ℝ)) * 2 ^ n := by positivity
  have henv := prm.outer_envelope n
  unfold outerConstant
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr h1) hτ]
  · nlinarith [mul_nonneg h0 hτ, mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 4 * Real.exp
      (prm.bσ * n + 2 * prm.ξ) - 1)]

/-- Term 4 of (A.62): with depth `d̃ ≥ hn/(8Δ)` (Lemma A.25 on the useful event), the extension
mixture (A.57) loses at most `R_{2,n} e^{-s d̃} ≤ 5e^{2ξ} e^{-3shn/(32Δ)}`. -/
theorem a62_extension_loss (prm : KSPublicParams d γ ε K L η RIPConst) (n : ℕ) (lam : ℝ)
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (dtil : ℝ) (hdepth : (prm.h : ℝ) * n / (8 * prm.Δ) ≤ dtil) :
    1 - PurePrivacy1694Utility.mixingWeight (outerConstant prm n lam) prm.s dtil ≤
      5 * Real.exp (2 * prm.ξ) * Real.exp (-(3 * prm.s * prm.h / (32 * prm.Δ)) * n) := by
  obtain ⟨hR1, hR5⟩ := outerConstant_bounds prm n lam h0 h1
  have hs : (0 : ℝ) < prm.s := by exact_mod_cast prm.s_pos
  have hΔ : (0 : ℝ) < prm.Δ := by exact_mod_cast prm.Δ_pos
  have hrate : (3 * prm.s * prm.h / (32 * prm.Δ) : ℝ) ≤ prm.s * prm.h / (8 * prm.Δ) - prm.bσ := by
    have h := (Rat.cast_le (K := ℝ)).mpr prm.extension_rate
    push_cast at h
    exact h
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc 1 - PurePrivacy1694Utility.mixingWeight (outerConstant prm n lam) prm.s dtil
      ≤ outerConstant prm n lam * Real.exp (-(prm.s * dtil)) :=
        PurePrivacy1694Utility.one_sub_mixingWeight_le_exp hR1
    _ ≤ 5 * Real.exp (prm.bσ * n + 2 * prm.ξ) * Real.exp (-(prm.s * (prm.h * n / (8 * prm.Δ)))) := by
        apply mul_le_mul hR5 (Real.exp_le_exp.mpr _) (Real.exp_pos _).le (by positivity)
        have := mul_le_mul_of_nonneg_left hdepth hs.le
        linarith
    _ = 5 * Real.exp (2 * prm.ξ) *
          Real.exp (-((prm.s * prm.h / (8 * prm.Δ) - prm.bσ) * n)) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2
        field_simp
        ring
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_right hrate hn0
        linarith

/-- **The utility count (A.62)** of the proof of Proposition A.23 (printed p.251): if a graph
outside the useful event has probability at most `C_g e^{-c_g n}` and, on useful graphs, the stage
failure probabilities satisfy the paper's mixture identities, the simulation bound of Lemma A.35,
the depth bound of Lemma A.25, the inner TV bound (A.52) and term 2, then for all large `n` the
final failure probability is at most `e^{-c₁ n}`, with `c₁` depending only on the parameters. -/
theorem a62_utility_count (prm : KSPublicParams d γ ε K L η RIPConst) (Cg cg : ℝ)
    (hCg : 0 ≤ Cg) (hcg : 0 < cg) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ n₁ : ℕ, prm.n0 ≤ n₁ ∧ ∀ n : ℕ, n₁ ≤ n →
      ∀ (fail pBad fQ uQ fFin f0 f'' uRef f' fBar lam dtil : ℝ),
        -- (A.62) term 1: the useful-graph event (A.29) of Lemma A.25
        pBad ≤ Cg * Real.exp (-cg * n) →
        fail ≤ pBad + fQ →
        -- (A.60): `Q_G = (1 - λ_fin) P_fin + λ_fin U`
        0 ≤ fFin → 0 ≤ uQ → uQ ≤ 1 →
        fQ = (1 - KS.repairWeight n prm.q0) * fFin + KS.repairWeight n prm.q0 * uQ →
        -- Lemma A.35: `‖P_fin − P^0‖_TV ≤ 2^{-30n}`
        fFin ≤ f0 + KS.simulationTolerance n →
        -- (A.58): canonicalization preserves absolute overlap
        f0 ≤ f'' →
        -- (A.57): `P'' = (1 - v_n(d̃)) U_{2,n} + v_n(d̃) P'`, with `R_{2,n}` from (A.55)
        0 ≤ lam → lam ≤ 1 → 0 ≤ uRef → uRef ≤ 1 → 0 ≤ f' →
        f'' = (1 - PurePrivacy1694Utility.mixingWeight (outerConstant prm n lam) prm.s dtil) *
            uRef + PurePrivacy1694Utility.mixingWeight (outerConstant prm n lam) prm.s dtil * f' →
        -- Lemma A.25 (A.28) on the useful event: `d̃(G) ≥ hn/(8Δ)`
        (prm.h : ℝ) * n / (8 * prm.Δ) ≤ dtil →
        -- (A.51)–(A.52): the inner repair weight and `‖P' − P̄‖_TV ≤ λ_n + (1-λ_n)τ_n^in`
        lam = KS.FiniteRepair.repairWeight (2 ^ n) prm.εa prm.εp (Real.exp (-10 * n)) →
        f' ≤ fBar + (lam + (1 - lam) * Real.exp (-10 * n)) →
        -- term 2 (`a62_term2`)
        fBar ≤ 2 * Real.exp (2 * prm.ξ) * (11 * Real.exp (-utilityRate prm * n)) →
        fail ≤ Real.exp (-c₁ * n) := by
  have hs : (0 : ℝ) < prm.s := by exact_mod_cast prm.s_pos
  have hh : (0 : ℝ) < prm.h := by exact_mod_cast prm.h_pos
  have hΔ : (0 : ℝ) < prm.Δ := by exact_mod_cast prm.Δ_pos
  have hεp : (0 : ℝ) < prm.εp := by
    have := prm.εa_pos
    have := prm.εa_le_εp
    exact_mod_cast (by linarith : (0 : ℚ) < prm.εp)
  set Cε : ℝ := 1 + (1 + Real.exp prm.εa) / (Real.exp prm.εp - 1) with hCε
  have he : 0 < Real.exp (prm.εp : ℝ) - 1 := by
    have h := Real.exp_lt_exp.mpr hεp
    simp only [Real.exp_zero] at h
    linarith
  have hCε0 : 0 ≤ Cε := by positivity
  obtain ⟨c, hc, N, hN⟩ := KS1694Failure.a62_eventually_exponential Cg cg 11 (utilityRate prm) Cε
    prm.ξ prm.s prm.h prm.Δ prm.q0 hCg (by norm_num) hCε0 hcg (utilityRate_pos prm) hs hh hΔ
  refine ⟨c, hc, max N prm.n0, le_max_right _ _, ?_⟩
  intro n hn fail pBad fQ uQ fFin f0 f'' uRef f' fBar lam dtil hbad hfail hFin0 huQ0 huQ1 hQ hsim
    hcan hl0 hl1 huR0 huR1 hf'0 hext hdepth hlam hinner hbar
  have hnN : N ≤ n := le_of_max_le_left hn
  have hn0 : prm.n0 ≤ n := le_of_max_le_right hn
  -- final mixture
  have hw0 : 0 ≤ KS.repairWeight n prm.q0 := KS.repairWeight_nonneg n prm.q0
  have hw1 : KS.repairWeight n prm.q0 ≤ 1 := by
    have := prm.cutoff_repair n hn0
    unfold KS.repairWeight
    linarith
  have hQle : fQ ≤ fFin + KS.repairWeight n prm.q0 := by
    rw [hQ]
    nlinarith [mul_nonneg hw0 hFin0]
  -- extension
  have hR1 := (outerConstant_bounds prm n lam hl0 hl1).1
  have hdt0 : 0 ≤ dtil := le_trans (by positivity) hdepth
  have hv0 := PurePrivacy1694Utility.mixingWeight_nonneg (s := (prm.s : ℝ)) hR1 hs hdt0
  have hv1 := PurePrivacy1694Utility.mixingWeight_le_one (s := (prm.s : ℝ)) (t := dtil) hR1
  set v := PurePrivacy1694Utility.mixingWeight (outerConstant prm n lam) prm.s dtil with hv
  have hextle : f'' ≤ (1 - v) + f' := by
    rw [hext]
    nlinarith [mul_nonneg (sub_nonneg.mpr hv1) (sub_nonneg.mpr huR1), mul_nonneg
      (sub_nonneg.mpr hv1) hf'0]
  have hloss := a62_extension_loss prm n lam hl0 hl1 dtil hdepth
  -- inner repair
  have hin := a62_inner_loss n prm.εa prm.εp hεp
  rw [← hlam] at hin
  -- assembly
  have hbound := hN n hnN
  have htot : fail ≤ KS1694Failure.a62Bound Cg cg 11 (utilityRate prm) Cε prm.ξ prm.s prm.h
      prm.Δ prm.q0 n := by
    unfold KS1694Failure.a62Bound
    have hsimeq : KS.simulationTolerance n = ((2 : ℝ) ^ (30 * n))⁻¹ := rfl
    have hrepeq : KS.repairWeight n prm.q0 = 2 * (prm.q0 : ℝ) * ((2 : ℝ) ^ (29 * n))⁻¹ := by
      rw [KS.repairWeight, div_eq_mul_inv]
    rw [hsimeq] at hsim
    rw [hrepeq] at hQle
    have hc11 : 2 * Real.exp (2 * prm.ξ) * (11 * Real.exp (-utilityRate prm * n)) =
        2 * Real.exp (2 * prm.ξ) * 11 * Real.exp (-utilityRate prm * n) := by ring
    rw [hc11] at hbar
    linarith
  exact htot.trans hbound

end UtilityCount

section LatentGlue

open KS1694Rounding KS1694BallRounding PurePrivacy1694.KSParams PurePrivacy1694.KSLocal
open PurePrivacy1694.KSEigen KS1694Latent KS1694RIP PurePrivacy1694KSScoreSensitivity
open KS1694ActualUsefulGraph

variable {n : ℕ} {d γ ε : ℝ} {K L η : ℚ} {RIPConst : ℚ → ℕ → Prop}

/-- A unit eigenvector whose eigenvalue maximizes the Rayleigh quotient has the same absolute
correlation as the eigenvector `u` of Lemma 8.13, since the top eigenspace is one-dimensional. -/
private theorem abs_inner_top_eq {m : ℕ}
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin m)) (u f v : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1)
    (hf : ‖f‖ = 1) (μ : ℝ) (hμ : (symmetricAdjoint A z).toEuclideanLin u = μ • u)
    (hgap : ∀ x, ⟪x, u⟫ = 0 →
      ⟪x, (symmetricAdjoint A z).toEuclideanLin x⟫ ≤ (μ - 99 / 100) * ‖x‖ ^ 2)
    (μ' : ℝ) (hμ' : (symmetricAdjoint A z).toEuclideanLin f = μ' • f)
    (hray : ∀ x, ⟪x, (symmetricAdjoint A z).toEuclideanLin x⟫ ≤ μ' * ‖x‖ ^ 2) :
    |⟪f, v⟫| = |⟪u, v⟫| := by
  set T := (symmetricAdjoint A z).toEuclideanLin with hT
  have hsym : ∀ a b, ⟪T a, b⟫ = ⟪a, T b⟫ := fun a b =>
    (adjointFamily_isSelfAdjoint A z).isSymmetric a b
  set c := ⟪u, f⟫ with hc
  set x := f - c • u with hx
  have hxu : ⟪x, u⟫ = 0 := by
    rw [hx, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu,
      real_inner_comm]
    ring
  have hμμ' : μ ≤ μ' := by
    have h := hray u
    rw [hμ, real_inner_smul_right, real_inner_self_eq_norm_sq, hu] at h
    linarith
  have hxf : ⟪x, f⟫ = ‖x‖ ^ 2 := by
    have : f = x + c • u := by rw [hx]; abel
    rw [this, inner_add_right, real_inner_smul_right, hxu, mul_zero, add_zero,
      real_inner_self_eq_norm_sq]
  have h1 : ⟪x, T f⟫ = μ' * ‖x‖ ^ 2 := by rw [hμ', real_inner_smul_right, hxf]
  have h2 : ⟪x, T f⟫ = ⟪x, T x⟫ := by
    have : f = x + c • u := by rw [hx]; abel
    rw [this, map_add, map_smul, hμ, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, hxu]
    ring
  have hx0 : ‖x‖ ^ 2 = 0 := by
    have h3 := hgap x hxu
    rw [← h2, h1] at h3
    have := sq_nonneg ‖x‖
    nlinarith
  have hx0' : x = 0 := by
    rw [sq_eq_zero_iff, norm_eq_zero] at hx0
    exact hx0
  have hfc : f = c • u := by
    rw [hx, sub_eq_zero] at hx0'
    exact hx0'
  have hc1 : |c| = 1 := by
    have := hf
    rw [hfc, norm_smul, hu, mul_one, Real.norm_eq_abs] at this
    exact this
  rw [hfc, real_inner_smul_left, abs_mul, hc1, one_mul]

private theorem latentLaw_compl_cube {m : ℕ}
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Γ η' a w : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) :
    (latentLaw A Γ η' a w Q β : Measure (EuclideanSpace ℝ (Fin m))) (publicCube m)ᶜ = 0 := by
  rw [latentLaw, gibbsLaw, normalizedDensity_apply _ _ _ _ _ (publicCube_measurableSet m).compl,
    Measure.restrict_restrict (publicCube_measurableSet m).compl, Set.compl_inter_self,
    Measure.restrict_empty, lintegral_zero_measure, mul_zero]

/-- **Lemma 8.18 for the latent law** (Lemmas 8.12 and 8.13 supply its hypotheses): on a certified
graph (the hypotheses of `lemma8_12_params`) with a rank-two RIP map, if the top SDP eigenvector
`w` satisfies `|⟪w, v*⟫| ≥ √(b - ν)` and the decoder `φ` is a measurable unit top eigenvector of
`A* z` on `B_G`, rounding a draw from `p_G^{B_R}` fails with probability at most `11 e^{-c_u n}`. -/
theorem lemma8_18_latent (prm : KSPublicParams d γ ε K L η RIPConst) (hn : 0 < n)
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (sketchDim prm.CT n)))
    (hRIP : RankTwoRIP A.toLinearMap (prm.r : ℝ))
    (Q Y : Matrix (Fin n) (Fin n) ℝ) (hY : Y ∈ feasibleSet (prm.Γ : ℝ))
    (hopt : ∀ X ∈ feasibleSet (prm.Γ : ℝ),
      penalizedScore (η : ℝ) Q X ≤ penalizedScore (η : ℝ) Q Y)
    (W : ℝ)
    (hW : IsGreatest (penalizedScore (η : ℝ) Q '' cappedFeasibleSet (prm.Γ : ℝ) (prm.ν : ℝ)) W)
    (hgap : (prm.h : ℝ) < penalizedScore (η : ℝ) Q Y - W) (j : Fin n)
    (hmax : ∀ i, hY.1.isHermitian.eigenvalues i ≤ hY.1.isHermitian.eigenvalues j)
    (x : Fin n → ℝ) (hx : ∀ i, x i = 1 ∨ x i = -1)
    (hsignal : Real.sqrt ((prm.b : ℝ) - prm.ν) ≤
      |⟪hY.1.isHermitian.eigenvectorBasis j, normalizedPlanted x⟫|)
    (φ : EuclideanSpace ℝ (Fin (sketchDim prm.CT n)) → EuclideanSpace ℝ (Fin n))
    (hφ : Measurable φ) (hφ1 : ∀ z, ‖φ z‖ = 1)
    (hφtop : ∀ z ∈ Metric.closedBall (A (flat (projector (hY.1.isHermitian.eigenvectorBasis j))))
        (prm.r : ℝ), ∃ μ' : ℝ, (symmetricAdjoint A z).toEuclideanLin (φ z) = μ' • φ z ∧
          ∀ v, ⟪v, (symmetricAdjoint A z).toEuclideanLin v⟫ ≤ μ' * ‖v‖ ^ 2) :
    (roundedLaw (comparisonBallLaw
        ((latentLaw A (prm.Γ : ℝ) (η : ℝ) (prm.a : ℝ) (prm.w : ℝ) Q (prm.β : ℝ) :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin (sketchDim prm.CT n)))) :
          Measure (EuclideanSpace ℝ (Fin (sketchDim prm.CT n)))) φ hφ1
        prm.α prm.σ prm.R (params_α_nonneg prm) (params_R_pos prm) : Measure _) prm.M).real
        {ω | |overlap x ω| < prm.aStar} ≤
      11 * Real.exp (-utilityRate prm * n) := by
  set w := hY.1.isHermitian.eigenvectorBasis j with hwdef
  have hw : ‖w‖ = 1 := hY.1.isHermitian.eigenvectorBasis.orthonormal.1 j
  set Bg := Metric.closedBall (A (flat (projector w))) (prm.r : ℝ) with hBg
  set ν : Measure (EuclideanSpace ℝ (Fin (sketchDim prm.CT n))) :=
    ((latentLaw A (prm.Γ : ℝ) (η : ℝ) (prm.a : ℝ) (prm.w : ℝ) Q (prm.β : ℝ) :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin (sketchDim prm.CT n)))) :
      Measure (EuclideanSpace ℝ (Fin (sketchDim prm.CT n)))) with hν
  obtain ⟨_, htail⟩ := lemma8_12_params prm n A hRIP Q Y hY hopt W hW hgap j hmax
  have hBc : ν Bgᶜ ≤ ENNReal.ofReal (Real.exp (-9 * n)) := by
    have hsub : Bgᶜ ⊆ (publicCube (sketchDim prm.CT n) \ Bg) ∪
        (publicCube (sketchDim prm.CT n))ᶜ := by
      intro z hz
      by_cases hc : z ∈ publicCube (sketchDim prm.CT n)
      · exact Or.inl ⟨hc, hz⟩
      · exact Or.inr hc
    calc ν Bgᶜ ≤ ν (publicCube (sketchDim prm.CT n) \ Bg) +
          ν (publicCube (sketchDim prm.CT n))ᶜ := (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (Real.exp (-9 * n)) + 0 :=
          add_le_add htail (latentLaw_compl_cube A _ _ _ _ Q _).le
      _ = _ := add_zero _
  have hr0 : (0 : ℝ) < prm.r := by exact_mod_cast prm.r_pos
  have hr : (prm.r : ℝ) ≤ 1 / 2000 := by
    have h := (Rat.cast_le (K := ℝ)).mpr prm.r_le
    push_cast at h
    linarith
  obtain ⟨u, -, hu, hsig⟩ := lemma8_13_signal A hr0.le le_rfl hr0 hr hRIP w hw
  obtain ⟨s, hs, -, hsz⟩ := hsig (normalizedPlanted x) (KS1694Recovery.normalizedPlanted_norm hn x hx)
    _ hsignal
  have hmargin := prm.signal_margin
  have hsigB : ∀ z ∈ Bg, Real.sqrt (prm.b : ℝ) / 4 ≤ |⟪φ z, normalizedPlanted x⟫| := by
    intro z hz
    obtain ⟨hun, -, -, ⟨μ, hμ, -, hgapz⟩, -⟩ := hu z hz
    obtain ⟨μ', hμ', hray⟩ := hφtop z hz
    rw [abs_inner_top_eq A z (u z) (φ z) (normalizedPlanted x) hun (hφ1 z) μ hμ hgapz μ' hμ' hray]
    have h1 := hsz z hz
    have h2 : ⟪u z, s • normalizedPlanted x⟫ ≤ |⟪u z, normalizedPlanted x⟫| := by
      rw [real_inner_smul_right]
      rcases hs with rfl | rfl
      · rw [one_mul]
        exact le_abs_self _
      · rw [neg_one_mul]
        exact neg_le_abs _
    linarith
  exact lemma8_18_params prm hn ν φ hφ hφ1 x hx Bg measurableSet_closedBall hBc hsigB

end LatentGlue

end

end PurePrivacy1694.KSUtility
