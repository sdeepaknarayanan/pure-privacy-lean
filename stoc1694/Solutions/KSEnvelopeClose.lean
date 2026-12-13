import Solutions.KSCachedField
import Solutions.KSA35
import Solutions.KSLocalization

set_option autoImplicit false

/-!
# Closing the envelope (A.54) and the privacy P7 of the comparison family

Source: STOC 2027 submission 1694, Appendix A.4.5, the reduced component (A.36) and Lemma A.29
with (A.42) (printed p.239), and Appendix A.4.7 (printed p.247): the paragraph "The ball and chart
guarantees of Lemma A.26 allow the proof of Lemma 8.15 to apply to the rational balls ...
`ε_P ≤ ε_i + 4ξ ≤ ε̄/8 ≤ ε_a`" (privacy P7 of `P̄_G`) and the envelope (A.54)
`P̄_G ≤ K_n V_n`, `K_n = 4e^{b_σ n + 2ξ}`, from Lemma 8.15 (printed p.77), Lemmas 8.16, 8.17,
8.21 and (A.53).

## 1. The identity `p^sym = KSCompare.symDensity`

For the latent base measure `ν` (Lebesgue measure on the public cube `𝒵`), the score
`s = nβF`, `κ = n/σ²`, the rational ball `B̂ = B(c, ρ) ⊆ 𝒵` and the chart `u`:

* `component_true_eq`: `KSCompare.component ν κ s B̂ u true = J⁺` (the Bochner integral
  `KSLogConcave.J` of Lemma 8.14 equals the lower integral of `KSCompare`), and
  `component_false_eq`: `J⁻(y) = J⁺(-y)`.
* `densityNormalizer_component_eq`: the normalizer of `(J⁺)^α + (J⁻)^α` on `ℬ_R` is
  `2 ∫_{ℬ_R} (J⁺)^α`. Only almost-everywhere measurability on `ℬ_R` is used (continuity of `J⁺`
  on `B(0, R+1)` from the Lipschitz bound of Lemma 8.14), together with the reflection
  `y ↦ -y`, a measurable embedding preserving `vol|ℬ_R`.
* `symDensity_eq_target`: on `ℬ_R`, `KSCompare.symDensity = (p⁺(y) + p⁺(-y))/2`, the
  symmetrization of the target `KSField.target` of the cached walk.
* `pbarSym_symDensity`, `hpbar_A42`: (A.42) in the form `p̄_{G,T} ≤ e^{ξ/8} p^sym_{G,T}` (and the
  lower bound), which is the hypothesis `hpbar` of `KSCompare.comparison_density_envelope`.

## 2. The Gaussian reference (A.53)

* `gaussCond_eq_withDensity`: `N(0, vI)[· | ℬ_R]` has density
  `normalizedValue (vol|ℬ_R) (referenceDensity α κ)` when `ακ = 1/v`;
  `gaussRef_round_eq`: the rounded conditioned Gaussian `V_{0,n}` is the `hV0` of
  `KSCompare.comparison_envelope`.

## 3. (A.54) and P7

* `ComponentData.Localized`: the conclusions of Lemma A.26 (ball inside the public cube, latent
  Gibbs tail `≤ e^{-9n}` outside the rational ball) and the continuity of the latent score;
  `ComponentData.localized_of_lemmaA26` derives it from the form of `KSLocal.lemmaA26_params`
  when the component score is `KS1694Latent.latentScore`.
* `EnvParams`: the public-parameter facts of (A.19)–(A.22), (A.53) and A.4.7 used here;
  `EnvParams.of_publicParams` derives them from `KSParams.KSPublicParams` for `n ≥ n₀`.
* `henv_A54`: `P̄_G(x) ≤ K_n V_n(x)` on certified graphs (`KSCompare.comparison_envelope` with
  `hP := KSField.Pbar_eq_density`, the identity of §1 and the reference of §2).
* `hPbar_P7`: `P̄` is `ε_a`-private on adjacent certified graphs (`KSCompare.lemma8_15_normalized`
  per RIP sketch on the rational balls, (A.42) at `e^{±ξ/8}`, averaging over the
  graph-independent RIP law of the sketches).
* `a37Law_private_closed`: pure `ε`-privacy of `a37Law` with `hTVin`, `henv`, `hPbar` discharged;
  `a37Law_private_closed_dyadic` also discharges `hA35` (dyadic instance) and `hV`, `hW` (exact
  optima of a certificate matrix with bounded edge sensitivity).

## Deviations from the paper

* With the cached-field tolerance of `KSField` the comparison (A.42) holds at `e^{±ξ/8}`, so the
  comparison densities add `2 · ξ/8 = ξ/4` (not `2ξ`) to the privacy loss:
  `ε_P ≤ ε_i + 2ξ + ξ/4 ≤ ε_i + 4ξ ≤ ε_a`. The envelope is proved with the paper's `K_n` (the
  `e^{ξ/8}` comparison is weakened to `e^{ξ}`).
* (A.54) uses exactly the second condition of (A.22) (`α log(1 + θ_n) ≤ ξ`, with
  `2^{1-α} ≤ 2`), as printed in A.4.7; Lemma 8.15 uses the first and third conditions and the
  first test `2R/σ² ≤ 9/2` of (A.20).
* The latent data of a graph and a sketch enter through the abstract `ComponentData` of
  `KSField` plus `Localized`, the gapped-chart condition of Lemma 8.13 for an operator family
  `Op T` (in the paper `KSEigen.adjointFamily` of the sketch, gap `99/100`) and the score
  sensitivity (8.25); they are hypotheses here, as `ComponentData.Valid` is in `KSField`.
-/

open MeasureTheory ProbabilityTheory Metric
open scoped ENNReal BigOperators

namespace PurePrivacy1694.KSField

open PurePrivacy1694.Cited PurePrivacy1694.KS.Powered PurePrivacy1694.KS.GaussianEnvelope
  PurePrivacy1694.KS.PoweredComparison PurePrivacy1694.KSCompare

noncomputable section

/-! ## 1. The identity `p^sym = symDensity` -/

section Identity

variable {m n : ℕ}

/-- The Lemma 8.14 integrand in the latent form of `KSCompare.component`. -/
private lemma integrand_eq (β σ : ℝ) (F : E m → ℝ) (u : E m → E n) (z : E m) (y : E n) :
    ENNReal.ofReal (Real.exp ((n : ℝ) * β * F z)) *
        ENNReal.ofReal (gaussianKernel ((n : ℝ) / σ ^ 2) y (bsign true • u z)) =
      ENNReal.ofReal (Real.exp ((n : ℝ) * KSLogConcave.psi β σ F u (z, y))) := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, gaussianKernel, ← Real.exp_add, bsign_true,
    one_smul]
  congr 2
  simp only [KSLogConcave.psi]
  ring

/-- **`J⁺ = component … true`**: for a base measure `ν` agreeing with Lebesgue measure on the
rational ball `B̂`, the `KSCompare` component with score `nβF` and `κ = n/σ²` is the component
`J⁺/C_σ = KSLogConcave.J` of Lemma 8.14 and (A.36). -/
theorem component_true_eq {D : ComponentData m n} {β σ R : ℝ} (hD : D.Valid β σ R)
    {ν : Measure (E m)}
    (hν : ν.restrict (closedBall D.c D.ρ) = volume.restrict (closedBall D.c D.ρ)) (y : E n) :
    component ν ((n : ℝ) / σ ^ 2) (fun z => (n : ℝ) * β * D.F z) (closedBall D.c D.ρ) D.u
        true y = D.J β σ y := by
  have hu' : ContinuousOn D.u (closedBall D.c D.ρ) := hD.contDiff.continuousOn.mono hD.ball_sub
  have hcont : ContinuousOn (fun z => Real.exp ((n : ℝ) * KSLogConcave.psi β σ D.F D.u (z, y)))
      (closedBall D.c D.ρ) :=
    (continuousOn_const.mul ((continuousOn_const.mul hD.contF).sub
      (((continuousOn_const.sub hu').norm.pow 2).div_const _))).rexp
  have hint : IntegrableOn (fun z => Real.exp ((n : ℝ) * KSLogConcave.psi β σ D.F D.u (z, y)))
      (closedBall D.c D.ρ) := hcont.integrableOn_compact (isCompact_closedBall _ _)
  unfold component componentMass gibbsWeight
  rw [hν]
  simp_rw [integrand_eq β σ D.F D.u _ y]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => (Real.exp_pos _).le)]
  rfl

/-- **`J⁻(y) = J⁺(-y)`** for the components of `KSCompare`. -/
theorem component_false_eq {Z F : Type*} [MeasurableSpace Z] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (ν : Measure Z) (κ : ℝ) (s : Z → ℝ) (B : Set Z) (u : Z → F) (y : F) :
    component ν κ s B u false y = component ν κ s B u true (-y) := by
  have h : ∀ z, gaussianKernel κ y (bsign false • u z) =
      gaussianKernel κ (-y) (bsign true • u z) := by
    intro z
    have hn : ‖y - -u z‖ = ‖-y - u z‖ := by
      rw [← norm_neg (-y - u z)]
      congr 1
      abel
    simp only [gaussianKernel, bsign_false, bsign_true, neg_one_smul, one_smul, hn]
  unfold component componentMass
  simp only [h]

variable {D : ComponentData m n} {β σ R : ℝ}

/-- The component `J⁺` is positive (Lemma 8.14). -/
private lemma J_pos' (hD : D.Valid β σ R) (y : E n) : 0 < D.J β σ y :=
  KSLogConcave.J_pos hD.ρ_pos hD.ball_sub hD.contDiff hD.contF β σ n y

/-- `J⁺` is continuous on `B(0, R + 1)` (Lipschitz bound of `log J⁺` after Lemma 8.14). -/
private lemma continuousOn_J (hD : D.Valid β σ R) (hσ : 0 < σ) (hR : 0 ≤ R) :
    ContinuousOn (D.J β σ) (closedBall (0 : E n) (R + 1)) := by
  have hlip := KSLogConcave.lemma8_14_logLipschitz hD.ρ_pos hD.ball_sub hD.contDiff hD.unit
    hD.contF (β := β) hσ hR (Nat.cast_nonneg n)
  have hL : (0 : ℝ) ≤ (n : ℝ) * (R + 2) / σ ^ 2 := by positivity
  have hlog : ContinuousOn (fun y => Real.log (D.J β σ y)) (closedBall (0 : E n) (R + 1)) := by
    have h : LipschitzOnWith (Real.toNNReal ((n : ℝ) * (R + 2) / σ ^ 2))
        (fun y => Real.log (D.J β σ y)) (closedBall (0 : E n) (R + 1)) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hL]
      calc |Real.log (D.J β σ x) - Real.log (D.J β σ y)|
          ≤ (n : ℝ) * (R + 2) * ‖x - y‖ / σ ^ 2 := hlip x hx y hy
        _ = (n : ℝ) * (R + 2) / σ ^ 2 * ‖x - y‖ := by ring
    exact h.continuousOn
  exact hlog.rexp.congr fun y _ => (Real.exp_log (J_pos' hD y)).symm

/-- `(J⁺)^α` is continuous on `ℬ_R`. -/
private lemma continuousOn_Jpow (hD : D.Valid β σ R) (hσ : 0 < σ) (hR : 0 ≤ R) (α : ℝ) :
    ContinuousOn (fun y => D.J β σ y ^ α) (closedBall (0 : E n) R) :=
  ((continuousOn_J hD hσ hR).rpow_const fun y _ => Or.inl (J_pos' hD y).ne').mono
    (closedBall_subset_closedBall (by linarith))

/-- `y ↦ (J⁺(y))^α + (J⁺(-y))^α` is continuous on `ℬ_R`. -/
private lemma continuousOn_Jsym (hD : D.Valid β σ R) (hσ : 0 < σ) (hR : 0 ≤ R) (α : ℝ) :
    ContinuousOn (fun y => D.J β σ y ^ α + D.J β σ (-y) ^ α) (closedBall (0 : E n) R) := by
  have h1 := continuousOn_Jpow hD hσ hR α
  have hmaps : Set.MapsTo (fun y : E n => -y) (closedBall (0 : E n) R) (closedBall (0 : E n) R) :=
    fun y hy => by
      rw [mem_closedBall_zero_iff, norm_neg]
      exact mem_closedBall_zero_iff.mp hy
  exact h1.add (h1.comp continuousOn_neg hmaps)

/-- The powered sum of the latent components is `(J⁺(y))^α + (J⁺(-y))^α`. -/
theorem poweredDensity_component_eq (hD : D.Valid β σ R) {ν : Measure (E m)}
    (hν : ν.restrict (closedBall D.c D.ρ) = volume.restrict (closedBall D.c D.ρ)) (α : ℝ) :
    poweredDensity α (component ν ((n : ℝ) / σ ^ 2) (fun z => (n : ℝ) * β * D.F z)
        (closedBall D.c D.ρ) D.u) =
      fun y => ENNReal.ofReal (D.J β σ y ^ α + D.J β σ (-y) ^ α) := by
  funext y
  simp only [poweredDensity, poweredSignSum, Fintype.sum_bool]
  rw [component_false_eq, component_true_eq hD hν, component_true_eq hD hν]

/-- The normalizer `∫_{ℬ_R} (J⁺)^α` is positive. -/
private lemma targetNorm_pos' (hD : D.Valid β σ R) (hσ : 0 < σ) (hR : 0 < R) (α : ℝ) :
    0 < targetNorm (D.J β σ) α R := by
  unfold targetNorm
  have hc : ContinuousOn (fun y => Real.exp (α * Real.log (D.J β σ y)))
      (closedBall (0 : E n) R) :=
    ((continuousOn_const.mul ((continuousOn_J hD hσ hR.le).log
      fun y _ => (J_pos' hD y).ne')).rexp).mono (closedBall_subset_closedBall (by linarith))
  have : NeZero (volume.restrict (closedBall (0 : E n) R)) :=
    ⟨by rw [Ne, Measure.restrict_eq_zero]; exact (measure_closedBall_pos volume 0 hR).ne'⟩
  exact integral_exp_pos (hc.integrableOn_compact (isCompact_closedBall _ _))

/-- **The normalizer of `p^sym` is `2 Z`** with `Z = ∫_{ℬ_R} (J⁺)^α`, by the reflection
`y ↦ -y` and measurability on `ℬ_R` only. -/
theorem densityNormalizer_component_eq (hD : D.Valid β σ R) (hσ : 0 < σ) (hR : 0 ≤ R)
    {ν : Measure (E m)}
    (hν : ν.restrict (closedBall D.c D.ρ) = volume.restrict (closedBall D.c D.ρ)) (α : ℝ) :
    densityNormalizer (volume.restrict (closedBall (0 : E n) R))
        (poweredDensity α (component ν ((n : ℝ) / σ ^ 2) (fun z => (n : ℝ) * β * D.F z)
          (closedBall D.c D.ρ) D.u)) =
      ENNReal.ofReal (2 * targetNorm (D.J β σ) α R) := by
  rw [poweredDensity_component_eq hD hν α]
  have hpos := J_pos' hD
  have hcJ := continuousOn_Jpow hD hσ hR α
  have hmeas : AEMeasurable (fun y => ENNReal.ofReal (D.J β σ y ^ α))
      (volume.restrict (closedBall (0 : E n) R)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hcJ.aemeasurable measurableSet_closedBall)
  have hneg : MeasurePreserving (Neg.neg : E n → E n) (volume.restrict (closedBall (0 : E n) R))
      (volume.restrict (closedBall (0 : E n) R)) := by
    have h := (Measure.measurePreserving_neg (volume : Measure (E n))).restrict_preimage_emb
      measurableEmbedding_neg (closedBall (0 : E n) R)
    have hpre : (Neg.neg : E n → E n) ⁻¹' closedBall 0 R = closedBall 0 R := by
      ext y
      simp
    rwa [hpre] at h
  have hsplit : (fun y => ENNReal.ofReal (D.J β σ y ^ α + D.J β σ (-y) ^ α)) =
      fun y => ENNReal.ofReal (D.J β σ y ^ α) + ENNReal.ofReal (D.J β σ (-y) ^ α) := by
    funext y
    exact ENNReal.ofReal_add (Real.rpow_nonneg (hpos y).le α) (Real.rpow_nonneg (hpos (-y)).le α)
  have hint : Integrable (fun y => D.J β σ y ^ α) (volume.restrict (closedBall (0 : E n) R)) :=
    hcJ.integrableOn_compact (isCompact_closedBall _ _)
  have hZ : ∫⁻ y, ENNReal.ofReal (D.J β σ y ^ α) ∂(volume.restrict (closedBall (0 : E n) R)) =
      ENNReal.ofReal (targetNorm (D.J β σ) α R) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun y => Real.rpow_nonneg (hpos y).le α)]
    congr 1
    unfold targetNorm
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [Real.rpow_def_of_pos (hpos y), mul_comm]
  have hrefl := hneg.lintegral_comp_emb measurableEmbedding_neg
    (fun y => ENNReal.ofReal (D.J β σ y ^ α))
  have hZ0 : 0 ≤ targetNorm (D.J β σ) α R :=
    setIntegral_nonneg measurableSet_closedBall fun _ _ => (Real.exp_pos _).le
  unfold densityNormalizer
  rw [hsplit, lintegral_add_left' hmeas, hrefl, hZ, ← ENNReal.ofReal_add hZ0 hZ0, two_mul]

/-- **The identity `p^sym = symDensity`**: on `ℬ_R` the symmetrized density of `KSCompare` for
the latent data of one graph and sketch is `(p⁺(y) + p⁺(-y))/2`, with `p⁺ = target`. -/
theorem symDensity_eq_target (hD : D.Valid β σ R) (hσ : 0 < σ) (hR : 0 < R)
    {ν : Measure (E m)}
    (hν : ν.restrict (closedBall D.c D.ρ) = volume.restrict (closedBall D.c D.ρ)) (α : ℝ)
    {y : E n} (hy : ‖y‖ ≤ R) :
    symDensity (volume.restrict (closedBall (0 : E n) R)) ν α ((n : ℝ) / σ ^ 2)
        (fun z => (n : ℝ) * β * D.F z) (closedBall D.c D.ρ) D.u y =
      (target (D.J β σ) α R y + target (D.J β σ) α R (-y)) / 2 := by
  have hpos := J_pos' hD
  have hZ := targetNorm_pos' hD hσ hR α
  have hy1 : y ∈ closedBall (0 : E n) R := mem_closedBall_zero_iff.mpr hy
  have hy2 : -y ∈ closedBall (0 : E n) R := mem_closedBall_zero_iff.mpr (by rwa [norm_neg])
  unfold symDensity normalizedValue
  rw [densityNormalizer_component_eq hD hσ hR.le hν α, poweredDensity_component_eq hD hν α,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (add_nonneg (Real.rpow_nonneg (hpos y).le α)
      (Real.rpow_nonneg (hpos (-y)).le α))]
  unfold target
  rw [Set.indicator_of_mem hy1, Set.indicator_of_mem hy2]
  have ha : D.J β σ y ^ α = Real.exp (α * Real.log (D.J β σ y)) := by
    rw [Real.rpow_def_of_pos (hpos y), mul_comm]
  have hb : D.J β σ (-y) ^ α = Real.exp (α * Real.log (D.J β σ (-y))) := by
    rw [Real.rpow_def_of_pos (hpos (-y)), mul_comm]
  rw [ha, hb]
  field_simp

/-- `normalizedValue` of `p^sym` is finite. -/
private lemma normalizedValue_ne_top (hD : D.Valid β σ R) (hσ : 0 < σ) (hR : 0 < R)
    {ν : Measure (E m)}
    (hν : ν.restrict (closedBall D.c D.ρ) = volume.restrict (closedBall D.c D.ρ)) (α : ℝ)
    (y : E n) :
    normalizedValue (volume.restrict (closedBall (0 : E n) R))
        (poweredDensity α (component ν ((n : ℝ) / σ ^ 2) (fun z => (n : ℝ) * β * D.F z)
          (closedBall D.c D.ρ) D.u)) y ≠ ∞ := by
  have hZ := targetNorm_pos' hD hσ hR α
  unfold normalizedValue
  rw [densityNormalizer_component_eq hD hσ hR.le hν α]
  refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr ?_) ?_
  · exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · simp only [poweredDensity]
    exact ENNReal.ofReal_ne_top

/-- `ofReal (symDensity) = normalizedValue`: the density of the normalized law. -/
private lemma ofReal_symDensity (hD : D.Valid β σ R) (hσ : 0 < σ) (hR : 0 < R) {ν : Measure (E m)}
    (hν : ν.restrict (closedBall D.c D.ρ) = volume.restrict (closedBall D.c D.ρ)) (α : ℝ)
    (y : E n) :
    ENNReal.ofReal (symDensity (volume.restrict (closedBall (0 : E n) R)) ν α ((n : ℝ) / σ ^ 2)
        (fun z => (n : ℝ) * β * D.F z) (closedBall D.c D.ρ) D.u y) =
      normalizedValue (volume.restrict (closedBall (0 : E n) R))
        (poweredDensity α (component ν ((n : ℝ) / σ ^ 2) (fun z => (n : ℝ) * β * D.F z)
          (closedBall D.c D.ρ) D.u)) y :=
  ENNReal.ofReal_toReal (normalizedValue_ne_top hD hσ hR hν α y)

/-- The density of `p^sym` is almost-everywhere measurable on `ℬ_R`. -/
private lemma aemeasurable_normalizedValue (hD : D.Valid β σ R) (hσ : 0 < σ) (hR : 0 ≤ R)
    {ν : Measure (E m)}
    (hν : ν.restrict (closedBall D.c D.ρ) = volume.restrict (closedBall D.c D.ρ)) (α : ℝ) :
    AEMeasurable (normalizedValue (volume.restrict (closedBall (0 : E n) R))
        (poweredDensity α (component ν ((n : ℝ) / σ ^ 2) (fun z => (n : ℝ) * β * D.F z)
          (closedBall D.c D.ρ) D.u))) (volume.restrict (closedBall (0 : E n) R)) := by
  unfold normalizedValue
  rw [poweredDensity_component_eq hD hν α]
  exact (ENNReal.measurable_ofReal.comp_aemeasurable
    ((continuousOn_Jsym hD hσ hR α).aemeasurable measurableSet_closedBall)).const_mul _

end Identity

/-! ### (A.42) against `symDensity`: the hypothesis `hpbar` -/

section Hpbar

open PurePrivacy1694.KSA37

variable {n : ℕ} {Sk Tp : Type} [Fintype Sk] [Nonempty Sk] [Fintype Tp] [Nonempty Tp]
  (I : A37Inputs n Sk Tp)

/-- **(A.42) against `KSCompare.symDensity`**: for a certified graph and an RIP sketch with valid
data, `e^{-ξ/8} p^sym ≤ p̄_{G,T} ≤ e^{ξ/8} p^sym` on `ℬ_R`. -/
theorem pbarSym_symDensity (hPre : PrekopaMarginal) {m : ℕ} {β σ Cσ ζ ϑ Wout : ℝ}
    (D : KSMain.Graph n → Sk → ComponentData m n) (rip : Sk → Prop)
    (hP : FieldParams I β σ ζ ϑ) (hCσ : 0 < Cσ)
    (hA28 : I.A28Spec (logJOf β σ Cσ D) rip ζ ϑ Wout) {G : KSMain.Graph n}
    (hG : I.certified G) {T : Sk} (hT : rip T) (hD : (D G T).Valid β σ I.R)
    {ν : Measure (E m)}
    (hν : ν.restrict (closedBall (D G T).c (D G T).ρ) =
      volume.restrict (closedBall (D G T).c (D G T).ρ))
    {y : E n} (hy : ‖y‖ ≤ I.R) :
    pbarSym I (logJOf β σ Cσ D) ζ G T y ≤
        Real.exp (I.ξ / 8) * symDensity (volume.restrict (closedBall (0 : E n) I.R)) ν I.α
          ((n : ℝ) / σ ^ 2) (fun z => (n : ℝ) * β * (D G T).F z)
          (closedBall (D G T).c (D G T).ρ) (D G T).u y ∧
      Real.exp (-(I.ξ / 8)) * symDensity (volume.restrict (closedBall (0 : E n) I.R)) ν I.α
          ((n : ℝ) / σ ^ 2) (fun z => (n : ℝ) * β * (D G T).F z)
          (closedBall (D G T).c (D G T).ρ) (D G T).u y ≤
        pbarSym I (logJOf β σ Cσ D) ζ G T y := by
  rw [symDensity_eq_target hD hP.σ_pos I.R_pos hν I.α hy]
  exact pbarSym_compare I hPre D rip hP hCσ hA28 hG hT hD y

/-- **`hpbar` of `KSCompare.comparison_density_envelope`**: `p̄_{G,T}(y) ≤ e^{ξ/8} symDensity(y)`
for `‖y‖ ≤ R`, with `ν = vol|𝒵`, `s = nβF`, `κ = n/σ²`, `B = B̂` and the chart `u`. -/
theorem hpbar_A42 (hPre : PrekopaMarginal) {m : ℕ} {β σ Cσ ζ ϑ Wout : ℝ}
    (D : KSMain.Graph n → Sk → ComponentData m n) (rip : Sk → Prop)
    (hP : FieldParams I β σ ζ ϑ) (hCσ : 0 < Cσ)
    (hA28 : I.A28Spec (logJOf β σ Cσ D) rip ζ ϑ Wout)
    (hD : ∀ G, I.certified G → ∀ T, rip T → (D G T).Valid β σ I.R)
    {Z0 : Set (E m)}
    (hsub : ∀ G, I.certified G → ∀ T, rip T → closedBall (D G T).c (D G T).ρ ⊆ Z0)
    {G : KSMain.Graph n} (hG : I.certified G) {T : Sk} (hT : rip T) (y : E n)
    (hy : ‖y‖ ≤ I.R) :
    pbarSym I (logJOf β σ Cσ D) ζ G T y ≤
      Real.exp (I.ξ / 8) * symDensity (volume.restrict (closedBall (0 : E n) I.R))
        (volume.restrict Z0) I.α ((n : ℝ) / σ ^ 2) (fun z => (n : ℝ) * β * (D G T).F z)
        (closedBall (D G T).c (D G T).ρ) (D G T).u y :=
  (pbarSym_symDensity I hPre D rip hP hCσ hA28 hG hT (hD G hG T hT)
    (Measure.restrict_restrict_of_subset (hsub G hG T hT)) hy).1

end Hpbar

/-! ## 2. The Gaussian reference (A.53) -/

section Gaussian

variable {n : ℕ}

/-- The product formula for lower integrals over `Measure.pi` of Lebesgue measures (as in
`KSRefSim`). -/
private lemma lintegral_pi_prod_aux (m : ℕ) (g : Fin m → ℝ → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x, ∏ i, g i (x i) ∂(Measure.pi fun _ : Fin m => (volume : Measure ℝ)) =
      ∏ i, ∫⁻ y, g i y := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ)) 0
    have hF : Measurable (fun x : Fin (m + 1) → ℝ => ∏ i, g i (x i)) :=
      Finset.measurable_prod _ (fun i _ => (hg i).comp (measurable_pi_apply i))
    rw [← (hmp.symm _).lintegral_comp hF]
    have hpt : ∀ p : ℝ × (Fin m → ℝ),
        ∏ i, g i ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm p i) =
          g 0 p.1 * ∏ j : Fin m, g j.succ (p.2 j) := by
      intro p
      rw [Fin.prod_univ_succ]
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp_rw [hpt]
    have hG : Measurable (fun z : Fin m → ℝ => ∏ j : Fin m, g j.succ (z j)) :=
      Finset.measurable_prod _ (fun j _ => (hg j.succ).comp (measurable_pi_apply j))
    rw [lintegral_prod_mul (f := g 0) (g := fun z : Fin m → ℝ => ∏ j : Fin m, g j.succ (z j))
      (hg 0).aemeasurable hG.aemeasurable,
      ih (fun j => g j.succ) (fun j => hg j.succ), Fin.prod_univ_succ]

/-- `n` independent `N(0, w)` coordinates have the product density (as in `KSRefSim`). -/
private lemma pi_gaussian_withDensity_aux (m : ℕ) {w : NNReal} (hw : w ≠ 0) :
    Measure.pi (fun _ : Fin m => gaussianReal 0 w) =
      (Measure.pi fun _ : Fin m => (volume : Measure ℝ)).withDensity
        (fun x => ∏ i, gaussianPDF 0 w (x i)) := by
  refine Measure.pi_eq (fun s hs => ?_)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : (Set.univ.pi s).indicator (fun x => ∏ i, gaussianPDF 0 w (x i)) =
      fun x => ∏ i, (s i).indicator (gaussianPDF 0 w) (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl
        (fun i _ => (Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm)
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [hind, lintegral_pi_prod_aux m _ (fun i => (measurable_gaussianPDF 0 w).indicator (hs i))]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [lintegral_indicator (hs i), gaussianReal_of_var_ne_zero _ hw, withDensity_apply _ (hs i)]

/-- The isotropic Gaussian kernel `exp(-‖y‖²/(2v))`. -/
private def gaussKer (v : ℝ) (y : E n) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-‖y‖ ^ 2 / (2 * v)))

private lemma measurable_gaussKer (v : ℝ) : Measurable (gaussKer (n := n) v) := by
  unfold gaussKer
  fun_prop

/-- `N(0, vI)` has density `(2πv)^{-n/2} exp(-‖y‖²/(2v))` on `ℝⁿ`. -/
private lemma gaussLaw_eq_withDensity {v : ℝ} (hv : 0 < v) :
    KSRefSim.gaussLaw n v = volume.withDensity
      (fun y => ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹ ^ n) * gaussKer v y) := by
  have hw : v.toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact hv
  have hv' : ((v.toNNReal : NNReal) : ℝ) = v := Real.coe_toNNReal _ hv.le
  have hmp := PiLp.volume_preserving_toLp (Fin n)
  have hfm : Measurable
      (fun y : E n => ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹ ^ n) * gaussKer v y) :=
    measurable_const.mul (measurable_gaussKer v)
  have hpt : ∀ x : Fin n → ℝ, ∏ i, gaussianPDF 0 v.toNNReal (x i) =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹ ^ n) * gaussKer v (WithLp.toLp 2 x) := by
    intro x
    simp only [gaussianPDF_def, gaussianPDFReal_def, hv', sub_zero]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity), gaussKer,
      ← ENNReal.ofReal_mul (by positivity), Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
    congr 3
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, neg_div, Finset.sum_neg_distrib, Finset.sum_div]
  ext A hA
  have hpre : MeasurableSet (WithLp.toLp 2 ⁻¹' A : Set (Fin n → ℝ)) :=
    (WithLp.measurable_toLp 2 _) hA
  rw [KSRefSim.gaussLaw, Measure.map_apply (WithLp.measurable_toLp 2 _) hA,
    pi_gaussian_withDensity_aux n hw, withDensity_apply _ hpre, withDensity_apply _ hA,
    ← volume_pi, ← hmp.setLIntegral_comp_preimage hA hfm]
  exact lintegral_congr fun x => hpt x

/-- Scaling a density by a positive finite constant does not change its normalized value. -/
private lemma normalizedValue_const_mul {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ∞) (f : X → ℝ≥0∞) :
    normalizedValue μ (fun y => c * f y) = normalizedValue μ f := by
  funext y
  simp only [normalizedValue, densityNormalizer]
  rw [lintegral_const_mul' c f hct, ENNReal.mul_inv (Or.inl hc0) (Or.inl hct)]
  calc c⁻¹ * (∫⁻ x, f x ∂μ)⁻¹ * (c * f y) = (c⁻¹ * c) * ((∫⁻ x, f x ∂μ)⁻¹ * f y) := by ring
    _ = (∫⁻ x, f x ∂μ)⁻¹ * f y := by rw [ENNReal.inv_mul_cancel hc0 hct, one_mul]

/-- **The conditioned Gaussian of (A.53)**: if `ακ = 1/v`, then `N(0, vI)[· | ℬ_R]` has density
`normalizedValue (vol|ℬ_R) (referenceDensity α κ)`, the normalized `p_ref` of (8.52). -/
theorem gaussCond_eq_withDensity {v α κ R : ℝ} (hv : 0 < v) (hα : 0 ≤ α) (hακ : α * κ = 1 / v) :
    (KSRefSim.gaussLaw n v)[|closedBall (0 : E n) R] =
      (volume.restrict (closedBall (0 : E n) R)).withDensity
        (normalizedValue (volume.restrict (closedBall (0 : E n) R)) (referenceDensity α κ)) := by
  set C := ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹ ^ n) with hC
  have hC0 : C ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  set K := ENNReal.ofReal (2 ^ α * Real.exp (-(1 / v) / 2)) with hK
  have hK0 : K ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have href : referenceDensity α κ = fun y : E n => K * gaussKer v y := by
    funext y
    rw [referenceDensity, ENNReal.ofReal_rpow_of_nonneg (by unfold pairBaseline; positivity) hα,
      gaussKer, hK, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold pairBaseline
    rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul, mul_assoc,
      ← Real.exp_add]
    congr 2
    have hκα : κ * α = 1 / v := by rw [mul_comm]; exact hακ
    rw [show -κ * (‖y‖ ^ 2 + 1) / 2 * α = -(κ * α) * (‖y‖ ^ 2 + 1) / 2 by ring, hκα]
    field_simp
    ring
  have hgm : Measurable (fun y : E n => C * gaussKer v y) :=
    measurable_const.mul (measurable_gaussKer v)
  rw [gaussLaw_eq_withDensity hv, ProbabilityTheory.cond,
    restrict_withDensity measurableSet_closedBall, withDensity_apply _ measurableSet_closedBall,
    ← withDensity_smul _ hgm, href, normalizedValue_const_mul _ hK0 ENNReal.ofReal_ne_top,
    ← normalizedValue_const_mul (volume.restrict (closedBall (0 : E n) R)) hC0
      ENNReal.ofReal_ne_top]
  rfl

/-- **`hV0` of `KSCompare.comparison_envelope`**: the rounded conditioned Gaussian `V_{0,n}` of
(A.53) has the atoms `∫_{ℬ_R} p_ref(y) ρ(y)(x) dy`, with `p_ref` normalized on `ℬ_R`. -/
theorem gaussRef_round_eq {v α κ R Mr : ℝ} (hv : 0 < v) (hα : 0 ≤ α) (hακ : α * κ = 1 / v)
    (x : Fin n → Bool) :
    (((KSRefSim.gaussLaw n v)[|closedBall (0 : E n) R]).bind (KSWalkSim.roundKernel Mr)) {x} =
      ∫⁻ y, normalizedValue (volume.restrict (closedBall (0 : E n) R)) (referenceDensity α κ) y *
        roundPMF Mr y x ∂(volume.restrict (closedBall (0 : E n) R)) := by
  have hrefm : Measurable (referenceDensity (E := E n) α κ) := by
    unfold referenceDensity pairBaseline
    exact (ENNReal.measurable_ofReal.comp (by fun_prop)).pow_const α
  have hnvm : Measurable
      (normalizedValue (volume.restrict (closedBall (0 : E n) R)) (referenceDensity α κ)) := by
    unfold normalizedValue
    exact measurable_const.mul hrefm
  rw [Measure.bind_apply (measurableSet_singleton x)
      (KSWalkSim.roundKernel Mr).measurable.aemeasurable,
    gaussCond_eq_withDensity hv hα hακ,
    lintegral_withDensity_eq_lintegral_mul _ hnvm
      ((KSWalkSim.roundKernel Mr).measurable_coe (measurableSet_singleton x))]
  refine lintegral_congr fun y => ?_
  rw [Pi.mul_apply, roundPMF, Measure.toPMF_apply]

end Gaussian

/-! ## 3. The latent data, the public parameters and helpers -/

section Params

variable {m n : ℕ}

namespace ComponentData

/-- **The localization conclusions for one graph and one sketch**: the latent score `F` is
continuous (`KSLocal.latentScore_continuous`), the rational ball `B̂ = B(c, ρ)` lies in the public
cube `𝒵`, and the latent Gibbs law `∝ exp(nβF)` on `𝒵` gives mass at most `e^{-9n}` to `𝒵 \ B̂`
(the fifth and sixth conclusions of Lemma A.26, `KSLocal.lemmaA26_params`, with
`𝒵 = publicCube m`, `B̂ = B(z̄, r/2)`). -/
structure Localized (D : ComponentData m n) (Z0 : Set (E m)) (β : ℝ) : Prop where
  contF : Continuous D.F
  ball_sub : closedBall D.c D.ρ ⊆ Z0
  tail : ∀ (h0 : densityNormalizer (volume.restrict Z0)
      (fun z => ENNReal.ofReal (Real.exp ((n : ℝ) * β * D.F z))) ≠ 0)
    (htop : densityNormalizer (volume.restrict Z0)
      (fun z => ENNReal.ofReal (Real.exp ((n : ℝ) * β * D.F z))) ≠ ∞),
    (gibbsLaw (volume.restrict Z0) (fun z => (n : ℝ) * β * D.F z) h0 htop : Measure (E m))
      (Z0 \ closedBall D.c D.ρ) ≤ ENNReal.ofReal (Real.exp (-9 * n))

end ComponentData

open PurePrivacy1694.KSA37 in
/-- **Public-parameter facts for (A.54) and P7**: (A.19) `α > 0`; (A.20) `b_σ = αR/σ²`,
`2R/σ² ≤ 9/2`, `R² ≥ 16(1 + σ²/α)`; (A.21) `M > 0`; (A.53) `v = σ²/(αn)`, `K_ref = 12n`; the
three conditions of (A.22) at this size `n` (`n ≥ n₀`); and the budget
`2αβΔ + 4ξ ≤ ε̄/8 ≤ ε_a` of A.4.7. They are the fields `α_pos`, `M_pos`, `bσ_eq`, `scale_one`,
`R_sq`, `cutoff_size`, `cutoff_loc`, `cutoff_tail`, `comparison_budget`, `budget_le_εa` of
`KSParams.KSPublicParams`, and the reference choice of `KSRefSim.lemmaA34_paper`. -/
structure EnvParams {Sk Tp : Type} (I : A37Inputs n Sk Tp) (β σ : ℝ) : Prop where
  α_pos : 0 < I.α
  Mr_pos : 0 < I.Mr
  bσ_eq : I.bσ = I.α * I.R / σ ^ 2
  scale_one : 2 * I.R / σ ^ 2 ≤ 9 / 2
  radius : 16 * (1 + σ ^ 2 / I.α) ≤ I.R ^ 2
  v_eq : I.v = σ ^ 2 / (I.α * n)
  Kref_eq : I.Kref = 12 * n
  cutoff_size : (1 + Real.exp (2 * β * I.Δ)) * Real.exp (-9 * n) ≤ 1 / 2
  cutoff_loc : I.α * Real.log (1 + 2 * Real.exp (-9 * n / 2)) ≤ I.ξ
  cutoff_tail : I.α * Real.log (1 + 2 * Real.exp (2 * β * I.Δ) * Real.exp (-9 * n / 2)) ≤ I.ξ
  budget : 2 * I.α * β * I.Δ + 4 * I.ξ ≤ I.εa

open KS1694Latent in
/-- **`Localized` from Lemma A.26**: if the score of the component is the latent score `F_G` of
(8.24) and the rational ball meets the conclusions `B̂ ⊆ 𝒵` and `μ_G(𝒵 \ B̂) ≤ e^{-9n}` of
`KSLocal.lemmaA26_params`, the localization hypotheses hold with `𝒵 = publicCube m`. -/
theorem ComponentData.localized_of_lemmaA26 {D : ComponentData m n}
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] E m) (Γ η a w β : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hF : D.F = latentScore A Γ η a w Q)
    (hsub : closedBall D.c D.ρ ⊆ publicCube m)
    (htail : (KSLocal.latentLaw A Γ η a w Q β : Measure (E m))
      (publicCube m \ closedBall D.c D.ρ) ≤ ENNReal.ofReal (Real.exp (-9 * n))) :
    D.Localized (publicCube m) β := by
  obtain ⟨c, ρ, U, u, K, F, a'⟩ := D
  dsimp only at hF hsub htail ⊢
  subst hF
  exact ⟨KSLocal.latentScore_continuous A Γ η a w Q, hsub, fun _ _ => htail⟩

open PurePrivacy1694.KSA37 in
/-- **`EnvParams` from the public parameters**: for `n ≥ n₀` and an input of Algorithm A.37 whose
constants are those of `KSParams.KSPublicParams` (with `v = σ²/(αn)`, `K_ref = 12n`), the facts
of `EnvParams` are fields of the public parameters. -/
theorem EnvParams.of_publicParams {d γ ε : ℝ} {K L η : ℚ} {RIPConst : ℚ → ℕ → Prop}
    (P : KSParams.KSPublicParams d γ ε K L η RIPConst) (hn : P.n0 ≤ n) {Sk Tp : Type}
    (I : A37Inputs n Sk Tp) (hα : I.α = (P.α : ℝ)) (hM : I.Mr = (P.M : ℝ))
    (hbσ : I.bσ = (P.bσ : ℝ)) (hR : I.R = (P.R : ℝ))
    (hv : I.v = (P.σ : ℝ) ^ 2 / ((P.α : ℝ) * n)) (hK : I.Kref = 12 * n) (hΔ : I.Δ = P.Δ)
    (hξ : I.ξ = (P.ξ : ℝ)) (hεa : I.εa = (P.εa : ℝ)) :
    EnvParams I (P.β : ℝ) (P.σ : ℝ) where
  α_pos := by rw [hα]; exact_mod_cast P.α_pos
  Mr_pos := by rw [hM]; exact_mod_cast P.M_pos
  bσ_eq := by
    rw [hbσ, hα, hR, P.bσ_eq]
    push_cast
    ring
  scale_one := by
    rw [hR]
    have h := (Rat.cast_le (K := ℝ)).mpr P.scale_one
    push_cast at h
    exact h
  radius := by
    rw [hα, hR]
    have h := P.R_sq
    exact_mod_cast h
  v_eq := by rw [hv, hα]
  Kref_eq := hK
  cutoff_size := by rw [hΔ]; exact P.cutoff_size n hn
  cutoff_loc := by
    rw [hα, hξ]
    have h := P.cutoff_loc n hn
    simpa only [KSParams.theta] using h
  cutoff_tail := by rw [hα, hΔ, hξ]; exact P.cutoff_tail n hn
  budget := by
    rw [hα, hΔ, hξ, hεa]
    have h : 2 * P.α * P.β * P.Δ + 4 * P.ξ ≤ P.εa := P.comparison_budget.trans P.budget_le_εa
    exact_mod_cast h

/-- The Gibbs law on `𝒵` gives `Bᶜ` the mass of `𝒵 \ B`. -/
private lemma gibbs_compl_eq {Z0 B : Set (E m)} (hZ0 : MeasurableSet Z0) (hB : MeasurableSet B)
    (s : E m → ℝ)
    (h0 : densityNormalizer (volume.restrict Z0) (fun z => ENNReal.ofReal (Real.exp (s z))) ≠ 0)
    (htop : densityNormalizer (volume.restrict Z0) (fun z => ENNReal.ofReal (Real.exp (s z))) ≠ ∞) :
    (gibbsLaw (volume.restrict Z0) s h0 htop : Measure (E m)) Bᶜ =
      (gibbsLaw (volume.restrict Z0) s h0 htop : Measure (E m)) (Z0 \ B) := by
  unfold gibbsLaw
  rw [normalizedDensity_apply _ _ _ _ _ hB.compl, normalizedDensity_apply _ _ _ _ _ (hZ0.diff hB),
    Measure.restrict_restrict hB.compl, Measure.restrict_restrict (hZ0.diff hB)]
  have hset : Bᶜ ∩ Z0 = (Z0 \ B) ∩ Z0 := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]
    tauto
  rw [hset]

/-- Lemma A.26's tail in the form `gibbsLaw(B̂ᶜ) ≤ e^{-9n}` used by `KSCompare`. -/
private lemma tail_real {D : ComponentData m n} {Z0 : Set (E m)} {β : ℝ} (hL : D.Localized Z0 β)
    (hZ0 : MeasurableSet Z0)
    (h0 : densityNormalizer (volume.restrict Z0)
      (fun z => ENNReal.ofReal (Real.exp ((n : ℝ) * β * D.F z))) ≠ 0)
    (htop : densityNormalizer (volume.restrict Z0)
      (fun z => ENNReal.ofReal (Real.exp ((n : ℝ) * β * D.F z))) ≠ ∞) :
    (gibbsLaw (volume.restrict Z0) (fun z => (n : ℝ) * β * D.F z) h0 htop : Measure (E m)).real
      (closedBall D.c D.ρ)ᶜ ≤ Real.exp (-9 * n) := by
  rw [measureReal_def, gibbs_compl_eq hZ0 measurableSet_closedBall]
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (hL.tail h0 htop)

/-- Binding a probability law with a Markov kernel gives a probability law. -/
private lemma bind_isProbability' {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (K : ProbabilityTheory.Kernel X Y)
    [IsMarkovKernel K] : IsProbabilityMeasure (μ.bind K) := by
  constructor
  rw [Measure.bind_apply MeasurableSet.univ K.measurable.aemeasurable]
  simp [measure_univ]

/-- The RIP law of the sketches is carried by the RIP sketches. -/
private lemma ripLaw_ae {Sk : Type} [Fintype Sk] [Nonempty Sk] [MeasurableSpace Sk]
    [MeasurableSingletonClass Sk] (rip : Sk → Prop) (hex : ∃ T, rip T) :
    ∀ᵐ t ∂(ripLaw rip).toMeasure, rip t := by
  classical
  rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff _ (Set.toFinite _).measurableSet,
    Set.disjoint_left]
  intro t ht hnt
  apply hnt
  unfold ripLaw at ht
  split_ifs at ht with h
  · rw [PMF.mem_support_uniformOfFinset_iff] at ht
    exact (Finset.mem_filter.mp ht).2
  · exfalso
    obtain ⟨T, hT⟩ := hex
    exact h ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩⟩

/-- The (A.50) RIP bound `P(rip) ≥ 1 - e^{-12n}` with `n ≥ 1` gives an RIP sketch. -/
private lemma exists_rip_of_prob {Sk : Type} [Fintype Sk] [Nonempty Sk] {rip : Sk → Prop}
    (hn : 1 ≤ n)
    (hrip : 1 - Real.exp (-12 * n) ≤ KSMain.eventProb (KSA37.sketchLaw Sk) {T | rip T}) :
    ∃ T, rip T := by
  by_contra h
  push Not at h
  have hempty : {T | rip T} = (∅ : Set Sk) := by
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact h T
  rw [hempty] at hrip
  have h0 : KSMain.eventProb (KSA37.sketchLaw Sk) ∅ = 0 := by simp [KSMain.eventProb]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlt : Real.exp (-12 * n) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- Integration against a law dominated setwise by `c` times another. -/
private lemma lintegral_le_of_real_le {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ A, MeasurableSet A → P.real A ≤ c * Q.real A) (f : X → ℝ≥0∞) :
    ∫⁻ x, f x ∂P ≤ ENNReal.ofReal c * ∫⁻ x, f x ∂Q := by
  have hle : P ≤ ENNReal.ofReal c • Q := by
    rw [Measure.le_iff]
    intro A hA
    rw [Measure.smul_apply, smul_eq_mul, ← ENNReal.ofReal_toReal (measure_ne_top P A),
      ← ENNReal.ofReal_toReal (measure_ne_top Q A), ← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal (h A hA)
  calc ∫⁻ x, f x ∂P ≤ ∫⁻ x, f x ∂(ENNReal.ofReal c • Q) := lintegral_mono' hle le_rfl
    _ = ENNReal.ofReal c * ∫⁻ x, f x ∂Q := by rw [lintegral_smul_measure, smul_eq_mul]

/-- Integration against the powered component law is integration of its density. -/
private lemma lintegral_poweredComponentLaw {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (α : ℝ) (J : Bool → X → ℝ) (h0 : densityNormalizer μ (poweredDensity α J) ≠ 0)
    (h1 : densityNormalizer μ (poweredDensity α J) ≠ ∞)
    (hm : AEMeasurable (normalizedValue μ (poweredDensity α J)) μ) {f : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) :
    ∫⁻ x, f x ∂(poweredComponentLaw μ α J h0 h1 : Measure X) =
      ∫⁻ x, normalizedValue μ (poweredDensity α J) x * f x ∂μ := by
  have e : (poweredComponentLaw μ α J h0 h1 : Measure X) =
      μ.withDensity (normalizedValue μ (poweredDensity α J)) :=
    normalizedDensity_eq_withDensity μ _ h0 h1
  rw [e, lintegral_withDensity_eq_lintegral_mul₀ hm hf]
  rfl

end Params

/-! ## 4. (A.54): the envelope `P̄_G ≤ K_n V_n` -/

section Envelope

open PurePrivacy1694.KSA37 SBM1694FiniteWalk PurePrivacy1694.KS.FiniteRepair

variable {n : ℕ} {Sk Tp : Type} [Fintype Sk] [Nonempty Sk] [Fintype Tp] [Nonempty Tp]
  (I : A37Inputs n Sk Tp)

/-- **(A.54)**: on every certified graph, `P̄_G(x) ≤ K_n V_n(x)` with `K_n = 4e^{b_σ n + 2ξ}` and
`V_n` the rounded reference of (A.53), by `KSCompare.comparison_envelope` (Lemmas 8.16, 8.17,
8.21) with `hpbar_A42`, `KSField.Pbar_eq_density`, `gaussRef_round_eq` and
`KSRefSim.refReject_paper`. -/
theorem henv_A54 (hPre : PrekopaMarginal) {m : ℕ} {β σ Cσ ζ ϑ Wout : ℝ}
    (D : KSMain.Graph n → Sk → ComponentData m n) (rip : Sk → Prop)
    (hP : FieldParams I β σ ζ ϑ) (hE : EnvParams I β σ) (hCσ : 0 < Cσ)
    (hA28 : I.A28Spec (logJOf β σ Cσ D) rip ζ ϑ Wout)
    {Z0 : Set (E m)} (hZc : IsCompact Z0) (hZv : volume Z0 ≠ 0)
    (hD : ∀ G, I.certified G → ∀ T, rip T → (D G T).Valid β σ I.R)
    (hL : ∀ G, I.certified G → ∀ T, rip T → (D G T).Localized Z0 β)
    (hex : ∃ T, rip T) {G : KSMain.Graph n} (hG : I.certified G) (x : Fin n → Bool) :
    mass (Pbar I (logJOf β σ Cσ D) ζ rip G) x ≤ I.Kn * mass I.refLabelLaw x := by
  classical
  let _ : MeasurableSpace Sk := ⊤
  have : MeasurableSingletonClass Sk := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  obtain ⟨T₀, hT₀⟩ := hex
  let sel : Sk → Sk := fun t => if rip t then t else T₀
  have hsel : ∀ t, rip (sel t) := fun t => by
    by_cases h : rip t
    · simp only [sel, if_pos h]; exact h
    · simp only [sel, if_neg h]; exact hT₀
  have hsel_eq : ∀ t, rip t → sel t = t := fun t h => if_pos h
  have hn : 1 ≤ n := hP.one_le_n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ := hP.σ_pos
  have hR := I.R_pos
  have hα := hE.α_pos
  have hZm : MeasurableSet Z0 := hZc.measurableSet
  -- the latent data of the sketch `sel t`
  have hDv : ∀ t, (D G (sel t)).Valid β σ I.R := fun t => hD G hG _ (hsel t)
  have hLv : ∀ t, (D G (sel t)).Localized Z0 β := fun t => hL G hG _ (hsel t)
  have hcs : ∀ t, Continuous (fun z => (n : ℝ) * β * (D G (sel t)).F z) :=
    fun t => continuous_const.mul (hLv t).contF
  have hZ0' : ∀ t, densityNormalizer (volume.restrict Z0)
      (fun z => ENNReal.ofReal (Real.exp ((n : ℝ) * β * (D G (sel t)).F z))) ≠ 0 :=
    fun t => KSLocal.gibbs_normalizer_ne_zero Z0 hZc hZv _ (hcs t).continuousOn
  have hZt' : ∀ t, densityNormalizer (volume.restrict Z0)
      (fun z => ENNReal.ofReal (Real.exp ((n : ℝ) * β * (D G (sel t)).F z))) ≠ ∞ :=
    fun t => KSLocal.gibbs_normalizer_ne_top Z0 hZc _ (hcs t).continuousOn
  -- a unit vector and the decoder `φ`
  obtain ⟨e0, he0⟩ : ∃ e : E n, ‖e‖ = 1 := ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩
  let φ : Sk → E m → E n := fun t z =>
    if z ∈ closedBall (D G (sel t)).c (D G (sel t)).ρ then (D G (sel t)).u z else e0
  have hφ : ∀ t z, ‖φ t z‖ = 1 := fun t z => by
    by_cases hz : z ∈ closedBall (D G (sel t)).c (D G (sel t)).ρ
    · simp only [φ, if_pos hz]; exact (hDv t).unit z hz
    · simp only [φ, if_neg hz]; exact he0
  have hφu : ∀ t, ∀ z ∈ closedBall (D G (sel t)).c (D G (sel t)).ρ,
      φ t z = (D G (sel t)).u z ∨ φ t z = -(D G (sel t)).u z :=
    fun t z hz => Or.inl (if_pos hz)
  have hum : ∀ t, AEMeasurable (D G (sel t)).u
      ((volume.restrict Z0).restrict (closedBall (D G (sel t)).c (D G (sel t)).ρ)) :=
    fun t => ((hDv t).contDiff.continuousOn.mono (hDv t).ball_sub).aemeasurable
      measurableSet_closedBall
  -- the output measure
  have hfin : IsFiniteMeasure (volume.restrict (closedBall (0 : E n) I.R)) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hμ0 : volume.restrict (closedBall (0 : E n) I.R) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]; exact (measure_closedBall_pos volume 0 hR).ne'
  have hball : ∀ᵐ y ∂(volume.restrict (closedBall (0 : E n) I.R)), ‖y‖ ≤ I.R :=
    (ae_restrict_mem measurableSet_closedBall).mono fun y hy => mem_closedBall_zero_iff.mp hy
  -- the margins
  have hκ0 : (0 : ℝ) ≤ (n : ℝ) / σ ^ 2 := by positivity
  have hsmall : Real.exp (-9 * n) ≤ 1 / 2 := by
    have h1 := hE.cutoff_size
    have h2 : 0 ≤ Real.exp (2 * β * I.Δ) * Real.exp (-9 * n) := by positivity
    nlinarith
  have hη : Real.exp (-9 * n) < 1 := by linarith
  have hθ : Real.exp (-9 * n) * Real.exp (2 * ((n : ℝ) / σ ^ 2) * I.R) ≤
      2 * Real.exp (-9 * n / 2) * (1 - Real.exp (-9 * n)) := by
    have h1 : 2 * ((n : ℝ) / σ ^ 2) * I.R ≤ 9 * n / 2 := by
      have h2 := hE.scale_one
      have e : 2 * ((n : ℝ) / σ ^ 2) * I.R = n * (2 * I.R / σ ^ 2) := by ring
      rw [e]
      nlinarith
    calc Real.exp (-9 * n) * Real.exp (2 * ((n : ℝ) / σ ^ 2) * I.R)
        ≤ Real.exp (-9 * n) * Real.exp (9 * n / 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) (Real.exp_pos _).le
      _ = Real.exp (-9 * n / 2) := by rw [← Real.exp_add]; ring_nf
      _ = 2 * Real.exp (-9 * n / 2) * (1 / 2) := by ring
      _ ≤ 2 * Real.exp (-9 * n / 2) * (1 - Real.exp (-9 * n)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hutil : Real.exp I.ξ * (2 : ℝ) ^ (1 - I.α) * (1 + 2 * Real.exp (-9 * n / 2)) ^ I.α ≤
      2 * Real.exp (2 * I.ξ) := by
    have h1 : (2 : ℝ) ^ (1 - I.α) ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by linarith : 1 - I.α ≤ 1)
      simpa using this
    have h2 : (1 + 2 * Real.exp (-9 * n / 2)) ^ I.α ≤ Real.exp I.ξ := by
      rw [Real.rpow_def_of_pos (by positivity)]
      apply Real.exp_le_exp.mpr
      linarith [hE.cutoff_loc, mul_comm (Real.log (1 + 2 * Real.exp (-9 * n / 2))) I.α]
    calc Real.exp I.ξ * (2 : ℝ) ^ (1 - I.α) * (1 + 2 * Real.exp (-9 * n / 2)) ^ I.α
        ≤ Real.exp I.ξ * 2 * Real.exp I.ξ :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) h2
            (by positivity) (by positivity)
      _ = 2 * Real.exp (2 * I.ξ) := by
          rw [show 2 * I.ξ = I.ξ + I.ξ by ring, Real.exp_add]; ring
  have hbσ : I.α * ((n : ℝ) / σ ^ 2) * I.R = I.bσ * n := by
    rw [hE.bσ_eq]; field_simp
  -- the reference law (A.53)
  have hv : 0 < I.v := by rw [hE.v_eq]; positivity
  have hακ : I.α * ((n : ℝ) / σ ^ 2) = 1 / I.v := by rw [hE.v_eq]; field_simp
  have hrE := KSRefSim.refReject_paper hn hα hR hE.radius
  rw [← hE.v_eq, ← hE.Kref_eq] at hrE
  have hp0 : KSRefSim.gaussLaw n I.v (closedBall (0 : E n) I.R) ≠ 0 := by
    intro h0
    have h1 := hrE.2.1
    rw [h0, tsub_zero, one_pow, ENNReal.toReal_one] at h1
    have : Real.exp (-(12 * (n : ℝ))) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hcondP : IsProbabilityMeasure ((KSRefSim.gaussLaw n I.v)[|closedBall (0 : E n) I.R]) :=
    cond_isProbabilityMeasure hp0
  have hM0P : IsProbabilityMeasure
      (((KSRefSim.gaussLaw n I.v)[|closedBall (0 : E n) I.R]).bind (KSWalkSim.roundKernel I.Mr)) :=
    bind_isProbability' _ _
  set V0 : PMF (Fin n → Bool) := (((KSRefSim.gaussLaw n I.v)[|closedBall (0 : E n) I.R]).bind
      (KSWalkSim.roundKernel I.Mr)).toPMF with hV0_def
  set U : PMF (Fin n → Bool) := (KSWalkSim.roundKernel I.Mr (0 : E n)).toPMF with hU_def
  set rE := (1 - KSRefSim.gaussLaw n I.v (closedBall (0 : E n) I.R)) ^ I.Kref with hrE_def
  have hr0 : 0 ≤ rE.toReal := ENNReal.toReal_nonneg
  have hr : rE.toReal ≤ 1 / 2 := hrE.2.2
  have hV0 : ∀ x, V0 x = ∫⁻ y, normalizedValue (volume.restrict (closedBall (0 : E n) I.R))
      (referenceDensity I.α ((n : ℝ) / σ ^ 2)) y * roundPMF I.Mr y x
      ∂(volume.restrict (closedBall (0 : E n) I.R)) := by
    intro x
    rw [hV0_def, Measure.toPMF_apply]
    exact gaussRef_round_eq hv hα.le hακ x
  -- the representation of `P̄_G` and (A.42)
  have hPrep : ∀ x, Pbar I (logJOf β σ Cσ D) ζ rip G x = ∫⁻ t, ∫⁻ y,
      ENNReal.ofReal (pbarSym I (logJOf β σ Cσ D) ζ G (sel t) y) * roundPMF I.Mr y x
        ∂(volume.restrict (closedBall (0 : E n) I.R)) ∂(ripLaw rip).toMeasure := by
    intro x
    rw [Pbar_eq_density I hPre D rip hP hCσ hE.Mr_pos hA28 hD ⟨T₀, hT₀⟩ hG x]
    refine lintegral_congr_ae ?_
    filter_upwards [ripLaw_ae rip ⟨T₀, hT₀⟩] with t ht
    rw [hsel_eq t ht]
  have hpbar : ∀ t (y : E n), ‖y‖ ≤ I.R → pbarSym I (logJOf β σ Cσ D) ζ G (sel t) y ≤
      Real.exp I.ξ * symDensity (volume.restrict (closedBall (0 : E n) I.R)) (volume.restrict Z0)
        I.α ((n : ℝ) / σ ^ 2) (fun z => (n : ℝ) * β * (D G (sel t)).F z)
        (closedBall (D G (sel t)).c (D G (sel t)).ρ) (D G (sel t)).u y := by
    intro t y hy
    have h1 := hpbar_A42 I hPre D rip hP hCσ hA28 hD
      (fun G' hG' T' hT' => (hL G' hG' T' hT').ball_sub) hG (hsel t) y hy
    have h2 : 0 ≤ symDensity (volume.restrict (closedBall (0 : E n) I.R)) (volume.restrict Z0)
        I.α ((n : ℝ) / σ ^ 2) (fun z => (n : ℝ) * β * (D G (sel t)).F z)
        (closedBall (D G (sel t)).c (D G (sel t)).ρ) (D G (sel t)).u y := ENNReal.toReal_nonneg
    exact h1.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith [I.ξ_nonneg])) h2)
  have key := comparison_envelope (Ω := Fin n → Bool) ((ripLaw rip).toMeasure)
    (volume.restrict Z0) (fun t z => (n : ℝ) * β * (D G (sel t)).F z)
    (fun t => (hcs t).measurable) hZ0' hZt'
    (fun t => closedBall (D G (sel t)).c (D G (sel t)).ρ) (fun _ => measurableSet_closedBall)
    (fun t => (D G (sel t)).u) φ hum (fun t => (hDv t).unit) hφ hφu n hκ0 hα.le
    (by linarith [hP.α_le_half]) (fun t => tail_real (hLv t) hZm _ _) hη hθ hutil hbσ
    (volume.restrict (closedBall (0 : E n) I.R)) hμ0 hball
    (fun t y => pbarSym I (logJOf β σ Cσ D) ζ G (sel t) y) hpbar (roundPMF I.Mr)
    (Pbar I (logJOf β σ Cσ D) ζ rip G) V0 U hPrep hV0 rE.toReal hr0 hr x
  have hrE1 : rE ≤ 1 := pow_le_one₀ zero_le tsub_le_self
  have hmix : ∀ h1, mass (mixtureLaw rE.toReal hr0 h1 V0 U) x = mass I.refLabelLaw x := by
    intro h1
    rw [mixtureLaw_mass]
    have hm : I.refLabelLaw x =
        (1 - rE) * (((KSRefSim.gaussLaw n I.v)[|closedBall (0 : E n) I.R]).bind
          (KSWalkSim.roundKernel I.Mr)) {x} + rE * (KSWalkSim.roundKernel I.Mr (0 : E n)) {x} := by
      rw [A37Inputs.refLabelLaw, Measure.toPMF_apply, A37Inputs.refLabelMeasure,
        KSRefSim.refLabelLaw_eq_mixture, Measure.add_apply, Measure.smul_apply,
        Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    simp only [mass]
    rw [hm, hV0_def, hU_def, Measure.toPMF_apply, Measure.toPMF_apply,
      ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_sub_of_le hrE1 ENNReal.one_ne_top, ENNReal.toReal_one]
  rw [hmix] at key
  exact key

end Envelope

/-! ## 5. P7: privacy of the comparison family -/

section Privacy

open PurePrivacy1694.KSA37

variable {n : ℕ} {Sk Tp : Type} [Fintype Sk] [Nonempty Sk] [Fintype Tp] [Nonempty Tp]
  (I : A37Inputs n Sk Tp)

/-- The per-sketch step of P7: Lemma 8.15 for one RIP sketch (setwise, for the symmetrized
powered laws of two adjacent certified graphs), sandwiched by (A.42) at `e^{±ξ/8}`, gives the
rounded comparison densities the factor `e^{ξ/8 + ε + ξ/8}`. -/
private lemma rounded_compare (hPre : PrekopaMarginal) {m : ℕ} {β σ Cσ ζ ϑ Wout : ℝ}
    (D : KSMain.Graph n → Sk → ComponentData m n) (rip : Sk → Prop)
    (hP : FieldParams I β σ ζ ϑ) (hCσ : 0 < Cσ)
    (hA28 : I.A28Spec (logJOf β σ Cσ D) rip ζ ϑ Wout) {Z0 : Set (E m)}
    {G G' : KSMain.Graph n} (hG : I.certified G) (hG' : I.certified G') {T : Sk} (hT : rip T)
    (hD : (D G T).Valid β σ I.R) (hD' : (D G' T).Valid β σ I.R)
    (hsub : closedBall (D G T).c (D G T).ρ ⊆ Z0) (hsub' : closedBall (D G' T).c (D G' T).ρ ⊆ Z0)
    {ε : ℝ}
    (h01 : densityNormalizer (volume.restrict (closedBall (0 : E n) I.R))
      (poweredDensity I.α (component (volume.restrict Z0) ((n : ℝ) / σ ^ 2)
        (fun z => (n : ℝ) * β * (D G T).F z) (closedBall (D G T).c (D G T).ρ) (D G T).u)) ≠ 0)
    (h11 : densityNormalizer (volume.restrict (closedBall (0 : E n) I.R))
      (poweredDensity I.α (component (volume.restrict Z0) ((n : ℝ) / σ ^ 2)
        (fun z => (n : ℝ) * β * (D G T).F z) (closedBall (D G T).c (D G T).ρ) (D G T).u)) ≠ ∞)
    (h02 : densityNormalizer (volume.restrict (closedBall (0 : E n) I.R))
      (poweredDensity I.α (component (volume.restrict Z0) ((n : ℝ) / σ ^ 2)
        (fun z => (n : ℝ) * β * (D G' T).F z) (closedBall (D G' T).c (D G' T).ρ) (D G' T).u)) ≠ 0)
    (h12 : densityNormalizer (volume.restrict (closedBall (0 : E n) I.R))
      (poweredDensity I.α (component (volume.restrict Z0) ((n : ℝ) / σ ^ 2)
        (fun z => (n : ℝ) * β * (D G' T).F z) (closedBall (D G' T).c (D G' T).ρ) (D G' T).u)) ≠ ∞)
    (hlaw : ∀ A, MeasurableSet A →
      (poweredComponentLaw (volume.restrict (closedBall (0 : E n) I.R)) I.α
        (component (volume.restrict Z0) ((n : ℝ) / σ ^ 2) (fun z => (n : ℝ) * β * (D G T).F z)
          (closedBall (D G T).c (D G T).ρ) (D G T).u) h01 h11 : Measure (E n)).real A ≤
      Real.exp ε * (poweredComponentLaw (volume.restrict (closedBall (0 : E n) I.R)) I.α
        (component (volume.restrict Z0) ((n : ℝ) / σ ^ 2) (fun z => (n : ℝ) * β * (D G' T).F z)
          (closedBall (D G' T).c (D G' T).ρ) (D G' T).u) h02 h12 : Measure (E n)).real A)
    (x : Fin n → Bool) :
    ∫⁻ y, ENNReal.ofReal (pbarSym I (logJOf β σ Cσ D) ζ G T y) * roundPMF I.Mr y x
        ∂(volume.restrict (closedBall (0 : E n) I.R)) ≤
      ENNReal.ofReal (Real.exp (I.ξ / 8 + ε + I.ξ / 8)) *
        ∫⁻ y, ENNReal.ofReal (pbarSym I (logJOf β σ Cσ D) ζ G' T y) * roundPMF I.Mr y x
          ∂(volume.restrict (closedBall (0 : E n) I.R)) := by
  have hσ := hP.σ_pos
  have hR := I.R_pos
  have hν : (volume.restrict Z0).restrict (closedBall (D G T).c (D G T).ρ) =
      volume.restrict (closedBall (D G T).c (D G T).ρ) := Measure.restrict_restrict_of_subset hsub
  have hν' : (volume.restrict Z0).restrict (closedBall (D G' T).c (D G' T).ρ) =
      volume.restrict (closedBall (D G' T).c (D G' T).ρ) :=
    Measure.restrict_restrict_of_subset hsub'
  have hball : ∀ᵐ y ∂(volume.restrict (closedBall (0 : E n) I.R)), ‖y‖ ≤ I.R :=
    (ae_restrict_mem measurableSet_closedBall).mono fun y hy => mem_closedBall_zero_iff.mp hy
  have hhm : Measurable (fun y => roundPMF I.Mr y x) := by
    have e : (fun y => roundPMF I.Mr y x) = fun y => KSWalkSim.roundKernel I.Mr y {x} := by
      funext y
      rw [roundPMF, Measure.toPMF_apply]
    rw [e]
    exact (KSWalkSim.roundKernel I.Mr).measurable_coe (measurableSet_singleton x)
  have hcmp := lintegral_le_of_real_le _ _ (Real.exp_pos ε).le hlaw (fun y => roundPMF I.Mr y x)
  rw [lintegral_poweredComponentLaw _ _ _ _ _
      (aemeasurable_normalizedValue hD hσ hR.le hν _) hhm.aemeasurable,
    lintegral_poweredComponentLaw _ _ _ _ _
      (aemeasurable_normalizedValue hD' hσ hR.le hν' _) hhm.aemeasurable] at hcmp
  have hup : ∀ᵐ y ∂(volume.restrict (closedBall (0 : E n) I.R)),
      ENNReal.ofReal (pbarSym I (logJOf β σ Cσ D) ζ G T y) * roundPMF I.Mr y x ≤
        ENNReal.ofReal (Real.exp (I.ξ / 8)) *
          (normalizedValue (volume.restrict (closedBall (0 : E n) I.R))
            (poweredDensity I.α (component (volume.restrict Z0) ((n : ℝ) / σ ^ 2)
              (fun z => (n : ℝ) * β * (D G T).F z) (closedBall (D G T).c (D G T).ρ) (D G T).u))
            y * roundPMF I.Mr y x) := by
    filter_upwards [hball] with y hy
    have h1 := (pbarSym_symDensity I hPre D rip hP hCσ hA28 hG hT hD hν hy).1
    rw [← mul_assoc, ← ofReal_symDensity hD hσ hR hν, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h1) _
  have hlo : ∀ᵐ y ∂(volume.restrict (closedBall (0 : E n) I.R)),
      normalizedValue (volume.restrict (closedBall (0 : E n) I.R))
          (poweredDensity I.α (component (volume.restrict Z0) ((n : ℝ) / σ ^ 2)
            (fun z => (n : ℝ) * β * (D G' T).F z) (closedBall (D G' T).c (D G' T).ρ) (D G' T).u))
          y * roundPMF I.Mr y x ≤
        ENNReal.ofReal (Real.exp (I.ξ / 8)) *
          (ENNReal.ofReal (pbarSym I (logJOf β σ Cσ D) ζ G' T y) * roundPMF I.Mr y x) := by
    filter_upwards [hball] with y hy
    have h1 := (pbarSym_symDensity I hPre D rip hP hCσ hA28 hG' hT hD' hν' hy).2
    have h2 : symDensity (volume.restrict (closedBall (0 : E n) I.R)) (volume.restrict Z0) I.α
        ((n : ℝ) / σ ^ 2) (fun z => (n : ℝ) * β * (D G' T).F z)
        (closedBall (D G' T).c (D G' T).ρ) (D G' T).u y ≤
          Real.exp (I.ξ / 8) * pbarSym I (logJOf β σ Cσ D) ζ G' T y := by
      have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (I.ξ / 8)).le
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h3
    rw [← mul_assoc, ← ofReal_symDensity hD' hσ hR hν', ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h2) _
  calc ∫⁻ y, ENNReal.ofReal (pbarSym I (logJOf β σ Cσ D) ζ G T y) * roundPMF I.Mr y x
        ∂(volume.restrict (closedBall (0 : E n) I.R))
      ≤ ∫⁻ y, ENNReal.ofReal (Real.exp (I.ξ / 8)) *
          (normalizedValue (volume.restrict (closedBall (0 : E n) I.R))
            (poweredDensity I.α (component (volume.restrict Z0) ((n : ℝ) / σ ^ 2)
              (fun z => (n : ℝ) * β * (D G T).F z) (closedBall (D G T).c (D G T).ρ) (D G T).u))
            y * roundPMF I.Mr y x) ∂(volume.restrict (closedBall (0 : E n) I.R)) :=
        lintegral_mono_ae hup
    _ = ENNReal.ofReal (Real.exp (I.ξ / 8)) *
          ∫⁻ y, normalizedValue (volume.restrict (closedBall (0 : E n) I.R))
            (poweredDensity I.α (component (volume.restrict Z0) ((n : ℝ) / σ ^ 2)
              (fun z => (n : ℝ) * β * (D G T).F z) (closedBall (D G T).c (D G T).ρ) (D G T).u))
            y * roundPMF I.Mr y x ∂(volume.restrict (closedBall (0 : E n) I.R)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (I.ξ / 8)) * (ENNReal.ofReal (Real.exp ε) *
          ∫⁻ y, normalizedValue (volume.restrict (closedBall (0 : E n) I.R))
            (poweredDensity I.α (component (volume.restrict Z0) ((n : ℝ) / σ ^ 2)
              (fun z => (n : ℝ) * β * (D G' T).F z) (closedBall (D G' T).c (D G' T).ρ)
              (D G' T).u)) y * roundPMF I.Mr y x ∂(volume.restrict (closedBall (0 : E n) I.R))) :=
        mul_le_mul_right hcmp _
    _ ≤ ENNReal.ofReal (Real.exp (I.ξ / 8)) * (ENNReal.ofReal (Real.exp ε) *
          ∫⁻ y, ENNReal.ofReal (Real.exp (I.ξ / 8)) *
            (ENNReal.ofReal (pbarSym I (logJOf β σ Cσ D) ζ G' T y) * roundPMF I.Mr y x)
            ∂(volume.restrict (closedBall (0 : E n) I.R))) :=
        mul_le_mul_right (mul_le_mul_right (lintegral_mono_ae hlo) _) _
    _ = ENNReal.ofReal (Real.exp (I.ξ / 8 + ε + I.ξ / 8)) *
          ∫⁻ y, ENNReal.ofReal (pbarSym I (logJOf β σ Cσ D) ζ G' T y) * roundPMF I.Mr y x
            ∂(volume.restrict (closedBall (0 : E n) I.R)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
          ← Real.exp_add, ← Real.exp_add]

/-- **P7: privacy of the comparison family**: `P̄` is `ε_a`-private on adjacent certified graphs,
by Lemma 8.15 (`KSCompare.lemma8_15_normalized`) on the rational balls of each RIP sketch,
(A.42) at `e^{±ξ/8}`, averaging over the graph-independent RIP law, and
`ε_i + 2ξ + ξ/4 ≤ ε_i + 4ξ ≤ ε_a`. -/
theorem hPbar_P7 (hPre : PrekopaMarginal) {m : ℕ} {β σ Cσ ζ ϑ Wout : ℝ}
    (D : KSMain.Graph n → Sk → ComponentData m n) (rip : Sk → Prop)
    (hP : FieldParams I β σ ζ ϑ) (hE : EnvParams I β σ) (hCσ : 0 < Cσ)
    (hA28 : I.A28Spec (logJOf β σ Cσ D) rip ζ ϑ Wout)
    {Z0 : Set (E m)} (hZc : IsCompact Z0) (hZv : volume Z0 ≠ 0)
    (Op : Sk → E m → E n →L[ℝ] E n)
    (hOp : ∀ T z, ((Op T z : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n).IsSymmetric) {g : ℝ} (hg : 0 < g)
    (hD : ∀ G, I.certified G → ∀ T, rip T → (D G T).Valid β σ I.R)
    (hL : ∀ G, I.certified G → ∀ T, rip T → (D G T).Localized Z0 β)
    (heig : ∀ G, I.certified G → ∀ T, rip T → ∀ z ∈ closedBall (D G T).c (D G T).ρ,
      IsGappedTopEigvec (Op T z) g ((D G T).u z))
    (hsens : ∀ G G', I.certified G → I.certified G' → KSMain.EdgeAdjacent G G' → ∀ T, rip T →
      ∀ z, |(D G T).F z - (D G' T).F z| ≤ (I.Δ : ℝ) / n)
    (hex : ∃ T, rip T) :
    SBM.Gated.PureDP (fun d d' : {G : KSMain.Graph n // I.certified G} =>
      KSMain.EdgeAdjacent d.val d'.val) (fun d => Pbar I (logJOf β σ Cσ D) ζ rip d.val) I.εa := by
  classical
  let _ : MeasurableSpace Sk := ⊤
  have : MeasurableSingletonClass Sk := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hn : 1 ≤ n := hP.one_le_n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ := hP.σ_pos
  have hR := I.R_pos
  have hα := hE.α_pos
  have hβ := hP.β_nonneg
  have hZm : MeasurableSet Z0 := hZc.measurableSet
  have hξ := I.ξ_nonneg
  have hfin : IsFiniteMeasure (volume.restrict (closedBall (0 : E n) I.R)) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hμ0 : volume.restrict (closedBall (0 : E n) I.R) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]; exact (measure_closedBall_pos volume 0 hR).ne'
  have hball : ∀ᵐ y ∂(volume.restrict (closedBall (0 : E n) I.R)), ‖y‖ ≤ I.R :=
    (ae_restrict_mem measurableSet_closedBall).mono fun y hy => mem_closedBall_zero_iff.mp hy
  set c : ℝ := β * (I.Δ : ℝ) with hc_def
  have hc2 : 2 * β * (I.Δ : ℝ) = 2 * c := by rw [hc_def]; ring
  set ε815 : ℝ := 2 * I.α * c +
    2 * I.α * Real.log (1 + 2 * Real.exp (2 * c) * Real.exp (-9 * n / 2)) with hε815
  have hsize : (1 + Real.exp (2 * c)) * Real.exp (-9 * n) ≤ 1 / 2 := by
    have h1 := hE.cutoff_size
    rwa [hc2] at h1
  have hR2 : 2 * ((n : ℝ) / σ ^ 2) * I.R ≤ 9 * n / 2 := by
    have h2 := hE.scale_one
    have e : 2 * ((n : ℝ) / σ ^ 2) * I.R = n * (2 * I.R / σ ^ 2) := by ring
    rw [e]
    nlinarith
  -- the per-sketch bound
  have hT : ∀ T, rip T → ∀ G G', I.certified G → I.certified G' → KSMain.EdgeAdjacent G G' →
      ∀ x : Fin n → Bool,
        ∫⁻ y, ENNReal.ofReal (pbarSym I (logJOf β σ Cσ D) ζ G T y) * roundPMF I.Mr y x
            ∂(volume.restrict (closedBall (0 : E n) I.R)) ≤
          ENNReal.ofReal (Real.exp (I.ξ / 8 + ε815 + I.ξ / 8)) *
            ∫⁻ y, ENNReal.ofReal (pbarSym I (logJOf β σ Cσ D) ζ G' T y) * roundPMF I.Mr y x
              ∂(volume.restrict (closedBall (0 : E n) I.R)) := by
    intro T hTr G G' hG hG' hadj x
    have hcs : ∀ d : {G : KSMain.Graph n // I.certified G},
        Continuous (fun z => (n : ℝ) * β * (D d.val T).F z) :=
      fun d => continuous_const.mul (hL d.val d.prop T hTr).contF
    have hZ0 : ∀ d : {G : KSMain.Graph n // I.certified G}, densityNormalizer (volume.restrict Z0)
        (fun z => ENNReal.ofReal (Real.exp ((n : ℝ) * β * (D d.val T).F z))) ≠ 0 :=
      fun d => KSLocal.gibbs_normalizer_ne_zero Z0 hZc hZv _ (hcs d).continuousOn
    have hZt : ∀ d : {G : KSMain.Graph n // I.certified G}, densityNormalizer (volume.restrict Z0)
        (fun z => ENNReal.ofReal (Real.exp ((n : ℝ) * β * (D d.val T).F z))) ≠ ∞ :=
      fun d => KSLocal.gibbs_normalizer_ne_top Z0 hZc _ (hcs d).continuousOn
    have hsens' : ∀ d d' : {G : KSMain.Graph n // I.certified G},
        KSMain.EdgeAdjacent d.val d'.val → ∀ z,
          |(n : ℝ) * β * (D d.val T).F z - (n : ℝ) * β * (D d'.val T).F z| ≤ c := by
      intro d d' had z
      have h1 := hsens d.val d'.val d.prop d'.prop had T hTr z
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      calc (n : ℝ) * β * |(D d.val T).F z - (D d'.val T).F z|
          ≤ (n : ℝ) * β * ((I.Δ : ℝ) / n) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = c := by rw [hc_def]; field_simp
    have h815 := lemma8_15_normalized
      (fun d d' : {G : KSMain.Graph n // I.certified G} => KSMain.EdgeAdjacent d.val d'.val)
      (volume.restrict Z0) (fun d z => (n : ℝ) * β * (D d.val T).F z) hZ0 hZt n c
      (Real.exp (-9 * n)) ((n : ℝ) / σ ^ 2) I.R I.α (by positivity) hα.le hsens'
      (fun d => closedBall (D d.val T).c (D d.val T).ρ) (fun _ => measurableSet_closedBall)
      (fun _ => convex_closedBall _ _) (fun d => tail_real (hL d.val d.prop T hTr) hZm _ _)
      le_rfl hsize hR2 (Op T) (hOp T) hg (fun d => (D d.val T).u)
      (fun d => (hD d.val d.prop T hTr).contDiff.continuousOn.mono
        (hD d.val d.prop T hTr).ball_sub)
      (fun d => heig d.val d.prop T hTr) (volume.restrict (closedBall (0 : E n) I.R)) hμ0 hball
    have hlaw := h815 ⟨G, hG⟩ ⟨G', hG'⟩ hadj
    exact rounded_compare I hPre D rip hP hCσ hA28 hG hG' hTr (hD G hG T hTr) (hD G' hG' T hTr)
      (hL G hG T hTr).ball_sub (hL G' hG' T hTr).ball_sub _ _ _ _ (fun A hA => hlaw A hA) x
  -- the budget
  have hbudget : I.ξ / 8 + ε815 + I.ξ / 8 ≤ I.εa := by
    have h1 := hE.cutoff_tail
    rw [hc2] at h1
    have h2 := hE.budget
    have e : 2 * I.α * β * (I.Δ : ℝ) = 2 * I.α * c := by rw [hc_def]; ring
    rw [e] at h2
    rw [hε815]
    linarith
  -- averaging over the RIP sketches
  unfold SBM.Gated.PureDP
  apply SBM.finite_pureDP_of_atom_inequality
  rintro ⟨G, hG⟩ ⟨G', hG'⟩ hadj x
  have hbound : Pbar I (logJOf β σ Cσ D) ζ rip G x ≤
      ENNReal.ofReal (Real.exp (I.ξ / 8 + ε815 + I.ξ / 8)) *
        Pbar I (logJOf β σ Cσ D) ζ rip G' x := by
    rw [Pbar_eq_density I hPre D rip hP hCσ hE.Mr_pos hA28 hD hex hG x,
      Pbar_eq_density I hPre D rip hP hCσ hE.Mr_pos hA28 hD hex hG' x,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ripLaw_ae rip hex] with T hTr
    exact hT T hTr G G' hG hG' hadj x
  show SBM.Gated.atom (Pbar I (logJOf β σ Cσ D) ζ rip G) x ≤
    Real.exp I.εa * SBM.Gated.atom (Pbar I (logJOf β σ Cσ D) ζ rip G') x
  unfold SBM.Gated.atom
  calc (Pbar I (logJOf β σ Cσ D) ζ rip G x).toReal
      ≤ (ENNReal.ofReal (Real.exp (I.ξ / 8 + ε815 + I.ξ / 8)) *
          Pbar I (logJOf β σ Cσ D) ζ rip G' x).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)) hbound
    _ = Real.exp (I.ξ / 8 + ε815 + I.ξ / 8) * (Pbar I (logJOf β σ Cσ D) ζ rip G' x).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    _ ≤ Real.exp I.εa * (Pbar I (logJOf β σ Cσ D) ζ rip G' x).toReal :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hbudget) ENNReal.toReal_nonneg

end Privacy

/-! ## 6. Privacy of Algorithm A.37 with (A.50), (A.54) and P7 discharged -/

section Closure

open PurePrivacy1694.KSA37 SBM1694FiniteWalk PurePrivacy1694KSCertifiedDepth
  PurePrivacy1694.KSCached

variable {n : ℕ} {Sk Tp : Type} [Fintype Sk] [Nonempty Sk] [Fintype Tp] [Nonempty Tp]
  {I : A37Inputs n Sk Tp}

/-- **Privacy of Algorithm A.37 with `hTVin`, `henv`, `hPbar` discharged**:
`KSField.a37Law_private_of_cachedField` with (A.54) from `henv_A54` and P7 from `hPbar_P7`. -/
theorem a37Law_private_closed {C : ℝ} (hC0 : 0 < C) (hC : WalkConstant C)
    (hPre : PrekopaMarginal) {m : ℕ} {β σ Cσ ζ ϑ Wout : ℝ}
    (D : KSMain.Graph n → Sk → ComponentData m n) (rip : Sk → Prop)
    (hP : FieldParams I β σ ζ ϑ) (hWk : WalkParams I C σ) (hE : EnvParams I β σ) (hCσ : 0 < Cσ)
    (hA28 : I.A28Spec (logJOf β σ Cσ D) rip ζ ϑ Wout)
    {Z0 : Set (E m)} (hZc : IsCompact Z0) (hZv : volume Z0 ≠ 0)
    (Op : Sk → E m → E n →L[ℝ] E n)
    (hOp : ∀ T z, ((Op T z : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n).IsSymmetric) {g : ℝ} (hg : 0 < g)
    (hD : ∀ G, I.certified G → ∀ T, rip T → (D G T).Valid β σ I.R)
    (hL : ∀ G, I.certified G → ∀ T, rip T → (D G T).Localized Z0 β)
    (heig : ∀ G, I.certified G → ∀ T, rip T → ∀ z ∈ closedBall (D G T).c (D G T).ρ,
      IsGappedTopEigvec (Op T z) g ((D G T).u z))
    (hsens : ∀ G G', I.certified G → I.certified G' → KSMain.EdgeAdjacent G G' → ∀ T, rip T →
      ∀ z, |(D G T).F z - (D G' T).F z| ≤ (I.Δ : ℝ) / n)
    (hrip : 1 - Real.exp (-12 * n) ≤ KSMain.eventProb (sketchLaw Sk) {T | rip T})
    (F : A37Finite I) (cutoff q0 : ℕ) (ε : ℝ) (V W : KSMain.Graph n → ℝ)
    (hA35 : F.A35Holds) (hA24 : I.A24Spec V W)
    (hV : ∀ G G', KSMain.EdgeAdjacent G G' → |V G - V G'| ≤ ((guard n I.Δ : ℚ) : ℝ))
    (hW : ∀ G G', KSMain.EdgeAdjacent G G' → |W G - W G'| ≤ ((guard n I.Δ : ℚ) : ℝ))
    (hεa : I.εa ≤ I.εp) (hb1 : I.εp + I.s ≤ 1) (hq0 : 2 / (I.εp + I.s) ≤ (q0 : ℝ))
    (hweight : cutoff ≤ n → KS.repairWeight n q0 ≤ 1 / 2) (hε : 2 * (I.εp + I.s) ≤ ε) :
    KSMain.PureDP KSMain.EdgeAdjacent ε (F.a37Law cutoff q0) := by
  have hex := exists_rip_of_prob hP.one_le_n hrip
  have hεa0 : 0 ≤ I.εa := by
    have h1 := hE.budget
    have hα := hE.α_pos
    have hβ := hP.β_nonneg
    have hΔ : (0 : ℝ) < I.Δ := by exact_mod_cast I.Δ_pos
    have h2 : 0 ≤ 2 * I.α * β * (I.Δ : ℝ) := by positivity
    linarith [I.ξ_nonneg]
  exact a37Law_private_of_cachedField hC0 hC hPre D rip hP hWk hCσ hA28 hD hrip F cutoff q0 ε V W
    hA35 hA24 hV hW (fun G hG x => henv_A54 I hPre D rip hP hE hCσ hA28 hZc hZv hD hL hex hG x)
    (hPbar_P7 I hPre D rip hP hE hCσ hA28 hZc hZv Op hOp hg hD hL heig hsens hex)
    hεa0 hεa hb1 hq0 hweight hε

open KS1694ActualUsefulGraph PurePrivacy1694KSScoreSensitivity in
/-- **Privacy of the dyadic Algorithm A.37**: `a37Law_private_closed` for `KSA37.dyadicFinite I`
(Lemma A.35 by `KSA37.dyadicFinite_A35`) and the exact optima of (A.23) for a certificate matrix
`Q` of edge sensitivity `L` (`hV`, `hW` by `KSA37.a37_hV_hW`). -/
theorem a37Law_private_closed_dyadic {C : ℝ} (hC0 : 0 < C) (hC : WalkConstant C)
    (hPre : PrekopaMarginal) {m : ℕ} {β σ Cσ ζ ϑ Wout : ℝ}
    (D : KSMain.Graph n → Sk → ComponentData m n) (rip : Sk → Prop)
    (hP : FieldParams I β σ ζ ϑ) (hWk : WalkParams I C σ) (hE : EnvParams I β σ) (hCσ : 0 < Cσ)
    (hA28 : I.A28Spec (logJOf β σ Cσ D) rip ζ ϑ Wout)
    {Z0 : Set (E m)} (hZc : IsCompact Z0) (hZv : volume Z0 ≠ 0)
    (Op : Sk → E m → E n →L[ℝ] E n)
    (hOp : ∀ T z, ((Op T z : E n →L[ℝ] E n) : E n →ₗ[ℝ] E n).IsSymmetric) {g : ℝ} (hg : 0 < g)
    (hD : ∀ G, I.certified G → ∀ T, rip T → (D G T).Valid β σ I.R)
    (hL : ∀ G, I.certified G → ∀ T, rip T → (D G T).Localized Z0 β)
    (heig : ∀ G, I.certified G → ∀ T, rip T → ∀ z ∈ closedBall (D G T).c (D G T).ρ,
      IsGappedTopEigvec (Op T z) g ((D G T).u z))
    (hsens : ∀ G G', I.certified G → I.certified G' → KSMain.EdgeAdjacent G G' → ∀ T, rip T →
      ∀ z, |(D G T).F z - (D G' T).F z| ≤ (I.Δ : ℝ) / n)
    (hrip : 1 - Real.exp (-12 * n) ≤ KSMain.eventProb (sketchLaw Sk) {T | rip T})
    (Q : KSMain.Graph n → Matrix (Fin n) (Fin n) ℝ) (Γ L : ℚ) (hΔ : I.Δ = Γ * L) (hΓ : 0 ≤ Γ)
    (ηs νs : ℝ)
    (hQ : ∀ G G', KSMain.EdgeAdjacent G G' → entrywiseL1 (Q G - Q G') ≤ (L : ℝ))
    (hA24 : I.A24Spec (fun G => value (Γ : ℝ) ηs (Q G)) (fun G => cappedValue (Γ : ℝ) νs ηs (Q G)))
    (cutoff q0 : ℕ) (ε : ℝ)
    (hεa : I.εa ≤ I.εp) (hb1 : I.εp + I.s ≤ 1) (hq0 : 2 / (I.εp + I.s) ≤ (q0 : ℝ))
    (hweight : cutoff ≤ n → KS.repairWeight n q0 ≤ 1 / 2) (hε : 2 * (I.εp + I.s) ≤ ε) :
    KSMain.PureDP KSMain.EdgeAdjacent ε ((dyadicFinite I).a37Law cutoff q0) := by
  have hv : 0 < I.v := by
    rw [hE.v_eq]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hP.one_le_n
    have := hE.α_pos
    have := hP.σ_pos
    positivity
  have hVW := a37_hV_hW I Γ L hΔ hΓ ηs νs Q hQ
  exact a37Law_private_closed hC0 hC hPre D rip hP hWk hE hCσ hA28 hZc hZv Op hOp hg hD hL heig
    hsens hrip (dyadicFinite I) cutoff q0 ε _ _
    (dyadicFinite_A35 I hP.one_le_n hP.hy_pos hE.Mr_pos hv) hA24 hVW.1 hVW.2
    hεa hb1 hq0 hweight hε

end Closure

end

end PurePrivacy1694.KSField
