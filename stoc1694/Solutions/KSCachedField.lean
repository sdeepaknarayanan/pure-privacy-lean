import Solutions.KSAlgorithmLaw
import Solutions.KSCachedWalk
import Solutions.KSLemma8_14

set_option autoImplicit false

/-!
# The cached log-integral field and the cached comparison sampler ((A.39)–(A.43), Lemma A.29, (A.50))

Source: STOC 2027 submission 1694, Appendix A.4.5: the reduced component (A.36), "A finite cached
field" (A.39)–(A.40), the ideal comparison walk (A.41), Lemma A.29 "The cached comparison sampler"
(printed p.239) with (A.42) and its proof ((A.43), the symmetrization); and Appendix A.4.7, (A.50)
(printed p.247).

This file connects the Lemma A.28 oracle accuracy (`KSA37.A37Inputs.A28Spec`) to the abstract
Lemma A.29 of `KSCachedWalk` (`CachedSetting`, `cachedLaw_tv`), and from there to the hypothesis
`hTVin` ((A.50)) of `KSA37.a37Law_private_of_comparison`.

## 1. Deterministic comparison (A.39)–(A.40)

* `ComponentHyp J R L₀`: positivity of `J` on `B(0, R + 1)`, log-concavity of its extension by
  zero, and the `L₀`-Lipschitz bound for `log J` there. `componentHyp_J` derives it from
  Lemma 8.14 (`KSLogConcave.lemma8_14_marginal`, with the cited `PrekopaMarginal`, and
  `lemma8_14_logLipschitz`) with `L₀ = κ (R + 2)/σ²`.
* `target J α R`: the positive powered component `p⁺ = (J⁺)^α 1_{ℬ_R} / ∫_{ℬ_R} (J⁺)^α` of (A.36),
  written with `(J⁺)^α = exp (α log J⁺)` (`target_eq_rpow`). It is log-concave
  (`target_logConcave`), integrable with integral one, positive exactly on `ℬ_R`, and `log p⁺` is
  `α L₀`-Lipschitz on `ℬ_R` (`target_lipschitz`; `α L₀ = L_y` of (A.39)).
* `fieldWeight_compare`: if every cache value at a grid point of `B(0, R + 1)` is within `ζ` of
  `log C_σ + log J`, and `α ζ + α L₀ h √n / 2 ≤ ξ'`, then the walk weight
  `w(y) = exp(α L(κ y)) 1_{ℬ_R}(y)` satisfies `e^{-ξ'} p⁺ ≤ c w ≤ e^{ξ'} p⁺` everywhere.
  The cache key moves a point by at most `h √n / 2` (`norm_gridPt_cacheKey_sub_le`).
  `budget_A39`: with `ζ = ξ/32`, `α ≤ 1/2` and the mesh (A.39), `ξ' = ξ/16` works;
  `mesh_A39`: `h_y ≤ 1/n` keeps `κ(y)` in `B(0, R + 1)`.

## 2. The `CachedSetting`

* `Tapes I`: tape assignments on the key cube (`A37Inputs.keyBox`), a finite type with the
  discrete σ-algebra; `cacheLaw_eq_map`: `A37Inputs.cacheLaw` is the uniform law on `Tapes I`
  extended by the fixed default (`extend`). `cacheMeasure I` is that uniform law.
* `accEvent`: the accurate-field event `𝓔`; `accEvent_compl_le`: the union bound
  `ν(𝓔ᶜ) ≤ |key cube| · ϑ` from `A28Spec` (the tape at one key is uniform, `uniform_coord`).
* `ComponentData`, `ComponentData.Valid`: the data `B̂ = B(c, ρ)`, `u`, `K`, `F`, `a` of one graph
  and sketch, and the hypotheses of Lemma 8.14 on them (conclusions of Lemmas 8.13 and A.26).
  `logJOf` is the exact `log J⁺_{G,T} = log (C_σ J)`.
* `FieldParams`, `WalkParams`: the public-parameter facts of (A.19), (A.39), (A.41) and A.4.5.
* `cachedSetting_A29`: for a certified graph and an RIP sketch with valid data, the
  `CachedSetting (cacheMeasure I) n R L_y (ξ/16) (|key cube| ϑ) p⁺ w 𝓔` of `KSCachedWalk`.

## 3. Lemma A.29 for the algorithm's walk and (A.50)

* `lemmaA29_cached`: the field-averaged walk law is within `2^{-20n}/4 + 2^{-20n}/4` of
  `p̄⁺_{G,T} = ν(𝓔)⁻¹ ∫_𝓔 p⁺_ω dν` on every measurable set.
* `lemmaA29_A42`: (A.42) in setwise form: the law of `S · Y` is within `2^{-20n}/2` of
  `p̄_{G,T} = sym p̄⁺_{G,T}`, and `e^{-ξ/8} p^sym ≤ p̄ ≤ e^{ξ/8} p^sym` on every measurable set
  (`2 · ξ/16 = ξ/8`, the constant of (A.43)).
* `eventClose_bind_markov`: a common Markov kernel preserves event closeness (layer cake);
  hence the rounded laws are close (`totalVariation_posLawT_le`; `posLawT_toMeasure` identifies
  the per-sketch label law of `A37Inputs.posLaw` with the rounded `KSCached.cachedLaw`).
* `Pbar`: the explicit comparison family `P̄_G`: rounded comparison laws averaged over the RIP
  sketches (`ripLaw`, uniform on RIP sketches), symmetrized on labels.
* `hTVin_A50`: `TV(compLaw G, P̄_G) ≤ e^{-12n} + 2^{-20n}/2 ≤ e^{-10n}` for every certified `G`
  (`totalVariation_sketch_rip`: the RIP failure probability is the TV between the sketch law
  and the RIP law; `totalVariation_symLabelPMF_le`; `a50_arith`). `hTVin_A50_of_LV07` takes the
  constant from the cited [LV07] results; `rip_prob_of_RandomSignRIP` gives the RIP hypothesis
  with `e^{-12n}` from the cited [CP11] bound. `a37Law_private_of_cachedField` is
  `KSA37.a37Law_private_of_comparison` with `hTVin` discharged.

## 4. The density form of (A.42) and the representation of `P̄_G`

* `roundKernel_neg`: the rounding kernel (A.46) commutes with `y ↦ -y` (labels flip).
* `avgDensity`: the density `p̄⁺(y) = Σ_ω ν(ω | 𝓔) w_ω(y)/∫ w_ω` of the averaged comparison law;
  `avgLaw_eq_withDensity`; `avgDensity_compare`: `e^{-2ξ'} f ≤ p̄⁺ ≤ e^{2ξ'} f` pointwise for every
  `CachedSetting` with tolerance `ξ'` on a finite field space.
* `pbarSym`: `p̄_{G,T}(y) = (p̄⁺(y) + p̄⁺(-y))/2`; `pbarSym_compare`: (A.42) pointwise,
  `e^{-ξ/8} p^sym ≤ p̄_{G,T} ≤ e^{ξ/8} p^sym` with `p^sym(y) = (p⁺(y) + p⁺(-y))/2`.
* `Pbar_eq_density`: `P̄_G(x) = ∫ ∫_{ℬ_R} p̄_{G,T}(y) ρ(y)(x) dy dπ(T)`, the form of the hypothesis
  `hP` of `KSCompare.comparison_envelope` (with `ρ = roundPMF`, `π` the RIP law of the sketches).
  Not done here: the identification of `p^sym` with `KSCompare.symDensity` for the latent data
  of Lemma 8.15, which turns `pbarSym_compare` into `hpbar`.

## Deviations from the paper

* The comparison tolerance in `CachedSetting` is `ξ/16`, so the averaged comparison law is within
  `e^{±ξ/8}` of `p^sym` (the paper's (A.43) constant), stronger than the `e^{±ξ}` of (A.42).
* `P̄_G` is symmetrized on labels, as `compLaw` is. By `roundKernel_neg` it is the rounding of the
  symmetric `p̄_{G,T}` (`Pbar_eq_density`).
* The RIP hypothesis is stated for an abstract predicate `rip` on the sketch type, as
  `1 - e^{-12n} ≤ P(rip)`; `rip_prob_of_RandomSignRIP` supplies it for the sign sketches.
-/

open MeasureTheory ProbabilityTheory Metric
open scoped ENNReal BigOperators

namespace PurePrivacy1694.KSField

open PurePrivacy1694.Cited PurePrivacy1694.BallWalk PurePrivacy1694.KSCached

noncomputable section

/-! ## 1. The target density and the deterministic comparison (A.39)–(A.40) -/

section Target

variable {n : ℕ}

open scoped Classical in
/-- The conclusions of Lemma 8.14 and of the regularity bound after it, for a component
`J : ℝⁿ → ℝ` on the enlarged ball `B(0, R + 1)`: positivity, log-concavity of the extension by
zero, and the `L₀`-Lipschitz bound for `log J` (in the paper `L₀ = n (R + 2)/σ²`). -/
structure ComponentHyp (J : E n → ℝ) (R L₀ : ℝ) : Prop where
  pos : ∀ y ∈ closedBall (0 : E n) (R + 1), 0 < J y
  logConcave : LogConcave fun y => if y ∈ closedBall (0 : E n) (R + 1) then J y else 0
  lip : ∀ y ∈ closedBall (0 : E n) (R + 1), ∀ y' ∈ closedBall (0 : E n) (R + 1),
    |Real.log (J y) - Real.log (J y')| ≤ L₀ * ‖y - y'‖

/-- The normalizer `∫_{ℬ_R} (J⁺)^α` of the positive powered component, with
`(J⁺)^α = exp (α log J⁺)`. -/
def targetNorm (J : E n → ℝ) (α R : ℝ) : ℝ :=
  ∫ y in closedBall (0 : E n) R, Real.exp (α * Real.log (J y))

/-- The positive powered component `p⁺ = (J⁺)^α 1_{ℬ_R} / ∫_{ℬ_R} (J⁺)^α` of (A.36), the target of
the cached walk. -/
def target (J : E n → ℝ) (α R : ℝ) : E n → ℝ :=
  (closedBall (0 : E n) R).indicator fun y => Real.exp (α * Real.log (J y)) / targetNorm J α R

private lemma ball_subset {R : ℝ} : closedBall (0 : E n) R ⊆ closedBall (0 : E n) (R + 1) :=
  closedBall_subset_closedBall (by linarith)

/-- On a convex set where a log-concave function is positive, its logarithm is concave. -/
private lemma concaveOn_log_of_logConcave {S : Set (E n)} (hS : Convex ℝ S) {g : E n → ℝ}
    (hg : LogConcave g) (hpos : ∀ y ∈ S, 0 < g y) :
    ConcaveOn ℝ S fun y => Real.log (g y) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab => ?_⟩
  have hb' : b = 1 - a := by linarith
  have hx0 := hpos x hx
  have hy0 := hpos y hy
  have key := hg.2 x y a ha (by linarith)
  rw [← hb'] at key
  have hxa := Real.rpow_pos_of_pos hx0 a
  have hyb := Real.rpow_pos_of_pos hy0 b
  have hl := Real.log_le_log (mul_pos hxa hyb) key
  rw [Real.log_mul hxa.ne' hyb.ne', Real.log_rpow hx0, Real.log_rpow hy0] at hl
  simpa only [smul_eq_mul] using hl

/-- `exp φ`, extended by zero off a convex set where `φ` is concave, is log-concave. -/
private lemma logConcave_indicator_exp {T : Set (E n)} {φ : E n → ℝ} (hφ : ConcaveOn ℝ T φ) :
    LogConcave (T.indicator fun x => Real.exp (φ x)) := by
  have hnn : ∀ x, 0 ≤ T.indicator (fun x => Real.exp (φ x)) x :=
    fun x => Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) x
  refine ⟨hnn, fun x y α h0 h1 => ?_⟩
  by_cases hx : x ∈ T
  · by_cases hy : y ∈ T
    · have hmem : α • x + (1 - α) • y ∈ T := hφ.1 hx hy h0 (by linarith) (by ring)
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy, Set.indicator_of_mem hmem,
        ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hc := hφ.2 hx hy h0 (by linarith : 0 ≤ 1 - α) (by ring)
      simp only [smul_eq_mul] at hc
      linarith [mul_comm (φ x) α, mul_comm (φ y) (1 - α)]
    · rw [Set.indicator_of_notMem hy]
      rcases eq_or_lt_of_le h1 with h | h
      · subst h
        simp
      · rw [Real.zero_rpow (by linarith), mul_zero]
        exact hnn _
  · rw [Set.indicator_of_notMem hx]
    rcases eq_or_lt_of_le h0 with h | h
    · subst h
      simp
    · rw [Real.zero_rpow h.ne', zero_mul]
      exact hnn _

variable {J : E n → ℝ} {R L₀ : ℝ}

private lemma continuousOn_logJ (hJ : ComponentHyp J R L₀) (hL : 0 ≤ L₀) :
    ContinuousOn (fun y => Real.log (J y)) (closedBall (0 : E n) (R + 1)) := by
  have h : LipschitzOnWith (Real.toNNReal L₀) (fun y => Real.log (J y))
      (closedBall (0 : E n) (R + 1)) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hL]
    exact hJ.lip x hx y hy
  exact h.continuousOn

private lemma continuousOn_expPow (hJ : ComponentHyp J R L₀) (hL : 0 ≤ L₀) (α : ℝ) :
    ContinuousOn (fun y => Real.exp (α * Real.log (J y))) (closedBall (0 : E n) R) :=
  (continuousOn_const.mul ((continuousOn_logJ hJ hL).mono ball_subset)).rexp

private lemma integrableOn_expPow (hJ : ComponentHyp J R L₀) (hL : 0 ≤ L₀) (α : ℝ) :
    IntegrableOn (fun y => Real.exp (α * Real.log (J y))) (closedBall (0 : E n) R) :=
  (continuousOn_expPow hJ hL α).integrableOn_compact (isCompact_closedBall _ _)

/-- The normalizer of the positive powered component is positive. -/
theorem targetNorm_pos (hJ : ComponentHyp J R L₀) (hL : 0 ≤ L₀) (hR : 0 < R) (α : ℝ) :
    0 < targetNorm J α R := by
  unfold targetNorm
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) (integrableOn_expPow hJ hL α)]
  have hsupp : Function.support (fun y : E n => Real.exp (α * Real.log (J y))) = Set.univ :=
    Set.eq_univ_of_forall fun _ => (Real.exp_pos _).ne'
  rw [hsupp, Set.univ_inter]
  exact measure_closedBall_pos volume 0 hR

private lemma target_of_mem {α : ℝ} {y : E n} (hy : y ∈ closedBall (0 : E n) R) :
    target J α R y = Real.exp (α * Real.log (J y)) / targetNorm J α R := by
  rw [target, Set.indicator_of_mem hy]

private lemma target_of_notMem {α : ℝ} {y : E n} (hy : y ∉ closedBall (0 : E n) R) :
    target J α R y = 0 := by
  rw [target, Set.indicator_of_notMem hy]

/-- On `ℬ_R` the target is `(J⁺)^α / ∫_{ℬ_R} (J⁺)^α`, the density `p⁺` of (A.36). -/
theorem target_eq_rpow (hJ : ComponentHyp J R L₀) (α : ℝ) {y : E n}
    (hy : y ∈ closedBall (0 : E n) R) :
    target J α R y = J y ^ α / targetNorm J α R := by
  rw [target_of_mem hy, Real.rpow_def_of_pos (hJ.pos y (ball_subset hy)), mul_comm]

/-- **The target is log-concave** (Lemma 8.14 through `ComponentHyp.logConcave`). -/
theorem target_logConcave (hJ : ComponentHyp J R L₀) (hL : 0 ≤ L₀) (hR : 0 < R) {α : ℝ}
    (hα : 0 ≤ α) : LogConcave (target J α R) := by
  classical
  have hZ := targetNorm_pos hJ hL hR α
  set S1 := closedBall (0 : E n) (R + 1)
  have hext : ConcaveOn ℝ S1 fun y => Real.log (if y ∈ S1 then J y else 0) :=
    concaveOn_log_of_logConcave (convex_closedBall _ _) hJ.logConcave
      (fun y hy => by rw [if_pos hy]; exact hJ.pos y hy)
  have hlog : ConcaveOn ℝ S1 fun y => Real.log (J y) :=
    hext.congr fun y hy => by simp only [if_pos hy]
  have hφ : ConcaveOn ℝ (closedBall (0 : E n) R)
      fun y => α * Real.log (J y) - Real.log (targetNorm J α R) := by
    have h1 := ((hlog.subset ball_subset (convex_closedBall _ _)).smul hα).add
      (concaveOn_const (-Real.log (targetNorm J α R)) (convex_closedBall (0 : E n) R))
    refine h1.congr fun y _ => ?_
    simp only [Pi.add_apply, smul_eq_mul]
    ring
  have heq : target J α R = (closedBall (0 : E n) R).indicator
      fun y => Real.exp (α * Real.log (J y) - Real.log (targetNorm J α R)) := by
    funext y
    by_cases hy : y ∈ closedBall (0 : E n) R
    · rw [target_of_mem hy, Set.indicator_of_mem hy, Real.exp_sub, Real.exp_log hZ]
    · rw [target_of_notMem hy, Set.indicator_of_notMem hy]
  rw [heq]
  exact logConcave_indicator_exp hφ

/-- The target is nonnegative. -/
theorem target_nonneg (α : ℝ) (y : E n) : 0 ≤ target J α R y := by
  unfold target
  refine Set.indicator_nonneg (fun y _ => div_nonneg (Real.exp_pos _).le ?_) y
  exact setIntegral_nonneg measurableSet_closedBall fun _ _ => (Real.exp_pos _).le

/-- The target is integrable. -/
theorem target_integrable (hJ : ComponentHyp J R L₀) (hL : 0 ≤ L₀) (α : ℝ) :
    Integrable (target J α R) := by
  unfold target
  exact (integrable_indicator_iff measurableSet_closedBall).mpr
    (((continuousOn_expPow hJ hL α).div_const _).integrableOn_compact (isCompact_closedBall _ _))

/-- The target is a probability density. -/
theorem target_integral (hJ : ComponentHyp J R L₀) (hL : 0 ≤ L₀) (hR : 0 < R) (α : ℝ) :
    ∫ y, target J α R y = 1 := by
  have hZ := targetNorm_pos hJ hL hR α
  unfold target
  rw [integral_indicator measurableSet_closedBall, integral_div]
  exact div_self hZ.ne'

/-- The target is positive exactly on `ℬ_R`. -/
theorem target_support (hJ : ComponentHyp J R L₀) (hL : 0 ≤ L₀) (hR : 0 < R) (α : ℝ) :
    {y | 0 < target J α R y} = closedBall (0 : E n) R := by
  have hZ := targetNorm_pos hJ hL hR α
  ext y
  change 0 < target J α R y ↔ y ∈ closedBall (0 : E n) R
  constructor
  · intro h
    by_contra hy
    rw [target_of_notMem hy] at h
    exact lt_irrefl _ h
  · intro hy
    rw [target_of_mem hy]
    exact div_pos (Real.exp_pos _) hZ

/-- **Regularity of the target.** `log p⁺` is `α L₀`-Lipschitz on `ℬ_R`; in the paper
`α L₀ = α n (R + 2)/σ² = L_y` (A.39). -/
theorem target_lipschitz (hJ : ComponentHyp J R L₀) (hL : 0 ≤ L₀) (hR : 0 < R) {α : ℝ}
    (hα : 0 ≤ α) :
    ∀ x ∈ closedBall (0 : E n) R, ∀ y ∈ closedBall (0 : E n) R,
      |Real.log (target J α R x) - Real.log (target J α R y)| ≤ α * L₀ * dist x y := by
  have hZ := targetNorm_pos hJ hL hR α
  intro x hx y hy
  rw [target_of_mem hx, target_of_mem hy, Real.log_div (Real.exp_pos _).ne' hZ.ne',
    Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp, Real.log_exp, dist_eq_norm]
  have e : α * Real.log (J x) - Real.log (targetNorm J α R) -
      (α * Real.log (J y) - Real.log (targetNorm J α R)) =
      α * (Real.log (J x) - Real.log (J y)) := by ring
  rw [e, abs_mul, abs_of_nonneg hα, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hJ.lip x (ball_subset hx) y (ball_subset hy)) hα

/-! ### The cache key -/

/-- The grid point `h g` of a cache key `g` (the point `κ(y) = h_y · cacheKey(y)` of (A.39)). -/
def gridPt (h : ℝ) (g : Fin n → ℤ) : E n := WithLp.toLp 2 fun i => h * g i

/-- **The cache key moves a point by at most `h √n / 2`** (nearest-point rounding in each
coordinate; the paper uses the weaker `h √n`). -/
theorem norm_gridPt_cacheKey_sub_le {h : ℝ} (hh : 0 < h) (y : E n) :
    ‖gridPt h (KSWalkSim.cacheKey h y) - y‖ ≤ h * Real.sqrt n / 2 := by
  have hcoord : ∀ i, |h * (round (y i / h) : ℝ) - y i| ≤ h / 2 := by
    intro i
    have hr := abs_sub_round (y i / h)
    have e : h * (round (y i / h) : ℝ) - y i = -(h * (y i / h - round (y i / h))) := by
      field_simp
      ring
    rw [e, abs_neg, abs_mul, abs_of_pos hh]
    calc h * |y i / h - round (y i / h)| ≤ h * (1 / 2) := mul_le_mul_of_nonneg_left hr hh.le
      _ = h / 2 := by ring
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i, ‖(gridPt h (KSWalkSim.cacheKey h y) - y).ofLp i‖ ^ 2 ≤
      (n : ℝ) * (h / 2) ^ 2 := by
    calc ∑ i, ‖(gridPt h (KSWalkSim.cacheKey h y) - y).ofLp i‖ ^ 2
        ≤ ∑ _i : Fin n, (h / 2) ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          have hi := hcoord i
          have e : (gridPt h (KSWalkSim.cacheKey h y) - y).ofLp i =
              h * (round (y i / h) : ℝ) - y i := by
            simp [gridPt, KSWalkSim.cacheKey]
          rw [e, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hi 2
      _ = (n : ℝ) * (h / 2) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc Real.sqrt (∑ i, ‖(gridPt h (KSWalkSim.cacheKey h y) - y).ofLp i‖ ^ 2)
      ≤ Real.sqrt ((n : ℝ) * (h / 2) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = h * Real.sqrt n / 2 := by
        rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (by linarith)]
        ring

/-! ### The comparison of the cached weight with the target -/

/-- **(A.39)–(A.40), deterministic comparison.** Let every cache value `Lv g` at a grid point
`h g ∈ B(0, R + 1)` be within `ζ` of `b + log J(h g)` (the accurate-field event; `b = log C_σ`
in the paper). If `α ζ + α L₀ h √n / 2 ≤ ξ`, then the walk weight
`w(y) = exp(α Lv(κ y)) 1_{ℬ_R}(y)` satisfies `e^{-ξ} p⁺ ≤ c w ≤ e^{ξ} p⁺` everywhere, with
`c = e^{-α b} / ∫_{ℬ_R} (J⁺)^α`. -/
theorem fieldWeight_compare (hJ : ComponentHyp J R L₀) (hL : 0 ≤ L₀) (hR : 0 < R)
    {α ζ h ξ b : ℝ} (hα : 0 ≤ α) (hh : 0 < h) (hh1 : h * Real.sqrt n / 2 ≤ 1)
    (hbud : α * ζ + α * L₀ * (h * Real.sqrt n / 2) ≤ ξ) (Lv : (Fin n → ℤ) → ℝ)
    (hacc : ∀ g, ‖gridPt h g‖ ≤ R + 1 → |Lv g - (b + Real.log (J (gridPt h g)))| ≤ ζ)
    (x : E n) :
    Real.exp (-ξ) * target J α R x ≤
        Real.exp (-(α * b)) / targetNorm J α R *
          KSWalkSim.fieldWeight (fun g => α * Lv g) h R x ∧
      Real.exp (-(α * b)) / targetNorm J α R *
          KSWalkSim.fieldWeight (fun g => α * Lv g) h R x ≤
        Real.exp ξ * target J α R x := by
  have hZ := targetNorm_pos hJ hL hR α
  by_cases hx : x ∈ closedBall (0 : E n) R
  · set g := KSWalkSim.cacheKey h x with hg
    have hd := norm_gridPt_cacheKey_sub_le hh x
    rw [← hg] at hd
    have hxn : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp hx
    have hgn : ‖gridPt h g‖ ≤ R + 1 := by
      calc ‖gridPt h g‖ = ‖(gridPt h g - x) + x‖ := by rw [sub_add_cancel]
        _ ≤ ‖gridPt h g - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ R + 1 := by linarith
    have hx1 : x ∈ closedBall (0 : E n) (R + 1) := mem_closedBall_zero_iff.mpr (by linarith)
    have hg1 : gridPt h g ∈ closedBall (0 : E n) (R + 1) := mem_closedBall_zero_iff.mpr hgn
    have hlip := hJ.lip _ hg1 x hx1
    have hac := hacc g hgn
    set D := α * Lv g - α * b - α * Real.log (J x) with hDdef
    have hD : |D| ≤ ξ := by
      have e : D = α * (Lv g - (b + Real.log (J (gridPt h g)))) +
          α * (Real.log (J (gridPt h g)) - Real.log (J x)) := by
        rw [hDdef]
        ring
      rw [e]
      calc |α * (Lv g - (b + Real.log (J (gridPt h g)))) +
            α * (Real.log (J (gridPt h g)) - Real.log (J x))|
          ≤ |α * (Lv g - (b + Real.log (J (gridPt h g))))| +
              |α * (Real.log (J (gridPt h g)) - Real.log (J x))| := abs_add_le _ _
        _ = α * |Lv g - (b + Real.log (J (gridPt h g)))| +
              α * |Real.log (J (gridPt h g)) - Real.log (J x)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hα]
        _ ≤ α * ζ + α * (L₀ * (h * Real.sqrt n / 2)) := by
            gcongr
            exact hlip.trans (mul_le_mul_of_nonneg_left hd hL)
        _ ≤ ξ := by linarith [hbud]
    have hw : KSWalkSim.fieldWeight (fun g => α * Lv g) h R x = Real.exp (α * Lv g) := by
      rw [KSWalkSim.fieldWeight, Set.indicator_of_mem hx]
    have hcw : Real.exp (-(α * b)) / targetNorm J α R *
        KSWalkSim.fieldWeight (fun g => α * Lv g) h R x = target J α R x * Real.exp D := by
      rw [hw, target_of_mem hx, div_mul_eq_mul_div, div_mul_eq_mul_div, ← Real.exp_add,
        ← Real.exp_add]
      congr 2
      rw [hDdef]
      ring
    have ht0 : 0 ≤ target J α R x := target_nonneg α x
    rw [hcw]
    obtain ⟨hD1, hD2⟩ := abs_le.mp hD
    constructor
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hD1) ht0
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hD2) ht0
  · rw [target_of_notMem hx, KSWalkSim.fieldWeight, Set.indicator_of_notMem hx]
    simp

/-- **The budget (A.39).** With `ζ = ξ/32` (the accuracy of the cached estimates), `α ≤ 1/2`,
`L_y = α L₀` and `h_y ≤ ξ / (64 (1 + L_y) n)`, the error `α ζ + L_y h_y √n / 2` is at most
`ξ/16`. -/
theorem budget_A39 {n : ℕ} (hn : 1 ≤ n) {α ζ L₀ h ξ : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1 / 2)
    (hξ : 0 ≤ ξ) (hζ : ζ = ξ / 32) (hL : 0 ≤ L₀) (hh0 : 0 < h)
    (hh : h ≤ ξ / (64 * (1 + α * L₀) * n)) :
    α * ζ + α * L₀ * (h * Real.sqrt n / 2) ≤ ξ / 16 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set Ly := α * L₀ with hLy
  have hLy0 : 0 ≤ Ly := mul_nonneg hα0 hL
  have hsq : Real.sqrt n ≤ n := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hsq0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hpos : 0 < 64 * (1 + Ly) * n := by positivity
  have h1 : h * (64 * (1 + Ly) * n) ≤ ξ := (le_div_iff₀ hpos).mp hh
  have h2 : Ly * (h * Real.sqrt n) ≤ (1 + Ly) * (h * n) := by
    have a1 : h * Real.sqrt n ≤ h * n := mul_le_mul_of_nonneg_left hsq hh0.le
    have a2 : 0 ≤ h * Real.sqrt n := mul_nonneg hh0.le hsq0
    nlinarith
  have h3 : α * ζ ≤ ξ / 64 := by
    rw [hζ]
    nlinarith
  have h4 : Ly * (h * Real.sqrt n / 2) ≤ ξ / 128 := by
    have : Ly * (h * Real.sqrt n / 2) = Ly * (h * Real.sqrt n) / 2 := by ring
    rw [this]
    nlinarith
  linarith

/-- The mesh condition `h_y ≤ 1/n` of (A.39) gives `h_y √n / 2 ≤ 1`, so `κ(y) ∈ B(0, R + 1)` for
`y ∈ ℬ_R`. -/
theorem mesh_A39 {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh0 : 0 < h) (hh : h ≤ 1 / n) :
    h * Real.sqrt n / 2 ≤ 1 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : Real.sqrt n ≤ n := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have h1 : h * n ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hh (by linarith : (0 : ℝ) ≤ n)
    rwa [one_div, inv_mul_cancel₀ (by linarith)] at this
  nlinarith [mul_le_mul_of_nonneg_left hsq hh0.le]

/-- **Lemma 8.14 gives `ComponentHyp`** for the component `J = ∫_{B(c,ρ)} exp(κ ψ(z, ·))` of
`KSLogConcave`, with `L₀ = κ (R + 2)/σ²`; the Prékopa marginal theorem enters only through
`PrekopaMarginal`. -/
theorem componentHyp_J (hPre : PrekopaMarginal) {m : ℕ} {c : E m} {ρ : ℝ} (hρ : 0 < ρ)
    {U : Set (E m)} (hU : IsOpen U) (hcU : closedBall c ρ ⊆ U) {u : E m → E n}
    (hu : ContDiffOn ℝ 2 u U) (hu1 : ∀ z ∈ closedBall c ρ, ‖u z‖ = 1) {K : ℝ}
    (hD2 : ∀ z ∈ closedBall c ρ, ∀ v,
      ‖fderiv ℝ (fun z' => fderiv ℝ u z' v) z v‖ ≤ K * ‖v‖ ^ 2)
    {F : E m → ℝ} {β a σ R κ : ℝ} (hF : ContinuousOn F (closedBall c ρ))
    (hFc : ConcaveOn ℝ (closedBall c ρ) (fun z => F z + a * ‖z‖ ^ 2))
    (hβ : 0 ≤ β) (hσ : 0 < σ) (hR : 0 ≤ R) (hκ : 0 ≤ κ)
    (hscale : K * (R + 2) / σ ^ 2 ≤ 2 * β * a) :
    ComponentHyp (KSLogConcave.J β σ κ ρ c F u) R (κ * (R + 2) / σ ^ 2) where
  pos y _ := KSLogConcave.J_pos hρ hcU hu hF β σ κ y
  logConcave := KSLogConcave.lemma8_14_marginal hPre hU hcU hu hu1 hD2 hF hFc hβ hσ hR hκ hscale
  lip y hy y' hy' := by
    rw [div_mul_eq_mul_div]
    exact KSLogConcave.lemma8_14_logLipschitz hρ hcU hu hu1 hF hσ hR hκ y hy y' hy'

end Target

/-! ## 2. The cache tapes and the `CachedSetting` of Lemma A.29 -/

section Tapes

open PurePrivacy1694.KSA37

variable {n : ℕ} {Sk Tp : Type}

/-- The finite space of cache-tape assignments on the key cube `|g_i| ≤ K_grid` (the
conceptually preassigned tapes of A.4.5), with the discrete σ-algebra. -/
def Tapes (I : A37Inputs n Sk Tp) : Type := I.keyBox → Tp

/-- The tapes form a finite type. -/
instance (I : A37Inputs n Sk Tp) [Fintype Tp] : Fintype (Tapes I) :=
  inferInstanceAs (Fintype (I.keyBox → Tp))

/-- There is a tape assignment. -/
instance (I : A37Inputs n Sk Tp) [Nonempty Tp] : Nonempty (Tapes I) :=
  inferInstanceAs (Nonempty (I.keyBox → Tp))

/-- The discrete σ-algebra on the tapes. -/
instance (I : A37Inputs n Sk Tp) : MeasurableSpace (Tapes I) := ⊤

/-- Singletons of tapes are measurable. -/
instance (I : A37Inputs n Sk Tp) : MeasurableSingletonClass (Tapes I) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The tape function on all keys: the assigned tape on the key cube and the fixed default
elsewhere, as in `A37Inputs.cacheLaw`. -/
def extend [Nonempty Tp] (I : A37Inputs n Sk Tp) (ω : Tapes I) : (Fin n → ℤ) → Tp :=
  fun g => if h : g ∈ I.keyBox then ω ⟨g, h⟩ else Classical.arbitrary Tp

private lemma card_tapes [Fintype Tp] (I : A37Inputs n Sk Tp) :
    Fintype.card (Tapes I) = Fintype.card Tp ^ I.keyBox.card := by
  show Fintype.card (I.keyBox → Tp) = _
  rw [Fintype.card_fun, Fintype.card_coe]

/-- **Lazy = preassigned, on the key cube.** The law `cacheLaw` of the cache tapes is the
uniform law of the tapes on the key cube, extended by the fixed default. -/
theorem cacheLaw_eq_map [Fintype Sk] [Nonempty Sk] [Fintype Tp] [Nonempty Tp]
    (I : A37Inputs n Sk Tp) :
    I.cacheLaw = (PMF.uniformOfFintype (Tapes I)).map (extend I) := by
  classical
  ext f
  rw [A37Inputs.cacheLaw, LazyCache.tapeLawOn_apply, PMF.map_apply, tsum_fintype]
  by_cases hf : ∀ k ∉ I.keyBox, f k = Classical.arbitrary Tp
  · rw [if_pos hf]
    set ω₀ : Tapes I := fun k => f k.1 with hω₀
    have hext : extend I ω₀ = f := by
      funext g
      unfold extend
      split_ifs with hg
      · rfl
      · exact (hf g hg).symm
    rw [Finset.sum_eq_single ω₀]
    · rw [if_pos hext.symm, PMF.uniformOfFintype_apply, card_tapes]
      simp only [PMF.uniformOfFintype_apply, Finset.prod_const]
      push_cast
      rw [ENNReal.inv_pow]
    · intro ω _ hω
      rw [if_neg]
      intro h
      apply hω
      funext k
      have hk := congrFun h k.1
      simp only [extend, k.2, dif_pos] at hk
      rw [hω₀]
      exact hk.symm
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hf]
    symm
    apply Finset.sum_eq_zero
    intro ω _
    rw [if_neg]
    intro h
    apply hf
    intro k hk
    rw [h]
    simp [extend, hk]

/-- Under the uniform law of the tapes, the tape at one key of the cube is uniform. -/
private lemma uniform_coord [Fintype Tp] [Nonempty Tp] (I : A37Inputs n Sk Tp) (k : I.keyBox)
    (B : Set Tp) :
    (PMF.uniformOfFintype (Tapes I)).toMeasure {ω | ω k ∈ B} =
      (PMF.uniformOfFintype Tp).toOuterMeasure B := by
  classical
  rw [PMF.toMeasure_uniformOfFintype_apply _ MeasurableSpace.measurableSet_top,
    PMF.toOuterMeasure_uniformOfFintype_apply]
  have hs : 1 ≤ I.keyBox.card := Finset.card_pos.mpr ⟨k.1, k.2⟩
  have h1 : Fintype.card {ω : Tapes I | ω k ∈ B} =
      Fintype.card B * Fintype.card Tp ^ (I.keyBox.card - 1) := by
    rw [Fintype.card_subtype]
    show (Finset.univ.filter fun ω : I.keyBox → Tp => ω k ∈ B).card = _
    have hpi : (Finset.univ.filter fun ω : I.keyBox → Tp => ω k ∈ B) =
        Fintype.piFinset (fun j : I.keyBox => if j = k then B.toFinset else Finset.univ) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro h j
        split_ifs with hj
        · subst hj
          simpa using h
        · exact Finset.mem_univ _
      · intro h
        simpa using h k
    rw [hpi, Fintype.card_piFinset]
    have hupd : ∀ j : I.keyBox, (if j = k then B.toFinset else Finset.univ).card =
        Function.update (fun _ => Fintype.card Tp) k (Fintype.card B) j := by
      intro j
      by_cases hj : j = k
      · subst hj
        simp
      · simp [hj]
    rw [Finset.prod_congr rfl fun j _ => hupd j, Finset.prod_update_of_mem (Finset.mem_univ k),
      Finset.prod_const, Finset.card_sdiff, Finset.card_univ, Fintype.card_coe]
    simp
  rw [h1, card_tapes]
  obtain ⟨s', hs'⟩ : ∃ s', I.keyBox.card = s' + 1 := ⟨_, (Nat.sub_add_cancel hs).symm⟩
  rw [hs', Nat.add_sub_cancel, pow_succ']
  push_cast
  have hc0 : (Fintype.card Tp : ℝ≥0∞) ^ s' ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)
  have hct : (Fintype.card Tp : ℝ≥0∞) ^ s' ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  exact ENNReal.mul_div_mul_right _ _ hc0 hct

/-- A PMF gives total mass one to a set and its complement. -/
private lemma toOuterMeasure_add_compl {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s + p.toOuterMeasure sᶜ = 1 := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
  simp_rw [Set.indicator_self_add_compl_apply]
  exact p.tsum_coe

variable [Fintype Tp] [Nonempty Tp]

/-- The law `ν` of the preassigned cache tapes on the key cube (uniform). -/
def cacheMeasure (I : A37Inputs n Sk Tp) : Measure (Tapes I) :=
  (PMF.uniformOfFintype (Tapes I)).toMeasure

/-- The law of the tapes is a probability law. -/
instance (I : A37Inputs n Sk Tp) : IsProbabilityMeasure (cacheMeasure I) := by
  unfold cacheMeasure
  infer_instance

/-- The walk weight `w_ω(y) = exp(α L_ω(κ y)) 1_{ℬ_R}(y)` of (A.40) for the tapes `ω`. -/
def fieldW (I : A37Inputs n Sk Tp) (G : KSMain.Graph n) (T : Sk) : Tapes I → E n → ℝ :=
  fun ω => KSWalkSim.fieldWeight (I.cachedField G T (extend I ω)) I.hy I.R

/-- **The accurate-field event `𝓔`** (proof of Lemma A.29): every cache estimate at a grid point
of the key cube lying in `B(0, R + 1)` is within `ζ` of the exact log-integral `logJ`. -/
def accEvent (I : A37Inputs n Sk Tp) (logJ : KSMain.Graph n → Sk → E n → ℝ) (ζ : ℝ)
    (G : KSMain.Graph n) (T : Sk) : Set (Tapes I) :=
  {ω | ∀ k : I.keyBox, ‖I.gridPoint k.1‖ ≤ I.R + 1 →
    |I.field G T k.1 (ω k) - logJ G T (I.gridPoint k.1)| ≤ ζ}

/-- **The union bound of Lemma A.29**: under the Lemma A.28 specification, for a certified graph
and an RIP sketch, `ν(𝓔ᶜ) ≤ |key cube| · ϑ`. -/
theorem accEvent_compl_le [Fintype Sk] [Nonempty Sk] (I : A37Inputs n Sk Tp)
    (logJ : KSMain.Graph n → Sk → E n → ℝ) (rip : Sk → Prop) {ζ ϑ Wout : ℝ}
    (hA28 : I.A28Spec logJ rip ζ ϑ Wout) {G : KSMain.Graph n} (hG : I.certified G) {T : Sk}
    (hT : rip T) :
    cacheMeasure I (accEvent I logJ ζ G T)ᶜ ≤ ENNReal.ofReal (I.keyBox.card * ϑ) := by
  classical
  set Bad : I.keyBox → Set Tp := fun k => {t | ‖I.gridPoint k.1‖ ≤ I.R + 1 ∧
    ¬ |I.field G T k.1 t - logJ G T (I.gridPoint k.1)| ≤ ζ} with hBad
  have hsub : (accEvent I logJ ζ G T)ᶜ ⊆ ⋃ k, {ω : Tapes I | ω k ∈ Bad k} := by
    intro ω hω
    simp only [accEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hω
    obtain ⟨k, hk, hbad⟩ := hω
    exact Set.mem_iUnion.mpr ⟨k, ⟨hk, hbad⟩⟩
  have hk : ∀ k, (PMF.uniformOfFintype Tp).toOuterMeasure (Bad k) ≤ ENNReal.ofReal ϑ := by
    intro k
    by_cases hin : ‖I.gridPoint k.1‖ ≤ I.R + 1
    · set Good : Set Tp := {t | |I.field G T k.1 t - logJ G T (I.gridPoint k.1)| ≤ ζ}
      have hBG : Bad k = Goodᶜ := by
        ext t
        simp [hBad, Good, hin]
      have hgood := (hA28.2 G hG T hT k.1 hin)
      unfold KSMain.eventProb at hgood
      have hsum := toOuterMeasure_add_compl (PMF.uniformOfFintype Tp) Good
      have hle : (PMF.uniformOfFintype Tp).toOuterMeasure Good ≤ 1 := by
        rw [← hsum]
        exact le_self_add
      have hbt : (PMF.uniformOfFintype Tp).toOuterMeasure Goodᶜ ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [← hsum]; exact le_add_self)
      have hgt : (PMF.uniformOfFintype Tp).toOuterMeasure Good ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top hle
      have hreal : ((PMF.uniformOfFintype Tp).toOuterMeasure Good).toReal +
          ((PMF.uniformOfFintype Tp).toOuterMeasure Goodᶜ).toReal = 1 := by
        rw [← ENNReal.toReal_add hgt hbt, hsum, ENNReal.toReal_one]
      rw [hBG, ← ENNReal.ofReal_toReal hbt]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · have hBe : Bad k = ∅ := by
        ext t
        simp [hBad, hin]
      rw [hBe, OuterMeasureClass.measure_empty]
      exact zero_le
  calc cacheMeasure I (accEvent I logJ ζ G T)ᶜ
      ≤ cacheMeasure I (⋃ k, {ω : Tapes I | ω k ∈ Bad k}) := measure_mono hsub
    _ ≤ ∑ k, cacheMeasure I {ω : Tapes I | ω k ∈ Bad k} := measure_iUnion_fintype_le _ _
    _ = ∑ k, (PMF.uniformOfFintype Tp).toOuterMeasure (Bad k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        exact uniform_coord I k (Bad k)
    _ ≤ ∑ _k : I.keyBox, ENNReal.ofReal ϑ := Finset.sum_le_sum fun k _ => hk k
    _ = ENNReal.ofReal (I.keyBox.card * ϑ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

omit [Fintype Tp] [Nonempty Tp] in
/-- Every grid key whose grid point lies in `B(0, R + 1)` lies in the key cube, when
`(R + 1)/h_y ≤ K_grid`. -/
theorem mem_keyBox (I : A37Inputs n Sk Tp) (hy : 0 < I.hy) (hK : (I.R + 1) / I.hy ≤ I.Kgrid)
    {g : Fin n → ℤ} (hg : ‖I.gridPoint g‖ ≤ I.R + 1) : g ∈ I.keyBox := by
  unfold A37Inputs.keyBox
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hi : |I.hy * (g i : ℝ)| ≤ I.R + 1 := by
    have := PiLp.norm_apply_le (I.gridPoint g) i
    simp only [A37Inputs.gridPoint, Real.norm_eq_abs] at this
    exact this.trans hg
  rw [abs_mul, abs_of_pos hy] at hi
  have hgi : |(g i : ℝ)| ≤ I.Kgrid := by
    have : |(g i : ℝ)| ≤ (I.R + 1) / I.hy := by
      rw [le_div_iff₀ hy]
      linarith [mul_comm I.hy |(g i : ℝ)|]
    exact this.trans hK
  obtain ⟨h1, h2⟩ := abs_le.mp hgi
  constructor
  · exact_mod_cast h1
  · exact_mod_cast h2

end Tapes

/-! ### The component data of the algorithm -/

section Data

variable {m n : ℕ}

/-- Data of the localized component `J⁺_{G,T}` of (A.36) for one graph and one sketch: the
rational ball `B̂ = B(c, ρ)` of Lemma A.26, an open set `U ⊇ B̂` carrying the chart `u` of
Lemma 8.13, its second-derivative bound `K`, the score `F = F_G` and its concavity modulus `a`. -/
structure ComponentData (m n : ℕ) where
  c : E m
  ρ : ℝ
  U : Set (E m)
  u : E m → E n
  K : ℝ
  F : E m → ℝ
  a : ℝ

namespace ComponentData

/-- `J⁺_{G,T}/C_σ = ∫_{B̂} exp (n (β F(z) − ‖y − u(z)‖²/(2σ²))) dz` (A.36). -/
def J (D : ComponentData m n) (β σ : ℝ) : E n → ℝ :=
  KSLogConcave.J β σ n D.ρ D.c D.F D.u

/-- The hypotheses of Lemma 8.14 on the component data: they are conclusions of Lemma 8.13 (the
chart is `C²`, unit, with second-derivative bound `K` on `B̂`) and of Lemma A.26 (the rational
ball, concavity of `F + a‖·‖²` on it, and the scale condition (8.31)). -/
structure Valid (D : ComponentData m n) (β σ R : ℝ) : Prop where
  ρ_pos : 0 < D.ρ
  isOpen : IsOpen D.U
  ball_sub : closedBall D.c D.ρ ⊆ D.U
  contDiff : ContDiffOn ℝ 2 D.u D.U
  unit : ∀ z ∈ closedBall D.c D.ρ, ‖D.u z‖ = 1
  second : ∀ z ∈ closedBall D.c D.ρ, ∀ v,
    ‖fderiv ℝ (fun z' => fderiv ℝ D.u z' v) z v‖ ≤ D.K * ‖v‖ ^ 2
  contF : ContinuousOn D.F (closedBall D.c D.ρ)
  concave : ConcaveOn ℝ (closedBall D.c D.ρ) (fun z => D.F z + D.a * ‖z‖ ^ 2)
  scale : D.K * (R + 2) / σ ^ 2 ≤ 2 * β * D.a

/-- Lemma 8.14 for valid component data, with `L₀ = n (R + 2)/σ²`. -/
theorem Valid.componentHyp (hPre : PrekopaMarginal) {D : ComponentData m n} {β σ R : ℝ}
    (h : D.Valid β σ R) (hβ : 0 ≤ β) (hσ : 0 < σ) (hR : 0 ≤ R) :
    ComponentHyp (D.J β σ) R ((n : ℝ) * (R + 2) / σ ^ 2) :=
  componentHyp_J hPre h.ρ_pos h.isOpen h.ball_sub h.contDiff h.unit h.second h.contF h.concave
    hβ hσ hR (Nat.cast_nonneg n) h.scale

end ComponentData

/-- The exact log-integral `log J⁺_{G,T}(y) = log (C_σ J(y))` estimated by the cache (A.28). -/
def logJOf {Sk : Type} (β σ Cσ : ℝ) (D : KSMain.Graph n → Sk → ComponentData m n) :
    KSMain.Graph n → Sk → E n → ℝ :=
  fun G T y => Real.log (Cσ * (D G T).J β σ y)

end Data

/-! ### Public parameters and the `CachedSetting` -/

section Setting

open PurePrivacy1694.KSA37

variable {n : ℕ} {Sk Tp : Type}

/-- `L_y = α n (R + 2)/σ²` of (A.39), the Lipschitz constant of `α log J⁺` on `B(0, R + 1)`. -/
def Ly (I : A37Inputs n Sk Tp) (σ : ℝ) : ℝ := I.α * ((n : ℝ) * (I.R + 2) / σ ^ 2)

/-- The public-parameter facts of (A.19), (A.39) and A.4.5 used for the cached field, and the
accuracy `ζ = ξ/32` and failure `ϑ` of the Lemma A.28 estimates (in the paper
`ϑ = ϑ_n = 2^{-20n}/(4 N_grid)` with `N_grid` the size of the key cube). -/
structure FieldParams (I : A37Inputs n Sk Tp) (β σ ζ ϑ : ℝ) : Prop where
  one_le_n : 1 ≤ n
  β_nonneg : 0 ≤ β
  σ_pos : 0 < σ
  α_nonneg : 0 ≤ I.α
  α_le_half : I.α ≤ 1 / 2
  ξ_le_one : I.ξ ≤ 1
  hy_pos : 0 < I.hy
  hy_le_inv : I.hy ≤ 1 / n
  hy_le_ξ : I.hy ≤ I.ξ / (64 * (1 + Ly I σ) * n)
  key_cube : (I.R + 1) / I.hy ≤ I.Kgrid
  ζ_eq : ζ = I.ξ / 32
  ϑ_nonneg : 0 ≤ ϑ
  ϑ_card : (I.keyBox.card : ℝ) * ϑ ≤ ((2 : ℝ) ^ (20 * n))⁻¹ / 4

/-- The public-parameter facts of (A.41): the proposal radius and the walk length with the
constant `C_mix = C`. -/
structure WalkParams (I : A37Inputs n Sk Tp) (C σ : ℝ) : Prop where
  ℓ_le : I.ℓ ≤ min (1 / (2 * (1 + Ly I σ))) (I.R / (10 * n))
  N_ge : C * (1 + I.R * n / I.ℓ) ^ 2 * (2 * I.R * Ly I σ + 100 * n + 10) ≤ I.N

/-- The size of the key cube is `(2 K_grid + 1)ⁿ`, the paper's `N_grid` when
`K_grid = ⌈(R + 1)/h_y⌉`. -/
theorem card_keyBox (I : A37Inputs n Sk Tp) : I.keyBox.card = (2 * I.Kgrid + 1) ^ n := by
  unfold A37Inputs.keyBox
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1
  omega

variable [Fintype Tp] [Nonempty Tp]

/-- **The `CachedSetting` of Lemma A.29 for the algorithm's cache.** For a certified graph and an
RIP sketch on which the component data satisfy the hypotheses of Lemmas 8.13/A.26, the tapes on
the key cube with their uniform law, the walk weights `w_ω` of (A.40), the target `p⁺` of (A.36)
and the accurate-field event form a `CachedSetting` with Lipschitz constant `L_y`, comparison
tolerance `ξ/16` and failure `|key cube| · ϑ`. -/
theorem cachedSetting_A29 [Fintype Sk] [Nonempty Sk] (I : A37Inputs n Sk Tp)
    (hPre : PrekopaMarginal) {m : ℕ} {β σ Cσ ζ ϑ Wout : ℝ}
    (D : KSMain.Graph n → Sk → ComponentData m n) (rip : Sk → Prop)
    (hP : FieldParams I β σ ζ ϑ) (hCσ : 0 < Cσ)
    (hA28 : I.A28Spec (logJOf β σ Cσ D) rip ζ ϑ Wout)
    {G : KSMain.Graph n} (hG : I.certified G) {T : Sk} (hT : rip T)
    (hD : (D G T).Valid β σ I.R) :
    CachedSetting (cacheMeasure I) n I.R (Ly I σ) (I.ξ / 16) (I.keyBox.card * ϑ)
      (target ((D G T).J β σ) I.α I.R) (fieldW I G T)
      (accEvent I (logJOf β σ Cσ D) ζ G T) := by
  have hJ := hD.componentHyp hPre hP.β_nonneg hP.σ_pos I.R_pos.le
  have hR := I.R_pos
  have hL : (0 : ℝ) ≤ (n : ℝ) * (I.R + 2) / σ ^ 2 := by positivity
  have hZ := targetNorm_pos hJ hL I.R_pos I.α
  have hbud := budget_A39 hP.one_le_n hP.α_nonneg hP.α_le_half I.ξ_nonneg hP.ζ_eq hL hP.hy_pos
    hP.hy_le_ξ
  have hh1 := mesh_A39 hP.one_le_n hP.hy_pos hP.hy_le_inv
  refine
    { one_le_d := hP.one_le_n
      R_pos := I.R_pos
      L_nonneg := mul_nonneg hP.α_nonneg hL
      ξ_nonneg := by linarith [I.ξ_nonneg]
      ξ_le_one := by linarith [hP.ξ_le_one]
      θ_nonneg := mul_nonneg (Nat.cast_nonneg _) hP.ϑ_nonneg
      logConcave := target_logConcave hJ hL I.R_pos hP.α_nonneg
      integrable := target_integrable hJ hL _
      integral_eq_one := target_integral hJ hL I.R_pos _
      support := target_support hJ hL I.R_pos _
      lipschitz := target_lipschitz hJ hL I.R_pos hP.α_nonneg
      measurable_weight :=
        measurable_from_prod_countable_right fun ω =>
          KSWalkSim.measurable_fieldWeight (I.cachedField G T (extend I ω)) I.hy I.R
      measurableSet_acc := MeasurableSpace.measurableSet_top
      acc_compl_le := accEvent_compl_le I _ rip hA28 hG hT
      comparison := fun ω hω => ⟨Real.exp (-(I.α * Real.log Cσ)) /
        targetNorm ((D G T).J β σ) I.α I.R, div_pos (Real.exp_pos _) hZ, ?_⟩ }
  intro x
  refine fieldWeight_compare (b := Real.log Cσ) hJ hL I.R_pos hP.α_nonneg hP.hy_pos hh1 hbud
    (fun g => I.field G T g (extend I ω g)) ?_ x
  intro g hg
  have hgk : g ∈ I.keyBox := mem_keyBox I hP.hy_pos hP.key_cube hg
  have hacc := hω ⟨g, hgk⟩ hg
  have hext : extend I ω g = ω ⟨g, hgk⟩ := by simp [extend, hgk]
  have hlog : logJOf β σ Cσ D G T (I.gridPoint g) =
      Real.log Cσ + Real.log ((D G T).J β σ (gridPt I.hy g)) := by
    show Real.log (Cσ * (D G T).J β σ (gridPt I.hy g)) = _
    rw [Real.log_mul hCσ.ne' (hJ.pos _ (mem_closedBall_zero_iff.mpr hg)).ne']
  show |I.field G T g (extend I ω g) - (Real.log Cσ + Real.log ((D G T).J β σ (gridPt I.hy g)))| ≤ ζ
  rw [hext, ← hlog]
  exact hacc

end Setting

/-! ## 3. Lemma A.29 for the algorithm's walk and (A.50) -/

section Kernel

/-- `a ≤ b + ε` from `|a - b| ≤ ε` for finite `a, b`. -/
private lemma le_add_ofReal_of_abs {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) {t : ℝ}
    (h : |a.toReal - b.toReal| ≤ t) : a ≤ b + ENNReal.ofReal t := by
  have ht : 0 ≤ t := (abs_nonneg _).trans h
  have h1 : a.toReal ≤ b.toReal + t := by linarith [(abs_le.1 h).2]
  calc a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal ha).symm
    _ ≤ ENNReal.ofReal (b.toReal + t) := ENNReal.ofReal_le_ofReal h1
    _ = b + ENNReal.ofReal t := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ht, ENNReal.ofReal_toReal hb]

/-- `|a - b| ≤ ε` from `a ≤ b + ε` and `b ≤ a + ε` for finite `a, b`. -/
private lemma abs_toReal_sub_le' {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) {t : ℝ} (ht : 0 ≤ t)
    (h1 : a ≤ b + ENNReal.ofReal t) (h2 : b ≤ a + ENNReal.ofReal t) :
    |a.toReal - b.toReal| ≤ t := by
  have e1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hb, ENNReal.ofReal_ne_top⟩) h1
  have e2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ha, ENNReal.ofReal_ne_top⟩) h2
  rw [ENNReal.toReal_add hb ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht] at e1
  rw [ENNReal.toReal_add ha ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht] at e2
  rw [abs_le]
  constructor <;> linarith

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private lemma bind_apply_le_one (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Y)
    [IsMarkovKernel κ] {A : Set Y} (hA : MeasurableSet A) : (μ.bind κ) A ≤ 1 := by
  rw [Measure.bind_apply hA κ.measurable.aemeasurable]
  calc ∫⁻ x, κ x A ∂μ ≤ ∫⁻ _, 1 ∂μ := lintegral_mono fun x => prob_le_one
    _ = 1 := by rw [lintegral_const, measure_univ, one_mul]

/-- The one-sided step of the layer-cake argument. -/
private lemma bind_le_add_of_eventClose {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {ε : ℝ} (h : KSMix.EventClose μ ν ε) (κ : Kernel X Y)
    [IsMarkovKernel κ] {A : Set Y} (hA : MeasurableSet A) :
    (μ.bind κ) A ≤ (ν.bind κ) A + ENNReal.ofReal ε := by
  set f : X → ℝ := fun x => (κ x A).toReal with hf
  have hfm : Measurable f := (κ.measurable_coe hA).ennreal_toReal
  have hf0 : ∀ x, 0 ≤ f x := fun x => ENNReal.toReal_nonneg
  have hf1 : ∀ x, f x ≤ 1 := fun x => by
    have : κ x A ≤ 1 := prob_le_one
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
  have hk : ∀ x, κ x A = ENNReal.ofReal (f x) :=
    fun x => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have hlc : ∀ ρ : Measure X, (ρ.bind κ) A = ∫⁻ t in Set.Ioi (0 : ℝ), ρ {x | t ≤ f x} := by
    intro ρ
    rw [Measure.bind_apply hA κ.measurable.aemeasurable]
    simp_rw [hk]
    exact lintegral_eq_lintegral_meas_le ρ (Filter.Eventually.of_forall hf0) hfm.aemeasurable
  rw [hlc μ, hlc ν]
  have hpt : ∀ t : ℝ, μ {x | t ≤ f x} ≤
      ν {x | t ≤ f x} + (Set.Iic (1 : ℝ)).indicator (fun _ => ENNReal.ofReal ε) t := by
    intro t
    by_cases ht : t ≤ 1
    · rw [Set.indicator_of_mem (Set.mem_Iic.mpr ht)]
      have hS : MeasurableSet {x | t ≤ f x} := measurableSet_le measurable_const hfm
      exact le_add_ofReal_of_abs (measure_ne_top _ _) (measure_ne_top _ _) (h _ hS)
    · have he : {x | t ≤ f x} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact lt_of_le_of_lt (hf1 x) (not_le.mp ht)
      rw [he, measure_empty]
      exact zero_le
  calc ∫⁻ t in Set.Ioi (0 : ℝ), μ {x | t ≤ f x}
      ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
          (ν {x | t ≤ f x} + (Set.Iic (1 : ℝ)).indicator (fun _ => ENNReal.ofReal ε) t) :=
        lintegral_mono hpt
    _ = (∫⁻ t in Set.Ioi (0 : ℝ), ν {x | t ≤ f x}) +
          ∫⁻ t in Set.Ioi (0 : ℝ), (Set.Iic (1 : ℝ)).indicator (fun _ => ENNReal.ofReal ε) t :=
        lintegral_add_right _ (measurable_const.indicator measurableSet_Iic)
    _ = (∫⁻ t in Set.Ioi (0 : ℝ), ν {x | t ≤ f x}) + ENNReal.ofReal ε := by
        congr 1
        rw [lintegral_indicator_const measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
          Set.inter_comm, Set.Ioi_inter_Iic, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one,
          mul_one]

/-- **A common Markov kernel preserves event closeness** (layer-cake formula): if two
probability laws are `ε`-close on every measurable set, so are their images under a kernel. -/
theorem eventClose_bind_markov {μ ν : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {ε : ℝ} (h : KSMix.EventClose μ ν ε) (κ : Kernel X Y)
    [IsMarkovKernel κ] : KSMix.EventClose (μ.bind κ) (ν.bind κ) ε := by
  intro A hA
  exact abs_toReal_sub_le' (ne_top_of_le_ne_top ENNReal.one_ne_top (bind_apply_le_one μ κ hA))
    (ne_top_of_le_ne_top ENNReal.one_ne_top (bind_apply_le_one ν κ hA)) h.nonneg
    (bind_le_add_of_eventClose h κ hA) (bind_le_add_of_eventClose h.symm κ hA)

end Kernel

section Labels

open PurePrivacy1694.KSA37 SBM1694FiniteWalk

variable {n : ℕ}

private lemma flip_involutive :
    Function.Involutive (fun (x : Fin n → Bool) (i : Fin n) => !x i) := fun x => by
  funext i
  simp

/-- The mass of the label symmetrization: `(p(x) + p(-x))/2`. -/
theorem mass_symLabelPMF (p : PMF (Fin n → Bool)) (x : Fin n → Bool) :
    mass (symLabelPMF p) x = (mass p x + mass p (fun i => !x i)) / 2 := by
  have hf : Measurable (fun (y : Fin n → Bool) (i : Fin n) => !y i) := measurable_of_countable _
  have hpre : (fun (y : Fin n → Bool) (i : Fin n) => !y i) ⁻¹' {x} = {fun i => !x i} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro rfl
      funext i
      simp
    · rintro rfl
      funext i
      simp
  unfold mass
  rw [symLabelPMF, Measure.toPMF_apply, symLabels, Measure.smul_apply, Measure.add_apply,
    Measure.map_apply hf (measurableSet_singleton x), hpre,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_add (p.apply_ne_top _) (p.apply_ne_top _)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

/-- **Label symmetrization does not increase total variation.** -/
theorem totalVariation_symLabelPMF_le (p q : PMF (Fin n → Bool)) :
    totalVariation (symLabelPMF p) (symLabelPMF q) ≤ totalVariation p q := by
  have hre : ∑ x : Fin n → Bool, |mass p (fun i => !x i) - mass q (fun i => !x i)| =
      ∑ x, |mass p x - mass q x| :=
    Equiv.sum_comp (flip_involutive.toPerm _) (fun x => |mass p x - mass q x|)
  have hpt : ∀ x : Fin n → Bool, |mass (symLabelPMF p) x - mass (symLabelPMF q) x| ≤
      (|mass p x - mass q x| + |mass p (fun i => !x i) - mass q (fun i => !x i)|) / 2 := by
    intro x
    rw [mass_symLabelPMF, mass_symLabelPMF]
    have e : (mass p x + mass p (fun i => !x i)) / 2 - (mass q x + mass q (fun i => !x i)) / 2 =
        ((mass p x - mass q x) + (mass p (fun i => !x i) - mass q (fun i => !x i))) / 2 := by
      ring
    rw [e, abs_div, abs_two]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
  rw [← Finset.sum_div, Finset.sum_add_distrib, hre] at hsum
  unfold totalVariation
  linarith

/-- **The arithmetic of (A.50)**: `e^{-12n} + 2^{-20n}/2 ≤ e^{-10n} = τ^in_n` for `n ≥ 1`. -/
theorem a50_arith {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-12 * n) + 2 * (((2 : ℝ) ^ (20 * n))⁻¹ / 4) ≤ A37Inputs.tauIn n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h12 : Real.exp 12 ≤ (2 : ℝ) ^ 20 := by
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have e : Real.exp 12 = Real.exp 1 ^ 12 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [e]
    calc Real.exp 1 ^ 12 ≤ (2.7182818286 : ℝ) ^ 12 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le h1.le 12
      _ ≤ 2 ^ 20 := by norm_num
  have hpow : Real.exp (12 * n) ≤ (2 : ℝ) ^ (20 * n) := by
    rw [pow_mul, show (12 : ℝ) * n = n * 12 by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h12 n
  have hinv : ((2 : ℝ) ^ (20 * n))⁻¹ ≤ Real.exp (-12 * n) := by
    rw [show (-12 : ℝ) * n = -(12 * n) by ring, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hpow
  have h2 : 2 * Real.exp (-12 * n) ≤ Real.exp (-10 * n) := by
    have e : Real.exp (-10 * n) = Real.exp (2 * n) * Real.exp (-12 * n) := by
      rw [← Real.exp_add]
      ring_nf
    rw [e]
    have : 2 ≤ Real.exp (2 * n) := by
      have := Real.add_one_le_exp (2 * n)
      linarith
    exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
  have he := Real.exp_pos (-12 * n)
  unfold A37Inputs.tauIn
  linarith

end Labels

section A29

open PurePrivacy1694.KSA37 SBM1694FiniteWalk

variable {n : ℕ} {Sk Tp : Type} [Fintype Sk] [Nonempty Sk] [Fintype Tp] [Nonempty Tp]
  (I : A37Inputs n Sk Tp)

/-- The walk kernels for the tapes: `P_ω` is the lazy Metropolis step of `w_ω`. -/
def walkFamily (G : KSMain.Graph n) (T : Sk) (ω : Tapes I) : Kernel (E n) (E n) :=
  I.walkKernel (I.cachedField G T (extend I ω))

/-- The walk kernels are Markov kernels. -/
instance walkFamily_isMarkov (G : KSMain.Graph n) (T : Sk) (ω : Tapes I) :
    IsMarkovKernel (walkFamily I G T ω) := by
  unfold walkFamily
  infer_instance

/-- The oriented label law of the comparison walk for one sketch (the inner part of
`A37Inputs.posLaw`). -/
def posLawT (G : KSMain.Graph n) (T : Sk) : PMF (Fin n → Bool) :=
  I.cacheLaw.bind fun f => I.walkLabelLaw (I.cachedField G T f)

/-- `posLaw` averages `posLawT` over the sketch law. -/
theorem posLaw_eq_bind (G : KSMain.Graph n) :
    I.posLaw G = (sketchLaw Sk).bind (posLawT I G) := rfl

/-- **The per-sketch label law is the rounded field-averaged walk law** `Q = ∫ L(Y_ω) dν(ω)` of
`KSCached.cachedLaw`. -/
theorem posLawT_toMeasure (G : KSMain.Graph n) (T : Sk) :
    (posLawT I G T).toMeasure =
      (cachedLaw (cacheMeasure I) (walkFamily I G T) I.R I.N).bind (KSWalkSim.roundKernel I.Mr) := by
  apply Measure.ext_iff_singleton.mpr
  intro x
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    Measure.bind_apply (measurableSet_singleton x) (KSWalkSim.roundKernel I.Mr).measurable.aemeasurable,
    cachedLaw, Measure.lintegral_bind (measurable_of_countable _).aemeasurable
      ((KSWalkSim.roundKernel I.Mr).measurable_coe (measurableSet_singleton x)).aemeasurable,
    lintegral_fintype, posLawT, cacheLaw_eq_map, PMF.bind_map, PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [cacheMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton ω), mul_comm]
  congr 1
  rw [Function.comp_apply, A37Inputs.walkLabelLaw, Measure.toPMF_apply, A37Inputs.walkLabelMeasure,
    Measure.bind_apply (measurableSet_singleton x) (KSWalkSim.roundKernel I.Mr).measurable.aemeasurable]
  rfl

/-- `μ.toPMF` when `μ` is a probability measure, the default `d` otherwise. -/
def toPMFOr {α : Type*} [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) (d : PMF α) : PMF α := by
  classical
  exact if h : IsProbabilityMeasure μ then @Measure.toPMF α _ _ _ μ h else d

/-- For a probability law `μ`, `toPMFOr μ d` has the measure `μ`. -/
theorem toPMFOr_toMeasure {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [h : IsProbabilityMeasure μ] (d : PMF α) :
    (toPMFOr μ d).toMeasure = μ := by
  rw [toPMFOr, dif_pos h]
  exact Measure.toPMF_toMeasure _

/-- The rounded comparison law of one sketch: the averaged comparison law
`p̄⁺_{G,T} = ν(𝓔)⁻¹ ∫_𝓔 p⁺_ω dν` (oriented positive component) after the label kernel. -/
def compBar (logJ : KSMain.Graph n → Sk → E n → ℝ) (ζ : ℝ) (G : KSMain.Graph n) (T : Sk) :
    Measure (Fin n → Bool) :=
  (avgLaw (cacheMeasure I) (fieldW I G T) (accEvent I logJ ζ G T)).bind
    (KSWalkSim.roundKernel I.Mr)

/-- `compBar` as a discrete law (`posLawT` on the degenerate inputs where it is not a
probability law; these never occur on certified graphs and RIP sketches). -/
def compBarLaw (logJ : KSMain.Graph n → Sk → E n → ℝ) (ζ : ℝ) (G : KSMain.Graph n) (T : Sk) :
    PMF (Fin n → Bool) :=
  toPMFOr (compBar I logJ ζ G T) (posLawT I G T)

/-- The sketch law conditioned on RIP: uniform on the RIP sketches. -/
def ripLaw (rip : Sk → Prop) : PMF Sk := by
  classical
  exact if h : (Finset.univ.filter rip).Nonempty then PMF.uniformOfFinset _ h else sketchLaw Sk

/-- The oriented comparison label law: the rounded comparison laws averaged over RIP
sketches. -/
def PbarPos (logJ : KSMain.Graph n → Sk → E n → ℝ) (ζ : ℝ) (rip : Sk → Prop)
    (G : KSMain.Graph n) : PMF (Fin n → Bool) :=
  (ripLaw rip).bind (compBarLaw I logJ ζ G)

/-- **The comparison family `P̄_G` of (A.50)**: the rounded average over RIP sketches of the
comparison laws `p̄_{G,T}`, symmetrized. The symmetrization is on labels, as for `compLaw`;
it agrees with rounding the symmetric `p̄_{G,T} = E[p^sym_ω | 𝓔]` once rounding commutes with
`y ↦ -y`. -/
def Pbar (logJ : KSMain.Graph n → Sk → E n → ℝ) (ζ : ℝ) (rip : Sk → Prop)
    (G : KSMain.Graph n) : PMF (Fin n → Bool) :=
  symLabelPMF (PbarPos I logJ ζ rip G)

/-- **Lemma A.29 for the algorithm's walk, points.** For a walk-length constant `C`, a certified
graph and an RIP sketch on which the component data are valid, the field-averaged output law of
the cached walk is within `2^{-20n}/4 + 2^{-20n}/4` of the averaged comparison law `p̄⁺_{G,T}` on
every measurable set. -/
theorem lemmaA29_cached {C : ℝ} (hC0 : 0 < C) (hC : WalkConstant C) (hPre : PrekopaMarginal)
    {m : ℕ} {β σ Cσ ζ ϑ Wout : ℝ} (D : KSMain.Graph n → Sk → ComponentData m n)
    (rip : Sk → Prop) (hP : FieldParams I β σ ζ ϑ) (hW : WalkParams I C σ) (hCσ : 0 < Cσ)
    (hA28 : I.A28Spec (logJOf β σ Cσ D) rip ζ ϑ Wout) {G : KSMain.Graph n}
    (hG : I.certified G) {T : Sk} (hT : rip T) (hD : (D G T).Valid β σ I.R) :
    KSMix.EventClose (cachedLaw (cacheMeasure I) (walkFamily I G T) I.R I.N)
      (avgLaw (cacheMeasure I) (fieldW I G T) (accEvent I (logJOf β σ Cσ D) ζ G T))
      (2 * (((2 : ℝ) ^ (20 * n))⁻¹ / 4)) := by
  have hS := cachedSetting_A29 I hPre D rip hP hCσ hA28 hG hT hD
  have hn := hP.one_le_n
  have hR := I.R_pos
  have hL : 0 ≤ Ly I σ := hS.L_nonneg
  set δ : ℝ := ((2 : ℝ) ^ (20 * n))⁻¹ / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (20 * n) := one_le_pow₀ (by norm_num)
    have : ((2 : ℝ) ^ (20 * n))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
    rw [hδ]
    linarith
  have hℓw : I.ℓ ≤ walkRadius n (Ly I σ) I.R := hW.ℓ_le.trans (radius_A29_le hn hR)
  have hm : C * (I.R ^ 2 * n / I.ℓ ^ 2) *
      Real.log (2 * Real.exp (2 * (I.ξ / 16) + 2 * Ly I σ * I.R) / δ) ≤ I.N :=
    (walkLength_A41 hC0 hn hR hL hS.ξ_nonneg hS.ξ_le_one I.ℓ_pos).trans hW.N_ge
  intro S hS'
  have h := cachedLaw_tv hC hS I.ℓ_pos hℓw (walkFamily I G T) (fun ω => inferInstance)
    (fun ω _ x => I.walkKernel_apply _ x) (measurable_of_countable _) hδ0 hδ1 hm hS'
  have hθ : (I.keyBox.card : ℝ) * ϑ ≤ δ := hP.ϑ_card
  linarith

/-- **Lemma A.29 for the algorithm's walk, (A.42).** For a certified graph and an RIP sketch,
the law of `S · Y` (`Y` the walk output averaged over the tapes, `S` an independent uniform sign)
is within `2^{-20n}/2` of the symmetrized comparison law `p̄_{G,T} = sym p̄⁺_{G,T}` on every
measurable set, and `p̄_{G,T}` lies within `e^{±ξ/8}` (hence `e^{±ξ}`) of `p^sym_{G,T}`, the
symmetrization of the target `p⁺_{G,T}`. -/
theorem lemmaA29_A42 {C : ℝ} (hC0 : 0 < C) (hC : WalkConstant C) (hPre : PrekopaMarginal)
    {m : ℕ} {β σ Cσ ζ ϑ Wout : ℝ} (D : KSMain.Graph n → Sk → ComponentData m n)
    (rip : Sk → Prop) (hP : FieldParams I β σ ζ ϑ) (hW : WalkParams I C σ) (hCσ : 0 < Cσ)
    (hA28 : I.A28Spec (logJOf β σ Cσ D) rip ζ ϑ Wout) {G : KSMain.Graph n}
    (hG : I.certified G) {T : Sk} (hT : rip T) (hD : (D G T).Valid β σ I.R) :
    (∀ S : Set (E n), MeasurableSet S →
      |(symmetrize (cachedLaw (cacheMeasure I) (walkFamily I G T) I.R I.N) S).toReal -
        (symmetrize (avgLaw (cacheMeasure I) (fieldW I G T)
          (accEvent I (logJOf β σ Cσ D) ζ G T)) S).toReal| ≤
        2 * (((2 : ℝ) ^ (20 * n))⁻¹ / 4)) ∧
    ∀ S : Set (E n), MeasurableSet S →
      symmetrize (avgLaw (cacheMeasure I) (fieldW I G T) (accEvent I (logJOf β σ Cσ D) ζ G T)) S ≤
          ENNReal.ofReal (Real.exp (I.ξ / 8)) *
            symmetrize (densityLaw (target ((D G T).J β σ) I.α I.R)) S ∧
        symmetrize (densityLaw (target ((D G T).J β σ) I.α I.R)) S ≤
          ENNReal.ofReal (Real.exp (I.ξ / 8)) *
            symmetrize (avgLaw (cacheMeasure I) (fieldW I G T)
              (accEvent I (logJOf β σ Cσ D) ζ G T)) S := by
  have hS := cachedSetting_A29 I hPre D rip hP hCσ hA28 hG hT hD
  have hn := hP.one_le_n
  set δ : ℝ := ((2 : ℝ) ^ (20 * n))⁻¹ / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (20 * n) := one_le_pow₀ (by norm_num)
    have : ((2 : ℝ) ^ (20 * n))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
    rw [hδ]
    linarith
  have hθ : (I.keyBox.card : ℝ) * ϑ ≤ δ := hP.ϑ_card
  have hθ1 : (I.keyBox.card : ℝ) * ϑ < 1 := by linarith
  have hℓw : I.ℓ ≤ walkRadius n (Ly I σ) I.R := hW.ℓ_le.trans (radius_A29_le hn I.R_pos)
  have hm : C * (I.R ^ 2 * n / I.ℓ ^ 2) *
      Real.log (2 * Real.exp (2 * (I.ξ / 16) + 2 * Ly I σ * I.R) / δ) ≤ I.N :=
    (walkLength_A41 hC0 hn I.R_pos hS.L_nonneg hS.ξ_nonneg hS.ξ_le_one I.ℓ_pos).trans hW.N_ge
  refine ⟨fun S hS' => ?_, fun S hS' => ?_⟩
  · have h := cachedLaw_tv_symmetrize hC hS I.ℓ_pos hℓw (walkFamily I G T) (fun ω => inferInstance)
      (fun ω _ x => I.walkKernel_apply _ x) (measurable_of_countable _) hδ0 hδ1 hm hS'
    linarith
  · have h := avgLaw_symmetrize_compare hS hθ1 hS'
    rwa [show 2 * (I.ξ / 16) = I.ξ / 8 by ring] at h

/-- **The per-sketch label bound**: for a certified graph and an RIP sketch, the oriented label
law of the comparison walk is within `2^{-20n}/2` of the rounded comparison law. -/
theorem totalVariation_posLawT_le {C : ℝ} (hC0 : 0 < C) (hC : WalkConstant C)
    (hPre : PrekopaMarginal) {m : ℕ} {β σ Cσ ζ ϑ Wout : ℝ}
    (D : KSMain.Graph n → Sk → ComponentData m n) (rip : Sk → Prop)
    (hP : FieldParams I β σ ζ ϑ) (hW : WalkParams I C σ) (hCσ : 0 < Cσ)
    (hA28 : I.A28Spec (logJOf β σ Cσ D) rip ζ ϑ Wout) {G : KSMain.Graph n}
    (hG : I.certified G) {T : Sk} (hT : rip T) (hD : (D G T).Valid β σ I.R) :
    totalVariation (posLawT I G T) (compBarLaw I (logJOf β σ Cσ D) ζ G T) ≤
      2 * (((2 : ℝ) ^ (20 * n))⁻¹ / 4) := by
  have hS := cachedSetting_A29 I hPre D rip hP hCσ hA28 hG hT hD
  have hθ1 : (I.keyBox.card : ℝ) * ϑ < 1 := by
    have h1 := hP.ϑ_card
    have : ((2 : ℝ) ^ (20 * n))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    linarith
  have := avgLaw_isProbability hS hθ1
  have : IsProbabilityMeasure (cachedLaw (cacheMeasure I) (walkFamily I G T) I.R I.N) :=
    cachedLaw_isProbability (fun ω => inferInstance) I.R_pos (measurable_of_countable _)
  have hcl := eventClose_bind_markov (lemmaA29_cached I hC0 hC hPre D rip hP hW hCσ hA28 hG hT hD)
    (KSWalkSim.roundKernel I.Mr)
  have : IsProbabilityMeasure (compBar I (logJOf β σ Cσ D) ζ G T) := by
    constructor
    rw [compBar, Measure.bind_apply MeasurableSet.univ
      (KSWalkSim.roundKernel I.Mr).measurable.aemeasurable]
    simp [measure_univ]
  apply KSMix.totalVariation_le_of_eventMass
  intro A
  rw [KS.eventMass_eq_toMeasure_real, KS.eventMass_eq_toMeasure_real, posLawT_toMeasure,
    compBarLaw, toPMFOr_toMeasure, measureReal_def, measureReal_def]
  exact hcl A (Set.to_countable A).measurableSet

private lemma ripLaw_support (rip : Sk → Prop) (hex : ∃ T, rip T) {T : Sk}
    (hT : ripLaw rip T ≠ 0) : rip T := by
  classical
  have hne : (Finset.univ.filter rip).Nonempty := by
    obtain ⟨T0, h0⟩ := hex
    exact ⟨T0, by simpa using h0⟩
  unfold ripLaw at hT
  rw [dif_pos hne, PMF.uniformOfFinset_apply] at hT
  split_ifs at hT with hmem
  · simpa using hmem
  · exact absurd rfl hT

/-- **`P(RIP fails)` is the total variation between the sketch law and the RIP law.** -/
theorem totalVariation_sketch_rip (rip : Sk → Prop) (hex : ∃ T, rip T) :
    totalVariation (sketchLaw Sk) (ripLaw rip) =
      1 - KSMain.eventProb (sketchLaw Sk) {T | rip T} := by
  classical
  obtain ⟨T0, hT0⟩ := hex
  have hne : (Finset.univ.filter rip).Nonempty := ⟨T0, by simpa using hT0⟩
  have hN0 : (0 : ℝ) < Fintype.card Sk := by exact_mod_cast Fintype.card_pos
  have hM0 : (0 : ℝ) < (Finset.univ.filter rip).card := by exact_mod_cast hne.card_pos
  have hMN : ((Finset.univ.filter rip).card : ℝ) ≤ Fintype.card Sk := by
    exact_mod_cast Finset.card_le_univ _
  have hs : ∀ s, mass (sketchLaw Sk) s = 1 / (Fintype.card Sk : ℝ) := by
    intro s
    simp [mass, sketchLaw, PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
  have hr : ∀ s, mass (ripLaw rip) s =
      if rip s then 1 / ((Finset.univ.filter rip).card : ℝ) else 0 := by
    intro s
    unfold mass ripLaw
    rw [dif_pos hne, PMF.uniformOfFinset_apply]
    by_cases hs' : rip s
    · simp [hs']
    · simp [hs']
  have hprob : KSMain.eventProb (sketchLaw Sk) {T | rip T} =
      ((Finset.univ.filter rip).card : ℝ) / Fintype.card Sk := by
    unfold KSMain.eventProb sketchLaw
    rw [PMF.toOuterMeasure_uniformOfFintype_apply, ENNReal.toReal_div]
    simp [Fintype.card_subtype]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ rip
    (fun s => |mass (sketchLaw Sk) s - mass (ripLaw rip) s|)
  have h1 : ∑ s ∈ Finset.univ.filter rip, |mass (sketchLaw Sk) s - mass (ripLaw rip) s| =
      ((Finset.univ.filter rip).card : ℝ) *
        (1 / ((Finset.univ.filter rip).card : ℝ) - 1 / (Fintype.card Sk : ℝ)) := by
    rw [Finset.sum_congr rfl fun s hs' => by
      rw [hs s, hr s, if_pos (Finset.mem_filter.mp hs').2]]
    rw [Finset.sum_const, nsmul_eq_mul, abs_sub_comm, abs_of_nonneg]
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le hM0 hMN
  have hcompl : ((Finset.univ.filter fun s => ¬ rip s).card : ℝ) =
      Fintype.card Sk - (Finset.univ.filter rip).card := by
    have h := (Finset.univ : Finset Sk).card_filter_add_card_filter_not rip
    rw [Finset.card_univ] at h
    rw [← h]
    push_cast
    ring
  have h2 : ∑ s ∈ Finset.univ.filter (fun s => ¬ rip s),
      |mass (sketchLaw Sk) s - mass (ripLaw rip) s| =
        ((Finset.univ.filter fun s => ¬ rip s).card : ℝ) * (1 / (Fintype.card Sk : ℝ)) := by
    rw [Finset.sum_congr rfl fun s hs' => by
      rw [hs s, hr s, if_neg (Finset.mem_filter.mp hs').2, sub_zero, abs_of_pos (by positivity)]]
    rw [Finset.sum_const, nsmul_eq_mul]
  unfold totalVariation
  rw [← hsplit, h1, h2, hprob, hcompl]
  field_simp
  ring

/-- **Averaging over sketches.** If the per-sketch label laws are within `η` of the rounded
comparison laws for every RIP sketch, the averaged laws are within `TV(sketch law, RIP law) + η`. -/
theorem totalVariation_posLaw_le (logJ : KSMain.Graph n → Sk → E n → ℝ) (ζ : ℝ)
    (rip : Sk → Prop) (hex : ∃ T, rip T) (G : KSMain.Graph n) {η : ℝ} (hη : 0 ≤ η)
    (hrow : ∀ T, rip T → totalVariation (posLawT I G T) (compBarLaw I logJ ζ G T) ≤ η) :
    totalVariation (I.posLaw G) (PbarPos I logJ ζ rip G) ≤
      totalVariation (sketchLaw Sk) (ripLaw rip) + η := by
  classical
  set L : Sk → PMF (Fin n → Bool) :=
    fun T => if rip T then compBarLaw I logJ ζ G T else posLawT I G T with hL
  have hbind : PbarPos I logJ ζ rip G = (ripLaw rip).bind L := by
    unfold PbarPos
    ext x
    simp only [PMF.bind_apply]
    refine tsum_congr fun T => ?_
    by_cases h0 : ripLaw rip T = 0
    · simp [h0]
    · rw [hL]
      simp only [if_pos (ripLaw_support rip hex h0)]
  rw [posLaw_eq_bind, hbind]
  refine PurePrivacy1694.KSFinite.totalVariation_bind_bind_le _ _ _ _ fun T _ => ?_
  by_cases hT : rip T
  · simp only [hL, if_pos hT]
    exact hrow T hT
  · simp only [hL, if_neg hT, totalVariation_self]
    exact hη

/-- **(A.50) for Algorithm A.37**, the hypothesis `hTVin` of
`KSA37.a37Law_private_of_comparison`: for every certified graph, the comparison label law
`P_G = compLaw G` is within `τ^in_n = e^{-10n}` of `P̄_G`. The terms are `2^{-20n}/2` from
Lemma A.29 on RIP sketches and `P(RIP fails) ≤ e^{-12n}`. -/
theorem hTVin_A50 {C : ℝ} (hC0 : 0 < C) (hC : WalkConstant C) (hPre : PrekopaMarginal)
    {m : ℕ} {β σ Cσ ζ ϑ Wout : ℝ} (D : KSMain.Graph n → Sk → ComponentData m n)
    (rip : Sk → Prop) (hP : FieldParams I β σ ζ ϑ) (hW : WalkParams I C σ) (hCσ : 0 < Cσ)
    (hA28 : I.A28Spec (logJOf β σ Cσ D) rip ζ ϑ Wout)
    (hD : ∀ G, I.certified G → ∀ T, rip T → (D G T).Valid β σ I.R)
    (hrip : 1 - Real.exp (-12 * n) ≤ KSMain.eventProb (sketchLaw Sk) {T | rip T}) :
    ∀ G, I.certified G →
      totalVariation (I.compLaw G) (Pbar I (logJOf β σ Cσ D) ζ rip G) ≤ A37Inputs.tauIn n := by
  intro G hG
  have hn := hP.one_le_n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hex : ∃ T, rip T := by
    by_contra hno
    have hempty : {T : Sk | rip T} = ∅ :=
      Set.eq_empty_of_forall_notMem fun T hT => hno ⟨T, hT⟩
    rw [hempty] at hrip
    have h0 : KSMain.eventProb (sketchLaw Sk) ∅ = 0 := by
      simp [KSMain.eventProb]
    rw [h0] at hrip
    have : Real.exp (-12 * n) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  have hδ0 : 0 ≤ 2 * (((2 : ℝ) ^ (20 * n))⁻¹ / 4) := by positivity
  have h1 := totalVariation_symLabelPMF_le (I.posLaw G) (PbarPos I (logJOf β σ Cσ D) ζ rip G)
  have h2 := totalVariation_posLaw_le I (logJOf β σ Cσ D) ζ rip hex G hδ0 fun T hT =>
    totalVariation_posLawT_le I hC0 hC hPre D rip hP hW hCσ hA28 hG hT (hD G hG T hT)
  have h3 := totalVariation_sketch_rip rip hex
  have h4 := a50_arith hn
  calc totalVariation (I.compLaw G) (Pbar I (logJOf β σ Cσ D) ζ rip G)
      ≤ totalVariation (I.posLaw G) (PbarPos I (logJOf β σ Cσ D) ζ rip G) := h1
    _ ≤ totalVariation (sketchLaw Sk) (ripLaw rip) + 2 * (((2 : ℝ) ^ (20 * n))⁻¹ / 4) := h2
    _ ≤ A37Inputs.tauIn n := by rw [h3]; linarith

end A29

/-! ### The statements with the cited constant and the cited RIP bound -/

/-- **(A.50) from the cited results.** [LV07, Theorem 2.5] and [LV07, Lemma 9.1] give one
absolute constant `C` (the `C_mix` of (A.41)) for which `hTVin_A50` holds for every size and every
input of Algorithm A.37. -/
theorem hTVin_A50_of_LV07 (hLV : LV07Isoperimetry) (hMix : LV07Mixing) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ} {Sk Tp : Type} [Fintype Sk] [Nonempty Sk] [Fintype Tp] [Nonempty Tp]
        (I : KSA37.A37Inputs n Sk Tp), PrekopaMarginal →
        ∀ {m : ℕ} {β σ Cσ ζ ϑ Wout : ℝ} (D : KSMain.Graph n → Sk → ComponentData m n)
          (rip : Sk → Prop), FieldParams I β σ ζ ϑ → WalkParams I C σ → 0 < Cσ →
          I.A28Spec (logJOf β σ Cσ D) rip ζ ϑ Wout →
          (∀ G, I.certified G → ∀ T, rip T → (D G T).Valid β σ I.R) →
          1 - Real.exp (-12 * n) ≤ KSMain.eventProb (KSA37.sketchLaw Sk) {T | rip T} →
          ∀ G, I.certified G →
            SBM1694FiniteWalk.totalVariation (I.compLaw G) (Pbar I (logJOf β σ Cσ D) ζ rip G) ≤
              KSA37.A37Inputs.tauIn n := by
  obtain ⟨C, hC0, hC⟩ := exists_walkConstant hLV hMix
  refine ⟨C, hC0, ?_⟩
  intro n Sk Tp _ _ _ _ I hPre m β σ Cσ ζ ϑ Wout D rip hP hW hCσ hA28 hD hrip
  exact hTVin_A50 I hC0 hC hPre D rip hP hW hCσ hA28 hD hrip

/-- **The RIP failure probability `e^{-12n}`** of (A.50) for the sign sketches of (A.17), from
the cited [CP11] bound `KSMain.RandomSignRIP` with `c = 12`. -/
theorem rip_prob_of_RandomSignRIP (hRIP : KSMain.RandomSignRIP) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n m : ℕ, 1 ≤ n → C * n ≤ m →
      1 - Real.exp (-12 * n) ≤
        KSMain.eventProb (KSA37.sketchLaw (Fin m → Fin n → Fin n → Bool))
          {T | KSMain.RankTwoRIP δ T} :=
  hRIP δ hδ0 hδ1 12 (by norm_num)

section Privacy

open PurePrivacy1694.KSA37 SBM1694FiniteWalk PurePrivacy1694KSCertifiedDepth

variable {n : ℕ} {Sk Tp : Type} [Fintype Sk] [Nonempty Sk] [Fintype Tp] [Nonempty Tp]
  {I : A37Inputs n Sk Tp}

/-- **Privacy of Algorithm A.37 with (A.50) discharged.** `KSA37.a37Law_private_of_comparison`
with `P̄ = Pbar` and `hTVin` supplied by `hTVin_A50`; the envelope `henv` (A.54) and the privacy
`hPbar` of `P̄` (Lemma 8.15 with (A.42)) remain hypotheses. -/
theorem a37Law_private_of_cachedField {C : ℝ} (hC0 : 0 < C) (hC : WalkConstant C)
    (hPre : PrekopaMarginal) {m : ℕ} {β σ Cσ ζ ϑ Wout : ℝ}
    (D : KSMain.Graph n → Sk → ComponentData m n) (rip : Sk → Prop)
    (hP : FieldParams I β σ ζ ϑ) (hWk : WalkParams I C σ) (hCσ : 0 < Cσ)
    (hA28 : I.A28Spec (logJOf β σ Cσ D) rip ζ ϑ Wout)
    (hD : ∀ G, I.certified G → ∀ T, rip T → (D G T).Valid β σ I.R)
    (hrip : 1 - Real.exp (-12 * n) ≤ KSMain.eventProb (sketchLaw Sk) {T | rip T})
    (F : A37Finite I) (cutoff q0 : ℕ) (ε : ℝ) (V W : KSMain.Graph n → ℝ)
    (hA35 : F.A35Holds) (hA24 : I.A24Spec V W)
    (hV : ∀ G G', KSMain.EdgeAdjacent G G' → |V G - V G'| ≤ ((guard n I.Δ : ℚ) : ℝ))
    (hW : ∀ G G', KSMain.EdgeAdjacent G G' → |W G - W G'| ≤ ((guard n I.Δ : ℚ) : ℝ))
    (henv : ∀ G, I.certified G → ∀ x,
      mass (Pbar I (logJOf β σ Cσ D) ζ rip G) x ≤ I.Kn * mass I.refLabelLaw x)
    (hPbar : SBM.Gated.PureDP (fun d d' : {G : KSMain.Graph n // I.certified G} =>
      KSMain.EdgeAdjacent d.val d'.val) (fun d => Pbar I (logJOf β σ Cσ D) ζ rip d.val) I.εa)
    (hεa0 : 0 ≤ I.εa) (hεa : I.εa ≤ I.εp)
    (hb1 : I.εp + I.s ≤ 1) (hq0 : 2 / (I.εp + I.s) ≤ (q0 : ℝ))
    (hweight : cutoff ≤ n → KS.repairWeight n q0 ≤ 1 / 2) (hε : 2 * (I.εp + I.s) ≤ ε) :
    KSMain.PureDP KSMain.EdgeAdjacent ε (F.a37Law cutoff q0) :=
  a37Law_private_of_comparison F cutoff q0 ε V W (Pbar I (logJOf β σ Cσ D) ζ rip) hA35 hA24 hV hW
    (hTVin_A50 I hC0 hC hPre D rip hP hWk hCσ hA28 hD hrip) henv hPbar hεa0 hεa hb1 hq0 hweight hε

end Privacy

/-! ## 4. The density form of (A.42) and the representation `hP` of `P̄_G` -/

section Reflection

variable {n : ℕ}

private lemma clip_neg (u : ℝ) : KS1694Rounding.clip (-u) = -KS1694Rounding.clip u := by
  simp only [KS1694Rounding.clip, max_def, min_def]
  split_ifs <;> linarith

private lemma ber_swap (p : unitInterval) :
    bernoulliMeasure false true p = bernoulliMeasure true false (unitInterval.symm p) := by
  rw [bernoulliMeasure_def, bernoulliMeasure_def, unitInterval.symm_symm, add_comm]

/-- **The rounding kernel commutes with `y ↦ -y`**: rounding `-y` gives the flipped labels of
rounding `y` (the rounding probabilities (A.46) satisfy `p_i(-y) = 1 - p_i(y)`). -/
theorem roundKernel_neg {Mr : ℝ} (hMr : 0 < Mr) (y : E n) :
    KSWalkSim.roundKernel Mr (-y) = (KSWalkSim.roundKernel Mr y).map (fun x i => !x i) := by
  rw [KSWalkSim.roundKernel_eq_sourceLaw hMr, KSWalkSim.roundKernel_eq_sourceLaw hMr]
  unfold KS1694Rounding.sourceLaw KS1694Rounding.clippedLaw KS1694Rounding.roundingLaw
  have hsf : ∀ i, SigmaFinite ((KS1694Rounding.coordinateLaw
      (KS1694Rounding.biases (1 / (2 * Mr)) fun j => Real.sqrt n * y j)
      (fun j => KS1694Rounding.clip_mem_Icc (2 * (1 / (2 * Mr)) * (Real.sqrt n * y j))) i).map
        not) := by
    intro i
    unfold KS1694Rounding.coordinateLaw
    rw [map_bernoulliMeasure' _ _ (measurable_of_countable _)]
    infer_instance
  rw [Measure.pi_map_pi (hμ := hsf) (f := fun _ : Fin n => (not : Bool → Bool))
    (fun i => (measurable_of_countable _).aemeasurable)]
  congr 1
  funext i
  unfold KS1694Rounding.coordinateLaw
  rw [map_bernoulliMeasure' _ _ (measurable_of_countable _), Bool.not_true, Bool.not_false,
    ber_swap]
  congr 1
  apply Subtype.ext
  simp only [KS1694Rounding.biasProbability, unitInterval.coe_symm_eq, KS1694Rounding.biases,
    PiLp.neg_apply]
  rw [show 2 * (1 / (2 * Mr)) * (Real.sqrt n * -y i) =
      -(2 * (1 / (2 * Mr)) * (Real.sqrt n * y i)) by ring, clip_neg]
  ring

/-- The rounding kernel as discrete laws, `ρ(y) = ⊗ᵢ Bernoulli(pᵢ(y))` of (A.46). -/
def roundPMF (Mr : ℝ) (y : E n) : PMF (Fin n → Bool) := (KSWalkSim.roundKernel Mr y).toPMF

private lemma preimage_flip (x : Fin n → Bool) :
    (fun (y : Fin n → Bool) (i : Fin n) => !y i) ⁻¹' {x} = {fun i => !x i} := by
  ext y
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · rintro rfl
    funext i
    simp
  · rintro rfl
    funext i
    simp

/-- `ρ(-y)(x) = ρ(y)(-x)`. -/
theorem roundKernel_neg_apply {Mr : ℝ} (hMr : 0 < Mr) (y : E n) (x : Fin n → Bool) :
    KSWalkSim.roundKernel Mr (-y) {x} = KSWalkSim.roundKernel Mr y {fun i => !x i} := by
  rw [roundKernel_neg hMr, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton x), preimage_flip]

end Reflection

section AvgDensity

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] [Fintype Ω] [MeasurableSingletonClass Ω]

/-- The density of the averaged comparison law `p̄⁺ = ν(𝓔)⁻¹ ∫_𝓔 p⁺_ω dν`:
`p̄⁺(y) = Σ_ω ν(ω | 𝓔) w_ω(y) / ∫ w_ω`. -/
def avgDensity (ν : Measure Ω) (w : Ω → E n → ℝ) (Acc : Set Ω) (y : E n) : ℝ :=
  ∑ ω, ((ν[|Acc]) {ω}).toReal * (w ω y / ∫ x, w ω x)

variable {ν : Measure Ω} [IsProbabilityMeasure ν] {R L ξ θ : ℝ} {f : E n → ℝ}
  {w : Ω → E n → ℝ} {Acc : Set Ω}

omit [Fintype Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure ν] in
private lemma mem_of_cond_ne_zero (h : CachedSetting ν n R L ξ θ f w Acc) {ω : Ω}
    (hω : (ν[|Acc]) {ω} ≠ 0) : ω ∈ Acc := by
  by_contra hn
  apply hω
  rw [ProbabilityTheory.cond_apply h.measurableSet_acc]
  have he : Acc ∩ {ω} = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
      not_and]
    rintro hx rfl
    exact hn hx
  rw [he, measure_empty, mul_zero]

omit [Fintype Ω] [MeasurableSingletonClass Ω] in
private lemma acc_ne_zero' (h : CachedSetting ν n R L ξ θ f w Acc) (hθ1 : θ < 1) :
    ν Acc ≠ 0 := by
  intro h0
  have hab : ν Acc + ν Accᶜ = 1 := by
    rw [measure_add_measure_compl h.measurableSet_acc, measure_univ]
  rw [h0, zero_add] at hab
  have := h.acc_compl_le
  rw [hab] at this
  exact absurd this (not_le.2 (ENNReal.ofReal_lt_one.2 hθ1))

omit [Fintype Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure ν] in
private lemma goodWeight_of_acc (h : CachedSetting ν n R L ξ θ f w Acc) {ω : Ω}
    (hω : ω ∈ Acc) : GoodWeight (w ω) R := by
  obtain ⟨c, hc, hcw⟩ := h.comparison ω hω
  exact ballMix_goodWeight h.logConcave h.integrable
    (h.measurable_weight.comp measurable_prodMk_left) h.support hc hcw

omit [Fintype Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure ν] in
private lemma integral_weight_pos (h : CachedSetting ν n R L ξ θ f w Acc) {ω : Ω}
    (hω : ω ∈ Acc) : 0 < ∫ x, w ω x := by
  have hw := goodWeight_of_acc h hω
  rw [integral_pos_iff_support_of_nonneg hw.nonneg hw.integrable]
  refine lt_of_lt_of_le (measure_closedBall_pos volume 0 h.R_pos) (measure_mono ?_)
  intro x hx
  exact (hw.pos x hx).ne'

omit [Fintype Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure ν] in
/-- For an accurate field, `e^{-2ξ} f ≤ p⁺_ω ≤ e^{2ξ} f` pointwise. -/
private lemma weight_ratio_compare (h : CachedSetting ν n R L ξ θ f w Acc) {ω : Ω}
    (hω : ω ∈ Acc) (y : E n) :
    w ω y / ∫ x, w ω x ≤ Real.exp (2 * ξ) * f y ∧
      Real.exp (-(2 * ξ)) * f y ≤ w ω y / ∫ x, w ω x := by
  obtain ⟨c, hc, hcw⟩ := h.comparison ω hω
  have hgw := goodWeight_of_acc h hω
  have hZ := integral_weight_pos h hω
  have hA : 0 < c * ∫ x, w ω x := mul_pos hc hZ
  have hI1 : Real.exp (-ξ) ≤ c * ∫ x, w ω x := by
    rw [← integral_const_mul]
    calc Real.exp (-ξ) = ∫ x, Real.exp (-ξ) * f x := by
          rw [integral_const_mul, h.integral_eq_one, mul_one]
      _ ≤ ∫ x, c * w ω x :=
          integral_mono (h.integrable.const_mul _) (hgw.integrable.const_mul _)
            (fun x => (hcw x).1)
  have hI2 : c * ∫ x, w ω x ≤ Real.exp ξ := by
    rw [← integral_const_mul]
    calc ∫ x, c * w ω x ≤ ∫ x, Real.exp ξ * f x :=
          integral_mono (hgw.integrable.const_mul _) (h.integrable.const_mul _)
            (fun x => (hcw x).2)
      _ = Real.exp ξ := by rw [integral_const_mul, h.integral_eq_one, mul_one]
  have hf0 : 0 ≤ f y := h.logConcave.1 y
  have e : w ω y / ∫ x, w ω x = (c * w ω y) / (c * ∫ x, w ω x) := by
    field_simp
  rw [e]
  constructor
  · calc (c * w ω y) / (c * ∫ x, w ω x) ≤ (Real.exp ξ * f y) / Real.exp (-ξ) :=
          div_le_div₀ (by positivity) (hcw y).2 (Real.exp_pos _) hI1
      _ = Real.exp (2 * ξ) * f y := by
          rw [Real.exp_neg, div_inv_eq_mul, show 2 * ξ = ξ + ξ by ring, Real.exp_add]
          ring
  · calc Real.exp (-(2 * ξ)) * f y = (Real.exp (-ξ) * f y) / Real.exp ξ := by
          rw [show -(2 * ξ) = -ξ + -ξ by ring, Real.exp_add, Real.exp_neg ξ]
          field_simp
      _ ≤ (c * w ω y) / (c * ∫ x, w ω x) :=
          div_le_div₀ (mul_nonneg hc.le (hgw.nonneg y)) (hcw y).1 hA hI2

/-- **(A.42), density form for the oriented component**: `e^{-2ξ} f ≤ p̄⁺ ≤ e^{2ξ} f`
pointwise. -/
theorem avgDensity_compare (h : CachedSetting ν n R L ξ θ f w Acc) (hθ1 : θ < 1) (y : E n) :
    avgDensity ν w Acc y ≤ Real.exp (2 * ξ) * f y ∧
      Real.exp (-(2 * ξ)) * f y ≤ avgDensity ν w Acc y := by
  have := cond_isProbabilityMeasure (μ := ν) (acc_ne_zero' h hθ1)
  have hsum : ∑ ω, ((ν[|Acc]) {ω}).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun ω _ => measure_ne_top _ _), sum_measure_singleton,
      Finset.coe_univ, measure_univ, ENNReal.toReal_one]
  have hterm : ∀ ω, ((ν[|Acc]) {ω}).toReal * (w ω y / ∫ x, w ω x) ≤
      ((ν[|Acc]) {ω}).toReal * (Real.exp (2 * ξ) * f y) ∧
      ((ν[|Acc]) {ω}).toReal * (Real.exp (-(2 * ξ)) * f y) ≤
      ((ν[|Acc]) {ω}).toReal * (w ω y / ∫ x, w ω x) := by
    intro ω
    by_cases hω : (ν[|Acc]) {ω} = 0
    · simp [hω]
    · have hb := weight_ratio_compare h (mem_of_cond_ne_zero h hω) y
      exact ⟨mul_le_mul_of_nonneg_left hb.1 ENNReal.toReal_nonneg,
        mul_le_mul_of_nonneg_left hb.2 ENNReal.toReal_nonneg⟩
  unfold avgDensity
  constructor
  · calc ∑ ω, ((ν[|Acc]) {ω}).toReal * (w ω y / ∫ x, w ω x)
        ≤ ∑ ω, ((ν[|Acc]) {ω}).toReal * (Real.exp (2 * ξ) * f y) :=
          Finset.sum_le_sum fun ω _ => (hterm ω).1
      _ = Real.exp (2 * ξ) * f y := by rw [← Finset.sum_mul, hsum, one_mul]
  · calc Real.exp (-(2 * ξ)) * f y
        = ∑ ω, ((ν[|Acc]) {ω}).toReal * (Real.exp (-(2 * ξ)) * f y) := by
          rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ ω, ((ν[|Acc]) {ω}).toReal * (w ω y / ∫ x, w ω x) :=
          Finset.sum_le_sum fun ω _ => (hterm ω).2

/-- The averaged density is nonnegative. -/
theorem avgDensity_nonneg (h : CachedSetting ν n R L ξ θ f w Acc) (hθ1 : θ < 1) (y : E n) :
    0 ≤ avgDensity ν w Acc y :=
  le_trans (mul_nonneg (Real.exp_pos _).le (h.logConcave.1 y)) (avgDensity_compare h hθ1 y).2

/-- The averaged density vanishes off `B(0, R)`. -/
theorem avgDensity_eq_zero (h : CachedSetting ν n R L ξ θ f w Acc) (hθ1 : θ < 1) {y : E n}
    (hy : y ∉ closedBall (0 : E n) R) : avgDensity ν w Acc y = 0 := by
  have hf : f y = 0 := by
    have h1 := h.logConcave.1 y
    have h2 : ¬ 0 < f y := fun hp => hy (h.support ▸ hp)
    linarith [not_lt.mp h2]
  have := avgDensity_compare h hθ1 y
  rw [hf, mul_zero] at this
  linarith [this.1, this.2]

omit [MeasurableSingletonClass Ω] [IsProbabilityMeasure ν] in
private lemma measurable_avgDensity (h : CachedSetting ν n R L ξ θ f w Acc) :
    Measurable (avgDensity ν w Acc) := by
  unfold avgDensity
  refine Finset.measurable_sum _ fun ω _ => ?_
  exact ((h.measurable_weight.comp measurable_prodMk_left).div_const _).const_mul _

omit [IsProbabilityMeasure ν] in
/-- **The averaged comparison law has density `p̄⁺`**: `avgLaw ν w 𝓔 = p̄⁺ · Lebesgue`. -/
theorem avgLaw_eq_withDensity (h : CachedSetting ν n R L ξ θ f w Acc) :
    avgLaw ν w Acc = volume.withDensity (fun y => ENNReal.ofReal (avgDensity ν w Acc y)) := by
  ext S hS
  have hnn : ∀ ω y, 0 ≤ ((ν[|Acc]) {ω}).toReal * (w ω y / ∫ x, w ω x) := by
    intro ω y
    by_cases hω : (ν[|Acc]) {ω} = 0
    · simp [hω]
    · have hm := mem_of_cond_ne_zero h hω
      exact mul_nonneg ENNReal.toReal_nonneg
        (div_nonneg ((goodWeight_of_acc h hm).nonneg y) (integral_weight_pos h hm).le)
  rw [avgLaw, Measure.bind_apply hS (measurable_of_countable _).aemeasurable, lintegral_fintype,
    withDensity_apply _ hS]
  have hfun : (fun y => ENNReal.ofReal (avgDensity ν w Acc y)) = fun y =>
      ∑ ω, ENNReal.ofReal (((ν[|Acc]) {ω}).toReal * (w ω y / ∫ x, w ω x)) := by
    funext y
    exact ENNReal.ofReal_sum_of_nonneg fun ω _ => hnn ω y
  rw [hfun, lintegral_finsetSum]
  swap
  · intro ω _
    exact (((h.measurable_weight.comp measurable_prodMk_left).div_const _).const_mul _).ennreal_ofReal
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : (ν[|Acc]) {ω} = 0
  · simp [hω]
  · have hm := mem_of_cond_ne_zero h hω
    have hZ := integral_weight_pos h hm
    have hw0 := (goodWeight_of_acc h hm).nonneg
    have hwm : Measurable (w ω) := h.measurable_weight.comp measurable_prodMk_left
    have e : ∀ y, ENNReal.ofReal (((ν[|Acc]) {ω}).toReal * (w ω y / ∫ x, w ω x)) =
        ((ν[|Acc]) {ω}) * (ENNReal.ofReal (∫ x, w ω x))⁻¹ * ENNReal.ofReal (w ω y) := by
      intro y
      rw [show ((ν[|Acc]) {ω}).toReal * (w ω y / ∫ x, w ω x) =
          (((ν[|Acc]) {ω}).toReal / ∫ x, w ω x) * w ω y by ring,
        ENNReal.ofReal_mul (div_nonneg ENNReal.toReal_nonneg hZ.le),
        ENNReal.ofReal_div_of_pos hZ, ENNReal.ofReal_toReal (measure_ne_top _ _), div_eq_mul_inv]
    simp_rw [e]
    rw [lintegral_const_mul _ hwm.ennreal_ofReal, weightLaw, Measure.smul_apply,
      withDensity_apply _ hS, smul_eq_mul]
    ring

end AvgDensity

section DensityA42

open PurePrivacy1694.KSA37

variable {n : ℕ} {Sk Tp : Type} [Fintype Sk] [Nonempty Sk] [Fintype Tp] [Nonempty Tp]
  (I : A37Inputs n Sk Tp)

/-- **The comparison density `p̄_{G,T} = E[p^sym_ω | 𝓔]`** of Lemma A.29:
`p̄_{G,T}(y) = (p̄⁺(y) + p̄⁺(-y))/2`. -/
def pbarSym (logJ : KSMain.Graph n → Sk → E n → ℝ) (ζ : ℝ) (G : KSMain.Graph n) (T : Sk)
    (y : E n) : ℝ :=
  (avgDensity (cacheMeasure I) (fieldW I G T) (accEvent I logJ ζ G T) y +
    avgDensity (cacheMeasure I) (fieldW I G T) (accEvent I logJ ζ G T) (-y)) / 2

/-- **(A.42), pointwise.** For a certified graph and an RIP sketch with valid data,
`e^{-ξ/8} p^sym ≤ p̄_{G,T} ≤ e^{ξ/8} p^sym` at every point, with
`p^sym(y) = (p⁺(y) + p⁺(-y))/2` the symmetrization of the target. -/
theorem pbarSym_compare (hPre : PrekopaMarginal) {m : ℕ} {β σ Cσ ζ ϑ Wout : ℝ}
    (D : KSMain.Graph n → Sk → ComponentData m n) (rip : Sk → Prop)
    (hP : FieldParams I β σ ζ ϑ) (hCσ : 0 < Cσ)
    (hA28 : I.A28Spec (logJOf β σ Cσ D) rip ζ ϑ Wout) {G : KSMain.Graph n}
    (hG : I.certified G) {T : Sk} (hT : rip T) (hD : (D G T).Valid β σ I.R) (y : E n) :
    pbarSym I (logJOf β σ Cσ D) ζ G T y ≤ Real.exp (I.ξ / 8) *
        ((target ((D G T).J β σ) I.α I.R y + target ((D G T).J β σ) I.α I.R (-y)) / 2) ∧
      Real.exp (-(I.ξ / 8)) *
          ((target ((D G T).J β σ) I.α I.R y + target ((D G T).J β σ) I.α I.R (-y)) / 2) ≤
        pbarSym I (logJOf β σ Cσ D) ζ G T y := by
  have hS := cachedSetting_A29 I hPre D rip hP hCσ hA28 hG hT hD
  have hθ1 : (I.keyBox.card : ℝ) * ϑ < 1 := by
    have h1 := hP.ϑ_card
    have : ((2 : ℝ) ^ (20 * n))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    linarith
  have h1 := avgDensity_compare hS hθ1 y
  have h2 := avgDensity_compare hS hθ1 (-y)
  rw [show 2 * (I.ξ / 16) = I.ξ / 8 by ring] at h1 h2
  unfold pbarSym
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- **The representation `hP` of `P̄_G`** (the form required by `KSCompare.comparison_envelope`):
for a certified graph, `P̄_G(x) = ∫ ∫_{ℬ_R} p̄_{G,T}(y) ρ(y)(x) dy dπ(T)` with `π` the RIP law of
the sketches and `ρ` the rounding kernel, for any discrete σ-algebra on the sketches. -/
theorem Pbar_eq_density [MeasurableSpace Sk] [MeasurableSingletonClass Sk]
    (hPre : PrekopaMarginal) {m : ℕ} {β σ Cσ ζ ϑ Wout : ℝ}
    (D : KSMain.Graph n → Sk → ComponentData m n) (rip : Sk → Prop)
    (hP : FieldParams I β σ ζ ϑ) (hCσ : 0 < Cσ) (hMr : 0 < I.Mr)
    (hA28 : I.A28Spec (logJOf β σ Cσ D) rip ζ ϑ Wout)
    (hD : ∀ G, I.certified G → ∀ T, rip T → (D G T).Valid β σ I.R)
    (hex : ∃ T, rip T) {G : KSMain.Graph n} (hG : I.certified G) (x : Fin n → Bool) :
    Pbar I (logJOf β σ Cσ D) ζ rip G x =
      ∫⁻ T, ∫⁻ y, ENNReal.ofReal (pbarSym I (logJOf β σ Cσ D) ζ G T y) * roundPMF I.Mr y x
        ∂(volume.restrict (closedBall (0 : E n) I.R)) ∂(ripLaw rip).toMeasure := by
  set logJ := logJOf β σ Cσ D with hlogJ
  have hθ1 : (I.keyBox.card : ℝ) * ϑ < 1 := by
    have h1 := hP.ϑ_card
    have : ((2 : ℝ) ^ (20 * n))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    linarith
  -- the per-sketch identity
  have hT : ∀ T, rip T → (2 : ℝ≥0∞)⁻¹ *
      (compBarLaw I logJ ζ G T x + compBarLaw I logJ ζ G T (fun i => !x i)) =
      ∫⁻ y, ENNReal.ofReal (pbarSym I logJ ζ G T y) * roundPMF I.Mr y x
        ∂(volume.restrict (closedBall (0 : E n) I.R)) := by
    intro T hT
    have hS := cachedSetting_A29 I hPre D rip hP hCσ hA28 hG hT (hD G hG T hT)
    set p := avgDensity (cacheMeasure I) (fieldW I G T) (accEvent I logJ ζ G T) with hp
    have hpm : Measurable p := measurable_avgDensity hS
    have hp0 : ∀ y, 0 ≤ p y := avgDensity_nonneg hS hθ1
    have := avgLaw_isProbability hS hθ1
    have hcb : IsProbabilityMeasure (compBar I logJ ζ G T) := by
      constructor
      rw [compBar, Measure.bind_apply MeasurableSet.univ
        (KSWalkSim.roundKernel I.Mr).measurable.aemeasurable]
      simp [measure_univ]
    have hlaw : ∀ z, compBarLaw I logJ ζ G T z =
        ∫⁻ y, ENNReal.ofReal (p y) * KSWalkSim.roundKernel I.Mr y {z} := by
      intro z
      rw [compBarLaw, ← PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z),
        toPMFOr_toMeasure, compBar, Measure.bind_apply (measurableSet_singleton z)
        (KSWalkSim.roundKernel I.Mr).measurable.aemeasurable, avgLaw_eq_withDensity hS,
        lintegral_withDensity_eq_lintegral_mul _ hpm.ennreal_ofReal
          ((KSWalkSim.roundKernel I.Mr).measurable_coe (measurableSet_singleton z))]
      rfl
    have hmk : Measurable fun y => KSWalkSim.roundKernel I.Mr y {x} :=
      (KSWalkSim.roundKernel I.Mr).measurable_coe (measurableSet_singleton x)
    have hflip : compBarLaw I logJ ζ G T (fun i => !x i) =
        ∫⁻ y, ENNReal.ofReal (p (-y)) * KSWalkSim.roundKernel I.Mr y {x} := by
      rw [hlaw]
      have hg : Measurable fun y => ENNReal.ofReal (p (-y)) * KSWalkSim.roundKernel I.Mr y {x} :=
        (hpm.comp measurable_neg).ennreal_ofReal.mul hmk
      rw [← (Measure.measurePreserving_neg volume).lintegral_comp hg]
      refine lintegral_congr fun y => ?_
      simp only [neg_neg]
      rw [roundKernel_neg_apply hMr]
    have hsupp : (Function.support fun y => ENNReal.ofReal (pbarSym I logJ ζ G T y) *
        roundPMF I.Mr y x) ⊆ closedBall (0 : E n) I.R := by
      intro y hy
      by_contra hyb
      apply hy
      have hyb' : -y ∉ closedBall (0 : E n) I.R := by
        rwa [mem_closedBall_zero_iff, norm_neg, ← mem_closedBall_zero_iff]
      have e1 : p y = 0 := avgDensity_eq_zero hS hθ1 hyb
      have e2 : p (-y) = 0 := avgDensity_eq_zero hS hθ1 hyb'
      show ENNReal.ofReal ((p y + p (-y)) / 2) * roundPMF I.Mr y x = 0
      rw [e1, e2]
      simp
    have hm1 : Measurable fun y => ENNReal.ofReal (p y) * KSWalkSim.roundKernel I.Mr y {x} :=
      hpm.ennreal_ofReal.mul hmk
    have hm3 : Measurable fun y => ENNReal.ofReal (p (-y)) * KSWalkSim.roundKernel I.Mr y {x} :=
      (hpm.comp measurable_neg).ennreal_ofReal.mul hmk
    have hm2 : Measurable fun y => ENNReal.ofReal (p y) * KSWalkSim.roundKernel I.Mr y {x} +
        ENNReal.ofReal (p (-y)) * KSWalkSim.roundKernel I.Mr y {x} := hm1.add hm3
    rw [setLIntegral_eq_of_support_subset hsupp, hlaw, hflip, ← lintegral_add_left hm1,
      ← lintegral_const_mul _ hm2]
    refine lintegral_congr fun y => ?_
    rw [roundPMF, Measure.toPMF_apply, pbarSym, ← hp, add_div,
      ENNReal.ofReal_add (div_nonneg (hp0 y) zero_le_two) (div_nonneg (hp0 (-y)) zero_le_two),
      ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
    simp only [div_eq_mul_inv]
    ring
  -- assemble
  have hsym : Pbar I logJ ζ rip G x = (2 : ℝ≥0∞)⁻¹ *
      (PbarPos I logJ ζ rip G x + PbarPos I logJ ζ rip G (fun i => !x i)) := by
    rw [Pbar, symLabelPMF, Measure.toPMF_apply, symLabels, Measure.smul_apply,
      Measure.add_apply, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton x),
      preimage_flip, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), smul_eq_mul]
  rw [hsym, PbarPos, PMF.bind_apply, PMF.bind_apply, tsum_fintype, tsum_fintype,
    lintegral_fintype, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton T)]
  by_cases h0 : ripLaw rip T = 0
  · simp [h0]
  · rw [← hT T (ripLaw_support rip hex h0)]
    ring

end DensityA42

end

end PurePrivacy1694.KSField
