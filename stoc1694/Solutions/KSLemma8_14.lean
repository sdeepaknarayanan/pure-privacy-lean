import Solutions.CitedAnalysis
import Solutions.KSLatentScore

set_option autoImplicit false

/-!
# Lemma 8.14 ("Log-concavity of a localized component")

This file proves Lemma 8.14 of submission 1694 (printed p.75) and the regularity bound stated
after it, for general data. Let `u : ℝᵐ → ℝⁿ` be `C²` on an open set containing the closed ball
`B = B(c, ρ)`, with `‖u‖ = 1` and `‖D(Du(·)[v])(z)[v]‖ ≤ K ‖v‖²` on `B` (the form of (8.27)), let
`F + a ‖·‖²` be concave on `B`, and assume the scale condition `K (R + 2) / σ² ≤ 2 β a`
(the form of (8.31)). Put `ψ(z, y) = β F(z) - ‖y - u(z)‖² / (2σ²)` and
`J(y) = ∫_B exp (κ ψ(z, y)) dz`; the paper's `J⁺` is `J` with `κ = n`, up to the constant
`C_σ`, which plays no role.

The Prékopa–Leindler marginal theorem enters ONLY as the hypothesis `PrekopaMarginal` of
`Solutions.CitedAnalysis`; nothing about it is assumed or proved here.

## Main statements

* `lemma8_14_joint`: `ψ` is jointly concave on `B × B(0, R + 1)`. The proof splits
  `ψ = β (F + a ‖z‖²) + g` and shows `g` concave along every segment from the second-derivative
  bound `-2βa‖v‖² - ‖e - Du[v]‖²/σ² + ⟪y - u, D²u[v, v]⟫/σ² ≤ 0`.
* `lemma8_14_marginal`: given `PrekopaMarginal`, `J` extended by zero off `B(0, R + 1)` is
  log-concave.
* `J_pos`, `lemma8_14_logLipschitz`: `J > 0`, and `log J` is `κ (R + 2) / σ²`-Lipschitz on
  `B(0, R + 1)`. No differentiation under the integral is used: the integrands at `y` and `y'`
  differ pointwise by a factor at most `exp (κ (R + 2) ‖y - y'‖ / σ²)`.
* `lemma8_14`: the four statements together.
* `latentScore_add_sq`, `latentScore_continuous`, `F_plus_concave_of_latentScore`: the
  paper's `F_G` is the latent score of `Solutions.KSLatentScore`, it is continuous, and
  `F_G + a ‖z‖²` is concave on every convex set.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

namespace PurePrivacy1694.KSLogConcave

open PurePrivacy1694.Cited

/-- Concavity on a convex set follows from concavity along every segment. -/
private lemma concaveOn_of_segment {X : Type*} [AddCommGroup X] [Module ℝ X] {s : Set X}
    (hs : Convex ℝ s) {g : X → ℝ}
    (h : ∀ p ∈ s, ∀ q ∈ s, ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t => g (p + t • (q - p)))) :
    ConcaveOn ℝ s g := by
  refine ⟨hs, fun p hp q hq a b ha hb hab => ?_⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_refl _, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  have key := (h p hp q hq).2 h0 h1 ha hb hab
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel, smul_eq_mul, mul_zero, mul_one,
    zero_add] at key
  have ha' : a = 1 - b := by linarith
  subst ha'
  have hpt : (1 - b) • p + b • q = p + b • (q - p) := by module
  rw [hpt]
  simpa only [smul_eq_mul] using key

/-- The line `t ↦ x + t v` has derivative `v`. -/
private lemma hasDerivAt_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x v : V) (t : ℝ) : HasDerivAt (fun t : ℝ => x + t • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add x

variable {m n : ℕ}

/-- The smooth part `g (z, y) = -β a ‖z‖² - ‖y - u z‖² / (2σ²)` is concave on the product of
balls. -/
private lemma smoothPart_concave {c : E m} {ρ : ℝ} {U : Set (E m)} (hU : IsOpen U)
    (hcU : closedBall c ρ ⊆ U) {u : E m → E n} (hu : ContDiffOn ℝ 2 u U)
    (hu1 : ∀ z ∈ closedBall c ρ, ‖u z‖ = 1) {K : ℝ}
    (hD2 : ∀ z ∈ closedBall c ρ, ∀ v,
      ‖fderiv ℝ (fun z' => fderiv ℝ u z' v) z v‖ ≤ K * ‖v‖ ^ 2)
    {β a σ R : ℝ} (hσ : 0 < σ) (hR : 0 ≤ R)
    (hscale : K * (R + 2) / σ ^ 2 ≤ 2 * β * a) :
    ConcaveOn ℝ (closedBall c ρ ×ˢ closedBall (0 : E n) (R + 1))
      (fun p : E m × E n => -(β * a) * ‖p.1‖ ^ 2 - ‖p.2 - u p.1‖ ^ 2 / (2 * σ ^ 2)) := by
  have hconv : Convex ℝ (closedBall c ρ ×ˢ closedBall (0 : E n) (R + 1)) :=
    (convex_closedBall c ρ).prod (convex_closedBall 0 (R + 1))
  refine concaveOn_of_segment hconv (fun p hp q hq => ?_)
  set v : E m := q.1 - p.1 with hv
  set e : E n := q.2 - p.2 with he
  -- points of the segment
  have hzt : ∀ t ∈ Icc (0 : ℝ) 1, p.1 + t • v ∈ closedBall c ρ := fun t ht =>
    (convex_closedBall c ρ).add_smul_sub_mem hp.1 hq.1 ht
  have hyt : ∀ t ∈ Icc (0 : ℝ) 1, p.2 + t • e ∈ closedBall (0 : E n) (R + 1) := fun t ht =>
    (convex_closedBall (0 : E n) (R + 1)).add_smul_sub_mem hp.2 hq.2 ht
  -- differentiability of `u` and of `z ↦ Du(z)[v]` on `U`
  have hdu : ∀ z ∈ U, DifferentiableAt ℝ u z := fun z hz =>
    (hu.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)
  have hddu : ∀ z ∈ U, DifferentiableAt ℝ (fun z' => fderiv ℝ u z' v) z := by
    intro z hz
    have h2 : ContDiffAt ℝ 2 u z := hu.contDiffAt (hU.mem_nhds hz)
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ u) z := h2.fderiv_right (by norm_num)
    exact (h1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const v)
  set D1 : ℝ → E n := fun t => fderiv ℝ u (p.1 + t • v) v with hD1
  set D2 : ℝ → E n := fun t => fderiv ℝ (fun z' => fderiv ℝ u z' v) (p.1 + t • v) v with hD2'
  set wt : ℝ → E n := fun t => p.2 + t • e - u (p.1 + t • v) with hwt
  have hderu : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => u (p.1 + t • v)) (D1 t) t := fun t ht =>
    (hdu _ (hcU (hzt t ht))).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line p.1 v t)
  have hderD1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt D1 (D2 t) t := fun t ht => by
    have h := (hddu _ (hcU (hzt t ht))).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line p.1 v t)
    exact h
  have hderw : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt wt (e - D1 t) t := fun t ht =>
    (hasDerivAt_line p.2 e t).sub (hderu t ht)
  set f' : ℝ → ℝ := fun t =>
    -(β * a) * (2 * ⟪p.1 + t • v, v⟫) - 2 * ⟪wt t, e - D1 t⟫ / (2 * σ ^ 2) with hf'
  set f'' : ℝ → ℝ := fun t =>
    -(β * a) * (2 * (⟪p.1 + t • v, (0 : E m)⟫ + ⟪v, v⟫)) -
      2 * (⟪wt t, -D2 t⟫ + ⟪e - D1 t, e - D1 t⟫) / (2 * σ ^ 2) with hf''
  have hder1 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => -(β * a) * ‖p.1 + t • v‖ ^ 2 - ‖wt t‖ ^ 2 / (2 * σ ^ 2))
        (f' t) t := fun t ht =>
    (((hasDerivAt_line p.1 v t).norm_sq).const_mul (-(β * a))).sub
      (((hderw t ht).norm_sq).div_const (2 * σ ^ 2))
  have hder2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f' (f'' t) t := fun t ht =>
    ((((hasDerivAt_line p.1 v t).inner ℝ (hasDerivAt_const t v)).const_mul 2).const_mul
      (-(β * a))).sub
      ((((hderw t ht).inner ℝ ((hderD1 t ht).const_sub e)).const_mul 2).div_const (2 * σ ^ 2))
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hscale' : K * (R + 2) ≤ 2 * β * a * σ ^ 2 := (div_le_iff₀ hσ2).mp hscale
  have hneg : ∀ t ∈ Icc (0 : ℝ) 1, f'' t ≤ 0 := by
    intro t ht
    have hw : ‖wt t‖ ≤ R + 2 := by
      have h1 : ‖p.2 + t • e‖ ≤ R + 1 := by
        simpa only [mem_closedBall, dist_zero_right] using hyt t ht
      have h2 : ‖u (p.1 + t • v)‖ = 1 := hu1 _ (hzt t ht)
      calc ‖wt t‖ ≤ ‖p.2 + t • e‖ + ‖u (p.1 + t • v)‖ := norm_sub_le _ _
        _ ≤ R + 2 := by linarith
    have hD2b : ‖D2 t‖ ≤ K * ‖v‖ ^ 2 := hD2 _ (hzt t ht) v
    have hI : ⟪wt t, D2 t⟫ ≤ (R + 2) * (K * ‖v‖ ^ 2) :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul hw hD2b (norm_nonneg _) (by linarith))
    have hN : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
    have hKN := mul_le_mul_of_nonneg_right hscale' hN
    have hP : 0 ≤ ‖e - D1 t‖ ^ 2 := sq_nonneg _
    have hval : f'' t = (⟪wt t, D2 t⟫ - ‖e - D1 t‖ ^ 2 - 2 * β * a * σ ^ 2 * ‖v‖ ^ 2) / σ ^ 2 := by
      simp only [hf'', inner_zero_right, inner_neg_right, real_inner_self_eq_norm_sq]
      field_simp
      ring
    rw [hval, div_le_iff₀ hσ2, zero_mul]
    nlinarith
  have hint : interior (Icc (0 : ℝ) 1) ⊆ Icc (0 : ℝ) 1 := interior_subset
  have hmain : ConcaveOn ℝ (Icc (0 : ℝ) 1)
      (fun t : ℝ => -(β * a) * ‖p.1 + t • v‖ ^ 2 - ‖wt t‖ ^ 2 / (2 * σ ^ 2)) :=
    concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1)
      (fun t ht => (hder1 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hder1 t (hint ht)).hasDerivWithinAt)
      (fun t ht => (hder2 t (hint ht)).hasDerivWithinAt)
      (fun t ht => hneg t (hint ht))
  exact hmain

/-- The joint log-density `ψ(z, y) = β F(z) - ‖y - u(z)‖² / (2σ²)` of Lemma 8.14. -/
noncomputable def psi (β σ : ℝ) (F : E m → ℝ) (u : E m → E n) (p : E m × E n) : ℝ :=
  β * F p.1 - ‖p.2 - u p.1‖ ^ 2 / (2 * σ ^ 2)

/-- The localized component `J(y) = ∫_{B(c, ρ)} exp (κ ψ(z, y)) dz` of Lemma 8.14. -/
noncomputable def J (β σ κ ρ : ℝ) (c : E m) (F : E m → ℝ) (u : E m → E n) (y : E n) : ℝ :=
  ∫ z in closedBall c ρ, Real.exp (κ * psi β σ F u (z, y))

/-- **Lemma 8.14, joint concavity.** `ψ` is jointly concave on `B(c, ρ) × B(0, R + 1)`. -/
theorem lemma8_14_joint {c : E m} {ρ : ℝ} {U : Set (E m)} (hU : IsOpen U)
    (hcU : closedBall c ρ ⊆ U) {u : E m → E n} (hu : ContDiffOn ℝ 2 u U)
    (hu1 : ∀ z ∈ closedBall c ρ, ‖u z‖ = 1) {K : ℝ}
    (hD2 : ∀ z ∈ closedBall c ρ, ∀ v,
      ‖fderiv ℝ (fun z' => fderiv ℝ u z' v) z v‖ ≤ K * ‖v‖ ^ 2)
    {F : E m → ℝ} {β a σ R : ℝ}
    (hFc : ConcaveOn ℝ (closedBall c ρ) (fun z => F z + a * ‖z‖ ^ 2))
    (hβ : 0 ≤ β) (hσ : 0 < σ) (hR : 0 ≤ R)
    (hscale : K * (R + 2) / σ ^ 2 ≤ 2 * β * a) :
    ConcaveOn ℝ (closedBall c ρ ×ˢ closedBall (0 : E n) (R + 1)) (psi β σ F u) := by
  have hconv : Convex ℝ (closedBall c ρ ×ˢ closedBall (0 : E n) (R + 1)) :=
    (convex_closedBall c ρ).prod (convex_closedBall 0 (R + 1))
  have h1 : ConcaveOn ℝ (closedBall c ρ ×ˢ closedBall (0 : E n) (R + 1))
      (fun p : E m × E n => β • ((fun z => F z + a * ‖z‖ ^ 2) ∘ LinearMap.fst ℝ (E m) (E n)) p) :=
    ((hFc.comp_linearMap (LinearMap.fst ℝ (E m) (E n))).smul hβ).subset
      (fun p hp => hp.1) hconv
  have h2 := smoothPart_concave hU hcU hu hu1 hD2 (β := β) (a := a) hσ hR hscale
  refine (h1.add h2).congr (fun p _ => ?_)
  simp only [Function.comp_apply, LinearMap.fst_apply, smul_eq_mul, Pi.add_apply, psi]
  ring

/-- `exp (κ φ)` extended by zero off a convex set where `φ` is concave is log-concave. -/
private lemma logConcave_indicator_exp {V : Type*} [AddCommGroup V] [Module ℝ V] {T : Set V}
    {φ : V → ℝ} (hφ : ConcaveOn ℝ T φ) {κ : ℝ} (hκ : 0 ≤ κ) :
    LogConcave (T.indicator (fun x => Real.exp (κ * φ x))) := by
  have hnn : ∀ x, 0 ≤ T.indicator (fun x => Real.exp (κ * φ x)) x :=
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
      nlinarith [mul_le_mul_of_nonneg_left hc hκ]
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

/-- The integrand `z ↦ exp (κ ψ(z, y))` is continuous on `B(c, ρ)`. -/
private lemma continuousOn_integrand {c : E m} {ρ : ℝ} {U : Set (E m)}
    (hcU : closedBall c ρ ⊆ U) {u : E m → E n} (hu : ContDiffOn ℝ 2 u U)
    {F : E m → ℝ} (hF : ContinuousOn F (closedBall c ρ)) (β σ κ : ℝ) (y : E n) :
    ContinuousOn (fun z => Real.exp (κ * psi β σ F u (z, y))) (closedBall c ρ) := by
  have hu' : ContinuousOn u (closedBall c ρ) := hu.continuousOn.mono hcU
  exact (continuousOn_const.mul ((continuousOn_const.mul hF).sub
    (((continuousOn_const.sub hu').norm.pow 2).div_const _))).rexp

/-- The integrand is integrable on `B(c, ρ)`. -/
private lemma integrableOn_integrand {c : E m} {ρ : ℝ} {U : Set (E m)}
    (hcU : closedBall c ρ ⊆ U) {u : E m → E n} (hu : ContDiffOn ℝ 2 u U)
    {F : E m → ℝ} (hF : ContinuousOn F (closedBall c ρ)) (β σ κ : ℝ) (y : E n) :
    IntegrableOn (fun z => Real.exp (κ * psi β σ F u (z, y))) (closedBall c ρ) :=
  (continuousOn_integrand hcU hu hF β σ κ y).integrableOn_compact (isCompact_closedBall c ρ)

open scoped Classical in
/-- **Lemma 8.14, log-concavity.** Given the Prékopa marginal theorem as a hypothesis, the
component `J`, extended by zero off `B(0, R + 1)`, is log-concave. -/
theorem lemma8_14_marginal (hPre : PrekopaMarginal) {c : E m} {ρ : ℝ} {U : Set (E m)}
    (hU : IsOpen U) (hcU : closedBall c ρ ⊆ U) {u : E m → E n} (hu : ContDiffOn ℝ 2 u U)
    (hu1 : ∀ z ∈ closedBall c ρ, ‖u z‖ = 1) {K : ℝ}
    (hD2 : ∀ z ∈ closedBall c ρ, ∀ v,
      ‖fderiv ℝ (fun z' => fderiv ℝ u z' v) z v‖ ≤ K * ‖v‖ ^ 2)
    {F : E m → ℝ} {β a σ R κ : ℝ} (hF : ContinuousOn F (closedBall c ρ))
    (hFc : ConcaveOn ℝ (closedBall c ρ) (fun z => F z + a * ‖z‖ ^ 2))
    (hβ : 0 ≤ β) (hσ : 0 < σ) (hR : 0 ≤ R) (hκ : 0 ≤ κ)
    (hscale : K * (R + 2) / σ ^ 2 ≤ 2 * β * a) :
    LogConcave (fun y => if y ∈ closedBall (0 : E n) (R + 1) then J β σ κ ρ c F u y else 0) := by
  classical
  set S := closedBall c ρ ×ˢ closedBall (0 : E n) (R + 1) with hS
  set g : E n × E m →ₗ[ℝ] E m × E n := (LinearEquiv.prodComm ℝ (E n) (E m)).toLinearMap with hg
  set T : Set (E n × E m) := g ⁻¹' S with hT
  have hTmem : ∀ p : E n × E m, p ∈ T ↔ p.2 ∈ closedBall c ρ ∧ p.1 ∈ closedBall (0 : E n) (R + 1) :=
    fun p => Iff.rfl
  set φ : E n × E m → ℝ := fun p => Real.exp (κ * psi β σ F u (p.2, p.1)) with hφ
  set f : E n × E m → ℝ := T.indicator φ with hf
  have hconc : ConcaveOn ℝ T (fun p : E n × E m => psi β σ F u (p.2, p.1)) :=
    (lemma8_14_joint hU hcU hu hu1 hD2 hFc hβ hσ hR hscale).comp_linearMap g
  have hlc : LogConcave f := logConcave_indicator_exp hconc hκ
  have hTclosed : IsClosed T :=
    (isClosed_closedBall.preimage continuous_snd).inter
      (isClosed_closedBall.preimage continuous_fst)
  have hφc : ContinuousOn φ T := by
    have hu' : ContinuousOn u (closedBall c ρ) := hu.continuousOn.mono hcU
    have h1 : ContinuousOn (fun p : E n × E m => F p.2) T :=
      hF.comp continuous_snd.continuousOn (fun p hp => ((hTmem p).mp hp).1)
    have h2 : ContinuousOn (fun p : E n × E m => u p.2) T :=
      hu'.comp continuous_snd.continuousOn (fun p hp => ((hTmem p).mp hp).1)
    exact (continuousOn_const.mul ((continuousOn_const.mul h1).sub
      (((continuous_fst.continuousOn.sub h2).norm.pow 2).div_const _))).rexp
  have hmeas : Measurable f := by
    rw [hf, ← Set.piecewise_eq_indicator]
    exact hφc.measurable_piecewise continuousOn_const hTclosed.measurableSet
  have hsec : ∀ y, (fun z => f (y, z)) = if y ∈ closedBall (0 : E n) (R + 1) then
      (closedBall c ρ).indicator (fun z => Real.exp (κ * psi β σ F u (z, y))) else 0 := by
    intro y
    funext z
    by_cases hy : y ∈ closedBall (0 : E n) (R + 1)
    · by_cases hz : z ∈ closedBall c ρ
      · simp [hf, hy, hz, Set.indicator_of_mem ((hTmem (y, z)).mpr ⟨hz, hy⟩), hφ]
      · have hn : (y, z) ∉ T := fun h => hz ((hTmem (y, z)).mp h).1
        simp [hf, hy, hz, Set.indicator_of_notMem hn]
    · have hn : (y, z) ∉ T := fun h => hy ((hTmem (y, z)).mp h).2
      simp [hf, hy, Set.indicator_of_notMem hn]
  have hint : ∀ y, Integrable (fun z => f (y, z)) := by
    intro y
    rw [hsec y]
    split_ifs
    · exact (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_integrand hcU hu hF β σ κ y)
    · exact integrable_zero _ _ _
  have hmarg := hPre n m f hlc hmeas hint
  have heq : (fun y => if y ∈ closedBall (0 : E n) (R + 1) then J β σ κ ρ c F u y else 0) =
      fun y => ∫ z, f (y, z) := by
    funext y
    rw [hsec y]
    split_ifs
    · rw [integral_indicator measurableSet_closedBall]
      rfl
    · simp
  rw [heq]
  exact hmarg

/-- **Lemma 8.14, positivity.** The component `J` is positive. -/
theorem J_pos {c : E m} {ρ : ℝ} (hρ : 0 < ρ) {U : Set (E m)} (hcU : closedBall c ρ ⊆ U)
    {u : E m → E n} (hu : ContDiffOn ℝ 2 u U) {F : E m → ℝ}
    (hF : ContinuousOn F (closedBall c ρ)) (β σ κ : ℝ) (y : E n) :
    0 < J β σ κ ρ c F u y := by
  unfold J
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall (fun z => (Real.exp_pos _).le))
    (integrableOn_integrand hcU hu hF β σ κ y)]
  have hsupp : Function.support (fun z => Real.exp (κ * psi β σ F u (z, y))) = univ :=
    eq_univ_of_forall (fun z => (Real.exp_pos _).ne')
  rw [hsupp, univ_inter]
  exact measure_closedBall_pos volume c hρ

/-- Pointwise comparison of the integrands at two outputs. -/
private lemma J_le_exp_mul {c : E m} {ρ : ℝ} {U : Set (E m)} (hcU : closedBall c ρ ⊆ U)
    {u : E m → E n} (hu : ContDiffOn ℝ 2 u U) (hu1 : ∀ z ∈ closedBall c ρ, ‖u z‖ = 1)
    {F : E m → ℝ} (hF : ContinuousOn F (closedBall c ρ)) {β σ R κ : ℝ}
    (hσ : 0 < σ) (hR : 0 ≤ R) (hκ : 0 ≤ κ) {y y' : E n}
    (hy : y ∈ closedBall (0 : E n) (R + 1)) (hy' : y' ∈ closedBall (0 : E n) (R + 1)) :
    J β σ κ ρ c F u y ≤
      Real.exp (κ * (R + 2) * ‖y - y'‖ / σ ^ 2) * J β σ κ ρ c F u y' := by
  have hny : ‖y‖ ≤ R + 1 := by simpa only [mem_closedBall, dist_zero_right] using hy
  have hny' : ‖y'‖ ≤ R + 1 := by simpa only [mem_closedBall, dist_zero_right] using hy'
  have hσ2 : 0 < 2 * σ ^ 2 := by positivity
  have hpt : ∀ z ∈ closedBall c ρ, Real.exp (κ * psi β σ F u (z, y)) ≤
      Real.exp (κ * (R + 2) * ‖y - y'‖ / σ ^ 2) * Real.exp (κ * psi β σ F u (z, y')) := by
    intro z hz
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    set A := ‖y - u z‖ with hA
    set B := ‖y' - u z‖ with hB
    have huz : ‖u z‖ = 1 := hu1 z hz
    have hA2 : A ≤ R + 2 := by
      have := norm_sub_le y (u z)
      linarith
    have hB2 : B ≤ R + 2 := by
      have := norm_sub_le y' (u z)
      linarith
    have hBA : B - A ≤ ‖y - y'‖ := by
      have h := abs_norm_sub_norm_le (y' - u z) (y - u z)
      have he : (y' - u z) - (y - u z) = -(y - y') := by abel
      rw [he, norm_neg] at h
      exact (le_abs_self _).trans h
    have hA0 : 0 ≤ A := norm_nonneg _
    have hB0 : 0 ≤ B := norm_nonneg _
    have hd0 : 0 ≤ ‖y - y'‖ := norm_nonneg _
    have hdiff : B ^ 2 - A ^ 2 ≤ 2 * (R + 2) * ‖y - y'‖ := by
      have h1 : B ^ 2 - A ^ 2 = (B - A) * (B + A) := by ring
      have h2 : (B - A) * (B + A) ≤ ‖y - y'‖ * (B + A) :=
        mul_le_mul_of_nonneg_right hBA (by linarith)
      have h3 : ‖y - y'‖ * (B + A) ≤ ‖y - y'‖ * (2 * (R + 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) hd0
      linarith
    have key : κ * psi β σ F u (z, y) =
        κ * psi β σ F u (z, y') + κ * (B ^ 2 - A ^ 2) / (2 * σ ^ 2) := by
      simp only [psi, hA, hB]
      ring
    have hb : κ * (B ^ 2 - A ^ 2) / (2 * σ ^ 2) ≤ κ * (R + 2) * ‖y - y'‖ / σ ^ 2 := by
      calc κ * (B ^ 2 - A ^ 2) / (2 * σ ^ 2)
          ≤ κ * (2 * (R + 2) * ‖y - y'‖) / (2 * σ ^ 2) := by
            gcongr
        _ = κ * (R + 2) * ‖y - y'‖ / σ ^ 2 := by
            field_simp
    rw [key]
    linarith
  unfold J
  rw [← integral_const_mul]
  exact setIntegral_mono_on (integrableOn_integrand hcU hu hF β σ κ y)
    ((integrableOn_integrand hcU hu hF β σ κ y').const_mul _) measurableSet_closedBall hpt

/-- **Lemma 8.14, regularity.** `log J` is `κ (R + 2) / σ²`-Lipschitz on `B(0, R + 1)`. -/
theorem lemma8_14_logLipschitz {c : E m} {ρ : ℝ} (hρ : 0 < ρ) {U : Set (E m)}
    (hcU : closedBall c ρ ⊆ U) {u : E m → E n} (hu : ContDiffOn ℝ 2 u U)
    (hu1 : ∀ z ∈ closedBall c ρ, ‖u z‖ = 1) {F : E m → ℝ}
    (hF : ContinuousOn F (closedBall c ρ)) {β σ R κ : ℝ}
    (hσ : 0 < σ) (hR : 0 ≤ R) (hκ : 0 ≤ κ) :
    ∀ y ∈ closedBall (0 : E n) (R + 1), ∀ y' ∈ closedBall (0 : E n) (R + 1),
      |Real.log (J β σ κ ρ c F u y) - Real.log (J β σ κ ρ c F u y')| ≤
        κ * (R + 2) * ‖y - y'‖ / σ ^ 2 := by
  intro y hy y' hy'
  have hJ := J_pos hρ hcU hu hF β σ κ y
  have hJ' := J_pos hρ hcU hu hF β σ κ y'
  have hlog : ∀ x x' : E n, x ∈ closedBall (0 : E n) (R + 1) →
      x' ∈ closedBall (0 : E n) (R + 1) →
      Real.log (J β σ κ ρ c F u x) ≤
        κ * (R + 2) * ‖x - x'‖ / σ ^ 2 + Real.log (J β σ κ ρ c F u x') := by
    intro x x' hx hx'
    have h := J_le_exp_mul hcU hu hu1 hF (β := β) hσ hR hκ hx hx'
    have hpos := J_pos hρ hcU hu hF β σ κ x
    have hpos' := J_pos hρ hcU hu hF β σ κ x'
    calc Real.log (J β σ κ ρ c F u x)
        ≤ Real.log (Real.exp (κ * (R + 2) * ‖x - x'‖ / σ ^ 2) * J β σ κ ρ c F u x') :=
          Real.log_le_log hpos h
      _ = κ * (R + 2) * ‖x - x'‖ / σ ^ 2 + Real.log (J β σ κ ρ c F u x') := by
          rw [Real.log_mul (Real.exp_pos _).ne' hpos'.ne', Real.log_exp]
  have h1 := hlog y y' hy hy'
  have h2 := hlog y' y hy' hy
  rw [norm_sub_rev y' y] at h2
  rw [abs_sub_le_iff]
  constructor <;> linarith

open scoped Classical in
/-- **Lemma 8.14 with its regularity bound**: joint concavity of `ψ`, log-concavity of the
zero-extended `J` (given `PrekopaMarginal`), positivity of `J`, and the Lipschitz bound for
`log J` on `B(0, R + 1)`. -/
theorem lemma8_14 (hPre : PrekopaMarginal) {c : E m} {ρ : ℝ} (hρ : 0 < ρ) {U : Set (E m)}
    (hU : IsOpen U) (hcU : closedBall c ρ ⊆ U) {u : E m → E n} (hu : ContDiffOn ℝ 2 u U)
    (hu1 : ∀ z ∈ closedBall c ρ, ‖u z‖ = 1) {K : ℝ}
    (hD2 : ∀ z ∈ closedBall c ρ, ∀ v,
      ‖fderiv ℝ (fun z' => fderiv ℝ u z' v) z v‖ ≤ K * ‖v‖ ^ 2)
    {F : E m → ℝ} {β a σ R κ : ℝ} (hF : ContinuousOn F (closedBall c ρ))
    (hFc : ConcaveOn ℝ (closedBall c ρ) (fun z => F z + a * ‖z‖ ^ 2))
    (hβ : 0 ≤ β) (hσ : 0 < σ) (hR : 0 ≤ R) (hκ : 0 ≤ κ)
    (hscale : K * (R + 2) / σ ^ 2 ≤ 2 * β * a) :
    ConcaveOn ℝ (closedBall c ρ ×ˢ closedBall (0 : E n) (R + 1)) (psi β σ F u) ∧
      LogConcave
        (fun y => if y ∈ closedBall (0 : E n) (R + 1) then J β σ κ ρ c F u y else 0) ∧
      (∀ y, 0 < J β σ κ ρ c F u y) ∧
      ∀ y ∈ closedBall (0 : E n) (R + 1), ∀ y' ∈ closedBall (0 : E n) (R + 1),
        |Real.log (J β σ κ ρ c F u y) - Real.log (J β σ κ ρ c F u y')| ≤
          κ * (R + 2) * ‖y - y'‖ / σ ^ 2 :=
  ⟨lemma8_14_joint hU hcU hu hu1 hD2 hFc hβ hσ hR hscale,
    lemma8_14_marginal hPre hU hcU hu hu1 hD2 hF hFc hβ hσ hR hκ hscale,
    J_pos hρ hcU hu hF β σ κ,
    lemma8_14_logLipschitz hρ hcU hu hu1 hF hσ hR hκ⟩

/-! ## The latent score as the concave part `F` -/

section LatentScore

open KS1694Latent PurePrivacy1694KSScoreSensitivity KS1694ActualUsefulGraph

variable {N : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- A continuous midpoint-concave function on a real normed space is concave. -/
private lemma concaveOn_univ_of_midpoint {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : W → ℝ} (hG : Continuous G)
    (hmid : ∀ x y, (G x + G y) / 2 ≤ G ((1 / 2 : ℝ) • (x + y))) : ConcaveOn ℝ univ G := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  set g : ℝ → ℝ := fun t => G (x + t • (y - x)) - ((1 - t) * G x + t * G y) with hg
  have hgc : Continuous g := by
    simp only [hg]
    fun_prop
  have hgmid : ∀ s t, (g s + g t) / 2 ≤ g ((s + t) / 2) := by
    intro s t
    have h := hmid (x + s • (y - x)) (x + t • (y - x))
    have heq : (1 / 2 : ℝ) • ((x + s • (y - x)) + (x + t • (y - x))) =
        x + ((s + t) / 2) • (y - x) := by module
    rw [heq] at h
    simp only [hg]
    linarith
  have hg0 : g 0 = 0 := by simp [hg]
  have hg1 : g 1 = 0 := by simp [hg]
  have hgb : 0 ≤ g b := by
    by_contra hneg'
    have hneg : g b < 0 := not_le.mp hneg'
    obtain ⟨t1, ht1, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
      hgc.continuousOn
    have hb01 : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
    have hgt1 : g t1 < 0 := lt_of_le_of_lt (hmin hb01) hneg
    set M : Set ℝ := Icc (0 : ℝ) 1 ∩ {t | g t ≤ g t1} with hM
    have hMc : IsCompact M := isCompact_Icc.inter_right (isClosed_le hgc continuous_const)
    have hMne : M.Nonempty := ⟨t1, ht1, show g t1 ≤ g t1 from le_rfl⟩
    have ht0 := hMc.sInf_mem hMne
    set t0 := sInf M with ht0def
    have hlow : ∀ t ∈ M, t0 ≤ t := fun t ht => csInf_le hMc.bddBelow ht
    obtain ⟨⟨h00, h01⟩, hgt0⟩ := ht0
    have hgt0' : g t0 ≤ g t1 := hgt0
    have hpos : 0 < t0 := by
      rcases eq_or_lt_of_le h00 with h | h
      · rw [← h, hg0] at hgt0'
        linarith
      · exact h
    have hlt1 : t0 < 1 := by
      rcases eq_or_lt_of_le h01 with h | h
      · rw [h, hg1] at hgt0'
        linarith
      · exact h
    set d := min t0 (1 - t0) with hd
    have hd0 : 0 < d := lt_min hpos (by linarith)
    have hdl : d ≤ t0 := min_le_left _ _
    have hdr : d ≤ 1 - t0 := min_le_right _ _
    have hm1 : t0 - d ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hp1 : t0 + d ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hA : g t1 < g (t0 - d) := by
      by_contra hc'
      have hc : g (t0 - d) ≤ g t1 := not_lt.mp hc'
      have := hlow (t0 - d) ⟨hm1, hc⟩
      linarith
    have hB : g t1 ≤ g (t0 + d) := hmin hp1
    have hmid' := hgmid (t0 - d) (t0 + d)
    have hc : (t0 - d + (t0 + d)) / 2 = t0 := by ring
    rw [hc] at hmid'
    linarith
  have hab' : a = 1 - b := by linarith
  subst hab'
  have hpt : (1 - b) • x + b • y = x + b • (y - x) := by module
  rw [hpt, smul_eq_mul, smul_eq_mul]
  simp only [hg] at hgb
  linarith

/-- The latent score with regularization `a` plus `a ‖z‖²` is the latent score without
regularization. -/
theorem latentScore_add_sq (A : EuclideanSpace ℝ (Fin N × Fin N) →L[ℝ] V)
    (Γ η a w : ℝ) (Q : Matrix (Fin N) (Fin N) ℝ)
    (hne : (feasibleSet Γ : Set (Matrix (Fin N) (Fin N) ℝ)).Nonempty) (z : V) :
    latentScore A Γ η a w Q z + a * ‖z‖ ^ 2 = latentScore A Γ η 0 w Q z := by
  have h0 := latentScore_isGreatest A Γ η 0 w Q hne z
  have ha := latentScore_isGreatest A Γ η a w Q hne z
  have hobj : ∀ X, latentObjective A η a w Q X z =
      latentObjective A η 0 w Q X z - a * ‖z‖ ^ 2 := by
    intro X
    unfold latentObjective
    ring
  apply le_antisymm
  · obtain ⟨X, hX, hXe⟩ := ha.1
    have hle := h0.2 ⟨X, hX, rfl⟩
    dsimp only at hXe hle
    rw [← hXe, hobj]
    linarith
  · obtain ⟨X, hX, hXe⟩ := h0.1
    have hle := ha.2 ⟨X, hX, rfl⟩
    dsimp only at hXe hle
    rw [← hXe]
    rw [hobj] at hle
    linarith

/-- The latent score is continuous, as a maximum over a compact set of a jointly continuous
objective. -/
theorem latentScore_continuous (A : EuclideanSpace ℝ (Fin N × Fin N) →L[ℝ] V)
    (Γ η a w : ℝ) (Q : Matrix (Fin N) (Fin N) ℝ) :
    Continuous (latentScore A Γ η a w Q) := by
  have hj := (latentObjective_joint_continuous A η a w Q).comp
    (continuous_swap : Continuous (Prod.swap : V × Matrix (Fin N) (Fin N) ℝ → _))
  have h := (feasibleSet_compact (n := N) Γ).continuous_sSup
    (f := fun z X => latentObjective A η a w Q X z) hj
  unfold latentScore
  exact h

/-- The paper's `F_G + a ‖z‖²` is concave on every convex set, where `F_G` is the latent
score. -/
theorem F_plus_concave_of_latentScore (A : EuclideanSpace ℝ (Fin N × Fin N) →L[ℝ] V)
    (Γ η a w : ℝ) (hη : 0 ≤ η) (hw : 0 ≤ w) (Q : Matrix (Fin N) (Fin N) ℝ)
    (hne : (feasibleSet Γ : Set (Matrix (Fin N) (Fin N) ℝ)).Nonempty)
    {s : Set V} (hs : Convex ℝ s) :
    ConcaveOn ℝ s (fun z => latentScore A Γ η a w Q z + a * ‖z‖ ^ 2) := by
  have h := (concaveOn_univ_of_midpoint (latentScore_continuous A Γ η 0 w Q)
    (latentScore_midpoint_concave A Γ η 0 w hη le_rfl hw Q hne)).subset (subset_univ s) hs
  exact h.congr (fun z _ => (latentScore_add_sq A Γ η a w Q hne z).symm)

end LatentScore

end PurePrivacy1694.KSLogConcave
