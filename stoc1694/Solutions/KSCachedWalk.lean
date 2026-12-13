import Solutions.BallWalkMixing

set_option autoImplicit false

/-!
# The cached comparison sampler (Lemma A.29, abstract form)

Source: STOC 2027 submission 1694, Appendix A.4.5, Lemma A.29 "The cached comparison
sampler" (printed p.239), with the cached field (A.39)–(A.40) and the walk length (A.41)
just before it (printed pp.238–239).

The paper runs the lazy Metropolis ball walk with a RANDOM weight `w_ω`, a cached field of
integral estimates drawn once and then reused. On the accurate-field event `𝓔` the weight
is within `e^{±ξ}` of a fixed log-concave target, up to a constant. This file proves the
measure-theoretic content of Lemma A.29 for an abstract field.

Setting (`CachedSetting`): `d ≥ 1`, `R > 0`, `L ≥ 0`, `0 ≤ ξ ≤ 1`, `θ ≥ 0`; a log-concave
density `f` positive exactly on `B(0, R)` with `log f` `L`-Lipschitz there; a measure space
`(Ω, ν)` of fields; a jointly measurable weight `w : Ω → ℝᵈ → ℝ`; a measurable event `Acc`
with `ν Accᶜ ≤ θ`; for `ω ∈ Acc` some `c > 0` with `e^{-ξ} f ≤ c w_ω ≤ e^{ξ} f`.

The walk: a family of Markov kernels `P ω` with `P ω x = stepMeasure (w ω) R ℓ x` for
`ω ∈ Acc`. Off `Acc` the kernel is an arbitrary Markov kernel (`exists_cachedKernel` shows
that the identity kernel there is a valid choice). The start is the uniform law `ballLaw R`
on `B(0, R)`.

* `ballLaw_warm`: the uniform start is `e^{2ξ + 2LR}`-warm for `π_{w_ω}`.
* `cachedLaw_tv`: if `m ≥ C (R² d / ℓ²) log (2 e^{2ξ + 2LR} / δ)` for a walk-length
  constant `C` (`WalkConstant`, the constant of `ballWalkMixing`), then the field-averaged
  output law `Q = ∫ stepLaw (P ω) unif m dν` and `p̄ = ν(Acc)⁻¹ ∫_{Acc} π_{w_ω} dν` satisfy
  `|Q S − p̄ S| ≤ θ + δ` on every measurable `S`. This is the bound
  `2^{-20n}/4 + 2^{-20n}/4` of the paper's proof.
* `avgLaw_compare`: `e^{-2ξ} π_f ≤ p̄ ≤ e^{2ξ} π_f` setwise.
* `cachedWalk_lemmaA29`: the two cited results [LV07, Theorem 2.5] and [LV07, Lemma 9.1]
  imply the TV bound with one absolute constant `C`, for every countable field space.
* Symmetrization: `symmetrize_law` identifies `symmetrize μ` with the law of `S · Y` for
  an independent uniform sign `S`; `cachedLaw_tv_symmetrize`, `symmetrize_map_neg` and
  `avgLaw_symmetrize_compare` are the symmetrized statements of (A.42).
* Parameters: `radius_A29_le` (the radius `min {1/(2(1+L)), R/(10n)}` is admissible) and
  `walkLength_A41` (the length (A.41) suffices with `C_mix = C`, for `δ = 2^{-20n}/4`).

Measurability of `ω ↦ stepLaw (P ω) unif m` is a hypothesis of `cachedLaw_tv`. It holds
automatically when `Ω` is countable with measurable singletons, the case of the paper (a
finite grid of rational estimates), and `cachedWalk_lemmaA29` is stated in that case.

The comparison hypothesis is imposed at every point of `ℝᵈ`, so `w ω` vanishes off
`B(0, R)` for `ω ∈ Acc`. The paper's weight `exp (α L_ω (κ y))` is positive everywhere; it
must be replaced by its product with the indicator of `B(0, R)`, which changes neither the
walk from points of the ball nor the density `p⁺_ω` of (A.40).
-/

open MeasureTheory ProbabilityTheory Metric
open scoped ENNReal

universe u

namespace PurePrivacy1694.KSCached

open PurePrivacy1694.Cited PurePrivacy1694.BallWalk

variable {d : ℕ}

/-! ## Definitions -/

/-- The uniform law on the closed ball `B(0, R)`, the start of the walk. -/
noncomputable def ballLaw (R : ℝ) : Measure (E d) :=
  (volume (closedBall (0 : E d) R))⁻¹ • volume.restrict (closedBall (0 : E d) R)

/-- The law `π_f` with density `f` against Lebesgue measure. -/
noncomputable def densityLaw (f : E d → ℝ) : Measure (E d) :=
  volume.withDensity (fun x => ENNReal.ofReal (f x))

/-- `C` is a walk-length constant: the conclusion of `BallWalkMixing` holds with this `C`. -/
def WalkConstant (C : ℝ) : Prop :=
  ∀ (d : ℕ) (R L ξ : ℝ) (f w : E d → ℝ), 1 ≤ d → 0 < R → 0 ≤ L → 0 ≤ ξ → ξ ≤ 1 →
    LogConcave f → Integrable f → ∫ x, f x = 1 → Measurable w →
    {x | 0 < f x} = closedBall 0 R →
    (∀ x ∈ closedBall (0 : E d) R, ∀ y ∈ closedBall (0 : E d) R,
      |Real.log (f x) - Real.log (f y)| ≤ L * dist x y) →
    (∃ c : ℝ, 0 < c ∧ ∀ x, Real.exp (-ξ) * f x ≤ c * w x ∧ c * w x ≤ Real.exp ξ * f x) →
    ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ walkRadius d L R →
    ∃ P : Kernel (E d) (E d), IsMarkovKernel P ∧
      (∀ x, P x = stepMeasure w R ℓ x) ∧
      ∀ (σ₀ : Measure (E d)) (M δ : ℝ), IsProbabilityMeasure σ₀ → 1 ≤ M → 0 < δ → δ < 1 →
        (∀ A, MeasurableSet A → σ₀ A ≤ ENNReal.ofReal M * weightLaw w A) →
        ∀ m : ℕ,
          C * (R ^ 2 * d / ℓ ^ 2) * Real.log (2 * M / δ) ≤ m →
          ∀ S : Set (E d), MeasurableSet S →
            |(stepLaw P σ₀ m S).toReal - (weightLaw w S).toReal| ≤ δ

/-- The cited results [LV07, Theorem 2.5] and [LV07, Lemma 9.1] give a positive walk-length
constant, namely the constant of `ballWalkMixing`. -/
theorem exists_walkConstant (hLV : LV07Isoperimetry) (hMix : LV07Mixing) :
    ∃ C : ℝ, 0 < C ∧ WalkConstant C :=
  ballWalkMixing hLV hMix

/-- The hypotheses of Lemma A.29 on the target `f`, the random weight `w` and the
accurate-field event `Acc`. -/
structure CachedSetting {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (d : ℕ)
    (R L ξ θ : ℝ) (f : E d → ℝ) (w : Ω → E d → ℝ) (Acc : Set Ω) : Prop where
  one_le_d : 1 ≤ d
  R_pos : 0 < R
  L_nonneg : 0 ≤ L
  ξ_nonneg : 0 ≤ ξ
  ξ_le_one : ξ ≤ 1
  θ_nonneg : 0 ≤ θ
  logConcave : LogConcave f
  integrable : Integrable f
  integral_eq_one : ∫ x, f x = 1
  support : {x | 0 < f x} = closedBall (0 : E d) R
  lipschitz : ∀ x ∈ closedBall (0 : E d) R, ∀ y ∈ closedBall (0 : E d) R,
    |Real.log (f x) - Real.log (f y)| ≤ L * dist x y
  measurable_weight : Measurable (Function.uncurry w)
  measurableSet_acc : MeasurableSet Acc
  acc_compl_le : ν Accᶜ ≤ ENNReal.ofReal θ
  comparison : ∀ ω ∈ Acc, ∃ c : ℝ, 0 < c ∧
    ∀ x, Real.exp (-ξ) * f x ≤ c * w ω x ∧ c * w ω x ≤ Real.exp ξ * f x

/-- The law of the walk's output averaged over the field,
`Q = ∫ stepLaw (P ω) (ballLaw R) m dν(ω)`. -/
noncomputable def cachedLaw {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (P : Ω → Kernel (E d) (E d)) (R : ℝ) (m : ℕ) : Measure (E d) :=
  ν.bind (fun ω => stepLaw (P ω) (ballLaw R) m)

/-- The comparison law `p̄ = ν(Acc)⁻¹ ∫_{Acc} π_{w_ω} dν(ω)`, the stationary law of the
walk averaged over accurate fields. -/
noncomputable def avgLaw {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (w : Ω → E d → ℝ) (Acc : Set Ω) : Measure (E d) :=
  (ν[|Acc]).bind (fun ω => weightLaw (w ω))

/-- The law of `S · Y` for `Y ∼ μ` and an independent uniform sign `S` (see
`symmetrize_law`). -/
noncomputable def symmetrize (μ : Measure (E d)) : Measure (E d) :=
  (2 : ℝ≥0∞)⁻¹ • (μ + μ.map (fun x => -x))

/-! ## Elementary facts -/

/-- The uniform law on a ball of positive radius is a probability measure. -/
theorem ballLaw_isProbability {R : ℝ} (hR : 0 < R) : IsProbabilityMeasure (ballLaw (d := d) R) :=
  ballWalk_proposal_isProbability hR 0

/-- Multiplying `w` by the indicator of `B(0, R)` does not change the step from a point of
the ball. -/
theorem stepMeasure_indicator_ball {R ℓ : ℝ} (w : E d → ℝ) {x : E d}
    (hx : x ∈ closedBall (0 : E d) R) :
    stepMeasure ((closedBall (0 : E d) R).indicator w) R ℓ x = stepMeasure w R ℓ x := by
  have hacc : accept ((closedBall (0 : E d) R).indicator w) R x = accept w R x := by
    funext y
    unfold accept
    split_ifs with hy
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx]
    · rfl
  simp only [stepMeasure, moveMass, hacc]

private lemma stepLaw_isProbability (P : Kernel (E d) (E d)) [IsMarkovKernel P]
    (σ₀ : Measure (E d)) [IsProbabilityMeasure σ₀] (m : ℕ) :
    IsProbabilityMeasure (stepLaw P σ₀ m) := by
  induction m with
  | zero => simpa [stepLaw] using ‹IsProbabilityMeasure σ₀›
  | succ k ih =>
    have h : stepLaw P σ₀ (k + 1) = (stepLaw P σ₀ k).bind P := by
      simp only [stepLaw]
      rw [Function.iterate_succ_apply']
    rw [h]
    constructor
    rw [Measure.bind_apply MeasurableSet.univ P.measurable.aemeasurable]
    simp [measure_univ]

private lemma integral_pos_of_goodWeight {R : ℝ} (hR : 0 < R) {w : E d → ℝ}
    (hw : GoodWeight w R) : 0 < ∫ x, w x := by
  rw [integral_pos_iff_support_of_nonneg hw.nonneg hw.integrable]
  refine lt_of_lt_of_le (measure_closedBall_pos volume 0 hR) (measure_mono ?_)
  intro x hx
  exact (hw.pos x hx).ne'

private lemma measurable_weightLaw {Ω : Type*} [MeasurableSpace Ω] {w : Ω → E d → ℝ}
    (hw : Measurable (Function.uncurry w)) : Measurable (fun ω => weightLaw (w ω)) := by
  refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
  simp only [weightLaw, Measure.smul_apply, withDensity_apply _ hs, smul_eq_mul]
  have h1 : Measurable (fun ω => ∫ x, w ω x) :=
    (hw.stronglyMeasurable.integral_prod_right (ν := volume)).measurable
  have h2 : Measurable (fun ω => ∫⁻ x in s, ENNReal.ofReal (w ω x)) :=
    hw.ennreal_ofReal.lintegral_prod_right' (ν := volume.restrict s)
  exact h1.ennreal_ofReal.inv.mul h2

private lemma le_add_of_abs_le {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) {t : ℝ}
    (h : |a.toReal - b.toReal| ≤ t) : a ≤ b + ENNReal.ofReal t := by
  have ht : 0 ≤ t := (abs_nonneg _).trans h
  have h1 : a.toReal ≤ b.toReal + t := by linarith [(abs_le.1 h).2]
  calc a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal ha).symm
    _ ≤ ENNReal.ofReal (b.toReal + t) := ENNReal.ofReal_le_ofReal h1
    _ = b + ENNReal.ofReal t := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ht, ENNReal.ofReal_toReal hb]

private lemma abs_toReal_sub_le {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) {t : ℝ} (ht : 0 ≤ t)
    (h1 : a ≤ b + ENNReal.ofReal t) (h2 : b ≤ a + ENNReal.ofReal t) :
    |a.toReal - b.toReal| ≤ t := by
  have e1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hb, ENNReal.ofReal_ne_top⟩) h1
  have e2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ha, ENNReal.ofReal_ne_top⟩) h2
  rw [ENNReal.toReal_add hb ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht] at e1
  rw [ENNReal.toReal_add ha ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht] at e2
  rw [abs_le]
  constructor <;> linarith

/-! ## The warm start -/

/-- **Warm start.** For a weight `w` within `e^{±ξ}` of `f` up to a constant, the uniform law
on `B(0, R)` is `e^{2ξ + 2LR}`-warm for `π_w`. -/
theorem ballLaw_warm {R L ξ c : ℝ} {f w : E d → ℝ} (hR : 0 < R) (hL : 0 ≤ L)
    (hf : LogConcave f) (hfi : Integrable f) (hwm : Measurable w)
    (hsupp : {x | 0 < f x} = closedBall (0 : E d) R)
    (hlip : ∀ x ∈ closedBall (0 : E d) R, ∀ y ∈ closedBall (0 : E d) R,
      |Real.log (f x) - Real.log (f y)| ≤ L * dist x y)
    (hc : 0 < c) (hcw : ∀ x, Real.exp (-ξ) * f x ≤ c * w x ∧ c * w x ≤ Real.exp ξ * f x)
    {A : Set (E d)} (hA : MeasurableSet A) :
    ballLaw R A ≤ ENNReal.ofReal (Real.exp (2 * ξ + 2 * L * R)) * weightLaw w A := by
  have hw := ballMix_goodWeight hf hfi hwm hsupp hc hcw
  set M := Real.exp (2 * ξ + 2 * L * R) with hM
  set B := closedBall (0 : E d) R with hB
  have hM0 : 0 < M := Real.exp_pos _
  have hfpos : ∀ x ∈ B, 0 < f x := fun x hx => by
    have : x ∈ {x | 0 < f x} := hsupp ▸ hx
    exact this
  -- the ratio bound `w y ≤ M w x` on the ball
  have hratio : ∀ x ∈ B, ∀ y ∈ B, w y ≤ M * w x := by
    intro x hx y hy
    have hfx := hfpos x hx
    have hfy := hfpos y hy
    have hdist : dist x y ≤ 2 * R := by
      have h1 : dist x 0 ≤ R := Metric.mem_closedBall.1 hx
      have h2 : dist y 0 ≤ R := Metric.mem_closedBall.1 hy
      linarith [dist_triangle_right x y 0]
    have hlog : Real.log (f y) ≤ Real.log (f x) + 2 * L * R := by
      have h1 := (abs_le.1 (hlip x hx y hy)).1
      nlinarith [mul_le_mul_of_nonneg_left hdist hL]
    have hfyx : f y ≤ f x * Real.exp (2 * L * R) := by
      calc f y = Real.exp (Real.log (f y)) := (Real.exp_log hfy).symm
        _ ≤ Real.exp (Real.log (f x) + 2 * L * R) := Real.exp_le_exp.2 hlog
        _ = f x * Real.exp (2 * L * R) := by rw [Real.exp_add, Real.exp_log hfx]
    have hfx' : f x ≤ Real.exp ξ * (c * w x) := by
      have h1 := mul_le_mul_of_nonneg_left (hcw x).1 (Real.exp_pos ξ).le
      rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h1
    have hkey : c * w y ≤ c * (M * w x) := by
      have e1 : M = Real.exp ξ * Real.exp (2 * L * R) * Real.exp ξ := by
        rw [hM, ← Real.exp_add, ← Real.exp_add]
        ring_nf
      calc c * w y ≤ Real.exp ξ * f y := (hcw y).2
        _ ≤ Real.exp ξ * (f x * Real.exp (2 * L * R)) :=
            mul_le_mul_of_nonneg_left hfyx (Real.exp_pos ξ).le
        _ ≤ Real.exp ξ * ((Real.exp ξ * (c * w x)) * Real.exp (2 * L * R)) := by
            gcongr
        _ = c * (M * w x) := by rw [e1]; ring
    exact le_of_mul_le_mul_left hkey hc
  -- the normalizer and the ball volume
  set Z := ∫ x, w x with hZ
  have hZ0 : 0 < Z := integral_pos_of_goodWeight hR hw
  set V := volume B with hV
  have hV0 : V ≠ 0 := (measure_closedBall_pos volume 0 hR).ne'
  have hVtop : V ≠ ⊤ := measure_closedBall_lt_top.ne
  set Vr := V.toReal with hVr
  have hVr0 : 0 < Vr := ENNReal.toReal_pos hV0 hVtop
  have hlow : ∀ x ∈ B, Z / (M * Vr) ≤ w x := by
    intro x hx
    have hZle : Z ≤ M * w x * Vr := by
      calc Z = ∫ y in B, w y := (setIntegral_eq_integral_of_forall_compl_eq_zero hw.zero).symm
        _ ≤ ∫ _ in B, M * w x :=
            setIntegral_mono_on hw.integrable.integrableOn
              (integrableOn_const measure_closedBall_lt_top.ne) measurableSet_closedBall
              (fun y hy => hratio x hx y hy)
        _ = M * w x * Vr := by
            rw [setIntegral_const, smul_eq_mul, measureReal_def]
            ring
    rw [div_le_iff₀ (by positivity)]
    linarith
  have key : ENNReal.ofReal M * (ENNReal.ofReal Z)⁻¹ * ENNReal.ofReal (Z / (M * Vr)) = V⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos hZ0, ← ENNReal.ofReal_mul hM0.le,
      ← ENNReal.ofReal_mul (by positivity)]
    have : M * Z⁻¹ * (Z / (M * Vr)) = Vr⁻¹ := by field_simp
    rw [this, ENNReal.ofReal_inv_of_pos hVr0, hVr, ENNReal.ofReal_toReal hVtop]
  calc ballLaw R A = V⁻¹ * volume (A ∩ B) := by
        rw [ballLaw, Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul]
    _ = ENNReal.ofReal M * ((ENNReal.ofReal Z)⁻¹ *
          (ENNReal.ofReal (Z / (M * Vr)) * volume (A ∩ B))) := by
        rw [← key]
        ring
    _ = ENNReal.ofReal M * ((ENNReal.ofReal Z)⁻¹ *
          ∫⁻ _ in A ∩ B, ENNReal.ofReal (Z / (M * Vr))) := by
        rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal M * ((ENNReal.ofReal Z)⁻¹ * ∫⁻ x in A, ENNReal.ofReal (w x)) := by
        gcongr _ * (_ * ?_)
        calc ∫⁻ _ in A ∩ B, ENNReal.ofReal (Z / (M * Vr))
            ≤ ∫⁻ x in A ∩ B, ENNReal.ofReal (w x) :=
              setLIntegral_mono' (hA.inter measurableSet_closedBall)
                (fun x hx => ENNReal.ofReal_le_ofReal (hlow x hx.2))
          _ ≤ ∫⁻ x in A, ENNReal.ofReal (w x) := lintegral_mono_set Set.inter_subset_left
    _ = ENNReal.ofReal M * weightLaw w A := by
        rw [weightLaw, Measure.smul_apply, withDensity_apply _ hA, smul_eq_mul]

/-! ## Facts about a single accurate field -/

section Field

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {R L ξ θ : ℝ} {f : E d → ℝ}
  {w : Ω → E d → ℝ} {Acc : Set Ω}

private lemma measurable_weight_of (h : CachedSetting ν d R L ξ θ f w Acc) (ω : Ω) :
    Measurable (w ω) :=
  h.measurable_weight.comp measurable_prodMk_left

private lemma goodWeight_of_mem (h : CachedSetting ν d R L ξ θ f w Acc) {ω : Ω}
    (hω : ω ∈ Acc) : GoodWeight (w ω) R := by
  obtain ⟨c, hc, hcw⟩ := h.comparison ω hω
  exact ballMix_goodWeight h.logConcave h.integrable (measurable_weight_of h ω) h.support hc hcw

private lemma weightLaw_le_one_of_mem (h : CachedSetting ν d R L ξ θ f w Acc) {ω : Ω}
    (hω : ω ∈ Acc) (S : Set (E d)) : weightLaw (w ω) S ≤ 1 := by
  have := weightLaw_isProbability h.one_le_d h.R_pos (goodWeight_of_mem h hω)
  exact prob_le_one

private lemma weightLaw_compare_of_mem (h : CachedSetting ν d R L ξ θ f w Acc) {ω : Ω}
    (hω : ω ∈ Acc) {S : Set (E d)} (hS : MeasurableSet S) :
    weightLaw (w ω) S ≤ ENNReal.ofReal (Real.exp (2 * ξ)) * densityLaw f S ∧
      densityLaw f S ≤ ENNReal.ofReal (Real.exp (2 * ξ)) * weightLaw (w ω) S := by
  obtain ⟨c, hc, hcw⟩ := h.comparison ω hω
  have hw := goodWeight_of_mem h hω
  have := weightLaw_isProbability h.one_le_d h.R_pos hw
  have hcmp := ballMix_law_compare hw h.logConcave.1 h.integrable h.integral_eq_one hc hcw hS
  have hD : densityLaw f S = ENNReal.ofReal (∫ x in S, f x) := by
    rw [densityLaw, withDensity_apply _ hS,
      ofReal_integral_eq_lintegral_ofReal h.integrable.integrableOn (ae_of_all _ h.logConcave.1)]
  have hW : weightLaw (w ω) S = ENNReal.ofReal ((weightLaw (w ω)).real S) := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have he := (Real.exp_pos (2 * ξ)).le
  rw [hD, hW, ← ENNReal.ofReal_mul he, ← ENNReal.ofReal_mul he]
  exact ⟨ENNReal.ofReal_le_ofReal hcmp.1, ENNReal.ofReal_le_ofReal hcmp.2⟩

private lemma acc_ne_zero [IsProbabilityMeasure ν] (h : CachedSetting ν d R L ξ θ f w Acc)
    (hθ1 : θ < 1) : ν Acc ≠ 0 := by
  intro h0
  have hab : ν Acc + ν Accᶜ = 1 := by
    rw [measure_add_measure_compl h.measurableSet_acc, measure_univ]
  rw [h0, zero_add] at hab
  have := h.acc_compl_le
  rw [hab] at this
  exact absurd this (not_le.2 (ENNReal.ofReal_lt_one.2 hθ1))

private lemma avgLaw_apply (h : CachedSetting ν d R L ξ θ f w Acc) {S : Set (E d)}
    (hS : MeasurableSet S) :
    avgLaw ν w Acc S = (ν Acc)⁻¹ * ∫⁻ ω in Acc, weightLaw (w ω) S ∂ν := by
  rw [avgLaw, Measure.bind_apply hS (measurable_weightLaw h.measurable_weight).aemeasurable,
    ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]

private lemma avgLaw_le_one [IsFiniteMeasure ν] (h : CachedSetting ν d R L ξ θ f w Acc)
    {S : Set (E d)} (hS : MeasurableSet S) : avgLaw ν w Acc S ≤ 1 := by
  rw [avgLaw_apply h hS]
  have hY : ∫⁻ ω in Acc, weightLaw (w ω) S ∂ν ≤ ν Acc := by
    calc ∫⁻ ω in Acc, weightLaw (w ω) S ∂ν ≤ ∫⁻ _ in Acc, (1 : ℝ≥0∞) ∂ν :=
          setLIntegral_mono' h.measurableSet_acc fun ω hω => weightLaw_le_one_of_mem h hω S
      _ = ν Acc := by rw [setLIntegral_const, one_mul]
  by_cases ha0 : ν Acc = 0
  · rw [setLIntegral_measure_zero _ _ ha0, mul_zero]
    exact zero_le_one
  · rw [ENNReal.inv_mul_le_iff ha0 (measure_ne_top _ _), mul_one]
    exact hY

/-- If `θ < 1`, then `p̄` is a probability measure. -/
theorem avgLaw_isProbability [IsProbabilityMeasure ν] (h : CachedSetting ν d R L ξ θ f w Acc)
    (hθ1 : θ < 1) : IsProbabilityMeasure (avgLaw ν w Acc) := by
  have := cond_isProbabilityMeasure (μ := ν) (acc_ne_zero h hθ1)
  constructor
  rw [avgLaw, Measure.bind_apply MeasurableSet.univ
    (measurable_weightLaw h.measurable_weight).aemeasurable]
  calc ∫⁻ ω, weightLaw (w ω) Set.univ ∂(ν[|Acc]) = ∫⁻ _, 1 ∂(ν[|Acc]) :=
        lintegral_congr_ae ((ae_cond_mem h.measurableSet_acc).mono fun ω hω => by
          have := weightLaw_isProbability h.one_le_d h.R_pos (goodWeight_of_mem h hω)
          exact measure_univ)
    _ = 1 := by rw [lintegral_const, measure_univ, mul_one]

/-- **The comparison density.** If `θ < 1`, then `p̄` lies within `e^{±2ξ}` of `π_f` on every
measurable set. -/
theorem avgLaw_compare [IsProbabilityMeasure ν] (h : CachedSetting ν d R L ξ θ f w Acc)
    (hθ1 : θ < 1) {S : Set (E d)} (hS : MeasurableSet S) :
    avgLaw ν w Acc S ≤ ENNReal.ofReal (Real.exp (2 * ξ)) * densityLaw f S ∧
      densityLaw f S ≤ ENNReal.ofReal (Real.exp (2 * ξ)) * avgLaw ν w Acc S := by
  have := cond_isProbabilityMeasure (μ := ν) (acc_ne_zero h hθ1)
  have hbind : avgLaw ν w Acc S = ∫⁻ ω, weightLaw (w ω) S ∂(ν[|Acc]) :=
    Measure.bind_apply hS (measurable_weightLaw h.measurable_weight).aemeasurable
  have hae := ae_cond_mem (μ := ν) h.measurableSet_acc
  set e := ENNReal.ofReal (Real.exp (2 * ξ)) with he
  rw [hbind]
  constructor
  · calc ∫⁻ ω, weightLaw (w ω) S ∂(ν[|Acc]) ≤ ∫⁻ _, e * densityLaw f S ∂(ν[|Acc]) :=
          lintegral_mono_ae (hae.mono fun ω hω => (weightLaw_compare_of_mem h hω hS).1)
      _ = e * densityLaw f S := by rw [lintegral_const, measure_univ, mul_one]
  · calc densityLaw f S = ∫⁻ _, densityLaw f S ∂(ν[|Acc]) := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ ω, e * weightLaw (w ω) S ∂(ν[|Acc]) :=
          lintegral_mono_ae (hae.mono fun ω hω => (weightLaw_compare_of_mem h hω hS).2)
      _ = e * ∫⁻ ω, weightLaw (w ω) S ∂(ν[|Acc]) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- A valid walk family exists: the step kernel of `w ω` on `Acc`, the identity kernel off
`Acc`. -/
theorem exists_cachedKernel (h : CachedSetting ν d R L ξ θ f w Acc) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ P : Ω → Kernel (E d) (E d), (∀ ω, IsMarkovKernel (P ω)) ∧
      ∀ ω ∈ Acc, ∀ x, P ω x = stepMeasure (w ω) R ℓ x := by
  classical
  have hex : ∀ ω ∈ Acc, ∃ P : Kernel (E d) (E d), IsMarkovKernel P ∧
      ∀ x, P x = stepMeasure (w ω) R ℓ x :=
    fun ω hω => exists_stepKernel h.one_le_d hℓ (goodWeight_of_mem h hω)
  refine ⟨fun ω => if hω : ω ∈ Acc then Classical.choose (hex ω hω) else Kernel.id,
    fun ω => ?_, fun ω hω x => ?_⟩
  · by_cases hω : ω ∈ Acc
    · simp only [dif_pos hω]
      exact (Classical.choose_spec (hex ω hω)).1
    · simp only [dif_neg hω]
      infer_instance
  · simp only [dif_pos hω]
    exact (Classical.choose_spec (hex ω hω)).2 x

end Field

/-! ## Mixing for every accurate field and the averaged law -/

private lemma cachedLaw_apply {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {P : Ω → Kernel (E d) (E d)} {R : ℝ} {m : ℕ}
    (hmeas : Measurable (fun ω => stepLaw (P ω) (ballLaw R) m)) {S : Set (E d)}
    (hS : MeasurableSet S) :
    cachedLaw ν P R m S = ∫⁻ ω, stepLaw (P ω) (ballLaw R) m S ∂ν :=
  Measure.bind_apply hS hmeas.aemeasurable

/-- The field-averaged output law is a probability measure. -/
theorem cachedLaw_isProbability {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {P : Ω → Kernel (E d) (E d)} (hPm : ∀ ω, IsMarkovKernel (P ω))
    {R : ℝ} (hR : 0 < R) {m : ℕ} (hmeas : Measurable (fun ω => stepLaw (P ω) (ballLaw R) m)) :
    IsProbabilityMeasure (cachedLaw ν P R m) := by
  constructor
  rw [cachedLaw_apply hmeas MeasurableSet.univ]
  have h1 : ∀ ω, stepLaw (P ω) (ballLaw R) m Set.univ = 1 := fun ω => by
    have := hPm ω
    have := ballLaw_isProbability (d := d) hR
    have := stepLaw_isProbability (P ω) (ballLaw R) m
    exact measure_univ
  simp only [h1, lintegral_const, measure_univ, one_mul]

private lemma cond_mix {C : ℝ} (hC : WalkConstant C) {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {R L ξ θ : ℝ} {f : E d → ℝ} {w : Ω → E d → ℝ} {Acc : Set Ω}
    (h : CachedSetting ν d R L ξ θ f w Acc) {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓw : ℓ ≤ walkRadius d L R)
    {P : Ω → Kernel (E d) (E d)} (hP : ∀ ω ∈ Acc, ∀ x, P ω x = stepMeasure (w ω) R ℓ x)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {m : ℕ}
    (hm : C * (R ^ 2 * d / ℓ ^ 2) * Real.log (2 * Real.exp (2 * ξ + 2 * L * R) / δ) ≤ m)
    {S : Set (E d)} (hS : MeasurableSet S) {ω : Ω} (hω : ω ∈ Acc) :
    |(stepLaw (P ω) (ballLaw R) m S).toReal - (weightLaw (w ω) S).toReal| ≤ δ := by
  obtain ⟨c, hc, hcw⟩ := h.comparison ω hω
  have hwm := measurable_weight_of h ω
  obtain ⟨P', -, hP'eq, hmix⟩ := hC d R L ξ f (w ω) h.one_le_d h.R_pos h.L_nonneg h.ξ_nonneg
    h.ξ_le_one h.logConcave h.integrable h.integral_eq_one hwm h.support h.lipschitz
    ⟨c, hc, hcw⟩ ℓ hℓ hℓw
  have hPP : P ω = P' := Kernel.ext fun x => (hP ω hω x).trans (hP'eq x).symm
  have hM1 : 1 ≤ Real.exp (2 * ξ + 2 * L * R) := Real.one_le_exp (by
    nlinarith [h.ξ_nonneg, mul_nonneg h.L_nonneg h.R_pos.le])
  rw [hPP]
  exact hmix (ballLaw R) _ δ (ballLaw_isProbability h.R_pos) hM1 hδ hδ1
    (fun A hA => ballLaw_warm h.R_pos h.L_nonneg h.logConcave h.integrable hwm h.support
      h.lipschitz hc hcw hA) m hm S hS

/-- **Lemma A.29, total variation (abstract).** For a walk-length constant `C` and
`m ≥ C (R² d / ℓ²) log (2 e^{2ξ + 2LR} / δ)`, the field-averaged output law of the cached walk
is within `θ + δ` of `p̄` on every measurable set. -/
theorem cachedLaw_tv {C : ℝ} (hC : WalkConstant C) {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {R L ξ θ : ℝ} {f : E d → ℝ} {w : Ω → E d → ℝ}
    {Acc : Set Ω} (h : CachedSetting ν d R L ξ θ f w Acc) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hℓw : ℓ ≤ walkRadius d L R) (P : Ω → Kernel (E d) (E d)) (hPm : ∀ ω, IsMarkovKernel (P ω))
    (hP : ∀ ω ∈ Acc, ∀ x, P ω x = stepMeasure (w ω) R ℓ x) {m : ℕ}
    (hmeas : Measurable (fun ω => stepLaw (P ω) (ballLaw R) m)) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1)
    (hm : C * (R ^ 2 * d / ℓ ^ 2) * Real.log (2 * Real.exp (2 * ξ + 2 * L * R) / δ) ≤ m)
    {S : Set (E d)} (hS : MeasurableSet S) :
    |(cachedLaw ν P R m S).toReal - (avgLaw ν w Acc S).toReal| ≤ θ + δ := by
  have hAcc := h.measurableSet_acc
  set q : Ω → ℝ≥0∞ := fun ω => stepLaw (P ω) (ballLaw R) m S with hq
  set p : Ω → ℝ≥0∞ := fun ω => weightLaw (w ω) S with hp
  set a := ν Acc with ha
  set b := ν Accᶜ with hb
  set X := ∫⁻ ω in Acc, q ω ∂ν with hX
  set Xc := ∫⁻ ω in Accᶜ, q ω ∂ν with hXc
  set Y := ∫⁻ ω in Acc, p ω ∂ν with hY
  have hQS : cachedLaw ν P R m S = X + Xc := by
    rw [cachedLaw_apply hmeas hS, lintegral_add_compl _ hAcc]
  have hpS : avgLaw ν w Acc S = a⁻¹ * Y := avgLaw_apply h hS
  have hq1 : ∀ ω, q ω ≤ 1 := fun ω => by
    have := hPm ω
    have := ballLaw_isProbability (d := d) h.R_pos
    have := stepLaw_isProbability (P ω) (ballLaw R) m
    exact prob_le_one
  have hqp : ∀ ω ∈ Acc, q ω ≤ p ω + ENNReal.ofReal δ ∧ p ω ≤ q ω + ENNReal.ofReal δ := by
    intro ω hω
    have hmix := cond_mix hC h hℓ hℓw hP hδ hδ1 hm hS hω
    have hqt : q ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hq1 ω)
    have hpt : p ω ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (weightLaw_le_one_of_mem h hω S)
    exact ⟨le_add_of_abs_le hqt hpt hmix, le_add_of_abs_le hpt hqt (by rwa [abs_sub_comm])⟩
  have hab : a + b = 1 := by rw [ha, hb, measure_add_measure_compl hAcc, measure_univ]
  have ha1 : a ≤ 1 := prob_le_one
  have hatop : a ≠ ⊤ := measure_ne_top _ _
  have hbθ : b ≤ ENNReal.ofReal θ := h.acc_compl_le
  have hXa : X ≤ a := by
    calc X ≤ ∫⁻ _ in Acc, (1 : ℝ≥0∞) ∂ν := setLIntegral_mono' hAcc fun ω _ => hq1 ω
      _ = a := by rw [setLIntegral_const, one_mul]
  have hXcb : Xc ≤ b := by
    calc Xc ≤ ∫⁻ _ in Accᶜ, (1 : ℝ≥0∞) ∂ν := setLIntegral_mono' hAcc.compl fun ω _ => hq1 ω
      _ = b := by rw [setLIntegral_const, one_mul]
  have hXY : X ≤ Y + ENNReal.ofReal δ * a := by
    calc X ≤ ∫⁻ ω in Acc, (p ω + ENNReal.ofReal δ) ∂ν :=
          setLIntegral_mono' hAcc fun ω hω => (hqp ω hω).1
      _ = Y + ENNReal.ofReal δ * a := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const]
  have hYX : Y ≤ X + ENNReal.ofReal δ * a := by
    calc Y ≤ ∫⁻ ω in Acc, (q ω + ENNReal.ofReal δ) ∂ν :=
          setLIntegral_mono' hAcc fun ω hω => (hqp ω hω).2
      _ = X + ENNReal.ofReal δ * a := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const]
  have hsum : ENNReal.ofReal (θ + δ) = ENNReal.ofReal θ + ENNReal.ofReal δ :=
    ENNReal.ofReal_add h.θ_nonneg hδ.le
  -- the output law is at most `p̄ + θ + δ`
  have h1 : X + Xc ≤ a⁻¹ * Y + ENNReal.ofReal (θ + δ) := by
    have hYle : Y ≤ a⁻¹ * Y := le_mul_of_one_le_left zero_le (ENNReal.one_le_inv.2 ha1)
    have hδa : ENNReal.ofReal δ * a ≤ ENNReal.ofReal δ := mul_le_of_le_one_right zero_le ha1
    calc X + Xc ≤ (Y + ENNReal.ofReal δ * a) + b := add_le_add hXY hXcb
      _ ≤ (a⁻¹ * Y + ENNReal.ofReal δ) + ENNReal.ofReal θ :=
          add_le_add (add_le_add hYle hδa) hbθ
      _ = a⁻¹ * Y + ENNReal.ofReal (θ + δ) := by rw [hsum]; ring
  -- `p̄` is at most the output law plus `θ + δ`
  have h2 : a⁻¹ * Y ≤ X + Xc + ENNReal.ofReal (θ + δ) := by
    by_cases ha0 : a = 0
    · rw [hY, setLIntegral_measure_zero _ _ ha0, mul_zero]
      exact zero_le
    · have hXb : a⁻¹ * X ≤ X + b := by
        rw [ENNReal.inv_mul_le_iff ha0 hatop]
        calc X = (a + b) * X := by rw [hab, one_mul]
          _ = a * X + b * X := add_mul _ _ _
          _ ≤ a * X + b * a := by gcongr
          _ = a * (X + b) := by ring
      calc a⁻¹ * Y ≤ a⁻¹ * (X + ENNReal.ofReal δ * a) := by gcongr
        _ = a⁻¹ * X + ENNReal.ofReal δ := by
            rw [mul_add, mul_comm (ENNReal.ofReal δ) a, ← mul_assoc,
              ENNReal.inv_mul_cancel ha0 hatop, one_mul]
        _ ≤ (X + b) + ENNReal.ofReal δ := by gcongr
        _ ≤ (X + Xc + ENNReal.ofReal θ) + ENNReal.ofReal δ :=
            add_le_add (add_le_add le_self_add hbθ) le_rfl
        _ = X + Xc + ENNReal.ofReal (θ + δ) := by rw [hsum]; ring
  have := cachedLaw_isProbability (ν := ν) hPm h.R_pos hmeas
  have hQt : X + Xc ≠ ⊤ := by
    rw [← hQS]
    exact measure_ne_top _ _
  have hpt : a⁻¹ * Y ≠ ⊤ := by
    rw [← hpS]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (avgLaw_le_one h hS)
  rw [hQS, hpS]
  exact abs_toReal_sub_le hQt hpt (by linarith [h.θ_nonneg]) h1 h2

/-- **Lemma A.29, abstract form.** Assuming [LV07, Theorem 2.5] and [LV07, Lemma 9.1], one
absolute constant `C` works for every countable field space: after
`m ≥ C (R² d / ℓ²) log (2 e^{2ξ + 2LR} / δ)` steps the field-averaged output law is within
`θ + δ` of `p̄` on every measurable set. -/
theorem cachedWalk_lemmaA29 (hLV : LV07Isoperimetry) (hMix : LV07Mixing) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
        (ν : Measure Ω) [IsProbabilityMeasure ν] (d : ℕ) (R L ξ θ δ ℓ : ℝ) (f : E d → ℝ)
        (w : Ω → E d → ℝ) (Acc : Set Ω) (P : Ω → Kernel (E d) (E d)) (m : ℕ),
        CachedSetting ν d R L ξ θ f w Acc → 0 < ℓ → ℓ ≤ walkRadius d L R →
        (∀ ω, IsMarkovKernel (P ω)) → (∀ ω ∈ Acc, ∀ x, P ω x = stepMeasure (w ω) R ℓ x) →
        0 < δ → δ < 1 →
        C * (R ^ 2 * d / ℓ ^ 2) * Real.log (2 * Real.exp (2 * ξ + 2 * L * R) / δ) ≤ m →
        ∀ S : Set (E d), MeasurableSet S →
          |(cachedLaw ν P R m S).toReal - (avgLaw ν w Acc S).toReal| ≤ θ + δ := by
  obtain ⟨C, hC0, hC⟩ := exists_walkConstant hLV hMix
  refine ⟨C, hC0, ?_⟩
  intro Ω _ _ _ ν _ d R L ξ θ δ ℓ f w Acc P m h hℓ hℓw hPm hP hδ hδ1 hm S hS
  exact cachedLaw_tv hC h hℓ hℓw P hPm hP (measurable_of_countable _) hδ hδ1 hm hS

/-! ## The parameters of Lemma A.29 -/

/-- The proposal radius of Lemma A.29, `min {1/(2(1+L)), R/(10 n)}`, is at most
`walkRadius n L R`. -/
theorem radius_A29_le {n : ℕ} (hn : 1 ≤ n) {L R : ℝ} (hR : 0 < R) :
    min (1 / (2 * (1 + L))) (R / (10 * n)) ≤ walkRadius n L R := by
  unfold walkRadius
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt0 : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hsqrt : Real.sqrt n ≤ n := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  refine min_le_min le_rfl ?_
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith

/-- **The walk length (A.41).** For `δ = 2^{-20n}/4` and `0 ≤ ξ ≤ 1`, the paper's length
`C (1 + R n / ℓ)² (2 R L + 100 n + 10)` dominates the length required by `cachedLaw_tv`, so
`C_mix = C` suffices in (A.41). -/
theorem walkLength_A41 {C R L ξ ℓ : ℝ} {n : ℕ} (hC : 0 < C) (hn : 1 ≤ n) (hR : 0 < R)
    (hL : 0 ≤ L) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (hℓ : 0 < ℓ) :
    C * (R ^ 2 * n / ℓ ^ 2) *
        Real.log (2 * Real.exp (2 * ξ + 2 * L * R) / (((2 : ℝ) ^ (20 * n))⁻¹ / 4)) ≤
      C * (1 + R * n / ℓ) ^ 2 * (2 * R * L + 100 * n + 10) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set a := 2 * ξ + 2 * L * R with ha
  have ha0 : 0 ≤ a := by nlinarith [mul_nonneg hL hR.le]
  have harg : 2 * Real.exp a / (((2 : ℝ) ^ (20 * n))⁻¹ / 4) =
      2 ^ (20 * n + 3) * Real.exp a := by
    rw [pow_add]
    field_simp
    norm_num
  have hlog : Real.log (2 * Real.exp a / (((2 : ℝ) ^ (20 * n))⁻¹ / 4)) =
      ((20 * n + 3 : ℕ) : ℝ) * Real.log 2 + a := by
    rw [harg, Real.log_mul (by positivity) (Real.exp_pos a).ne', Real.log_pow, Real.log_exp]
  have hl2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcast : ((20 * n + 3 : ℕ) : ℝ) = 20 * n + 3 := by push_cast; ring
  have hlogle : Real.log (2 * Real.exp a / (((2 : ℝ) ^ (20 * n))⁻¹ / 4)) ≤
      2 * R * L + 100 * n + 10 := by
    rw [hlog, hcast]
    have := mul_le_mul_of_nonneg_left hl2.le (by positivity : (0 : ℝ) ≤ 20 * n + 3)
    nlinarith
  have hlog0 : 0 ≤ Real.log (2 * Real.exp a / (((2 : ℝ) ^ (20 * n))⁻¹ / 4)) := by
    rw [hlog]
    positivity
  have hfac : R ^ 2 * n / ℓ ^ 2 ≤ (1 + R * n / ℓ) ^ 2 := by
    have h1 : R ^ 2 * n / ℓ ^ 2 ≤ (R * n / ℓ) ^ 2 := by
      rw [div_pow, mul_pow]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left hnn (sq_nonneg R)
    have h2 : 0 ≤ R * n / ℓ := by positivity
    nlinarith
  exact mul_le_mul (mul_le_mul_of_nonneg_left hfac hC.le) hlogle hlog0 (by positivity)

/-! ## Symmetrization -/

/-- Evaluation of `symmetrize μ` on a measurable set. -/
theorem symmetrize_apply (μ : Measure (E d)) {S : Set (E d)} (hS : MeasurableSet S) :
    symmetrize μ S = 2⁻¹ * (μ S + μ ((fun x => -x) ⁻¹' S)) := by
  rw [symmetrize, Measure.smul_apply, Measure.add_apply, Measure.map_apply measurable_neg hS,
    smul_eq_mul]

/-- `symmetrize μ` is invariant under `x ↦ -x`. -/
theorem symmetrize_map_neg (μ : Measure (E d)) :
    (symmetrize μ).map (fun x => -x) = symmetrize μ := by
  rw [symmetrize, Measure.map_smul, Measure.map_add _ _ measurable_neg,
    Measure.map_map measurable_neg measurable_neg]
  have : ((fun x : E d => -x) ∘ fun x => -x) = id := by
    funext x
    simp
  rw [this, Measure.map_id, add_comm]

/-- `symmetrize μ` is the law of `S · Y` for `Y ∼ μ` and an independent uniform sign `S`,
encoded as a uniform Boolean (`true ↦ +1`, `false ↦ -1`). -/
theorem symmetrize_law (μ : Measure (E d)) [SFinite μ] :
    ((PMF.uniformOfFintype Bool).toMeasure.prod μ).map
      (fun p : Bool × E d => if p.1 then p.2 else -p.2) = symmetrize μ := by
  have hg : Measurable (fun p : Bool × E d => if p.1 then p.2 else -p.2) :=
    Measurable.ite (measurable_fst (measurableSet_singleton true)) measurable_snd
      measurable_snd.neg
  ext S hS
  rw [Measure.map_apply hg hS, Measure.prod_apply (hg hS), symmetrize_apply μ hS,
    lintegral_fintype, Fintype.sum_bool]
  have h2 : ∀ b : Bool, (PMF.uniformOfFintype Bool).toMeasure {b} = 2⁻¹ := fun b => by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
      PMF.uniformOfFintype_apply, Fintype.card_bool]
    norm_num
  have e1 : Prod.mk true ⁻¹' ((fun p : Bool × E d => if p.1 then p.2 else -p.2) ⁻¹' S) = S := by
    ext y
    simp
  have e2 : Prod.mk false ⁻¹' ((fun p : Bool × E d => if p.1 then p.2 else -p.2) ⁻¹' S) =
      (fun x => -x) ⁻¹' S := by
    ext y
    simp
  rw [h2, h2, e1, e2]
  ring

/-- **Symmetrization, total variation.** Under the hypotheses of `cachedLaw_tv`, the law of
`S · Y` is within `θ + δ` of the symmetrized `p̄` on every measurable set. -/
theorem cachedLaw_tv_symmetrize {C : ℝ} (hC : WalkConstant C) {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {R L ξ θ : ℝ} {f : E d → ℝ} {w : Ω → E d → ℝ}
    {Acc : Set Ω} (h : CachedSetting ν d R L ξ θ f w Acc) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hℓw : ℓ ≤ walkRadius d L R) (P : Ω → Kernel (E d) (E d)) (hPm : ∀ ω, IsMarkovKernel (P ω))
    (hP : ∀ ω ∈ Acc, ∀ x, P ω x = stepMeasure (w ω) R ℓ x) {m : ℕ}
    (hmeas : Measurable (fun ω => stepLaw (P ω) (ballLaw R) m)) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1)
    (hm : C * (R ^ 2 * d / ℓ ^ 2) * Real.log (2 * Real.exp (2 * ξ + 2 * L * R) / δ) ≤ m)
    {S : Set (E d)} (hS : MeasurableSet S) :
    |(symmetrize (cachedLaw ν P R m) S).toReal - (symmetrize (avgLaw ν w Acc) S).toReal| ≤
      θ + δ := by
  have hS' : MeasurableSet ((fun x : E d => -x) ⁻¹' S) := measurable_neg hS
  have t1 := cachedLaw_tv hC h hℓ hℓw P hPm hP hmeas hδ hδ1 hm hS
  have t2 := cachedLaw_tv hC h hℓ hℓw P hPm hP hmeas hδ hδ1 hm hS'
  have := cachedLaw_isProbability (ν := ν) hPm h.R_pos hmeas
  have hp1 : ∀ T, MeasurableSet T → avgLaw ν w Acc T ≠ ⊤ :=
    fun T hT => ne_top_of_le_ne_top ENNReal.one_ne_top (avgLaw_le_one h hT)
  rw [symmetrize_apply _ hS, symmetrize_apply _ hS, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_add (hp1 S hS) (hp1 _ hS'), ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← mul_sub,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  set a1 := (cachedLaw ν P R m S).toReal
  set a2 := (cachedLaw ν P R m ((fun x => -x) ⁻¹' S)).toReal
  set b1 := (avgLaw ν w Acc S).toReal
  set b2 := (avgLaw ν w Acc ((fun x => -x) ⁻¹' S)).toReal
  have htri : |a1 + a2 - (b1 + b2)| ≤ |a1 - b1| + |a2 - b2| := by
    rw [show a1 + a2 - (b1 + b2) = (a1 - b1) + (a2 - b2) by ring]
    exact abs_add_le _ _
  linarith

/-- **Symmetrized comparison density.** If `θ < 1`, the symmetrized `p̄` lies within `e^{±2ξ}`
of the symmetrized `π_f` on every measurable set. -/
theorem avgLaw_symmetrize_compare {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {R L ξ θ : ℝ} {f : E d → ℝ} {w : Ω → E d → ℝ} {Acc : Set Ω}
    (h : CachedSetting ν d R L ξ θ f w Acc) (hθ1 : θ < 1) {S : Set (E d)}
    (hS : MeasurableSet S) :
    symmetrize (avgLaw ν w Acc) S ≤
        ENNReal.ofReal (Real.exp (2 * ξ)) * symmetrize (densityLaw f) S ∧
      symmetrize (densityLaw f) S ≤
        ENNReal.ofReal (Real.exp (2 * ξ)) * symmetrize (avgLaw ν w Acc) S := by
  have hS' : MeasurableSet ((fun x : E d => -x) ⁻¹' S) := measurable_neg hS
  obtain ⟨a1, a2⟩ := avgLaw_compare h hθ1 hS
  obtain ⟨b1, b2⟩ := avgLaw_compare h hθ1 hS'
  rw [symmetrize_apply _ hS, symmetrize_apply _ hS]
  set e := ENNReal.ofReal (Real.exp (2 * ξ))
  constructor
  · calc 2⁻¹ * (avgLaw ν w Acc S + avgLaw ν w Acc ((fun x => -x) ⁻¹' S))
        ≤ 2⁻¹ * (e * densityLaw f S + e * densityLaw f ((fun x => -x) ⁻¹' S)) := by
          gcongr
      _ = e * (2⁻¹ * (densityLaw f S + densityLaw f ((fun x => -x) ⁻¹' S))) := by ring
  · calc 2⁻¹ * (densityLaw f S + densityLaw f ((fun x => -x) ⁻¹' S))
        ≤ 2⁻¹ * (e * avgLaw ν w Acc S + e * avgLaw ν w Acc ((fun x => -x) ⁻¹' S)) := by
          gcongr
      _ = e * (2⁻¹ * (avgLaw ν w Acc S + avgLaw ν w Acc ((fun x => -x) ⁻¹' S))) := by ring

end PurePrivacy1694.KSCached
