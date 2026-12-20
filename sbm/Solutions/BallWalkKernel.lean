import Solutions.KSBallWalk

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Metric
open scoped ENNReal

namespace PurePrivacy1694.BallWalk

open PurePrivacy1694.Cited

variable {d : ℕ}

/-- A weight that is measurable, nonnegative, positive exactly on `B(0, R)`, and integrable. -/
structure GoodWeight (w : E d → ℝ) (R : ℝ) : Prop where
  measurable : Measurable w
  nonneg : ∀ x, 0 ≤ w x
  pos : ∀ x ∈ closedBall (0 : E d) R, 0 < w x
  zero : ∀ x, x ∉ closedBall (0 : E d) R → w x = 0
  integrable : Integrable w

/-! ## The proposal -/

/-- The volume of a closed ball does not depend on its center. -/
theorem ballWalk_volume_closedBall_center (ℓ : ℝ) (x : E d) :
    volume (closedBall x ℓ) = volume (closedBall (0 : E d) ℓ) :=
  Measure.addHaar_closedBall_center volume x ℓ

private lemma volume_closedBall_ne_zero {ℓ : ℝ} (hℓ : 0 < ℓ) (x : E d) :
    volume (closedBall x ℓ) ≠ 0 :=
  (measure_closedBall_pos volume x hℓ).ne'

private lemma volume_closedBall_ne_top (ℓ : ℝ) (x : E d) :
    volume (closedBall x ℓ) ≠ ∞ :=
  measure_closedBall_lt_top.ne

/-- The uniform proposal on a ball of positive radius is a probability measure. -/
theorem ballWalk_proposal_isProbability {ℓ : ℝ} (hℓ : 0 < ℓ) (x : E d) :
    IsProbabilityMeasure (proposal ℓ x) := by
  constructor
  rw [proposal, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (volume_closedBall_ne_zero hℓ x) (volume_closedBall_ne_top ℓ x)

private lemma lintegral_proposal (ℓ : ℝ) (x : E d) (f : E d → ℝ≥0∞) :
    ∫⁻ y, f y ∂proposal ℓ x =
      (volume (closedBall (0 : E d) ℓ))⁻¹ * ∫⁻ y, (closedBall x ℓ).indicator f y := by
  rw [proposal, lintegral_smul_measure, lintegral_indicator measurableSet_closedBall,
    ballWalk_volume_closedBall_center ℓ x, smul_eq_mul]

private lemma setLIntegral_proposal (ℓ : ℝ) (x : E d) (f : E d → ℝ≥0∞) {B : Set (E d)}
    (hB : MeasurableSet B) :
    ∫⁻ y in B, f y ∂proposal ℓ x =
      (volume (closedBall (0 : E d) ℓ))⁻¹ * ∫⁻ y in B, (closedBall x ℓ).indicator f y := by
  rw [proposal, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    ballWalk_volume_closedBall_center ℓ x, lintegral_indicator measurableSet_closedBall,
    Measure.restrict_restrict hB, Measure.restrict_restrict measurableSet_closedBall,
    Set.inter_comm]

/-- The indicator of `‖y - x‖ ≤ ℓ` times a jointly measurable function is jointly measurable. -/
private lemma measurable_ballIndicator {ℓ : ℝ} {f : E d × E d → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun p : E d × E d => (closedBall p.1 ℓ).indicator (fun y => f (p.1, y)) p.2) := by
  have hS : MeasurableSet {p : E d × E d | dist p.2 p.1 ≤ ℓ} :=
    measurableSet_le (measurable_dist.comp (measurable_snd.prodMk measurable_fst))
      measurable_const
  have h : (fun p : E d × E d => (closedBall p.1 ℓ).indicator (fun y => f (p.1, y)) p.2) =
      {p : E d × E d | dist p.2 p.1 ≤ ℓ}.indicator f := by
    funext p
    by_cases hp : dist p.2 p.1 ≤ ℓ
    · rw [Set.indicator_of_mem (Metric.mem_closedBall.mpr hp),
        Set.indicator_of_mem (show p ∈ {p : E d × E d | dist p.2 p.1 ≤ ℓ} from hp)]
    · rw [Set.indicator_of_notMem (fun h => hp (Metric.mem_closedBall.mp h)),
        Set.indicator_of_notMem (show p ∉ {p : E d × E d | dist p.2 p.1 ≤ ℓ} from hp)]
  rw [h]
  exact hf.indicator hS

private lemma measurable_lintegral_proposal {ℓ : ℝ} {f : E d × E d → ℝ≥0∞}
    (hf : Measurable f) : Measurable (fun x => ∫⁻ y, f (x, y) ∂proposal ℓ x) := by
  simp_rw [lintegral_proposal]
  exact (measurable_ballIndicator hf).lintegral_prod_right'.const_mul _

/-! ## The acceptance probability -/

private lemma accept_nonneg {w : E d → ℝ} {R : ℝ} (hw : ∀ x, 0 ≤ w x) (x y : E d) :
    0 ≤ accept w R x y := by
  unfold accept
  split_ifs
  · exact le_min zero_le_one (div_nonneg (hw y) (hw x))
  · exact le_rfl

private lemma accept_le_one {w : E d → ℝ} {R : ℝ} (x y : E d) : accept w R x y ≤ 1 := by
  unfold accept
  split_ifs
  · exact min_le_left _ _
  · exact zero_le_one

private lemma measurable_accept_uncurry {w : E d → ℝ} {R : ℝ} (hw : Measurable w) :
    Measurable (fun p : E d × E d => accept w R p.1 p.2) := by
  unfold accept
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_closedBall.preimage measurable_snd
  · exact measurable_const.min ((hw.comp measurable_snd).div (hw.comp measurable_fst))

private lemma measurable_accept {w : E d → ℝ} {R : ℝ} (hw : Measurable w) (x : E d) :
    Measurable (accept w R x) := by
  unfold accept
  exact Measurable.ite measurableSet_closedBall (measurable_const.min (hw.div measurable_const))
    measurable_const

/-- The Metropolis identity `w x · accept x y = min (w x) (w y)`. -/
theorem ballWalk_mul_accept {w : E d → ℝ} {R : ℝ} (hw : GoodWeight w R) (x y : E d) :
    w x * accept w R x y = min (w x) (w y) := by
  unfold accept
  split_ifs with hy
  · rcases (hw.nonneg x).eq_or_lt with h | h
    · rw [← h, zero_mul, min_eq_left (hw.nonneg y)]
    · have hne : w x ≠ 0 := h.ne'
      rw [mul_min_of_nonneg _ _ h.le, mul_one]
      congr 1
      field_simp
  · rw [hw.zero y hy, mul_zero, min_eq_right (hw.nonneg x)]

private lemma integrable_accept {ℓ : ℝ} (hℓ : 0 < ℓ) {w : E d → ℝ} {R : ℝ}
    (hw : GoodWeight w R) (x : E d) : Integrable (accept w R x) (proposal ℓ x) := by
  have := ballWalk_proposal_isProbability hℓ x
  refine (integrable_const (1 : ℝ)).mono' (measurable_accept hw.measurable x).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (accept_nonneg hw.nonneg x y)]
  exact accept_le_one x y

private lemma moveMass_nonneg {w : E d → ℝ} {R ℓ : ℝ} (hw : ∀ x, 0 ≤ w x) (x : E d) :
    0 ≤ moveMass w R ℓ x :=
  integral_nonneg (accept_nonneg hw x)

private lemma moveMass_le_one {ℓ : ℝ} (hℓ : 0 < ℓ) {w : E d → ℝ} {R : ℝ}
    (hw : GoodWeight w R) (x : E d) : moveMass w R ℓ x ≤ 1 := by
  have := ballWalk_proposal_isProbability hℓ x
  calc moveMass w R ℓ x ≤ ∫ _, (1 : ℝ) ∂proposal ℓ x :=
        integral_mono (integrable_accept hℓ hw x) (integrable_const 1) (fun y => accept_le_one x y)
    _ = 1 := by simp

private lemma ofReal_moveMass {ℓ : ℝ} (hℓ : 0 < ℓ) {w : E d → ℝ} {R : ℝ}
    (hw : GoodWeight w R) (x : E d) :
    ENNReal.ofReal (moveMass w R ℓ x) = ∫⁻ y, ENNReal.ofReal (accept w R x y) ∂proposal ℓ x :=
  ofReal_integral_eq_lintegral_ofReal (integrable_accept hℓ hw x)
    (ae_of_all _ (accept_nonneg hw.nonneg x))

private lemma measurable_moveMass {ℓ : ℝ} (hℓ : 0 < ℓ) {w : E d → ℝ} {R : ℝ}
    (hw : GoodWeight w R) : Measurable (fun x => moveMass w R ℓ x) := by
  have h : (fun x => moveMass w R ℓ x) =
      fun x => (∫⁻ y, ENNReal.ofReal (accept w R x y) ∂proposal ℓ x).toReal := by
    funext x
    rw [← ofReal_moveMass hℓ hw x, ENNReal.toReal_ofReal (moveMass_nonneg hw.nonneg x)]
  rw [h]
  exact (measurable_lintegral_proposal (f := fun p => ENNReal.ofReal (accept w R p.1 p.2))
    (measurable_accept_uncurry hw.measurable).ennreal_ofReal).ennreal_toReal

/-! ## The step measure -/

private lemma stepMeasure_apply {R ℓ : ℝ} (w : E d → ℝ) (x : E d) {B : Set (E d)}
    (hB : MeasurableSet B) :
    stepMeasure w R ℓ x B =
      2⁻¹ * B.indicator 1 x +
        2⁻¹ * (∫⁻ y in B, ENNReal.ofReal (accept w R x y) ∂proposal ℓ x +
          ENNReal.ofReal (1 - moveMass w R ℓ x) * B.indicator 1 x) := by
  simp only [stepMeasure, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    withDensity_apply _ hB, Measure.dirac_apply' _ hB]

-- `hd` is not needed here; it is kept so that all statements share one interface.
set_option linter.unusedVariables false in
theorem stepMeasure_isProbability (hd : 1 ≤ d) {R ℓ : ℝ} (hℓ : 0 < ℓ) {w : E d → ℝ}
    (hw : GoodWeight w R) (x : E d) : IsProbabilityMeasure (stepMeasure w R ℓ x) := by
  constructor
  have h1 := moveMass_nonneg (R := R) (ℓ := ℓ) hw.nonneg x
  have h2 := moveMass_le_one hℓ hw x
  rw [stepMeasure_apply w x MeasurableSet.univ, Measure.restrict_univ, ← ofReal_moveMass hℓ hw x]
  simp only [Set.indicator_of_mem (Set.mem_univ x), Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add h1 (by linarith),
    show moveMass w R ℓ x + (1 - moveMass w R ℓ x) = 1 by ring, ENNReal.ofReal_one, mul_one,
    ENNReal.inv_two_add_inv_two]

private lemma measurable_stepMeasure_apply {R ℓ : ℝ} (hℓ : 0 < ℓ) {w : E d → ℝ}
    (hw : GoodWeight w R) {B : Set (E d)} (hB : MeasurableSet B) :
    Measurable (fun x => stepMeasure w R ℓ x B) := by
  have hQ : Measurable
      (fun x => ∫⁻ y in B, ENNReal.ofReal (accept w R x y) ∂proposal ℓ x) := by
    simp_rw [← lintegral_indicator hB]
    refine measurable_lintegral_proposal
      (f := fun p => B.indicator (fun y => ENNReal.ofReal (accept w R p.1 y)) p.2) ?_
    have : (fun p : E d × E d => B.indicator (fun y => ENNReal.ofReal (accept w R p.1 y)) p.2) =
        (Prod.snd ⁻¹' B).indicator (fun p => ENNReal.ofReal (accept w R p.1 p.2)) := by
      funext p
      by_cases hp : p.2 ∈ B
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show p ∈ Prod.snd ⁻¹' B from hp)]
      · rw [Set.indicator_of_notMem hp,
          Set.indicator_of_notMem (show p ∉ Prod.snd ⁻¹' B from hp)]
    rw [this]
    exact (measurable_accept_uncurry hw.measurable).ennreal_ofReal.indicator
      (hB.preimage measurable_snd)
  have hm := measurable_moveMass hℓ hw
  have hD : Measurable (fun x => B.indicator (1 : E d → ℝ≥0∞) x) :=
    measurable_const.indicator hB
  simp_rw [stepMeasure_apply w _ hB]
  exact (hD.const_mul _).add ((hQ.add ((measurable_const.sub hm).ennreal_ofReal.mul hD)).const_mul _)

/-- The step measures form a Markov kernel. -/
theorem exists_stepKernel (hd : 1 ≤ d) {R ℓ : ℝ} (hℓ : 0 < ℓ) {w : E d → ℝ}
    (hw : GoodWeight w R) :
    ∃ P : Kernel (E d) (E d), IsMarkovKernel P ∧ ∀ x, P x = stepMeasure w R ℓ x :=
  ⟨⟨fun x => stepMeasure w R ℓ x, Measure.measurable_of_measurable_coe _
      (fun _ hB => measurable_stepMeasure_apply hℓ hw hB)⟩,
    ⟨fun x => stepMeasure_isProbability hd hℓ hw x⟩, fun _ => rfl⟩

theorem stepMeasure_lazy {R ℓ : ℝ} (w : E d → ℝ) (x : E d) :
    (1 / 2 : ℝ≥0∞) ≤ stepMeasure w R ℓ x {x} := by
  simp only [stepMeasure, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_singleton x), mul_one, one_div]
  exact le_self_add

/-! ## The stationary law -/

private lemma integral_weight_pos {R : ℝ} (hR : 0 < R) {w : E d → ℝ} (hw : GoodWeight w R) :
    0 < ∫ x, w x := by
  rw [integral_pos_iff_support_of_nonneg hw.nonneg hw.integrable]
  refine lt_of_lt_of_le (measure_closedBall_pos volume 0 hR) (measure_mono ?_)
  intro x hx
  exact (hw.pos x hx).ne'

-- `hd` is not needed here; it is kept so that all statements share one interface.
set_option linter.unusedVariables false in
theorem weightLaw_isProbability (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) {w : E d → ℝ}
    (hw : GoodWeight w R) : IsProbabilityMeasure (weightLaw w) := by
  constructor
  rw [weightLaw, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hw.integrable (ae_of_all _ hw.nonneg), smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (integral_weight_pos hR hw)).ne'
    ENNReal.ofReal_ne_top

theorem weightLaw_nullSingleton (w : E d → ℝ) (hd : 1 ≤ d) :
    NullSingletonClass (weightLaw w) := by
  refine ⟨fun x => ?_⟩
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hx : volume ({x} : Set (E d)) = 0 := by
    rw [← Metric.closedBall_zero, EuclideanSpace.volume_closedBall, Fintype.card_fin,
      ENNReal.ofReal_zero, zero_pow (show d ≠ 0 by omega), zero_mul]
  rw [weightLaw, Measure.smul_apply, withDensity_apply _ (measurableSet_singleton x),
    Measure.restrict_eq_zero.mpr hx, lintegral_zero_measure, smul_eq_mul, mul_zero]

/-! ## Reversibility -/

/-- The symmetric part of the flow: `min (w u) (w y)` on `‖y - u‖ ≤ ℓ`. -/
private noncomputable def flowDensity (w : E d → ℝ) (ℓ : ℝ) (u y : E d) : ℝ≥0∞ :=
  (closedBall u ℓ).indicator (fun y => ENNReal.ofReal (min (w u) (w y))) y

private lemma flowDensity_symm (w : E d → ℝ) (ℓ : ℝ) (u y : E d) :
    flowDensity w ℓ u y = flowDensity w ℓ y u := by
  unfold flowDensity
  have hiff : y ∈ closedBall u ℓ ↔ u ∈ closedBall y ℓ := by
    rw [Metric.mem_closedBall, Metric.mem_closedBall, dist_comm]
  by_cases h : y ∈ closedBall u ℓ
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h), min_comm]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (hiff.mpr h'))]

private lemma measurable_flowDensity {w : E d → ℝ} (hw : Measurable w) (ℓ : ℝ) :
    Measurable (Function.uncurry (flowDensity w ℓ)) :=
  measurable_ballIndicator (f := fun p => ENNReal.ofReal (min (w p.1) (w p.2)))
    ((hw.comp measurable_fst).min (hw.comp measurable_snd)).ennreal_ofReal

/-- The pointwise flow identity. -/
private lemma ofReal_mul_stepMeasure {R ℓ : ℝ} {w : E d → ℝ} (hw : GoodWeight w R) (u : E d)
    {B : Set (E d)} (hB : MeasurableSet B) :
    ENNReal.ofReal (w u) * stepMeasure w R ℓ u B =
      B.indicator (fun u => ENNReal.ofReal (w u) *
        (2⁻¹ + 2⁻¹ * ENNReal.ofReal (1 - moveMass w R ℓ u))) u +
      2⁻¹ * ((volume (closedBall (0 : E d) ℓ))⁻¹ * ∫⁻ y in B, flowDensity w ℓ u y) := by
  have hX : ENNReal.ofReal (w u) * ∫⁻ y in B, ENNReal.ofReal (accept w R u y) ∂proposal ℓ u =
      (volume (closedBall (0 : E d) ℓ))⁻¹ * ∫⁻ y in B, flowDensity w ℓ u y := by
    rw [setLIntegral_proposal ℓ u _ hB, mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    refine lintegral_congr fun y => ?_
    unfold flowDensity
    by_cases hy : y ∈ closedBall u ℓ
    · simp only [Set.indicator_of_mem hy]
      rw [← ENNReal.ofReal_mul (hw.nonneg u), ballWalk_mul_accept hw]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
  rw [stepMeasure_apply w u hB, ← hX]
  by_cases hu : u ∈ B
  · simp only [Set.indicator_of_mem hu, Pi.one_apply]
    ring
  · simp only [Set.indicator_of_notMem hu]
    ring

/-- The ergodic flow from `A` into `B`, written in a form that is visibly symmetric. -/
private lemma flow_eq {R ℓ : ℝ} (hℓ : 0 < ℓ) {w : E d → ℝ} (hw : GoodWeight w R)
    {A B : Set (E d)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ u in A, stepMeasure w R ℓ u B ∂weightLaw w =
      (ENNReal.ofReal (∫ x, w x))⁻¹ *
        ((∫⁻ u in B ∩ A, ENNReal.ofReal (w u) *
            (2⁻¹ + 2⁻¹ * ENNReal.ofReal (1 - moveMass w R ℓ u))) +
          2⁻¹ * ((volume (closedBall (0 : E d) ℓ))⁻¹ *
            ∫⁻ u in A, ∫⁻ y in B, flowDensity w ℓ u y)) := by
  have hK := measurable_flowDensity hw.measurable ℓ
  have hKB : Measurable (fun u => ∫⁻ y in B, flowDensity w ℓ u y) := hK.lintegral_prod_right'
  rw [weightLaw, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
    setLIntegral_withDensity_eq_setLIntegral_mul volume
      hw.measurable.ennreal_ofReal (measurable_stepMeasure_apply hℓ hw hB) hA]
  congr 1
  simp only [Pi.mul_apply]
  simp_rw [ofReal_mul_stepMeasure hw _ hB]
  have hc : (volume (closedBall (0 : E d) ℓ))⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (volume_closedBall_ne_zero hℓ 0)
  rw [lintegral_add_right _ ((hKB.const_mul _).const_mul _),
    lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr two_ne_zero), lintegral_const_mul' _ _ hc,
    lintegral_indicator hB, Measure.restrict_restrict hB]

-- `hd` and `hR` are not needed here; they are kept so that all statements share one interface.
set_option linter.unusedVariables false in
/-- The walk is reversible with respect to `weightLaw w`. -/
theorem stepMeasure_reversible (hd : 1 ≤ d) {R ℓ : ℝ} (hR : 0 < R) (hℓ : 0 < ℓ)
    {w : E d → ℝ} (hw : GoodWeight w R) (A B : Set (E d))
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ u in A, stepMeasure w R ℓ u B ∂weightLaw w =
      ∫⁻ u in B, stepMeasure w R ℓ u A ∂weightLaw w := by
  rw [flow_eq hℓ hw hA hB, flow_eq hℓ hw hB hA, Set.inter_comm B A]
  have hK := measurable_flowDensity hw.measurable ℓ
  have hswap : ∫⁻ u in A, ∫⁻ y in B, flowDensity w ℓ u y =
      ∫⁻ u in B, ∫⁻ y in A, flowDensity w ℓ u y := by
    rw [lintegral_lintegral_swap hK.aemeasurable]
    exact lintegral_congr fun a => lintegral_congr fun b => flowDensity_symm w ℓ b a
  rw [hswap]

/-- `weightLaw w` is stationary for the walk. -/
theorem stepKernel_stationary (hd : 1 ≤ d) {R ℓ : ℝ} (hR : 0 < R) (hℓ : 0 < ℓ)
    {w : E d → ℝ} (hw : GoodWeight w R) (P : Kernel (E d) (E d))
    (hP : ∀ x, P x = stepMeasure w R ℓ x) :
    (weightLaw w).bind P = weightLaw w := by
  ext S hS
  rw [Measure.bind_apply hS P.measurable.aemeasurable]
  have h := stepMeasure_reversible hd hR hℓ hw Set.univ S MeasurableSet.univ hS
  rw [Measure.restrict_univ] at h
  have h1 : ∀ u, stepMeasure w R ℓ u Set.univ = 1 :=
    fun u => (stepMeasure_isProbability hd hℓ hw u).measure_univ
  simp_rw [hP, h, h1]
  rw [lintegral_one, Measure.restrict_apply_univ]

end PurePrivacy1694.BallWalk
