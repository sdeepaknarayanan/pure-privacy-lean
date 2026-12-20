import Mathlib

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace PurePrivacy1694.Cited

variable {α : Type*} [MeasurableSpace α]

/-- The mass of the open and closed lower level sets straddles any interior quantile. -/
private lemma mixing_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ c : ℝ, μ.real (Iio c) ≤ t ∧ t ≤ μ.real (Iic c) := by
  let F := cdf μ
  let S := {x : ℝ | t ≤ F x}
  obtain ⟨hi, hhi⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds ht1)).exists
  obtain ⟨lo, hlo⟩ := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds ht0)).exists
  have hn : S.Nonempty := ⟨hi, hhi.le⟩
  have hb : BddBelow S := ⟨lo, fun x hx => by
    by_contra! h
    exact (not_le_of_gt hlo) (le_trans hx (F.mono h.le))⟩
  let c := sInf S
  have below (y : ℝ) (hy : y < c) : F y < t := by
    by_contra! h
    exact (not_le_of_gt hy) (csInf_le hb h)
  have above (y : ℝ) (hy : c < y) : t ≤ F y := by
    obtain ⟨z, hz, hzy⟩ := exists_lt_of_csInf_lt hn hy
    exact hz.trans (F.mono hzy.le)
  have hl : Function.leftLim F c ≤ t := by
    apply le_of_tendsto (F.mono.tendsto_leftLim c)
    filter_upwards [self_mem_nhdsWithin] with y hy using (below y hy).le
  have hr : t ≤ F c := by
    apply ge_of_tendsto ((F.right_continuous c).mono Ioi_subset_Ici_self)
    filter_upwards [self_mem_nhdsWithin] with y hy using above y hy
  refine ⟨c, ?_, (cdf_eq_real μ c) ▸ hr⟩
  change (μ (Iio c)).toReal ≤ t
  rw [← measure_cdf μ, (cdf μ).measure_Iio (tendsto_cdf_atBot μ), sub_zero,
    ENNReal.toReal_ofReal (ge_of_tendsto (F.mono.tendsto_leftLim c)
      (Eventually.of_forall (cdf_nonneg μ)))]
  exact hl

/-- Purify the lower level set of a measurable weight at any prescribed interior mass. -/
private lemma mixing_cut_level (π : Measure α) [IsProbabilityMeasure π]
    (split : ∀ B : Set α, MeasurableSet B → ∀ u : ℝ, 0 ≤ u → u ≤ π.real B →
      ∃ D ⊆ B, MeasurableSet D ∧ π.real D = u)
    {g : α → ℝ} (hg : Measurable g) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ (c : ℝ) (A : Set α), MeasurableSet A ∧ π.real A = t ∧
      {x | g x < c} ⊆ A ∧ A ⊆ {x | g x ≤ c} := by
  let _ : IsProbabilityMeasure (π.map g) := Measure.isProbabilityMeasure_map hg.aemeasurable
  obtain ⟨c, hlo, hhi⟩ := mixing_quantile (π.map g) ht0 ht1
  rw [map_measureReal_apply hg measurableSet_Iio] at hlo
  rw [map_measureReal_apply hg measurableSet_Iic] at hhi
  let L := {x | g x < c}
  let U := {x | g x ≤ c}
  have measL : MeasurableSet L := measurableSet_lt hg measurable_const
  have measU : MeasurableSet U := measurableSet_le hg measurable_const
  have hLU : L ⊆ U := fun _ (hx : _ < c) => hx.le
  change π.real L ≤ t at hlo
  change t ≤ π.real U at hhi
  obtain ⟨D, hD, measD, hmD⟩ := split (U \ L) (measU.diff measL)
    (t - π.real L) (sub_nonneg.mpr hlo) (by
      rw [measureReal_sdiff hLU measL]
      linarith)
  refine ⟨c, L ∪ D, measL.union measD, ?_, subset_union_left, union_subset hLU
    (fun x hx => (hD hx).1)⟩
  rw [measureReal_union (Set.disjoint_left.mpr fun x hx hxD => (hD hxD).2 hx) measD, hmD]
  ring

private lemma mixing_test_int (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    Integrable f μ := by
  refine Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hf0 x)] using hf1 x

/-- A fractional test can be replaced by an event of exactly the same stationary
mass whose probability under the other law is at least as large. The laws may
be singular with respect to each other. -/
theorem mixing_purify (π σ : Measure α) [IsProbabilityMeasure π] [IsProbabilityMeasure σ]
    (split : ∀ B : Set α, MeasurableSet B → ∀ u : ℝ, 0 ≤ u → u ≤ π.real B →
      ∃ D ⊆ B, MeasurableSet D ∧ π.real D = u)
    {f : α → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    ∃ A : Set α, MeasurableSet A ∧ π.real A = ∫ x, f x ∂π ∧
      (∫ x, f x ∂σ) ≤ σ.real A := by
  classical
  let t := ∫ x, f x ∂π
  have fπ := mixing_test_int π hf hf0 hf1
  have fσ := mixing_test_int σ hf hf0 hf1
  have hmass (μ : Measure α) [IsProbabilityMeasure μ] : (∫ x, f x ∂μ) ≤ 1 := by
    simpa using integral_mono (mixing_test_int μ hf hf0 hf1) (integrable_const (1 : ℝ)) hf1
  have ht0 : 0 ≤ t := integral_nonneg hf0
  rcases ht0.eq_or_lt with he | ht0
  · let A := {x | f x ≠ 0}
    have mA : MeasurableSet A := (measurableSet_eq_fun hf measurable_const).compl
    have hz := (integral_eq_zero_iff_of_nonneg hf0 fπ).1 he.symm
    have hA : π A = 0 := ae_iff.mp hz
    refine ⟨A, mA, by change (π A).toReal = t; rw [hA, ← he]; rfl, ?_⟩
    rw [← integral_indicator_one mA]
    refine integral_mono fσ ((integrable_const (1 : ℝ)).indicator mA) (fun x => ?_)
    by_cases hx : x ∈ A
    · simpa [Set.indicator_of_mem hx] using hf1 x
    · have hx' : f x = 0 := not_not.mp hx
      simp [Set.indicator_of_notMem hx, hx']
  have ht1 := hmass π
  change t ≤ 1 at ht1
  rcases ht1.eq_or_lt with he | ht1
  · exact ⟨univ, MeasurableSet.univ, by simpa using he.symm, by simpa using hmass σ⟩
  -- Use a common dominating measure. Minimizing its stationary density at fixed
  -- stationary mass maximizes the other measure's mass.
  let ρ := π + σ
  let g := fun x => (π.rnDeriv ρ x).toReal
  have hg : Measurable g := (π.measurable_rnDeriv ρ).ennreal_toReal
  have hac : π ≪ ρ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  obtain ⟨c, A, mA, htA, lower, upper⟩ := mixing_cut_level π split hg ht0 ht1
  let v := A.indicator (fun _ => (1 : ℝ))
  have intv (μ : Measure α) [IsFiniteMeasure μ] : Integrable v μ :=
    (integrable_const (1 : ℝ)).indicator mA
  have valv (μ : Measure α) : (∫ x, v x ∂μ) = μ.real A := integral_indicator_one mA
  have changeLaw (k : α → ℝ) : (∫ x, g x * k x ∂ρ) = ∫ x, k x ∂π :=
    integral_toReal_rnDeriv_mul hac
  have prodInt (k : α → ℝ) (hk : Integrable k π) : Integrable (fun x => g x * k x) ρ :=
    (integrable_toReal_rnDeriv_mul_iff hac).2 hk
  have hc : 0 < c := by
    by_contra! hc
    have hz (x : α) : g x * v x = 0 := by
      by_cases hx : x ∈ A
      · have hg' : g x = 0 := le_antisymm ((upper hx).trans hc) ENNReal.toReal_nonneg
        simp [hg']
      · simp [v, hx]
    have h := changeLaw v
    simp only [hz, integral_zero, valv, htA] at h
    linarith
  have key (x : α) :
      g x * v x - c * v x ≤ g x * f x - c * f x := by
    by_cases hx : x ∈ A
    · have h := mul_nonneg (sub_nonneg.mpr (upper hx)) (sub_nonneg.mpr (hf1 x))
      change (g x * v x - c * v x) ≤ _
      simp only [v, Set.indicator_of_mem hx] 
      nlinarith only [h]
    · have hg' : c ≤ g x := le_of_not_gt (fun hx' => hx (lower hx'))
      have h := mul_nonneg (sub_nonneg.mpr hg') (hf0 x)
      simp only [v, Set.indicator_of_notMem hx, mul_zero, sub_self]
      linarith
  have fρ : Integrable f ρ := fπ.add_measure fσ
  have h := integral_mono ((prodInt v (intv π)).sub ((intv ρ).const_mul c))
    ((prodInt f fπ).sub (fρ.const_mul c)) key
  change (∫ x, g x * v x - c * v x ∂ρ) ≤ ∫ x, g x * f x - c * f x ∂ρ at h
  rw [integral_sub (prodInt v (intv π)) ((intv ρ).const_mul c),
    integral_sub (prodInt f fπ) (fρ.const_mul c), integral_const_mul,
    integral_const_mul, changeLaw, changeLaw, valv π, htA] at h
  change t - c*(∫ x, v x ∂ρ) ≤ t - c*(∫ x, f x ∂ρ) at h
  have hρ : (∫ x, f x ∂ρ) ≤ ∫ x, v x ∂ρ :=
    (mul_le_mul_iff_right₀ hc).1 (by linarith)
  dsimp only [ρ] at hρ
  rw [integral_add_measure fπ fσ, integral_add_measure (intv π) (intv σ),
    valv π, htA, valv σ] at hρ
  exact ⟨A, mA, htA, (add_le_add_iff_left t).1 hρ⟩

end PurePrivacy1694.Cited
