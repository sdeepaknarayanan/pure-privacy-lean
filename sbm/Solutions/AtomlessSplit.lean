import Solutions.CitedAnalysis

open Filter Set MeasureTheory
open scoped ENNReal Topology

namespace PurePrivacy1694.Cited

/-- Half-lines exhaust every intermediate mass of a finite atom-free measure on the line. -/
private theorem exists_halfLine_measureReal (μ : Measure ℝ) [IsFiniteMeasure μ]
    [NullSingletonClass μ] {c : ℝ} (hc₀ : 0 < c) (hc₁ : c < μ.real univ) :
    ∃ x : ℝ, μ.real (Iic x) = c := by
  let F (x : ℝ) := μ.real (Iic x)
  have hF : Continuous F := by
    have h := (integrable_const (μ := μ) (1 : ℝ)).continuous_primitive (0 : ℝ)
    apply (h.add_const (μ.real (Iic 0))).congr
    intro x
    simp [F, intervalIntegral.integral_const_of_cdf]
  have hbot : Tendsto F atBot (𝓝 0) := by
    have h := tendsto_measure_iInter_atBot (μ := μ) (s := fun x : ℝ => Iic x)
      (fun _ => measurableSet_Iic.nullMeasurableSet) monotone_Iic
      ⟨0, measure_ne_top _ _⟩
    have hempty : (⋂ x : ℝ, Iic x) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact (not_le_of_gt (sub_lt_self x zero_lt_one)) (mem_iInter.mp hx (x - 1))
    rw [hempty, measure_empty] at h
    simpa only [F, measureReal_def, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have htop : Tendsto F atTop (𝓝 (μ.real univ)) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ univ)).comp (tendsto_measure_Iic_atTop μ)
  obtain ⟨a, ha⟩ := (hbot.eventually_le_const hc₀).exists
  obtain ⟨b, hb⟩ := (htop.eventually_const_le hc₁).exists
  exact intermediate_value_univ a b hF ⟨ha, hb⟩

/-- Every measurable set in an atom-free standard Borel finite measure space has
a measurable subset of each prescribed mass between zero and its own mass. -/
theorem atomless_split {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] [NullSingletonClass μ] {B : Set Ω}
    (hB : MeasurableSet B) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ μ.real B) :
    ∃ C ⊆ B, MeasurableSet C ∧ μ.real C = c := by
  rcases hc₀.eq_or_lt with rfl | hc₀
  · exact ⟨∅, empty_subset _, MeasurableSet.empty, by simp⟩
  rcases hc₁.eq_or_lt with h | hc₁
  · exact ⟨B, Subset.rfl, hB, h.symm⟩
  obtain ⟨f, hf⟩ := exists_measurableEmbedding_real Ω
  let ν := (μ.restrict B).map f
  have : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure ((μ.restrict B).map f))
  have : NullSingletonClass ν := by
    refine ⟨fun x => ?_⟩
    rw [show ν = (μ.restrict B).map f from rfl, hf.map_apply]
    apply Set.Subsingleton.measure_zero
    intro a ha b hb
    exact hf.injective (ha.trans hb.symm)
  have hmass : ν.real univ = μ.real B := by
    simp [ν, map_measureReal_apply hf.measurable, measureReal_def]
  obtain ⟨x, hx⟩ := exists_halfLine_measureReal ν hc₀ (hmass.symm ▸ hc₁)
  have hpre : MeasurableSet (f ⁻¹' Iic x) := hf.measurable measurableSet_Iic
  refine ⟨f ⁻¹' Iic x ∩ B, inter_subset_right, hpre.inter hB, ?_⟩
  simpa only [ν, map_measureReal_apply hf.measurable measurableSet_Iic, measureReal_def,
    Measure.restrict_apply hpre] using hx

open scoped Function

private theorem partition_set_equal_mass {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] [NullSingletonClass μ] {c : ℝ} (hc : 0 ≤ c)
    (n : ℕ) {B : Set Ω} (hB : MeasurableSet B) (hm : μ.real B = ((n : ℝ) + 1) * c) :
    ∃ D : Fin (n + 1) → Set Ω, (∀ i, MeasurableSet (D i)) ∧ Pairwise (Disjoint on D) ∧
      (⋃ i, D i) = B ∧ (∀ i, μ.real (D i) = c) := by
  induction n generalizing B with
  | zero =>
    refine ⟨fun _ => B, fun _ => hB, ?_, ?_, fun _ => by simpa using hm⟩
    · intro i j hij
      exact (hij (Fin.ext (by omega))).elim
    · exact Set.iUnion_const (ι := Fin 1) B
  | succ n ih =>
    have hm' : μ.real B = ((n : ℝ) + 1 + 1) * c := by simpa using hm
    have hle : c ≤ μ.real B := by
      rw [hm']
      nlinarith [mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ)) hc]
    obtain ⟨C, hCB, hC, hmC⟩ := atomless_split μ hB hc hle
    have hdiff : μ.real (B \ C) = ((n : ℝ) + 1) * c := by
      rw [measureReal_sdiff hCB hC, hm', hmC]
      ring
    obtain ⟨D, hD, hdisj, hcov, hmD⟩ := ih (hB.diff hC) hdiff
    have hdisjC (i) : Disjoint (D i) C :=
      (Set.disjoint_sdiff_left).mono_left (hcov ▸ subset_iUnion D i)
    refine ⟨Fin.cons C D, Fin.forall_fin_succ.mpr ⟨hC, hD⟩,
      pairwise_fin_succ_iff.mpr ⟨hdisjC, fun i => (hdisjC i).symm, hdisj⟩, ?_,
      Fin.forall_fin_succ.mpr ⟨hmC, hmD⟩⟩
    rw [Set.iUnion_fin_add_one_eq_iUnion_succ]
    change C ∪ (⋃ i, D i) = B
    rw [hcov, union_sdiff_cancel hCB]

/-- Partition an atom-free standard Borel probability space into N sets of equal mass. -/
theorem atomless_equal_partition {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [NullSingletonClass μ] {N : ℕ} (hN : 0 < N) :
    ∃ D : Fin N → Set Ω, (∀ i, MeasurableSet (D i)) ∧ Pairwise (Disjoint on D) ∧
      (⋃ i, D i) = univ ∧ (∀ i, μ.real (D i) = 1 / (N : ℝ)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  apply partition_set_equal_mass μ (by positivity) n MeasurableSet.univ
  rw [probReal_univ, Nat.cast_succ]
  field_simp

end PurePrivacy1694.Cited
