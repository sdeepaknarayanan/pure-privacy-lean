module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Finite-offset bounds for the shell between two deficit levels. -/

@[expose] public section

namespace ListDecoding

open scoped BigOperators ENNReal
open MeasureTheory

/-- Offset (i) represents the positive multiple ((i+1)gamma) of the spacing. -/
def offsetThreshold (base γ : ℝ) (i : ℕ) : ℝ :=
  base + ((i : ℝ) + 1) * γ

/-- The shell (K_2\setminus K_1) at the chosen offset. -/
def offsetShell {A : Type*} (domain : Set A) (score : A → ℝ) (base γ : ℝ)
    (i : ℕ) : Set A :=
  domain ∩ {x | score x - γ ≤ offsetThreshold base γ i ∧
    offsetThreshold base γ i < score x + γ}

theorem offsetShell_eq_sdiff {A : Type*} (domain : Set A) (score : A → ℝ)
    (base γ : ℝ) (i : ℕ) :
    offsetShell domain score base γ i =
      (domain ∩ {x | score x ≤ offsetThreshold base γ i + γ}) \
      (domain ∩ {x | score x ≤ offsetThreshold base γ i - γ}) := by
  ext x
  change (x ∈ domain ∧ (score x - γ ≤ offsetThreshold base γ i ∧
    offsetThreshold base γ i < score x + γ)) ↔ _
  simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and, not_le]
  constructor
  · rintro ⟨hx, ha, hb⟩
    exact ⟨⟨hx, by linarith⟩, fun _ => by linarith⟩
  · rintro ⟨⟨hx, ha⟩, hb⟩
    refine ⟨hx, by linarith, ?_⟩
    linarith [hb hx]

/-- A half-open interval of width two spacings hits at most two offsets. -/
theorem offsetHits_card_le (J : ℕ) (base γ value : ℝ) (hγ : 0 < γ) :
    ((Finset.range J).filter fun i => value - γ ≤ offsetThreshold base γ i ∧
      offsetThreshold base γ i < value + γ).card ≤ 2 := by
  let hits := (Finset.range J).filter fun i => value - γ ≤ offsetThreshold base γ i ∧
      offsetThreshold base γ i < value + γ
  change hits.card ≤ 2
  by_cases hs : hits.Nonempty
  · let m := hits.min' hs
    have hm : m ∈ hits := Finset.min'_mem _ _
    have hsubset : hits ⊆ {m, m + 1} := by
      intro i hi
      have hmi : m ≤ i := Finset.min'_le _ _ hi
      have hm' := (Finset.mem_filter.mp hm).2.1
      have hi' := (Finset.mem_filter.mp hi).2.2
      have him : i ≤ m + 1 := by
        by_contra! h
        have hcast : (m : ℝ) + 2 ≤ (i : ℝ) := by exact_mod_cast (show m + 2 ≤ i by omega)
        have hgap := mul_le_mul_of_nonneg_right hcast hγ.le
        dsimp [offsetThreshold] at hm' hi'
        linarith
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (Finset.card_le_card hsubset).trans (by simp)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.card_empty]
    decide

private theorem measurableSet_offsetShell {A : Type*} [MeasurableSpace A] {domain : Set A}
    {score : A → ℝ} (hd : MeasurableSet domain) (hs : Measurable score) (base γ : ℝ) (i : ℕ) :
    MeasurableSet (offsetShell domain score base γ i) := by
  exact hd.inter ((measurableSet_le (hs.sub_const _) measurable_const).inter
    (measurableSet_lt measurable_const (hs.add_const _)))

/-- The integral over all offsets of the shell measure is at most twice the domain measure. -/
theorem sum_offsetShell_measure_le {A : Type*} [MeasurableSpace A] {domain : Set A}
    {score : A → ℝ} (hd : MeasurableSet domain) (hs : Measurable score) (μ : Measure A)
    (J : ℕ) (base γ : ℝ) (hγ : 0 < γ) :
    (∑ i ∈ Finset.range J, μ (offsetShell domain score base γ i)) ≤ 2 * μ domain := by
  classical
  let ind := fun i => (offsetShell domain score base γ i).indicator (fun _ => (1 : ℝ≥0∞))
  have hi (i : ℕ) : Measurable (ind i) :=
    measurable_const.indicator (measurableSet_offsetShell hd hs base γ i)
  have ht (i : ℕ) : (∫⁻ x, ind i x ∂μ) = μ (offsetShell domain score base γ i) := by
    exact (lintegral_indicator_const (measurableSet_offsetShell hd hs base γ i) 1).trans
      (one_mul _)
  simp_rw [← ht]
  rw [← lintegral_finsetSum _ (fun i _ => hi i), ← lintegral_indicator_const hd]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ domain
  · simp only [Set.indicator_of_mem hx]
    have hpt (i : ℕ) :
        ind i x = if score x - γ ≤ offsetThreshold base γ i ∧
          offsetThreshold base γ i < score x + γ then (1 : ℝ≥0∞) else 0 := by
      simp [ind, Set.indicator, offsetShell, hx]
    simp only [hpt, Finset.sum_boole]
    exact_mod_cast offsetHits_card_le J base γ (score x) hγ
  · simp [ind, Set.indicator, offsetShell, hx]

open scoped Classical in
/-- The same argument applies to finite grid counts by interchanging the two sums. -/
theorem sum_offsetShell_card_le {A : Type*} (grid : Finset A) (score : A → ℝ)
    (J : ℕ) (base γ : ℝ) (hγ : 0 < γ) :
    (∑ i ∈ Finset.range J,
      (grid.filter fun x => x ∈ offsetShell (Set.univ : Set A) score base γ i).card) ≤
        2 * grid.card := by
  classical
  have hcard (i : ℕ) :
      (grid.filter fun x => x ∈ offsetShell (Set.univ : Set A) score base γ i).card =
        ∑ x ∈ grid, if x ∈ offsetShell (Set.univ : Set A) score base γ i then 1 else 0 := by
    simp
  simp_rw [hcard]
  rw [Finset.sum_comm]
  have hpt (x : A) :
      (∑ i ∈ Finset.range J,
        if x ∈ offsetShell (Set.univ : Set A) score base γ i then 1 else 0 : ℕ) ≤ 2 := by
    simp only [offsetShell, Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_ofPred_eq,
      Finset.sum_boole, Nat.cast_id]
    exact offsetHits_card_le J base γ (score x) hγ
  calc
    _ ≤ ∑ _ ∈ grid, (2 : ℕ) := Finset.sum_le_sum fun x _ => hpt x
    _ = _ := by simp [Nat.mul_comm]

/-- Averaging over the uniform offset gives the expected shell-volume bound. -/
theorem avg_offsetShell_measure_le {A : Type*} [MeasurableSpace A] {domain : Set A}
    {score : A → ℝ} (hd : MeasurableSet domain) (hs : Measurable score) (μ : Measure A)
    (J : ℕ) (base γ : ℝ) (hγ : 0 < γ) :
    (∑ i ∈ Finset.range J, μ (offsetShell domain score base γ i)) / (J : ℝ≥0∞) ≤
      (2 / (J : ℝ≥0∞)) * μ domain := by
  calc
    _ ≤ (2 * μ domain) / (J : ℝ≥0∞) :=
      ENNReal.div_le_div_right (sum_offsetShell_measure_le hd hs μ J base γ hγ) _
    _ = _ := by rw [div_eq_mul_inv, div_eq_mul_inv]; ac_rfl

/-- For a finite-measure domain, shell volume is the difference of the two sublevel volumes. -/
theorem offsetShell_measure_eq_sub {A : Type*} [MeasurableSpace A] {domain : Set A}
    {score : A → ℝ} (hd : MeasurableSet domain) (hs : Measurable score) {μ : Measure A}
    (hfinite : μ domain ≠ ∞) (base γ : ℝ) (hγ : 0 ≤ γ) (i : ℕ) :
    μ (offsetShell domain score base γ i) =
      μ (domain ∩ {x | score x ≤ offsetThreshold base γ i + γ}) -
      μ (domain ∩ {x | score x ≤ offsetThreshold base γ i - γ}) := by
  rw [offsetShell_eq_sdiff]
  apply measure_sdiff
  · rintro x ⟨hd', hs'⟩
    change score x ≤ offsetThreshold base γ i - γ at hs'
    refine ⟨hd', ?_⟩
    change score x ≤ offsetThreshold base γ i + γ
    linarith
  · exact (hd.inter (measurableSet_le hs measurable_const)).nullMeasurableSet
  · exact ne_top_of_le_ne_top hfinite (measure_mono Set.inter_subset_left)

/-- The uniform average is bounded by (2gamma/s) when (s=Jgamma). -/
theorem avg_offsetShell_measure_le_step {A : Type*} [MeasurableSpace A] {domain : Set A}
    {score : A → ℝ} (hd : MeasurableSet domain) (hs : Measurable score) (μ : Measure A)
    (J : ℕ) (hJ : 0 < J) (base γ s : ℝ) (hγ : 0 < γ) (hstep : (J : ℝ) * γ = s) :
    (∑ i ∈ Finset.range J, μ (offsetShell domain score base γ i)) / (J : ℝ≥0∞) ≤
      ENNReal.ofReal (2 * γ / s) * μ domain := by
  have hJ' : 0 < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hreal : 2 * γ / s = 2 / (J : ℝ) := by
    rw [← hstep]
    field_simp
  rw [hreal, ENNReal.ofReal_div_of_pos hJ', ENNReal.ofReal_natCast]
  norm_num
  exact avg_offsetShell_measure_le hd hs μ J base γ hγ

open scoped Classical in
/-- The count of offsets violating the volume budget satisfies the finite Markov bound. -/
theorem offsetShell_bad_card_le {A : Type*} [MeasurableSpace A] {domain : Set A}
    {score : A → ℝ} (hd : MeasurableSet domain) (hs : Measurable score) (μ : Measure A)
    (J : ℕ) (base γ : ℝ) (hγ : 0 < γ) (V : ℝ≥0∞) (hV : 0 < V) (hV' : V ≠ ∞) :
    ((Finset.range J).filter (fun i => V < μ (offsetShell domain score base γ i))).card ≤
      2 * μ domain / V := by
  classical
  let bad := (Finset.range J).filter fun i => V < μ (offsetShell domain score base γ i)
  change (bad.card : ℝ≥0∞) ≤ _
  apply (ENNReal.le_div_iff_mul_le (.inl hV.ne') (.inl hV')).2
  calc
    _ = ∑ _ ∈ bad, V := by simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ bad, μ (offsetShell domain score base γ i) := by
      exact Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
    _ ≤ ∑ i ∈ Finset.range J, μ (offsetShell domain score base γ i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => zero_le
    _ ≤ _ := sum_offsetShell_measure_le hd hs μ J base γ hγ

open scoped Classical in
/-- The expected number of lattice points in the shell is bounded by (2gamma/s)
times the size of the lattice domain. -/
theorem avg_offsetShell_card_le_step {A : Type*} (grid : Finset A) (score : A → ℝ)
    (J : ℕ) (hJ : 0 < J) (base γ s : ℝ) (hγ : 0 < γ) (hstep : (J : ℝ) * γ = s) :
    ((∑ i ∈ Finset.range J,
      (grid.filter fun x => x ∈ offsetShell (Set.univ : Set A) score base γ i).card : ℕ) : ℝ) /
        (J : ℝ) ≤ (2 * γ / s) * (grid.card : ℝ) := by
  have hJ' : 0 < (J : ℝ) := Nat.cast_pos.mpr hJ
  calc
    _ ≤ (2 * (grid.card : ℝ)) / (J : ℝ) := by
      apply div_le_div_of_nonneg_right _ hJ'.le
      exact_mod_cast sum_offsetShell_card_le grid score J base γ hγ
    _ = _ := by
      rw [← hstep]
      field_simp

end ListDecoding
