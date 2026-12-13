import Solutions.MixingKernelSplit
import Solutions.SConductanceAverage
import Solutions.AtomlessSplit

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal Function

namespace PurePrivacy1694.Cited

private lemma cut_compl_cell {α ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ι → Set α} (hD : Pairwise (Disjoint on D)) (hcover : (⋃ i, D i) = univ)
    (A : Finset ι) :
    (⋃ i ∈ A, D i)ᶜ = ⋃ j ∈ Finset.univ \ A, D j := by
  ext x
  simp only [mem_compl_iff, mem_iUnion, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · intro hx
    have hx' : x ∈ ⋃ i, D i := by rw [hcover]; trivial
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx'
    exact ⟨j, fun hjA => hx ⟨j, hjA, hj⟩, hj⟩
  · rintro ⟨j, hj, hx⟩ ⟨i, hi, hxi⟩
    by_cases h : i = j
    · exact hj (h ▸ hi)
    · exact (Set.disjoint_left.mp (hD h)) hxi hx

private lemma cell_union_compl {α ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : ι → Set α} (hD : Pairwise (Disjoint on D)) (hcover : (⋃ i, D i) = univ) (i : ι) :
    (D i)ᶜ = ⋃ j ∈ Finset.univ.erase i, D j := by
  convert cut_compl_cell hD hcover {i} using 1 <;> simp

private lemma partition_flow {n N : ℕ} (P : Kernel (E n) (E n)) [IsMarkovKernel P]
    (π : Measure (E n)) [IsProbabilityMeasure π] {D : Fin N → Set (E n)}
    (hDm : ∀ i, MeasurableSet (D i)) (hD : Pairwise (Disjoint on D))
    (hcover : (⋃ i, D i) = univ) (A : Finset (Fin N)) :
    ergodicFlow P π (⋃ i ∈ A, D i) =
      ∑ i ∈ A, ∑ j ∈ Finset.univ.erase i,
        (if j ∉ A then ∫ x in D i, (P x).real (D j) ∂π else 0) := by
  classical
  have hInt (B : Set (E n)) (hB : MeasurableSet B) :
      Integrable (fun x => (P x).real B) π :=
    mixing_unit_integrable π (P.measurable_coe hB).ennreal_toReal
      (fun _ => ENNReal.toReal_nonneg) (fun _ => measureReal_le_one)
  unfold ergodicFlow
  rw [cut_compl_cell hD hcover A, integral_biUnion_finset A (fun i _ => hDm i)
    (fun _ _ _ _ h => hD h)]
  · apply sum_congr rfl
    intro i hi
    have hset : Finset.univ \ A = (Finset.univ.erase i).filter (· ∉ A) := by
      ext j
      simp only [Finset.mem_sdiff, mem_filter, mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun h => ⟨fun e => h (e ▸ hi), h⟩, And.right⟩
    simp_rw [show ∀ x, (P x (⋃ j ∈ Finset.univ \ A, D j)).toReal =
      ∑ j ∈ Finset.univ \ A, (P x).real (D j) from
      fun x => measureReal_biUnion_finset (fun _ _ _ _ h => hD h) (fun j _ => hDm j)]
    rw [integral_finsetSum _ (fun j _ => (hInt _ (hDm j)).integrableOn), hset, sum_filter]
  · exact fun _ _ => (hInt _ (Finset.measurableSet_biUnion _ (fun j _ => hDm j))).integrableOn

private lemma partition_offDiag_le {n N : ℕ} (P : Kernel (E n) (E n)) [IsMarkovKernel P]
    (π : Measure (E n)) [IsProbabilityMeasure π] {D : Fin N → Set (E n)}
    (hDm : ∀ i, MeasurableSet (D i)) (hD : Pairwise (Disjoint on D))
    (hcover : (⋃ i, D i) = univ) (hlazy : ∀ x, (1 / 2 : ℝ≥0∞) ≤ P x {x}) :
    ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∫ x in D i, (P x).real (D j) ∂π ≤ 1 / 2 := by
  classical
  calc
    _ ≤ ∑ i : Fin N, (1 / 2) * π.real (D i) := by
      apply sum_le_sum
      intro i _
      have hint (B : Set (E n)) (hB : MeasurableSet B) :
          Integrable (fun x => (P x).real B) π :=
        mixing_unit_integrable π (P.measurable_coe hB).ennreal_toReal
          (fun _ => ENNReal.toReal_nonneg) (fun _ => measureReal_le_one)
      rw [← integral_finsetSum (μ := π.restrict (D i))
        (f := fun j x => (P x).real (D j)) _ (fun j _ => (hint _ (hDm j)).integrableOn)]
      simp_rw [← show ∀ x, (P x).real (D i)ᶜ =
        ∑ j ∈ Finset.univ.erase i, (P x).real (D j) from by
        intro x
        rw [cell_union_compl hD hcover]
        exact measureReal_biUnion_finset (fun _ _ _ _ h => hD h) (fun j _ => hDm j)]
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const (μ := π)]
      apply setIntegral_mono_on (hint _ (hDm i).compl).integrableOn
        (integrableOn_const (measure_ne_top _ _)) (hDm i)
      intro x hx
      have hh : 1 / 2 ≤ (P x).real {x} := by
        have h := ENNReal.toReal_mono (measure_ne_top _ _) (hlazy x)
        simpa [measureReal_def] using h
      have hd : Disjoint (D i)ᶜ {x} := Set.disjoint_singleton_right.mpr (fun h => h hx)
      have h : (P x).real (D i)ᶜ + (P x).real {x} ≤ 1 := by
        rw [← measureReal_union hd (measurableSet_singleton x)]
        exact measureReal_le_one
      linarith
    _ = _ := by
      rw [← mul_sum, ← measureReal_iUnion_fintype hD hDm, hcover]
      simp

/-- A lazy kernel with atom-free stationary measure has s-conductance at most one half
in the stated range. The off-diagonal flow is at most one half and every balanced
cut in an equal-mass partition has stationary mass one half. -/
lemma mixing_sConductance_bounds {n : ℕ} (P : Kernel (E n) (E n)) [IsMarkovKernel P]
    (π : Measure (E n)) [IsProbabilityMeasure π] [NullSingletonClass π]
    (_hstat : π.bind P = π) (hlazy : ∀ u, (1 / 2 : ℝ≥0∞) ≤ P u {u}) {s : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1 / 4) :
    0 ≤ sConductance P π s ∧ sConductance P π s ≤ 1 / 2 := by
  classical
  have hterm (A : Set (E n)) (h : s < π.real A) :
      0 ≤ ergodicFlow P π A / (π.real A - s) :=
    div_nonneg (integral_nonneg (fun _ => ENNReal.toReal_nonneg)) (sub_nonneg.mpr h.le)
  have hBelow : BddBelow (Set.range fun A : {A : Set (E n) // MeasurableSet A ∧
      s < (π A).toReal ∧ (π A).toReal ≤ 1 / 2} => ergodicFlow P π A.1 / (π.real A.1 - s)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨⟨A, _, h, _⟩, rfl⟩
    exact hterm A h
  obtain ⟨B, _, hB, hBmass⟩ := atomless_split π (B := univ) MeasurableSet.univ
    (c := 1 / 2) (by norm_num) (by rw [probReal_univ]; norm_num)
  let cut_nonempty : Nonempty {A : Set (E n) // MeasurableSet A ∧
      s < (π A).toReal ∧ (π A).toReal ≤ 1 / 2} :=
    ⟨⟨B, hB, by change s < π.real B; rw [hBmass]; linarith, hBmass.le⟩⟩
  have hφ : 0 ≤ sConductance P π s :=
    le_ciInf fun A => hterm A.1 A.2.2.1
  refine ⟨hφ, ?_⟩
  have havg (k : ℕ) : sConductance P π s ≤ ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) := by
    let N := 2 * (k + 1)
    let cuts := (Finset.univ : Finset (Fin N)).powersetCard (k + 1)
    obtain ⟨D, hDm, hD, hcover, hmass⟩ := atomless_equal_partition π (N := N) (by dsimp [N]; omega)
    let w (i j : Fin N) := ∫ x in D i, (P x).real (D j) ∂π
    have hA (A : Finset (Fin N)) (hA : A ∈ cuts) : π.real (⋃ i ∈ A, D i) = 1 / 2 := by
      have hcard : A.card = k + 1 := (mem_powersetCard.mp hA).2
      rw [measureReal_biUnion_finset (fun _ _ _ _ h => hD h) (fun i _ => hDm i)]
      simp_rw [hmass]
      rw [sum_const, nsmul_eq_mul, hcard]
      dsimp [N]
      push_cast
      field_simp
    have hcut (A : Finset (Fin N)) (hm : A ∈ cuts) :
        sConductance P π s * (1 / 4) ≤ ergodicFlow P π (⋃ i ∈ A, D i) := by
      let T := ⋃ i ∈ A, D i
      have hT := Finset.measurableSet_biUnion A (fun i _ => hDm i)
      have ht : π.real T = 1 / 2 := hA A hm
      have hst : s < π.real T := by rw [ht]; linarith
      have hbound : sConductance P π s ≤ ergodicFlow P π T / (π.real T - s) :=
        ciInf_le hBelow ⟨T, hT, hst, ht.le⟩
      exact (mul_le_mul_of_nonneg_left (by rw [ht]; linarith) hφ).trans
        ((le_div_iff₀ (sub_pos.mpr hst)).mp hbound)
    have hcuts : cuts.card = N.choose (k + 1) := by simp [cuts, card_powersetCard]
    have hN : N - 2 = 2 * k := by dsimp [N]; omega
    have hBpos : 0 < (N.choose (k + 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (show k + 1 ≤ N by dsimp [N]; omega)
    have hintegral := partition_offDiag_le P π hDm hD hcover hlazy
    have hsum : (N.choose (k + 1) : ℝ) * (sConductance P π s * (1 / 4)) ≤
        ((2 * k).choose k : ℝ) * (1 / 2) := calc
      _ = ∑ _A ∈ cuts, sConductance P π s * (1 / 4) := by
        rw [sum_const, nsmul_eq_mul, hcuts]
      _ ≤ ∑ A ∈ cuts, ergodicFlow P π (⋃ i ∈ A, D i) :=
        sum_le_sum hcut
      _ = ((2 * k).choose k : ℝ) * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, w i j) := by
        simp_rw [partition_flow P π hDm hD hcover]
        simpa [cuts, w, hN] using balanced_cut_sum (k + 1) (Nat.succ_pos k) w
      _ ≤ _ := mul_le_mul_of_nonneg_left hintegral (by positivity)
    have hr : ((2 * k).choose k : ℝ) =
        ((k : ℝ) + 1) / (2 * (2 * (k : ℝ) + 1)) * (N.choose (k + 1) : ℝ) := by
      rw [div_mul_eq_mul_div, eq_div_iff (by positivity : 2 * (2 * (k : ℝ) + 1) ≠ 0)]
      rw [mul_comm ((k : ℝ) + 1)]
      exact balanced_cross_relation k
    rw [hr] at hsum
    have hle : sConductance P π s * (1 / 4) ≤
        (((k : ℝ) + 1) / (2 * (2 * (k : ℝ) + 1))) * (1 / 2) := by
      apply le_of_mul_le_mul_left _ hBpos
      linear_combination hsum
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at hle
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [hle]
  by_contra! hbad
  set e := sConductance P π s - 1 / 2 with he
  have he0 : 0 < e := sub_pos.mpr hbad
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / e)
  have hke : 1 < (k : ℝ) * e := (div_lt_iff₀ he0).mp hk
  have h := (le_div_iff₀ (show 0 < 2 * (k : ℝ) + 1 by positivity)).mp (havg k)
  rw [show sConductance P π s = e + 1 / 2 by rw [he]; ring] at h
  nlinarith only [hke, h, he0]

end PurePrivacy1694.Cited
