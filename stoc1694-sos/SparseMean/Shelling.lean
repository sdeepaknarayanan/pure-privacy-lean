import SparseMean.Basic

/-!
# Shelling

The decomposition of a vector into `k`-sparse pieces ordered by decreasing absolute value, used
in the proofs of Lemma 10.9 (`lem:sparse-sketch`, display (10.10)–(10.11)) and Fact 6.25
(`fact:sparse-bp`). Instead of sorting, each block is chosen as a `k`-set maximizing the `ℓ₁`
mass of the remaining entries; such a block dominates every remaining entry, which is the only
property of the ordering the paper uses.
-/

open scoped BigOperators

noncomputable section

namespace SparseMean

variable {d : ℕ}

/-- A `k`-subset of `U` whose entries dominate (in absolute value) all other entries of `U`. -/
theorem exists_top_block (k : ℕ) (U : Finset (Fin d)) (x : Vec d) (hk : k ≤ U.card) :
    ∃ B ⊆ U, B.card = k ∧ ∀ i ∈ B, ∀ j ∈ U \ B, |x j| ≤ |x i| := by
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image (U.powersetCard k)
    (fun B => ∑ i ∈ B, |x i|) (Finset.powersetCard_nonempty.2 hk)
  rw [Finset.mem_powersetCard] at hB
  refine ⟨B, hB.1, hB.2, fun i hi j hj => ?_⟩
  rw [Finset.mem_sdiff] at hj
  by_contra hlt
  rw [not_le] at hlt
  have hjB : j ∉ B.erase i := fun h => hj.2 (Finset.mem_of_mem_erase h)
  have hmem : insert j (B.erase i) ∈ U.powersetCard k := by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.insert_subset hj.1 ((Finset.erase_subset _ _).trans hB.1), ?_⟩
    rw [Finset.card_insert_of_notMem hjB, Finset.card_erase_of_mem hi, hB.2]
    have : 1 ≤ k := hB.2 ▸ Finset.card_pos.2 ⟨i, hi⟩
    omega
  have h1 := hmax _ hmem
  rw [Finset.sum_insert hjB] at h1
  have h2 := Finset.add_sum_erase B (fun i => |x i|) hi
  linarith

theorem sqrt_mul_div_cast {k : ℕ} (hk : 0 < k) (s : ℝ) :
    Real.sqrt k * (s / k) = s / Real.sqrt k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk'
  have hss : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk'.le
  field_simp
  rw [Real.sq_sqrt hk'.le]
  ring

/-- Shelling below a level `a`: if all entries of `x` on `U` are at most `a`, then `x_U` is a sum
of restrictions to `k`-subsets of `U` whose Euclidean norms sum to at most
`√k a + ‖x_U‖₁ / √k`. -/
theorem shelling_aux {k : ℕ} (hk : 0 < k) (x : Vec d) :
    ∀ (N : ℕ) (U : Finset (Fin d)), U.card ≤ N → ∀ a : ℝ, 0 ≤ a → (∀ j ∈ U, |x j| ≤ a) →
      ∃ (p : ℕ) (B : Fin p → Finset (Fin d)), (∀ t, B t ⊆ U ∧ (B t).card ≤ k) ∧
        restrictTo U x = ∑ t, restrictTo (B t) x ∧
        ∑ t, ‖restrictTo (B t) x‖ ≤ Real.sqrt k * a + (∑ i ∈ U, |x i|) / Real.sqrt k := by
  have hsk : 0 ≤ Real.sqrt k := Real.sqrt_nonneg _
  intro N
  induction N with
  | zero =>
    intro U hU a ha _
    have hU0 : U = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hU)
    subst hU0
    refine ⟨0, Fin.elim0, fun t => t.elim0, by simp, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_empty]
    simp only [zero_div, add_zero]
    positivity
  | succ N ih =>
    intro U hU a ha hxa
    by_cases hcard : U.card ≤ k
    · refine ⟨1, fun _ => U, fun _ => ⟨le_rfl, hcard⟩, by simp, ?_⟩
      simp only [Finset.univ_unique, Finset.sum_singleton]
      have h1 := norm_restrictTo_le_of_abs_le U x ha hxa
      have h2 : Real.sqrt U.card * a ≤ Real.sqrt k * a :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast hcard)) ha
      have h3 : 0 ≤ (∑ i ∈ U, |x i|) / Real.sqrt k :=
        div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hsk
      linarith
    · rw [not_le] at hcard
      obtain ⟨B0, hB0U, hB0k, htop⟩ := exists_top_block k U x hcard.le
      set U' := U \ B0 with hU'
      have hU'card : U'.card ≤ N := by
        rw [Finset.card_sdiff_of_subset hB0U, hB0k]
        omega
      set a' := (∑ i ∈ B0, |x i|) / k
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      have ha' : 0 ≤ a' := div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hk'.le
      have hxa' : ∀ j ∈ U', |x j| ≤ a' := by
        intro j hj
        rw [le_div_iff₀ hk']
        calc |x j| * k = ∑ _i ∈ B0, |x j| := by simp [hB0k, mul_comm]
          _ ≤ ∑ i ∈ B0, |x i| := Finset.sum_le_sum fun i hi => htop i hi j hj
      obtain ⟨p, B, hB, hsum, hbound⟩ := ih U' hU'card a' ha' hxa'
      refine ⟨p + 1, Fin.cons B0 B, ?_, ?_, ?_⟩
      · intro t
        refine Fin.cases ?_ (fun t => ?_) t
        · simp only [Fin.cons_zero]; exact ⟨hB0U, hB0k.le⟩
        · simp only [Fin.cons_succ]
          exact ⟨(hB t).1.trans Finset.sdiff_subset, (hB t).2⟩
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [← hsum, ← restrictTo_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hB0U]
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have h1 : ‖restrictTo B0 x‖ ≤ Real.sqrt k * a := by
          have := norm_restrictTo_le_of_abs_le B0 x ha fun i hi => hxa i (hB0U hi)
          rwa [hB0k] at this
        have h2 : Real.sqrt k * a' = (∑ i ∈ B0, |x i|) / Real.sqrt k := sqrt_mul_div_cast hk _
        have h3 : ∑ i ∈ U, |x i| = ∑ i ∈ B0, |x i| + ∑ i ∈ U', |x i| := by
          rw [hU', ← Finset.sum_sdiff hB0U]; ring
        rw [h3, add_div]
        linarith

/-- **Shelling** (proof of Lemma 10.9, displays (10.10)–(10.11)). For `k ≥ 1`, every `x_U`
splits as `x_{B₀} + ∑_t x_{B_t}` with `B₀ ⊆ U`, `|B₀| ≤ k`, and `k`-subsets `B_t ⊆ U \ B₀` with
`∑_t ‖x_{B_t}‖₂ ≤ ‖x_U‖₁ / √k`. -/
theorem shelling {k : ℕ} (hk : 0 < k) (x : Vec d) (U : Finset (Fin d)) :
    ∃ (B0 : Finset (Fin d)) (p : ℕ) (B : Fin p → Finset (Fin d)),
      B0 ⊆ U ∧ B0.card ≤ k ∧ (∀ t, B t ⊆ U \ B0 ∧ (B t).card ≤ k) ∧
      restrictTo U x = restrictTo B0 x + ∑ t, restrictTo (B t) x ∧
      ∑ t, ‖restrictTo (B t) x‖ ≤ (∑ i ∈ U, |x i|) / Real.sqrt k := by
  have hsk : 0 ≤ Real.sqrt k := Real.sqrt_nonneg _
  by_cases hcard : U.card ≤ k
  · refine ⟨U, 0, Fin.elim0, le_rfl, hcard, fun t => t.elim0, by simp, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hsk
  · rw [not_le] at hcard
    obtain ⟨B0, hB0U, hB0k, htop⟩ := exists_top_block k U x hcard.le
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    set a' := (∑ i ∈ B0, |x i|) / k
    have ha' : 0 ≤ a' := div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hk'.le
    have hxa' : ∀ j ∈ U \ B0, |x j| ≤ a' := by
      intro j hj
      rw [le_div_iff₀ hk']
      calc |x j| * k = ∑ _i ∈ B0, |x j| := by simp [hB0k, mul_comm]
        _ ≤ ∑ i ∈ B0, |x i| := Finset.sum_le_sum fun i hi => htop i hi j hj
    obtain ⟨p, B, hB, hsum, hbound⟩ := shelling_aux hk x _ (U \ B0) le_rfl a' ha' hxa'
    refine ⟨B0, p, B, hB0U, hB0k.le, hB, ?_, ?_⟩
    · rw [← hsum, ← restrictTo_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hB0U]
    · have h2 : Real.sqrt k * a' = (∑ i ∈ B0, |x i|) / Real.sqrt k := sqrt_mul_div_cast hk _
      have h3 : ∑ i ∈ U, |x i| = ∑ i ∈ B0, |x i| + ∑ i ∈ U \ B0, |x i| := by
        rw [← Finset.sum_sdiff hB0U]; ring
      rw [h3, add_div]
      linarith

end SparseMean
