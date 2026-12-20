import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

set_option autoImplicit false

open Finset

namespace PurePrivacy1694.Cited

private lemma balanced_cross_count {N : ℕ} (k : ℕ) (hk : 0 < k) {i j : Fin N} (hij : i ≠ j) :
    ((Finset.univ.powersetCard k).filter
      (fun A : Finset (Fin N) => i ∈ A ∧ j ∉ A)).card = (N - 2).choose (k - 1) := by
  classical
  have heq : (Finset.univ.powersetCard k).filter
      (fun A : Finset (Fin N) => i ∈ A ∧ j ∉ A) =
      ((Finset.univ.erase j).powersetCard k).filter (fun A => {i} ⊆ A) := by
    ext A
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, singleton_subset_iff]
    have hs : A ⊆ Finset.univ.erase j ↔ j ∉ A := by
      constructor
      · intro h hj
        exact (mem_erase.mp (h hj)).1 rfl
      · intro h a ha
        exact mem_erase.mpr ⟨fun h' => h (h' ▸ ha), mem_univ _⟩
    rw [hs]
    tauto
  rw [heq, card_filter_powersetCard_subset _ _ _
    (singleton_subset_iff.mpr (mem_erase.mpr ⟨hij, mem_univ _⟩)) (by simpa using Nat.succ_le_of_lt hk)]
  simp [Nat.sub_sub]

/-- Averaging all balanced cuts counts each ordered pair of distinct indices equally. -/
lemma balanced_cut_sum {N : ℕ} (k : ℕ) (hk : 0 < k) (w : Fin N → Fin N → ℝ) :
    ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
      ∑ i ∈ A, ∑ j ∈ Finset.univ.erase i, (if j ∉ A then w i j else 0) =
    ((N - 2).choose (k - 1) : ℝ) *
      (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, w i j) := by
  classical
  let cuts := (Finset.univ : Finset (Fin N)).powersetCard k
  calc
    _ = ∑ A ∈ cuts, ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        (if i ∈ A ∧ j ∉ A then w i j else 0) := by
      apply sum_congr rfl
      intro A _
      calc
        _ = ∑ i : Fin N, (if i ∈ A then
            ∑ j ∈ Finset.univ.erase i, (if j ∉ A then w i j else 0) else 0) := by
          rw [← sum_filter]
          simp
        _ = _ := by
          apply sum_congr rfl
          intro i _
          by_cases hi : i ∈ A <;> simp [hi]
    _ = ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ A ∈ cuts,
        (if i ∈ A ∧ j ∉ A then w i j else 0) := by
      rw [sum_comm]
      congr 1
      ext i
      rw [sum_comm]
    _ = _ := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j hj
      rw [← sum_filter, sum_const, nsmul_eq_mul,
        balanced_cross_count k hk (mem_erase.mp hj).1.symm]

/-- Clearing denominators in the crossing probability for cuts of (k+1) of (2k+2) cells. -/
lemma balanced_cross_relation (k : ℕ) :
    ((2 * k).choose k : ℝ) * (2 * (2 * (k : ℝ) + 1)) =
      ((2 * (k + 1)).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by
  have h1 := Nat.add_one_mul_choose_eq (2 * k) k
  have h2 := Nat.choose_mul_succ_eq (2 * k + 1) (k + 1)
  have hs : 2 * k + 1 + 1 - (k + 1) = k + 1 := by omega
  rw [hs] at h2
  have h2' : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
  rw [h2'] at h2
  have hr1 :
      (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) =
      ((2 * k + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast h1
  have hr2 :
      ((2 * k + 1).choose (k + 1) : ℝ) * (2 * ((k : ℝ) + 1)) =
      ((2 * (k + 1)).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast h2
  linarith only [hr1, hr2]

end PurePrivacy1694.Cited
