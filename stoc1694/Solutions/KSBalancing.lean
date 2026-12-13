import Solutions.KSMainStatement

set_option autoImplicit false

open scoped BigOperators
open PurePrivacy1694.KSMain

namespace PurePrivacy1694.KSCert

variable {n : ℕ}

/-!
# Balancing a sign labelling

Two elementary facts about labellings `σ : Label n`.

* `card_imbalanced_le`: Chebyshev for the sum of `n` fair signs.
* `exists_balanced_near`: on an even number of vertices, every labelling is
  within `|∑ i, sign (σ i)| / 2` label flips of a balanced one.
-/

/-! ## Signs -/

private theorem sign_true_eq : sign true = 1 := by simp [sign]

private theorem sign_false_eq : sign false = -1 := by simp [sign]

private theorem sign_mul_sign_self (b : Bool) : sign b * sign b = 1 := by
  cases b <;> simp [sign]

private theorem sign_bnot (b : Bool) : sign (!b) = -sign b := by
  cases b <;> simp [sign]

private theorem abs_sign_eq_one (b : Bool) : |sign b| = 1 := by
  cases b <;> simp [sign]

/-! ## Second moment of the sum of fair signs -/

/-- Flipping the label of vertex `i`, as a permutation of the labellings. -/
private def flipAt (i : Fin n) : Equiv.Perm (Label n) where
  toFun σ := Function.update σ i (!σ i)
  invFun σ := Function.update σ i (!σ i)
  left_inv σ := by simp
  right_inv σ := by simp

private theorem flipAt_apply_self (i : Fin n) (σ : Label n) : flipAt i σ i = !σ i := by
  change Function.update σ i (!σ i) i = !σ i
  exact Function.update_self i _ σ

private theorem flipAt_apply_of_ne {i j : Fin n} (hij : i ≠ j) (σ : Label n) :
    flipAt i σ j = σ j := by
  change Function.update σ i (!σ i) j = σ j
  exact Function.update_of_ne hij.symm _ σ

/-- The cross terms of the second moment vanish: flipping the label of `i`
negates `sign (σ i) * sign (σ j)`. -/
private theorem sum_sign_mul_sign_of_ne {i j : Fin n} (hij : i ≠ j) :
    ∑ σ : Label n, sign (σ i) * sign (σ j) = 0 := by
  have h := Equiv.sum_comp (flipAt i) (fun σ : Label n => sign (σ i) * sign (σ j))
  have h2 : ∀ σ : Label n,
      sign (flipAt i σ i) * sign (flipAt i σ j) = -(sign (σ i) * sign (σ j)) := by
    intro σ
    rw [flipAt_apply_self, flipAt_apply_of_ne hij, sign_bnot]
    ring
  simp only [h2, Finset.sum_neg_distrib] at h
  linarith

/-- The second moment of the sum of `n` fair signs, unnormalised: the sum over
all labellings of the squared imbalance is `n 2 ^ n`. -/
private theorem sum_sq_sum_sign (n : ℕ) :
    ∑ σ : Label n, (∑ i, sign (σ i)) ^ 2 = n * 2 ^ n := by
  have h1 : ∀ σ : Label n,
      (∑ i, sign (σ i)) ^ 2 = ∑ i, ∑ j, sign (σ i) * sign (σ j) := by
    intro σ
    rw [sq, Finset.sum_mul_sum]
  have h2 : ∀ i : Fin n, ∑ σ : Label n, ∑ j, sign (σ i) * sign (σ j) = 2 ^ n := by
    intro i
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · simp [sign_mul_sign_self]
    · intro j _ hji
      exact sum_sign_mul_sign_of_ne (Ne.symm hji)
    · intro h
      exact absurd (Finset.mem_univ i) h
  simp only [h1]
  rw [Finset.sum_comm]
  simp [h2]

/-- Chebyshev for the sum of `n` fair signs: at most a `1 / C` fraction of the
labellings has squared imbalance above `C n`. -/
theorem card_imbalanced_le (n : ℕ) {C : ℝ} (hC : 0 < C) :
    ((Finset.univ.filter fun σ : Label n => C * n < (∑ i, sign (σ i)) ^ 2).card : ℝ) ≤
      2 ^ n / C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty :
        (Finset.univ.filter fun σ : Label 0 =>
          C * ((0 : ℕ) : ℝ) < (∑ i, sign (σ i)) ^ 2) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro σ _
      simp
    rw [hempty]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 :
        ((Finset.univ.filter fun σ : Label n =>
            C * n < (∑ i, sign (σ i)) ^ 2).card : ℝ) * (C * n) ≤
          ∑ σ ∈ Finset.univ.filter (fun σ : Label n => C * n < (∑ i, sign (σ i)) ^ 2),
            (∑ i, sign (σ i)) ^ 2 := by
      rw [← nsmul_eq_mul]
      apply Finset.card_nsmul_le_sum
      intro σ hσ
      exact (Finset.mem_filter.mp hσ).2.le
    have h2 :
        ∑ σ ∈ Finset.univ.filter (fun σ : Label n => C * n < (∑ i, sign (σ i)) ^ 2),
            (∑ i, sign (σ i)) ^ 2 ≤
          ∑ σ : Label n, (∑ i, sign (σ i)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)
    rw [sum_sq_sum_sign] at h2
    have h3 :
        ((Finset.univ.filter fun σ : Label n =>
            C * n < (∑ i, sign (σ i)) ^ 2).card : ℝ) * C * n ≤ 2 ^ n * n := by
      linarith [h1.trans h2]
    rw [le_div_iff₀ hC]
    exact le_of_mul_le_mul_right h3 hn'

/-! ## Balancing -/

/-- The sum of the signs is the number of `true` labels minus the number of
`false` labels. -/
private theorem sum_sign_eq_card_sub_card (σ : Label n) :
    ∑ i, sign (σ i) =
      ((Finset.univ.filter fun i => σ i = true).card : ℝ) -
        ((Finset.univ.filter fun i => σ i = false).card : ℝ) := by
  have h : ∀ i, sign (σ i) =
      (if σ i = true then (1 : ℝ) else 0) - (if σ i = false then (1 : ℝ) else 0) := by
    intro i
    cases σ i <;> simp [sign]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_boole]

private theorem card_true_add_card_false (σ : Label n) :
    (Finset.univ.filter fun i => σ i = true).card +
      (Finset.univ.filter fun i => σ i = false).card = n := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun i => σ i = true)
  simpa using h

/-- If the imbalance of `σ` is `2 k` in the direction of the label `c`, and `c`
occurs at least `k` times, then flipping `k` of the labels `c` balances `σ`. -/
private theorem exists_balanced_of_card (σ : Label n) (c : Bool) (k : ℕ)
    (hk : k ≤ (Finset.univ.filter fun i => σ i = c).card)
    (hs : ∑ i, sign (σ i) = 2 * sign c * k) :
    ∃ τ : Label n, Balanced τ ∧
      ((Finset.univ.filter fun i => σ i ≠ τ i).card : ℝ) ≤ |∑ i, sign (σ i)| / 2 := by
  obtain ⟨U, hU, hUk⟩ := Finset.exists_subset_card_eq hk
  have hUc : ∀ i ∈ U, σ i = c := fun i hi => (Finset.mem_filter.mp (hU hi)).2
  refine ⟨fun i => if i ∈ U then !c else σ i, ?_, ?_⟩
  · have h : ∀ i, sign (if i ∈ U then !c else σ i) =
        sign (σ i) - (if i ∈ U then 2 * sign c else 0) := by
      intro i
      by_cases hi : i ∈ U
      · rw [if_pos hi, if_pos hi, hUc i hi, sign_bnot]
        ring
      · rw [if_neg hi, if_neg hi, sub_zero]
    have hsum : ∑ i : Fin n, (if i ∈ U then 2 * sign c else 0) = 2 * sign c * k := by
      rw [Fintype.sum_ite_mem, Finset.sum_const, hUk, nsmul_eq_mul]
      ring
    unfold KSMain.Balanced
    simp only [h, Finset.sum_sub_distrib]
    rw [hsum, hs, sub_self]
  · have hfilter :
        (Finset.univ.filter fun i => σ i ≠ (if i ∈ U then !c else σ i)) = U := by
      ext i
      by_cases hi : i ∈ U
      · simp [hi, hUc i hi]
      · simp [hi]
    have habs : |2 * sign c * (k : ℝ)| = 2 * k := by
      rw [abs_mul, abs_mul, abs_sign_eq_one, Nat.abs_cast, abs_two]
      ring
    rw [hfilter, hUk, hs, habs]
    linarith

/-- Every labelling of an even number of vertices can be balanced by flipping
half of its imbalance many labels. -/
theorem exists_balanced_near (hn : Even n) (σ : Label n) :
    ∃ τ : Label n, Balanced τ ∧
      ((Finset.univ.filter fun i => σ i ≠ τ i).card : ℝ) ≤ |∑ i, sign (σ i)| / 2 := by
  obtain ⟨m, hm⟩ := hn
  obtain ⟨a, ha⟩ : ∃ a, (Finset.univ.filter fun i => σ i = true).card = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, (Finset.univ.filter fun i => σ i = false).card = b := ⟨_, rfl⟩
  have hab : a + b = n := by
    rw [← ha, ← hb]
    exact card_true_add_card_false σ
  have hs : ∑ i, sign (σ i) = (a : ℝ) - b := by
    rw [← ha, ← hb]
    exact sum_sign_eq_card_sub_card σ
  rcases le_total b a with hba | hba
  · obtain ⟨k, hk⟩ : ∃ k, a = b + 2 * k := ⟨m - b, by omega⟩
    have hk' : (a : ℝ) = b + 2 * k := by exact_mod_cast hk
    refine exists_balanced_of_card σ true k (by rw [ha]; omega) ?_
    rw [hs, hk', sign_true_eq]
    ring
  · obtain ⟨k, hk⟩ : ∃ k, b = a + 2 * k := ⟨m - a, by omega⟩
    have hk' : (b : ℝ) = a + 2 * k := by exact_mod_cast hk
    refine exists_balanced_of_card σ false k (by rw [hb]; omega) ?_
    rw [hs, hk', sign_false_eq]
    ring

end PurePrivacy1694.KSCert
