import Solutions.KSLocalBounds

set_option autoImplicit false

open scoped BigOperators
open PurePrivacy1694.KSMain

namespace PurePrivacy1694.KSCert

variable {n : ℕ}

/-!
# Lemma 8.7: local bounds for the truncated adjacency matrix

Source: STOC 2027 submission 1694, Lemma 8.7 (printed p.68).

For the degree cutoff `B`, the matrices `Adj(G_B)` and `D°_G` have row and
column sums at most `B` on every graph, and entrywise `ℓ¹` edge sensitivity at
most `2 + 4 B` and `2 B`. The filtered Bethe-Hessian `H_G` of (8.14) inherits
such bounds from the closure rules of `Solutions/KSLocalBounds.lean`.

Everything here is deterministic and holds for every `n`, including `n = 0`.
-/

/-! ## Adjacency and degrees under a change of one pair -/

/-- Adjacency is a symmetric relation. -/
theorem adj_comm (G : Graph n) (i j : Fin n) : adj G i j = adj G j i := by
  unfold adj
  rcases lt_trichotomy i j with h | h | h
  · rw [dif_pos h, dif_neg (not_lt_of_gt h), dif_pos h]
  · subst h
    rfl
  · rw [dif_neg (not_lt_of_gt h), dif_pos h, dif_pos h]

/-- No vertex is adjacent to itself. -/
theorem adj_self (G : Graph n) (i : Fin n) : adj G i i = false := by
  unfold adj
  rw [dif_neg (lt_irrefl i), dif_neg (lt_irrefl i)]

/-- Two graphs that agree off the pair `e` have the same adjacency at every
ordered pair other than the two orientations of `e`. -/
theorem adj_eq_of_agree {G G' : Graph n} {e : Edge n}
    (h : ∀ e', e' ≠ e → G e' = G' e') (i j : Fin n)
    (hij : ¬(i = e.val.1 ∧ j = e.val.2)) (hji : ¬(j = e.val.1 ∧ i = e.val.2)) :
    adj G i j = adj G' i j := by
  unfold adj
  by_cases h1 : i < j
  · rw [dif_pos h1, dif_pos h1]
    refine h _ fun he => ?_
    subst he
    exact hij ⟨rfl, rfl⟩
  · rw [dif_neg h1, dif_neg h1]
    by_cases h2 : j < i
    · rw [dif_pos h2, dif_pos h2]
      refine h _ fun he => ?_
      subst he
      exact hji ⟨rfl, rfl⟩
    · rw [dif_neg h2, dif_neg h2]

/-- A vertex with the same neighbours in two graphs has the same degree. -/
theorem degree_eq_of_adj_eq {G G' : Graph n} {i : Fin n}
    (h : ∀ j, adj G i j = adj G' i j) : degree G i = degree G' i := by
  unfold degree
  simp only [h]

/-! ## The truncated adjacency matrix -/

/-- Truncated adjacency is a symmetric relation. -/
theorem truncAdj_comm (B : ℕ) (G : Graph n) (i j : Fin n) :
    truncAdj B G i j = truncAdj B G j i := by
  unfold truncAdj
  rw [adj_comm G i j, Bool.and_assoc, Bool.and_assoc,
    Bool.and_comm (decide (degree G i ≤ B))]

/-- The entries of the truncated adjacency matrix are symmetric. -/
theorem truncAdjMatrix_comm (B : ℕ) (G : Graph n) (i j : Fin n) :
    truncAdjMatrix B G i j = truncAdjMatrix B G j i := by
  unfold truncAdjMatrix
  rw [truncAdj_comm]

/-- The truncated adjacency matrix is symmetric. -/
theorem truncAdjMatrix_isSymm (B : ℕ) (G : Graph n) : (truncAdjMatrix B G).IsSymm :=
  Matrix.IsSymm.ext fun i j => truncAdjMatrix_comm B G j i

/-- The entries of the truncated adjacency matrix are nonnegative. -/
theorem truncAdjMatrix_nonneg (B : ℕ) (G : Graph n) (i j : Fin n) :
    0 ≤ truncAdjMatrix B G i j := by
  unfold truncAdjMatrix
  split_ifs
  · exact zero_le_one
  · exact le_rfl

/-- The entries of the truncated adjacency matrix are at most one. -/
theorem truncAdjMatrix_le_one (B : ℕ) (G : Graph n) (i j : Fin n) :
    truncAdjMatrix B G i j ≤ 1 := by
  unfold truncAdjMatrix
  split_ifs
  · exact le_rfl
  · exact zero_le_one

/-- The row of a vertex of degree above `B` is zero. -/
theorem truncAdjMatrix_eq_zero_of_not_le (B : ℕ) (G : Graph n) {i : Fin n}
    (hi : ¬degree G i ≤ B) (j : Fin n) : truncAdjMatrix B G i j = 0 := by
  unfold truncAdjMatrix truncAdj
  simp [hi]

/-- An entry of the truncated adjacency matrix is at most the adjacency
indicator of the original graph. -/
theorem truncAdjMatrix_le_adj (B : ℕ) (G : Graph n) (i j : Fin n) :
    truncAdjMatrix B G i j ≤ if adj G i j = true then 1 else 0 := by
  unfold truncAdjMatrix truncAdj
  by_cases ha : adj G i j = true
  · rw [if_pos ha]
    split_ifs
    · exact le_rfl
    · exact zero_le_one
  · rw [if_neg ha]
    simp [ha]

/-- Every row of the truncated adjacency matrix has absolute sum at most `B`. -/
theorem truncAdjMatrix_row_le (B : ℕ) (G : Graph n) (i : Fin n) :
    ∑ j, |truncAdjMatrix B G i j| ≤ B := by
  by_cases hi : degree G i ≤ B
  · calc ∑ j, |truncAdjMatrix B G i j|
        ≤ ∑ j, (if adj G i j = true then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_of_nonneg (truncAdjMatrix_nonneg B G i j)]
          exact truncAdjMatrix_le_adj B G i j
      _ = (degree G i : ℝ) := by
          unfold degree
          rw [Finset.sum_boole]
      _ ≤ B := by exact_mod_cast hi
  · have hz : ∀ j, |truncAdjMatrix B G i j| = 0 := fun j => by
      rw [truncAdjMatrix_eq_zero_of_not_le B G hi j, abs_zero]
    rw [Finset.sum_congr rfl fun j _ => hz j, Finset.sum_const_zero]
    exact Nat.cast_nonneg B

/-- Row `i` of `Adj(G_B) - Adj(G'_B)` away from column `w` has absolute sum at
most `B`, when the two graphs give `i` the same neighbours other than `w` and
the same degrees to all vertices other than `i` and `w`. -/
theorem truncAdjMatrix_rowDiff_le (B : ℕ) {G G' : Graph n} (i w : Fin n)
    (hadj : ∀ j, j ≠ w → adj G i j = adj G' i j)
    (hdeg : ∀ j, j ≠ w → j ≠ i → degree G j = degree G' j) :
    ∑ j, (if j = w then 0 else |truncAdjMatrix B G i j - truncAdjMatrix B G' i j|) ≤ B := by
  by_cases hG : degree G i ≤ B
  · by_cases hG' : degree G' i ≤ B
    · -- The retention mask of `i` is the same, so nothing changes off column `w`.
      have hz : ∀ j,
          (if j = w then 0 else |truncAdjMatrix B G i j - truncAdjMatrix B G' i j|) = 0 := by
        intro j
        by_cases hjw : j = w
        · rw [if_pos hjw]
        · rw [if_neg hjw]
          have hT : truncAdj B G i j = truncAdj B G' i j := by
            by_cases hji : j = i
            · subst hji
              unfold truncAdj
              rw [adj_self, adj_self]
              rfl
            · unfold truncAdj
              rw [hadj j hjw, hdeg j hjw hji, decide_eq_true hG, decide_eq_true hG']
          unfold truncAdjMatrix
          rw [hT, sub_self, abs_zero]
      rw [Finset.sum_congr rfl fun j _ => hz j, Finset.sum_const_zero]
      exact Nat.cast_nonneg B
    · -- Row `i` of `Adj(G'_B)` is zero.
      refine le_trans (Finset.sum_le_sum fun j _ => ?_) (truncAdjMatrix_row_le B G i)
      split_ifs
      · exact abs_nonneg _
      · rw [truncAdjMatrix_eq_zero_of_not_le B G' hG' j, sub_zero]
  · -- Row `i` of `Adj(G_B)` is zero.
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (truncAdjMatrix_row_le B G' i)
    split_ifs
    · exact abs_nonneg _
    · rw [truncAdjMatrix_eq_zero_of_not_le B G hG j, zero_sub, abs_neg]

/-! ## Matrices supported on two rows and two columns -/

/-- A double sum supported on row `u` is the sum over that row. -/
private theorem sum_sum_ite_row (u : Fin n) (g : Fin n → ℝ) :
    ∑ i, ∑ j, (if i = u then g j else 0) = ∑ j, g j := by
  rw [Finset.sum_eq_single u]
  · simp
  · intro i _ hi
    simp [hi]
  · intro h
    exact absurd (Finset.mem_univ u) h

/-- A double sum supported on column `u` is the sum over that column. -/
private theorem sum_sum_ite_col (u : Fin n) (g : Fin n → ℝ) :
    ∑ i, ∑ j, (if j = u then g i else 0) = ∑ i, g i := by
  simp

/-- The indicator of one entry sums to one. -/
private theorem sum_sum_ite_pair (u v : Fin n) :
    ∑ i, ∑ j, (if i = u ∧ j = v then (1 : ℝ) else 0) = 1 := by
  rw [Finset.sum_eq_single u]
  · simp
  · intro i _ hi
    simp [hi]
  · intro h
    exact absurd (Finset.mem_univ u) h

/-- A symmetric matrix that vanishes off rows and columns `u, v` has entrywise
`ℓ¹` norm at most `2 + 4 b`, when rows `u` and `v` have absolute sums at most
`b` away from the entries `(u, v)` and `(v, u)`, and `|D u v| ≤ 1`. -/
theorem l1_le_of_cross {D : Matrix (Fin n) (Fin n) ℝ} {u v : Fin n} {b : ℝ}
    (hsymm : ∀ i j, D i j = D j i)
    (h0 : ∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → D i j = 0)
    (hu : ∑ j, (if j = v then 0 else |D u j|) ≤ b)
    (hv : ∑ j, (if j = u then 0 else |D v j|) ≤ b)
    (huv : |D u v| ≤ 1) : l1 D ≤ 2 + 4 * b := by
  have key : ∀ i j, |D i j| ≤
      (if i = u then (if j = v then 0 else |D u j|) else 0) +
      (if i = v then (if j = u then 0 else |D v j|) else 0) +
      (if j = u then (if i = v then 0 else |D u i|) else 0) +
      (if j = v then (if i = u then 0 else |D v i|) else 0) +
      (if i = u ∧ j = v then 1 else 0) +
      (if i = v ∧ j = u then 1 else 0) := by
    intro i j
    have n1 : (0 : ℝ) ≤ (if i = u then (if j = v then 0 else |D u j|) else 0) := by
      split_ifs <;> first | exact le_rfl | exact abs_nonneg _
    have n2 : (0 : ℝ) ≤ (if i = v then (if j = u then 0 else |D v j|) else 0) := by
      split_ifs <;> first | exact le_rfl | exact abs_nonneg _
    have n3 : (0 : ℝ) ≤ (if j = u then (if i = v then 0 else |D u i|) else 0) := by
      split_ifs <;> first | exact le_rfl | exact abs_nonneg _
    have n4 : (0 : ℝ) ≤ (if j = v then (if i = u then 0 else |D v i|) else 0) := by
      split_ifs <;> first | exact le_rfl | exact abs_nonneg _
    have n5 : (0 : ℝ) ≤ (if i = u ∧ j = v then 1 else 0) := by
      split_ifs <;> first | exact le_rfl | exact zero_le_one
    have n6 : (0 : ℝ) ≤ (if i = v ∧ j = u then 1 else 0) := by
      split_ifs <;> first | exact le_rfl | exact zero_le_one
    by_cases hiu : i = u
    · by_cases hjv : j = v
      · have hb : |D i j| ≤ (if i = u ∧ j = v then (1 : ℝ) else 0) := by
          rw [if_pos ⟨hiu, hjv⟩, hiu, hjv]
          exact huv
        linarith
      · have hb : |D i j| ≤ (if i = u then (if j = v then 0 else |D u j|) else 0) := by
          rw [if_pos hiu, if_neg hjv, hiu]
        linarith
    · by_cases hiv : i = v
      · by_cases hju : j = u
        · have hb : |D i j| ≤ (if i = v ∧ j = u then (1 : ℝ) else 0) := by
            rw [if_pos ⟨hiv, hju⟩, hiv, hju, hsymm]
            exact huv
          linarith
        · have hb : |D i j| ≤ (if i = v then (if j = u then 0 else |D v j|) else 0) := by
            rw [if_pos hiv, if_neg hju, hiv]
          linarith
      · by_cases hju : j = u
        · have hb : |D i j| ≤ (if j = u then (if i = v then 0 else |D u i|) else 0) := by
            rw [if_pos hju, if_neg hiv, hju, hsymm]
          linarith
        · by_cases hjv : j = v
          · have hb : |D i j| ≤ (if j = v then (if i = u then 0 else |D v i|) else 0) := by
              rw [if_pos hjv, if_neg hiu, hjv, hsymm]
            linarith
          · rw [h0 i j hiu hiv hju hjv, abs_zero]
            linarith
  have e1 : ∑ i, ∑ j, (if i = u then (if j = v then 0 else |D u j|) else 0) =
      ∑ j, (if j = v then 0 else |D u j|) := sum_sum_ite_row u _
  have e2 : ∑ i, ∑ j, (if i = v then (if j = u then 0 else |D v j|) else 0) =
      ∑ j, (if j = u then 0 else |D v j|) := sum_sum_ite_row v _
  have e3 : ∑ i, ∑ j, (if j = u then (if i = v then 0 else |D u i|) else 0) =
      ∑ i, (if i = v then 0 else |D u i|) := sum_sum_ite_col u _
  have e4 : ∑ i, ∑ j, (if j = v then (if i = u then 0 else |D v i|) else 0) =
      ∑ i, (if i = u then 0 else |D v i|) := sum_sum_ite_col v _
  have e5 := sum_sum_ite_pair u v
  have e6 := sum_sum_ite_pair v u
  unfold l1
  calc ∑ i, ∑ j, |D i j|
      ≤ ∑ i, ∑ j,
          ((if i = u then (if j = v then 0 else |D u j|) else 0) +
            (if i = v then (if j = u then 0 else |D v j|) else 0) +
            (if j = u then (if i = v then 0 else |D u i|) else 0) +
            (if j = v then (if i = u then 0 else |D v i|) else 0) +
            (if i = u ∧ j = v then 1 else 0) +
            (if i = v ∧ j = u then 1 else 0)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => key i j
    _ = ∑ j, (if j = v then 0 else |D u j|) + ∑ j, (if j = u then 0 else |D v j|) +
          ∑ i, (if i = v then 0 else |D u i|) + ∑ i, (if i = u then 0 else |D v i|) +
          1 + 1 := by
        simp only [Finset.sum_add_distrib]
        rw [e1, e2, e3, e4, e5, e6]
    _ ≤ 2 + 4 * b := by linarith

/-- Edge sensitivity of the truncated adjacency matrix: one changed pair moves
`Adj(G_B)` by at most `2 + 4 B` in entrywise `ℓ¹` norm. -/
theorem truncAdjMatrix_sens (B : ℕ) {G G' : Graph n} (h : EdgeAdjacent G G') :
    l1 (truncAdjMatrix B G - truncAdjMatrix B G') ≤ 2 + 4 * (B : ℝ) := by
  obtain ⟨e, -, he⟩ := h
  have huv : e.val.1 ≠ e.val.2 := ne_of_lt e.property
  have hadj : ∀ i j, ¬(i = e.val.1 ∧ j = e.val.2) → ¬(j = e.val.1 ∧ i = e.val.2) →
      adj G i j = adj G' i j := fun i j => adj_eq_of_agree he i j
  have hdeg : ∀ i, i ≠ e.val.1 → i ≠ e.val.2 → degree G i = degree G' i :=
    fun i hiu hiv =>
      degree_eq_of_adj_eq fun j => hadj i j (fun hc => hiu hc.1) (fun hc => hiv hc.2)
  refine l1_le_of_cross (u := e.val.1) (v := e.val.2) ?_ ?_ ?_ ?_ ?_
  · intro i j
    rw [Matrix.sub_apply, Matrix.sub_apply, truncAdjMatrix_comm B G i j,
      truncAdjMatrix_comm B G' i j]
  · intro i j hiu hiv hju hjv
    have hT : truncAdj B G i j = truncAdj B G' i j := by
      unfold truncAdj
      rw [hadj i j (fun hc => hiu hc.1) (fun hc => hiv hc.2), hdeg i hiu hiv, hdeg j hju hjv]
    rw [Matrix.sub_apply]
    unfold truncAdjMatrix
    rw [hT, sub_self]
  · simp only [Matrix.sub_apply]
    exact truncAdjMatrix_rowDiff_le B e.val.1 e.val.2
      (fun j hj => hadj _ j (fun hc => hj hc.2) (fun hc => huv hc.2))
      (fun j hjv hju => hdeg j hju hjv)
  · simp only [Matrix.sub_apply]
    exact truncAdjMatrix_rowDiff_le B e.val.2 e.val.1
      (fun j hj => hadj _ j (fun hc => huv hc.1.symm) (fun hc => hj hc.1))
      (fun j hju hjv => hdeg j hju hjv)
  · rw [Matrix.sub_apply, abs_le]
    have a0 := truncAdjMatrix_nonneg B G e.val.1 e.val.2
    have a1 := truncAdjMatrix_le_one B G e.val.1 e.val.2
    have b0 := truncAdjMatrix_nonneg B G' e.val.1 e.val.2
    have b1 := truncAdjMatrix_le_one B G' e.val.1 e.val.2
    constructor <;> linarith

/-- Lemma 8.7 for `Adj(G_B)`. -/
theorem truncAdjMatrix_localBounds (B : ℕ) :
    LocalBounds (fun G : Graph n => truncAdjMatrix B G) (B : ℝ) (2 + 4 * (B : ℝ)) where
  C_nonneg := Nat.cast_nonneg B
  L_nonneg := by positivity
  row G i := truncAdjMatrix_row_le B G i
  col G j := by
    rw [Finset.sum_congr rfl fun i _ => congrArg abs (truncAdjMatrix_comm B G i j)]
    exact truncAdjMatrix_row_le B G j
  sens G G' h := truncAdjMatrix_sens B h

/-! ## The retained degrees -/

/-- The entrywise `ℓ¹` norm of a diagonal matrix. -/
theorem l1_diagonal (f : Fin n → ℝ) : l1 (Matrix.diagonal f) = ∑ i, |f i| := by
  unfold l1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq]
  · intro j _ hji
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hji), abs_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- A retained degree lies between `0` and `B`. -/
theorem retainedDegree_mem (B m : ℕ) :
    0 ≤ (if m ≤ B then (m : ℝ) else 0) ∧ (if m ≤ B then (m : ℝ) else 0) ≤ B := by
  split_ifs with h
  · exact ⟨Nat.cast_nonneg m, by exact_mod_cast h⟩
  · exact ⟨le_rfl, Nat.cast_nonneg B⟩

/-- Every row of `D°_G` has absolute sum at most `B`. -/
theorem retainedDegrees_row_le (B : ℕ) (G : Graph n) (i : Fin n) :
    ∑ j, |retainedDegrees B G i j| ≤ B := by
  unfold retainedDegrees
  rw [Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq, abs_of_nonneg (retainedDegree_mem B (degree G i)).1]
    exact (retainedDegree_mem B (degree G i)).2
  · intro j _ hji
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hji), abs_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- Lemma 8.7 for `D°_G`. -/
theorem retainedDegrees_localBounds (B : ℕ) :
    LocalBounds (fun G : Graph n => retainedDegrees B G) (B : ℝ) (2 * (B : ℝ)) where
  C_nonneg := Nat.cast_nonneg B
  L_nonneg := by positivity
  row G i := retainedDegrees_row_le B G i
  col G j := by
    have hsymm : ∀ i, retainedDegrees B G i j = retainedDegrees B G j i := fun i =>
      (Matrix.isSymm_diagonal _).apply j i
    rw [Finset.sum_congr rfl fun i _ => congrArg abs (hsymm i)]
    exact retainedDegrees_row_le B G j
  sens G G' h := by
    obtain ⟨e, -, he⟩ := h
    have hdeg : ∀ i, i ≠ e.val.1 → i ≠ e.val.2 → degree G i = degree G' i :=
      fun i hiu hiv => degree_eq_of_adj_eq fun j =>
        adj_eq_of_agree he i j (fun hc => hiu hc.1) (fun hc => hiv hc.2)
    unfold retainedDegrees
    rw [Matrix.diagonal_sub, l1_diagonal]
    have key : ∀ i : Fin n,
        |(if degree G i ≤ B then (degree G i : ℝ) else 0) -
            (if degree G' i ≤ B then (degree G' i : ℝ) else 0)| ≤
          (if i = e.val.1 then (B : ℝ) else 0) + (if i = e.val.2 then (B : ℝ) else 0) := by
      intro i
      have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
      have m1 := retainedDegree_mem B (degree G i)
      have m2 := retainedDegree_mem B (degree G' i)
      have hbd : |(if degree G i ≤ B then (degree G i : ℝ) else 0) -
          (if degree G' i ≤ B then (degree G' i : ℝ) else 0)| ≤ B := by
        rw [abs_le]
        constructor <;> linarith [m1.1, m1.2, m2.1, m2.2]
      by_cases hiu : i = e.val.1
      · rw [if_pos hiu]
        have : (0 : ℝ) ≤ (if i = e.val.2 then (B : ℝ) else 0) := by
          split_ifs
          · exact hB
          · exact le_rfl
        linarith
      · rw [if_neg hiu]
        by_cases hiv : i = e.val.2
        · rw [if_pos hiv]
          linarith
        · rw [if_neg hiv, hdeg i hiu hiv, sub_self, abs_zero]
          linarith
    calc ∑ i, |(if degree G i ≤ B then (degree G i : ℝ) else 0) -
            (if degree G' i ≤ B then (degree G' i : ℝ) else 0)|
        ≤ ∑ i : Fin n,
            ((if i = e.val.1 then (B : ℝ) else 0) + (if i = e.val.2 then (B : ℝ) else 0)) :=
          Finset.sum_le_sum fun i _ => key i
      _ = 2 * (B : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
            if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]
          ring

/-! ## The filtered Bethe-Hessian -/

/-- The filtered Bethe-Hessian (8.14) is symmetric. -/
theorem filteredBetheHessian_isSymm (B : ℕ) (t : ℝ) (G : Graph n) :
    (filteredBetheHessian B t G).IsSymm := by
  unfold filteredBetheHessian
  have hA : (truncAdjMatrix B G).IsSymm := truncAdjMatrix_isSymm B G
  have hR : (retainedDegrees B G).IsSymm := Matrix.isSymm_diagonal _
  exact ((hA.smul t).sub Matrix.isSymm_one).sub ((hR.sub Matrix.isSymm_one).smul (t ^ 2))

/-- Lemma 8.7 for `H_G`, by the closure rules. -/
theorem filteredBetheHessian_localBounds (B : ℕ) (t : ℝ) :
    LocalBounds (fun G : Graph n => filteredBetheHessian B t G)
      (|t| * B + 1 + t ^ 2 * (B + 1)) (|t| * (2 + 4 * B) + t ^ 2 * (2 * B)) := by
  have hA := ((truncAdjMatrix_localBounds (n := n) B).smul t).sub LocalBounds.one
  have hR := ((retainedDegrees_localBounds (n := n) B).sub LocalBounds.one).smul (t ^ 2)
  have h := hA.sub hR
  have habs : |t ^ 2| = t ^ 2 := abs_of_nonneg (sq_nonneg t)
  rw [habs] at h
  refine LocalBounds.mono (F := fun G : Graph n => filteredBetheHessian B t G) h ?_ ?_
  · exact le_rfl
  · apply le_of_eq
    ring

end PurePrivacy1694.KSCert
