import Solutions.KSLocalBounds

set_option autoImplicit false

open scoped BigOperators
open PurePrivacy1694.KSMain

namespace PurePrivacy1694.KSCert

variable {n : ℕ}

/-!
# Lemma 8.7 for the nonbacktracking walk matrix

`walkMatrix B ℓ G` counts nonbacktracking walks with `ℓ` steps in the truncated
graph `G_B`. This file derives its row, column and edge-sensitivity bounds from
those of `truncAdjMatrix B G`, which are a hypothesis here.

Source: STOC 2027 submission 1694, Lemma 8.7 (printed p.68).

Write `A = truncAdjMatrix B G`. For a path `w : Fin (ℓ + 1) → Fin n` let
`pathProd A w = ∏ s, A (w s) (w (s + 1))`. Since `A` has entries `0` and `1`,

`walkMatrix B ℓ G i j = ∑ w, [w 0 = i, w ℓ = j, w does not backtrack] pathProd A w`.

The no-backtracking indicator does not depend on the graph and is at most one.
Dropping it leaves weighted path sums. These are bounded by induction on the
number of steps, splitting off the last vertex of the path. The sensitivity
bound telescopes `pathProd A w - pathProd A' w` over the steps.

The bounds for `Adj(G_B)` enter as the hypothesis `hA`. They are proved in
`Solutions/KSTruncationBounds.lean`, which this file does not import. The three
facts about `adj`, `truncAdj` and `truncAdjMatrix` that are needed here are
therefore proved again as private lemmas.

Everything here is deterministic and holds for every `n` and every `ℓ`,
including `n = 0` and `ℓ = 0`.
-/

/-! ## Path products and sums over paths -/

/-- The product of the entries of `M` along the steps of the path `w`. -/
def pathProd (M : Matrix (Fin n) (Fin n) ℝ) {ℓ : ℕ} (w : Fin (ℓ + 1) → Fin n) : ℝ :=
  ∏ s : Fin ℓ, M (w s.castSucc) (w s.succ)

/-- A path product of a matrix with nonnegative entries is nonnegative. -/
theorem pathProd_nonneg {M : Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i j, 0 ≤ M i j) {ℓ : ℕ}
    (w : Fin (ℓ + 1) → Fin n) : 0 ≤ pathProd M w :=
  Finset.prod_nonneg fun _ _ => hM _ _

/-- A path with no steps has path product one. -/
theorem pathProd_zero (M : Matrix (Fin n) (Fin n) ℝ) (w : Fin (0 + 1) → Fin n) :
    pathProd M w = 1 := by
  simp [pathProd]

/-- Appending a vertex multiplies the path product by the entry of the new step. -/
theorem pathProd_snoc (M : Matrix (Fin n) (Fin n) ℝ) {ℓ : ℕ} (w : Fin (ℓ + 1) → Fin n)
    (v : Fin n) :
    pathProd M (Fin.snoc w v : Fin (ℓ + 2) → Fin n) = pathProd M w * M (w (Fin.last ℓ)) v := by
  unfold pathProd
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun s _ => ?_
    rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
  · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

/-- Appending a vertex does not change the first vertex of a path. -/
private theorem snoc_apply_zero {ℓ : ℕ} (w : Fin (ℓ + 1) → Fin n) (v : Fin n) :
    (Fin.snoc w v : Fin (ℓ + 2) → Fin n) 0 = w 0 := by
  have h : (0 : Fin (ℓ + 2)) = Fin.castSucc (0 : Fin (ℓ + 1)) := rfl
  rw [h, Fin.snoc_castSucc]

/-- A sum over paths with `ℓ + 1` steps splits into a sum over paths with `ℓ` steps and a
sum over the last vertex. -/
private theorem sum_path_snoc {ℓ : ℕ} (F : (Fin (ℓ + 2) → Fin n) → ℝ) :
    ∑ w, F w = ∑ w : Fin (ℓ + 1) → Fin n, ∑ v : Fin n, F (Fin.snoc w v) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (ℓ + 2) => Fin n)).sum_comp F, Fintype.sum_prod_type_right]
  rfl

/-- A sum over paths with no steps is a sum over their single vertex. -/
private theorem sum_path_zero (F : Fin n → ℝ) : ∑ w : Fin (0 + 1) → Fin n, F (w 0) = ∑ u, F u :=
  Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n)) _ _ fun _ => rfl

/-- Path sums weighted at the first vertex grow by at most the row-sum bound per step. -/
theorem sum_pathProd_start_le {A : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hA0 : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j ≤ c) {f : Fin n → ℝ}
    (hf : ∀ i, 0 ≤ f i) (ℓ : ℕ) :
    ∑ w : Fin (ℓ + 1) → Fin n, f (w 0) * pathProd A w ≤ c ^ ℓ * ∑ u, f u := by
  induction ℓ with
  | zero =>
    have e : ∀ w : Fin (0 + 1) → Fin n, f (w 0) * pathProd A w = f (w 0) := by
      intro w
      rw [pathProd_zero, mul_one]
    rw [Finset.sum_congr rfl fun w _ => e w, pow_zero, one_mul]
    exact (sum_path_zero f).le
  | succ ℓ ih =>
    rw [sum_path_snoc]
    calc ∑ w : Fin (ℓ + 1) → Fin n, ∑ v, f ((Fin.snoc w v : Fin (ℓ + 2) → Fin n) 0) *
            pathProd A (Fin.snoc w v : Fin (ℓ + 2) → Fin n)
        = ∑ w : Fin (ℓ + 1) → Fin n, f (w 0) * pathProd A w * ∑ v, A (w (Fin.last ℓ)) v := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [pathProd_snoc, snoc_apply_zero, mul_assoc]
      _ ≤ ∑ w : Fin (ℓ + 1) → Fin n, f (w 0) * pathProd A w * c := by
          refine Finset.sum_le_sum fun w _ => ?_
          exact mul_le_mul_of_nonneg_left (hrow _) (mul_nonneg (hf _) (pathProd_nonneg hA0 w))
      _ = c * ∑ w : Fin (ℓ + 1) → Fin n, f (w 0) * pathProd A w := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ => mul_comm _ _
      _ ≤ c * (c ^ ℓ * ∑ u, f u) := mul_le_mul_of_nonneg_left ih hc
      _ = c ^ (ℓ + 1) * ∑ u, f u := by
          rw [pow_succ]
          ring

/-- Path sums weighted at the last vertex grow by at most the column-sum bound per step. -/
theorem sum_pathProd_end_le {A : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hA0 : ∀ i j, 0 ≤ A i j) (hcol : ∀ j, ∑ i, A i j ≤ c) (ℓ : ℕ) :
    ∀ g : Fin n → ℝ, (∀ i, 0 ≤ g i) →
      ∑ w : Fin (ℓ + 1) → Fin n, pathProd A w * g (w (Fin.last ℓ)) ≤ c ^ ℓ * ∑ u, g u := by
  induction ℓ with
  | zero =>
    intro g _
    have e : ∀ w : Fin (0 + 1) → Fin n, pathProd A w * g (w (Fin.last 0)) = g (w 0) := by
      intro w
      rw [pathProd_zero, one_mul]
      rfl
    rw [Finset.sum_congr rfl fun w _ => e w, pow_zero, one_mul]
    exact (sum_path_zero g).le
  | succ ℓ ih =>
    intro g hg
    rw [sum_path_snoc]
    have hg' : ∀ u, 0 ≤ ∑ v, A u v * g v := fun u =>
      Finset.sum_nonneg fun v _ => mul_nonneg (hA0 u v) (hg v)
    calc ∑ w : Fin (ℓ + 1) → Fin n, ∑ v, pathProd A (Fin.snoc w v : Fin (ℓ + 2) → Fin n) *
            g ((Fin.snoc w v : Fin (ℓ + 2) → Fin n) (Fin.last (ℓ + 1)))
        = ∑ w : Fin (ℓ + 1) → Fin n, pathProd A w * ∑ v, A (w (Fin.last ℓ)) v * g v := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [pathProd_snoc, Fin.snoc_last, mul_assoc]
      _ ≤ c ^ ℓ * ∑ u, ∑ v, A u v * g v := ih _ hg'
      _ = c ^ ℓ * ∑ v, (∑ u, A u v) * g v := by
          rw [Finset.sum_comm]
          simp_rw [Finset.sum_mul]
      _ ≤ c ^ ℓ * ∑ v, c * g v := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc ℓ)
          exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hcol v) (hg v)
      _ = c ^ (ℓ + 1) * ∑ u, g u := by
          rw [← Finset.mul_sum, pow_succ]
          ring

/-- Telescoping over the steps, the path products of two nonnegative matrices differ, summed
over all paths with `ℓ` steps, by at most `ℓ c ^ (ℓ - 1)` times the `ℓ¹` distance of the
matrices. -/
theorem sum_abs_pathProd_sub_le {A A' : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hA0 : ∀ i j, 0 ≤ A i j) (hA'0 : ∀ i j, 0 ≤ A' i j)
    (hrow : ∀ i, ∑ j, A i j ≤ c) (hcol : ∀ j, ∑ i, A' i j ≤ c) (ℓ : ℕ) :
    ∑ w : Fin (ℓ + 1) → Fin n, |pathProd A w - pathProd A' w| ≤
      ℓ * c ^ (ℓ - 1) * l1 (A - A') := by
  induction ℓ with
  | zero => simp [pathProd_zero]
  | succ ℓ ih =>
    rw [sum_path_snoc]
    calc ∑ w : Fin (ℓ + 1) → Fin n, ∑ v, |pathProd A (Fin.snoc w v : Fin (ℓ + 2) → Fin n) -
            pathProd A' (Fin.snoc w v : Fin (ℓ + 2) → Fin n)|
        ≤ ∑ w : Fin (ℓ + 1) → Fin n,
            (|pathProd A w - pathProd A' w| * ∑ v, A (w (Fin.last ℓ)) v +
              pathProd A' w * ∑ v, |(A - A') (w (Fin.last ℓ)) v|) := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun v _ => ?_
          rw [pathProd_snoc, pathProd_snoc, Matrix.sub_apply]
          have e : pathProd A w * A (w (Fin.last ℓ)) v - pathProd A' w * A' (w (Fin.last ℓ)) v =
              (pathProd A w - pathProd A' w) * A (w (Fin.last ℓ)) v +
                pathProd A' w * (A (w (Fin.last ℓ)) v - A' (w (Fin.last ℓ)) v) := by
            ring
          rw [e]
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (hA0 _ _), abs_of_nonneg (pathProd_nonneg hA'0 w)]
      _ = ∑ w : Fin (ℓ + 1) → Fin n, |pathProd A w - pathProd A' w| * ∑ v, A (w (Fin.last ℓ)) v +
            ∑ w : Fin (ℓ + 1) → Fin n, pathProd A' w * ∑ v, |(A - A') (w (Fin.last ℓ)) v| :=
          Finset.sum_add_distrib
      _ ≤ (∑ w : Fin (ℓ + 1) → Fin n, |pathProd A w - pathProd A' w|) * c +
            c ^ ℓ * l1 (A - A') := by
          refine add_le_add ?_ ?_
          · rw [Finset.sum_mul]
            exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hrow _) (abs_nonneg _)
          · exact sum_pathProd_end_le hc hA'0 hcol ℓ (fun u => ∑ v, |(A - A') u v|)
              fun u => Finset.sum_nonneg fun v _ => abs_nonneg _
      _ ≤ ℓ * c ^ (ℓ - 1) * l1 (A - A') * c + c ^ ℓ * l1 (A - A') :=
          add_le_add (mul_le_mul_of_nonneg_right ih hc) le_rfl
      _ = ((ℓ + 1 : ℕ) : ℝ) * c ^ (ℓ + 1 - 1) * l1 (A - A') := by
          rw [Nat.add_sub_cancel]
          push_cast
          rcases Nat.eq_zero_or_pos ℓ with hℓ | hℓ
          · subst hℓ
            simp
          · have hpow : c ^ (ℓ - 1) * c = c ^ ℓ := by
              rw [← pow_succ, Nat.sub_add_cancel hℓ]
            calc (ℓ : ℝ) * c ^ (ℓ - 1) * l1 (A - A') * c + c ^ ℓ * l1 (A - A')
                = (ℓ : ℝ) * (c ^ (ℓ - 1) * c) * l1 (A - A') + c ^ ℓ * l1 (A - A') := by ring
              _ = ((ℓ : ℝ) + 1) * c ^ ℓ * l1 (A - A') := by
                  rw [hpow]
                  ring

/-! ## Sums over the endpoints of a path -/

/-- Summing over the last vertex removes the constraint on the last vertex. -/
private theorem sum_ite_endpoints_last {ℓ : ℕ} (F : (Fin (ℓ + 1) → Fin n) → ℝ) (i : Fin n) :
    ∑ j, ∑ w : Fin (ℓ + 1) → Fin n, (if w 0 = i ∧ w (Fin.last ℓ) = j then F w else 0) =
      ∑ w : Fin (ℓ + 1) → Fin n, (if w 0 = i then 1 else 0) * F w := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : w 0 = i <;> simp [h]

/-- Summing over the first vertex removes the constraint on the first vertex. -/
private theorem sum_ite_endpoints_first {ℓ : ℕ} (F : (Fin (ℓ + 1) → Fin n) → ℝ) (j : Fin n) :
    ∑ i, ∑ w : Fin (ℓ + 1) → Fin n, (if w 0 = i ∧ w (Fin.last ℓ) = j then F w else 0) =
      ∑ w : Fin (ℓ + 1) → Fin n, F w * (if w (Fin.last ℓ) = j then 1 else 0) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h : w (Fin.last ℓ) = j <;> simp [h]

/-- Summing over both endpoints gives the sum over all paths. -/
private theorem sum_ite_endpoints {ℓ : ℕ} (F : (Fin (ℓ + 1) → Fin n) → ℝ) :
    ∑ i, ∑ j, ∑ w : Fin (ℓ + 1) → Fin n, (if w 0 = i ∧ w (Fin.last ℓ) = j then F w else 0) =
      ∑ w : Fin (ℓ + 1) → Fin n, F w := by
  rw [Finset.sum_congr rfl fun i _ => sum_ite_endpoints_last F i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp

/-! ## The walk matrix as a sum of path products -/

/-- The entries of `Adj(G_B)` are nonnegative. -/
private theorem truncAdjMatrix_nonneg (B : ℕ) (G : Graph n) (i j : Fin n) :
    0 ≤ truncAdjMatrix B G i j := by
  unfold truncAdjMatrix
  split_ifs <;> norm_num

/-- The entries of the walk matrix are nonnegative. -/
theorem walkMatrix_nonneg (B ℓ : ℕ) (G : Graph n) (i j : Fin n) : 0 ≤ walkMatrix B ℓ G i j :=
  Nat.cast_nonneg _

/-- The path product of `Adj(G_B)` is the indicator that every step is an edge of `G_B`. -/
theorem pathProd_truncAdjMatrix (B : ℕ) (G : Graph n) {ℓ : ℕ} (w : Fin (ℓ + 1) → Fin n) :
    pathProd (truncAdjMatrix B G) w =
      if ∀ a b : Fin (ℓ + 1), a.val + 1 = b.val → truncAdj B G (w a) (w b) = true
      then 1 else 0 := by
  have hiff : (∀ a b : Fin (ℓ + 1), a.val + 1 = b.val → truncAdj B G (w a) (w b) = true) ↔
      ∀ s : Fin ℓ, truncAdj B G (w s.castSucc) (w s.succ) = true := by
    constructor
    · intro h s
      exact h _ _ (by simp)
    · intro h a b hab
      have ha : a.val < ℓ := by
        have := b.isLt
        omega
      have h1 := h ⟨a.val, ha⟩
      have ea : (⟨a.val, ha⟩ : Fin ℓ).castSucc = a := Fin.ext rfl
      have eb : (⟨a.val, ha⟩ : Fin ℓ).succ = b := Fin.ext (by simp [hab])
      rwa [ea, eb] at h1
  unfold pathProd truncAdjMatrix
  rw [Fintype.prod_boole]
  by_cases h : ∀ s : Fin ℓ, truncAdj B G (w s.castSucc) (w s.succ) = true
  · rw [if_pos h, if_pos (hiff.mpr h)]
  · rw [if_neg h, if_neg fun h' => h (hiff.mp h')]

/-- The walk count is the sum of the path products of `Adj(G_B)` over the nonbacktracking
paths with the given endpoints. -/
theorem walkMatrix_eq_sum (B ℓ : ℕ) (G : Graph n) (i j : Fin n) :
    walkMatrix B ℓ G i j = ∑ w : Fin (ℓ + 1) → Fin n,
      if w 0 = i ∧ w (Fin.last ℓ) = j ∧
          ∀ a c : Fin (ℓ + 1), a.val + 2 = c.val → w a ≠ w c
      then pathProd (truncAdjMatrix B G) w else 0 := by
  unfold walkMatrix nbWalks
  rw [Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [pathProd_truncAdjMatrix]
  by_cases hadj : ∀ a b : Fin (ℓ + 1), a.val + 1 = b.val → truncAdj B G (w a) (w b) = true
  · rw [if_pos hadj]
    refine if_congr ?_ rfl rfl
    exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2.1, hadj, h.2.2⟩⟩
  · rw [if_neg hadj, ite_self]
    exact if_neg fun h => hadj h.2.2.1

/-- Dropping the no-backtracking condition bounds the walk count by a path sum. -/
theorem walkMatrix_le_sum (B ℓ : ℕ) (G : Graph n) (i j : Fin n) :
    walkMatrix B ℓ G i j ≤ ∑ w : Fin (ℓ + 1) → Fin n,
      if w 0 = i ∧ w (Fin.last ℓ) = j then pathProd (truncAdjMatrix B G) w else 0 := by
  rw [walkMatrix_eq_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  have hP := pathProd_nonneg (truncAdjMatrix_nonneg B G) w
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd ⟨h1.1, h1.2.1⟩ h2
  · exact hP
  · exact le_rfl

/-- The walk counts of two graphs differ by at most the sum of the differences of the path
products over the paths with the given endpoints. -/
theorem abs_walkMatrix_sub_le (B ℓ : ℕ) (G G' : Graph n) (i j : Fin n) :
    |walkMatrix B ℓ G i j - walkMatrix B ℓ G' i j| ≤ ∑ w : Fin (ℓ + 1) → Fin n,
      if w 0 = i ∧ w (Fin.last ℓ) = j
      then |pathProd (truncAdjMatrix B G) w - pathProd (truncAdjMatrix B G') w| else 0 := by
  rw [walkMatrix_eq_sum, walkMatrix_eq_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd ⟨h1.1, h1.2.1⟩ h2
  · rw [sub_zero, abs_zero]
    exact abs_nonneg _
  · rw [sub_zero, abs_zero]

/-! ## Lemma 8.7 for the walk matrix -/

/-- Lemma 8.7 for the walk matrix `W_G`, from the bounds for `Adj(G_B)`. -/
theorem walkMatrix_localBounds (B ℓ : ℕ) {L : ℝ}
    (hA : LocalBounds (fun G : Graph n => truncAdjMatrix B G) (B : ℝ) L) :
    LocalBounds (fun G : Graph n => walkMatrix B ℓ G)
      ((B : ℝ) ^ ℓ) (ℓ * (B : ℝ) ^ (ℓ - 1) * L) := by
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hrow : ∀ (G : Graph n) i, ∑ j, truncAdjMatrix B G i j ≤ (B : ℝ) := by
    intro G i
    have h := hA.row G i
    simp only [abs_of_nonneg (truncAdjMatrix_nonneg B G _ _)] at h
    exact h
  have hcol : ∀ (G : Graph n) j, ∑ i, truncAdjMatrix B G i j ≤ (B : ℝ) := by
    intro G j
    have h := hA.col G j
    simp only [abs_of_nonneg (truncAdjMatrix_nonneg B G _ _)] at h
    exact h
  refine ⟨pow_nonneg hB ℓ, ?_, ?_, ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg ℓ) (pow_nonneg hB _)) hA.L_nonneg
  · intro G i
    calc ∑ j, |walkMatrix B ℓ G i j|
        = ∑ j, walkMatrix B ℓ G i j :=
          Finset.sum_congr rfl fun j _ => abs_of_nonneg (walkMatrix_nonneg B ℓ G i j)
      _ ≤ ∑ j, ∑ w : Fin (ℓ + 1) → Fin n,
            (if w 0 = i ∧ w (Fin.last ℓ) = j then pathProd (truncAdjMatrix B G) w else 0) :=
          Finset.sum_le_sum fun j _ => walkMatrix_le_sum B ℓ G i j
      _ = ∑ w : Fin (ℓ + 1) → Fin n,
            (if w 0 = i then 1 else 0) * pathProd (truncAdjMatrix B G) w :=
          sum_ite_endpoints_last _ i
      _ ≤ (B : ℝ) ^ ℓ * ∑ u : Fin n, (if u = i then (1 : ℝ) else 0) :=
          sum_pathProd_start_le hB (truncAdjMatrix_nonneg B G) (hrow G)
            (f := fun u => if u = i then (1 : ℝ) else 0)
            (fun u => by split_ifs <;> norm_num) ℓ
      _ = (B : ℝ) ^ ℓ := by simp
  · intro G j
    calc ∑ i, |walkMatrix B ℓ G i j|
        = ∑ i, walkMatrix B ℓ G i j :=
          Finset.sum_congr rfl fun i _ => abs_of_nonneg (walkMatrix_nonneg B ℓ G i j)
      _ ≤ ∑ i, ∑ w : Fin (ℓ + 1) → Fin n,
            (if w 0 = i ∧ w (Fin.last ℓ) = j then pathProd (truncAdjMatrix B G) w else 0) :=
          Finset.sum_le_sum fun i _ => walkMatrix_le_sum B ℓ G i j
      _ = ∑ w : Fin (ℓ + 1) → Fin n,
            pathProd (truncAdjMatrix B G) w * (if w (Fin.last ℓ) = j then 1 else 0) :=
          sum_ite_endpoints_first _ j
      _ ≤ (B : ℝ) ^ ℓ * ∑ u : Fin n, (if u = j then (1 : ℝ) else 0) :=
          sum_pathProd_end_le hB (truncAdjMatrix_nonneg B G) (hcol G) ℓ
            (fun u => if u = j then (1 : ℝ) else 0) (fun u => by split_ifs <;> norm_num)
      _ = (B : ℝ) ^ ℓ := by simp
  · intro G G' hadj
    have hℓ : (0 : ℝ) ≤ ℓ * (B : ℝ) ^ (ℓ - 1) :=
      mul_nonneg (Nat.cast_nonneg ℓ) (pow_nonneg hB _)
    calc l1 (walkMatrix B ℓ G - walkMatrix B ℓ G')
        = ∑ i, ∑ j, |walkMatrix B ℓ G i j - walkMatrix B ℓ G' i j| := rfl
      _ ≤ ∑ i, ∑ j, ∑ w : Fin (ℓ + 1) → Fin n,
            (if w 0 = i ∧ w (Fin.last ℓ) = j
              then |pathProd (truncAdjMatrix B G) w - pathProd (truncAdjMatrix B G') w|
              else 0) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            abs_walkMatrix_sub_le B ℓ G G' i j
      _ = ∑ w : Fin (ℓ + 1) → Fin n,
            |pathProd (truncAdjMatrix B G) w - pathProd (truncAdjMatrix B G') w| :=
          sum_ite_endpoints _
      _ ≤ ℓ * (B : ℝ) ^ (ℓ - 1) * l1 (truncAdjMatrix B G - truncAdjMatrix B G') :=
          sum_abs_pathProd_sub_le hB (truncAdjMatrix_nonneg B G) (truncAdjMatrix_nonneg B G')
            (hrow G) (hcol G') ℓ
      _ ≤ ℓ * (B : ℝ) ^ (ℓ - 1) * L :=
          mul_le_mul_of_nonneg_left (hA.sens G G' hadj) hℓ

/-! ## Symmetry of the walk matrix -/

/-- Adjacency in `G` is symmetric. -/
private theorem adj_comm (G : Graph n) (i j : Fin n) : adj G i j = adj G j i := by
  unfold adj
  rcases lt_trichotomy i j with h | h | h
  · rw [dif_pos h, dif_neg (not_lt_of_gt h), dif_pos h]
  · subst h
    rfl
  · rw [dif_neg (not_lt_of_gt h), dif_pos h, dif_pos h]

/-- Adjacency in the truncated graph `G_B` is symmetric. -/
private theorem truncAdj_comm (B : ℕ) (G : Graph n) (i j : Fin n) :
    truncAdj B G i j = truncAdj B G j i := by
  unfold truncAdj
  rw [adj_comm G i j, Bool.and_assoc, Bool.and_assoc,
    Bool.and_comm (decide (degree G i ≤ B))]

/-- Reversing a walk from `i` to `j` gives a walk from `j` to `i`, so there are at most as
many walks from `i` to `j` as from `j` to `i`. -/
theorem nbWalks_le_swap (B ℓ : ℕ) (G : Graph n) (i j : Fin n) :
    nbWalks B ℓ G i j ≤ nbWalks B ℓ G j i := by
  unfold nbWalks
  refine Finset.card_le_card_of_injOn (fun w => w ∘ Fin.rev) ?_ ?_
  · intro w hw
    rw [Finset.mem_coe, Finset.mem_filter] at hw ⊢
    obtain ⟨-, h0, hlast, hadj, hnb⟩ := hw
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
    · change w (Fin.rev 0) = j
      rw [Fin.rev_zero]
      exact hlast
    · change w (Fin.rev (Fin.last ℓ)) = i
      rw [Fin.rev_last]
      exact h0
    · intro a b hab
      change truncAdj B G (w (Fin.rev a)) (w (Fin.rev b)) = true
      rw [truncAdj_comm]
      refine hadj _ _ ?_
      rw [Fin.val_rev, Fin.val_rev]
      have := b.isLt
      omega
    · intro a c hac
      change w (Fin.rev a) ≠ w (Fin.rev c)
      refine (hnb _ _ ?_).symm
      rw [Fin.val_rev, Fin.val_rev]
      have := c.isLt
      omega
  · intro w _ w' _ h
    exact Fin.rev_surjective.injective_comp_right h

/-- There are as many nonbacktracking walks from `i` to `j` as from `j` to `i`. -/
theorem nbWalks_comm (B ℓ : ℕ) (G : Graph n) (i j : Fin n) :
    nbWalks B ℓ G i j = nbWalks B ℓ G j i :=
  le_antisymm (nbWalks_le_swap B ℓ G i j) (nbWalks_le_swap B ℓ G j i)

/-- Reversing a walk shows that the walk matrix is symmetric. -/
theorem walkMatrix_isSymm (B ℓ : ℕ) (G : Graph n) : (walkMatrix B ℓ G).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  unfold walkMatrix
  rw [nbWalks_comm]

end PurePrivacy1694.KSCert
