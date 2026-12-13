import Solutions.KSMainStatement

set_option autoImplicit false

/-!
# Row, column and edge-sensitivity bounds for matrix-valued graph maps

This is the calculus behind Lemma 8.7 of STOC 2027 submission 1694 (printed
p.68): "Every fixed polynomial or product in these matrices and `I` has the
same properties, with possibly different constants."

`LocalBounds F C L` says that the matrix `F G` has absolute row sums and column
sums at most `C` on EVERY graph `G`, and that `F G - F G'` has entrywise
`ℓ¹` norm at most `L` for every pair of edge-adjacent graphs. The class is
closed under sums, scalar multiples, products and powers, with explicit
constants. The product rule is the inequality
`‖U V W‖_{1,1} ≤ ‖U‖_{1→1} ‖V‖_{1,1} ‖W‖_{∞→∞}` of the paper, applied to
`F G * F' G - F G' * F' G' = (F G - F G') * F' G + F G' * (F' G - F' G')`.

Everything here is deterministic and holds on all graphs.
-/

open scoped BigOperators
open PurePrivacy1694.KSMain

namespace PurePrivacy1694.KSCert

variable {n : ℕ}

/-- The entrywise `ℓ¹` norm `‖M‖_{1,1} = ∑_{i,j} |M_{ij}|`. -/
def l1 (M : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, |M i j|

theorem l1_nonneg (M : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ l1 M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem l1_add_le (M N : Matrix (Fin n) (Fin n) ℝ) : l1 (M + N) ≤ l1 M + l1 N := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => by simpa using abs_add_le (M i j) (N i j)

theorem l1_smul (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : l1 (c • M) = |c| * l1 M := by
  unfold l1
  simp [abs_mul, Finset.mul_sum]

theorem l1_neg (M : Matrix (Fin n) (Fin n) ℝ) : l1 (-M) = l1 M := by
  unfold l1
  simp

theorem l1_sub_le (M N : Matrix (Fin n) (Fin n) ℝ) : l1 (M - N) ≤ l1 M + l1 N := by
  have h := l1_add_le M (-N)
  rwa [l1_neg, ← sub_eq_add_neg] at h

theorem l1_sub_comm (M N : Matrix (Fin n) (Fin n) ℝ) : l1 (M - N) = l1 (N - M) := by
  rw [← l1_neg (M - N), neg_sub]

/-- `‖A D‖_{1,1} ≤ ‖A‖_{1→1} ‖D‖_{1,1}`: column sums of the left factor. -/
theorem l1_mul_le_of_col {A D : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}
    (hA : ∀ k, ∑ i, |A i k| ≤ a) : l1 (A * D) ≤ a * l1 D := by
  unfold l1
  calc ∑ i, ∑ j, |(A * D) i j|
      ≤ ∑ i, ∑ j, ∑ k, |A i k| * |D k j| := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [Matrix.mul_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun k _ => abs_mul _ _
    _ = ∑ k, ∑ j, (∑ i, |A i k|) * |D k j| := by
        rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ k, ∑ j, a * |D k j| := by
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_right (hA k) (abs_nonneg _)
    _ = a * ∑ k, ∑ j, |D k j| := by
        simp_rw [Finset.mul_sum]

/-- `‖D B‖_{1,1} ≤ ‖D‖_{1,1} ‖B‖_{∞→∞}`: row sums of the right factor. -/
theorem l1_mul_le_of_row {D B : Matrix (Fin n) (Fin n) ℝ} {b : ℝ}
    (hB : ∀ k, ∑ j, |B k j| ≤ b) : l1 (D * B) ≤ l1 D * b := by
  unfold l1
  calc ∑ i, ∑ j, |(D * B) i j|
      ≤ ∑ i, ∑ j, ∑ k, |D i k| * |B k j| := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [Matrix.mul_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun k _ => abs_mul _ _
    _ = ∑ i, ∑ k, |D i k| * ∑ j, |B k j| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ i, ∑ k, |D i k| * b := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_
        exact mul_le_mul_of_nonneg_left (hB k) (abs_nonneg _)
    _ = (∑ i, ∑ k, |D i k|) * b := by
        simp_rw [Finset.sum_mul]

/-- Row sums of a product: `‖A B‖_{∞→∞} ≤ ‖A‖_{∞→∞} ‖B‖_{∞→∞}`. -/
theorem row_mul_le {A B : Matrix (Fin n) (Fin n) ℝ} {a b : ℝ} (hb : 0 ≤ b)
    (hA : ∀ i, ∑ k, |A i k| ≤ a) (hB : ∀ k, ∑ j, |B k j| ≤ b) (i : Fin n) :
    ∑ j, |(A * B) i j| ≤ a * b := by
  calc ∑ j, |(A * B) i j|
      ≤ ∑ j, ∑ k, |A i k| * |B k j| := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Matrix.mul_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun k _ => abs_mul _ _
    _ = ∑ k, |A i k| * ∑ j, |B k j| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ k, |A i k| * b := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact mul_le_mul_of_nonneg_left (hB k) (abs_nonneg _)
    _ = (∑ k, |A i k|) * b := (Finset.sum_mul _ _ _).symm
    _ ≤ a * b := mul_le_mul_of_nonneg_right (hA i) hb

/-- Column sums of a product: `‖A B‖_{1→1} ≤ ‖A‖_{1→1} ‖B‖_{1→1}`. -/
theorem col_mul_le {A B : Matrix (Fin n) (Fin n) ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hA : ∀ k, ∑ i, |A i k| ≤ a) (hB : ∀ j, ∑ k, |B k j| ≤ b) (j : Fin n) :
    ∑ i, |(A * B) i j| ≤ a * b := by
  calc ∑ i, |(A * B) i j|
      ≤ ∑ i, ∑ k, |A i k| * |B k j| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Matrix.mul_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun k _ => abs_mul _ _
    _ = ∑ k, (∑ i, |A i k|) * |B k j| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ k, a * |B k j| := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact mul_le_mul_of_nonneg_right (hA k) (abs_nonneg _)
    _ = a * ∑ k, |B k j| := (Finset.mul_sum _ _ _).symm
    _ ≤ a * b := mul_le_mul_of_nonneg_left (hB j) ha

/-- Uniform row and column bounds `C` on every graph, and entrywise `ℓ¹`
edge sensitivity `L`. -/
structure LocalBounds (F : Graph n → Matrix (Fin n) (Fin n) ℝ) (C L : ℝ) : Prop where
  C_nonneg : 0 ≤ C
  L_nonneg : 0 ≤ L
  row : ∀ G i, ∑ j, |F G i j| ≤ C
  col : ∀ G j, ∑ i, |F G i j| ≤ C
  sens : ∀ G G', EdgeAdjacent G G' → l1 (F G - F G') ≤ L

namespace LocalBounds

variable {F F' : Graph n → Matrix (Fin n) (Fin n) ℝ} {C C' L L' : ℝ}

/-- The constants may be enlarged. -/
theorem mono (h : LocalBounds F C L) (hC : C ≤ C') (hL : L ≤ L') : LocalBounds F C' L' where
  C_nonneg := h.C_nonneg.trans hC
  L_nonneg := h.L_nonneg.trans hL
  row G i := (h.row G i).trans hC
  col G j := (h.col G j).trans hC
  sens G G' hadj := (h.sens G G' hadj).trans hL

/-- A graph-independent matrix with row and column sums at most `C`. -/
theorem const (M : Matrix (Fin n) (Fin n) ℝ) (hC : 0 ≤ C)
    (hrow : ∀ i, ∑ j, |M i j| ≤ C) (hcol : ∀ j, ∑ i, |M i j| ≤ C) :
    LocalBounds (fun _ : Graph n => M) C 0 where
  C_nonneg := hC
  L_nonneg := le_rfl
  row _ := hrow
  col _ := hcol
  sens _ _ _ := by simp [l1]

/-- The identity matrix. -/
theorem one : LocalBounds (fun _ : Graph n => (1 : Matrix (Fin n) (Fin n) ℝ)) 1 0 := by
  have habs : ∀ i j : Fin n, |(1 : Matrix (Fin n) (Fin n) ℝ) i j| = if i = j then 1 else 0 := by
    intro i j
    rw [Matrix.one_apply]
    split_ifs <;> simp
  refine const 1 zero_le_one (fun i => ?_) (fun j => ?_)
  · rw [Finset.sum_congr rfl fun j _ => habs i j]
    simp
  · rw [Finset.sum_congr rfl fun i _ => habs i j]
    simp

theorem add (h : LocalBounds F C L) (h' : LocalBounds F' C' L') :
    LocalBounds (fun G => F G + F' G) (C + C') (L + L') where
  C_nonneg := add_nonneg h.C_nonneg h'.C_nonneg
  L_nonneg := add_nonneg h.L_nonneg h'.L_nonneg
  row G i := by
    calc ∑ j, |(F G + F' G) i j| ≤ ∑ j, (|F G i j| + |F' G i j|) :=
          Finset.sum_le_sum fun j _ => by simpa using abs_add_le (F G i j) (F' G i j)
      _ = ∑ j, |F G i j| + ∑ j, |F' G i j| := Finset.sum_add_distrib
      _ ≤ C + C' := add_le_add (h.row G i) (h'.row G i)
  col G j := by
    calc ∑ i, |(F G + F' G) i j| ≤ ∑ i, (|F G i j| + |F' G i j|) :=
          Finset.sum_le_sum fun i _ => by simpa using abs_add_le (F G i j) (F' G i j)
      _ = ∑ i, |F G i j| + ∑ i, |F' G i j| := Finset.sum_add_distrib
      _ ≤ C + C' := add_le_add (h.col G j) (h'.col G j)
  sens G G' hadj := by
    have e : F G + F' G - (F G' + F' G') = (F G - F G') + (F' G - F' G') := by abel
    rw [e]
    exact (l1_add_le _ _).trans (add_le_add (h.sens G G' hadj) (h'.sens G G' hadj))

theorem smul (c : ℝ) (h : LocalBounds F C L) :
    LocalBounds (fun G => c • F G) (|c| * C) (|c| * L) where
  C_nonneg := mul_nonneg (abs_nonneg c) h.C_nonneg
  L_nonneg := mul_nonneg (abs_nonneg c) h.L_nonneg
  row G i := by
    have e : ∑ j, |(c • F G) i j| = |c| * ∑ j, |F G i j| := by
      simp [abs_mul, Finset.mul_sum]
    rw [e]
    exact mul_le_mul_of_nonneg_left (h.row G i) (abs_nonneg c)
  col G j := by
    have e : ∑ i, |(c • F G) i j| = |c| * ∑ i, |F G i j| := by
      simp [abs_mul, Finset.mul_sum]
    rw [e]
    exact mul_le_mul_of_nonneg_left (h.col G j) (abs_nonneg c)
  sens G G' hadj := by
    have e : c • F G - c • F G' = c • (F G - F G') := (smul_sub c _ _).symm
    rw [e, l1_smul]
    exact mul_le_mul_of_nonneg_left (h.sens G G' hadj) (abs_nonneg c)

theorem neg (h : LocalBounds F C L) : LocalBounds (fun G => -F G) C L := by
  have h1 := h.smul (-1)
  simpa using h1

theorem sub (h : LocalBounds F C L) (h' : LocalBounds F' C' L') :
    LocalBounds (fun G => F G - F' G) (C + C') (L + L') := by
  have h1 := h.add h'.neg
  simpa [sub_eq_add_neg] using h1

/-- Products: the constants are `C C'` and `L C' + C L'`. -/
theorem mul (h : LocalBounds F C L) (h' : LocalBounds F' C' L') :
    LocalBounds (fun G => F G * F' G) (C * C') (L * C' + C * L') where
  C_nonneg := mul_nonneg h.C_nonneg h'.C_nonneg
  L_nonneg := add_nonneg (mul_nonneg h.L_nonneg h'.C_nonneg) (mul_nonneg h.C_nonneg h'.L_nonneg)
  row G i := row_mul_le h'.C_nonneg (h.row G) (h'.row G) i
  col G j := col_mul_le h.C_nonneg (h.col G) (h'.col G) j
  sens G G' hadj := by
    have e : F G * F' G - F G' * F' G' =
        (F G - F G') * F' G + F G' * (F' G - F' G') := by
      rw [sub_mul, mul_sub]
      abel
    rw [e]
    refine (l1_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (l1_mul_le_of_row (h'.row G)).trans
        (mul_le_mul_of_nonneg_right (h.sens G G' hadj) h'.C_nonneg)
    · exact (l1_mul_le_of_col (h.col G')).trans
        (mul_le_mul_of_nonneg_left (h'.sens G G' hadj) h.C_nonneg)

/-- Powers: the constants are `C ^ k` and `k C ^ (k - 1) L`. -/
theorem pow (h : LocalBounds F C L) (k : ℕ) :
    LocalBounds (fun G => F G ^ k) (C ^ k) (k * C ^ (k - 1) * L) := by
  induction k with
  | zero => simpa using (one : LocalBounds (fun _ : Graph n => (1 : Matrix (Fin n) (Fin n) ℝ)) 1 0)
  | succ k ih =>
    have hm := ih.mul h
    have e : (fun G => F G ^ (k + 1)) = fun G => F G ^ k * F G := by
      funext G
      exact pow_succ (F G) k
    rw [e]
    refine hm.mono (by rw [pow_succ]) ?_
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp
    · have hpow : C ^ (k - 1) * C = C ^ k := by
        rw [← pow_succ, Nat.sub_add_cancel hk]
      have : (k : ℝ) * C ^ (k - 1) * L * C + C ^ k * L = ((k + 1 : ℕ) : ℝ) * C ^ (k + 1 - 1) * L := by
        rw [Nat.add_sub_cancel]
        push_cast
        calc (k : ℝ) * C ^ (k - 1) * L * C + C ^ k * L
            = (k : ℝ) * (C ^ (k - 1) * C) * L + C ^ k * L := by ring
          _ = ((k : ℝ) + 1) * C ^ k * L := by rw [hpow]; ring
      exact this.le

end LocalBounds

end PurePrivacy1694.KSCert
