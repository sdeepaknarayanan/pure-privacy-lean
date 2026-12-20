module

public import MaxCut.TM.PadSolve
public import CslibFrontier.Foundations.Data.Rat.Basic
public import CslibFrontier.Foundations.Data.Nat.BinarySize

@[expose] public section

/-!
# Sums of rationals in polynomial time

`ht x = |num x| + den x`. Then `ht (a + b) ≤ ht a · ht b` (`ht_add_le`), so the numerator and the
denominator of a sum are at most the product of the `ht` of the summands, and the encoded length
of every partial sum is linear in the total encoded length of the summands (`length_sum_take_le`).
`ratSum_polyTime`: `List.sum` on rationals is computable in polynomial time.
-/

set_option autoImplicit false

open Turing.MultiTapeTM

namespace MaxCut.TM

/-- `|num x| + den x`. -/
def ht (x : ℚ) : ℕ := x.num.natAbs + x.den

theorem one_le_ht (x : ℚ) : 1 ≤ ht x := by unfold ht; have := x.den_pos; omega

theorem ht_add_le (a b : ℚ) : ht (a + b) ≤ ht a * ht b := by
  unfold ht
  have h1 := Rat.natAbs_num_add_le a b
  have h2 := Rat.den_add_le a b
  have e : (a.num.natAbs + a.den) * (b.num.natAbs + b.den) = a.num.natAbs * b.num.natAbs +
      (a.num.natAbs * b.den + b.num.natAbs * a.den) + a.den * b.den := by ring
  rw [e]
  have := Nat.zero_le (a.num.natAbs * b.num.natAbs)
  omega

theorem ht_sum_le (l : List ℚ) : ht l.sum ≤ (l.map ht).prod := by
  induction l with
  | nil => simp [ht]
  | cons x l ih =>
    rw [List.sum_cons, List.map_cons, List.prod_cons]
    refine (ht_add_le x l.sum).trans ?_
    exact Nat.mul_le_mul_left _ ih

theorem prod_map_ht_take_le (l : List ℚ) (i : ℕ) :
    ((l.take i).map ht).prod ≤ (l.map ht).prod := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih =>
    cases i with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons]
      have h1 := one_le_ht x
      have h2 : 1 ≤ (l.map ht).prod := List.one_le_prod_of_one_le fun y hy ↦ by
        obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy; exact one_le_ht z
      nlinarith
    | succ i =>
      simp only [List.take_succ_cons, List.map_cons, List.prod_cons]
      exact Nat.mul_le_mul_left _ (ih i)

theorem size_prod_le (l : List ℕ) : l.prod.size ≤ (l.map Nat.size).sum + 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.prod_cons, List.map_cons, List.sum_cons]
    have := Nat.size_mul_le x l.prod
    omega

theorem length_encRat_le_ht (x : ℚ) : (encRat x).length ≤ 3 * (ht x).size + 3 := by
  rw [length_encRat]
  have h1 : x.num.natAbs.size ≤ (ht x).size := Nat.size_le_size (by unfold ht; omega)
  have h2 : x.den.size ≤ (ht x).size := Nat.size_le_size (by unfold ht; omega)
  omega

theorem size_ht_le (x : ℚ) : (ht x).size ≤ (encRat x).length := by
  rw [length_encRat]
  unfold ht
  have := Nat.size_add_le x.num.natAbs x.den
  omega

theorem length_sum_take_le (l : List ℚ) (i : ℕ) :
    (encRat (l.take i).sum).length ≤ 3 * ((l.map fun x ↦ (encRat x).length).sum + 1) + 3 := by
  refine (length_encRat_le_ht _).trans ?_
  have h1 : (ht (l.take i).sum).size ≤ ((l.map ht).prod).size :=
    Nat.size_le_size ((ht_sum_le _).trans (prod_map_ht_take_le l i))
  have h2 := size_prod_le (l.map ht)
  have h3 : ((l.map ht).map Nat.size).sum ≤ (l.map fun x ↦ (encRat x).length).sum := by
    rw [List.map_map]
    exact List.sum_le_sum fun x _ ↦ size_ht_le x
  omega

theorem sum_length_le_encList (l : List ℚ) :
    (l.map fun x ↦ (encRat x).length).sum ≤ (encList encRat l).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, encList_cons, List.length_append, length_frame]
    omega

/-- **Sums of rationals are computable in polynomial time.** -/
theorem ratSum_polyTime : ComputableInPolyTime (fun l : List ℚ ↦ l.sum) (encList encRat) encRat := by
  have h : ComputableInPolyTime (fun l : List ℚ ↦ l.foldl (fun s x ↦ s + x) 0) (encList encRat)
      encRat := by
    refine ComputableInPolyTime.foldl' (encA := encRat) (encL := encList encRat)
      (B := fun l ↦ 3 * ((encList encRat l).length + 1) + 3) ComputableInPolyTime.id'
      (ComputableInPolyTime.const 0) ComputableInPolyTime.rat_add ?_ ?_
    · exact PolyBounded.of_forall_le 7 1 fun l ↦ by simp only [pow_one]; omega
    · intro l i _
      have e : (l.take i).foldl (fun s x ↦ s + x) 0 = (l.take i).sum := by
        rw [List.sum_eq_foldl]
      rw [e]
      exact (length_sum_take_le l i).trans (by have := sum_length_le_encList l; omega)
  have e : (fun l : List ℚ ↦ l.sum) = fun l ↦ l.foldl (fun s x ↦ s + x) 0 := by
    funext l; rw [List.sum_eq_foldl]
  rw [e]; exact h

/-- Sums of computed rational lists. -/
theorem ratSum_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → List ℚ}
    (hf : ComputableInPolyTime f input (encList encRat)) :
    ComputableInPolyTime (fun a ↦ (f a).sum) input encRat :=
  ratSum_polyTime.comp hf

end MaxCut.TM
