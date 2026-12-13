module

public import MaxCut.GraphMatrix
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Cut values through the adjacency matrix

* `sum_adjM_eq`: for symmetric `f`, `∑ᵢⱼ Aᵢⱼ f(i, j) = 2 ∑_{e ∈ E(G)} f(e)`.
* `cutSize_eq`: for `yᵢ = ±1` (the sign of `xᵢ`), the cut value is
  `c_G(x) = m/2 - (1/4) ∑ᵢⱼ Aᵢⱼ yᵢ yⱼ`.
-/

@[expose] public section

open Matrix

namespace MaxCut

open Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

theorem sum_adjM_eq_sum_darts (f : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, adjM G i j * f i j = ∑ d : G.Dart, f d.fst d.snd := by
  simp only [adjM, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_product' (f := fun i j ↦ if G.Adj i j then f i j else 0),
    ← Finset.sum_filter]
  refine Finset.sum_bij' (fun p hp ↦ ⟨p, (Finset.mem_filter.1 hp).2⟩)
    (fun d _ ↦ d.toProd) (fun _ _ ↦ Finset.mem_univ _) (fun d _ ↦ ?_) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  simp [Finset.mem_filter, d.adj]

/-- For symmetric `f`, `∑ᵢⱼ Aᵢⱼ f(i, j) = 2 ∑_{e ∈ E(G)} f(e)`. -/
theorem sum_adjM_eq (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, adjM G i j * f i j = 2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hf⟩ e := by
  rw [sum_adjM_eq_sum_darts]
  have hd : ∀ d : G.Dart, f d.fst d.snd = Sym2.lift ⟨f, hf⟩ d.edge := fun d ↦ by
    rw [show d.edge = s(d.fst, d.snd) from rfl, Sym2.lift_mk]
  simp only [hd]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart ↦ d.edge) (t := G.edgeFinset)
    (fun d _ ↦ SimpleGraph.mem_edgeFinset.2 d.edge_mem)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [Finset.sum_congr rfl (g := fun _ ↦ Sym2.lift ⟨f, hf⟩ e) (fun d hd ↦ by
    rw [(Finset.mem_filter.1 hd).2]), Finset.sum_const, nsmul_eq_mul]
  rw [G.dart_edge_fiber_card e (SimpleGraph.mem_edgeFinset.1 he)]
  norm_num

/-- The sign `±1` of a side. -/
def side (c : Bool) : ℝ := if c then 1 else -1

theorem side_sq (c : Bool) : side c ^ 2 = 1 := by cases c <;> norm_num [side]

theorem sum_adjM_one : ∑ i, ∑ j, adjM G i j * 1 = 2 * numEdges G := by
  simp only [mul_one, sum_row_adjM, sum_degree]

/-- `c_G(x) = m/2 - (1/4) ∑ᵢⱼ Aᵢⱼ yᵢ yⱼ` for `yᵢ = side (xᵢ)`. -/
theorem cutSize_eq (x : Fin n → Bool) :
    (cutSize G x : ℝ) = numEdges G / 2 -
      (∑ i, ∑ j, adjM G i j * (side (x i) * side (x j))) / 4 := by
  have hf : ∀ i j, (1 - side (x i) * side (x j)) / 2 = (1 - side (x j) * side (x i)) / 2 :=
    fun i j ↦ by ring
  have key := sum_adjM_eq G _ hf
  have hcut : (cutSize G x : ℝ) =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j ↦ (1 - side (x i) * side (x j)) / 2, hf⟩ e := by
    rw [cutSize, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | h u v =>
      have huv : u ≠ v := (SimpleGraph.mem_edgeFinset.1 he).ne
      simp only [Sym2.lift_mk]
      by_cases hx : x u = x v
      · have : ¬ ∀ a ∈ s(u, v), ∀ b ∈ s(u, v), a ≠ b → x a ≠ x b := fun h ↦
          h u (Sym2.mem_mk_left u v) v (Sym2.mem_mk_right u v) huv hx
        rw [if_neg this, hx]
        simp only [Nat.cast_zero]
        rw [← sq, side_sq]; ring
      · have : ∀ a ∈ s(u, v), ∀ b ∈ s(u, v), a ≠ b → x a ≠ x b := by
          intro a ha b hb hab
          rcases Sym2.mem_iff.1 ha with rfl | rfl <;> rcases Sym2.mem_iff.1 hb with rfl | rfl
          · exact absurd rfl hab
          · exact hx
          · exact Ne.symm hx
          · exact absurd rfl hab
        rw [if_pos this]
        cases hxu : x u <;> cases hxv : x v <;> simp_all [side]
  rw [hcut]
  have hsplit : ∑ i, ∑ j, adjM G i j * ((1 - side (x i) * side (x j)) / 2) =
      (∑ i, ∑ j, adjM G i j * 1 - ∑ i, ∑ j, adjM G i j * (side (x i) * side (x j))) / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [sum_adjM_one] at hsplit
  linarith [key, hsplit]

end MaxCut
