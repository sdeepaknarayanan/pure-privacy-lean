import Solutions.KSA27VectorCost

set_option autoImplicit false

namespace PurePrivacy1694.KST81.A27

open PolyComputable

/-- Tabulation of a value function over a unary number of coordinates. -/
theorem pc_tabulate {α β : Type} {c : Codec α} {cb : Codec β} {f : α → ℕ → β}
    (h : PolyComputable (c.prod Codec.nat) cb (fun x => f x.1 x.2)) :
    PolyComputable (c.prod unaryCodec) (Codec.list cb)
      (fun x => (List.range x.2).map (f x.1)) :=
  (pc_map h).comp (fst.pair (A24.pc_a24Indices.comp snd))

theorem tabulate_ofFn {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
  simp [A24.a24Range_ofFn, List.map_ofFn, Function.comp_def]

/-- Read the row-major entries of a square matrix, supplying zeros for missing entries. -/
def flattenGrid (n : ℕ) (X : List (List ℚ)) : List ℚ :=
  (List.range (n * n)).map (fun k => getGrid X (k / n) (k % n))

theorem pc_flattenGrid :
    PolyComputable (unaryCodec.prod grid) vec (fun x => flattenGrid x.1 x.2) := by
  let a := unaryCodec.prod grid
  let s := a.prod Codec.nat
  have hn : PolyComputable s Codec.nat (fun x => x.1.1) :=
    pc_unaryToNat.comp (fst.comp fst)
  have hg : PolyComputable s grid (fun x => x.1.2) := snd.comp fst
  have hi := nat_div.comp (snd.pair hn)
  have hj := nat_mod.comp (snd.pair hn)
  exact (pc_tabulate (f := fun x k => getGrid x.2 (k / x.1) (k % x.1))
    (pc_getGrid.comp (hg.pair (hi.pair hj)))).comp (id.pair (pc_natSquare.comp fst))

theorem flattenGrid_ofFn {n : ℕ} (X : Matrix (Fin n) (Fin n) ℚ) :
    flattenGrid n (List.ofFn fun i => List.ofFn (X i)) =
      List.ofFn (fun k : Fin (n * n) => X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) := by
  rw [flattenGrid, tabulate_ofFn]
  apply congrArg List.ofFn
  funext k
  exact getGrid_ofFn X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

end PurePrivacy1694.KST81.A27
