module

public import MaxCut.TM.Prim
public import MaxCut.Algorithm
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt

@[expose] public section

/-!
# Stages 1 and 2 on lists: degrees, release, weights and signs

* `degL n adj i`: the degree of `i`, read from the adjacency table (`degree_eq`);
* `relL`: the released degrees (`relDraw_eq`);
* `weightsL`: the rational weights (`weightsOf_eq`);
* `signsL`: the sign array, flattened with index `(j + n i) + n² a` (`signZ_eq`).
-/

set_option autoImplicit false

open Turing.MultiTapeTM SBM1694FiniteWalk PurePrivacy1694.SBM

namespace MaxCut.TM

open Classical

variable {n : ℕ}

/-! ### The adjacency table -/

theorem length_adjTable (G : SimpleGraph (Fin n)) : (adjTable ⟨n, G⟩).length = n * n := by
  simp [adjTable]

theorem adjTable_getD (G : SimpleGraph (Fin n)) (i j : Fin n) :
    (adjTable ⟨n, G⟩).getD (j + n * i) false = decide (G.Adj i j) := by
  have h : j + n * i < n * n := (finProdFinEquiv (i, j)).isLt
  have e : finProdFinEquiv.symm (⟨j + n * i, h⟩ : Fin (n * n)) = (i, j) :=
    finProdFinEquiv.symm_apply_eq.2 rfl
  rw [List.getD_eq_getElem _ _ (by rw [length_adjTable]; exact h)]
  simp only [adjTable, List.getElem_ofFn]
  rw [e]

/-! ### Degrees -/

/-- The degree of `i`, from the adjacency table. -/
def degL (n : ℕ) (adj : List Bool) (i : ℕ) : ℕ :=
  ((List.range n).filter fun j ↦ adj.getD (j + n * i) false).length

theorem length_filter_eq_sum {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p).length = (l.map fun x ↦ if p x then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases h : p x <;> simp [List.filter_cons, h, ih] <;> omega

theorem degree_eq (G : SimpleGraph (Fin n)) (i : Fin n) :
    G.degree i = degL n (adjTable ⟨n, G⟩) i := by
  rw [degL, length_filter_eq_sum, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter, list_sum_map_range,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ if (adjTable ⟨n, G⟩).getD (j + n * i) false then 1 else 0) n]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [adjTable_getD]
  simp

theorem degL_polyTime :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × ℕ ↦ degL p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encUnary) encUnary := by
  unfold degL
  polytime

@[fun_prop]
theorem degL_polyTime' {α : Type} {input : α ↪ List Bool} {f h : α → ℕ} {g : α → List Bool}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encBits)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ degL (f a) (g a) (h a)) input encUnary :=
  degL_polyTime.comp ((hf.prod hg).prod hh)

/-! ### The release -/

theorem vblocks_eq (n q : ℕ) (l : List Bool) (i : Fin n) :
    vblocks n q l i = blockOf q (l.drop (q * i)) := by
  funext j
  simp only [vblocks, readBits, blockOf, List.getD_eq_getElem?_getD, List.getElem?_drop]
  congr 2
  show (j : ℕ) + q * i = q * i + j
  omega

/-- The released degrees. -/
def relL (n q : ℕ) (β : ℚ) (adj l : List Bool) : List ℕ :=
  (List.range n).map fun i ↦ degDrawL n q β (degL n adj i) (l.drop (q * i))

theorem relDraw_eq (hn : 0 < n) (q : ℕ) (β : ℚ) (G : SimpleGraph (Fin n)) (l : List Bool) :
    List.ofFn (fun i ↦ ((relDraw hn q β G (vblocks n q l) i : Fin n) : ℕ)) =
      relL n q β (adjTable ⟨n, G⟩) l := by
  rw [relL, ← ofFn_val]
  congr 1
  funext i
  rw [relDraw, vblocks_eq, degDraw_eq, degree_eq]

@[fun_prop]
theorem degDrawL_polyTime' {α : Type} {input : α ↪ List Bool} {f g h : α → ℕ} {β : α → ℚ}
    {l : α → List Bool}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encUnary)
    (hβ : ComputableInPolyTime β input encRat) (hh : ComputableInPolyTime h input encUnary)
    (hl : ComputableInPolyTime l input encBits) :
    ComputableInPolyTime (fun a ↦ degDrawL (f a) (g a) (β a) (h a) (l a)) input encUnary :=
  degDrawL_polyTime.comp ((hf.prod hg).prod ((hβ.prod hh).prod hl))

theorem relL_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℚ × List Bool × List Bool ↦
        relL p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair encUnary encUnary) (encPair encRat (encPair encBits encBits)))
      (encList encUnary) := by
  unfold relL
  polytime

/-! ### Weights -/

/-- `bᵢ = ⌊√(zᵢ s²)⌋ / s`. -/
def weightsL (s : ℕ) (zl : List ℕ) : List ℚ :=
  zl.map fun z ↦ ((Nat.sqrt (z * s ^ 2) : ℕ) : ℚ) / s

theorem weightsOf_eq (s : ℕ) (z : Fin n → Fin n) :
    List.ofFn (weightsOf s z) = weightsL s (List.ofFn fun i ↦ (z i : ℕ)) := by
  simp only [weightsL, List.map_ofFn]
  rfl

theorem weightsL_polyTime : ComputableInPolyTime (fun p : ℕ × List ℕ ↦ weightsL p.1 p.2)
    (encPair encUnary (encList encUnary)) (encList encRat) := by
  have hs : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1) (encPair encUnary encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst _ _)
  have hz : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2) (encPair encUnary encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
  have hf : ComputableInPolyTime (fun p : ℕ × ℕ ↦ ((Nat.sqrt (p.2 * p.1 ^ 2) : ℕ) : ℚ) / p.1)
      (encPair encUnary encUnary) encRat := by
    refine ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_natCast.comp
      (ComputableInPolyTime.binary_sqrt' ?_)) (ComputableInPolyTime.rat_natCast.comp hs)
    have hm : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2 * (p.1 * p.1)) (encPair encUnary encUnary)
        encNat := ComputableInPolyTime.binary_mul.comp (hz.prod
          (ComputableInPolyTime.binary_mul.comp (hs.prod hs)))
    simpa only [sq] using hm
  exact ComputableInPolyTime.mapWith hf (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)

/-! ### Signs -/

/-- The flattened sign array `±1/s`, index `(j + n i) + n² a`. -/
def signsL (s m n : ℕ) (l : List Bool) : List ℚ :=
  (List.range (m * (n * n))).map fun x ↦ if l.getD x false then (1 : ℚ) / s else -1 / s

theorem signZ_eq (s : ℕ) (l : List Bool) (a : Fin (s ^ 2)) (i j : Fin n) :
    signZ s (signsOf (s ^ 2) n l) a i j = (signsL s (s ^ 2) n l).getD (j + n * i + n * n * a) 0 := by
  have h : j + n * i + n * n * a < s ^ 2 * (n * n) := by
    have := (signIdx (s ^ 2) n (a, i, j)).isLt
    simpa [signIdx, finProdFinEquiv] using this
  rw [List.getD_eq_getElem _ _ (by simp [signsL]; exact h)]
  simp only [signsL, List.getElem_map, List.getElem_range]
  have e : ((signIdx (s ^ 2) n (a, i, j) : Fin _) : ℕ) = j + n * i + n * n * a := rfl
  show (if l.getD (signIdx (s ^ 2) n (a, i, j)) false then (1 : ℚ) else -1) / s = _
  rw [e]
  split_ifs <;> ring

theorem signsL_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × List Bool ↦ signsL p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encUnary (encPair encUnary encUnary)) encBits) (encList encRat) := by
  unfold signsL
  polytime

end MaxCut.TM
