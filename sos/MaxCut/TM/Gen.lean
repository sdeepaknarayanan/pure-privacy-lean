module

public import MaxCut.TM.Uniform

@[expose] public section

/-!
# The solver's inputs, and the pad

`genS a w` and `genD a w` are the score and decoder inputs of the algorithm on `a`, at the signs,
released degrees and grid vertex listed in `w`. Both are computable in polynomial time, so their
encodings have polynomial length; on a graph with `coinsFn` coins, `w` is quadratic in the input
(`length_encW_le`). Hence `timeBound C` of every solver input is at most
`(K (|a| + 1)^E)^{C (D + 2)}` (`timeBound_le`), and the pad `2^{ν a}` covers it.
-/

set_option autoImplicit false

open Turing.MultiTapeTM SoS.Solver SBM1694FiniteWalk PurePrivacy1694.SBM PurePrivacy1694.SBMPartial
  PurePrivacy1694.SBMPartial.Grid

namespace MaxCut.TM

open Classical

/-- `((signs, degrees), vertex)`. -/
abbrev WIn := (List Bool × List ℕ) × List ℕ

abbrev encW : WIn ↪ List Bool := encPair (encPair encBits (encList encUnary)) (encList encUnary)

abbrev encGen : UIn × WIn ↪ List Bool := encPair encU encW

/-- The score input at `w`. -/
def genS (q : UIn × WIn) : Input :=
  (scoreProblemL (nU q.1) (pU q.1).1.2.1.2.1 q.1.2.1.2
      (signsL (pU q.1).1.2.1.1 (pU q.1).1.2.1.2.1 (nU q.1) q.2.1.1)
      (weightsL (3 * nU q.1 ^ 2 * (pU q.1).1.1.2.2.2) q.2.1.2) (pU q.1).2.1.1.1
      (pointQL (pU q.1).2.1.2.2.1 (pU q.1).2.1.2.2.2.1 q.2.2) (pU q.1).2.1.1.2,
    (pU q.1).2.1.2.1.1, (pU q.1).2.1.2.1.2.1)

/-- The decoder input at `w`. -/
def genD (q : UIn × WIn) : Input :=
  (decProblemL (nU q.1) (pU q.1).1.2.1.2.1
      (signsL (pU q.1).1.2.1.1 (pU q.1).1.2.1.2.1 (nU q.1) q.2.1.1)
      (weightsL (3 * nU q.1 ^ 2 * (pU q.1).1.1.2.2.2) q.2.1.2)
      (pointQL (pU q.1).2.1.2.2.1 (pU q.1).2.1.2.2.2.1 q.2.2) (pU q.1).2.1.1.2,
    (pU q.1).2.2.1.1, (pU q.1).2.2.1.2.1)

abbrev encInC : Input ↪ List Bool := encPair encPr (encPair encRat encRat)

theorem genS_polyTime : ComputableInPolyTime genS encGen encInC := by
  have hn := nU_polyTime.comp (ComputableInPolyTime.fst encU encW)
  have hp := pU_polyTime.comp (ComputableInPolyTime.fst encU encW)
  unfold genS
  refine (scoreProblemL_polyTime' hn (by polytime) (by polytime) (signsL_polyTime' (by polytime)
    (by polytime) hn (by polytime)) (weightsL_polyTime' (by polytime) (by polytime)) (by polytime)
    (pointQL_polyTime' (by polytime) (by polytime) (by polytime)) (by polytime)).prod (by polytime)

theorem genD_polyTime : ComputableInPolyTime genD encGen encInC := by
  have hn := nU_polyTime.comp (ComputableInPolyTime.fst encU encW)
  have hp := pU_polyTime.comp (ComputableInPolyTime.fst encU encW)
  unfold genD
  refine (decProblemL_polyTime' hn (by polytime) (signsL_polyTime' (by polytime)
    (by polytime) hn (by polytime)) (weightsL_polyTime' (by polytime) (by polytime))
    (pointQL_polyTime' (by polytime) (by polytime) (by polytime)) (by polytime)).prod (by polytime)

/-! ### The algorithm's inputs are generated -/

/-- The bits of a sign array, in the order of `signIdx`. -/
def sgnL {m n : ℕ} (ξ : Fin m → Fin n → Fin n → Bool) : List Bool :=
  List.ofFn fun idx : Fin (m * (n * n)) ↦ ξ ((signIdx m n).symm idx).1 ((signIdx m n).symm idx).2.1
    ((signIdx m n).symm idx).2.2

theorem signsOf_sgnL {m n : ℕ} (ξ : Fin m → Fin n → Fin n → Bool) : signsOf m n (sgnL ξ) = ξ := by
  funext a i j
  simp only [signsOf, readBits, sgnL, getD_ofFn_val, Equiv.symm_apply_apply]

/-- The list of released degrees. -/
def zLOf {n : ℕ} (z : Fin n → Fin n) : List ℕ := List.ofFn fun i ↦ (z i : ℕ)

section Valid

variable (c : Const) (he : 0 < c.e) {n : ℕ} (G : SimpleGraph (Fin n)) (r : List Bool)
  (hr : r.length = coinsFn c.par (encGraph ⟨n, G⟩).length)
include he hr

theorem pU_valid : pU (ctOf c, ((n, adjTable ⟨n, G⟩), r)) = ptOf (c.par n) (2 ^ c.t) n := by
  have hco : coinsOf (c.par n) n ≤ r.length := hr ▸ coinsOf_le_coinsFn c.par ⟨n, G⟩
  have hnU : nU (ctOf c, ((n, adjTable ⟨n, G⟩), r)) = n := nU_eq (ctOf c) ⟨n, G⟩ r
  unfold pU
  rw [hnU]
  exact parT_eq c n _ ((M_le_coinsOf c he).trans hco) ((atom_le_coinsOf c he).trans hco)

theorem score_eq_genS (ξ : Fin (c.par n).k → Fin n → Fin n → Bool) (z : Fin n → Fin n)
    (v : Vertex (c.par n).k (c.par n).M) :
    (scoreProblem G (signZ (c.par n).s ξ) (weightsOf (3 * n ^ 2 * (c.par n).w) z) (c.par n).lp
        (pointQ (c.par n).R v) (c.par n).D, (c.par n).η₁, (c.par n).γ₁) =
      genS ((ctOf c, ((n, adjTable ⟨n, G⟩), r)), ((sgnL ξ, zLOf z), vtxL v)) := by
  have hnU : nU (ctOf c, ((n, adjTable ⟨n, G⟩), r)) = n := nU_eq (ctOf c) ⟨n, G⟩ r
  have hD : DataEq (signZ (c.par n).s ξ) (weightsOf (3 * n ^ 2 * (c.par n).w) z)
      (signsL (c.par n).s (c.par n).k n (sgnL ξ)) (weightsL (3 * n ^ 2 * (c.par n).w) (zLOf z)) := by
    refine ⟨fun a i j ↦ ?_, fun i ↦ ?_⟩
    · have := signZ_eq (c.par n).s (sgnL ξ) a i j
      rwa [signsOf_sgnL] at this
    · rw [zLOf, ← weightsOf_eq, getD_ofFn_val]
  unfold genS
  rw [hnU, pU_valid c he G r hr, scoreProblem_eq G hD _ _ _ (pointQ_eq _ v)]
  rfl

theorem dec_eq_genD (ξ : Fin (c.par n).k → Fin n → Fin n → Bool) (z : Fin n → Fin n)
    (v : Vertex (c.par n).k (c.par n).M) :
    (decProblem (signZ (c.par n).s ξ) (weightsOf (3 * n ^ 2 * (c.par n).w) z)
        (pointQ (c.par n).R v) (c.par n).D, (c.par n).η₂, (c.par n).γ₂) =
      genD ((ctOf c, ((n, adjTable ⟨n, G⟩), r)), ((sgnL ξ, zLOf z), vtxL v)) := by
  have hnU : nU (ctOf c, ((n, adjTable ⟨n, G⟩), r)) = n := nU_eq (ctOf c) ⟨n, G⟩ r
  have hD : DataEq (signZ (c.par n).s ξ) (weightsOf (3 * n ^ 2 * (c.par n).w) z)
      (signsL (c.par n).s (c.par n).k n (sgnL ξ)) (weightsL (3 * n ^ 2 * (c.par n).w) (zLOf z)) := by
    refine ⟨fun a i j ↦ ?_, fun i ↦ ?_⟩
    · have := signZ_eq (c.par n).s (sgnL ξ) a i j
      rwa [signsOf_sgnL] at this
    · rw [zLOf, ← weightsOf_eq, getD_ofFn_val]
  unfold genD
  rw [hnU, pU_valid c he G r hr, decProblem_eq hD _ _ (pointQ_eq _ v)]
  rfl

theorem length_encW_le (hn : 0 < n) (ξ : Fin (c.par n).k → Fin n → Fin n → Bool) (z : Fin n → Fin n)
    (v : Vertex (c.par n).k (c.par n).M) :
    (encW ((sgnL ξ, zLOf z), vtxL v)).length ≤
      15 * ((encU (ctOf c, ((n, adjTable ⟨n, G⟩), r))).length + 1) ^ 2 := by
  set L := (encU (ctOf c, ((n, adjTable ⟨n, G⟩), r))).length
  have hco : coinsOf (c.par n) n ≤ r.length := hr ▸ coinsOf_le_coinsFn c.par ⟨n, G⟩
  have hrL : r.length ≤ L := by
    simp only [L, length_encPair, encBits_apply]; omega
  have hadj : n * n ≤ L := by
    have : (adjTable ⟨n, G⟩).length = n * n := by simp [adjTable]
    simp only [L, length_encPair, encBits_apply, this]; omega
  have hs : (sgnL ξ).length ≤ L := by
    have : (sgnL ξ).length = (c.par n).c₂ n := by simp [sgnL, Par.c₂]
    rw [this]; refine le_trans ?_ (hco.trans hrL); unfold coinsOf; omega
  have hz : (encList encUnary (zLOf z)).length ≤ n * (2 * n + 1) :=
    length_encList_unary_le ⟨by simp [zLOf], fun y hy ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy; exact (z i).isLt.le⟩
  have hk : (c.par n).k ≤ L := by
    have : (c.par n).k ≤ (c.par n).c₂ n := by
      unfold Par.c₂
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hn hn)
    refine this.trans (le_trans ?_ (hco.trans hrL)); unfold coinsOf; omega
  have hM : (c.par n).M ≤ L := ((M_le_coinsOf c he).trans hco).trans hrL
  have hv : (encList encUnary (vtxL v)).length ≤ (c.par n).k * (2 * (c.par n).M + 1) :=
    length_encList_unary_le ⟨by simp [vtxL], fun y hy ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy; exact Nat.le_of_lt_succ (v i).isLt⟩
  have hv' : (c.par n).k * (2 * (c.par n).M + 1) ≤ L * (2 * L + 1) := Nat.mul_le_mul hk (by omega)
  have e1 : n * (2 * n + 1) = 2 * (n * n) + n := by ring
  have e2 : L * (2 * L + 1) = 2 * (L * L) + L := by ring
  have e3 : (L + 1) ^ 2 = L * L + 2 * L + 1 := by ring
  have h4 := Nat.le_mul_self n
  simp only [length_encPair, encBits_apply]
  rw [e3]
  omega

end Valid

end MaxCut.TM
