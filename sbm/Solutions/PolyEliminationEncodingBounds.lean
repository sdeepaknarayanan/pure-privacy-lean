import Solutions.PolyEliminationStep
import Solutions.PolyEliminationBounds

set_option autoImplicit false

/-!
# Encoding bounds for symmetric rational elimination

Each stage retains the input matrix, so the bounds can depend on its encoded
length. These lemmas lift the canonical reduced-rational size bounds to the
actual lengths of all encoded lists and states.
-/

namespace PurePrivacy1694.PolyElimination

open Polynomial PolyComputable
open PolyRational (citedCodec)
open Elim (ratSize bitBound)

private theorem listLength_le {α : Type} (c : Codec α) (l : List α) (B : ℕ)
    (h : ∀ a ∈ l, (c.encode a).length ≤ B) :
    ((Codec.list c).encode l).length ≤ 1 + (2 * B + 2) * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (List.mem_cons_self ..)
    have hl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [Codec.list_encode_cons, List.length_cons, bitPair_length, Nat.mul_succ]
    omega

private theorem memberLength_le {α : Type} (c : Codec α) {l : List α} {a : α}
    (h : a ∈ l) : (c.encode a).length ≤ ((Codec.list c).encode l).length := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    simp only [List.mem_cons] at h
    simp only [Codec.list_encode_cons, List.length_cons, bitPair_length]
    obtain rfl | hm := h
    · omega
    · have := ih hm
      omega

private def rationalBudget {R : Type} [Semiring R] (L : R) : R :=
  3 + 8 * (L + 1) ^ 4

private def listBudget {R : Type} [Semiring R] (L item : R) : R :=
  1 + (2 * item + 2) * L

def vectorBudget {R : Type} [Semiring R] (L : R) : R :=
  listBudget L (rationalBudget L)

private def matrixBudget {R : Type} [Semiring R] (L : R) : R :=
  listBudget L (vectorBudget L)

private def recordBudget {R : Type} [Semiring R] (L : R) : R :=
  2 * L + 2 * rationalBudget L + vectorBudget L + 2

def recordsBudget {R : Type} [Semiring R] (L : R) : R :=
  listBudget L (recordBudget L)

private def flagBudget {R : Type} [Semiring R] (L : R) : R := listBudget L 1

private def phaseBudget {R : Type} [Semiring R] (L : R) : R :=
  11 + 4 * matrixBudget L + 4 * flagBudget L + 2 * recordsBudget L + vectorBudget L

def forwardBudget {R : Type} [Semiring R] (L : R) : R := 2 * L + 1 + phaseBudget L

def backwardBudget {R : Type} [Semiring R] (L : R) : R :=
  4 * L + 15 + 2 * recordsBudget L + vectorBudget L

theorem eval_forwardBudget (L : ℕ) :
    (forwardBudget (X : Polynomial ℕ)).eval L = forwardBudget L := by
  simp [forwardBudget, phaseBudget, matrixBudget, flagBudget, recordsBudget, recordBudget,
    vectorBudget, rationalBudget, listBudget]

theorem eval_backwardBudget (L : ℕ) :
    (backwardBudget (X : Polynomial ℕ)).eval L = backwardBudget L := by
  simp [backwardBudget, recordsBudget, recordBudget, vectorBudget, rationalBudget, listBudget]

theorem ratLength_le {n b L : ℕ} (hn : n ≤ L) (hb : b ≤ L) {q : ℚ}
    (h : ratSize q ≤ bitBound n b) : (citedCodec.encode q).length ≤ rationalBudget L := by
  have h₁ : bitBound n b ≤ 4 * (L + 1) ^ 4 := by
    unfold bitBound
    calc
      4 * (n + 1) ^ 3 * (b + 1) ≤ 4 * (L + 1) ^ 3 * (L + 1) := by gcongr
      _ = _ := by ring
  rw [PolyRational.citedCodec_length]
  unfold rationalBudget ratSize at *
  omega

private theorem two_le_bitBound (n b : ℕ) : 2 ≤ bitBound n b := by
  have hn : 0 < (n + 1) ^ 3 := by positivity
  have hb : 1 ≤ b + 1 := by omega
  unfold bitBound
  exact (show 2 ≤ 4 * 1 * 1 by decide).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hn) hb)

theorem vectorLength_le {n b L : ℕ} (v : Fin n → ℚ)
    (hn : n ≤ L) (hb : b ≤ L) (h : ∀ i, ratSize (v i) ≤ bitBound n b) :
    (vecCodec.encode (encodeVec v)).length ≤ vectorBudget L := by
  have hi : ∀ a ∈ encodeVec v, (citedCodec.encode a).length ≤ rationalBudget L := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact ratLength_le hn hb (h i)
  have hlen := listLength_le citedCodec (encodeVec v) (rationalBudget L) hi
  simp only [encodeVec, List.length_ofFn] at hlen
  exact hlen.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hn) 1)

private theorem matrixLength_le {n b L : ℕ} (M : Matrix (Fin n) (Fin n) ℚ)
    (hn : n ≤ L) (hb : b ≤ L) (h : ∀ i j, ratSize (M i j) ≤ bitBound n b) :
    (gridCodec.encode (encodeMatrix M)).length ≤ matrixBudget L := by
  have hi : ∀ row ∈ encodeMatrix M, (vecCodec.encode row).length ≤ vectorBudget L := by
    intro row hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact vectorLength_le (M i) hn hb (h i)
  have hlen := listLength_le vecCodec (encodeMatrix M) (vectorBudget L) hi
  simp only [encodeMatrix, List.length_ofFn] at hlen
  exact hlen.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hn) 1)

private theorem recordLength_le {n b L : ℕ} (p : Elim.Pivot n)
    (hn : n ≤ L) (hb : b ≤ L) (hv : ratSize p.val ≤ bitBound n b)
    (hr : ∀ i, ratSize (p.row i) ≤ bitBound n b) :
    (pivotCodec.encode (encodePivot p)).length ≤ recordBudget L := by
  have hi : (Codec.nat.encode p.idx.val).length ≤ L := by
    rw [Codec.nat_encode_length]
    exact (Nat.size_le.mpr p.idx.val.lt_two_pow_self).trans (p.idx.isLt.le.trans hn)
  have hv' := ratLength_le hn hb hv
  have hr' := vectorLength_le p.row hn hb hr
  simp only [pivotCodec, encodePivot, Codec.prod_encode_length, recordBudget]
  omega

theorem recordsLength_le {n b L : ℕ} (ps : List (Elim.Pivot n))
    (hn : n ≤ L) (hb : b ≤ L) (hl : ps.length ≤ n)
    (h : ∀ p ∈ ps, ratSize p.val ≤ bitBound n b ∧ ∀ i, ratSize (p.row i) ≤ bitBound n b) :
    ((Codec.list pivotCodec).encode (ps.map encodePivot)).length ≤ recordsBudget L := by
  have hi : ∀ r ∈ ps.map encodePivot, (pivotCodec.encode r).length ≤ recordBudget L := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    exact recordLength_le p hn hb (h p hp).1 (h p hp).2
  have hlen := listLength_le pivotCodec (ps.map encodePivot) (recordBudget L) hi
  rw [List.length_map] at hlen
  exact hlen.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hl.trans hn)) 1)

private theorem flagsLength_le {n L : ℕ} (R : Finset (Fin n)) (hn : n ≤ L) :
    ((Codec.list Codec.bool).encode (List.ofFn (fun i => decide (i ∈ R)))).length ≤
      flagBudget L := by
  have h := listLength_le Codec.bool (List.ofFn (fun i => decide (i ∈ R))) 1 (by
    intro a _
    rfl)
  rw [List.length_ofFn] at h
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hn) 1)

theorem phaseLength_le {n b L : ℕ} (M : Matrix (Fin n) (Fin n) ℚ)
    (hi : ∀ i j, ratSize (M i j) ≤ b) (hn : n ≤ L) (hb : b ≤ L) (k : ℕ) :
    (phaseCodec.encode (encodePhase (Elim.runPhases M k))).length ≤ phaseBudget L := by
  have ha := matrixLength_le (Elim.runPhases M k).state.A hn hb
    (Elim.runPhases_all_entries M b hi k)
  have hf := flagsLength_le (Elim.runPhases M k).state.R hn
  have hp := recordsLength_le (Elim.runPhases M k).state.pivots hn hb
    (Elim.runPhases_pivots_length_le M k) ((Elim.eliminate_bitSize M b hi).2.1 k)
  have hy : ∀ s v, Elim.runPhases M k = .stopped s v →
      (vecCodec.encode (encodeVec v)).length ≤ vectorBudget L := fun s v h =>
    vectorLength_le v hn hb (fun i =>
      (Elim.runPhases_seed_ratSize M h i).trans (two_le_bitBound n b))
  have hnil : (vecCodec.encode []).length ≤ vectorBudget L := by
    simp [vectorBudget, listBudget]
  cases h : Elim.runPhases M k with
  | running s =>
    simp only [h, Elim.Phase.state] at ha hf hp
    simp only [encodePhase, phaseCodec, Codec.prod_encode_length, Codec.bool_encode,
      List.length_cons, List.length_nil, encodeState, stateCodec, phaseBudget]
    omega
  | psd s =>
    simp only [h, Elim.Phase.state] at ha hf hp
    simp only [encodePhase, phaseCodec, Codec.prod_encode_length, Codec.bool_encode,
      List.length_cons, List.length_nil, encodeState, stateCodec, phaseBudget]
    omega
  | stopped s v =>
    have hv := hy s v h
    simp only [h, Elim.Phase.state] at ha hf hp
    simp only [encodePhase, phaseCodec, Codec.prod_encode_length, Codec.bool_encode,
      List.length_cons, List.length_nil, encodeState, stateCodec, phaseBudget]
    omega

theorem inputEntrySize_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    ratSize (M i j) ≤ (gridCodec.encode (encodeMatrix M)).length := by
  have h := (memberLength_le citedCodec (l := encodeVec (M i))
    (List.mem_ofFn.mpr ⟨j, rfl⟩)).trans
      (memberLength_le vecCodec (l := encodeMatrix M) (List.mem_ofFn.mpr ⟨i, rfl⟩))
  rw [PolyRational.citedCodec_length] at h
  change 3 + 2 * ((M i j).num.natAbs.size + (M i j).den.size) ≤
    (gridCodec.encode (encodeMatrix M)).length at h
  unfold ratSize
  omega

theorem inputRows_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) :
    2 * n + 1 ≤ (gridCodec.encode (encodeMatrix M)).length := by
  simpa [encodeMatrix] using Codec.list_encode_length vecCodec (encodeMatrix M)

theorem compileBounded {α : Type} {c : Codec α} {step : α → α}
    (hs : PolyComputable c c step) (p q : Polynomial ℕ) :
    ∃ F : List Bool → List Bool, PolyBit F ∧ ∀ a,
      (∀ k ≤ p.eval (c.encode a).length,
        (c.encode (step^[k] a)).length ≤ q.eval (c.encode a).length) →
      F (c.encode a) = c.encode (step^[p.eval (c.encode a).length] a) := by
  obtain ⟨g, hgc, hg⟩ := hs
  obtain ⟨F, hF, hE⟩ := PolyBit.iterBounded hgc p q
  have hi (a : α) (k : ℕ) : g^[k] (c.encode a) = c.encode (step^[k] a) := by
    induction k generalizing a with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hg, ih]
  exact ⟨F, hF, fun a ha => (hE _ (fun k hk => by rw [hi]; exact ha k hk)).trans (hi _ _)⟩

end PurePrivacy1694.PolyElimination
