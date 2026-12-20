import Solutions.PolyEliminationEncodingBounds
import Solutions.PolyEliminationBackSub

set_option autoImplicit false

/-!
# Uniform bit-time back-substitution

The original matrix supplies an input-length bound on the dimension and
rational entry sizes. The canonical elimination bound then applies to the
remaining pivot records and each intermediate vector.
-/

namespace PurePrivacy1694.PolyElimination

open Polynomial PolyComputable

/-- The original input matrix followed by the pivots and seed of a stopped phase. -/
abbrev backPassCodec := gridCodec.prod backCodec

private abbrev BackPass := Grid × List RuntimePivot × List ℚ

private def backPassStep (s : BackPass) : BackPass := (s.1, backStep s.2)

private theorem poly_backPassStep : PolyComputable backPassCodec backPassCodec backPassStep :=
  fst.pair (poly_backStep.comp snd)

private theorem backPassStep_iterate (s : BackPass) (k : ℕ) :
    backPassStep^[k] s = (s.1, backStep^[k] s.2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply' backPassStep, ih, backPassStep,
      Function.iterate_succ_apply' backStep]

/-- Uniform bit-time back-substitution for the stopped state of canonical elimination. -/
theorem backCost :
    ∃ F : List Bool → List Bool, PolyBit F ∧
      ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (s : Elim.State n) (y : Fin n → ℚ),
        Elim.runPhases M (n + 1) = .stopped s y →
        F (backPassCodec.encode (encodeMatrix M, s.pivots.map encodePivot, encodeVec y)) =
          vecCodec.encode (encodeVec (Elim.backSub s.pivots y)) := by
  obtain ⟨G, hG, he⟩ := compileBounded poly_backPassStep X (backwardBudget (X : Polynomial ℕ))
  refine ⟨fun w => bitSnd (bitSnd (G w)),
    PolyBit.comp PolyBit.snd (PolyBit.comp PolyBit.snd hG), ?_⟩
  intro n M s y h
  let x : BackPass := (encodeMatrix M, s.pivots.map encodePivot, encodeVec y)
  let L := (backPassCodec.encode x).length
  have hML : (gridCodec.encode (encodeMatrix M)).length ≤ L := by
    dsimp only [L, x, backPassCodec]
    rw [Codec.prod_encode_length]
    change (gridCodec.encode (encodeMatrix M)).length ≤
      2 * (gridCodec.encode (encodeMatrix M)).length + 1 +
        (backCodec.encode (s.pivots.map encodePivot, encodeVec y)).length
    omega
  have hn : n ≤ L := by
    have hr := (inputRows_le M).trans hML
    omega
  have hMi (i j : Fin n) : Elim.ratSize (M i j) ≤ L :=
    (inputEntrySize_le M i j).trans hML
  have hpLen := Elim.runPhases_pivots_length_le M (n + 1)
  rw [h] at hpLen
  change s.pivots.length ≤ n at hpLen
  have hp := (Elim.eliminate_bitSize M L hMi).2.1 (n + 1)
  rw [h] at hp
  have hlength (k : ℕ) :
      (backPassCodec.encode (backPassStep^[k] x)).length ≤ backwardBudget L := by
    have hdrop : (s.pivots.drop k).length ≤ n := by
      rw [List.length_drop]
      exact (Nat.sub_le _ _).trans hpLen
    have hrec := recordsLength_le (s.pivots.drop k) hn (le_refl L) hdrop
      (fun p hm => hp p (List.mem_of_mem_drop hm))
    have hvec := vectorLength_le (Elim.backSub (s.pivots.take k) y) hn (le_refl L)
      (Elim.eliminate_backSub_take_ratSize M L hMi h k)
    rw [backPassStep_iterate]
    change (backPassCodec.encode
      (encodeMatrix M, backStep^[k] (s.pivots.map encodePivot, encodeVec y))).length ≤ _
    rw [backStep_prefix]
    simp only [backPassCodec, backCodec, Codec.prod_encode_length, backwardBudget]
    omega
  have hiter := he x (fun k _ => by
    rw [eval_backwardBudget]
    exact hlength k)
  rw [eval_X] at hiter
  change G (backPassCodec.encode x) = backPassCodec.encode (backPassStep^[L] x) at hiter
  change bitSnd (bitSnd (G (backPassCodec.encode x))) = _
  rw [hiter, backPassStep_iterate]
  change bitSnd (bitSnd (backPassCodec.encode
    (encodeMatrix M, backStep^[L] (s.pivots.map encodePivot, encodeVec y)))) = _
  rw [backStep_prefix, List.take_of_length_le (hpLen.trans hn)]
  simp [backPassCodec, backCodec]

end PurePrivacy1694.PolyElimination
