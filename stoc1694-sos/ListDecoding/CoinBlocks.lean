module

public import ListDecoding.Aggregation
public import CslibFrontier.Probability.PMF.Bind

/-!
# Bounded fair-tape blocks

One fair tape can supply independent fixed-width prefixes for each private round
and each categorical draw. The functions below slice the concrete tape and prove
the exact product law, including the zero-width case.
-/

@[expose] public section

namespace ListDecoding

/-- Take exactly the prescribed number of fixed-width tape blocks. -/
def coinBlocks (width : ℕ) : ℕ → List Bool → List (List Bool)
  | 0, _ => []
  | n + 1, tape => tape.take width :: coinBlocks width n (tape.drop width)

theorem coinBlocks_eq_ofFn (width slots : ℕ) (tape : List Bool) :
    coinBlocks width slots tape =
      List.ofFn (fun i : Fin slots => (tape.drop (i.val * width)).take width) := by
  induction slots generalizing tape with
  | zero => simp [coinBlocks]
  | succ n ih =>
    rw [coinBlocks, List.ofFn_succ, ih]
    simp [Nat.succ_mul, List.drop_drop, Nat.add_comm]

/-- The concrete slicing map produces the independent tape law used by the rounds. -/
theorem coinBlocks_law (width slots : ℕ) :
    (MaxCut.coins (slots * width)).map (coinBlocks width slots) =
      aggregationTapes width slots := by
  induction slots with
  | zero =>
    rw [Nat.zero_mul]
    change (MaxCut.coins 0).map (Function.const _ []) = PMF.pure []
    exact PMF.map_const _ _
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_comm (n * width) width, MaxCut.coins_add, PMF.map_bind, aggregationTapes]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro bits hb
    have hs := MaxCut.mem_support_coins.mp hb
    rw [PMF.map_comp, ← ih, PMF.map_comp]
    congr 1
    funext tape
    simp [coinBlocks, ← hs]

end ListDecoding
