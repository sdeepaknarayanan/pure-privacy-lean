import Solutions.KSMainStatement

set_option autoImplicit false

/-!
# Concrete checks of the definitions behind the Theorem 8.1 statement

Each `#guard` evaluates a definition of `Solutions/KSMainStatement.lean` or
`Solutions/PolyBit.lean` on a small example whose value was computed by hand.
A failed check stops the build. These checks guard the definitions against
slips. They prove nothing about the theorem.
-/

open PurePrivacy1694 PurePrivacy1694.KSMain

namespace PurePrivacy1694.KSMainAudit

/-- The path 0 - 1 - 2 - 3 together with the edge 1 - 3. Vertices 1, 2, 3 form
a triangle and vertex 0 is a leaf attached to vertex 1. -/
def G4 : Graph 4 := fun e =>
  decide (e.val = (0, 1) ∨ e.val = (1, 2) ∨ e.val = (2, 3) ∨ e.val = (1, 3))

/-! Degrees and adjacency. -/
#guard (List.finRange 4).map (degree G4) == [1, 3, 2, 2]
#guard ((List.finRange 4).map fun i => (List.finRange 4).map fun j => adj G4 i j) ==
  [[false, true, false, false], [true, false, true, true],
   [false, true, false, true], [false, true, true, false]]

/-! Nonbacktracking walks with two steps, no truncation: `0-1-2`, `0-1-3`,
`1-3-2`, `1-2-3`, `2-1-3` and their reversals. No walk returns to its start. -/
#guard ((List.finRange 4).map fun i => (List.finRange 4).map fun j => nbWalks 10 2 G4 i j) ==
  [[0, 0, 1, 1], [0, 0, 1, 1], [1, 1, 0, 1], [1, 1, 1, 0]]

/-! Three steps: each triangle vertex has the two closed walks around the
triangle. The leaf has none, since leaving it and returning must backtrack. -/
#guard ((List.finRange 4).map fun i => (List.finRange 4).map fun j => nbWalks 10 3 G4 i j) ==
  [[0, 0, 1, 1], [0, 2, 0, 0], [1, 0, 2, 0], [1, 0, 0, 2]]

/-! Truncation at `B = 2` deletes every edge at vertex 1, whose degree is 3.
Only the edge 2 - 3 survives. -/
#guard ((List.finRange 4).map fun i => (List.finRange 4).map fun j => truncAdj 2 G4 i j) ==
  [[false, false, false, false], [false, false, false, false],
   [false, false, false, true], [false, false, true, false]]
#guard ((List.finRange 4).map fun i => (List.finRange 4).map fun j => nbWalks 2 1 G4 i j) ==
  [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]]

/-! Input encoding: four `true`, the separator, then the upper-triangular table. -/
#guard encodeGraph G4 ==
  [true, true, true, true, false,
   false, true, false, false,
   false, false, true, true,
   false, false, false, true,
   false, false, false, false]

/-! Output decoding and the pairing round trip. -/
#guard (List.finRange 4).map (decodeLabel 4 [true, false, false, true]) ==
  [true, false, false, true]
#guard bitPair [true, false, true] [false, false] ==
  [true, true, true, false, true, false, true, false, false]
#guard bitFst (bitPair [true, false, true] [false, false]) == [true, false, true]
#guard bitSnd (bitPair [true, false, true] [false, false]) == [false, false]

/-! The class `PolyBit` is inhabited beyond its base functions. -/
example : PolyBit (fun w => bitPair w w) := PolyBit.pair PolyBit.id PolyBit.id

/-- An iteration with an honest size bound: remove `|w|` bits one at a time. -/
example : PolyBit (fun w =>
    (fun v : List Bool => v.tail)^[(Polynomial.X : Polynomial ℕ).eval w.length] w) :=
  PolyBit.iter Polynomial.X Polynomial.X PolyBit.tail (by
    intro w k _
    have h : ∀ (k : ℕ) (v : List Bool),
        ((fun v : List Bool => v.tail)^[k] v).length ≤ v.length := by
      intro k
      induction k with
      | zero => intro v; simp
      | succ k ih =>
        intro v
        rw [Function.iterate_succ_apply]
        exact (ih v.tail).trans (by simp)
    simpa using h k w)

end PurePrivacy1694.KSMainAudit

#print axioms PurePrivacy1694.bitFst_bitPair
#print axioms PurePrivacy1694.bitSnd_bitPair
#print axioms PurePrivacy1694.KSMain.encodeGraph_length
