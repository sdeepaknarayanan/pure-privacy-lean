module

public import ListDecoding.Categorical
public import ListDecoding.RadialProjection
public import ListDecoding.SolverLift

/-!
# Rational candidate readout and sampling for the block decoder

The extracted weights and conditioned means are rationals. A low or negative weight
is discarded before it can be used as a denominator. Each run returns exactly the
public number of candidates, including the infeasible branch.
-/

@[expose] public section

open SoS.Solver

namespace ListDecoding

/-- The first indicator moments and the mixed first mean moments read from the solver. -/
structure BlockMoments (n d : ℕ) where
  weight : Fin n → ℚ
  numerator : Fin n → QPoint d

def readBlockMoments {n d N : ℕ} (w : Fin n → Fin N) (μ : Fin d → Fin N)
    (out : RawPoly) : BlockMoments n d where
  weight i := MaxCut.coeffQ N out (fun j => if j = w i then 1 else 0)
  numerator i j := MaxCut.coeffQ N out (MaxCut.expPair (w i) (μ j))

/-- The exact kept weights and conditioned estimates, projected to the public ball. -/
def blockCandidateTable {n d : ℕ} (M : BlockMoments n d) (threshold R τ : ℚ) :
    List (ℚ × QPoint d) :=
  ((List.finRange n).filter fun i => decide (threshold ≤ M.weight i)).map fun i =>
    (M.weight i, rationalRadialProjection R τ (fun j => M.numerator i j / M.weight i))

/-- Draw one candidate using the first kept index for the residual probability mass. -/
def drawFromCandidateTable {d : ℕ} (width : ℕ) (table : List (ℚ × QPoint d))
    (bits : List Bool) : QPoint d :=
  match table with
  | [] => 0
  | first :: rest =>
    let others := fun i : Fin rest.length => rest[i.val].1
    match finiteCategorical width first.1 others bits with
    | none => first.2
    | some i => rest[i.val].2

/-- Slice the public tape into one finite categorical draw per list slot. -/
def blockReadout {n d : ℕ} (M : Option (BlockMoments n d)) (threshold R τ : ℚ)
    (slots width : ℕ) (coins : List Bool) : Output :=
  let table := (M.map (fun moments => blockCandidateTable moments threshold R τ)).getD []
  List.ofFn fun i : Fin slots =>
    List.ofFn (drawFromCandidateTable width table ((coins.drop (i.val * width)).take width))

theorem blockReadout_length {n d : ℕ} (M : Option (BlockMoments n d)) (threshold R τ : ℚ)
    (slots width : ℕ) (coins : List Bool) :
    (blockReadout M threshold R τ slots width coins).length = slots := by
  simp [blockReadout]

theorem blockReadout_dimension {n d : ℕ} (M : Option (BlockMoments n d)) (threshold R τ : ℚ)
    (slots width : ℕ) (coins : List Bool) :
    ∀ y ∈ blockReadout M threshold R τ slots width coins, y.length = d := by
  intro y hy
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
  simp

private theorem drawFromCandidateTable_mem {d : ℕ} (width : ℕ)
    {table : List (ℚ × QPoint d)} (h : table ≠ []) (bits : List Bool) :
    ∃ a ∈ table, drawFromCandidateTable width table bits = a.2 := by
  cases table with
  | nil => contradiction
  | cons first rest =>
    cases he : finiteCategorical width first.1
      (fun i : Fin rest.length => rest[i.val].1) bits with
    | none =>
      exact ⟨first, List.mem_cons_self, by simp [drawFromCandidateTable, he]⟩
    | some i =>
      refine ⟨rest[i.val], List.mem_cons_of_mem _ (List.getElem_mem i.isLt), ?_⟩
      simp [drawFromCandidateTable, he]

theorem blockReadout_norm_le {n d : ℕ} (M : Option (BlockMoments n d)) (threshold R τ : ℚ)
    (slots width : ℕ) (coins : List Bool) (hR : 0 ≤ R) (hτ : 0 < τ) :
    ∀ y ∈ blockReadout M threshold R τ slots width coins,
      ∃ x : QPoint d, y = List.ofFn x ∧ ‖ofRat x‖ ≤ (R : ℝ) := by
  intro y hy
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
  refine ⟨_, rfl, ?_⟩
  have hzero : ofRat (0 : QPoint d) = 0 := by ext k; simp [ofRat]
  have hR' : (0 : ℝ) ≤ R := by exact_mod_cast hR
  cases M with
  | none => simpa [drawFromCandidateTable, hzero] using hR'
  | some M =>
    change ‖ofRat (drawFromCandidateTable width (blockCandidateTable M threshold R τ) _)‖ ≤ _
    by_cases ht : blockCandidateTable M threshold R τ = []
    · simpa [ht, drawFromCandidateTable, hzero] using hR'
    · obtain ⟨a, ha, he⟩ := drawFromCandidateTable_mem width ht
        ((coins.drop (i.val * width)).take width)
      rw [he]
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
      exact rationalRadialProjection_norm_le hR hτ _

end ListDecoding
