module

public import ListDecoding.Partition
public import ListDecoding.Aggregation
public import Mathlib.Data.List.Nodup

/-!
# Replacement sensitivity of the block pipeline

Once the partition and the decoder tapes are fixed, a record occurs in at most one
slice. With S candidates per block, the result has a common multiset after at most
S deletions on each side.
-/

@[expose] public section

namespace ListDecoding

/-- Form the candidate multiset in the fixed block order. The decoder may use different
fixed tapes by reading its block index. -/
def decodeSlices (decode : ℕ → Output → Output) (read : ℕ → List ℚ)
    (start : ℕ) : List (List ℕ) → Output
  | [] => []
  | block :: rest => decode start (block.map read) ++ decodeSlices decode read (start + 1) rest

private theorem decodeSlices_eq_of_notMem {decode : ℕ → Output → Output}
    {X Y : ℕ → List ℚ} {j : ℕ} (hne : ∀ i ≠ j, X i = Y i)
    (start : ℕ) (slices : List (List ℕ)) (hj : j ∉ slices.flatten) :
    decodeSlices decode X start slices = decodeSlices decode Y start slices := by
  induction slices generalizing start with
  | nil => rfl
  | cons xs ys ih =>
    simp only [List.flatten_cons, List.mem_append, not_or] at hj
    have hhead : xs.map X = xs.map Y :=
      List.map_congr_left (fun i hi => hne i fun h => hj.1 (h ▸ hi))
    simp [decodeSlices, hhead, ih (start + 1) hj.2]

/-- The differing candidate lists have at most one block's worth of entries, for exact
permutations as well as the tie-broken ordering on a collision. -/
theorem decodeSlices_replacement {decode : ℕ → Output → Output}
    {X Y : ℕ → List ℚ} {j S : ℕ}
    (hne : ∀ i ≠ j, X i = Y i) (hcap : ∀ i data, (decode i data).length ≤ S)
    (start : ℕ) (slices : List (List ℕ)) (hidx : slices.flatten.Nodup) :
    ∃ common a b : Output, a.length ≤ S ∧ b.length ≤ S ∧
      (decodeSlices decode X start slices).Perm (common ++ a) ∧
      (decodeSlices decode Y start slices).Perm (common ++ b) := by
  induction slices generalizing start with
  | nil => exact ⟨[], [], [], by simp, by simp, .refl _, .refl _⟩
  | cons xs ys ih =>
    simp only [List.flatten_cons, List.nodup_append'] at hidx
    by_cases hj : j ∈ xs
    · have htail : j ∉ ys.flatten := fun hy => (List.disjoint_left.mp hidx.2.2) hj hy
      have heq := decodeSlices_eq_of_notMem (decode := decode) hne (start + 1) ys htail
      refine ⟨decodeSlices decode X (start + 1) ys, decode start (xs.map X),
        decode start (xs.map Y), hcap _ _, hcap _ _, ?_, ?_⟩
      · exact List.perm_append_comm
      · rw [decodeSlices, ← heq]
        exact List.perm_append_comm
    · have heq : xs.map X = xs.map Y :=
        List.map_congr_left (fun i hi => hne i fun h => hj (h ▸ hi))
      obtain ⟨common, a, b, ha, hb, hL, hR⟩ := ih (start + 1) hidx.2.1
      refine ⟨decode start (xs.map X) ++ common, a, b, ha, hb, ?_, ?_⟩
      · simpa only [decodeSlices, List.append_assoc] using hL.append_left (decode start (xs.map X))
      · simpa only [decodeSlices, List.append_assoc, heq] using
          hR.append_left (decode start (xs.map Y))

theorem partitionSlices_random_nodup (n blocks width : ℕ) (coins : List Bool) :
    (partitionSlices blocks (n / blocks) (randomKeyOrder n width coins)).flatten.Nodup := by
  rw [partitionSlices_flatten]
  have hn := (randomKeyOrder_perm n width coins).nodup_iff.mpr List.nodup_range
  exact hn.take


theorem AggregationParameters.densestInput_perm (p : AggregationParameters) {X Y : Output}
    (h : X.Perm Y) : p.densestInput X = p.densestInput Y := by
  have hm : (↑(X.map fun xs => xs.map (· / p.bound)) : Multiset (List ℚ)) =
      ↑(Y.map fun xs => xs.map (· / p.bound)) := Multiset.coe_eq_coe.mpr (h.map _)
  simp [AggregationParameters.densestInput, hm]

/-- The order of equally scored candidate records has no effect on the DensestBall laws. -/
theorem AggregationParameters.roundsLaw_perm (p : AggregationParameters)
    (choose : Cited.DensestBallInput × List Bool → List ℚ)
    (budget : Cited.DensestBallInput → ℕ) (rounds : ℕ) {X Y : Output} (h : X.Perm Y) :
    p.roundsLaw choose budget rounds X = p.roundsLaw choose budget rounds Y := by
  induction rounds generalizing X Y with
  | zero => rfl
  | succ m ih =>
    have hr : p.roundLaw choose budget X = p.roundLaw choose budget Y := by
      rw [AggregationParameters.roundLaw, AggregationParameters.roundLaw, p.densestInput_perm h]
    simp only [AggregationParameters.roundsLaw, hr]
    congr 1
    funext center
    rw [ih
      (show (p.prune center X).Perm (p.prune center Y) from h.filter _)]

/-- For every fixed partition and set of decoder tapes, the aggregation law satisfies
pure replacement privacy with its announced budget. -/
theorem fixedBlockAggregation_private {D : Type} {Adj : D → D → Prop}
    (p : AggregationParameters) (hS : 0 < p.candidatesPerBlock)
    (choose : Cited.DensestBallInput × List Bool → List ℚ)
    (budget : Cited.DensestBallInput → ℕ)
    (hprivate : ∀ ε : ℚ, Cslib.Privacy.DifferentiallyPrivate
      (fun a b => Cited.DensestBallNeighbor a b ∧ a.epsilon = ε)
      (Cited.densestBallLaw choose budget) (ε : ℝ) 0)
    (read : D → ℕ → List ℚ) (decode : ℕ → Output → Output) (slices : List (List ℕ))
    (hidx : slices.flatten.Nodup)
    (hread : ∀ ⦃X Y⦄, Adj X Y → ∃ j, ∀ i ≠ j, read X i = read Y i)
    (hcap : ∀ i data, (decode i data).length ≤ p.candidatesPerBlock)
    (hvalid : ∀ X, (p.densestInput (decodeSlices decode (read X) 0 slices)).Valid) :
    Cslib.Privacy.DifferentiallyPrivate Adj (fun X =>
      p.roundsLaw choose budget p.rounds (decodeSlices decode (read X) 0 slices)) p.ε 0 := by
  apply Cslib.Privacy.DifferentiallyPrivate.of_apply_le
  intro X Y hXY out
  obtain ⟨j, hj⟩ := hread hXY
  obtain ⟨common, x, y, hx, hy, hX, hY⟩ := decodeSlices_replacement hj hcap 0 slices hidx
  have hvX := hvalid X
  have hvY := hvalid Y
  rw [p.densestInput_perm hX] at hvX
  rw [p.densestInput_perm hY] at hvY
  have hh := p.roundsLaw_common choose budget hprivate p.rounds common x y hvX hvY hx hy out
  dsimp only at hh
  rw [p.roundsLaw_perm choose budget p.rounds hX, p.roundsLaw_perm choose budget p.rounds hY]
  have hSn : (p.candidatesPerBlock : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  have he : (p.rounds : ℝ) * ((p.ε : ℝ) / (2 * p.candidatesPerBlock)) = p.ε := by
    unfold AggregationParameters.rounds
    push_cast
    field_simp
  rwa [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_natCast_mul, he] at hh

end ListDecoding
