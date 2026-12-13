import Solutions.KSEliminationBound

set_option autoImplicit false

/-!
# Sizes of the data in exact elimination

These lemmas extend the canonical size bound to the inactive entries retained
by the implementation, the pivot count, and intermediate backward substitutions.
A separate additive height bound controls the partial sums of a dot product.
-/

namespace PurePrivacy1694.Elim

variable {N : ℕ}

private theorem findPos_mem {s : State N} {p : Fin N} (h : findPos s = some p) :
    p ∈ s.R := by
  unfold findPos at h
  have hp : decide (p ∈ s.R ∧ 0 < s.A p p) = true :=
    List.find?_some (p := fun i : Fin N => decide (i ∈ s.R ∧ 0 < s.A i i)) h
  exact (of_decide_eq_true hp).1

private theorem step_state_cases (z : Phase N) :
    (step z).state = z.state ∨
      ∃ p ∈ z.state.R, (step z).state = pivotStep z.state p := by
  cases z with
  | psd s => exact Or.inl rfl
  | stopped s y => exact Or.inl rfl
  | running s =>
    cases hn : findNeg s with
    | some i => exact Or.inl (by simp [step, hn, Phase.state])
    | none =>
      cases hp : findPos s with
      | some p =>
        exact Or.inr ⟨p, findPos_mem hp, by simp [step, hn, hp, Phase.state]⟩
      | none =>
        cases ho : findOff s <;> exact Or.inl (by simp [step, hn, hp, ho, Phase.state])

private theorem runPhases_succ' (M : Matrix (Fin N) (Fin N) ℚ) (k : ℕ) :
    runPhases M (k + 1) = step (runPhases M k) :=
  Function.iterate_succ_apply' _ _ _

private theorem le_bitBound (N b : ℕ) : b ≤ bitBound N b := by
  have hp : 0 < 4 * (N + 1) ^ 3 := by positivity
  exact (Nat.le_succ b).trans (Nat.le_mul_of_pos_left (b + 1) hp)

private theorem two_le_bitBound (N b : ℕ) : 2 ≤ bitBound N b := by
  have h : 0 < (N + 1) ^ 3 := by positivity
  have h' : 1 ≤ b + 1 := by omega
  unfold bitBound
  exact (show 2 ≤ 4 * 1 * 1 by decide).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left 4 h) h')

/-- The size bound also holds for every stored inactive matrix entry. -/
theorem runPhases_all_entries (M : Matrix (Fin N) (Fin N) ℚ) (b : ℕ)
    (hb : ∀ i j, ratSize (M i j) ≤ b) (k : ℕ) (i j : Fin N) :
    ratSize ((runPhases M k).state.A i j) ≤ bitBound N b := by
  induction k with
  | zero => exact (hb i j).trans (le_bitBound N b)
  | succ k ih =>
    obtain hs | ⟨p, hp, hs⟩ := step_state_cases (runPhases M k)
    · rw [runPhases_succ', hs]
      exact ih
    · by_cases hij : i ∈ (pivotStep (runPhases M k).state p).R ∧
          j ∈ (pivotStep (runPhases M k).state p).R
      · rw [← hs, ← runPhases_succ'] at hij
        exact (eliminate_bitSize M b hb).1 _ _ hij.1 _ hij.2
      · rw [runPhases_succ', hs]
        change ratSize (if i ∈ (runPhases M k).state.R.erase p ∧
            j ∈ (runPhases M k).state.R.erase p then _ else
              (runPhases M k).state.A i j) ≤ _
        exact (if_neg hij).symm ▸ ih

private def PivotInv (s : State N) : Prop :=
  s.pivots.length + s.R.card = N ∧
    (s.pivots.map Pivot.idx).Nodup ∧
    ∀ q ∈ s.pivots, q.idx ∉ s.R

private theorem pivotInv_step {s : State N} {p : Fin N} (hs : PivotInv s) (hp : p ∈ s.R) :
    PivotInv (pivotStep s p) := by
  obtain ⟨hlen, hnd, hdis⟩ := hs
  refine ⟨?_, ?_, ?_⟩
  · change s.pivots.length + 1 + (s.R.erase p).card = N
    have he := Finset.card_erase_of_mem hp
    have hpos := Finset.card_pos.mpr ⟨p, hp⟩
    omega
  · change (p :: s.pivots.map Pivot.idx).Nodup
    rw [List.nodup_cons]
    refine ⟨?_, hnd⟩
    intro hm
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
    exact hdis q hq hp
  · intro q hq
    simp only [pivotStep, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Finset.notMem_erase p _
    · exact fun h => hdis q hq (Finset.mem_of_mem_erase h)

private theorem runPhases_pivotInv (M : Matrix (Fin N) (Fin N) ℚ) (k : ℕ) :
    PivotInv (runPhases M k).state := by
  induction k with
  | zero =>
    change PivotInv (init M)
    simp [PivotInv, init]
  | succ k ih =>
    rw [runPhases_succ']
    obtain h | ⟨p, hp, h⟩ := step_state_cases (runPhases M k)
    · rwa [h]
    · rw [h]
      exact pivotInv_step ih hp

/-- The pivot list has at most one record per coordinate. -/
theorem runPhases_pivots_length_le (M : Matrix (Fin N) (Fin N) ℚ) (k : ℕ) :
    (runPhases M k).state.pivots.length ≤ N :=
  Nat.le.intro (runPhases_pivotInv M k).1

theorem runPhases_pivot_indices_nodup (M : Matrix (Fin N) (Fin N) ℚ) (k : ℕ) :
    ((runPhases M k).state.pivots.map Pivot.idx).Nodup :=
  (runPhases_pivotInv M k).2.1

private theorem step_running_pivot {z : Phase N} {s : State N}
    (h : step z = .running s) :
    ∃ s₀ : State N, ∃ p ∈ s₀.R, z = .running s₀ ∧ s = pivotStep s₀ p := by
  cases z with
  | psd s₀ => simp [step] at h
  | stopped s₀ y => simp [step] at h
  | running s₀ =>
    cases hn : findNeg s₀ with
    | some i => simp [step, hn] at h
    | none =>
      cases hp : findPos s₀ with
      | none =>
        cases ho : findOff s₀ <;> simp [step, hn, hp, ho] at h
      | some p =>
        simp only [step, hn, hp, Phase.running.injEq] at h
        exact ⟨s₀, p, findPos_mem hp, rfl, h.symm⟩

private theorem runPhases_running_length (M : Matrix (Fin N) (Fin N) ℚ) (k : ℕ)
    {s : State N} (h : runPhases M k = .running s) : s.pivots.length = k := by
  induction k generalizing s with
  | zero =>
    change Phase.running (init M) = .running s at h
    rw [Phase.running.injEq] at h
    subst s
    rfl
  | succ k ih =>
    rw [runPhases_succ'] at h
    obtain ⟨s₀, p, _, h₀, rfl⟩ := step_running_pivot h
    change s₀.pivots.length + 1 = k + 1
    rw [ih h₀]

/-- By the canonical cutoff all forward phases are fixed under the step map. -/
theorem runPhases_final_fixed (M : Matrix (Fin N) (Fin N) ℚ) :
    step (runPhases M (N + 1)) = runPhases M (N + 1) := by
  cases h : runPhases M (N + 1) with
  | psd s => rfl
  | stopped s y => rfl
  | running s =>
    have hn := runPhases_pivots_length_le M (N + 1)
    rw [h] at hn
    have hs := runPhases_running_length M (N + 1) h
    change s.pivots.length ≤ N at hn
    omega

private theorem unitVec_ratSize (i j : Fin N) : ratSize (unitVec i j) ≤ 2 := by
  by_cases h : j = i <;> simp [unitVec, h, ratSize]

private theorem twoWitness_ratSize (a : ℚ) (i j r : Fin N) :
    ratSize (twoWitness a i j r) ≤ 2 := by
  unfold twoWitness
  split
  · decide
  · split
    · split <;> decide
    · decide

private def SeedBound : Phase N → Prop
  | .stopped _ y => ∀ i, ratSize (y i) ≤ 2
  | _ => True

private theorem step_SeedBound {z : Phase N} (h : SeedBound z) : SeedBound (step z) := by
  cases z with
  | psd s => trivial
  | stopped s y => exact h
  | running s =>
    cases hn : findNeg s with
    | some i =>
      rw [step, hn]
      exact unitVec_ratSize i
    | none =>
      cases hp : findPos s with
      | some p => simp [step, hn, hp, SeedBound]
      | none =>
        cases ho : findOff s with
        | none => simp [step, hn, hp, ho, SeedBound]
        | some ij =>
          rw [step, hn, hp, ho]
          exact twoWitness_ratSize (s.A ij.1 ij.2) ij.1 ij.2

private theorem runPhases_SeedBound (M : Matrix (Fin N) (Fin N) ℚ) (k : ℕ) :
    SeedBound (runPhases M k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [runPhases_succ']
    exact step_SeedBound ih

/-- Any seed vector returned by the forward elimination has entries of size at most two. -/
theorem runPhases_seed_ratSize (M : Matrix (Fin N) (Fin N) ℚ) {k : ℕ}
    {s : State N} {y : Fin N → ℚ} (h : runPhases M k = .stopped s y) (i : Fin N) :
    ratSize (y i) ≤ 2 := by
  have h' := runPhases_SeedBound M k
  rw [h] at h'
  exact h' i

private theorem backSub_append' (l r : List (Pivot N)) (y : Fin N → ℚ) :
    backSub (l ++ r) y = backSub r (backSub l y) := by
  induction l generalizing y with
  | nil => rfl
  | cons q l ih =>
    simpa only [List.cons_append, backSub] using ih (extend q y)

private theorem backSub_unchanged (l : List (Pivot N)) (y : Fin N → ℚ) (i : Fin N)
    (hi : i ∉ l.map Pivot.idx) : backSub l y i = y i := by
  induction l generalizing y with
  | nil => rfl
  | cons q l ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hi
    rw [backSub, ih (extend q y) hi.2, extend, Function.update_of_ne hi.1]

/-- After any prefix of back-substitution, a coordinate is either the seed
coordinate or its final value. The pivot indices need to be distinct. -/
theorem backSub_take_coordinate (l : List (Pivot N)) (hn : (l.map Pivot.idx).Nodup)
    (y : Fin N → ℚ) (k : ℕ) (i : Fin N) :
    backSub (l.take k) y i = y i ∨ backSub (l.take k) y i = backSub l y i := by
  by_cases hi : i ∈ (l.take k).map Pivot.idx
  · right
    have hnd : ((l.take k).map Pivot.idx ++ (l.drop k).map Pivot.idx).Nodup := by
      simpa only [← List.map_append, List.take_append_drop] using hn
    have hd : i ∉ (l.drop k).map Pivot.idx :=
      fun h => (List.nodup_append.mp hnd).2.2 i hi i h rfl
    have h := backSub_append' (l.take k) (l.drop k) y
    rw [List.take_append_drop] at h
    rw [h, backSub_unchanged _ _ _ hd]
  · exact Or.inl (backSub_unchanged _ _ _ hi)

/-- The bound for the final witness controls all backward substitution vectors
because no pivot coordinate is overwritten a second time. -/
theorem eliminate_backSub_take_ratSize (M : Matrix (Fin N) (Fin N) ℚ) (b : ℕ)
    (hb : ∀ i j, ratSize (M i j) ≤ b) {s : State N} {y : Fin N → ℚ}
    (h : runPhases M (N + 1) = .stopped s y) (k : ℕ) (i : Fin N) :
    ratSize (backSub (s.pivots.take k) y i) ≤ bitBound N b := by
  have hnd := runPhases_pivot_indices_nodup M (N + 1)
  rw [h] at hnd
  have hw : eliminate M = .witness (backSub s.pivots y) := by simp [eliminate, h]
  obtain hi | hi := backSub_take_coordinate s.pivots hnd y k i
  · rw [hi]
    exact (runPhases_seed_ratSize M h i).trans (two_le_bitBound N b)
  · rw [hi]
    exact (eliminate_bitSize M b hb).2.2 _ hw i

/-! ### Additive height estimates for dot products -/

/-- The larger of the numerator and denominator bit sizes of a reduced rational. -/
def ratHeight (q : ℚ) : ℕ := max q.num.natAbs.size q.den.size

theorem ratHeight_le_ratSize (q : ℚ) : ratHeight q ≤ ratSize q := by
  unfold ratHeight ratSize
  omega

theorem ratSize_le_two_ratHeight (q : ℚ) : ratSize q ≤ 2 * ratHeight q := by
  unfold ratHeight ratSize
  omega

private theorem natSize_mul (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  calc
    a * b ≤ 2 ^ a.size * b := Nat.mul_le_mul_right b (Nat.lt_size_self a).le
    _ < 2 ^ a.size * 2 ^ b.size :=
      Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self b) (by positivity)

private theorem natSize_add (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  apply Nat.size_le.mpr
  rw [pow_succ]
  have ha : a < 2 ^ max a.size b.size := Nat.size_le.mp (le_max_left _ _)
  have hb : b < 2 ^ max a.size b.size := Nat.size_le.mp (le_max_right _ _)
  omega

theorem ratHeight_mul (a b : ℚ) : ratHeight (a * b) ≤ ratHeight a + ratHeight b := by
  unfold ratHeight
  refine max_le ?_ ?_
  · rw [Rat.num_mul]
    refine (Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)).trans ?_
    rw [Int.natAbs_mul]
    exact (natSize_mul _ _).trans (Nat.add_le_add (le_max_left _ _) (le_max_left _ _))
  · rw [Rat.den_mul]
    exact (Nat.size_le_size (Nat.div_le_self _ _)).trans
      ((natSize_mul _ _).trans (Nat.add_le_add (le_max_right _ _) (le_max_right _ _)))

theorem ratHeight_add (a b : ℚ) :
    ratHeight (a + b) ≤ ratHeight a + ratHeight b + 1 := by
  refine max_le ?_ ?_
  · rw [Rat.num_add]
    refine (Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)).trans ?_
    refine (Nat.size_le_size (Int.natAbs_add_le _ _)).trans ((natSize_add _ _).trans ?_)
    simp only [Int.natAbs_mul, Int.natAbs_natCast]
    have ha := (natSize_mul a.num.natAbs b.den).trans
      (Nat.add_le_add (le_max_left a.num.natAbs.size a.den.size)
        (le_max_right b.num.natAbs.size b.den.size))
    have hb := (natSize_mul b.num.natAbs a.den).trans
      (Nat.add_le_add (le_max_left b.num.natAbs.size b.den.size)
        (le_max_right a.num.natAbs.size a.den.size))
    unfold ratHeight
    omega
  · rw [Rat.den_add]
    refine (Nat.size_le_size (Nat.div_le_self _ _)).trans ((natSize_mul _ _).trans ?_)
    exact (Nat.add_le_add (le_max_right a.num.natAbs.size a.den.size)
      (le_max_right b.num.natAbs.size b.den.size)).trans (Nat.le_succ _)

/-- In a left-to-right rational sum the heights grow additively. This gives
polynomial sizes for all prefix sums when the summands have a common bound. -/
theorem ratHeight_foldl_add (l : List ℚ) (a : ℚ) (H : ℕ)
    (hl : ∀ q ∈ l, ratHeight q ≤ H) :
    ratHeight (l.foldl (· + ·) a) ≤ ratHeight a + l.length * (H + 1) := by
  induction l generalizing a with
  | nil => simp
  | cons q l ih =>
    have hq := hl q (List.mem_cons_self)
    have hs := ratHeight_add a q
    have h := ih (a + q) (fun t ht => hl t (List.mem_cons_of_mem q ht))
    simp only [List.foldl_cons, List.length_cons, Nat.add_mul, one_mul]
    omega

end PurePrivacy1694.Elim
