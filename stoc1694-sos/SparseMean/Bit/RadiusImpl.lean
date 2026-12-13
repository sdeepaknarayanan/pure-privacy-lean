import SparseMean.Bit.RadiusLaw
import SparseMean.Statement

/-!
# The binary-search implementation of the radius crossing mechanism

This file instantiates `SparseMean.Bit.LevelHyp` (from `RadiusLaw.lean`) for the crossing score
`Γ x j = crossScore (f x) b j` of a profile `f`, computed by binary search over approximate
profile values. It formalizes the paragraph of `sections/sparse_mean/numerical_implementation.tex`,
lines 363–386 (see also `DEFICIT.md`, §5.6).

## Setting (`ProfileHyp`)

A data type `D` with adjacency `Adj`, indices `j ≤ J`, exact profile values `f x j : ℝ` and
approximate values `g x j : ℚ`, with
* (P1) sensitivity `|f x j - f x' j| ≤ 1` for adjacent `x, x'`;
* (P2) approximate monotonicity `f x j' ≤ f x j + δ` for `j ≤ j' ≤ J`;
* (P3) range `0 ≤ f x j ≤ n`;
* the evaluation error `|g x j - f x j| ≤ γ`.

## Construction

* `bsearch t lo hi` halves `[lo, hi]` with the test `t`. On every input (monotone or not) its
  output `r` satisfies: `r = 0` or the test fails at `r - 1`, and `r = hi` or the test holds at
  `r` (`bsearch_spec`).
* `firstBelow g s J` searches `[0, J+1]` with the test `g j ≤ s`, and `firstStrictBelow g s J`
  with the test `g j < s` (`J+1` means "the test fails at `J`").
* `radiusSet g b J L x l` is the interval `firstBelow (g x) (b + l/8) J ≤ j ≤
  firstStrictBelow (g x) (b - l/8) J` for `l < L`, and `univ` for `l = L`.

## Main results

* `firstBelow_ge`, `firstBelow_lt`, `firstStrictBelow_ge`, `firstStrictBelow_lt`: the search
  sandwich with slack `γ + δ`.
* `crossScore_le_iff`, `crossScore_sublevel`: for `s ≥ 0`,
  `{j | Γ j ≤ s} = {j | f j ≤ b + s} ∩ {j | j = 0 ∨ b - s ≤ f (j-1)}`.
* `radiusScore_sens`, `radiusScore_nonneg`, `radiusScore_le`: sensitivity `1`, range
  `[0, n + |b|]`.
* `radiusLevelHyp`: a `LevelHyp` instance with sensitivity `Δ = 1` and set tolerance `γH` for any
  `γH` with `γ + δ ≤ 2 γH` (the sets are sandwiched between `{Γ ≤ l/8 - (γ+δ)}` and
  `{Γ ≤ l/8 + (γ+δ)}`).
* `radiusImpl_dp`, `radiusImpl_le_exact`, `exact_le_radiusImpl`: with `γ + δ ≤ 1/16`, the law is
  `(9a/4 + 4τ, 0)`-differentially private and pointwise within `e^{±(2τ + a/4)}` of the exact
  crossing law; `exactProb_eq_expMass` identifies the exact law with
  `expMass (crossScore …) (ε/4/2)` (the shape of `coarseMass`) for `a = ε/8`.
-/

open Finset

namespace SparseMean.Bit

/-! ### Binary search -/

/-- Binary search on `[lo, hi]` with the test `t`: halve the interval, keep the left half if the
test holds at the midpoint and the right half otherwise. -/
def bsearch (t : ℕ → Bool) (lo hi : ℕ) : ℕ :=
  if h : lo < hi then
    if t ((lo + hi) / 2) then bsearch t lo ((lo + hi) / 2)
    else bsearch t ((lo + hi) / 2 + 1) hi
  else hi
termination_by hi - lo
decreasing_by all_goals omega

/-- The invariant of `bsearch`, with `top` the value meaning "the test never holds". -/
def SearchOK (t : ℕ → Bool) (top lo hi r : ℕ) : Prop :=
  lo ≤ r ∧ r ≤ hi ∧ (r = 0 ∨ t (r - 1) = false) ∧ (r = top ∨ t r = true)

lemma searchOK_left (t : ℕ → Bool) (top lo hi r : ℕ) (hlt : lo < hi)
    (h : SearchOK t top lo ((lo + hi) / 2) r) : SearchOK t top lo hi r := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, by omega, h3, h4⟩

lemma searchOK_right (t : ℕ → Bool) (top lo hi r : ℕ)
    (h : SearchOK t top ((lo + hi) / 2 + 1) hi r) : SearchOK t top lo hi r := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by omega, h2, h3, h4⟩

/-- Correctness of `bsearch` for an arbitrary (not necessarily monotone) test. -/
theorem bsearch_spec (t : ℕ → Bool) (top : ℕ) :
    ∀ k lo hi, hi - lo = k → lo ≤ hi → (lo = 0 ∨ t (lo - 1) = false) →
      (hi = top ∨ t hi = true) → SearchOK t top lo hi (bsearch t lo hi) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro lo hi hk hle hlo hhi
    rw [bsearch]
    split_ifs with hlt ht
    · refine searchOK_left t top lo hi _ hlt ?_
      exact ih ((lo + hi) / 2 - lo) (by omega) lo ((lo + hi) / 2) rfl (by omega) hlo
        (Or.inr ht)
    · refine searchOK_right t top lo hi _ ?_
      refine ih (hi - ((lo + hi) / 2 + 1)) (by omega) ((lo + hi) / 2 + 1) hi rfl (by omega)
        ?_ hhi
      right
      simpa using ht
    · have heq : lo = hi := by omega
      subst heq
      exact ⟨le_refl _, le_refl _, hlo, hhi⟩

/-- The first index of `[0, J]` at which `g j ≤ s`, found by binary search (`J + 1` if the test
fails at `J`). -/
def firstBelow (g : ℕ → ℚ) (s : ℚ) (J : ℕ) : ℕ :=
  bsearch (fun j => decide (g j ≤ s)) 0 (J + 1)

/-- The first index of `[0, J]` at which `g j < s`, found by binary search (`J + 1` if the test
fails at `J`). -/
def firstStrictBelow (g : ℕ → ℚ) (s : ℚ) (J : ℕ) : ℕ :=
  bsearch (fun j => decide (g j < s)) 0 (J + 1)

lemma firstBelow_spec (g : ℕ → ℚ) (s : ℚ) (J : ℕ) :
    SearchOK (fun j => decide (g j ≤ s)) (J + 1) 0 (J + 1) (firstBelow g s J) :=
  bsearch_spec _ _ _ 0 (J + 1) rfl (Nat.zero_le _) (Or.inl rfl) (Or.inl rfl)

lemma firstStrictBelow_spec (g : ℕ → ℚ) (s : ℚ) (J : ℕ) :
    SearchOK (fun j => decide (g j < s)) (J + 1) 0 (J + 1) (firstStrictBelow g s J) :=
  bsearch_spec _ _ _ 0 (J + 1) rfl (Nat.zero_le _) (Or.inl rfl) (Or.inl rfl)

/-! ### The search sandwich -/

section Sandwich

variable {f : ℕ → ℝ} {g : ℕ → ℚ} {J : ℕ} {γ δ : ℝ}

/-- At or after `firstBelow`, the exact profile is at most `s + γ + δ`. -/
theorem firstBelow_ge (hmono : ∀ j j', j ≤ j' → j' ≤ J → f j' ≤ f j + δ)
    (happrox : ∀ j, j ≤ J → |(g j : ℝ) - f j| ≤ γ) (s : ℚ) {j : ℕ} (hjJ : j ≤ J)
    (hj : firstBelow g s J ≤ j) : f j ≤ s + γ + δ := by
  obtain ⟨-, -, -, h4⟩ := firstBelow_spec g s J
  set p := firstBelow g s J
  rcases h4 with h4 | h4
  · omega
  · have hgp : (g p : ℝ) ≤ s := by exact_mod_cast of_decide_eq_true h4
    have hpJ : p ≤ J := by omega
    have h1 := (abs_le.mp (happrox p hpJ)).1
    have h2 := hmono p j hj hjJ
    linarith

/-- Before `firstBelow`, the exact profile is more than `s - γ - δ`. -/
theorem firstBelow_lt (hmono : ∀ j j', j ≤ j' → j' ≤ J → f j' ≤ f j + δ)
    (happrox : ∀ j, j ≤ J → |(g j : ℝ) - f j| ≤ γ) (s : ℚ) {j : ℕ}
    (hj : j < firstBelow g s J) : (s : ℝ) - γ - δ < f j := by
  obtain ⟨-, h2, h3, -⟩ := firstBelow_spec g s J
  set p := firstBelow g s J
  rcases h3 with h3 | h3
  · omega
  · have hgp : (s : ℝ) < g (p - 1) := by
      have : ¬ g (p - 1) ≤ s := of_decide_eq_false h3
      exact_mod_cast not_le.mp this
    have hpJ : p - 1 ≤ J := by omega
    have h1 := (abs_le.mp (happrox (p - 1) hpJ)).2
    have h2 := hmono j (p - 1) (by omega) hpJ
    linarith

/-- At or after `firstStrictBelow`, the exact profile is less than `s + γ + δ`. -/
theorem firstStrictBelow_ge (hmono : ∀ j j', j ≤ j' → j' ≤ J → f j' ≤ f j + δ)
    (happrox : ∀ j, j ≤ J → |(g j : ℝ) - f j| ≤ γ) (s : ℚ) {j : ℕ} (hjJ : j ≤ J)
    (hj : firstStrictBelow g s J ≤ j) : f j < s + γ + δ := by
  obtain ⟨-, -, -, h4⟩ := firstStrictBelow_spec g s J
  set p := firstStrictBelow g s J
  rcases h4 with h4 | h4
  · omega
  · have hgp : (g p : ℝ) < s := by exact_mod_cast of_decide_eq_true h4
    have hpJ : p ≤ J := by omega
    have h1 := (abs_le.mp (happrox p hpJ)).1
    have h2 := hmono p j hj hjJ
    linarith

/-- Before `firstStrictBelow`, the exact profile is at least `s - γ - δ`. -/
theorem firstStrictBelow_lt (hmono : ∀ j j', j ≤ j' → j' ≤ J → f j' ≤ f j + δ)
    (happrox : ∀ j, j ≤ J → |(g j : ℝ) - f j| ≤ γ) (s : ℚ) {j : ℕ}
    (hj : j < firstStrictBelow g s J) : (s : ℝ) - γ - δ ≤ f j := by
  obtain ⟨-, h2, h3, -⟩ := firstStrictBelow_spec g s J
  set p := firstStrictBelow g s J
  rcases h3 with h3 | h3
  · omega
  · have hgp : (s : ℝ) ≤ g (p - 1) := by
      have : ¬ g (p - 1) < s := of_decide_eq_false h3
      exact_mod_cast not_lt.mp this
    have hpJ : p - 1 ≤ J := by omega
    have h1 := (abs_le.mp (happrox (p - 1) hpJ)).2
    have h2 := hmono j (p - 1) (by omega) hpJ
    linarith

end Sandwich

/-! ### Sublevel sets of the crossing score -/

/-- A crossing score at most `s` bounds both one-sided crossings (for every `s`). -/
lemma crossScore_le_imp (f : ℕ → ℝ) (b s : ℝ) (j : ℕ) (h : crossScore f b j ≤ s) :
    f j ≤ b + s ∧ (j = 0 ∨ b - s ≤ f (j - 1)) := by
  unfold crossScore at h
  split_ifs at h with hj
  · subst hj
    have := (max_le_iff.mp h).1
    exact ⟨by linarith, Or.inl rfl⟩
  · have h1 := (max_le_iff.mp h).1
    have h2 := (max_le_iff.mp h1).1
    have h3 := (max_le_iff.mp h1).2
    exact ⟨by linarith, Or.inr (by linarith)⟩

/-- The converse, for `s ≥ 0`. -/
lemma crossScore_le_of (f : ℕ → ℝ) (b s : ℝ) (hs : 0 ≤ s) (j : ℕ)
    (h1 : f j ≤ b + s) (h2 : j = 0 ∨ b - s ≤ f (j - 1)) : crossScore f b j ≤ s := by
  unfold crossScore
  split_ifs with hj
  · subst hj
    exact max_le (by linarith) hs
  · have h2' : b - s ≤ f (j - 1) := h2.resolve_left hj
    exact max_le (max_le (by linarith) (by linarith)) hs

/-- For `s ≥ 0`: `Γ j ≤ s ↔ f j ≤ b + s ∧ (j = 0 ∨ b - s ≤ f (j - 1))`. -/
theorem crossScore_le_iff (f : ℕ → ℝ) (b s : ℝ) (hs : 0 ≤ s) (j : ℕ) :
    crossScore f b j ≤ s ↔ f j ≤ b + s ∧ (j = 0 ∨ b - s ≤ f (j - 1)) :=
  ⟨crossScore_le_imp f b s j, fun h => crossScore_le_of f b s hs j h.1 h.2⟩

/-- The sublevel set of the crossing score is the intersection of two (approximate) intervals. -/
theorem crossScore_sublevel (f : ℕ → ℝ) (b s : ℝ) (hs : 0 ≤ s) :
    {j : ℕ | crossScore f b j ≤ s} = {j | f j ≤ b + s} ∩ {j | j = 0 ∨ b - s ≤ f (j - 1)} := by
  ext j
  exact crossScore_le_iff f b s hs j

lemma crossScore_nonneg (f : ℕ → ℝ) (b : ℝ) (j : ℕ) : 0 ≤ crossScore f b j := by
  unfold crossScore
  split_ifs
  · exact le_max_right _ _
  · exact le_max_right _ _

/-! ### The profile hypotheses and the score -/

section Profile

variable {D : Type*}

/-- The hypotheses (P1)–(P3) on the exact profile `f` and the evaluation error of `g`. -/
structure ProfileHyp (Adj : D → D → Prop) (J : ℕ) (n δ γ : ℝ) (f : D → ℕ → ℝ)
    (g : D → ℕ → ℚ) : Prop where
  sens : ∀ x x', Adj x x' → ∀ j, j ≤ J → |f x j - f x' j| ≤ 1
  mono : ∀ x j j', j ≤ j' → j' ≤ J → f x j' ≤ f x j + δ
  nonneg : ∀ x j, j ≤ J → 0 ≤ f x j
  le_n : ∀ x j, j ≤ J → f x j ≤ n
  approx : ∀ x j, j ≤ J → |(g x j : ℝ) - f x j| ≤ γ
  δ_nonneg : 0 ≤ δ
  γ_nonneg : 0 ≤ γ

/-- The crossing score `Γ x j = crossScore (f x) b j` on the indices `Fin (J + 1)`. -/
noncomputable def radiusScore {J : ℕ} (f : D → ℕ → ℝ) (b : ℚ) (x : D) (j : Fin (J + 1)) : ℝ :=
  crossScore (fun i => f x i) b j

/-- The approximate sublevel set at level `l/8`: the interval
`firstBelow (g x) (b + l/8) J ≤ j ≤ firstStrictBelow (g x) (b - l/8) J`, and `univ` at the top
level `l = L`. -/
def radiusSet (g : D → ℕ → ℚ) (b : ℚ) (J L : ℕ) (x : D) (l : Fin (L + 1)) :
    Finset (Fin (J + 1)) :=
  if l = Fin.last L then univ
  else univ.filter fun j =>
    firstBelow (g x) (b + ((l : ℕ) : ℚ) / 8) J ≤ (j : ℕ) ∧
      (j : ℕ) ≤ firstStrictBelow (g x) (b - ((l : ℕ) : ℚ) / 8) J

variable {Adj : D → D → Prop} {J : ℕ} {n δ γ : ℝ} {f : D → ℕ → ℝ} {g : D → ℕ → ℚ}

lemma abs_max_zero_sub_le (u v : ℝ) : |max u 0 - max v 0| ≤ |u - v| := by
  have := abs_max_sub_max_le_max u 0 v 0
  simpa using this

/-- Sensitivity `1` of the crossing score, from (P1). -/
theorem radiusScore_sens (hP : ProfileHyp Adj J n δ γ f g) (b : ℚ) {x x' : D} (hadj : Adj x x')
    (j : Fin (J + 1)) : |radiusScore f b x j - radiusScore f b x' j| ≤ 1 := by
  have hj := Nat.lt_succ_iff.mp j.isLt
  unfold radiusScore crossScore
  split_ifs with h0
  · refine (abs_max_zero_sub_le _ _).trans ?_
    have := hP.sens x x' hadj 0 (Nat.zero_le _)
    simpa using this
  · refine (abs_max_zero_sub_le _ _).trans ((abs_max_sub_max_le_max _ _ _ _).trans ?_)
    refine max_le ?_ ?_
    · have := hP.sens x x' hadj j hj
      simpa using this
    · have := hP.sens x x' hadj ((j : ℕ) - 1) (by omega)
      rw [abs_sub_comm] at this
      have heq : (b : ℝ) - f x ((j : ℕ) - 1) - ((b : ℝ) - f x' ((j : ℕ) - 1)) =
          f x' ((j : ℕ) - 1) - f x ((j : ℕ) - 1) := by ring
      rw [heq]
      exact this

theorem radiusScore_nonneg (b : ℚ) (x : D) (j : Fin (J + 1)) : 0 ≤ radiusScore f b x j :=
  crossScore_nonneg _ _ _

/-- Range of the crossing score, from (P3). -/
theorem radiusScore_le (hP : ProfileHyp Adj J n δ γ f g) (b : ℚ) (x : D) (j : Fin (J + 1)) :
    radiusScore f b x j ≤ n + |(b : ℝ)| := by
  have hj := Nat.lt_succ_iff.mp j.isLt
  have hn : 0 ≤ n := (hP.nonneg x 0 (Nat.zero_le _)).trans (hP.le_n x 0 (Nat.zero_le _))
  have hb1 := le_abs_self (b : ℝ)
  have hb2 := neg_abs_le (b : ℝ)
  have hab := abs_nonneg (b : ℝ)
  unfold radiusScore crossScore
  split_ifs with h0
  · have := hP.le_n x 0 (Nat.zero_le _)
    exact max_le (by linarith) (by linarith)
  · have h1 := hP.le_n x j hj
    have h2 := hP.nonneg x ((j : ℕ) - 1) (by omega)
    exact max_le (max_le (by linarith) (by linarith)) (by linarith)

/-! ### The level-set sandwich -/

lemma cast_add_level (b : ℚ) (l : ℕ) : (((b + (l : ℚ) / 8 : ℚ)) : ℝ) = (b : ℝ) + (l : ℝ) / 8 := by
  push_cast
  ring

lemma cast_sub_level (b : ℚ) (l : ℕ) : (((b - (l : ℚ) / 8 : ℚ)) : ℝ) = (b : ℝ) - (l : ℝ) / 8 := by
  push_cast
  ring

lemma mem_radiusSet_of_ne {b : ℚ} {L : ℕ} {x : D} {l : Fin (L + 1)} (hl : l ≠ Fin.last L)
    {j : Fin (J + 1)} :
    j ∈ radiusSet g b J L x l ↔
      firstBelow (g x) (b + ((l : ℕ) : ℚ) / 8) J ≤ (j : ℕ) ∧
        (j : ℕ) ≤ firstStrictBelow (g x) (b - ((l : ℕ) : ℚ) / 8) J := by
  simp [radiusSet, hl]

/-- Membership in the approximate set bounds the score by `l/8 + (γ + δ)`. -/
theorem radiusSet_sub_hi (hP : ProfileHyp Adj J n δ γ f g) (b : ℚ) {L : ℕ}
    (hL : n + |(b : ℝ)| ≤ (L : ℝ) / 8) (x : D) (l : Fin (L + 1)) (j : Fin (J + 1))
    (hj : j ∈ radiusSet g b J L x l) :
    radiusScore f b x j ≤ ((l : ℕ) : ℝ) / 8 + (γ + δ) := by
  have hγ := hP.γ_nonneg
  have hδ := hP.δ_nonneg
  by_cases hl : l = Fin.last L
  · subst hl
    have := radiusScore_le hP b x j
    simp only [Fin.val_last]
    linarith
  · obtain ⟨h1, h2⟩ := (mem_radiusSet_of_ne hl).mp hj
    have hjJ := Nat.lt_succ_iff.mp j.isLt
    have hf := firstBelow_ge (hP.mono x) (hP.approx x) _ hjJ h1
    rw [cast_add_level] at hf
    refine crossScore_le_of _ _ _ (by positivity) _ (by linarith) ?_
    by_cases h0 : (j : ℕ) = 0
    · exact Or.inl h0
    · right
      have hf' := firstStrictBelow_lt (hP.mono x) (hP.approx x) (b - ((l : ℕ) : ℚ) / 8)
        (j := (j : ℕ) - 1) (by omega)
      rw [cast_sub_level] at hf'
      linarith

/-- A score at most `l/8 - (γ + δ)` forces membership in the approximate set. -/
theorem radiusSet_sub_lo (hP : ProfileHyp Adj J n δ γ f g) (b : ℚ) {L : ℕ} (x : D)
    (l : Fin (L + 1)) (j : Fin (J + 1))
    (hj : radiusScore f b x j ≤ ((l : ℕ) : ℝ) / 8 - (γ + δ)) :
    j ∈ radiusSet g b J L x l := by
  by_cases hl : l = Fin.last L
  · simp [radiusSet, hl]
  · rw [mem_radiusSet_of_ne hl]
    have hjJ := Nat.lt_succ_iff.mp j.isLt
    obtain ⟨hs1, hs2⟩ := crossScore_le_imp _ _ _ _ hj
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have := firstBelow_lt (hP.mono x) (hP.approx x) (b + ((l : ℕ) : ℚ) / 8)
        (not_le.mp hlt)
      rw [cast_add_level] at this
      linarith
    · by_contra hlt
      have h0 : (j : ℕ) ≠ 0 := by omega
      have hs2' := hs2.resolve_left h0
      have := firstStrictBelow_ge (hP.mono x) (hP.approx x) (b - ((l : ℕ) : ℚ) / 8)
        (j := (j : ℕ) - 1) (by omega) (by omega)
      rw [cast_sub_level] at this
      linarith

/-! ### The `LevelHyp` instance -/

/-- The binary-search implementation satisfies the hypotheses of `RadiusLaw.lean`, with
sensitivity `Δ = 1` and any set tolerance `γH` with `γ + δ ≤ 2 γH`. -/
theorem radiusLevelHyp (hP : ProfileHyp Adj J n δ γ f g) (b : ℚ) {L : ℕ}
    (hL : n + |(b : ℝ)| ≤ (L : ℝ) / 8) {a τ γH : ℝ} (ha : 0 < a) (hτ : 0 ≤ τ)
    (hγH : γ + δ ≤ 2 * γH) {ĉ : D → Fin (L + 1) → ℝ}
    (hlo : ∀ x (l : Fin (L + 1)), Real.exp (-τ) * levelWeight a L l ≤ ĉ x l)
    (hhi : ∀ x (l : Fin (L + 1)), ĉ x l ≤ Real.exp τ * levelWeight a L l) :
    LevelHyp Adj L a γH τ 1 (radiusScore f b) ĉ (radiusSet g b J L) where
  a_pos := ha
  γ_nonneg := by
    have := hP.γ_nonneg
    have := hP.δ_nonneg
    linarith
  τ_nonneg := hτ
  score_nonneg := radiusScore_nonneg b
  score_le x j := (radiusScore_le hP b x j).trans hL
  sens _ _ hadj j := radiusScore_sens hP b hadj j
  weight_lo := hlo
  weight_hi := hhi
  sub_lo x l j hj := radiusSet_sub_lo hP b x l j (by linarith)
  sub_hi x l j hj := (radiusSet_sub_hi hP b hL x l j hj).trans (by linarith)
  top x := by simp [radiusSet]

/-- The top level `L = 8 ⌈n + |b|⌉₊` satisfies the range condition `n + |b| ≤ L/8`. -/
lemma topLevel_ok (n : ℝ) (b : ℚ) :
    n + |(b : ℝ)| ≤ ((8 * ⌈n + |(b : ℝ)|⌉₊ : ℕ) : ℝ) / 8 := by
  have := Nat.le_ceil (n + |(b : ℝ)|)
  push_cast
  linarith

/-! ### Privacy and accuracy for `γ + δ ≤ 1/16` -/

lemma ceil_nine : ⌈(8 : ℝ) * (1 + 4 * (1 / 32))⌉₊ = 9 := by
  have : (8 : ℝ) * (1 + 4 * (1 / 32)) = ((9 : ℕ) : ℝ) := by norm_num
  rw [this, Nat.ceil_natCast]

section Final

variable (hP : ProfileHyp Adj J n δ γ f g) (b : ℚ) {L : ℕ}
  (hL : n + |(b : ℝ)| ≤ (L : ℝ) / 8) {a τ : ℝ} (ha : 0 < a) (hτ : 0 ≤ τ)
  (hγδ : γ + δ ≤ 1 / 16) {ĉ : D → Fin (L + 1) → ℝ}
  (hlo : ∀ x (l : Fin (L + 1)), Real.exp (-τ) * levelWeight a L l ≤ ĉ x l)
  (hhi : ∀ x (l : Fin (L + 1)), ĉ x l ≤ Real.exp τ * levelWeight a L l)
include hP hL ha hτ hγδ hlo hhi

/-- The instance with tolerance `γH = 1/32`. -/
theorem radiusLevelHyp' :
    LevelHyp Adj L a (1 / 32) τ 1 (radiusScore f b) ĉ (radiusSet g b J L) :=
  radiusLevelHyp hP b hL ha hτ (by linarith) hlo hhi

/-- **Privacy.** With `γ + δ ≤ 1/16`, the binary-search implementation is
`(9a/4 + 4τ, 0)`-differentially private (`a = ε/8` gives `9ε/32 + 4τ`). -/
theorem radiusImpl_dp :
    Cslib.Privacy.DifferentiallyPrivate Adj
      (fun x => implLaw (radiusLevelHyp' hP b hL ha hτ hγδ hlo hhi) x)
      (9 * a / 4 + 4 * τ) 0 := by
  have := (radiusLevelHyp' hP b hL ha hτ hγδ hlo hhi).implLaw_dp
  rw [ceil_nine] at this
  have heq : a * ((9 : ℕ) : ℝ) / 4 + 4 * τ = 9 * a / 4 + 4 * τ := by
    push_cast
    ring
  rw [heq] at this
  exact this

/-- **Accuracy, upper bound.** With `γ + δ ≤ 1/16`,
`P x j ≤ e^{2τ + a/4} e^{-a Γ x j} / ∑_{j'} e^{-a Γ x j'}`. -/
theorem radiusImpl_le_exact (x : D) (j : Fin (J + 1)) :
    implProb ĉ (radiusSet g b J L) x j ≤
      Real.exp (2 * τ + a / 4) * exactProb a (radiusScore f b) x j := by
  have := (radiusLevelHyp' hP b hL ha hτ hγδ hlo hhi).implProb_le_exact x j
  have heq : 2 * τ + a * (4 * (1 / 32 : ℝ) + 1 / 8) = 2 * τ + a / 4 := by ring
  rw [heq] at this
  exact this

/-- **Accuracy, lower bound.** With `γ + δ ≤ 1/16`,
`e^{-(2τ + a/4)} e^{-a Γ x j} / ∑_{j'} e^{-a Γ x j'} ≤ P x j`. -/
theorem exact_le_radiusImpl (x : D) (j : Fin (J + 1)) :
    Real.exp (-(2 * τ + a / 4)) * exactProb a (radiusScore f b) x j ≤
      implProb ĉ (radiusSet g b J L) x j := by
  have := (radiusLevelHyp' hP b hL ha hτ hγδ hlo hhi).exact_le_implProb x j
  have heq : 2 * τ + a * (4 * (1 / 32 : ℝ) + 1 / 8) = 2 * τ + a / 4 := by ring
  rw [heq] at this
  exact this

end Final

/-- With `a = ε/8`, the exact law is the crossing law `expMass (crossScore …) (ε/4/2)` of
`coarseMass`. -/
theorem exactProb_eq_expMass (f : D → ℕ → ℝ) (b : ℚ) (ε : ℝ) (x : D) (j : Fin (J + 1)) :
    exactProb (ε / 8) (radiusScore f b) x j =
      expMass (fun i : Fin (J + 1) => crossScore (fun i => f x i) b i) (ε / 4 / 2) j := by
  have h8 : ε / 4 / 2 = ε / 8 := by ring
  simp only [exactProb, expMass, radiusScore, h8, neg_mul]

end Profile

end SparseMean.Bit
