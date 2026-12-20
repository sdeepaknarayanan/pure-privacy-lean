import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Basic.Real.Basic

/-!
# The binary search for the deficit, abstracted from the solver

`SparseMean/Bit/DEFICIT.md` §4.2 and Lemma B (§3.5). The unknown is a real `σ ∈ [0, n]`. The
search only sees a deterministic test `test : ℚ → Bool` with two properties, (a) and (b) of §4.1:
* (a) on `[0, n]`, every threshold `T > σ` passes;
* (b) on `[0, n]`, every passing threshold has `σ ≤ T + Δ`.

`bsearchLH test n steps` returns the final pair `(T_lo, T_hi)`:
* if `test n` fails, `(n, n)`;
* if `test 0` passes, `(0, 0)`;
* otherwise it starts from `(0, n)`, keeps `T_lo` failing and `T_hi` passing, and halves `steps`
  times at the midpoint.

`bsearch test n steps` is its upper end `T_hi`. All functions are plain computable recursions on
`ℚ × ℚ`.

Main results:
* `bloop_invariant`: the loop invariants (failing `lo`, passing `hi`, `lo < hi`,
  `hi - lo = n / 2^i`, both ends in `[0, n]`);
* `bsearch_spec`: `|T̂ - σ| ≤ n / 2^steps + Δ`;
* `bsearch_spec_gamma`: with `steps = Nat.clog 2 ⌈2n/γ⌉₊`, `|T̂ - σ| ≤ γ/2 + Δ`;
* `bsearchLH_spec`, `bsearchLH_bounds`: the low-ball version (Lemma B).
-/

namespace SparseMean.Deficit

/-- One halving step: test the midpoint and keep the half whose ends still fail and pass. -/
def bstep (test : ℚ → Bool) (p : ℚ × ℚ) : ℚ × ℚ :=
  if test ((p.1 + p.2) / 2) then (p.1, (p.1 + p.2) / 2) else ((p.1 + p.2) / 2, p.2)

/-- `k` halving steps. -/
def bloop (test : ℚ → Bool) : ℕ → ℚ × ℚ → ℚ × ℚ
  | 0, p => p
  | k + 1, p => bloop test k (bstep test p)

/-- The search returning the final pair `(T_lo, T_hi)`. -/
def bsearchLH (test : ℚ → Bool) (n : ℕ) (steps : ℕ) : ℚ × ℚ :=
  if test (n : ℚ) then
    if test 0 then (0, 0) else bloop test steps (0, n)
  else ((n : ℚ), (n : ℚ))

/-- The search output `T̂ = T_hi`. -/
def bsearch (test : ℚ → Bool) (n : ℕ) (steps : ℕ) : ℚ :=
  (bsearchLH test n steps).2

/-- The number of halvings for target accuracy `γ`: `⌈log₂ ⌈2n/γ⌉₊⌉`. -/
def bsearchSteps (n : ℕ) (γ : ℚ) : ℕ :=
  Nat.clog 2 ⌈2 * (n : ℚ) / γ⌉₊

/-! ### The loop invariants -/

theorem bstep_invariant (test : ℚ → Bool) (p : ℚ × ℚ) (hlo : test p.1 = false)
    (hhi : test p.2 = true) (hlt : p.1 < p.2) :
    test (bstep test p).1 = false ∧ test (bstep test p).2 = true ∧
      (bstep test p).1 < (bstep test p).2 ∧
      (bstep test p).2 - (bstep test p).1 = (p.2 - p.1) / 2 ∧
      p.1 ≤ (bstep test p).1 ∧ (bstep test p).2 ≤ p.2 := by
  unfold bstep
  by_cases hm : test ((p.1 + p.2) / 2) = true
  · rw [ite_eq_left hm]
    refine ⟨hlo, hm, by linarith, by ring, le_rfl, by linarith⟩
  · rw [ite_eq_right hm]
    refine ⟨by simpa using hm, hhi, by linarith, by ring, by linarith, le_rfl⟩

theorem bloop_invariant_aux (test : ℚ → Bool) (k : ℕ) (p : ℚ × ℚ) (hlo : test p.1 = false)
    (hhi : test p.2 = true) (hlt : p.1 < p.2) :
    test (bloop test k p).1 = false ∧ test (bloop test k p).2 = true ∧
      (bloop test k p).1 < (bloop test k p).2 ∧
      (bloop test k p).2 - (bloop test k p).1 = (p.2 - p.1) / 2 ^ k ∧
      p.1 ≤ (bloop test k p).1 ∧ (bloop test k p).2 ≤ p.2 := by
  induction k generalizing p with
  | zero => exact ⟨hlo, hhi, hlt, by simp [bloop], le_rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := bstep_invariant test p hlo hhi hlt
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := ih (bstep test p) h1 h2 h3
    refine ⟨g1, g2, g3, ?_, le_trans h5 g5, le_trans g6 h6⟩
    simp only [bloop]
    rw [g4, h4, pow_succ]
    field_simp

/-- Theorem 1: the invariants after `i` halvings from `(0, n)`, when `test 0` fails and `test n`
passes. -/
theorem bloop_invariant (test : ℚ → Bool) (n : ℕ) (i : ℕ) (h0 : test 0 = false)
    (hn : test (n : ℚ) = true) :
    test (bloop test i (0, n)).1 = false ∧ test (bloop test i (0, n)).2 = true ∧
      (bloop test i (0, n)).1 < (bloop test i (0, n)).2 ∧
      (bloop test i (0, n)).2 - (bloop test i (0, n)).1 = (n : ℚ) / 2 ^ i ∧
      0 ≤ (bloop test i (0, n)).1 ∧ (bloop test i (0, n)).2 ≤ (n : ℚ) := by
  have hpos : (0 : ℚ) < n := by
    rcases (Nat.cast_nonneg n : (0 : ℚ) ≤ n).lt_or_eq with h | h
    · exact h
    · rw [← h] at hn; rw [hn] at h0; exact absurd h0 (by decide)
  have := bloop_invariant_aux test i (0, n) h0 hn hpos
  simpa using this

/-! ### The low-ball version (Lemma B) -/

/-- Lemma B, combinatorial part: if `test n` passes, the final `T_hi` passes, both ends lie in
`[0, n]` with `T_lo ≤ T_hi`, and either `T_lo = T_hi = 0` or `T_lo` fails and
`T_hi - T_lo ≤ n / 2^steps`. -/
theorem bsearchLH_spec (test : ℚ → Bool) (n : ℕ) (steps : ℕ) (hn : test (n : ℚ) = true) :
    test (bsearchLH test n steps).2 = true ∧
      0 ≤ (bsearchLH test n steps).1 ∧
      (bsearchLH test n steps).1 ≤ (bsearchLH test n steps).2 ∧
      (bsearchLH test n steps).2 ≤ (n : ℚ) ∧
      (((bsearchLH test n steps).1 = 0 ∧ (bsearchLH test n steps).2 = 0) ∨
        (test (bsearchLH test n steps).1 = false ∧
          (bsearchLH test n steps).2 - (bsearchLH test n steps).1 ≤ (n : ℚ) / 2 ^ steps)) := by
  unfold bsearchLH
  by_cases h0 : test 0 = true
  · rw [ite_eq_left hn, ite_eq_left h0]
    exact ⟨h0, le_rfl, le_rfl, Nat.cast_nonneg n, Or.inl ⟨rfl, rfl⟩⟩
  · have h0' : test 0 = false := by simpa using h0
    rw [ite_eq_left hn, ite_eq_right h0]
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := bloop_invariant test n steps h0' hn
    exact ⟨g2, g5, g3.le, g6, Or.inr ⟨g1, g4.le⟩⟩

/-- Lemma B under (a) and (b): if `test n` passes, then `T_lo ≤ σ ≤ T_hi + Δ` and
`T_hi - T_lo ≤ n / 2^steps`. -/
theorem bsearchLH_bounds (test : ℚ → Bool) (n : ℕ) (steps : ℕ) (σ Δ : ℝ) (hσ0 : 0 ≤ σ)
    (ha : ∀ T : ℚ, 0 ≤ T → T ≤ (n : ℚ) → σ < (T : ℝ) → test T = true)
    (hb : ∀ T : ℚ, 0 ≤ T → T ≤ (n : ℚ) → test T = true → σ ≤ (T : ℝ) + Δ)
    (hn : test (n : ℚ) = true) :
    ((bsearchLH test n steps).1 : ℝ) ≤ σ ∧
      σ ≤ ((bsearchLH test n steps).2 : ℝ) + Δ ∧
      (bsearchLH test n steps).2 - (bsearchLH test n steps).1 ≤ (n : ℚ) / 2 ^ steps := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := bsearchLH_spec test n steps hn
  refine ⟨?_, hb _ (g2.trans g3) g4 g1, ?_⟩
  · rcases g5 with ⟨e1, -⟩ | ⟨f1, -⟩
    · rw [e1]; simpa using hσ0
    · by_contra hlt
      have := ha _ g2 (g3.trans g4) (not_le.1 hlt)
      rw [f1] at this; exact absurd this (by decide)
  · rcases g5 with ⟨e1, e2⟩ | ⟨-, f2⟩
    · rw [e1, e2]; simp only [sub_self]; positivity
    · exact f2

/-! ### Error of the search -/

/-- Theorem 2: `|T̂ - σ| ≤ n / 2^steps + Δ`. -/
theorem bsearch_spec (test : ℚ → Bool) (n : ℕ) (steps : ℕ) (σ Δ : ℝ) (hσ0 : 0 ≤ σ)
    (hσn : σ ≤ n) (hΔ : 0 ≤ Δ)
    (ha : ∀ T : ℚ, 0 ≤ T → T ≤ (n : ℚ) → σ < (T : ℝ) → test T = true)
    (hb : ∀ T : ℚ, 0 ≤ T → T ≤ (n : ℚ) → test T = true → σ ≤ (T : ℝ) + Δ) :
    |((bsearch test n steps : ℚ) : ℝ) - σ| ≤ (n : ℝ) / 2 ^ steps + Δ := by
  have hq : (0 : ℝ) ≤ (n : ℝ) / 2 ^ steps := by positivity
  by_cases hn : test (n : ℚ) = true
  · obtain ⟨hlo, hhi, hgap⟩ := bsearchLH_bounds test n steps σ Δ hσ0 ha hb hn
    have hgap' : ((bsearchLH test n steps).2 : ℝ) - ((bsearchLH test n steps).1 : ℝ) ≤
        (n : ℝ) / 2 ^ steps := by
      have := (Rat.cast_le (K := ℝ)).2 hgap
      rw [Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] at this
      exact this
    unfold bsearch
    rw [abs_le]
    constructor <;> linarith
  · have hge : (n : ℝ) ≤ σ := by
      by_contra hlt
      exact hn (ha _ (Nat.cast_nonneg n) le_rfl (by push_cast; exact not_le.1 hlt))
    have hout : bsearch test n steps = n := by
      have hn' : test (n : ℚ) = false := by simpa using hn
      simp [bsearch, bsearchLH, hn']
    rw [hout, show σ = n by linarith]
    push_cast
    simp only [sub_self, abs_zero]
    positivity

/-- `n / 2^(bsearchSteps n γ) ≤ γ / 2` for `γ > 0`. -/
theorem div_two_pow_bsearchSteps_le (n : ℕ) (γ : ℚ) (hγ : 0 < γ) :
    (n : ℚ) / 2 ^ bsearchSteps n γ ≤ γ / 2 := by
  have hpow : ⌈2 * (n : ℚ) / γ⌉₊ ≤ 2 ^ bsearchSteps n γ :=
    (Nat.clog_le_iff_le_pow (by norm_num)).1 le_rfl
  have h1 : 2 * (n : ℚ) / γ ≤ (2 : ℚ) ^ bsearchSteps n γ := by
    have := (Nat.le_ceil (2 * (n : ℚ) / γ)).trans (Nat.cast_le.2 hpow)
    simpa using this
  have hP : (0 : ℚ) < 2 ^ bsearchSteps n γ := by positivity
  rw [div_le_iff₀ hP]
  rw [div_le_iff₀ hγ] at h1
  nlinarith

/-- Theorem 2 with `steps = Nat.clog 2 ⌈2n/γ⌉₊`: `|T̂ - σ| ≤ γ/2 + Δ`. -/
theorem bsearch_spec_gamma (test : ℚ → Bool) (n : ℕ) (γ : ℚ) (hγ : 0 < γ) (σ Δ : ℝ)
    (hσ0 : 0 ≤ σ) (hσn : σ ≤ n) (hΔ : 0 ≤ Δ)
    (ha : ∀ T : ℚ, 0 ≤ T → T ≤ (n : ℚ) → σ < (T : ℝ) → test T = true)
    (hb : ∀ T : ℚ, 0 ≤ T → T ≤ (n : ℚ) → test T = true → σ ≤ (T : ℝ) + Δ) :
    |((bsearch test n (bsearchSteps n γ) : ℚ) : ℝ) - σ| ≤ (γ : ℝ) / 2 + Δ := by
  have h := bsearch_spec test n (bsearchSteps n γ) σ Δ hσ0 hσn hΔ ha hb
  have hq : ((n : ℝ) / 2 ^ bsearchSteps n γ) ≤ (γ : ℝ) / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 (div_two_pow_bsearchSteps_le n γ hγ)
    rw [Rat.cast_div, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] at this
    exact this
  linarith

end SparseMean.Deficit
