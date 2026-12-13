import SparseMean.Statement
import SparseMean.Psi
import SparseMean.Arith
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Rational stand-ins for the irrational constants of Algorithm 10.19

The bit-level algorithm (`numerical_implementation.tex`, lines 25–44) replaces the irrational
numbers of Algorithm 10.19 by rational upper bounds within a constant factor. This file gives
these rational numbers as plain computable functions of the rational parameters (only `ℕ`/`ℚ`
arithmetic, `Nat.sqrt`, `Nat.log`, `Nat.clog`, floors and ceilings), and proves their real bounds.

* `etaQ c α ∈ [η, 2η]` for `η = etaOf c α = c α / √(log(1/α))`;
* `psiQ x ∈ [ψ(x), 2ψ(x)]`;
* `sbarQ x ∈ [1 + x log(1/x), 1 + 2x log(1/x)]`;
* `delta0Q Crob x ∈ [C_rob ψ(7x), 2 C_rob ψ(7x)]`;
* `mQ CA d k β`, equal to `d` or a perfect square, at least `2 C_A (k log d + log(8/β))` when it is
  less than `d`, and at most `(48 C_A + 8)(k log d + log(1/β))`;
* `RbarQ R n d β ∈ [X + 1, X + 2]` for `X = R + 2√d + √(2 log(8n/β))`, so `RbarQ - 1` is an
  admissible `R̄` (`RbarOK`).

The logarithms are bracketed through `t = ⌊log₂ ⌊y⌋⌋` (`log2Floor`), which gives
`t log 2 ≤ log y < (t + 1) log 2`. For the additive bound on `√(2 log(8n/β))`, `log 2` is replaced
by the partial sum of `∑ 2^{-(i+1)}/(i+1)` with `⌊log₂ t⌋ + 7` terms (`ln2Hi`), and `t` is
computed for `(8n/β)^16`.
-/

namespace SparseMean

/-! ### Definitions (computable) -/

/-- `t = ⌊log₂ ⌊y⌋⌋`, so that `2^t ≤ y < 2^{t+1}` for `y ≥ 1`. -/
def log2Floor (y : ℚ) : ℕ := Nat.log 2 ⌊y⌋₊

/-- A rational `s` with `√(log(1/x))/2 ≤ s ≤ √(log(1/x))` (for `0 < x ≤ 1/4`). -/
def sqrtLogQ (x : ℚ) : ℚ := (Nat.sqrt (32 * log2Floor (1 / x)) : ℚ) / 8

/-- `η̄ = c α / s` with `s = sqrtLogQ α`: `η ≤ η̄ ≤ 2η`. -/
def etaQ (c α : ℚ) : ℚ := c * α / sqrtLogQ α

/-- `ψ̄(x) = 2 x s` with `s = sqrtLogQ x`: `ψ(x) ≤ ψ̄(x) ≤ 2ψ(x)`. -/
def psiQ (x : ℚ) : ℚ := 2 * x * sqrtLogQ x

/-- The upper bound `t + 1` on `log(1/x)`, within a factor `2` for `0 < x ≤ 1/8`. -/
def logUpQ (x : ℚ) : ℚ := (log2Floor (1 / x) : ℚ) + 1

/-- `s̄(x) = 1 + x (t + 1)`: `1 + x log(1/x) ≤ s̄(x) ≤ 1 + 2x log(1/x)`. -/
def sbarQ (x : ℚ) : ℚ := 1 + x * logUpQ x

/-- `δ̄₀ = C_rob ψ̄(7x)`. -/
def delta0Q (Crob x : ℚ) : ℚ := Crob * psiQ (7 * x)

/-- The rational threshold `2 C_A (k ⌈log₂ d⌉ + ⌈log₂ ⌈8/β⌉⌉)`, an upper bound on
`2 C_A (k log d + log(8/β))`. -/
def mThreshQ (CA : ℚ) (d k : ℕ) (β : ℚ) : ℚ :=
  2 * CA * ((k : ℚ) * (Nat.clog 2 d : ℚ) + (Nat.clog 2 ⌈8 / β⌉₊ : ℚ))

/-- A perfect square above the threshold: `(⌊√⌈Y⌉⌋ + 1)²`. -/
def mBarQ (CA : ℚ) (d k : ℕ) (β : ℚ) : ℕ := (Nat.sqrt ⌈mThreshQ CA d k β⌉₊ + 1) ^ 2

/-- The sketch dimension `m = min {d, m̄}`. -/
def mQ (CA : ℚ) (d k : ℕ) (β : ℚ) : ℕ := min d (mBarQ CA d k β)

/-- `∑_{i < N} 2^{-(i+1)}/(i+1)`, within `2^{-N}` of `log 2`. -/
def ln2Sum (N : ℕ) : ℚ := ∑ i ∈ Finset.range N, (1 / 2 : ℚ) ^ (i + 1) / ((i : ℚ) + 1)

/-- An upper bound on `log 2` within `2^{1-N}`. -/
def ln2Hi (N : ℕ) : ℚ := ln2Sum N + (1 / 2 : ℚ) ^ N

/-- The number of terms used for `log 2` against `t`: `⌊log₂ t⌋ + 7`, so `t 2^{-N} < 1/64`. -/
def ln2Terms (t : ℕ) : ℕ := Nat.log 2 t + 7

/-- A rational `B` with `√(2 log y) ≤ B ≤ √(2 log y) + 3/4` (for `y ≥ 1`):
`B = (⌊√⌈32 (t + 1) u⌉⌋ + 1)/16` with `t = log2Floor (y^16)`, so that
`t log 2 ≤ 16 log y < (t + 1) log 2`, and `u = ln2Hi (ln2Terms t)`. -/
def sqrtTwoLogUpQ (y : ℚ) : ℚ :=
  (Nat.sqrt ⌈32 * ((log2Floor (y ^ 16) : ℚ) + 1) * ln2Hi (ln2Terms (log2Floor (y ^ 16)))⌉₊ + 1 : ℚ)
    / 16

/-- A rational `A` with `2√d ≤ A ≤ 2√d + 1/4`: `A = (⌊√(64 d)⌋ + 1)/4`. -/
def twoSqrtUpQ (d : ℕ) : ℚ := ((Nat.sqrt (64 * d) : ℚ) + 1) / 4

/-- The zeroing radius `R̄_alg + 1`, where `R̄_alg = R + A + B ∈ [X, X + 1]` is admissible
(`RbarOK`), for `X = R + 2√d + √(2 log(8n/β))`. -/
def RbarQ (R : ℚ) (n d : ℕ) (β : ℚ) : ℚ := R + twoSqrtUpQ d + sqrtTwoLogUpQ (8 * n / β) + 1

/-! ### Bracketing logarithms -/

theorem log2Floor_mul_log_two_le {y : ℚ} (hy : 1 ≤ y) :
    (log2Floor y : ℝ) * Real.log 2 ≤ Real.log (y : ℝ) := by
  have h1 : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)
  have hpow : 2 ^ log2Floor y ≤ ⌊y⌋₊ := Nat.pow_log_le_self 2 (by omega)
  have h2 : ((⌊y⌋₊ : ℕ) : ℚ) ≤ y := Nat.floor_le (by linarith)
  have h3 : ((2 ^ log2Floor y : ℕ) : ℚ) ≤ y := le_trans (by exact_mod_cast hpow) h2
  have h4 : (2 : ℝ) ^ log2Floor y ≤ (y : ℝ) := by exact_mod_cast h3
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) h4

theorem log_lt_succ_log2Floor {y : ℚ} (hy : 0 < y) :
    Real.log (y : ℝ) < ((log2Floor y : ℝ) + 1) * Real.log 2 := by
  have h1 : ⌊y⌋₊ + 1 ≤ 2 ^ (log2Floor y + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : y < (⌊y⌋₊ : ℚ) + 1 := Nat.lt_floor_add_one y
  have h3 : ((⌊y⌋₊ + 1 : ℕ) : ℚ) ≤ ((2 ^ (log2Floor y + 1) : ℕ) : ℚ) := by exact_mod_cast h1
  have h4 : y < 2 ^ (log2Floor y + 1) := by push_cast at h3; linarith
  have h5 : (y : ℝ) < (2 : ℝ) ^ (log2Floor y + 1) := by exact_mod_cast h4
  have := Real.log_lt_log (by exact_mod_cast hy) h5
  rw [Real.log_pow] at this
  push_cast at this
  exact this

theorem le_log2Floor {y : ℚ} {j : ℕ} (hy : (2 : ℚ) ^ j ≤ y) : j ≤ log2Floor y := by
  apply Nat.le_log_of_pow_le (by norm_num)
  apply Nat.le_floor
  exact_mod_cast hy

theorem log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have := Real.log_two_gt_d9; norm_num at this ⊢; linarith

theorem log_two_lt_one : Real.log 2 < 1 := by
  have := Real.log_two_lt_d9; norm_num at this ⊢; linarith

/-! ### `√(log(1/x))` within a factor 2, and `η̄`, `ψ̄`, `δ̄₀` -/

/-- `L/4 ≤ s² ≤ L` for `s = sqrtLogQ x` and `L = log(1/x)`, together with `1/2 ≤ s`. -/
theorem sqrtLogQ_sq_bounds {x : ℚ} (hx0 : 0 < x) (hx : x ≤ 1 / 4) :
    Real.log (1 / (x : ℝ)) ≤ 4 * ((sqrtLogQ x : ℚ) : ℝ) ^ 2 ∧
      ((sqrtLogQ x : ℚ) : ℝ) ^ 2 ≤ Real.log (1 / (x : ℝ)) ∧ (1 / 2 : ℝ) ≤ ((sqrtLogQ x : ℚ) : ℝ) := by
  have hy : (4 : ℚ) ≤ 1 / x := by rw [le_div_iff₀ hx0]; linarith
  set t := log2Floor (1 / x) with ht
  have ht2 : 2 ≤ t := le_log2Floor (by rw [show ((2 : ℚ) ^ 2) = 4 by norm_num]; exact hy)
  have hlo := log2Floor_mul_log_two_le (y := 1 / x) (by linarith)
  have hhi := log_lt_succ_log2Floor (y := 1 / x) (by positivity)
  rw [← ht] at hlo hhi
  push_cast at hlo hhi
  have hl1 := log_two_gt_half
  have hl2 := log_two_lt_one
  set q := Nat.sqrt (32 * t) with hq
  have hq1 : q ^ 2 ≤ 32 * t := Nat.sqrt_le' _
  have hq2 : 32 * t < (q + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have hq3 : 16 * (t + 1) ≤ q ^ 2 := by nlinarith
  have hq4 : 4 ≤ q := by nlinarith
  have hq1' : ((q : ℝ)) ^ 2 ≤ 32 * (t : ℝ) := by exact_mod_cast hq1
  have hq3' : 16 * ((t : ℝ) + 1) ≤ (q : ℝ) ^ 2 := by exact_mod_cast hq3
  have hq4' : (4 : ℝ) ≤ q := by exact_mod_cast hq4
  have hs : ((sqrtLogQ x : ℚ) : ℝ) = (q : ℝ) / 8 := by
    unfold sqrtLogQ; rw [← ht, ← hq]; push_cast; ring
  have ht0 : (0 : ℝ) ≤ t := by positivity
  rw [hs]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · linarith

theorem sqrtLogQ_bounds {x : ℚ} (hx0 : 0 < x) (hx : x ≤ 1 / 4) :
    Real.sqrt (Real.log (1 / (x : ℝ))) / 2 ≤ ((sqrtLogQ x : ℚ) : ℝ) ∧
      ((sqrtLogQ x : ℚ) : ℝ) ≤ Real.sqrt (Real.log (1 / (x : ℝ))) ∧ (0 : ℝ) < ((sqrtLogQ x : ℚ) : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := sqrtLogQ_sq_bounds hx0 hx
  set s : ℝ := ((sqrtLogQ x : ℚ) : ℝ)
  have hs0 : 0 ≤ s := by linarith
  refine ⟨?_, ?_, by linarith⟩
  · have : Real.sqrt (Real.log (1 / (x : ℝ))) ≤ 2 * s := by
      rw [show 2 * s = Real.sqrt ((2 * s) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith
  · rw [show s = Real.sqrt (s ^ 2) from (Real.sqrt_sq hs0).symm]
    exact Real.sqrt_le_sqrt h2

/-- **`η̄`**: `η ≤ η̄ ≤ 2η` for `η = c α / √(log(1/α))`, `0 ≤ c` and `0 < α ≤ 1/4`. -/
theorem etaQ_bounds {c α : ℚ} (hc : 0 ≤ c) (hα0 : 0 < α) (hα : α ≤ 1 / 4) :
    etaOf (c : ℝ) (α : ℝ) ≤ ((etaQ c α : ℚ) : ℝ) ∧
      ((etaQ c α : ℚ) : ℝ) ≤ 2 * etaOf (c : ℝ) (α : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := sqrtLogQ_bounds hα0 hα
  have hca : (0 : ℝ) ≤ (c : ℝ) * (α : ℝ) := by
    have : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα0
    positivity
  have he : ((etaQ c α : ℚ) : ℝ) = (c : ℝ) * (α : ℝ) / ((sqrtLogQ α : ℚ) : ℝ) := by
    simp [etaQ]
  rw [he, etaOf]
  refine ⟨div_le_div_of_nonneg_left hca h3 h2, ?_⟩
  have h4 : (0 : ℝ) < Real.sqrt (Real.log (1 / (α : ℝ))) / 2 := by
    have := Real.sqrt_nonneg (Real.log (1 / (α : ℝ))); linarith
  calc (c : ℝ) * (α : ℝ) / ((sqrtLogQ α : ℚ) : ℝ)
      ≤ (c : ℝ) * (α : ℝ) / (Real.sqrt (Real.log (1 / (α : ℝ))) / 2) :=
        div_le_div_of_nonneg_left hca h4 h1
    _ = 2 * ((c : ℝ) * (α : ℝ) / Real.sqrt (Real.log (1 / (α : ℝ)))) := by
        rw [div_div_eq_mul_div]; ring

/-- **`ψ̄`**: `ψ(x) ≤ ψ̄(x) ≤ 2ψ(x)` for `0 < x ≤ 1/4`. -/
theorem psiQ_bounds {x : ℚ} (hx0 : 0 < x) (hx : x ≤ 1 / 4) :
    psi (x : ℝ) ≤ ((psiQ x : ℚ) : ℝ) ∧ ((psiQ x : ℚ) : ℝ) ≤ 2 * psi (x : ℝ) := by
  obtain ⟨h1, h2, _⟩ := sqrtLogQ_bounds hx0 hx
  have hx' : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx0
  have hp : ((psiQ x : ℚ) : ℝ) = 2 * (x : ℝ) * ((sqrtLogQ x : ℚ) : ℝ) := by simp [psiQ]
  rw [hp, psi]
  constructor
  · nlinarith
  · nlinarith

/-- **`δ̄₀`**: `C_rob ψ(7x) ≤ δ̄₀ ≤ 2 C_rob ψ(7x)` for `C_rob ≥ 0` and `0 < 7x ≤ 1/4`. -/
theorem delta0Q_bounds {Crob x : ℚ} (hC : 0 ≤ Crob) (hx0 : 0 < x) (hx : 7 * x ≤ 1 / 4) :
    delta0 (Crob : ℝ) (x : ℝ) ≤ ((delta0Q Crob x : ℚ) : ℝ) ∧
      ((delta0Q Crob x : ℚ) : ℝ) ≤ 2 * delta0 (Crob : ℝ) (x : ℝ) := by
  obtain ⟨h1, h2⟩ := psiQ_bounds (x := 7 * x) (by positivity) hx
  have hC' : (0 : ℝ) ≤ (Crob : ℝ) := by exact_mod_cast hC
  have hd : ((delta0Q Crob x : ℚ) : ℝ) = (Crob : ℝ) * ((psiQ (7 * x) : ℚ) : ℝ) := by
    simp [delta0Q]
  have h7 : ((7 * x : ℚ) : ℝ) = 7 * (x : ℝ) := by push_cast; ring
  rw [h7] at h1 h2
  rw [hd, delta0]
  constructor
  · exact mul_le_mul_of_nonneg_left h1 hC'
  · have := mul_le_mul_of_nonneg_left h2 hC'; linarith

/-! ### `s̄` -/

/-- `log(1/x) ≤ t + 1 ≤ 2 log(1/x)` for `0 < x ≤ 1/8`. -/
theorem logUpQ_bounds {x : ℚ} (hx0 : 0 < x) (hx : x ≤ 1 / 8) :
    Real.log (1 / (x : ℝ)) ≤ ((logUpQ x : ℚ) : ℝ) ∧
      ((logUpQ x : ℚ) : ℝ) ≤ 2 * Real.log (1 / (x : ℝ)) := by
  have hy : (8 : ℚ) ≤ 1 / x := by rw [le_div_iff₀ hx0]; linarith
  set t := log2Floor (1 / x) with ht
  have ht3 : 3 ≤ t := le_log2Floor (by rw [show ((2 : ℚ) ^ 3) = 8 by norm_num]; exact hy)
  have ht3' : (3 : ℝ) ≤ t := by exact_mod_cast ht3
  have hlo := log2Floor_mul_log_two_le (y := 1 / x) (by linarith)
  have hhi := log_lt_succ_log2Floor (y := 1 / x) (by positivity)
  rw [← ht] at hlo hhi
  push_cast at hlo hhi
  have hl1 := Real.log_two_gt_d9
  have hl2 := log_two_lt_one
  have hu : ((logUpQ x : ℚ) : ℝ) = (t : ℝ) + 1 := by unfold logUpQ; rw [← ht]; push_cast; ring
  rw [hu]
  constructor
  · nlinarith
  · norm_num at hl1; nlinarith

/-- **`s̄`**: `1 + x log(1/x) ≤ s̄(x) ≤ 1 + 2 x log(1/x)` for `0 < x ≤ 1/8`. -/
theorem sbarQ_bounds {x : ℚ} (hx0 : 0 < x) (hx : x ≤ 1 / 8) :
    1 + (x : ℝ) * Real.log (1 / (x : ℝ)) ≤ ((sbarQ x : ℚ) : ℝ) ∧
      ((sbarQ x : ℚ) : ℝ) ≤ 1 + 2 * (x : ℝ) * Real.log (1 / (x : ℝ)) := by
  obtain ⟨h1, h2⟩ := logUpQ_bounds hx0 hx
  have hx' : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx0
  have hs : ((sbarQ x : ℚ) : ℝ) = 1 + (x : ℝ) * ((logUpQ x : ℚ) : ℝ) := by simp [sbarQ]
  rw [hs]
  constructor
  · nlinarith
  · nlinarith

/-! ### The sketch dimension -/

theorem mQ_eq_or_sq (CA : ℚ) (d k : ℕ) (β : ℚ) :
    mQ CA d k β = d ∨ ∃ q : ℕ, mQ CA d k β = q ^ 2 := by
  unfold mQ
  rcases le_total d (mBarQ CA d k β) with h | h
  · left; exact min_eq_left h
  · right; exact ⟨_, min_eq_right h⟩

theorem log_le_clog (N : ℕ) : Real.log (N : ℝ) ≤ (Nat.clog 2 N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp
  have h1 : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by norm_num) N
  have h2 : (N : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 N := by exact_mod_cast h1
  have h3 := Real.log_le_log (by exact_mod_cast h) h2
  rw [Real.log_pow] at h3
  have := log_two_lt_one
  have : (0 : ℝ) ≤ Nat.clog 2 N := by positivity
  nlinarith

theorem clog_lt_two_log_add_one {N : ℕ} (hN : 1 < N) :
    (Nat.clog 2 N : ℝ) < 2 * Real.log (N : ℝ) + 1 := by
  have hc : 0 < Nat.clog 2 N := Nat.clog_pos (by norm_num) hN
  have h1 : 2 ^ (Nat.clog 2 N).pred < N := Nat.pow_pred_clog_lt_self 2 hN
  have h2 : (2 : ℝ) ^ (Nat.clog 2 N).pred < (N : ℝ) := by exact_mod_cast h1
  have h3 := Real.log_lt_log (by positivity) h2
  rw [Real.log_pow] at h3
  have hce : ((Nat.clog 2 N : ℕ) : ℝ) = (((Nat.clog 2 N).pred : ℕ) : ℝ) + 1 := by
    rw [← Nat.succ_pred_eq_of_pos hc]; simp
  have hl := log_two_gt_half
  have : (0 : ℝ) ≤ ((Nat.clog 2 N).pred : ℕ) := by positivity
  rw [hce]
  nlinarith

/-- The rational threshold is at least the real one. -/
theorem threshold_le_mThreshQ {CA : ℚ} (hCA : 0 ≤ CA) (d k : ℕ) {β : ℚ} (hβ : 0 < β) :
    2 * (CA : ℝ) * ((k : ℝ) * Real.log (d : ℝ) + Real.log (8 / (β : ℝ))) ≤
      ((mThreshQ CA d k β : ℚ) : ℝ) := by
  have hCA' : (0 : ℝ) ≤ (CA : ℝ) := by exact_mod_cast hCA
  have hβ' : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβ
  have h1 := log_le_clog d
  have h2 := log_le_clog ⌈8 / β⌉₊
  have h3 : (8 / (β : ℝ)) ≤ ((⌈8 / β⌉₊ : ℕ) : ℝ) := by
    have : (8 / β : ℚ) ≤ ((⌈8 / β⌉₊ : ℕ) : ℚ) := Nat.le_ceil _
    exact_mod_cast this
  have h4 := Real.log_le_log (by positivity) h3
  have hm : ((mThreshQ CA d k β : ℚ) : ℝ) =
      2 * (CA : ℝ) * ((k : ℝ) * (Nat.clog 2 d : ℝ) + (Nat.clog 2 ⌈8 / β⌉₊ : ℝ)) := by
    simp [mThreshQ]
  rw [hm]
  have hk : (k : ℝ) * Real.log d ≤ (k : ℝ) * (Nat.clog 2 d : ℝ) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have : 0 ≤ 2 * (CA : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_left (by linarith) this

/-- **`m`, lower bound**: if `m < d`, then `m ≥ 2 C_A (k log d + log(8/β))`. -/
theorem mQ_lower {CA : ℚ} (hCA : 0 ≤ CA) {d k : ℕ} {β : ℚ} (hβ : 0 < β)
    (hm : mQ CA d k β < d) :
    2 * (CA : ℝ) * ((k : ℝ) * Real.log (d : ℝ) + Real.log (8 / (β : ℝ))) ≤ (mQ CA d k β : ℝ) := by
  have he : mQ CA d k β = mBarQ CA d k β := by
    unfold mQ at hm ⊢; omega
  rw [he]
  refine (threshold_le_mThreshQ hCA d k hβ).trans ?_
  set Y := mThreshQ CA d k β
  have h1 : Y ≤ (⌈Y⌉₊ : ℚ) := Nat.le_ceil Y
  have h2 : ⌈Y⌉₊ ≤ mBarQ CA d k β := by
    exact le_of_lt (Nat.lt_succ_sqrt' ⌈Y⌉₊)
  have h3 : Y ≤ (mBarQ CA d k β : ℚ) := h1.trans (by exact_mod_cast h2)
  exact_mod_cast h3

/-- **`m`, lower bound in the form used by the proof**: if `m < d`, then
`m ≥ C_A (2k log d + log(8/β))` (for `0 < β ≤ 8`). -/
theorem mQ_lower' {CA : ℚ} (hCA : 0 ≤ CA) {d k : ℕ} {β : ℚ} (hβ : 0 < β) (hβ8 : β ≤ 8)
    (hm : mQ CA d k β < d) :
    (CA : ℝ) * (2 * (k : ℝ) * Real.log (d : ℝ) + Real.log (8 / (β : ℝ))) ≤ (mQ CA d k β : ℝ) := by
  refine le_trans ?_ (mQ_lower hCA hβ hm)
  have hCA' : (0 : ℝ) ≤ (CA : ℝ) := by exact_mod_cast hCA
  have hβ' : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβ
  have hl : 0 ≤ Real.log (8 / (β : ℝ)) :=
    Real.log_nonneg (by
      have : (β : ℝ) ≤ 8 := by exact_mod_cast hβ8
      rw [le_div_iff₀ hβ']; linarith)
  nlinarith

/-- **`m`, upper bound**: `m ≤ (48 C_A + 8)(k log d + log(1/β))` for `d ≥ 2` and `0 < β ≤ 1/2`. -/
theorem mQ_upper {CA : ℚ} (hCA : 0 ≤ CA) {d k : ℕ} (hd : 2 ≤ d) {β : ℚ} (hβ0 : 0 < β)
    (hβ : β ≤ 1 / 2) :
    (mQ CA d k β : ℝ) ≤ (48 * (CA : ℝ) + 8) * ((k : ℝ) * Real.log (d : ℝ) + Real.log (1 / (β : ℝ))) := by
  have hCA' : (0 : ℝ) ≤ (CA : ℝ) := by exact_mod_cast hCA
  have hβ0' : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβ0
  have hβ' : (β : ℝ) ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 hβ; push_cast at this; exact this
  have hl2 := log_two_gt_half
  have hl2' := log_two_lt_one
  -- `log d`
  have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hld : Real.log 2 ≤ Real.log (d : ℝ) := Real.log_le_log (by norm_num) hd'
  have hcd := clog_lt_two_log_add_one (N := d) (by omega)
  -- `log(1/β)`
  set Lb := Real.log (1 / (β : ℝ)) with hLb
  have hLb2 : Real.log 2 ≤ Lb := Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hβ0']; linarith)
  set N := ⌈8 / β⌉₊ with hN
  have hN1 : (8 / β : ℚ) ≤ (N : ℚ) := Nat.le_ceil _
  have hN2 : (N : ℚ) < 8 / β + 1 := Nat.ceil_lt_add_one (by positivity)
  have h8 : (16 : ℚ) ≤ 8 / β := by rw [le_div_iff₀ hβ0]; linarith
  have hN16 : 16 ≤ N := by exact_mod_cast (show (16 : ℚ) ≤ N by linarith)
  have hcN := clog_lt_two_log_add_one (N := N) (by omega)
  have hN3 : (N : ℝ) ≤ 16 * (1 / (β : ℝ)) := by
    have : (N : ℚ) ≤ 16 * (1 / β) := by
      have : (8 : ℚ) / β + 1 ≤ 16 * (1 / β) := by
        rw [show (16 : ℚ) * (1 / β) = 8 / β + 8 / β by ring]; linarith
      linarith
    exact_mod_cast this
  have hlN : Real.log (N : ℝ) ≤ Real.log 16 + Lb := by
    rw [hLb, ← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) hN3
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  -- the threshold
  set Y := mThreshQ CA d k β with hY
  have hYe : ((Y : ℚ) : ℝ) = 2 * (CA : ℝ) * ((k : ℝ) * (Nat.clog 2 d : ℝ) + (Nat.clog 2 N : ℝ)) := by
    simp [hY, mThreshQ, hN]
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hkd : (k : ℝ) * (Nat.clog 2 d : ℝ) ≤ (k : ℝ) * (4 * Real.log d) :=
    mul_le_mul_of_nonneg_left (by linarith) hk0
  have hY0 : (0 : ℝ) ≤ ((Y : ℚ) : ℝ) := by rw [hYe]; positivity
  have hYle : ((Y : ℚ) : ℝ) ≤ 24 * (CA : ℝ) * ((k : ℝ) * Real.log d + Lb) := by
    rw [hYe]
    have : (k : ℝ) * (Nat.clog 2 d : ℝ) + (Nat.clog 2 N : ℝ) ≤ 12 * ((k : ℝ) * Real.log d + Lb) := by
      nlinarith
    nlinarith
  -- `m̄ ≤ 2 ⌈Y⌉ + 2 < 2Y + 4`
  have hmb : mBarQ CA d k β ≤ 2 * ⌈Y⌉₊ + 2 := by
    have := Nat.sqrt_le' ⌈Y⌉₊
    unfold mBarQ
    nlinarith
  have hcY : (⌈Y⌉₊ : ℚ) < Y + 1 := Nat.ceil_lt_add_one (by exact_mod_cast hY0)
  have hcY' : ((⌈Y⌉₊ : ℕ) : ℝ) < ((Y : ℚ) : ℝ) + 1 := by exact_mod_cast hcY
  have hmb' : (mBarQ CA d k β : ℝ) ≤ 2 * ((⌈Y⌉₊ : ℕ) : ℝ) + 2 := by exact_mod_cast hmb
  have hmQ : (mQ CA d k β : ℝ) ≤ (mBarQ CA d k β : ℝ) := by
    exact_mod_cast (min_le_right _ _ : mQ CA d k β ≤ mBarQ CA d k β)
  have hkl : 0 ≤ (k : ℝ) * Real.log d := by
    have : 0 ≤ Real.log (d : ℝ) := by linarith
    positivity
  nlinarith

/-! ### The zeroing radius -/

theorem ln2_bounds (N : ℕ) :
    ((ln2Sum N : ℚ) : ℝ) ≤ Real.log 2 + (1 / 2 : ℝ) ^ N ∧
      Real.log 2 ≤ ((ln2Hi N : ℚ) : ℝ) ∧ ((ln2Hi N : ℚ) : ℝ) ≤ Real.log 2 + 2 * (1 / 2 : ℝ) ^ N := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (1 / 2 : ℝ)) (by norm_num) N
  have e1 : Real.log (1 - 1 / 2 : ℝ) = - Real.log 2 := by
    rw [show (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have e2 : |(1 / 2 : ℝ)| ^ (N + 1) / (1 - |(1 / 2 : ℝ)|) = (1 / 2 : ℝ) ^ N := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), pow_succ]; ring
  have e3 : ((ln2Sum N : ℚ) : ℝ) =
      ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ (i + 1) / ((i : ℝ) + 1) := by
    simp [ln2Sum]
  have e4 : ((ln2Hi N : ℚ) : ℝ) = ((ln2Sum N : ℚ) : ℝ) + (1 / 2 : ℝ) ^ N := by
    simp [ln2Hi]
  rw [e1, e2, ← e3, ← sub_eq_add_neg] at h
  rw [e4]
  have := abs_sub_le_iff.1 h
  refine ⟨by linarith, by linarith, by linarith⟩

/-- `t 2^{-N} < 1/64` for `N = ⌊log₂ t⌋ + 7`. -/
theorem mul_half_pow_ln2Terms_lt (t : ℕ) :
    (t : ℝ) * (1 / 2 : ℝ) ^ ln2Terms t < 1 / 64 := by
  have h1 : t < 2 ^ (Nat.log 2 t + 1) := Nat.lt_pow_succ_log_self (by norm_num) t
  have h1' : (t : ℝ) < (2 : ℝ) ^ (Nat.log 2 t + 1) := by exact_mod_cast h1
  have e : (1 / 2 : ℝ) ^ ln2Terms t = 1 / 64 * (1 / (2 : ℝ) ^ (Nat.log 2 t + 1)) := by
    unfold ln2Terms
    rw [show Nat.log 2 t + 7 = (Nat.log 2 t + 1) + 6 by ring, pow_add, one_div_pow]
    norm_num; ring
  rw [e]
  have hp : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 t + 1) := by positivity
  rw [show (t : ℝ) * (1 / 64 * (1 / (2 : ℝ) ^ (Nat.log 2 t + 1))) =
      1 / 64 * ((t : ℝ) / (2 : ℝ) ^ (Nat.log 2 t + 1)) by ring]
  have : (t : ℝ) / (2 : ℝ) ^ (Nat.log 2 t + 1) < 1 := by rw [div_lt_one hp]; exact h1'
  linarith

/-- `√(2 log y) ≤ B ≤ √(2 log y) + 3/4` for `B = sqrtTwoLogUpQ y` and `y ≥ 1`. -/
theorem sqrtTwoLogUpQ_bounds {y : ℚ} (hy : 1 ≤ y) :
    Real.sqrt (2 * Real.log (y : ℝ)) ≤ ((sqrtTwoLogUpQ y : ℚ) : ℝ) ∧
      ((sqrtTwoLogUpQ y : ℚ) : ℝ) ≤ Real.sqrt (2 * Real.log (y : ℝ)) + 3 / 4 := by
  have hy16 : (1 : ℚ) ≤ y ^ 16 := one_le_pow₀ hy
  set t := log2Floor (y ^ 16) with ht
  set Nt := ln2Terms t with hNt
  set u := ln2Hi Nt with hu
  set L := Real.log (y : ℝ) with hL
  have e16 : Real.log (((y ^ 16 : ℚ)) : ℝ) = 16 * L := by
    rw [Rat.cast_pow, Real.log_pow]; push_cast; ring
  have hlo : (t : ℝ) * Real.log 2 ≤ 16 * L := by
    rw [← e16]; exact log2Floor_mul_log_two_le hy16
  have hhi : 16 * L < ((t : ℝ) + 1) * Real.log 2 := by
    rw [← e16]; exact log_lt_succ_log2Floor (by linarith)
  obtain ⟨-, hu1, hu2⟩ := ln2_bounds Nt
  rw [← hu] at hu1 hu2
  have htP := mul_half_pow_ln2Terms_lt t
  rw [← hNt] at htP
  set P := (1 / 2 : ℝ) ^ Nt with hP
  have hP0 : 0 ≤ P := by positivity
  have hP1 : P ≤ 1 / 128 := by
    rw [hP, hNt, ln2Terms, pow_add]
    have : (1 / 2 : ℝ) ^ Nat.log 2 t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ Nat.log 2 t := by positivity
    norm_num; nlinarith
  have hl2 := Real.log_two_lt_d9
  have hl2' := log_two_gt_half
  norm_num at hl2
  have ht0 : (0 : ℝ) ≤ t := by positivity
  set M := ⌈32 * ((t : ℚ) + 1) * u⌉₊ with hM
  have hu0 : (0 : ℚ) ≤ u := by
    have : (0 : ℝ) ≤ ((u : ℚ) : ℝ) := by linarith
    exact_mod_cast this
  have hM1 : 32 * ((t : ℚ) + 1) * u ≤ (M : ℚ) := Nat.le_ceil _
  have hM2 : (M : ℚ) < 32 * ((t : ℚ) + 1) * u + 1 := Nat.ceil_lt_add_one (by positivity)
  have hM1' : 32 * ((t : ℝ) + 1) * ((u : ℚ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hM2' : (M : ℝ) < 32 * ((t : ℝ) + 1) * ((u : ℚ) : ℝ) + 1 := by exact_mod_cast hM2
  set q := Nat.sqrt M with hq
  have hq1 : q ^ 2 ≤ M := Nat.sqrt_le' M
  have hq2 : M < (q + 1) ^ 2 := Nat.lt_succ_sqrt' M
  have hq1' : (q : ℝ) ^ 2 ≤ (M : ℝ) := by exact_mod_cast hq1
  have hq2' : (M : ℝ) < ((q : ℝ) + 1) ^ 2 := by exact_mod_cast hq2
  have hB : ((sqrtTwoLogUpQ y : ℚ) : ℝ) = ((q : ℝ) + 1) / 16 := by
    unfold sqrtTwoLogUpQ; rw [← ht, ← hNt, ← hu, ← hM, ← hq]; push_cast; ring
  rw [hB]
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have htu : (t : ℝ) * ((u : ℚ) : ℝ) ≤ (t : ℝ) * Real.log 2 + 2 * ((t : ℝ) * P) := by
    have := mul_le_mul_of_nonneg_left hu2 ht0; linarith
  constructor
  · rw [show ((q : ℝ) + 1) / 16 = Real.sqrt ((((q : ℝ) + 1) / 16) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have : ((t : ℝ) + 1) * Real.log 2 ≤ ((t : ℝ) + 1) * ((u : ℚ) : ℝ) :=
      mul_le_mul_of_nonneg_left hu1 (by positivity)
    nlinarith
  · rcases le_or_gt (q : ℝ) 10 with hq10 | hq10
    · have : 0 ≤ Real.sqrt (2 * L) := Real.sqrt_nonneg _
      linarith
    · have hq11 : (11 : ℝ) ≤ q := by
        have : 10 < q := by exact_mod_cast hq10
        exact_mod_cast this
      have key : ((q : ℝ) - 11) ^ 2 ≤ 32 * ((t : ℝ) * Real.log 2) := by
        nlinarith
      have h2 : ((q : ℝ) - 11) / 16 ≤ Real.sqrt (2 * L) := by
        rw [show ((q : ℝ) - 11) / 16 = Real.sqrt ((((q : ℝ) - 11) / 16) ^ 2) from
          (Real.sqrt_sq (by linarith)).symm]
        apply Real.sqrt_le_sqrt
        nlinarith
      linarith

/-- `2√d ≤ A ≤ 2√d + 1/4` for `A = twoSqrtUpQ d`. -/
theorem twoSqrtUpQ_bounds (d : ℕ) :
    2 * Real.sqrt (d : ℝ) ≤ ((twoSqrtUpQ d : ℚ) : ℝ) ∧
      ((twoSqrtUpQ d : ℚ) : ℝ) ≤ 2 * Real.sqrt (d : ℝ) + 1 / 4 := by
  set q := Nat.sqrt (64 * d) with hq
  have hq1 : q ^ 2 ≤ 64 * d := Nat.sqrt_le' _
  have hq2 : 64 * d < (q + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have hq1' : (q : ℝ) ^ 2 ≤ 64 * (d : ℝ) := by exact_mod_cast hq1
  have hq2' : 64 * (d : ℝ) < ((q : ℝ) + 1) ^ 2 := by exact_mod_cast hq2
  have hA : ((twoSqrtUpQ d : ℚ) : ℝ) = ((q : ℝ) + 1) / 4 := by
    unfold twoSqrtUpQ; rw [← hq]; push_cast; ring
  rw [hA]
  have hs : (2 * Real.sqrt (d : ℝ)) ^ 2 = 4 * (d : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hs0 : 0 ≤ 2 * Real.sqrt (d : ℝ) := by positivity
  have hq0 : (0 : ℝ) ≤ q := by positivity
  constructor
  · nlinarith
  · nlinarith

/-- **`R̄`**: `X + 1 ≤ RbarQ ≤ X + 2` for `X = R + 2√d + √(2 log(8n/β))`, `n ≥ 1`, `0 < β ≤ 8`.
In particular `X + 1 ≤ RbarQ ≤ X + 3`. -/
theorem RbarQ_bounds (R : ℚ) {n : ℕ} (d : ℕ) {β : ℚ} (hn : 1 ≤ n) (hβ0 : 0 < β) (hβ : β ≤ 8) :
    (R : ℝ) + 2 * Real.sqrt (d : ℝ) + Real.sqrt (2 * Real.log (8 * (n : ℝ) / (β : ℝ))) + 1 ≤
        ((RbarQ R n d β : ℚ) : ℝ) ∧
      ((RbarQ R n d β : ℚ) : ℝ) ≤
        (R : ℝ) + 2 * Real.sqrt (d : ℝ) + Real.sqrt (2 * Real.log (8 * (n : ℝ) / (β : ℝ))) + 2 := by
  have hy : (1 : ℚ) ≤ 8 * n / β := by
    rw [le_div_iff₀ hβ0]
    have : (1 : ℚ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨h1, h2⟩ := sqrtTwoLogUpQ_bounds hy
  obtain ⟨h3, h4⟩ := twoSqrtUpQ_bounds d
  have e : (((8 * n / β : ℚ)) : ℝ) = 8 * (n : ℝ) / (β : ℝ) := by push_cast; ring
  rw [e] at h1 h2
  have hR : ((RbarQ R n d β : ℚ) : ℝ) =
      (R : ℝ) + ((twoSqrtUpQ d : ℚ) : ℝ) + ((sqrtTwoLogUpQ (8 * n / β) : ℚ) : ℝ) + 1 := by
    unfold RbarQ; push_cast; ring
  rw [hR]
  constructor <;> linarith

/-- The algorithm's radius `R̄_alg = RbarQ - 1` is admissible (`RbarOK`):
`X ≤ R̄_alg ≤ X + 1`. -/
theorem RbarQ_sub_one_admissible (R : ℚ) {n : ℕ} (d : ℕ) {β : ℚ} (hn : 1 ≤ n) (hβ0 : 0 < β)
    (hβ : β ≤ 8) :
    (R : ℝ) + 2 * Real.sqrt (d : ℝ) + Real.sqrt (2 * Real.log (8 * (n : ℝ) / (β : ℝ))) ≤
        ((RbarQ R n d β : ℚ) : ℝ) - 1 ∧
      ((RbarQ R n d β : ℚ) : ℝ) - 1 ≤
        (R : ℝ) + 2 * Real.sqrt (d : ℝ) + Real.sqrt (2 * Real.log (8 * (n : ℝ) / (β : ℝ))) + 1 := by
  have := RbarQ_bounds R d hn hβ0 hβ
  constructor <;> linarith [this.1, this.2]

/-- Any admissible `R̄` (upper half of `RbarOK`) is at most `RbarQ`. -/
theorem le_RbarQ (R : ℚ) {n : ℕ} (d : ℕ) {β : ℚ} (hn : 1 ≤ n) (hβ0 : 0 < β) (hβ : β ≤ 8)
    {Rb : ℝ}
    (hRb : Rb ≤ (R : ℝ) + 2 * Real.sqrt (d : ℝ) +
      Real.sqrt (2 * Real.log (8 * (n : ℝ) / (β : ℝ))) + 1) :
    Rb ≤ ((RbarQ R n d β : ℚ) : ℝ) := by
  have := (RbarQ_bounds R d hn hβ0 hβ).1
  linarith

end SparseMean
