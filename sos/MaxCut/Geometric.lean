module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Truncated geometric sums

For `0 ≤ q < 1`, with `A_D = ∑_{j ≤ D} j qʲ` and `B_D = ∑_{j ≤ D} qʲ`, the truncated geometric
mean is at most the untruncated one: `(1 - q) A_D ≤ q B_D` (`truncated_mean_le`). This is the
step "the truncated geometric law has mean at most that of the geometric law" in the proof of
the private degree release of Section 9.
-/

@[expose] public section

namespace MaxCut

theorem truncated_mean_identity (q : ℝ) (D : ℕ) :
    (1 - q) * ∑ j ∈ Finset.range (D + 1), (j : ℝ) * q ^ j =
      ∑ j ∈ Finset.range (D + 1), q ^ j - 1 - D * q ^ (D + 1) := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun j ↦ q ^ j), mul_add, ih]
    push_cast
    ring

/-- `(1 - q) ∑_{j ≤ D} j qʲ ≤ q ∑_{j ≤ D} qʲ` for `0 ≤ q ≤ 1`. -/
theorem truncated_mean_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (D : ℕ) :
    (1 - q) * ∑ j ∈ Finset.range (D + 1), (j : ℝ) * q ^ j ≤
      q * ∑ j ∈ Finset.range (D + 1), q ^ j := by
  rw [truncated_mean_identity]
  have hB : q * ∑ j ∈ Finset.range (D + 1), q ^ j = ∑ j ∈ Finset.range (D + 1), q ^ j - 1 +
      q ^ (D + 1) := by
    rw [Finset.mul_sum]
    have := Finset.sum_range_succ' (fun j ↦ q ^ j) (D + 1)
    simp only [pow_zero] at this
    rw [Finset.sum_range_succ (fun j ↦ q ^ j) (D + 1)] at this
    have e : ∑ j ∈ Finset.range (D + 1), q * q ^ j = ∑ j ∈ Finset.range (D + 1), q ^ (j + 1) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e]
    linarith
  rw [hB]
  have : 0 ≤ (D : ℝ) * q ^ (D + 1) := by positivity
  have : 0 ≤ q ^ (D + 1) := by positivity
  linarith

end MaxCut
