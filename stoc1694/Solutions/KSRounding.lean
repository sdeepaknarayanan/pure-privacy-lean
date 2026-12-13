import Mathlib

/-!
# Clipping estimates for weak SBM recovery

Submitted paper 1694, *Pure privacy for structured problems in polynomial time*,
Lemma 8.3, printed pp. 65–66 (PDF pp. 66–67). These deterministic estimates are
used by the independent Bernoulli rounding law in `KSRoundingProbability`.
We use scaled coordinates `y = sqrt(n) * x` and binary planted labels
`z = sqrt(n) * x*`, so the average sign overlap contains no square roots.
-/

namespace KS1694Rounding

open scoped BigOperators

def clip (u : ℝ) : ℝ := max (-1) (min 1 u)

theorem clip_mem_Icc (u : ℝ) : clip u ∈ Set.Icc (-1) 1 := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem abs_clip_le_one (u : ℝ) : |clip u| ≤ 1 := abs_le.mpr (clip_mem_Icc u)

/-- The sharp clipping estimate used in Lemma 8.3. -/
theorem clip_loss_le_quarter_sq (u : ℝ) : |clip u - u| ≤ u ^ 2 / 4 := by
  by_cases hlo : u ≤ -1
  · have hu1 : u ≤ 1 := by linarith
    rw [clip, min_eq_right hu1, max_eq_left hlo,
      abs_of_nonneg (by linarith : 0 ≤ -1 - u)]
    nlinarith [sq_nonneg (u + 2)]
  · by_cases hhi : 1 ≤ u
    · rw [clip, min_eq_left hhi, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
        abs_of_nonpos (by linarith : 1 - u ≤ 0)]
      nlinarith [sq_nonneg (u - 2)]
    · rw [clip, min_eq_right (by linarith : u ≤ 1),
        max_eq_right (by linarith : -1 ≤ u), sub_self, abs_zero]
      positivity

def biases {ι : Type*} (a : ℝ) (y : ι → ℝ) (i : ι) : ℝ := clip (2 * a * y i)

/-- Clipping loses at most `a²` times the squared norm, including after multiplying
by either global orientation of binary planted labels. -/
theorem oriented_bias_sum_lower {ι : Type*} [Fintype ι]
    (a σ : ℝ) (y z : ι → ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hz : ∀ i, z i = 1 ∨ z i = -1) :
    2 * a * (σ * ∑ i, y i * z i) - a ^ 2 * (∑ i, y i ^ 2) ≤
      ∑ i, σ * biases a y i * z i := by
  have hterm (i : ι) :
      2 * a * (σ * (y i * z i)) - a ^ 2 * y i ^ 2 ≤ σ * biases a y i * z i := by
    have hc := clip_loss_le_quarter_sq (2 * a * y i)
    have hdelta : |biases a y i - 2 * a * y i| ≤ a ^ 2 * y i ^ 2 := by
      dsimp [biases]
      nlinarith [hc]
    rcases abs_le.mp hdelta with ⟨hl, hu⟩
    rcases hσ with rfl | rfl <;> rcases hz i with hi | hi <;> rw [hi] <;> nlinarith
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => hterm i)
  simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum] using hs

/-- The expectation lower bound of Lemma 8.3 before introducing the random law.
The sign is chosen only for the proof; the biases depend on `a` and `y` alone. -/
theorem exists_orientation_bias_sum {ι : Type*} [Fintype ι]
    (a : ℝ) (y z : ι → ℝ) (ha : 0 ≤ a)
    (hz : ∀ i, z i = 1 ∨ z i = -1)
    (hnorm : ∑ i, y i ^ 2 ≤ (Fintype.card ι : ℝ))
    (hcorr : a * (Fintype.card ι : ℝ) ≤ |∑ i, y i * z i|) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      a ^ 2 * (Fintype.card ι : ℝ) ≤ ∑ i, σ * biases a y i * z i := by
  obtain ⟨σ, hσ, hs⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      σ * (∑ i, y i * z i) = |∑ i, y i * z i| := by
    by_cases h : 0 ≤ ∑ i, y i * z i
    · exact ⟨1, Or.inl rfl, by simp [abs_of_nonneg h]⟩
    · exact ⟨-1, Or.inr rfl, by simp [abs_of_nonpos (le_of_not_ge h)]⟩
  refine ⟨σ, hσ, ?_⟩
  have hlow := oriented_bias_sum_lower a σ y z hσ hz
  rw [hs] at hlow
  have hcorr' := mul_le_mul_of_nonneg_left hcorr (show 0 ≤ 2 * a by positivity)
  have hnorm' := mul_le_mul_of_nonneg_left hnorm (sq_nonneg a)
  nlinarith

end KS1694Rounding
