import Solutions.KSRoundingProbability

/-!
# Final ball rounding in Proposition A.23 / Algorithm A.37

Submitted paper 1694, printed p. 250. We use explicit scaled coordinates
`yᵢ = sqrt(n) * rawYᵢ` and binary planted labels `zᵢ`, so the source bounds are
`∑ yᵢ² ≤ n R²` and `|∑ yᵢ zᵢ| ≥ n t_b/8`. The latter follows from the paper's
`|<rawY,v*>| ≥ sqrt(b)/8` and `t_b ≤ sqrt(b)`.

The law is the actual product of independent coins with biases `clip(yᵢ/M)`.
The unknown labels and the proof-only orientation never enter this law.
The tail is derived from the proved independent Bernoulli Hoeffding theorem,
not assumed as an oracle. Finite dyadic approximation is a separate obligation.
-/

open MeasureTheory
open scoped BigOperators
open KS1694Rounding

namespace KS1694BallRounding

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The exact coordinate biases of the ball-rounding kernel. -/
def ballBiases (M : ℝ) (y : ι → ℝ) (i : ι) : ℝ := clip (y i / M)

/-- Actual independent labels: coordinate `i` is positive with probability
`(1 + clip(yᵢ/M))/2`. -/
def ballRoundingLaw (M : ℝ) (y : ι → ℝ) : Measure (ι → Bool) :=
  roundingLaw (ballBiases M y) (fun i => clip_mem_Icc (y i / M))

instance ballRoundingLaw_probability (M : ℝ) (y : ι → ℝ) :
    IsProbabilityMeasure (ballRoundingLaw M y) := by
  exact roundingLaw_probability (ballBiases M y) (fun i => clip_mem_Icc (y i / M))

/-- The paper's final overlap threshold `a*`. -/
def signalThreshold (t_b M : ℝ) : ℝ := t_b / (32 * M)

omit [Fintype ι] in
theorem ballBiases_eq (M : ℝ) (y : ι → ℝ) :
    ballBiases M y = biases (1 / (2 * M)) y := by
  funext i
  unfold ballBiases biases
  congr 1
  ring

/-- The scalar margin calculation behind the source's expected overlap `2a*`.
The quarter-square clipping estimate actually gives a stronger bound. -/
theorem mean_margin_arithmetic (N R t_b M A S : ℝ)
    (hN : 0 ≤ N) (hR : 0 < R) (ht : 0 < t_b)
    (hM : M = 16 * R ^ 2 / t_b)
    (hA : N * t_b / 8 ≤ A) (hS : S ≤ N * R ^ 2) :
    (2 * signalThreshold t_b M) * N ≤
      2 * (1 / (2 * M)) * A - (1 / (2 * M)) ^ 2 * S := by
  have hMp : 0 < M := by rw [hM]; positivity
  have hR2 : R ^ 2 = M * t_b / 16 := by rw [hM]; field_simp
  have hc : 0 ≤ 2 * (1 / (2 * M)) := by positivity
  have hcorr := mul_le_mul_of_nonneg_left hA hc
  have hnorm := mul_le_mul_of_nonneg_left hS (sq_nonneg (1 / (2 * M)))
  have hcoef : 2 * signalThreshold t_b M ≤ t_b / (8 * M) - R ^ 2 / (4 * M ^ 2) := by
    rw [hR2]
    unfold signalThreshold
    have hp : 0 ≤ 3 * t_b / (64 * M) := by positivity
    have hid : t_b / (8 * M) - (M * t_b / 16) / (4 * M ^ 2) -
        2 * (t_b / (32 * M)) = 3 * t_b / (64 * M) := by field_simp; ring
    linarith
  have hcoeffN := mul_le_mul_of_nonneg_right hcoef hN
  have hid : (t_b / (8 * M) - R ^ 2 / (4 * M ^ 2)) * N =
      2 * (1 / (2 * M)) * (N * t_b / 8) - (1 / (2 * M)) ^ 2 * (N * R ^ 2) := by ring
  rw [hid] at hcoeffN
  linarith

/-- A global orientation makes the actual independent-label mean at least `2a*`.
This is exactly an analysis device; the law only sees `M,y`. -/
theorem exists_orientation_ball_mean (R t_b M : ℝ) (y z : ι → ℝ)
    (hR : 0 < R) (ht : 0 < t_b) (hM : M = 16 * R ^ 2 / t_b)
    (hz : ∀ i, z i = 1 ∨ z i = -1)
    (hnorm : ∑ i, y i ^ 2 ≤ (Fintype.card ι : ℝ) * R ^ 2)
    (hcorr : (Fintype.card ι : ℝ) * t_b / 8 ≤ |∑ i, y i * z i|) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (2 * signalThreshold t_b M) * (Fintype.card ι : ℝ) ≤
        ∑ i, σ * z i * ballBiases M y i := by
  obtain ⟨σ, hσ, hs⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      σ * (∑ i, y i * z i) = |∑ i, y i * z i| := by
    by_cases hsign : 0 ≤ ∑ i, y i * z i
    · exact ⟨1, Or.inl rfl, by simp [abs_of_nonneg hsign]⟩
    · exact ⟨-1, Or.inr rfl, by simp [abs_of_nonpos (le_of_not_ge hsign)]⟩
  refine ⟨σ, hσ, ?_⟩
  have hlow := oriented_bias_sum_lower (1 / (2 * M)) σ y z hσ hz
  rw [hs] at hlow
  have hnum := mean_margin_arithmetic (Fintype.card ι : ℝ) R t_b M
    |∑ i, y i * z i| (∑ i, y i ^ 2) (Nat.cast_nonneg _) hR ht hM hcorr hnorm
  have hsum : (∑ i, σ * biases (1 / (2 * M)) y i * z i) =
      ∑ i, σ * z i * ballBiases M y i := by
    rw [ballBiases_eq]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum] at hlow
  exact hnum.trans hlow

/-- The expected absolute normalized label overlap is at least `2a*`. -/
theorem ball_expectation_abs (R t_b M : ℝ) (y z : ι → ℝ)
    (hn : 0 < Fintype.card ι) (hR : 0 < R) (ht : 0 < t_b)
    (hM : M = 16 * R ^ 2 / t_b)
    (hz : ∀ i, z i = 1 ∨ z i = -1)
    (hnorm : ∑ i, y i ^ 2 ≤ (Fintype.card ι : ℝ) * R ^ 2)
    (hcorr : (Fintype.card ι : ℝ) * t_b / 8 ≤ |∑ i, y i * z i|) :
    2 * signalThreshold t_b M ≤ ∫ ω, |overlap z ω| ∂ballRoundingLaw M y := by
  obtain ⟨σ, hσ, hmean⟩ := exists_orientation_ball_mean R t_b M y z hR ht hM hz hnorm hcorr
  exact expectation_abs_ge_of_mean (ballBiases M y) z _ σ
    (2 * signalThreshold t_b M) hn hσ hmean

/-- The exact exponential rounding failure bound used in the proof of A.23.
The threshold is `a*=t_b/(32M)` and the exponent is `n t_b²/(2048M²)`. -/
theorem ball_rounding_failure (R t_b M : ℝ) (y z : ι → ℝ)
    (hn : 0 < Fintype.card ι) (hR : 0 < R) (ht : 0 < t_b)
    (hM : M = 16 * R ^ 2 / t_b)
    (hz : ∀ i, z i = 1 ∨ z i = -1)
    (hnorm : ∑ i, y i ^ 2 ≤ (Fintype.card ι : ℝ) * R ^ 2)
    (hcorr : (Fintype.card ι : ℝ) * t_b / 8 ≤ |∑ i, y i * z i|) :
    (ballRoundingLaw M y).real {ω | |overlap z ω| < signalThreshold t_b M} ≤
      Real.exp (-(Fintype.card ι : ℝ) * t_b ^ 2 / (2048 * M ^ 2)) := by
  obtain ⟨σ, hσ, hmean⟩ := exists_orientation_ball_mean R t_b M y z hR ht hM hz hnorm hcorr
  have hMp : 0 < M := by rw [hM]; positivity
  have ha : 0 < signalThreshold t_b M := by unfold signalThreshold; positivity
  have htail := overlap_lower_tail_of_mean (ballBiases M y) z
    (fun i => clip_mem_Icc (y i / M)) σ (2 * signalThreshold t_b M)
    (signalThreshold t_b M) hn hσ hz ha hmean
  have hthreshold : 2 * signalThreshold t_b M - signalThreshold t_b M = signalThreshold t_b M := by ring
  have hexponent : -(Fintype.card ι : ℝ) * (signalThreshold t_b M) ^ 2 / 2 =
      -(Fintype.card ι : ℝ) * t_b ^ 2 / (2048 * M ^ 2) := by unfold signalThreshold; ring
  simpa only [ballRoundingLaw, hthreshold, hexponent] using htail

end
end KS1694BallRounding
