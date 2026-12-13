import Solutions.CitedAnalysis

set_option autoImplicit false

/-!
# The lazy Metropolis ball walk: definitions and the mixing target

Source: STOC 2027 submission 1694, Appendix A.4.2, paragraph "Mixing for a fixed
approximate density" (printed p.224), and its use in Lemma A.29 (p.239):

> Let `π` be a logconcave density on a ball of radius `R_*` in dimension `d_*`,
> and suppose `log π` is `L`-Lipschitz. Use a lazy Metropolis ball walk with
> proposal radius `ℓ = min {1/(2(1+L)), R_*/(10 √d_*)}`. […] conductance at
> least `c ℓ / (R_* √d_*)`. […] mixing time `O(Φ⁻² log(M/δ))` to total
> variation `δ` from an `M`-warm start. […] These assertions also hold for a
> fixed density within `e^{±O(ξ)}` of the logconcave density.

This file contains DEFINITIONS and the target statement `BallWalkMixing` only.
Nothing is proved here.

The walk, for a weight `w` that is positive on the closed ball `B(0, R)`: with
probability `1/2` stay; otherwise propose `y` uniformly from the closed ball
`B(x, ℓ)`; reject if `y ∉ B(0, R)`; else move with probability
`min {1, w y / w x}`.
-/

open MeasureTheory ProbabilityTheory Metric
open scoped ENNReal

namespace PurePrivacy1694.BallWalk

open PurePrivacy1694.Cited

variable {d : ℕ}

/-- The uniform proposal on the closed ball of radius `ℓ` about `x`. -/
noncomputable def proposal (ℓ : ℝ) (x : E d) : Measure (E d) :=
  (volume (closedBall x ℓ))⁻¹ • volume.restrict (closedBall x ℓ)

/-- The Metropolis acceptance probability of a move from `x` to `y`. -/
noncomputable def accept (w : E d → ℝ) (R : ℝ) (x y : E d) : ℝ := by
  classical
  exact if y ∈ closedBall (0 : E d) R then min 1 (w y / w x) else 0

/-- Probability of moving away from `x` in a non-lazy step. -/
noncomputable def moveMass (w : E d → ℝ) (R ℓ : ℝ) (x : E d) : ℝ :=
  ∫ y, accept w R x y ∂proposal ℓ x

/-- One step of the lazy Metropolis ball walk, from `x`. -/
noncomputable def stepMeasure (w : E d → ℝ) (R ℓ : ℝ) (x : E d) : Measure (E d) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac x +
    (2 : ℝ≥0∞)⁻¹ •
      ((proposal ℓ x).withDensity (fun y => ENNReal.ofReal (accept w R x y)) +
        ENNReal.ofReal (1 - moveMass w R ℓ x) • Measure.dirac x)

/-- The probability law with unnormalized density `w` on `ℝᵈ`. -/
noncomputable def weightLaw (w : E d → ℝ) : Measure (E d) :=
  (ENNReal.ofReal (∫ x, w x))⁻¹ • volume.withDensity (fun x => ENNReal.ofReal (w x))

/-- The proposal radius of the paper, `min {1/(2(1+L)), R/(10 √d)}`. -/
noncomputable def walkRadius (d : ℕ) (L R : ℝ) : ℝ :=
  min (1 / (2 * (1 + L))) (R / (10 * Real.sqrt d))

/-- **Target: mixing of the ball walk for a near-log-concave weight.**
Fix `d ≥ 1`, `R > 0`, `L ≥ 0`, `0 ≤ ξ ≤ 1`. Let `f` be a log-concave density
that is positive exactly on the closed ball `B(0, R)` and whose logarithm is
`L`-Lipschitz there, and let `w` be a weight with `e^{-ξ} f ≤ c w ≤ e^{ξ} f`
for some `c > 0`. For every proposal radius `0 < ℓ ≤ walkRadius d L R`, the lazy
Metropolis walk for `w` is a Markov kernel, and from every start `σ₀ ≤ M π_w`
it is within `δ` of `π_w` on every event after `m ≥ C (R² d / ℓ²) log (2 M / δ)`
steps, for an absolute constant `C`. The weight must be measurable. The factor `2`
inside the logarithm keeps it at least `log 2`: with `log (M / δ)`, which can be
arbitrarily close to `0`, the bound would allow too few steps. Allowing every smaller radius covers both
A.4.2 (`ℓ = walkRadius`) and Lemma A.29, whose walk uses `ℓ ≤ R / (10 n)`.

The two published inputs, [LV07, Theorem 2.5] and [LV07, Lemma 9.1], are
hypotheses. -/
def BallWalkMixing : Prop :=
  LV07Isoperimetry → LV07Mixing →
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) (R L ξ : ℝ) (f w : E d → ℝ), 1 ≤ d → 0 < R → 0 ≤ L → 0 ≤ ξ → ξ ≤ 1 →
      LogConcave f → Integrable f → ∫ x, f x = 1 → Measurable w →
      {x | 0 < f x} = closedBall 0 R →
      (∀ x ∈ closedBall (0 : E d) R, ∀ y ∈ closedBall (0 : E d) R,
        |Real.log (f x) - Real.log (f y)| ≤ L * dist x y) →
      (∃ c : ℝ, 0 < c ∧ ∀ x, Real.exp (-ξ) * f x ≤ c * w x ∧ c * w x ≤ Real.exp ξ * f x) →
      ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ walkRadius d L R →
      ∃ P : Kernel (E d) (E d), IsMarkovKernel P ∧
        (∀ x, P x = stepMeasure w R ℓ x) ∧
        ∀ (σ₀ : Measure (E d)) (M δ : ℝ), IsProbabilityMeasure σ₀ → 1 ≤ M → 0 < δ → δ < 1 →
          (∀ A, MeasurableSet A → σ₀ A ≤ ENNReal.ofReal M * weightLaw w A) →
          ∀ m : ℕ,
            C * (R ^ 2 * d / ℓ ^ 2) * Real.log (2 * M / δ) ≤ m →
            ∀ S : Set (E d), MeasurableSet S →
              |(stepLaw P σ₀ m S).toReal - (weightLaw w S).toReal| ≤ δ

end PurePrivacy1694.BallWalk
