module

public import Solutions.GridShim
public import Cslib.Probability.PMF
public import Mathlib.Analysis.Calculus.Gradient.Basic

@[expose] public section

set_option autoImplicit false

/-!
# Cited inputs for private partial recovery in the stochastic block model

The finite algorithm uses the three mathematical results below and
`PurePrivacy1694.Cited.GLSWeakOptimization` from `Solutions.CitedAlgorithms`.
The claims below are propositions to be passed as hypotheses.
-/

open MeasureTheory
open scoped BigOperators

namespace PurePrivacy1694.SBMPartial.Cited

/-- Restricted isometry on symmetric matrices of rank at most `r), in the
normalized, ordered-pair sign convention of `KSMain.signSketch`. -/
def RankRIP {n m : ℕ} (r : ℕ) (δ : ℝ) (ξ : Fin m → Fin n → Fin n → Bool) : Prop :=
  ∀ X : Matrix (Fin n) (Fin n) ℝ, X.IsSymm → X.rank ≤ r →
    (1 - δ) * (∑ i, ∑ j, X i j ^ 2) ≤ ∑ k, KSMain.signSketch ξ X k ^ 2 ∧
    ∑ k, KSMain.signSketch ξ X k ^ 2 ≤ (1 + δ) * (∑ i, ∑ j, X i j ^ 2)

/-- Candès–Plan, Theorem 2.3 and the Rademacher case following (2.3).
<https://arxiv.org/pdf/1001.0339>

At any fixed positive distortion below one, the theorem gives a sample
threshold linear in the matrix dimension and target rank, and an exponentially
small failure probability in the sample count. This is its restriction to
square symmetric test matrices and independent Rademacher measurement entries.
The source's unspecified positive failure prefactor and exponential rate are
retained. One may restrict to positive rank at most the matrix dimension. -/
def RandomSignRIP : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ A D c : ℝ, 0 < A ∧ 0 < D ∧ 0 < c ∧
      ∀ n m r : ℕ, 1 ≤ n → 1 ≤ r → r ≤ n → D * n * r ≤ m →
        1 - A * Real.exp (-c * m) ≤
          KSMain.eventProb
            (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → Fin n → Bool))
            {ξ | RankRIP r δ ξ}

/-- Ferone–Nitsch–Trombetti, Theorem 1.1 with `p = 2`.
<https://arxiv.org/pdf/1207.0680v2>

Their optimal ratio of weighted Lipschitz function and gradient norms is
bounded by the diameter divided by `π₂ = π`. Squaring gives this inequality
for functions of weighted mean zero. We use nonempty bounded open convex
domains of positive dimension and integrable weights of positive mass. The
weight need only be nonnegative and logconcave on the domain. The Lipschitz
function and weight are represented by total functions and integrated over
the domain. The gradient is the derivative within the domain. -/
def WeightedPoincare : Prop :=
  ∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (w f : EuclideanSpace ℝ (Fin n) → ℝ),
    0 < n → Ω.Nonempty → IsOpen Ω → Convex ℝ Ω → Bornology.IsBounded Ω →
    IntegrableOn w Ω → (0 < ∫ x in Ω, w x) →
    (∀ x ∈ Ω, 0 ≤ w x) →
    (∀ x ∈ Ω, ∀ y ∈ Ω, ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      w x ^ a * w y ^ (1 - a) ≤ w (a • x + (1 - a) • y)) →
    (∃ L : NNReal, LipschitzOnWith L f Ω) →
    (∫ x in Ω, f x * w x) = 0 →
    (∫ x in Ω, (f x) ^ 2 * w x) ≤
      (Metric.diam Ω / Real.pi) ^ 2 * ∫ x in Ω, ‖gradientWithin f Ω x‖ ^ 2 * w x

/-- Pisier, Theorem 1.1 and Section 4, equation (4.1).
<https://arxiv.org/html/1101.4195>

The rectangular form follows from the square form by padding with zeros.
For real scalars, the rectangle of scalars of absolute value at most one is
the convex hull of sign vectors. Maximizing the absolute bilinear form on
two such rectangles therefore gives the sign bound used here. The conclusion
is restricted to real finite-dimensional Hilbert space and uses Krivine's
constant exactly as quoted in (4.1). -/
def RealGrothendieck : Prop :=
  ∀ (m n k : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : ℝ),
    0 < m → 0 < n → 0 ≤ b →
    (∀ (s : KSMain.Label m) (t : KSMain.Label n),
      |∑ i, ∑ j, A i j * KSMain.sign (s i) * KSMain.sign (t j)| ≤ b) →
    ∀ (u : Fin m → EuclideanSpace ℝ (Fin k)) (v : Fin n → EuclideanSpace ℝ (Fin k)),
      (∀ i, ‖u i‖ ≤ 1) → (∀ j, ‖v j‖ ≤ 1) →
      |∑ i, ∑ j, A i j * inner ℝ (u i) (v j)| ≤
        (Real.pi / (2 * Real.log (1 + Real.sqrt 2))) * b

end PurePrivacy1694.SBMPartial.Cited
