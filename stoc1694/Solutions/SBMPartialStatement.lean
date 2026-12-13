import Solutions.SBMPartialCited
import Solutions.KSMainStatement

set_option autoImplicit false

/-!
# Theorem 7.1: private partial recovery

Source: `sections/sbm_high_accuracy/main.tex` at `2e542b4`,
labels `thm:sbm-partial`, `sha:eq:partial-conditions` and `sha:eq:partial-guarantee`.
This file contains only definitions. The four external hypotheses of the final
proof are `PurePrivacy1694.Cited.GLSWeakOptimization` and this namespace's
`Cited.RandomSignRIP`, `Cited.WeightedPoincare` and `Cited.RealGrothendieck`.
-/

namespace PurePrivacy1694.SBMPartial

/-- Public accuracy choice from the finite implementation. The algorithm
receives `m` in unary and uses the exact dyadic working accuracy `1/m`. -/
def AccuracyEncoding (α : ℝ) (m : ℕ) : Prop :=
  (∃ k : ℕ, m = 2 ^ k) ∧ α / 4 < (1 : ℝ) / m ∧ (1 : ℝ) / m ≤ α / 2

/-- The public accuracy word paired with the encoded graph. Its length is
`2*m + 1 + (n + 1 + n*n)`. Thus the same `RandAlg` for a fixed privacy budget
gives a polynomial in `n` and `1/α` for all `m` encoding `α`. -/
def input {n : ℕ} (m : ℕ) (G : KSMain.Graph n) : List Bool :=
  bitPair (List.replicate m true) (KSMain.encodeGraph G)

/-- Discrete law of the recovered labels for the given public accuracy. -/
noncomputable def labelLaw (A : RandAlg) {n : ℕ} (m : ℕ) (G : KSMain.Graph n) :
    PMF (KSMain.Label n) :=
  (A.law (input m G)).map (KSMain.decodeLabel n)

/-- Equation immediately before Theorem 7.1, using the better global sign. -/
noncomputable def error {n : ℕ} (x y : KSMain.Label n) : ℝ :=
  (1 / 2) * (1 - KSMain.absOverlap x y)

/-- Domain of the Bernoulli SBM in (7.1) for every planted labeling.
For `d > 0` and `0 < γ ≤ 1` this is the condition that the largest
edge probability, obtained at an agreeing pair, is at most one. -/
def ValidSBM (n : ℕ) (d γ : ℝ) : Prop :=
  d * (1 + γ) ≤ n

/-- One uniform polynomial-bit algorithm per `ε`, covering every public
accuracy, every graph and tape at that accuracy, and every planted labeling
in the domain of the stated model. -/
def PrivatePartialRecovery : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ ε : ℝ, 0 < ε → ∃ A : RandAlg,
      ∀ α : ℝ, 0 < α → α < 1 / 2 → ∃ m : ℕ, AccuracyEncoding α m ∧
        ∀ n : ℕ, 2 ≤ n →
          (∀ (G : KSMain.Graph n)
              (tape : Fin (A.bits.eval (input m G).length) → Bool),
            (A.run (input m G) (List.ofFn tape)).length = n) ∧
          KSMain.PureDP KSMain.EdgeAdjacent ε (fun G : KSMain.Graph n => labelLaw A m G) ∧
          ∀ d γ : ℝ, 0 < d → 0 < γ → γ ≤ 1 → ValidSBM n d γ →
            C / α ^ 4 ≤ γ ^ 2 * d → C / α ^ 2 ≤ ε * γ * d →
            ∀ x : KSMain.Label n,
              1 - 10 * Real.exp (-(n : ℝ)) ≤
                KSMain.eventProb ((KSMain.sbmLaw d γ x).bind fun G => labelLaw A m G)
                  {y | error y x ≤ α}

end PurePrivacy1694.SBMPartial
