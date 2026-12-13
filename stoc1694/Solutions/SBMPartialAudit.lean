import Solutions.SBMPartialFinal

set_option autoImplicit false

open PurePrivacy1694

example :
    PurePrivacy1694.Cited.GLSWeakOptimization →
    SBMPartial.Cited.RandomSignRIP →
    SBMPartial.Cited.WeightedPoincare →
    SBMPartial.Cited.RealGrothendieck →
    ∃ C : ℝ, 0 < C ∧
      ∀ ε : ℝ, 0 < ε → ∃ A : RandAlg,
        ∀ α : ℝ, 0 < α → α < 1 / 2 → ∃ m : ℕ,
          ((∃ k : ℕ, m = 2 ^ k) ∧ α / 4 < (1 : ℝ) / m ∧ (1 : ℝ) / m ≤ α / 2) ∧
          ∀ n : ℕ, 2 ≤ n →
            (∀ (G : KSMain.Graph n)
                (tape : Fin (A.bits.eval (SBMPartial.input m G).length) → Bool),
              (A.run (SBMPartial.input m G) (List.ofFn tape)).length = n) ∧
            KSMain.PureDP KSMain.EdgeAdjacent ε
              (fun G : KSMain.Graph n => SBMPartial.labelLaw A m G) ∧
            ∀ d γ : ℝ, 0 < d → 0 < γ → γ ≤ 1 → d * (1 + γ) ≤ n →
              C / α ^ 4 ≤ γ ^ 2 * d → C / α ^ 2 ≤ ε * γ * d →
              ∀ x : KSMain.Label n,
                1 - 10 * Real.exp (-(n : ℝ)) ≤
                  KSMain.eventProb ((KSMain.sbmLaw d γ x).bind fun G =>
                    SBMPartial.labelLaw A m G)
                    {y | (1 / 2) * (1 - KSMain.absOverlap y x) ≤ α} :=
  @PurePrivacy1694.theorem7_1

#print axioms PurePrivacy1694.theorem7_1
