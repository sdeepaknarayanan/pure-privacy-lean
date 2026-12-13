import Solutions.Lemma41

set_option autoImplicit false

open MeasureTheory
open scoped RealInnerProductSpace

universe u

namespace PurePrivacy1694

open PrivacyAmplification

example :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
      ∀ (n : ℕ) (hn : 0 < n) (ε₀ α β : ℝ), 0 < ε₀ →
        ∀ (hα0 : 0 < α) (hα1 : α ≤ 1), 0 < β → β ≤ 1 / 2 →
          ∀ (D : Type u) (adj : D → D → Prop) (P : D → UnitBallLaw n),
            PureDP (fun d d' => adj d d' ∨ adj d' d) ε₀ (fun d => (P d).1) →
            PureDP (fun d d' => adj d d' ∨ adj d' d) (α * ε₀)
                (fun d => amp hn α β hα0 hα1 (P d)) ∧
              ∀ (d : D) (v₀ : EuclideanSpace ℝ (Fin n)), ‖v₀‖ = 1 →
                ∀ a : ℝ, 0 < a → a ≤ 1 →
                  1 - β ≤ ((P d).1 : Measure (Vec n)).real {v | a ≤ |⟪v, v₀⟫|} →
                  1 - Real.exp (-(n : ℝ)) -
                      4 * Real.exp (-c₁ * a ^ 2 * α ^ 2 * (n : ℝ) *
                        min 1 (Real.log (1 / β) ^ 2 / (n : ℝ) ^ 2)) ≤
                    (amp hn α β hα0 hα1 (P d) : Measure (Vec n)).real
                      {v | c₀ * a * α * min (Real.log (1 / β) / (n : ℝ)) 1 ≤ |⟪v, v₀⟫|} :=
  lemma4_1

example :
    ∀ (a b α : ℝ), 0 < a → a ≤ 1 → 0 < b → ∀ (hα0 : 0 < α) (hα1 : α ≤ 1),
      ∃ threshold rate : ℝ, 0 < threshold ∧ 0 < rate ∧
        ∃ N : ℕ, ∀ (n : ℕ) (hn : 0 < n), N ≤ n →
          ∀ (ε₀ : ℝ), 0 < ε₀ → ∀ (D : Type u) (adj : D → D → Prop) (P : D → UnitBallLaw n),
            PureDP (fun d d' => adj d d' ∨ adj d' d) ε₀ (fun d => (P d).1) →
            ∀ (d : D) (v₀ : EuclideanSpace ℝ (Fin n)), ‖v₀‖ = 1 →
              1 - Real.exp (-b * (n : ℝ)) ≤
                  ((P d).1 : Measure (Vec n)).real {v | a ≤ |⟪v, v₀⟫|} →
              1 - Real.exp (-rate * (n : ℝ)) ≤
                (amp hn α (Real.exp (-b * (n : ℝ))) hα0 hα1 (P d) : Measure (Vec n)).real
                  {v | threshold ≤ |⟪v, v₀⟫|} :=
  lemma4_1_exponential

end PurePrivacy1694

#print axioms PurePrivacy1694.lemma4_1
#print axioms PurePrivacy1694.lemma4_1_exponential
