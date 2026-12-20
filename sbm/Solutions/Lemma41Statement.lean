import Solutions.KSUtility

set_option autoImplicit false

/-! The statements of Lemma 4.1 and its exponential-utility consequence. -/

open MeasureTheory
open scoped RealInnerProductSpace

universe u

namespace PurePrivacy1694.PrivacyAmplification

noncomputable section

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A probability law concentrated on the closed Euclidean unit ball. -/
def UnitBallLaw (n : ℕ) :=
  {P : ProbabilityMeasure (Vec n) // ∀ᵐ v ∂(P : Measure (Vec n)), ‖v‖ ≤ 1}

/-- Dataset adjacency is an unordered pair. -/
def Adjacent {D : Type u} (adj : D → D → Prop) (d d' : D) : Prop :=
  adj d d' ∨ adj d' d

/-- The Gaussian smoothing scale at flattening power `α / 2`. -/
def smoothingScale (n : ℕ) (α β : ℝ) : ℝ :=
  (16 / Real.sqrt (α / 2)) * max 1 ((n : ℝ) / Real.log (1 / β))

/-- The direction of a sample, with the division at zero interpreted as zero. -/
def direction {n : ℕ} (y : Vec n) : Vec n :=
  ‖y‖⁻¹ • y

/-- Smooth, flatten with power `α / 2`, and take the direction of the resulting draw. -/
def amp {n : ℕ} (hn : 0 < n) (α β : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (P : UnitBallLaw n) : ProbabilityMeasure (Vec n) :=
  let flattened : ProbabilityMeasure (Vec n) :=
    ⟨KSUtility.flattenedSmoothedLaw (P.1 : Measure (Vec n)) (α / 2) (smoothingScale n α β),
      KSUtility.flattenedSmoothedLaw_isProbability hn (P.1 : Measure (Vec n)) P.2
        (α / 2) (smoothingScale n α β) (by positivity) (by linarith)
        (by
          unfold smoothingScale
          exact mul_pos (div_pos (by norm_num) (Real.sqrt_pos.2 (by positivity)))
            (zero_lt_one.trans_le (le_max_left _ _)))⟩
  flattened.map
    (measurable_norm.inv.smul measurable_id : Measurable (direction (n := n))).aemeasurable

/-- The assertion of Lemma 4.1, with the transformation from its proof. -/
def Lemma41 : Prop :=
  ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧
    ∀ (n : ℕ) (hn : 0 < n) (ε₀ α β : ℝ), 0 < ε₀ →
      ∀ (hα0 : 0 < α) (hα1 : α ≤ 1), 0 < β → β ≤ 1 / 2 →
        ∀ (D : Type u) (adj : D → D → Prop) (P : D → UnitBallLaw n),
          PureDP (Adjacent adj) ε₀ (fun d => (P d).1) →
          PureDP (Adjacent adj) (α * ε₀) (fun d => amp hn α β hα0 hα1 (P d)) ∧
          ∀ (d : D) (v₀ : Vec n), ‖v₀‖ = 1 → ∀ a : ℝ, 0 < a → a ≤ 1 →
            1 - β ≤ ((P d).1 : Measure (Vec n)).real {v | a ≤ |⟪v, v₀⟫|} →
            1 - Real.exp (-(n : ℝ)) -
                4 * Real.exp (-c₁ * a ^ 2 * α ^ 2 * (n : ℝ) *
                  min 1 (Real.log (1 / β) ^ 2 / (n : ℝ) ^ 2)) ≤
              (amp hn α β hα0 hα1 (P d) : Measure (Vec n)).real
                {v | c₀ * a * α * min (Real.log (1 / β) / (n : ℝ)) 1 ≤ |⟪v, v₀⟫|}

/-- The utility conclusion for `β = exp (-b * n)`, with explicit asymptotic quantifiers. -/
def ExponentialUtility : Prop :=
  ∀ (a b α : ℝ), 0 < a → a ≤ 1 → 0 < b → ∀ (hα0 : 0 < α) (hα1 : α ≤ 1),
    ∃ threshold rate : ℝ, 0 < threshold ∧ 0 < rate ∧
      ∃ N : ℕ, ∀ (n : ℕ) (hn : 0 < n), N ≤ n →
        ∀ (ε₀ : ℝ), 0 < ε₀ → ∀ (D : Type u) (adj : D → D → Prop) (P : D → UnitBallLaw n),
          PureDP (Adjacent adj) ε₀ (fun d => (P d).1) →
          ∀ (d : D) (v₀ : Vec n), ‖v₀‖ = 1 →
            1 - Real.exp (-b * (n : ℝ)) ≤
                ((P d).1 : Measure (Vec n)).real {v | a ≤ |⟪v, v₀⟫|} →
            1 - Real.exp (-rate * (n : ℝ)) ≤
              (amp hn α (Real.exp (-b * (n : ℝ))) hα0 hα1 (P d) : Measure (Vec n)).real
                {v | threshold ≤ |⟪v, v₀⟫|}

end

end PurePrivacy1694.PrivacyAmplification
