import SparseMean.Bit.Statement
import MaxCut.Coins

/-!
# Theorem 10.1 with a public sketch

The machine's initial sketch coins can be sampled before the corruption is chosen. The machine
receives those coins followed by independent private coins.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace SparseMean.Bit

/-- Run the bit algorithm with a fixed initial coin string and fresh fair coins for the rest
of its budget. -/
def fixedPrefixLaw (A : Inst × List Bool → List ℚ) (coins : ℕ → ℕ) (x : Inst)
    (pre : List Bool) : PMF (List ℚ) :=
  (MaxCut.coins (coins (encInst x).length - pre.length)).map fun tail =>
    A (x, pre ++ tail)

/-- **Theorem 10.1 with public sketch coins.** The prefix length is a function of the
public parameters, mesh and sample size. It fits within the machine's coin budget for each
canonical input. The estimate is pure `ε`-differentially private for every fixed prefix.

With the original sample-size bound, the fair sketch prefix and the clean Gaussian sample
each have their own good event. Given both, every allowed corruption has conditional failure
probability at most `β / 4` over the remaining private coins. A corruption can therefore depend
on both the clean sample and the public sketch coins. -/
def Theorem10_1PublicSketch : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∃ etaQ : ℚ → ℚ, (∀ α : ℚ, 0 < α → (α : ℝ) ≤ c →
      etaOf c α ≤ etaQ α ∧ (etaQ α : ℝ) ≤ 2 * etaOf c α) ∧
    ∃ (A : Inst × List Bool → List ℚ) (coins : ℕ → ℕ) (K D : ℕ)
      (sketchCoins : Params → ℕ → ℕ → ℕ), RunsWithin A coins K D ∧
      ∀ (n d k : ℕ) (R ε α β : ℚ), 1 ≤ k → k ≤ d → 2 ≤ d → 0 < ε → ε ≤ 1 → 0 < β →
        β < 1 / 10 → 0 < α → (α : ℝ) ≤ c → 2 ≤ R →
        (∀ (ℓ₀ : ℕ) (X : Data n d),
          sketchCoins (k, d, R, ε, α, β) ℓ₀ n ≤
            coins (encInst ((k, d, R, ε, α, β), ℓ₀, records X)).length) ∧
        (∀ (ℓ₀ : ℕ) (pre : List Bool), pre.length = sketchCoins (k, d, R, ε, α, β) ℓ₀ n →
          Cslib.Privacy.DifferentiallyPrivate (QNeighbor (n := n) (d := d))
            (fun X => fixedPrefixLaw A coins ((k, d, R, ε, α, β), ℓ₀, records X) pre) ε 0) ∧
        (C * sampleBound d k ε β α R ≤ n →
          let ℓ₀ := meshOf k (etaQ α)
          let a := sketchCoins (k, d, R, ε, α, β) ℓ₀ n
          ∃ Gsk : Set (List Bool),
            (∀ pre ∈ Gsk, pre.length = a) ∧
            (MaxCut.coins a).toOuterMeasure Gskᶜ ≤ ENNReal.ofReal (β / 8) ∧
            ∀ μs : Vec d, IsSparse k μs → ‖μs‖ ≤ R → ∀ Rb : ℚ, RbarOK R n d β Rb →
              ∃ Gdata : Set (Fin n → Vec d),
                sampleLaw μs n Gdataᶜ ≤ ENNReal.ofReal (β / 2) ∧
                ∀ pre ∈ Gsk, ∀ Xs ∈ Gdata, ∀ η₀ : ℝ, η₀ ≤ etaOf c α → ∀ X : Fin n → Vec d,
                  IsCorruption η₀ Xs X →
                  (fixedPrefixLaw A coins ((k, d, R, ε, α, β), ℓ₀,
                      records fun i => roundRec ℓ₀ Rb (X i)) pre).toOuterMeasure
                    {y | (α : ℝ) ^ 2 < ∑ j, (outVec d y j - μs j) ^ 2}
                    ≤ ENNReal.ofReal (β / 4))

end SparseMean.Bit
