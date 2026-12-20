module

public import Solutions.SBMTransitionAccuracy
public import Solutions.SBMSamplerTransfer

@[expose] public section

set_option autoImplicit false

/-!
The finite sampler of A16 from certified rational transition intervals onward.
This theorem joins the actual downward rounding, cumulative-ticket sampling,
Boolean-tape execution, TV telescoping and pure-privacy transfer.

Open analytical inputs are explicit: constructing the certified intervals,
the reference atom floor/privacy, and the ideal chain's mixing estimate.
No claim about the cost of computing the supplied lower endpoints is made.
-/

namespace PurePrivacy1694.SBM

open SBM1694FiniteWalk

/-- Pure privacy of the implemented rounded-neighbor walk, from certified lower
intervals and the reference-chain estimates in the finite construction. -/
theorem finite_sampler_pureDP_from_intervals
    {D S : Type*} [Fintype S] {q m : ℕ}
    (adj : D → D → Prop) (lower : D → S → Fin m → ℚ)
    (next : S → Fin m → S) (p : D → S → Fin m → ℝ)
    (hp : ∀ d s i, 0 ≤ p d s i) (hsum : ∀ d s, ∑ i, p d s i ≤ 1)
    (π : D → PMF S) (T : ℕ) (start : S) (ε a p₀ ζ δ : ℝ)
    (hlower : ∀ d s i, (lower d s i : ℝ) ≤ p d s i)
    (hwidth : ∀ d s i, p d s i - lower d s i ≤ ζ)
    (hpriv : ∀ d d', adj d d' → ∀ v,
      mass (π d) v ≤ Real.exp ε * mass (π d') v)
    (hp₀ : 0 ≤ p₀) (hfloor : ∀ d v, p₀ ≤ mass (π d) v)
    (ha : 0 ≤ a) (ha_small : a ≤ 1 / 1000)
    (hnum : (T : ℝ) * (m * (ζ + (2 ^ q : ℝ)⁻¹)) ≤ δ / 2)
    (hmix : ∀ d, totalVariation
      (walkLaw (fun s => (remainderPMF (p d s) (hp d s) (hsum d s)).map
        (neighborDecode next s)) T start) (π d) ≤ δ / 2)
    (hδ : δ ≤ a * p₀ / 16) :
    FinitePureDP adj
      (fun d => mass ((tapeLaw q T).map
        (run (roundedNeighborStep (q := q) (lower d) next) start))) (ε + 2 * a) := by
  apply run_finitePureDP_of_half_budgets adj
    (fun d => roundedNeighborStep (q := q) (lower d) next)
    (fun d s => (remainderPMF (p d s) (hp d s) (hsum d s)).map (neighborDecode next s))
    π T (fun _ => start) ε a p₀ (m * (ζ + (2 ^ q : ℝ)⁻¹)) δ
    hpriv hp₀ hfloor ha ha_small _ hnum hmix hδ
  intro d s
  exact roundedNeighborStep_totalVariation_le (lower d) next (p d) ζ
    (hp d) (hlower d) (hwidth d) (hsum d) s

end PurePrivacy1694.SBM
