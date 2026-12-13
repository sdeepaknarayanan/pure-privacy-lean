module

public import Solutions.SBMFinitePrivacy
public import Solutions.SBMFiniteWalk

@[expose] public section

/-!
# From the implemented finite walk to pure privacy (Lemma A.16)

The law here is the actual pushforward of the uniformly sampled finite Boolean tape
under `SBM1694FiniteWalk.run`.  Its transition approximation and ideal-chain mixing
bounds imply an event error bound, hence a multiplicative envelope around a reference
law with a public atom floor, and finally pure privacy on every event.

The per-transition numerical accuracy, the ideal chain's terminal mixing estimate,
the reference atom floor, and reference privacy remain explicit hypotheses.  This
file does not construct or verify the paper's numerical transition algorithm, nor
derive its spectral gap or runtime bounds.
-/

set_option autoImplicit false

namespace PurePrivacy1694.SBM

open scoped BigOperators
open SBM1694FiniteWalk

section TotalVariationEvents

variable {S : Type*} [Fintype S]

/-- A zero-sum signed mass assigns any event at most half its total absolute mass.
The equal total mass is essential for the factor `1/2`. -/
theorem abs_event_sum_le_half_l1 (f : S → ℝ) (hf : ∑ s, f s = 0) (A : Set S)
    [DecidablePred (· ∈ A)] :
    |∑ s, if s ∈ A then f s else 0| ≤ (∑ s, |f s|) / 2 := by
  classical
  let x : ℝ := ∑ s, if s ∈ A then f s else 0
  let y : ℝ := ∑ s, if s ∈ A then 0 else f s
  let u : ℝ := ∑ s, if s ∈ A then |f s| else 0
  let v : ℝ := ∑ s, if s ∈ A then 0 else |f s|
  have hxy : x + y = 0 := by
    dsimp [x, y]
    rw [← Finset.sum_add_distrib]
    convert hf using 1
    apply Finset.sum_congr rfl
    intro s _
    split_ifs <;> simp
  have huv : u + v = ∑ s, |f s| := by
    dsimp [u, v]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs <;> simp
  have hx : |x| ≤ u := by
    dsimp [x, u]
    calc
      |∑ s, if s ∈ A then f s else 0| ≤ ∑ s, |if s ∈ A then f s else 0| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s, if s ∈ A then |f s| else 0 := by
        apply Finset.sum_congr rfl
        intro s _
        split_ifs <;> simp
  have hy : |y| ≤ v := by
    dsimp [y, v]
    calc
      |∑ s, if s ∈ A then 0 else f s| ≤ ∑ s, |if s ∈ A then 0 else f s| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s, if s ∈ A then 0 else |f s| := by
        apply Finset.sum_congr rfl
        intro s _
        split_ifs <;> simp
  have habs : |y| = |x| := by
    have hyx : y = -x := by linarith
    rw [hyx, abs_neg]
  change |x| ≤ _
  linarith

/-- The standard half-L1 definition controls every event with constant one.
Both arguments are normalized PMFs, rather than arbitrary nonnegative masses. -/
theorem eventMass_sub_le_totalVariation (p r : PMF S) (A : Set S) :
    |eventMass (mass p) A - eventMass (mass r) A| ≤ totalVariation p r := by
  classical
  have hzero : ∑ s, (mass p s - mass r s) = 0 := by
    rw [Finset.sum_sub_distrib, mass_sum, mass_sum]
    ring
  have hevent : eventMass (mass p) A - eventMass (mass r) A =
      ∑ s, if s ∈ A then mass p s - mass r s else 0 := by
    unfold eventMass
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs <;> simp
  rw [hevent]
  exact abs_event_sum_le_half_l1 (fun s => mass p s - mass r s) hzero A

/-- In particular, singleton error has no extra factor of two. -/
theorem mass_sub_le_totalVariation (p r : PMF S) (s : S) :
    |mass p s - mass r s| ≤ totalVariation p r := by
  simpa only [eventMass_singleton] using eventMass_sub_le_totalVariation p r {s}

end TotalVariationEvents

section ImplementedSampler

variable {D S : Type*} [Fintype S] {q : ℕ}

/-- Event accuracy of the executable finite-tape loop, with separate numerical
transition and ideal-chain mixing budgets. -/
theorem run_eventMass_error_le (step : S → BitBlock q → S)
    (K : S → PMF S) (π : PMF S) (T : ℕ) (s : S) (η μ : ℝ)
    (hrow : ∀ x, totalVariation (kernel step x) (K x) ≤ η)
    (hmix : totalVariation (walkLaw K T s) π ≤ μ) (A : Set S) :
    |eventMass (mass ((tapeLaw q T).map (run step s))) A - eventMass (mass π) A| ≤
      (T : ℝ) * η + μ := by
  exact (eventMass_sub_le_totalVariation _ _ A).trans
    (run_totalVariation_le step K π hrow T s hmix)

/-- A public atom floor converts the implemented walk's accumulated TV error into
the two-sided exponential envelope used in Lemma A.16. -/
theorem run_exp_envelope_of_error_budget (step : S → BitBlock q → S)
    (K : S → PMF S) (π : PMF S) (T : ℕ) (s : S) (η μ a p₀ : ℝ)
    (hrow : ∀ x, totalVariation (kernel step x) (K x) ≤ η)
    (hmix : totalVariation (walkLaw K T s) π ≤ μ)
    (hp₀ : 0 ≤ p₀) (hfloor : ∀ v, p₀ ≤ mass π v)
    (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hbudget : (T : ℝ) * η + μ ≤ a * p₀ / 16) (v : S) :
    Real.exp (-a) * mass π v ≤ mass ((tapeLaw q T).map (run step s)) v ∧
      mass ((tapeLaw q T).map (run step s)) v ≤ Real.exp a * mass π v := by
  apply exp_envelope_of_abs_error (mass π v)
    (mass ((tapeLaw q T).map (run step s)) v) p₀ ((T : ℝ) * η + μ) a
    hp₀ (hfloor v) ha ha1 _ hbudget
  exact (mass_sub_le_totalVariation _ _ v).trans
    (run_totalVariation_le step K π hrow T s hmix)

/-- Pure privacy for the output of the actual finite Boolean-tape implementation.
All analytical input is stated for the reference law and the ideal/implemented
transition kernels; the privacy conclusion concerns the executed sampler law. -/
theorem run_finitePureDP_of_error_budget
    (adj : D → D → Prop) (step : D → S → BitBlock q → S)
    (K : D → S → PMF S) (π : D → PMF S) (T : ℕ) (start : D → S)
    (ε a p₀ η μ : ℝ)
    (hpriv : ∀ d d', adj d d' → ∀ v,
      mass (π d) v ≤ Real.exp ε * mass (π d') v)
    (hp₀ : 0 ≤ p₀) (hfloor : ∀ d v, p₀ ≤ mass (π d) v)
    (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hrow : ∀ d s, totalVariation (kernel (step d) s) (K d s) ≤ η)
    (hmix : ∀ d, totalVariation (walkLaw (K d) T (start d)) (π d) ≤ μ)
    (hbudget : (T : ℝ) * η + μ ≤ a * p₀ / 16) :
    FinitePureDP adj
      (fun d => mass ((tapeLaw q T).map (run (step d) (start d)))) (ε + 2 * a) := by
  apply finite_pureDP_of_event_error adj (fun d => mass (π d)) _
    ε a p₀ ((T : ℝ) * η + μ) hpriv hp₀ hfloor ha ha1 _ hbudget
  intro d A
  exact run_eventMass_error_le (step d) (K d) (π d) T (start d) η μ
    (hrow d) (hmix d) A

/-- Lemma A.16's stated allocation: half the error budget for numerical transitions,
half for ideal-chain mixing, with the paper's small-`a` range. -/
theorem run_finitePureDP_of_half_budgets
    (adj : D → D → Prop) (step : D → S → BitBlock q → S)
    (K : D → S → PMF S) (π : D → PMF S) (T : ℕ) (start : D → S)
    (ε a p₀ η δ : ℝ)
    (hpriv : ∀ d d', adj d d' → ∀ v,
      mass (π d) v ≤ Real.exp ε * mass (π d') v)
    (hp₀ : 0 ≤ p₀) (hfloor : ∀ d v, p₀ ≤ mass (π d) v)
    (ha : 0 ≤ a) (ha_small : a ≤ 1 / 1000)
    (hrow : ∀ d s, totalVariation (kernel (step d) s) (K d s) ≤ η)
    (hnum : (T : ℝ) * η ≤ δ / 2)
    (hmix : ∀ d, totalVariation (walkLaw (K d) T (start d)) (π d) ≤ δ / 2)
    (hδ : δ ≤ a * p₀ / 16) :
    FinitePureDP adj
      (fun d => mass ((tapeLaw q T).map (run (step d) (start d)))) (ε + 2 * a) := by
  apply run_finitePureDP_of_error_budget adj step K π T start ε a p₀ η (δ / 2)
    hpriv hp₀ hfloor ha (by linarith) hrow hmix
  linarith

end ImplementedSampler

end PurePrivacy1694.SBM
