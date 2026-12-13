import Solutions.KSOuterPrivacy
import Solutions.KSDyadicCoins

/-!
# Mixture couplings for Lemma A.35 (uniform approximation on canonical labels)

Submitted paper #1694, "Pure privacy for structured problems in polynomial time",
Lemma A.35 (Uniform approximation on canonical labels), printed p.248 (PDF p.249), and
the mixtures (A.51), (A.55), (A.57), the canonicalization (A.58) and the tolerance (A.59)
`τ_n^fin = 2^{-30n}`.

This file contains only generic statements about laws; it defines no algorithm.

* `EventClose μ ν ε` says that `|μ S - ν S| ≤ ε` for every measurable event `S`.
  On a countable space with measurable singletons every set is measurable
  (`eventClose_iff_forall`), so the event bounds of Lemmas A.33 and A.34 give it
  directly (`eventClose_of_forall`).
* Closure properties: symmetry, triangle inequality, push-forward (`EventClose.map`),
  a common kernel on a finite space (`EventClose.bind_common`), and averaging over any
  probability law of indices (`eventClose_lintegral`, `eventClose_bind`).
* Conversion to the half-`ℓ¹` distance of `SBM1694FiniteWalk.totalVariation`
  (`totalVariation_le_of_eventMass`, `totalVariation_toPMF_le`,
  `totalVariation_canonicalLaw_le`), and back (`abs_eventMass_sub_le_totalVariation`):
  on a finite type the half-`ℓ¹` distance is the largest event difference.
* Mixtures with approximate coins (`eventClose_mix`), with one branch shared exactly,
  and the three-level mixture of (A.51), (A.55), (A.57) (`eventClose_nested`), including
  the depth-zero case where both laws take the reference branch with probability one.
* Dyadic coin precision: `30n + 4` bits per coin keep three coins within `τ_n^fin / 4`.
* The abstract form of Lemma A.35 (`lemmaA35_abstract`, `lemmaA35_of_label_bounds`,
  `lemmaA35_depth_zero`, `lemmaA35_reference`, `lemmaA35_family`, `lemmaA35_dyadic`): leaf errors `τ/4` for the
  walk and the reference, and coin errors `τ/4` in total, give
  `totalVariation (canonicalLaw n Pf'') (canonicalLaw n P'') ≤ τ` with `τ = 2^{-30n}`.
  Here `P, V, v, lam, ρ` are the comparison leaves and coins and `Pf, Vf, vf, lamf, ρf`
  their finite counterparts. The proof gives the sharper bound `τ/2`, because the two
  leaves lie in different branches of the outer coin; the paper's union bound gives `3τ/4`.
* Bridges: `mixtureMeasure_eq_ofReal`, `extension_coe_of_cert` and
  `extension_coe_of_not_cert` (the law (5.1) used by `numericalExtension`),
  canonicalization of a global sign flip (`map_canonicalize_symmetrize`), and PMF laws
  (`canonicalLaw_toMeasure_eq`).
-/

set_option autoImplicit false

namespace PurePrivacy1694.KSMix

open MeasureTheory
open scoped BigOperators ENNReal
open SBM1694FiniteWalk

/-! ### Event closeness -/

section EventClose

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Two measures are `ε`-close on events when their real masses of every measurable set
differ by at most `ε`. -/
def EventClose (μ ν : Measure α) (ε : ℝ) : Prop :=
  ∀ S : Set α, MeasurableSet S → |(μ S).toReal - (ν S).toReal| ≤ ε

/-- An event bound on all sets, as in Lemmas A.33 and A.34, gives event closeness. -/
theorem eventClose_of_forall {μ ν : Measure α} {ε : ℝ}
    (h : ∀ S : Set α, |(μ S).toReal - (ν S).toReal| ≤ ε) : EventClose μ ν ε :=
  fun S _ => h S

/-- On a countable space with measurable singletons, event closeness is the bound on all
sets. -/
theorem eventClose_iff_forall [Countable α] [MeasurableSingletonClass α]
    {μ ν : Measure α} {ε : ℝ} :
    EventClose μ ν ε ↔ ∀ S : Set α, |(μ S).toReal - (ν S).toReal| ≤ ε :=
  ⟨fun h S => h S (Set.to_countable S).measurableSet, eventClose_of_forall⟩

/-- The tolerance of an event bound is nonnegative. -/
theorem EventClose.nonneg {μ ν : Measure α} {ε : ℝ} (h : EventClose μ ν ε) : 0 ≤ ε :=
  (abs_nonneg _).trans (h ∅ MeasurableSet.empty)

/-- Every measure is `0`-close to itself. -/
theorem eventClose_refl (μ : Measure α) : EventClose μ μ 0 := fun S _ => by simp

/-- Event closeness is symmetric. -/
theorem EventClose.symm {μ ν : Measure α} {ε : ℝ} (h : EventClose μ ν ε) :
    EventClose ν μ ε := fun S hS => by
  rw [abs_sub_comm]
  exact h S hS

/-- Event closeness is monotone in the tolerance. -/
theorem EventClose.mono {μ ν : Measure α} {ε ε' : ℝ} (h : EventClose μ ν ε)
    (hε : ε ≤ ε') : EventClose μ ν ε' := fun S hS => (h S hS).trans hε

/-- Triangle inequality for event closeness. -/
theorem EventClose.trans {μ ν ρ : Measure α} {ε₁ ε₂ : ℝ} (h₁ : EventClose μ ν ε₁)
    (h₂ : EventClose ν ρ ε₂) : EventClose μ ρ (ε₁ + ε₂) := fun S hS => by
  have e : (μ S).toReal - (ρ S).toReal =
      ((μ S).toReal - (ν S).toReal) + ((ν S).toReal - (ρ S).toReal) := by ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add (h₁ S hS) (h₂ S hS))

/-- Event closeness is preserved by the push-forward along a measurable map. -/
theorem EventClose.map {μ ν : Measure α} {ε : ℝ} (h : EventClose μ ν ε) {f : α → β}
    (hf : Measurable f) : EventClose (μ.map f) (ν.map f) ε := fun S hS => by
  rw [Measure.map_apply hf hS, Measure.map_apply hf hS]
  exact h _ (hf hS)

end EventClose

/-! ### Finite sums and expectations of `[0,1]`-valued functions -/

section FiniteSums

private theorem weighted_sub_le {ι : Type*} [Fintype ι] (a b g : ι → ℝ)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    ∑ x, g x * a x - ∑ x, g x * b x ≤
      ∑ x ∈ Finset.univ.filter (fun x => b x ≤ a x), a x -
        ∑ x ∈ Finset.univ.filter (fun x => b x ≤ a x), b x := by
  classical
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro x _
  split_ifs with h
  · have h' : 0 ≤ a x - b x := sub_nonneg.mpr h
    nlinarith [mul_nonneg (sub_nonneg.mpr (hg1 x)) h']
  · push Not at h
    nlinarith [mul_nonneg (hg0 x) (sub_nonneg.mpr h.le)]

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private theorem toReal_measure_finset [MeasurableSingletonClass α] (μ : Measure α)
    [IsFiniteMeasure μ] (A : Finset α) :
    ∑ x ∈ A, (μ {x}).toReal = (μ (A : Set α)).toReal := by
  rw [← ENNReal.toReal_sum (fun x _ => measure_ne_top μ {x}), sum_measure_singleton]

private theorem toReal_lintegral_fintype [Fintype α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ≥0∞) (hf : ∀ x, f x ≤ 1) :
    (∫⁻ x, f x ∂μ).toReal = ∑ x, (f x).toReal * (μ {x}).toReal := by
  rw [lintegral_fintype, ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top (hf x)) (measure_ne_top μ {x}))]
  simp only [ENNReal.toReal_mul]

private theorem lintegral_sub_le [Fintype α] [MeasurableSingletonClass α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ε : ℝ}
    (h : EventClose μ ν ε) (f : α → ℝ≥0∞) (hf : ∀ x, f x ≤ 1) :
    (∫⁻ x, f x ∂μ).toReal - (∫⁻ x, f x ∂ν).toReal ≤ ε := by
  classical
  rw [toReal_lintegral_fintype μ f hf, toReal_lintegral_fintype ν f hf]
  set A := Finset.univ.filter (fun x => (ν {x}).toReal ≤ (μ {x}).toReal)
  have hw := weighted_sub_le (fun x => (μ {x}).toReal) (fun x => (ν {x}).toReal)
    (fun x => (f x).toReal) (fun x => ENNReal.toReal_nonneg)
    (fun x => ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hf x))
  rw [toReal_measure_finset μ A, toReal_measure_finset ν A] at hw
  exact hw.trans ((le_abs_self _).trans (h _ A.measurableSet))

/-- On a finite space, `ε`-close finite measures have `ε`-close expectations of every
function with values in `[0,1]`. -/
theorem EventClose.abs_lintegral_sub_le [Fintype α] [MeasurableSingletonClass α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ε : ℝ}
    (h : EventClose μ ν ε) (f : α → ℝ≥0∞) (hf : ∀ x, f x ≤ 1) :
    |(∫⁻ x, f x ∂μ).toReal - (∫⁻ x, f x ∂ν).toReal| ≤ ε :=
  abs_sub_le_iff.mpr ⟨lintegral_sub_le h f hf, lintegral_sub_le h.symm f hf⟩

/-- On a finite space, binding with a common Markov kernel preserves event closeness. -/
theorem EventClose.bind_common [Fintype α] [MeasurableSingletonClass α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ε : ℝ}
    (h : EventClose μ ν ε) (κ : α → Measure β) [∀ x, IsProbabilityMeasure (κ x)] :
    EventClose (μ.bind κ) (ν.bind κ) ε := by
  intro S hS
  rw [Measure.bind_apply hS (measurable_of_countable κ).aemeasurable,
    Measure.bind_apply hS (measurable_of_countable κ).aemeasurable]
  exact h.abs_lintegral_sub_le (fun x => κ x S) (fun x => prob_le_one)

end FiniteSums

/-! ### Averaging over a law of indices -/

section Averaging

variable {α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι]

private theorem le_add_ofReal_of_toReal {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) {ε : ℝ}
    (hε : 0 ≤ ε) (h : a.toReal - b.toReal ≤ ε) : a ≤ b + ENNReal.ofReal ε := by
  rw [← ENNReal.toReal_le_toReal ha (ENNReal.add_ne_top.mpr ⟨hb, ENNReal.ofReal_ne_top⟩),
    ENNReal.toReal_add hb ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε]
  linarith

private theorem lintegral_toReal_sub_le (π : Measure ι) [IsProbabilityMeasure π]
    (f g : ι → ℝ≥0∞) (hf : ∀ t, f t ≤ 1) (hg : ∀ t, g t ≤ 1) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ t, (f t).toReal - (g t).toReal ≤ ε) :
    (∫⁻ t, f t ∂π).toReal - (∫⁻ t, g t ∂π).toReal ≤ ε := by
  have hfin : ∀ t, ∀ u : ι → ℝ≥0∞, (∀ t, u t ≤ 1) → u t ≠ ⊤ :=
    fun t u hu => ne_top_of_le_ne_top ENNReal.one_ne_top (hu t)
  have hint : ∀ u : ι → ℝ≥0∞, (∀ t, u t ≤ 1) → ∫⁻ t, u t ∂π ≠ ⊤ := by
    intro u hu
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc ∫⁻ t, u t ∂π ≤ ∫⁻ _t, 1 ∂π := lintegral_mono hu
      _ = 1 := by simp
  have hpt : ∀ t, f t ≤ g t + ENNReal.ofReal ε :=
    fun t => le_add_ofReal_of_toReal (hfin t f hf) (hfin t g hg) hε (h t)
  have hle : ∫⁻ t, f t ∂π ≤ ∫⁻ t, g t ∂π + ENNReal.ofReal ε := by
    calc ∫⁻ t, f t ∂π ≤ ∫⁻ t, (g t + ENNReal.ofReal ε) ∂π := lintegral_mono hpt
      _ = ∫⁻ t, g t ∂π + ENNReal.ofReal ε := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have := (ENNReal.toReal_le_toReal (hint f hf)
    (ENNReal.add_ne_top.mpr ⟨hint g hg, ENNReal.ofReal_ne_top⟩)).mpr hle
  rw [ENNReal.toReal_add (hint g hg) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε] at this
  linarith

/-- Averaging over any probability law of indices preserves a uniform event bound; no
measurability in the index is needed. -/
theorem eventClose_lintegral (π : Measure ι) [IsProbabilityMeasure π]
    (μ ν : ι → Measure α) [∀ t, IsProbabilityMeasure (μ t)]
    [∀ t, IsProbabilityMeasure (ν t)] {ε : ℝ} (h : ∀ t, EventClose (μ t) (ν t) ε)
    (S : Set α) (hS : MeasurableSet S) :
    |(∫⁻ t, μ t S ∂π).toReal - (∫⁻ t, ν t S ∂π).toReal| ≤ ε := by
  have : Nonempty ι := nonempty_of_isProbabilityMeasure π
  have hε : 0 ≤ ε := (h (Classical.arbitrary ι)).nonneg
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · exact lintegral_toReal_sub_le π _ _ (fun t => prob_le_one) (fun t => prob_le_one) hε
      (fun t => (le_abs_self _).trans (h t S hS))
  · exact lintegral_toReal_sub_le π _ _ (fun t => prob_le_one) (fun t => prob_le_one) hε
      (fun t => (le_abs_self _).trans ((h t).symm S hS))

/-- The averaged laws `π.bind μ` and `π.bind ν` inherit a uniform event bound. -/
theorem eventClose_bind (π : Measure ι) [IsProbabilityMeasure π]
    {μ ν : ι → Measure α} (hμ : AEMeasurable μ π) (hν : AEMeasurable ν π)
    [∀ t, IsProbabilityMeasure (μ t)] [∀ t, IsProbabilityMeasure (ν t)] {ε : ℝ}
    (h : ∀ t, EventClose (μ t) (ν t) ε) : EventClose (π.bind μ) (π.bind ν) ε := by
  intro S hS
  rw [Measure.bind_apply hS hμ, Measure.bind_apply hS hν]
  exact eventClose_lintegral π μ ν h S hS

/-- Kernel form of `eventClose_bind`: averaging two Markov kernels over a common law. -/
theorem eventClose_bind_kernel (π : Measure ι) [IsProbabilityMeasure π]
    (κ η : ProbabilityTheory.Kernel ι α) [ProbabilityTheory.IsMarkovKernel κ]
    [ProbabilityTheory.IsMarkovKernel η] {ε : ℝ} (h : ∀ t, EventClose (κ t) (η t) ε) :
    EventClose (π.bind κ) (π.bind η) ε :=
  eventClose_bind π κ.measurable.aemeasurable η.measurable.aemeasurable h

end Averaging

/-! ### Conversion to total variation on a finite space -/

section TotalVariation

/-- On a finite type, a uniform bound on event differences of two PMFs bounds their
total variation (half the `ℓ¹` distance). -/
theorem totalVariation_le_of_eventMass {S : Type*} [Fintype S] (p r : PMF S) {ε : ℝ}
    (h : ∀ A : Set S, |SBM.eventMass (mass p) A - SBM.eventMass (mass r) A| ≤ ε) :
    totalVariation p r ≤ ε := by
  classical
  set A : Set S := {s | mass r s ≤ mass p s} with hA
  have hsplit : ∑ s, |mass p s - mass r s| =
      (SBM.eventMass (mass p) A - SBM.eventMass (mass r) A) +
        (SBM.eventMass (mass r) Aᶜ - SBM.eventMass (mass p) Aᶜ) := by
    unfold SBM.eventMass
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : mass r s ≤ mass p s
    · have h1 : s ∈ A := hs
      have h2 : s ∉ Aᶜ := fun h => h h1
      rw [if_pos h1, if_pos h1, if_neg h2, if_neg h2, abs_of_nonneg (sub_nonneg.mpr hs)]
      ring
    · have h1 : s ∉ A := hs
      have h2 : s ∈ Aᶜ := h1
      rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2,
        abs_of_neg (sub_neg.mpr (lt_of_not_ge hs))]
      ring
  have hA1 := (le_abs_self _).trans (h A)
  have hA2 := (neg_abs_le _).trans' (neg_le_neg (h Aᶜ))
  unfold totalVariation
  rw [hsplit]
  linarith

/-- Conversely, on a finite type every event difference of two PMFs is at most their total
variation; with `totalVariation_le_of_eventMass` this identifies the half-`ℓ¹` distance
with the largest event difference. -/
theorem abs_eventMass_sub_le_totalVariation {S : Type*} [Fintype S] (p r : PMF S)
    (A : Set S) :
    |SBM.eventMass (mass p) A - SBM.eventMass (mass r) A| ≤ totalVariation p r := by
  classical
  have key : ∀ p r : PMF S,
      SBM.eventMass (mass p) A - SBM.eventMass (mass r) A ≤ totalVariation p r := by
    intro p r
    have hterm : ∀ s, ((if s ∈ A then mass p s else 0) - (if s ∈ A then mass r s else 0)) ≤
        (|mass p s - mass r s| + (mass p s - mass r s)) / 2 := by
      intro s
      have h1 := le_abs_self (mass p s - mass r s)
      have h2 := neg_abs_le (mass p s - mass r s)
      split_ifs <;> linarith
    have hsum := Finset.sum_le_sum (fun s (_ : s ∈ Finset.univ) => hterm s)
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, mass_sum, mass_sum, sub_self, add_zero] at hsum
    unfold SBM.eventMass totalVariation
    exact hsum
  refine abs_sub_le_iff.mpr ⟨key p r, ?_⟩
  have h := key r p
  have hsymm : totalVariation r p = totalVariation p r := by
    unfold totalVariation
    congr 1
    exact Finset.sum_congr rfl fun s _ => abs_sub_comm _ _
  rwa [hsymm] at h

/-- For probability measures on a finite discrete space, a total-variation bound of the
associated PMFs gives event closeness. -/
theorem eventClose_of_totalVariation_toPMF_le {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {ε : ℝ} (h : totalVariation μ.toPMF ν.toPMF ≤ ε) :
    EventClose μ ν ε := by
  intro A _
  have := abs_eventMass_sub_le_totalVariation μ.toPMF ν.toPMF A
  rw [KS.eventMass_eq_toMeasure_real, KS.eventMass_eq_toMeasure_real,
    Measure.toPMF_toMeasure, Measure.toPMF_toMeasure, measureReal_def, measureReal_def] at this
  exact this.trans h

/-- For probability measures on a finite discrete space, event closeness bounds the total
variation of the associated PMFs. -/
theorem totalVariation_toPMF_le {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {ε : ℝ} (h : EventClose μ ν ε) :
    totalVariation μ.toPMF ν.toPMF ≤ ε := by
  apply totalVariation_le_of_eventMass
  intro A
  rw [KS.eventMass_eq_toMeasure_real, KS.eventMass_eq_toMeasure_real,
    Measure.toPMF_toMeasure, Measure.toPMF_toMeasure, measureReal_def, measureReal_def]
  exact h A (Set.to_countable A).measurableSet

/-- Event closeness after canonicalization bounds the total variation of the canonical
label laws `canonicalLaw n` of (A.58). -/
theorem totalVariation_canonicalLaw_le (n : ℕ) (μ ν : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε : ℝ}
    (h : EventClose (μ.map (KS.canonicalize n)) (ν.map (KS.canonicalize n)) ε) :
    totalVariation (KS.canonicalLaw n μ) (KS.canonicalLaw n ν) ≤ ε := by
  apply totalVariation_le_of_eventMass
  intro A
  rw [KS.canonicalLaw_eventMass, KS.canonicalLaw_eventMass, measureReal_def, measureReal_def,
    ← Measure.map_apply (measurable_of_countable _) (Set.to_countable A).measurableSet,
    ← Measure.map_apply (measurable_of_countable _) (Set.to_countable A).measurableSet]
  exact h A (Set.to_countable A).measurableSet

/-- Event closeness before canonicalization bounds the total variation of the canonical
label laws. -/
theorem totalVariation_canonicalLaw_le_of_eventClose (n : ℕ) (μ ν : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε : ℝ} (h : EventClose μ ν ε) :
    totalVariation (KS.canonicalLaw n μ) (KS.canonicalLaw n ν) ≤ ε :=
  totalVariation_canonicalLaw_le n μ ν (h.map (measurable_of_countable _))

end TotalVariation

/-! ### Mixtures with approximate coins -/

section Mixtures

variable {α : Type*} [MeasurableSpace α]

/-- A coin mixture `(1-p) μ₁ + p μ₂` of probability measures with `p ∈ [0,1]` is a
probability measure. -/
theorem isProbabilityMeasure_mix (μ₁ μ₂ : Measure α) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (ENNReal.ofReal (1 - p) • μ₁ + ENNReal.ofReal p • μ₂) := by
  constructor
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hp.2) hp.1, sub_add_cancel, ENNReal.ofReal_one]

private theorem mix_apply_toReal (μ₁ μ₂ : Measure α) [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (S : Set α) :
    ((ENNReal.ofReal (1 - p) • μ₁ + ENNReal.ofReal p • μ₂) S).toReal =
      (1 - p) * (μ₁ S).toReal + p * (μ₂ S).toReal := by
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ₁ S))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ₂ S)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2),
    ENNReal.toReal_ofReal hp.1]

private theorem mix_real_bound {p pf a₁ a₂ b₁ b₂ ε₁ ε₂ : ℝ} (hpf : pf ∈ Set.Icc (0 : ℝ) 1)
    (ha₁ : a₁ ∈ Set.Icc (0 : ℝ) 1) (ha₂ : a₂ ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : |a₁ - b₁| ≤ ε₁) (h₂ : |a₂ - b₂| ≤ ε₂) :
    |((1 - p) * a₁ + p * a₂) - ((1 - pf) * b₁ + pf * b₂)| ≤ |p - pf| + max ε₁ ε₂ := by
  have e : ((1 - p) * a₁ + p * a₂) - ((1 - pf) * b₁ + pf * b₂) =
      (p - pf) * (a₂ - a₁) + ((1 - pf) * (a₁ - b₁) + pf * (a₂ - b₂)) := by ring
  rw [e]
  have t1 : |(p - pf) * (a₂ - a₁)| ≤ |p - pf| := by
    rw [abs_mul]
    have : |a₂ - a₁| ≤ 1 :=
      abs_sub_le_iff.mpr ⟨by linarith [ha₂.2, ha₁.1], by linarith [ha₁.2, ha₂.1]⟩
    calc |p - pf| * |a₂ - a₁| ≤ |p - pf| * 1 :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = |p - pf| := mul_one _
  have hq : 0 ≤ 1 - pf := by linarith [hpf.2]
  have t2 : |(1 - pf) * (a₁ - b₁) + pf * (a₂ - b₂)| ≤ max ε₁ ε₂ := by
    calc |(1 - pf) * (a₁ - b₁) + pf * (a₂ - b₂)|
        ≤ |(1 - pf) * (a₁ - b₁)| + |pf * (a₂ - b₂)| := abs_add_le _ _
      _ = (1 - pf) * |a₁ - b₁| + pf * |a₂ - b₂| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hq, abs_of_nonneg hpf.1]
      _ ≤ (1 - pf) * max ε₁ ε₂ + pf * max ε₁ ε₂ :=
        add_le_add (mul_le_mul_of_nonneg_left (h₁.trans (le_max_left _ _)) hq)
          (mul_le_mul_of_nonneg_left (h₂.trans (le_max_right _ _)) hpf.1)
      _ = max ε₁ ε₂ := by ring
  exact (abs_add_le _ _).trans (add_le_add t1 t2)

private theorem toReal_mem_Icc (μ : Measure α) [IsProbabilityMeasure μ] (S : Set α) :
    (μ S).toReal ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp [prob_le_one])⟩

/-- Approximate-coin mixture: replacing the coin `p` by `pf` and the branches `μᵢ` by
`νᵢ` costs at most `|p - pf| + max ε₁ ε₂` on every event. -/
theorem eventClose_mix {μ₁ μ₂ ν₁ ν₂ : Measure α} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {p pf ε₁ ε₂ : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hpf : pf ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : EventClose μ₁ ν₁ ε₁) (h₂ : EventClose μ₂ ν₂ ε₂) :
    EventClose (ENNReal.ofReal (1 - p) • μ₁ + ENNReal.ofReal p • μ₂)
      (ENNReal.ofReal (1 - pf) • ν₁ + ENNReal.ofReal pf • ν₂) (|p - pf| + max ε₁ ε₂) := by
  intro S hS
  rw [mix_apply_toReal μ₁ μ₂ hp S, mix_apply_toReal ν₁ ν₂ hpf S]
  exact mix_real_bound hpf (toReal_mem_Icc μ₁ S) (toReal_mem_Icc μ₂ S) (h₁ S hS) (h₂ S hS)

/-- Approximate-coin mixture whose first branch is shared exactly. -/
theorem eventClose_mix_shared_left {μ₁ μ₂ ν₂ : Measure α} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] {p pf ε : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hpf : pf ∈ Set.Icc (0 : ℝ) 1) (h : EventClose μ₂ ν₂ ε) :
    EventClose (ENNReal.ofReal (1 - p) • μ₁ + ENNReal.ofReal p • μ₂)
      (ENNReal.ofReal (1 - pf) • μ₁ + ENNReal.ofReal pf • ν₂) (|p - pf| + ε) := by
  have := eventClose_mix hp hpf (eventClose_refl μ₁) h
  rwa [max_eq_right h.nonneg] at this

/-- Approximate-coin mixture whose second branch is shared exactly. -/
theorem eventClose_mix_shared_right {μ₁ μ₂ ν₁ : Measure α} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₁] {p pf ε : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hpf : pf ∈ Set.Icc (0 : ℝ) 1) (h : EventClose μ₁ ν₁ ε) :
    EventClose (ENNReal.ofReal (1 - p) • μ₁ + ENNReal.ofReal p • μ₂)
      (ENNReal.ofReal (1 - pf) • ν₁ + ENNReal.ofReal pf • μ₂) (|p - pf| + ε) := by
  have := eventClose_mix hp hpf h (eventClose_refl μ₂)
  rwa [max_eq_left h.nonneg] at this

/-- Replacing only the coin of a mixture costs at most `|p - pf|` on every event. -/
theorem eventClose_mix_coin {μ₁ μ₂ : Measure α} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {p pf : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hpf : pf ∈ Set.Icc (0 : ℝ) 1) :
    EventClose (ENNReal.ofReal (1 - p) • μ₁ + ENNReal.ofReal p • μ₂)
      (ENNReal.ofReal (1 - pf) • μ₁ + ENNReal.ofReal pf • μ₂) |p - pf| := by
  have := eventClose_mix_shared_left (μ₁ := μ₁) hp hpf (eventClose_refl μ₂)
  rwa [add_zero] at this

/-- A coin of probability zero selects the first branch with probability one. -/
@[simp] theorem mix_weight_zero (μ ν : Measure α) :
    ENNReal.ofReal (1 - 0) • μ + ENNReal.ofReal 0 • ν = μ := by
  simp

/-- The reference mixture `U₂ = ρ V + (1-ρ) U₁` of (A.55), with `ρ = A₂/R₂`, against its
finite counterpart with the same exact uniform part `U₁`. -/
theorem eventClose_reference {U₁ V Vf : Measure α} [IsProbabilityMeasure U₁]
    [IsProbabilityMeasure V] [IsProbabilityMeasure Vf] {ρ ρf εV : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hρf : ρf ∈ Set.Icc (0 : ℝ) 1) (hV : EventClose V Vf εV) :
    EventClose (ENNReal.ofReal ρ • V + ENNReal.ofReal (1 - ρ) • U₁)
      (ENNReal.ofReal ρf • Vf + ENNReal.ofReal (1 - ρf) • U₁) (|ρ - ρf| + εV) := by
  rw [add_comm (ENNReal.ofReal ρ • V), add_comm (ENNReal.ofReal ρf • Vf)]
  exact eventClose_mix_shared_left hρ hρf hV

/-- The three-level mixture of (A.51), (A.55), (A.57): `P'' = (1-v) U₂ + v P'`,
`P' = (1-lam) P + lam U₁`, `U₂ = ρ V + (1-ρ) U₁`, against the same expression with coins
`vf, lamf, ρf` and leaves `Pf, Vf`, costs at most
`|v-vf| + |lam-lamf| + |ρ-ρf| + max εP εV`. -/
theorem eventClose_nested {U₁ V Vf P Pf : Measure α} [IsProbabilityMeasure U₁]
    [IsProbabilityMeasure V] [IsProbabilityMeasure Vf] [IsProbabilityMeasure P]
    [IsProbabilityMeasure Pf] {v vf lam lamf ρ ρf εP εV : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hvf : vf ∈ Set.Icc (0 : ℝ) 1)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hlamf : lamf ∈ Set.Icc (0 : ℝ) 1)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hρf : ρf ∈ Set.Icc (0 : ℝ) 1)
    (hP : EventClose P Pf εP) (hV : EventClose V Vf εV) :
    EventClose
      (ENNReal.ofReal (1 - v) • (ENNReal.ofReal ρ • V + ENNReal.ofReal (1 - ρ) • U₁) +
        ENNReal.ofReal v • (ENNReal.ofReal (1 - lam) • P + ENNReal.ofReal lam • U₁))
      (ENNReal.ofReal (1 - vf) • (ENNReal.ofReal ρf • Vf + ENNReal.ofReal (1 - ρf) • U₁) +
        ENNReal.ofReal vf • (ENNReal.ofReal (1 - lamf) • Pf + ENNReal.ofReal lamf • U₁))
      (|v - vf| + |lam - lamf| + |ρ - ρf| + max εP εV) := by
  have hρc : 1 - ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
  have hρfc : 1 - ρf ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hρf.2], by linarith [hρf.1]⟩
  have hU₂ : IsProbabilityMeasure
      (ENNReal.ofReal ρ • V + ENNReal.ofReal (1 - ρ) • U₁) := by
    have := isProbabilityMeasure_mix V U₁ hρc
    rwa [sub_sub_cancel] at this
  have hUf₂ : IsProbabilityMeasure
      (ENNReal.ofReal ρf • Vf + ENNReal.ofReal (1 - ρf) • U₁) := by
    have := isProbabilityMeasure_mix Vf U₁ hρfc
    rwa [sub_sub_cancel] at this
  have := isProbabilityMeasure_mix P U₁ hlam
  have := isProbabilityMeasure_mix Pf U₁ hlamf
  have h₁ := eventClose_reference (U₁ := U₁) hρ hρf hV
  have h₂ := eventClose_mix_shared_right (μ₂ := U₁) hlam hlamf hP
  refine (eventClose_mix hv hvf h₁ h₂).mono ?_
  have hεP := hP.nonneg
  have hεV := hV.nonneg
  have a1 := abs_nonneg (lam - lamf)
  have a2 := abs_nonneg (ρ - ρf)
  have m1 := le_max_left εP εV
  have m2 := le_max_right εP εV
  have : max (|ρ - ρf| + εV) (|lam - lamf| + εP) ≤ |lam - lamf| + |ρ - ρf| + max εP εV :=
    max_le (by linarith) (by linarith)
  linarith

/-- The three-level mixture with additive leaf errors, the form of the paper's budget. -/
theorem eventClose_nested_add {U₁ V Vf P Pf : Measure α} [IsProbabilityMeasure U₁]
    [IsProbabilityMeasure V] [IsProbabilityMeasure Vf] [IsProbabilityMeasure P]
    [IsProbabilityMeasure Pf] {v vf lam lamf ρ ρf εP εV : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hvf : vf ∈ Set.Icc (0 : ℝ) 1)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hlamf : lamf ∈ Set.Icc (0 : ℝ) 1)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hρf : ρf ∈ Set.Icc (0 : ℝ) 1)
    (hP : EventClose P Pf εP) (hV : EventClose V Vf εV) :
    EventClose
      (ENNReal.ofReal (1 - v) • (ENNReal.ofReal ρ • V + ENNReal.ofReal (1 - ρ) • U₁) +
        ENNReal.ofReal v • (ENNReal.ofReal (1 - lam) • P + ENNReal.ofReal lam • U₁))
      (ENNReal.ofReal (1 - vf) • (ENNReal.ofReal ρf • Vf + ENNReal.ofReal (1 - ρf) • U₁) +
        ENNReal.ofReal vf • (ENNReal.ofReal (1 - lamf) • Pf + ENNReal.ofReal lamf • U₁))
      (|v - vf| + |lam - lamf| + |ρ - ρf| + εP + εV) := by
  refine (eventClose_nested (U₁ := U₁) hv hvf hlam hlamf hρ hρf hP hV).mono ?_
  have := max_le_add_of_nonneg hP.nonneg hV.nonneg
  linarith

/-- Depth zero: when both outer coins vanish, both laws are the reference mixtures, and
only the reference leaf and the coin `ρ` contribute; the walk leaves are arbitrary. -/
theorem eventClose_nested_depth_zero {U₁ V Vf : Measure α} [IsProbabilityMeasure U₁]
    [IsProbabilityMeasure V] [IsProbabilityMeasure Vf] (P Pf : Measure α)
    {v vf lam lamf ρ ρf εV : ℝ} (hv : v = 0) (hvf : vf = 0)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hρf : ρf ∈ Set.Icc (0 : ℝ) 1) (hV : EventClose V Vf εV) :
    EventClose
      (ENNReal.ofReal (1 - v) • (ENNReal.ofReal ρ • V + ENNReal.ofReal (1 - ρ) • U₁) +
        ENNReal.ofReal v • (ENNReal.ofReal (1 - lam) • P + ENNReal.ofReal lam • U₁))
      (ENNReal.ofReal (1 - vf) • (ENNReal.ofReal ρf • Vf + ENNReal.ofReal (1 - ρf) • U₁) +
        ENNReal.ofReal vf • (ENNReal.ofReal (1 - lamf) • Pf + ENNReal.ofReal lamf • U₁))
      (|ρ - ρf| + εV) := by
  subst hv hvf
  rw [mix_weight_zero, mix_weight_zero]
  exact eventClose_reference hρ hρf hV

end Mixtures

/-! ### Dyadic coin precision and the budget split -/

section Precision

/-- Lemma A.30 rounding (reused): every `p ∈ [0,1]` has a dyadic approximation
`a / 2^(k+2) ∈ [0,1]` within `2^{-k}`, and the corresponding finite coin is exactly the
ideal coin of that dyadic probability. -/
theorem exists_dyadic_coin {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    ∃ a : ℕ, a ≤ 2 ^ (k + 2) ∧ (a : ℝ) / 2 ^ (k + 2) ∈ Set.Icc (0 : ℝ) 1 ∧
      |p - (a : ℝ) / 2 ^ (k + 2)| ≤ (2 : ℝ) ^ (-(k : ℤ)) ∧
      KSFinite.dyadicCoin a (k + 2) = KSFinite.bernoulliCoin ((a : ℝ) / 2 ^ (k + 2)) := by
  obtain ⟨a, ha, hp'⟩ := KSFinite.exists_dyadic_approx hp k
  refine ⟨a, ha, ⟨by positivity, ?_⟩, hp', KSFinite.dyadicCoin_eq_bernoulliCoin ha⟩
  rw [div_le_one (by positivity)]
  exact_mod_cast ha

/-- With `k ≥ 30n + 4` bits of precision, three coin errors of at most `2^{-k}` each stay
within `τ_n^fin / 4 = 2^{-30n} / 4`. -/
theorem three_coins_le_quarter (n k : ℕ) (hk : 30 * n + 4 ≤ k) :
    3 * (2 : ℝ) ^ (-(k : ℤ)) ≤ KS.simulationTolerance n / 4 := by
  unfold KS.simulationTolerance
  rw [zpow_neg, zpow_natCast]
  have h1 : (2 : ℝ) ^ (30 * n + 4) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have h2 : (2 : ℝ) ^ (30 * n + 4) = 16 * 2 ^ (30 * n) := by rw [pow_add]; ring
  have hpos : (0 : ℝ) < 2 ^ (30 * n) := by positivity
  have h3 : ((2 : ℝ) ^ k)⁻¹ ≤ (16 * 2 ^ (30 * n))⁻¹ := by
    rw [← h2]
    exact inv_anti₀ (by positivity) h1
  have h4 : (16 * (2 : ℝ) ^ (30 * n))⁻¹ = ((2 : ℝ) ^ (30 * n))⁻¹ / 16 := by
    rw [mul_inv, div_eq_mul_inv, mul_comm]
  have h5 : 0 ≤ ((2 : ℝ) ^ (30 * n))⁻¹ := by positivity
  rw [h4] at h3
  linarith

/-- The coin budget of Lemma A.35: three coins, each within `2^{-k}` with
`k ≥ 30n + 4`, have total error at most `τ_n^fin / 4`. -/
theorem coin_budget (n k : ℕ) (hk : 30 * n + 4 ≤ k) {v vf lam lamf ρ ρf : ℝ}
    (hv : |v - vf| ≤ (2 : ℝ) ^ (-(k : ℤ))) (hlam : |lam - lamf| ≤ (2 : ℝ) ^ (-(k : ℤ)))
    (hρ : |ρ - ρf| ≤ (2 : ℝ) ^ (-(k : ℤ))) :
    |v - vf| + |lam - lamf| + |ρ - ρf| ≤ KS.simulationTolerance n / 4 := by
  have := three_coins_le_quarter n k hk
  linarith

/-- For any positive tolerance `τ` some precision `k` has `3 · 2^{-k} ≤ τ/4`. -/
theorem exists_coin_precision {τ : ℝ} (hτ : 0 < τ) :
    ∃ k : ℕ, 3 * (2 : ℝ) ^ (-(k : ℤ)) ≤ τ / 4 := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < τ / 12)
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨k, ?_⟩
  rw [zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
  linarith

/-- The paper's budget: walk `τ/4`, reference `τ/4` and coins `τ/4` add up to at most `τ`. -/
theorem paper_budget {τ : ℝ} (hτ : 0 ≤ τ) : τ / 4 + τ / 4 + τ / 4 ≤ τ := by linarith

/-- The tolerance `τ_n^fin = 2^{-30n}` of (A.59) is positive. -/
theorem simulationTolerance_pos (n : ℕ) : 0 < KS.simulationTolerance n := by
  unfold KS.simulationTolerance
  positivity

end Precision

/-! ### Canonical labels and the abstract Lemma A.35 -/

section LemmaA35

private theorem map_nested (n : ℕ) (U₁ V P : Measure (Fin n → Bool)) (v lam ρ : ℝ) :
    (ENNReal.ofReal (1 - v) • (ENNReal.ofReal ρ • V + ENNReal.ofReal (1 - ρ) • U₁) +
        ENNReal.ofReal v • (ENNReal.ofReal (1 - lam) • P + ENNReal.ofReal lam • U₁)).map
      (KS.canonicalize n) =
    ENNReal.ofReal (1 - v) • (ENNReal.ofReal ρ • V.map (KS.canonicalize n) +
        ENNReal.ofReal (1 - ρ) • U₁.map (KS.canonicalize n)) +
      ENNReal.ofReal v • (ENNReal.ofReal (1 - lam) • P.map (KS.canonicalize n) +
        ENNReal.ofReal lam • U₁.map (KS.canonicalize n)) := by
  have hc : Measurable (KS.canonicalize n) := measurable_of_countable _
  simp only [Measure.map_add _ _ hc, Measure.map_smul]

/-- Abstract canonical form of Lemma A.35 with general tolerances: the canonical label laws
of the comparison mixture `P''` and of its finite counterpart `Pf''` are within
`|v-vf| + |lam-lamf| + |ρ-ρf| + max εP εV` in total variation. -/
theorem totalVariation_canonical_nested_le (n : ℕ)
    {U₁ V Vf P Pf P'' Pf'' : Measure (Fin n → Bool)} [IsProbabilityMeasure U₁]
    [IsProbabilityMeasure V] [IsProbabilityMeasure Vf] [IsProbabilityMeasure P]
    [IsProbabilityMeasure Pf] [IsProbabilityMeasure P''] [IsProbabilityMeasure Pf'']
    {v vf lam lamf ρ ρf εP εV : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hvf : vf ∈ Set.Icc (0 : ℝ) 1)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hlamf : lamf ∈ Set.Icc (0 : ℝ) 1)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hρf : ρf ∈ Set.Icc (0 : ℝ) 1)
    (hP'' : P'' =
      ENNReal.ofReal (1 - v) • (ENNReal.ofReal ρ • V + ENNReal.ofReal (1 - ρ) • U₁) +
        ENNReal.ofReal v • (ENNReal.ofReal (1 - lam) • P + ENNReal.ofReal lam • U₁))
    (hPf'' : Pf'' =
      ENNReal.ofReal (1 - vf) • (ENNReal.ofReal ρf • Vf + ENNReal.ofReal (1 - ρf) • U₁) +
        ENNReal.ofReal vf • (ENNReal.ofReal (1 - lamf) • Pf + ENNReal.ofReal lamf • U₁))
    (hwalk : EventClose (P.map (KS.canonicalize n)) (Pf.map (KS.canonicalize n)) εP)
    (href : EventClose (V.map (KS.canonicalize n)) (Vf.map (KS.canonicalize n)) εV) :
    totalVariation (KS.canonicalLaw n Pf'') (KS.canonicalLaw n P'') ≤
      |v - vf| + |lam - lamf| + |ρ - ρf| + max εP εV := by
  have hc : Measurable (KS.canonicalize n) := measurable_of_countable _
  have := Measure.isProbabilityMeasure_map (μ := U₁) hc.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := V) hc.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := Vf) hc.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := P) hc.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := Pf) hc.aemeasurable
  apply totalVariation_canonicalLaw_le
  rw [hP'', hPf'', map_nested, map_nested]
  exact (eventClose_nested (U₁ := U₁.map (KS.canonicalize n)) hv hvf hlam hlamf hρ hρf
    hwalk href).symm

/-- **Lemma A.35 (abstract).** If the walk leaves and the reference leaves are within
`τ/4` on canonical events and the three coins have total error at most `τ/4`, where
`τ = τ_n^fin = 2^{-30n}`, then the canonical label laws of the finite mixture `Pf''` and
the comparison mixture `P''` of (A.57)–(A.58) are within `τ` in total variation. -/
theorem lemmaA35_abstract (n : ℕ)
    {U₁ V Vf P Pf P'' Pf'' : Measure (Fin n → Bool)} [IsProbabilityMeasure U₁]
    [IsProbabilityMeasure V] [IsProbabilityMeasure Vf] [IsProbabilityMeasure P]
    [IsProbabilityMeasure Pf] [IsProbabilityMeasure P''] [IsProbabilityMeasure Pf'']
    {v vf lam lamf ρ ρf : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hvf : vf ∈ Set.Icc (0 : ℝ) 1)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hlamf : lamf ∈ Set.Icc (0 : ℝ) 1)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hρf : ρf ∈ Set.Icc (0 : ℝ) 1)
    (hP'' : P'' =
      ENNReal.ofReal (1 - v) • (ENNReal.ofReal ρ • V + ENNReal.ofReal (1 - ρ) • U₁) +
        ENNReal.ofReal v • (ENNReal.ofReal (1 - lam) • P + ENNReal.ofReal lam • U₁))
    (hPf'' : Pf'' =
      ENNReal.ofReal (1 - vf) • (ENNReal.ofReal ρf • Vf + ENNReal.ofReal (1 - ρf) • U₁) +
        ENNReal.ofReal vf • (ENNReal.ofReal (1 - lamf) • Pf + ENNReal.ofReal lamf • U₁))
    (hwalk : EventClose (P.map (KS.canonicalize n)) (Pf.map (KS.canonicalize n))
      (KS.simulationTolerance n / 4))
    (href : EventClose (V.map (KS.canonicalize n)) (Vf.map (KS.canonicalize n))
      (KS.simulationTolerance n / 4))
    (hcoins : |v - vf| + |lam - lamf| + |ρ - ρf| ≤ KS.simulationTolerance n / 4) :
    totalVariation (KS.canonicalLaw n Pf'') (KS.canonicalLaw n P'') ≤
      KS.simulationTolerance n := by
  have h := totalVariation_canonical_nested_le n hv hvf hlam hlamf hρ hρf hP'' hPf'' hwalk href
  rw [max_self] at h
  have := simulationTolerance_pos n
  linarith

/-- **Lemma A.35 (abstract), label form.** The same conclusion from event bounds on the
raw label space, the form produced by Lemmas A.33 and A.34; canonicalization cannot
increase them. -/
theorem lemmaA35_of_label_bounds (n : ℕ)
    {U₁ V Vf P Pf P'' Pf'' : Measure (Fin n → Bool)} [IsProbabilityMeasure U₁]
    [IsProbabilityMeasure V] [IsProbabilityMeasure Vf] [IsProbabilityMeasure P]
    [IsProbabilityMeasure Pf] [IsProbabilityMeasure P''] [IsProbabilityMeasure Pf'']
    {v vf lam lamf ρ ρf : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hvf : vf ∈ Set.Icc (0 : ℝ) 1)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hlamf : lamf ∈ Set.Icc (0 : ℝ) 1)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hρf : ρf ∈ Set.Icc (0 : ℝ) 1)
    (hP'' : P'' =
      ENNReal.ofReal (1 - v) • (ENNReal.ofReal ρ • V + ENNReal.ofReal (1 - ρ) • U₁) +
        ENNReal.ofReal v • (ENNReal.ofReal (1 - lam) • P + ENNReal.ofReal lam • U₁))
    (hPf'' : Pf'' =
      ENNReal.ofReal (1 - vf) • (ENNReal.ofReal ρf • Vf + ENNReal.ofReal (1 - ρf) • U₁) +
        ENNReal.ofReal vf • (ENNReal.ofReal (1 - lamf) • Pf + ENNReal.ofReal lamf • U₁))
    (hwalk : ∀ S : Set (Fin n → Bool),
      |(P S).toReal - (Pf S).toReal| ≤ KS.simulationTolerance n / 4)
    (href : ∀ S : Set (Fin n → Bool),
      |(V S).toReal - (Vf S).toReal| ≤ KS.simulationTolerance n / 4)
    (hcoins : |v - vf| + |lam - lamf| + |ρ - ρf| ≤ KS.simulationTolerance n / 4) :
    totalVariation (KS.canonicalLaw n Pf'') (KS.canonicalLaw n P'') ≤
      KS.simulationTolerance n :=
  lemmaA35_abstract n hv hvf hlam hlamf hρ hρf hP'' hPf''
    ((eventClose_of_forall hwalk).map (measurable_of_countable _))
    ((eventClose_of_forall href).map (measurable_of_countable _)) hcoins

/-- **Lemma A.35 (abstract), depth zero.** When `d̃(G) = 0` (in particular off the
certified class) both mixtures take the reference branch with probability exactly one,
and the reference leaf within `τ/4` and the coin `ρf` within `τ/4` give total variation
at most `τ`; no hypothesis on the walk leaves is needed. -/
theorem lemmaA35_depth_zero (n : ℕ)
    {U₁ V Vf P'' Pf'' : Measure (Fin n → Bool)} (P Pf : Measure (Fin n → Bool))
    [IsProbabilityMeasure U₁] [IsProbabilityMeasure V] [IsProbabilityMeasure Vf]
    [IsProbabilityMeasure P''] [IsProbabilityMeasure Pf'']
    {v vf lam lamf ρ ρf : ℝ} (hv : v = 0) (hvf : vf = 0)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hρf : ρf ∈ Set.Icc (0 : ℝ) 1)
    (hP'' : P'' =
      ENNReal.ofReal (1 - v) • (ENNReal.ofReal ρ • V + ENNReal.ofReal (1 - ρ) • U₁) +
        ENNReal.ofReal v • (ENNReal.ofReal (1 - lam) • P + ENNReal.ofReal lam • U₁))
    (hPf'' : Pf'' =
      ENNReal.ofReal (1 - vf) • (ENNReal.ofReal ρf • Vf + ENNReal.ofReal (1 - ρf) • U₁) +
        ENNReal.ofReal vf • (ENNReal.ofReal (1 - lamf) • Pf + ENNReal.ofReal lamf • U₁))
    (href : EventClose (V.map (KS.canonicalize n)) (Vf.map (KS.canonicalize n))
      (KS.simulationTolerance n / 4))
    (hcoin : |ρ - ρf| ≤ KS.simulationTolerance n / 4) :
    totalVariation (KS.canonicalLaw n Pf'') (KS.canonicalLaw n P'') ≤
      KS.simulationTolerance n := by
  have hc : Measurable (KS.canonicalize n) := measurable_of_countable _
  have := Measure.isProbabilityMeasure_map (μ := U₁) hc.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := V) hc.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := Vf) hc.aemeasurable
  apply totalVariation_canonicalLaw_le
  rw [hP'', hPf'', map_nested, map_nested]
  refine ((eventClose_nested_depth_zero (U₁ := U₁.map (KS.canonicalize n))
    (lam := lam) (lamf := lamf) _ _ hv hvf hρ hρf href).symm).mono ?_
  have := simulationTolerance_pos n
  linarith

/-- **Lemma A.35 (abstract), reference branch.** Off the certified class the comparison
law is the reference `U₂` itself and the finite law is its finite counterpart; the
reference leaf within `τ/4` and the coin `ρf` within `τ/4` give total variation at most
`τ`. -/
theorem lemmaA35_reference (n : ℕ) {U₁ V Vf P'' Pf'' : Measure (Fin n → Bool)}
    [IsProbabilityMeasure U₁] [IsProbabilityMeasure V] [IsProbabilityMeasure Vf]
    [IsProbabilityMeasure P''] [IsProbabilityMeasure Pf''] {ρ ρf : ℝ}
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hρf : ρf ∈ Set.Icc (0 : ℝ) 1)
    (hP'' : P'' = ENNReal.ofReal ρ • V + ENNReal.ofReal (1 - ρ) • U₁)
    (hPf'' : Pf'' = ENNReal.ofReal ρf • Vf + ENNReal.ofReal (1 - ρf) • U₁)
    (href : EventClose (V.map (KS.canonicalize n)) (Vf.map (KS.canonicalize n))
      (KS.simulationTolerance n / 4))
    (hcoin : |ρ - ρf| ≤ KS.simulationTolerance n / 4) :
    totalVariation (KS.canonicalLaw n Pf'') (KS.canonicalLaw n P'') ≤
      KS.simulationTolerance n :=
  lemmaA35_depth_zero n 0 0 (lam := 0) (lamf := 0) rfl rfl hρ hρf
    (by rw [mix_weight_zero]; exact hP'') (by rw [mix_weight_zero]; exact hPf'') href hcoin

/-- **Lemma A.35 (abstract), every input.** For a family indexed by graphs: on graphs
where the depth coin may be nonzero (`branch`) the walk leaves are probability laws within
`τ/4`, on the others both outer coins are exactly zero and the walk leaves are arbitrary;
with the reference leaf within `τ/4` and coin errors at most `τ/4` in total, the canonical
label laws are within `τ` on every input. -/
theorem lemmaA35_family {D : Type*} (n : ℕ) (branch : D → Prop)
    {U₁ V Vf : Measure (Fin n → Bool)} [IsProbabilityMeasure U₁] [IsProbabilityMeasure V]
    [IsProbabilityMeasure Vf] (P Pf P'' Pf'' : D → Measure (Fin n → Bool))
    [∀ d, IsProbabilityMeasure (P'' d)] [∀ d, IsProbabilityMeasure (Pf'' d)]
    (v vf : D → ℝ) {lam lamf ρ ρf : ℝ}
    (hv : ∀ d, v d ∈ Set.Icc (0 : ℝ) 1) (hvf : ∀ d, vf d ∈ Set.Icc (0 : ℝ) 1)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hlamf : lamf ∈ Set.Icc (0 : ℝ) 1)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hρf : ρf ∈ Set.Icc (0 : ℝ) 1)
    (hP'' : ∀ d, P'' d =
      ENNReal.ofReal (1 - v d) • (ENNReal.ofReal ρ • V + ENNReal.ofReal (1 - ρ) • U₁) +
        ENNReal.ofReal (v d) • (ENNReal.ofReal (1 - lam) • P d + ENNReal.ofReal lam • U₁))
    (hPf'' : ∀ d, Pf'' d =
      ENNReal.ofReal (1 - vf d) • (ENNReal.ofReal ρf • Vf + ENNReal.ofReal (1 - ρf) • U₁) +
        ENNReal.ofReal (vf d) • (ENNReal.ofReal (1 - lamf) • Pf d + ENNReal.ofReal lamf • U₁))
    (hzero : ∀ d, ¬branch d → v d = 0 ∧ vf d = 0)
    (hPprob : ∀ d, branch d → IsProbabilityMeasure (P d))
    (hPfprob : ∀ d, branch d → IsProbabilityMeasure (Pf d))
    (hwalk : ∀ d, branch d → EventClose ((P d).map (KS.canonicalize n))
      ((Pf d).map (KS.canonicalize n)) (KS.simulationTolerance n / 4))
    (href : EventClose (V.map (KS.canonicalize n)) (Vf.map (KS.canonicalize n))
      (KS.simulationTolerance n / 4))
    (hcoins : ∀ d, |v d - vf d| + |lam - lamf| + |ρ - ρf| ≤ KS.simulationTolerance n / 4)
    (d : D) :
    totalVariation (KS.canonicalLaw n (Pf'' d)) (KS.canonicalLaw n (P'' d)) ≤
      KS.simulationTolerance n := by
  by_cases hb : branch d
  · have := hPprob d hb
    have := hPfprob d hb
    exact lemmaA35_abstract n (hv d) (hvf d) hlam hlamf hρ hρf (hP'' d) (hPf'' d)
      (hwalk d hb) href (hcoins d)
  · have hc := hcoins d
    have h1 := abs_nonneg (v d - vf d)
    have h2 := abs_nonneg (lam - lamf)
    exact lemmaA35_depth_zero n (P d) (Pf d) (hzero d hb).1 (hzero d hb).2 hρ hρf
      (hP'' d) (hPf'' d) href (by linarith)

/-- **Lemma A.35 (abstract), dyadic coins.** The same conclusion when the three coins are
replaced by approximations within `2^{-k}` each, with `k ≥ 30n + 4`. -/
theorem lemmaA35_dyadic (n k : ℕ) (hk : 30 * n + 4 ≤ k)
    {U₁ V Vf P Pf P'' Pf'' : Measure (Fin n → Bool)} [IsProbabilityMeasure U₁]
    [IsProbabilityMeasure V] [IsProbabilityMeasure Vf] [IsProbabilityMeasure P]
    [IsProbabilityMeasure Pf] [IsProbabilityMeasure P''] [IsProbabilityMeasure Pf'']
    {v vf lam lamf ρ ρf : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hvf : vf ∈ Set.Icc (0 : ℝ) 1)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hlamf : lamf ∈ Set.Icc (0 : ℝ) 1)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (hρf : ρf ∈ Set.Icc (0 : ℝ) 1)
    (hP'' : P'' =
      ENNReal.ofReal (1 - v) • (ENNReal.ofReal ρ • V + ENNReal.ofReal (1 - ρ) • U₁) +
        ENNReal.ofReal v • (ENNReal.ofReal (1 - lam) • P + ENNReal.ofReal lam • U₁))
    (hPf'' : Pf'' =
      ENNReal.ofReal (1 - vf) • (ENNReal.ofReal ρf • Vf + ENNReal.ofReal (1 - ρf) • U₁) +
        ENNReal.ofReal vf • (ENNReal.ofReal (1 - lamf) • Pf + ENNReal.ofReal lamf • U₁))
    (hwalk : EventClose (P.map (KS.canonicalize n)) (Pf.map (KS.canonicalize n))
      (KS.simulationTolerance n / 4))
    (href : EventClose (V.map (KS.canonicalize n)) (Vf.map (KS.canonicalize n))
      (KS.simulationTolerance n / 4))
    (hcv : |v - vf| ≤ (2 : ℝ) ^ (-(k : ℤ))) (hcl : |lam - lamf| ≤ (2 : ℝ) ^ (-(k : ℤ)))
    (hcρ : |ρ - ρf| ≤ (2 : ℝ) ^ (-(k : ℤ))) :
    totalVariation (KS.canonicalLaw n Pf'') (KS.canonicalLaw n P'') ≤
      KS.simulationTolerance n :=
  lemmaA35_abstract n hv hvf hlam hlamf hρ hρf hP'' hPf'' hwalk href
    (coin_budget n k hk hcv hcl hcρ)

end LemmaA35

/-! ### Bridges to the existing definitions -/

section Bridges

/-- The measure-level mixture of Lemma 5.1 is the `ENNReal.ofReal`-weighted mixture used
in this file. -/
theorem mixtureMeasure_eq_ofReal {Ω : Type*} [MeasurableSpace Ω]
    (U P : ProbabilityMeasure Ω) (w : ℝ) :
    PurePrivacy1694Measure.mixtureMeasure U P w =
      ENNReal.ofReal (1 - w) • (U : Measure Ω) + ENNReal.ofReal w • (P : Measure Ω) :=
  rfl

/-- On the certified class the extension (5.1), used by `numericalExtension` in (A.57), is
the `ENNReal.ofReal`-weighted mixture of the reference and the certified law. -/
theorem extension_coe_of_cert {D Ω : Type*} [MeasurableSpace Ω] (cert : D → Prop)
    (U : ProbabilityMeasure Ω) (P : {d : D // cert d} → ProbabilityMeasure Ω)
    (depth : D → ℝ) (R s : ℝ) (hR : 1 ≤ R) (hs : 0 ≤ s) (hdepth : ∀ d, 0 ≤ depth d)
    {d : D} (h : cert d) :
    (PurePrivacy1694.extension cert U P depth R s hR hs hdepth d : Measure Ω) =
      ENNReal.ofReal (1 - PurePrivacy1694.weight R s (depth d)) • (U : Measure Ω) +
        ENNReal.ofReal (PurePrivacy1694.weight R s (depth d)) • (P ⟨d, h⟩ : Measure Ω) := by
  simp only [PurePrivacy1694.extension, h, dite_true]
  rfl

/-- Off the certified class the extension (5.1) is the reference law. -/
theorem extension_coe_of_not_cert {D Ω : Type*} [MeasurableSpace Ω] (cert : D → Prop)
    (U : ProbabilityMeasure Ω) (P : {d : D // cert d} → ProbabilityMeasure Ω)
    (depth : D → ℝ) (R s : ℝ) (hR : 1 ≤ R) (hs : 0 ≤ s) (hdepth : ∀ d, 0 ≤ depth d)
    {d : D} (h : ¬cert d) :
    (PurePrivacy1694.extension cert U P depth R s hR hs hdepth d : Measure Ω) =
      (U : Measure Ω) := by
  simp only [PurePrivacy1694.extension, h, dite_false]

/-- Canonicalization forgets the global sign: `c(-x) = c(x)`. -/
theorem canonicalize_not (n : ℕ) (x : Fin n → Bool) :
    KS.canonicalize n (fun i => !x i) = KS.canonicalize n x := by
  cases n with
  | zero => funext i; exact i.elim0
  | succ n =>
    funext i
    simp [KS.canonicalize]

/-- The canonical law of a global sign flip is the canonical law of the original. -/
theorem map_canonicalize_flip (n : ℕ) (μ : Measure (Fin n → Bool)) :
    (μ.map (fun x i => !x i)).map (KS.canonicalize n) = μ.map (KS.canonicalize n) := by
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  congr 1
  funext x
  exact canonicalize_not n x

/-- Symmetrizing a label law by a global sign flip does not change its canonical law,
as in the reflection identity (8.35). -/
theorem map_canonicalize_symmetrize (n : ℕ) (μ : Measure (Fin n → Bool)) :
    ((2 : ℝ≥0∞)⁻¹ • (μ + μ.map (fun x i => !x i))).map (KS.canonicalize n) =
      μ.map (KS.canonicalize n) := by
  rw [Measure.map_smul, Measure.map_add _ _ (measurable_of_countable _),
    map_canonicalize_flip, ← two_smul ℝ≥0∞, smul_smul,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_smul]

/-- The canonical law of a PMF's measure is the PMF pushed forward by canonicalization. -/
theorem canonicalLaw_toMeasure_eq (n : ℕ) (p : PMF (Fin n → Bool)) :
    KS.canonicalLaw n p.toMeasure = p.map (KS.canonicalize n) := by
  unfold KS.canonicalLaw
  rw [PMF.toMeasure_toPMF]

end Bridges

end PurePrivacy1694.KSMix
