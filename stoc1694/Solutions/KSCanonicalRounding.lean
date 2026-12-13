import Solutions.KSRoundingProbability
import Solutions.KSPrivacyRepair

/-!
Canonical output probabilities for the independent clipped rounder, and their
transfer through the finite simulator and exact final privacy repair.

The rounding law and its concentration are proved in `KSRoundingProbability`.
The simulator-to-rounder TV bound remains an explicit assumption here.
The two source files' opposite Boolean sign conventions are reconciled by an
explicit global negation; neither convention is changed.
-/

set_option autoImplicit false

namespace PurePrivacy1694.KS

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
open SBM1694FiniteWalk SBM

noncomputable section

theorem sign_eq_neg_bitSign (b : Bool) : sign b = -KS1694Rounding.bitSign b := by
  cases b <;> norm_num [sign, KS1694Rounding.bitSign]

/-- Absolute overlap of an expanded canonical output with real planted labels. -/
def canonicalOverlap (n : ℕ) (z : Fin n → ℝ) (x : CanonicalLabel n) : ℝ :=
  |∑ i, sign (expandCanonical n x i) * z i| / n

theorem canonicalOverlap_nonneg (n : ℕ) (z : Fin n → ℝ) (x : CanonicalLabel n) :
    0 ≤ canonicalOverlap n z x := by unfold canonicalOverlap; positivity

/-- Canonicalization and the opposite Boolean sign convention only change the
global orientation; the absolute overlap is exactly preserved. -/
theorem canonicalOverlap_canonicalize (n : ℕ) (z : Fin n → ℝ) (ω : Fin n → Bool) :
    canonicalOverlap n z (canonicalize n ω) = |KS1694Rounding.overlap z ω| := by
  cases n with
  | zero => simp [canonicalOverlap, KS1694Rounding.overlap]
  | succ n =>
    unfold canonicalOverlap
    simp_rw [canonicalize_sign, mul_assoc]
    rw [← Finset.mul_sum, abs_mul, abs_sign, one_mul]
    simp_rw [sign_eq_neg_bitSign, neg_mul, Finset.sum_neg_distrib, abs_neg]
    simp [KS1694Rounding.overlap, abs_div,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]

/-- On finite measurable spaces, the real atom sum is exactly the measure of an event. -/
theorem eventMass_eq_toMeasure_real {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (P : PMF Ω) (A : Set Ω) :
    eventMass (mass P) A = P.toMeasure.real A := by
  classical
  rw [measureReal_def, PMF.toMeasure_apply P (Set.to_countable A).measurableSet, tsum_fintype]
  rw [ENNReal.toReal_sum (fun x _ => by
    by_cases hx : x ∈ A <;> simp [Set.indicator, hx, P.apply_ne_top])]
  unfold eventMass
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ A <;> simp [Set.indicator, hx, mass]

/-- Canonicalization of a genuine probability measure, represented as an actual PMF. -/
def canonicalLaw (n : ℕ) (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ] :
    PMF (CanonicalLabel n) := μ.toPMF.map (canonicalize n)

theorem canonicalLaw_toMeasure (n : ℕ) (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ] :
    (canonicalLaw n μ).toMeasure = μ.map (canonicalize n) := by
  unfold canonicalLaw
  rw [← PMF.toMeasure_map (canonicalize n) μ.toPMF (measurable_of_countable _), Measure.toPMF_toMeasure]

theorem canonicalLaw_eventMass (n : ℕ) (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ]
    (A : Set (CanonicalLabel n)) :
    eventMass (mass (canonicalLaw n μ)) A = μ.real ((canonicalize n) ⁻¹' A) := by
  rw [eventMass_eq_toMeasure_real, canonicalLaw_toMeasure]
  exact map_measureReal_apply (measurable_of_countable _) (Set.to_countable A).measurableSet

theorem canonicalLaw_integral_overlap (n : ℕ) (μ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ] (z : Fin n → ℝ) :
    (∫ x, canonicalOverlap n z x ∂(canonicalLaw n μ).toMeasure) =
      ∫ ω, |KS1694Rounding.overlap z ω| ∂μ := by
  rw [canonicalLaw_toMeasure,
    integral_map_of_stronglyMeasurable (measurable_of_countable _)
      (measurable_of_countable _).stronglyMeasurable]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (canonicalOverlap_canonicalize n z)

theorem canonicalLaw_failure_event (n : ℕ) (μ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ] (z : Fin n → ℝ) (r : ℝ) :
    eventMass (mass (canonicalLaw n μ)) {x | canonicalOverlap n z x < r} =
      μ.real {ω | |KS1694Rounding.overlap z ω| < r} := by
  rw [canonicalLaw_eventMass]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, canonicalOverlap_canonicalize]

theorem canonicalLaw_success_event (n : ℕ) (μ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ] (z : Fin n → ℝ) (r : ℝ) :
    eventMass (mass (canonicalLaw n μ)) {x | r ≤ canonicalOverlap n z x} =
      μ.real {ω | r ≤ |KS1694Rounding.overlap z ω|} := by
  rw [canonicalLaw_eventMass]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, canonicalOverlap_canonicalize]

/-- This output law depends on the rounded input, not the unknown planted labels. -/
def canonicalClippedLaw (n : ℕ) (a : ℝ) (y : Fin n → ℝ) : PMF (CanonicalLabel n) :=
  canonicalLaw n (KS1694Rounding.clippedLaw a y)

theorem canonicalClipped_expectation (n : ℕ) (a : ℝ) (y z : Fin n → ℝ)
    (hn : 0 < n) (ha : 0 ≤ a) (hz : ∀ i, z i = 1 ∨ z i = -1)
    (hnorm : ∑ i, y i ^ 2 ≤ (n : ℝ))
    (hcorr : a * (n : ℝ) ≤ |∑ i, y i * z i|) :
    a ^ 2 ≤ ∫ x, canonicalOverlap n z x ∂(canonicalClippedLaw n a y).toMeasure := by
  rw [canonicalClippedLaw, canonicalLaw_integral_overlap]
  exact KS1694Rounding.clipped_expectation_abs a y z (by simpa using hn) ha hz
    (by simpa using hnorm) (by simpa using hcorr)

theorem canonicalClipped_lower_tail (n : ℕ) (a t : ℝ) (y z : Fin n → ℝ)
    (hn : 0 < n) (ha : 0 ≤ a) (hz : ∀ i, z i = 1 ∨ z i = -1)
    (hnorm : ∑ i, y i ^ 2 ≤ (n : ℝ))
    (hcorr : a * (n : ℝ) ≤ |∑ i, y i * z i|) (ht : 0 < t) :
    eventMass (mass (canonicalClippedLaw n a y))
      {x | canonicalOverlap n z x < a ^ 2 - t} ≤ Real.exp (-(n : ℝ) * t ^ 2 / 2) := by
  rw [canonicalClippedLaw, canonicalLaw_failure_event]
  simpa only [Fintype.card_fin] using KS1694Rounding.clipped_lower_tail a t y z
    (by simpa using hn) ha hz (by simpa using hnorm) (by simpa using hcorr) ht

theorem canonicalClipped_success_probability (n : ℕ) (a δ : ℝ) (y z : Fin n → ℝ)
    (hn : 0 < n) (ha : 0 ≤ a) (hz : ∀ i, z i = 1 ∨ z i = -1)
    (hnorm : ∑ i, y i ^ 2 ≤ (n : ℝ))
    (hcorr : a * (n : ℝ) ≤ |∑ i, y i * z i|) (hδ : 0 < δ ∧ δ < 1) :
    1 - δ ≤ eventMass (mass (canonicalClippedLaw n a y))
      {x | a ^ 2 - Real.sqrt (2 * Real.log (1 / δ) / n) ≤ canonicalOverlap n z x} := by
  rw [canonicalClippedLaw, canonicalLaw_success_event]
  simpa only [Fintype.card_fin] using KS1694Rounding.clipped_success_probability a δ y z
    (by simpa using hn) ha hz (by simpa using hnorm) (by simpa using hcorr) hδ

theorem canonicalClipped_half_failure (n : ℕ) (a : ℝ) (y z : Fin n → ℝ)
    (hn : 0 < n) (ha : 0 ≤ a) (hz : ∀ i, z i = 1 ∨ z i = -1)
    (hnorm : ∑ i, y i ^ 2 ≤ (n : ℝ))
    (hcorr : a * (n : ℝ) ≤ |∑ i, y i * z i|) :
    eventMass (mass (canonicalClippedLaw n a y))
      {x | canonicalOverlap n z x < a ^ 2 / 2} ≤ Real.exp (-(n : ℝ) * a ^ 4 / 8) := by
  by_cases haz : a = 0
  · have he : {x | canonicalOverlap n z x < a ^ 2 / 2} = ∅ := by
      ext x
      simp [haz, not_lt.mpr (canonicalOverlap_nonneg n z x)]
    rw [he]
    simp [eventMass, haz]
  · have ht : 0 < a ^ 2 / 2 := by positivity
    have h := canonicalClipped_lower_tail n a (a ^ 2 / 2) y z hn ha hz hnorm hcorr ht
    have hthreshold : a ^ 2 - a ^ 2 / 2 = a ^ 2 / 2 := by ring
    have hexponent : -(n : ℝ) * (a ^ 2 / 2) ^ 2 / 2 = -(n : ℝ) * a ^ 4 / 8 := by ring
    simpa only [hthreshold, hexponent] using h

theorem canonicalClipped_half_success (n : ℕ) (a : ℝ) (y z : Fin n → ℝ)
    (hn : 0 < n) (ha : 0 ≤ a) (hz : ∀ i, z i = 1 ∨ z i = -1)
    (hnorm : ∑ i, y i ^ 2 ≤ (n : ℝ))
    (hcorr : a * (n : ℝ) ≤ |∑ i, y i * z i|) :
    1 - Real.exp (-(n : ℝ) * a ^ 4 / 8) ≤
      eventMass (mass (canonicalClippedLaw n a y)) {x | a ^ 2 / 2 ≤ canonicalOverlap n z x} := by
  rw [canonicalClippedLaw, canonicalLaw_success_event]
  simpa only [Fintype.card_fin] using KS1694Rounding.clipped_half_signal_probability a y z
    (by simpa using hn) ha hz (by simpa using hnorm) (by simpa using hcorr)

/-- The actual repaired simulator inherits the rounding guarantee, conditional on
its explicit TV approximation to this canonical clipped law. -/
theorem repaired_canonicalClipped_failure (n q0 : ℕ) (a : ℝ) (y z : Fin n → ℝ)
    (P : PMF (CanonicalLabel n)) (hn : 0 < n) (ha : 0 ≤ a)
    (hz : ∀ i, z i = 1 ∨ z i = -1)
    (hnorm : ∑ i, y i ^ 2 ≤ (n : ℝ))
    (hcorr : a * (n : ℝ) ≤ |∑ i, y i * z i|)
    (hTV : totalVariation P (canonicalClippedLaw n a y) ≤ simulationTolerance n)
    (hweight : repairWeight n q0 ≤ 1 / 2) :
    eventMass (mass (repairLaw n q0 P)) {x | canonicalOverlap n z x < a ^ 2 / 2} ≤
      Real.exp (-(n : ℝ) * a ^ 4 / 8) + simulationTolerance n + repairWeight n q0 := by
  have htransfer := repair_event_le_reference_add n q0 P (canonicalClippedLaw n a y)
    (simulationTolerance n) hTV hweight {x | canonicalOverlap n z x < a ^ 2 / 2}
  have htail := canonicalClipped_half_failure n a y z hn ha hz hnorm hcorr
  linarith

section SourceCoordinates

open scoped RealInnerProductSpace

/-- Canonical labels under the source's unit-ball input and `sqrt(n)` scaling. -/
def canonicalSourceLaw (n : ℕ) (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    PMF (CanonicalLabel n) := canonicalLaw n (KS1694Rounding.sourceLaw a x)

theorem canonicalOverlap_normalizedOutput (n : ℕ) (z : Fin n → ℝ) (ω : Fin n → Bool) :
    canonicalOverlap n z (canonicalize n ω) =
      |⟪KS1694Rounding.normalizedOutput ω, KS1694Rounding.normalizedPlanted z⟫| := by
  rw [canonicalOverlap_canonicalize, KS1694Rounding.normalized_overlap_eq]

theorem canonicalSource_expectation (n : ℕ) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℝ)
    (hn : 0 < n) (ha : 0 ≤ a) (hz : ∀ i, z i = 1 ∨ z i = -1) (hx : ‖x‖ ≤ 1)
    (hcorr : a ≤ |⟪x, KS1694Rounding.normalizedPlanted z⟫|) :
    a ^ 2 ≤ ∫ c, canonicalOverlap n z c ∂(canonicalSourceLaw n a x).toMeasure := by
  rw [canonicalSourceLaw, canonicalLaw_integral_overlap]
  exact KS1694Rounding.lemma8_3_expectation hn a x z ha hz hx hcorr

theorem canonicalSource_lower_tail (n : ℕ) (a t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℝ)
    (hn : 0 < n) (ha : 0 ≤ a) (hz : ∀ i, z i = 1 ∨ z i = -1) (hx : ‖x‖ ≤ 1)
    (hcorr : a ≤ |⟪x, KS1694Rounding.normalizedPlanted z⟫|) (ht : 0 < t) :
    eventMass (mass (canonicalSourceLaw n a x))
      {c | canonicalOverlap n z c < a ^ 2 - t} ≤ Real.exp (-(n : ℝ) * t ^ 2 / 2) := by
  rw [canonicalSourceLaw, canonicalLaw_failure_event]
  exact KS1694Rounding.lemma8_3_tail hn a t x z ha hz hx hcorr ht

theorem canonicalSource_success_probability (n : ℕ) (a δ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℝ)
    (hn : 0 < n) (ha : 0 ≤ a) (hz : ∀ i, z i = 1 ∨ z i = -1) (hx : ‖x‖ ≤ 1)
    (hcorr : a ≤ |⟪x, KS1694Rounding.normalizedPlanted z⟫|) (hδ : 0 < δ ∧ δ < 1) :
    1 - δ ≤ eventMass (mass (canonicalSourceLaw n a x))
      {c | a ^ 2 - Real.sqrt (2 * Real.log (1 / δ) / n) ≤ canonicalOverlap n z c} := by
  rw [canonicalSourceLaw, canonicalLaw_success_event]
  exact KS1694Rounding.lemma8_3_success_probability hn a δ x z ha hz hx hcorr hδ

theorem canonicalSource_half_failure (n : ℕ) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℝ)
    (hn : 0 < n) (ha : 0 ≤ a) (hz : ∀ i, z i = 1 ∨ z i = -1) (hx : ‖x‖ ≤ 1)
    (hcorr : a ≤ |⟪x, KS1694Rounding.normalizedPlanted z⟫|) :
    eventMass (mass (canonicalSourceLaw n a x)) {c | canonicalOverlap n z c < a ^ 2 / 2} ≤
      Real.exp (-(n : ℝ) * a ^ 4 / 8) := by
  by_cases haz : a = 0
  · have he : {c | canonicalOverlap n z c < a ^ 2 / 2} = ∅ := by
      ext c
      simp [haz, not_lt.mpr (canonicalOverlap_nonneg n z c)]
    rw [he]
    simp [eventMass, haz]
  · have ht : 0 < a ^ 2 / 2 := by positivity
    have h := canonicalSource_lower_tail n a (a ^ 2 / 2) x z hn ha hz hx hcorr ht
    have hthreshold : a ^ 2 - a ^ 2 / 2 = a ^ 2 / 2 := by ring
    have hexponent : -(n : ℝ) * (a ^ 2 / 2) ^ 2 / 2 = -(n : ℝ) * a ^ 4 / 8 := by ring
    simpa only [hthreshold, hexponent] using h

theorem canonicalSource_half_success (n : ℕ) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℝ)
    (hn : 0 < n) (ha : 0 ≤ a) (hz : ∀ i, z i = 1 ∨ z i = -1) (hx : ‖x‖ ≤ 1)
    (hcorr : a ≤ |⟪x, KS1694Rounding.normalizedPlanted z⟫|) :
    1 - Real.exp (-(n : ℝ) * a ^ 4 / 8) ≤
      eventMass (mass (canonicalSourceLaw n a x)) {c | a ^ 2 / 2 ≤ canonicalOverlap n z c} := by
  rw [canonicalSourceLaw, canonicalLaw_success_event]
  exact KS1694Rounding.lemma8_3_half_signal hn a x z ha hz hx hcorr

/-- Source-normalized weak-recovery bound for the repaired finite simulator.
The only simulation input is its stated TV distance to the actual canonical rounder. -/
theorem repaired_canonicalSource_failure (n q0 : ℕ) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℝ) (P : PMF (CanonicalLabel n))
    (hn : 0 < n) (ha : 0 ≤ a) (hz : ∀ i, z i = 1 ∨ z i = -1) (hx : ‖x‖ ≤ 1)
    (hcorr : a ≤ |⟪x, KS1694Rounding.normalizedPlanted z⟫|)
    (hTV : totalVariation P (canonicalSourceLaw n a x) ≤ simulationTolerance n)
    (hweight : repairWeight n q0 ≤ 1 / 2) :
    eventMass (mass (repairLaw n q0 P)) {c | canonicalOverlap n z c < a ^ 2 / 2} ≤
      Real.exp (-(n : ℝ) * a ^ 4 / 8) + simulationTolerance n + repairWeight n q0 := by
  have htransfer := repair_event_le_reference_add n q0 P (canonicalSourceLaw n a x)
    (simulationTolerance n) hTV hweight {c | canonicalOverlap n z c < a ^ 2 / 2}
  have htail := canonicalSource_half_failure n a x z hn ha hz hx hcorr
  linarith

end SourceCoordinates

end
end PurePrivacy1694.KS
