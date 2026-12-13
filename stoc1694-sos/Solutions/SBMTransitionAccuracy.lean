module

public import Solutions.SBMTransition

@[expose] public section

/-!
# Accuracy of the executed rounded-table transition (Lemma A.16)

This file identifies the actual integer-ticket sampler's real probability masses
with the downward-rounded row and its remainder.  Consequently the real half-L1
estimate applies to its PMF, and deterministic decoding into neighboring states
cannot increase the error.  The last table entry is explicitly decoded as staying
at the current state.

The rational lower endpoints, their certified errors, and the ideal probabilities
are inputs.  Their computation from score/exponential intervals is not proved here.
-/

set_option autoImplicit false

namespace PurePrivacy1694.SBM

open scoped BigOperators ENNReal
open SBM1694FiniteWalk

/-- Indices below `m` are neighbor options; the remaining index is the remainder.
The definition is total even for unused, out-of-table indices. -/
def optionIndex (m j : ℕ) : Option (Fin m) :=
  if h : j < m then some ⟨j, h⟩ else none

theorem optionIndex_eq_some (m j : ℕ) (i : Fin m) :
    optionIndex m j = some i ↔ j = i.val := by
  unfold optionIndex
  split_ifs with h
  · simp only [Option.some.injEq, Fin.ext_iff]
  · simp only [false_iff]
    intro heq
    exact h (heq ▸ i.isLt)

/-- The executed ticket law before decoding neighbor options into states. -/
noncomputable def roundedOptionLaw {m : ℕ} (q : ℕ) (lower : Fin m → ℚ)
    (hsum : (transitionCounts q lower).sum = 2 ^ q) : PMF (Option (Fin m)) :=
  (ticketLaw (transitionCounts q lower) (by rw [hsum]; positivity)).map (optionIndex m)

theorem roundedOptionLaw_some {m : ℕ} (q : ℕ) (lower : Fin m → ℚ)
    (hsum : (transitionCounts q lower).sum = 2 ^ q) (i : Fin m) :
    roundedOptionLaw q lower hsum (some i) =
      (dyadicCount q (lower i) : ℝ≥0∞) / (2 ^ q : ℕ) := by
  classical
  unfold roundedOptionLaw
  rw [PMF.map_apply]
  simp_rw [eq_comm (a := some i), optionIndex_eq_some]
  rw [tsum_ite_eq, ticketLaw_apply, hsum]
  have hentry : (transitionCounts q lower)[i.val]?.getD 0 = dyadicCount q (lower i) := by
    simp only [transitionCounts]
    rw [List.getElem?_append_left (by simp)]
    simp
  rw [hentry]

/-- Exact real masses of the sampler: rounded neighbor probabilities and the entire
unused mass at `none`. The latter follows from normalization, without enumerating tickets. -/
theorem roundedOptionLaw_mass {m : ℕ} (q : ℕ) (lower : Fin m → ℚ)
    (hsum : (transitionCounts q lower).sum = 2 ^ q) (o : Option (Fin m)) :
    mass (roundedOptionLaw q lower hsum) o =
      withRemainder (fun i => (dyadicProbability q (lower i) : ℝ)) o := by
  have hsome (i : Fin m) : mass (roundedOptionLaw q lower hsum) (some i) =
      (dyadicProbability q (lower i) : ℝ) := by
    rw [mass, roundedOptionLaw_some]
    simp [dyadicProbability, ENNReal.toReal_div]
  cases o with
  | some i => exact hsome i
  | none =>
    have h := mass_sum (roundedOptionLaw q lower hsum)
    rw [Fintype.sum_option] at h
    simp_rw [hsome] at h
    simp only [withRemainder]
    linarith

theorem withRemainder_nonneg {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i ≤ 1) (o : Option ι) :
    0 ≤ withRemainder p o := by
  cases o with
  | none => exact sub_nonneg.mpr hsum
  | some i => exact hp i

/-- The ideal normalized option row, with its stay-put remainder. -/
noncomputable def remainderPMF {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i ≤ 1) : PMF (Option ι) :=
  PMF.ofFintype (fun o => ENNReal.ofReal (withRemainder p o)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun o _ => withRemainder_nonneg p hp hsum o)]
    rw [withRemainder_sum]
    simp)

theorem remainderPMF_mass {ι : Type*} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i ≤ 1) (o : Option ι) :
    mass (remainderPMF p hp hsum) o = withRemainder p o := by
  exact ENNReal.toReal_ofReal (withRemainder_nonneg p hp hsum o)

/-- The analytic rounded-row bound is a bound for the actual sampled option PMF. -/
theorem roundedOptionLaw_totalVariation_le {m : ℕ} (q : ℕ) (lower : Fin m → ℚ)
    (p : Fin m → ℝ) (ζ : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hlower : ∀ i, (lower i : ℝ) ≤ p i) (hwidth : ∀ i, p i - lower i ≤ ζ)
    (hsum : ∑ i, p i ≤ 1) :
    totalVariation
      (roundedOptionLaw q lower (transitionCounts_sum q lower p hp hlower hsum))
      (remainderPMF p hp hsum) ≤ m * (ζ + (2 ^ q : ℝ)⁻¹) := by
  unfold totalVariation
  simp_rw [roundedOptionLaw_mass, remainderPMF_mass]
  exact rounded_row_halfL1_le q lower p ζ hp hlower hwidth

section DeterministicDecoding

variable {α β : Type*} [Fintype α] [Fintype β]

omit [Fintype β] in
/-- Real masses under deterministic decoding are sums over the decoder's fibers. -/
theorem mass_map [DecidableEq β] (p : PMF α) (f : α → β) (b : β) :
    mass (p.map f) b = ∑ a, if b = f a then mass p a else 0 := by
  classical
  unfold mass
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun a _ => by split_ifs <;> simp [p.apply_ne_top])]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp

/-- Decoding may merge neighbors; injectivity is unnecessary for the TV bound. -/
theorem totalVariation_map_le (p r : PMF α) (f : α → β) :
    totalVariation (p.map f) (r.map f) ≤ totalVariation p r := by
  classical
  have hpoint (b : β) : |mass (p.map f) b - mass (r.map f) b| ≤
      ∑ a, if b = f a then |mass p a - mass r a| else 0 := by
    rw [mass_map, mass_map, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ a, |(if b = f a then mass p a else 0) -
          (if b = f a then mass r a else 0)| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        split_ifs <;> simp
  have hsum : (∑ b, |mass (p.map f) b - mass (r.map f) b|) ≤
      ∑ a, |mass p a - mass r a| := by
    calc
      _ ≤ ∑ b, ∑ a, if b = f a then |mass p a - mass r a| else 0 :=
        Finset.sum_le_sum (fun b _ => hpoint b)
      _ = _ := by rw [Finset.sum_comm]; simp
  unfold totalVariation
  linarith

end DeterministicDecoding

/-- Decode a neighbor option; `none` explicitly means staying in the current state. -/
def neighborDecode {S : Type*} {m : ℕ} (next : S → Fin m → S) (s : S) :
    Option (Fin m) → S
  | none => s
  | some i => next s i

/-- Executable rounded local transition, including the prescribed stay-put decoder. -/
def roundedNeighborStep {S : Type*} {q m : ℕ} (lower : S → Fin m → ℚ)
    (next : S → Fin m → S) : S → BitBlock q → S :=
  roundedTableStep lower (fun s j => neighborDecode next s (optionIndex m j))

/-- The executed state's kernel is the deterministic image of the proven option law. -/
theorem roundedNeighborStep_kernel {S : Type*} {q m : ℕ}
    (lower : S → Fin m → ℚ) (next : S → Fin m → S) (p : S → Fin m → ℝ)
    (hp : ∀ s i, 0 ≤ p s i) (hlower : ∀ s i, (lower s i : ℝ) ≤ p s i)
    (hsum : ∀ s, ∑ i, p s i ≤ 1) (s : S) :
    kernel (roundedNeighborStep (q := q) lower next) s =
      (roundedOptionLaw q (lower s)
        (transitionCounts_sum q (lower s) (p s) (hp s) (hlower s) (hsum s))).map
          (neighborDecode next s) := by
  rw [roundedNeighborStep, roundedTableStep_kernel lower _ p hp hlower hsum s]
  unfold roundedOptionLaw
  rw [PMF.map_comp]
  rfl

/-- Transition error for the actual Boolean-tape implementation compared with the
ideal decoded row. This is the hypothesis required by the finite-walk error theorem. -/
theorem roundedNeighborStep_totalVariation_le {S : Type*} [Fintype S] {q m : ℕ}
    (lower : S → Fin m → ℚ) (next : S → Fin m → S) (p : S → Fin m → ℝ) (ζ : ℝ)
    (hp : ∀ s i, 0 ≤ p s i) (hlower : ∀ s i, (lower s i : ℝ) ≤ p s i)
    (hwidth : ∀ s i, p s i - lower s i ≤ ζ) (hsum : ∀ s, ∑ i, p s i ≤ 1)
    (s : S) :
    totalVariation (kernel (roundedNeighborStep (q := q) lower next) s)
      ((remainderPMF (p s) (hp s) (hsum s)).map (neighborDecode next s)) ≤
      m * (ζ + (2 ^ q : ℝ)⁻¹) := by
  rw [roundedNeighborStep_kernel lower next p hp hlower hsum s]
  exact (totalVariation_map_le _ _ (neighborDecode next s)).trans
    (roundedOptionLaw_totalVariation_le q (lower s) (p s) ζ (hp s) (hlower s)
      (hwidth s) (hsum s))

end PurePrivacy1694.SBM
