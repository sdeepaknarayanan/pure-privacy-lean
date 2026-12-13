module

public import Mathlib

@[expose] public section

set_option autoImplicit false

/-!
Finite-event privacy accounting from Lemma A.16 of submitted STOC paper #1694,
PDF pp.213–214 (printed pp.212–213).

The reference atom law, its sampler approximation, and its public atom floor are
explicit inputs. No sampling guarantee is assumed beyond the stated error bound.
The inequalities do not require normalization; applications supply nonnegativity
and unit total mass when identifying these arrays with probability laws.
-/

namespace PurePrivacy1694.SBM

open scoped BigOperators

/-- The mass of an arbitrary event in a finite output space. -/
noncomputable def eventMass {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (A : Set Ω) : ℝ := by
  classical
  exact ∑ v, if v ∈ A then p v else 0

@[simp] theorem eventMass_singleton {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (v : Ω) : eventMass p {v} = p v := by
  classical
  simp [eventMass]

/-- Pure-DP event inequalities for finite atom arrays. -/
def FinitePureDP {D Ω : Type*} [Fintype Ω]
    (adj : D → D → Prop) (p : D → Ω → ℝ) (ε : ℝ) : Prop :=
  ∀ d d', adj d d' → ∀ A : Set Ω,
    eventMass (p d) A ≤ Real.exp ε * eventMass (p d') A

/-- Singleton privacy inequalities imply privacy for every event. -/
theorem finite_pureDP_of_atom_inequality {D Ω : Type*} [Fintype Ω]
    (adj : D → D → Prop) (p : D → Ω → ℝ) (ε : ℝ)
    (hpriv : ∀ d d', adj d d' → ∀ v, p d v ≤ Real.exp ε * p d' v) :
    FinitePureDP adj p ε := by
  classical
  intro d d' hadj A
  unfold eventMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v hv
  by_cases hmem : v ∈ A
  · simpa only [hmem, if_true] using hpriv d d' hadj v
  · simp [hmem]

/-- The pointwise exponential envelope contributes twice its log error. -/
theorem private_atom_transfer
    (p p' q q' ε a : ℝ)
    (href : p ≤ Real.exp ε * p')
    (hupper : q ≤ Real.exp a * p)
    (hlower : Real.exp (-a) * p' ≤ q') :
    q ≤ Real.exp (ε + 2 * a) * q' := by
  have hback : p' ≤ Real.exp a * q' := by
    calc
      p' = Real.exp a * (Real.exp (-a) * p') := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
      _ ≤ Real.exp a * q' :=
        mul_le_mul_of_nonneg_left hlower (Real.exp_pos _).le
  calc
    q ≤ Real.exp a * p := hupper
    _ ≤ Real.exp a * (Real.exp ε * p') :=
      mul_le_mul_of_nonneg_left href (Real.exp_pos _).le
    _ = Real.exp (ε + a) * p' := by rw [Real.exp_add]; ring
    _ ≤ Real.exp (ε + a) * (Real.exp a * q') :=
      mul_le_mul_of_nonneg_left hback (Real.exp_pos _).le
    _ = Real.exp (ε + 2 * a) * q' := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- Finite sampling preserves pure privacy with the paper's `2a` allowance. -/
theorem finite_pureDP_of_exp_envelope {D Ω : Type*} [Fintype Ω]
    (adj : D → D → Prop) (p q : D → Ω → ℝ) (ε a : ℝ)
    (hpriv : ∀ d d', adj d d' → ∀ v, p d v ≤ Real.exp ε * p d' v)
    (hlower : ∀ d v, Real.exp (-a) * p d v ≤ q d v)
    (hupper : ∀ d v, q d v ≤ Real.exp a * p d v) :
    FinitePureDP adj q (ε + 2 * a) := by
  apply finite_pureDP_of_atom_inequality
  intro d d' hadj v
  exact private_atom_transfer (p d v) (p d' v) (q d v) (q d' v) ε a
    (hpriv d d' hadj v) (hupper d v) (hlower d' v)

/-- A public atom floor converts absolute error into a relative envelope. -/
theorem multiplicative_envelope_of_abs_error
    (p q p₀ δ t : ℝ) (hfloor : p₀ ≤ p) (ht : 0 ≤ t)
    (herr : |q - p| ≤ δ) (hδ : δ ≤ t * p₀) :
    (1 - t) * p ≤ q ∧ q ≤ (1 + t) * p := by
  have hrel : |q - p| ≤ t * p :=
    herr.trans (hδ.trans (mul_le_mul_of_nonneg_left hfloor ht))
  rcases abs_le.mp hrel with ⟨hl, hu⟩
  constructor <;> nlinarith

/-- The paper's relative tolerance `a / 16` fits inside its log-error budget.
The proof works throughout `0 ≤ a ≤ 1`, beyond the used range `a ≤ 1/1000`.
-/
theorem exp_bounds_of_relative_tolerance (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    Real.exp (-a) ≤ 1 - a / 16 ∧ 1 + a / 16 ≤ Real.exp a := by
  have hlin : 1 + a ≤ Real.exp a := by
    simpa only [add_comm] using Real.add_one_le_exp a
  constructor
  · have hpos : 0 < 1 + a := by linarith
    apply (mul_le_mul_iff_left₀ hpos).mp
    calc
      Real.exp (-a) * (1 + a) ≤ Real.exp (-a) * Real.exp a :=
        mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
      _ ≤ (1 - a / 16) * (1 + a) := by
        nlinarith [mul_nonneg ha (sub_nonneg.mpr ha1)]
  · apply le_trans _ hlin
    linarith

/-- Absolute atom error `δ ≤ a p₀ / 16` yields the exponential envelope. -/
theorem exp_envelope_of_abs_error
    (p q p₀ δ a : ℝ) (hp₀ : 0 ≤ p₀) (hfloor : p₀ ≤ p)
    (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (herr : |q - p| ≤ δ) (hδ : δ ≤ a * p₀ / 16) :
    Real.exp (-a) * p ≤ q ∧ q ≤ Real.exp a * p := by
  have hp : 0 ≤ p := hp₀.trans hfloor
  have hrel := multiplicative_envelope_of_abs_error p q p₀ δ (a / 16)
    hfloor (div_nonneg ha (by norm_num)) herr (by nlinarith [hδ])
  have hexp := exp_bounds_of_relative_tolerance a ha ha1
  exact ⟨(mul_le_mul_of_nonneg_right hexp.1 hp).trans hrel.1,
    hrel.2.trans (mul_le_mul_of_nonneg_right hexp.2 hp)⟩

/-- In particular, the exact logarithmic tolerance in Lemma A.16 is valid. -/
theorem paper_exp_envelope_of_abs_error
    (p q p₀ δ a : ℝ) (hp₀ : 0 ≤ p₀) (hfloor : p₀ ≤ p)
    (ha : 0 ≤ a) (ha_small : a ≤ 1 / 1000)
    (herr : |q - p| ≤ δ) (hδ : δ ≤ a * p₀ / 16) :
    Real.exp (-a) * p ≤ q ∧ q ≤ Real.exp a * p := by
  exact exp_envelope_of_abs_error p q p₀ δ a hp₀ hfloor ha (by linarith) herr hδ

/-- Eventwise absolute-error control includes each singleton event. -/
theorem atom_error_of_event_error {Ω : Type*} [Fintype Ω]
    (p q : Ω → ℝ) (δ : ℝ)
    (herr : ∀ A : Set Ω, |eventMass q A - eventMass p A| ≤ δ) (v : Ω) :
    |q v - p v| ≤ δ := by
  simpa only [eventMass_singleton] using herr {v}

/-- The privacy conclusion of Lemma A.16 from a public floor and atom errors. -/
theorem finite_pureDP_of_uniform_atom_error {D Ω : Type*} [Fintype Ω]
    (adj : D → D → Prop) (p q : D → Ω → ℝ) (ε a p₀ δ : ℝ)
    (hpriv : ∀ d d', adj d d' → ∀ v, p d v ≤ Real.exp ε * p d' v)
    (hp₀ : 0 ≤ p₀) (hfloor : ∀ d v, p₀ ≤ p d v)
    (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (herr : ∀ d v, |q d v - p d v| ≤ δ) (hδ : δ ≤ a * p₀ / 16) :
    FinitePureDP adj q (ε + 2 * a) := by
  have henv := fun d v => exp_envelope_of_abs_error
    (p d v) (q d v) p₀ δ a hp₀ (hfloor d v) ha ha1 (herr d v) hδ
  exact finite_pureDP_of_exp_envelope adj p q ε a hpriv
    (fun d v => (henv d v).1) (fun d v => (henv d v).2)

/-- An eventwise total-variation bound supplies the needed atom errors. -/
theorem finite_pureDP_of_event_error {D Ω : Type*} [Fintype Ω]
    (adj : D → D → Prop) (p q : D → Ω → ℝ) (ε a p₀ δ : ℝ)
    (hpriv : ∀ d d', adj d d' → ∀ v, p d v ≤ Real.exp ε * p d' v)
    (hp₀ : 0 ≤ p₀) (hfloor : ∀ d v, p₀ ≤ p d v)
    (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (herr : ∀ d (A : Set Ω), |eventMass (q d) A - eventMass (p d) A| ≤ δ)
    (hδ : δ ≤ a * p₀ / 16) :
    FinitePureDP adj q (ε + 2 * a) := by
  exact finite_pureDP_of_uniform_atom_error adj p q ε a p₀ δ hpriv hp₀ hfloor ha ha1
    (fun d v => atom_error_of_event_error (p d) (q d) δ (herr d) v) hδ

end PurePrivacy1694.SBM
