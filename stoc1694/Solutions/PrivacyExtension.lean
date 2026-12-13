import Solutions.PrivacyExtensionEvents
import Solutions.PrivacyExtensionMeasure
import Solutions.PrivacyExtensionUtility

set_option autoImplicit false

/-!
Lemma 5.1 of "Pure privacy for structured problems in polynomial time",
STOC 2027 submission #1694, submitted PDF pp.29–30 (printed pp.28–29).
The certified family is indexed only by certified datasets. The construction
returns genuine probability measures on an arbitrary measurable output space.
No running-time claim is included: Lemma 5.1 is a distributional theorem.
-/

open MeasureTheory

namespace PurePrivacy1694

variable {D Ω : Type*} [MeasurableSpace Ω]

/-- Pure differential privacy, stated on all measurable events. -/
def PureDP (adj : D → D → Prop) (ε : ℝ) (M : D → ProbabilityMeasure Ω) : Prop :=
  ∀ d d', adj d d' → ∀ A : Set Ω, MeasurableSet A →
    (M d : Measure Ω).real A ≤ Real.exp ε * (M d' : Measure Ω).real A

/-- A total family used only to apply the scalar event lemma. Off the certified
class it is the reference law, so this introduces no extra existence assumption. -/
noncomputable def certifiedFamily (cert : D → Prop) (U : ProbabilityMeasure Ω)
    (P : {d : D // cert d} → ProbabilityMeasure Ω) (d : D) : ProbabilityMeasure Ω := by
  classical
  exact if h : cert d then P ⟨d, h⟩ else U

/-- Exactly the piecewise construction in equation (5.1). -/
noncomputable def extension (cert : D → Prop) (U : ProbabilityMeasure Ω)
    (P : {d : D // cert d} → ProbabilityMeasure Ω) (depth : D → ℝ)
    (R s : ℝ) (hR : 1 ≤ R) (hs : 0 ≤ s) (hdepth : ∀ d, 0 ≤ depth d)
    (d : D) : ProbabilityMeasure Ω := by
  classical
  exact if h : cert d then
    PurePrivacy1694Measure.mixture U (P ⟨d, h⟩) (weight R s (depth d))
      (weight_nonneg R s (depth d) hR hs (hdepth d))
      (weight_le_one R s (depth d) hR)
  else U

theorem extension_real (cert : D → Prop) (U : ProbabilityMeasure Ω)
    (P : {d : D // cert d} → ProbabilityMeasure Ω) (depth : D → ℝ)
    (R s : ℝ) (hR : 1 ≤ R) (hs : 0 ≤ s) (hdepth : ∀ d, 0 ≤ depth d)
    (d : D) (A : Set Ω) :
    (extension cert U P depth R s hR hs hdepth d : Measure Ω).real A =
      extendedMass cert depth (fun d => (certifiedFamily cert U P d : Measure Ω).real A)
        R s ((U : Measure Ω).real A) d := by
  classical
  by_cases hc : cert d
  · simp only [extension, certifiedFamily, extendedMass, hc, dite_true, if_true]
    exact PurePrivacy1694Measure.mixture_real U (P ⟨d, hc⟩) _ _ _ A
  · simp only [extension, extendedMass, hc, dite_false, if_false]

theorem extension_private (cert : D → Prop) (adj : D → D → Prop)
    (U : ProbabilityMeasure Ω) (P : {d : D // cert d} → ProbabilityMeasure Ω)
    (depth : D → ℝ) (R s ε : ℝ) (hR : 1 ≤ R) (hs : 0 ≤ s) (hε : 0 ≤ ε)
    (hdepth : ∀ d, 0 ≤ depth d)
    (hout : ∀ d, ¬cert d → depth d = 0)
    (hstable : ∀ d d', adj d d' → |depth d - depth d'| ≤ 1)
    (hdom : ∀ d : {d : D // cert d}, ∀ A : Set Ω, MeasurableSet A →
      (P d : Measure Ω).real A ≤ R * (U : Measure Ω).real A)
    (hpriv : ∀ d d' : {d : D // cert d}, adj d.val d'.val →
      ∀ A : Set Ω, MeasurableSet A →
      (P d : Measure Ω).real A ≤ Real.exp ε * (P d' : Measure Ω).real A) :
    PureDP adj (ε + s) (extension cert U P depth R s hR hs hdepth) := by
  classical
  intro d d' hadj A hA
  rw [extension_real, extension_real]
  apply extendedMass_private cert adj depth _ R s _ ε hR hs
    measureReal_nonneg hε hdepth hout hstable
  · intro e _
    exact measureReal_nonneg
  · intro e he
    simpa only [certifiedFamily, he, dite_true] using hdom ⟨e, he⟩ A hA
  · intro e e' he he' haa
    simpa only [certifiedFamily, he, he', dite_true] using hpriv ⟨e, he⟩ ⟨e', he'⟩ haa A hA
  · exact hadj

theorem extension_totalVariation_le (cert : D → Prop) (U : ProbabilityMeasure Ω)
    (P : {d : D // cert d} → ProbabilityMeasure Ω) (depth : D → ℝ)
    (R s : ℝ) (hR : 1 ≤ R) (hs : 0 ≤ s) (hdepth : ∀ d, 0 ≤ depth d)
    (d : {d : D // cert d}) :
    PurePrivacy1694Measure.totalVariation
      (extension cert U P depth R s hR hs hdepth d.val) (P d) ≤
      R / (Real.exp (s * depth d.val) + R - 1) := by
  classical
  simp only [extension, d.prop, dite_true]
  have hm := PurePrivacy1694Measure.mixture_totalVariation_le U (P d)
    (weight R s (depth d.val))
    (weight_nonneg R s (depth d.val) hR hs (hdepth d.val))
    (weight_le_one R s (depth d.val) hR)
  have hw : 1 - weight R s (depth d.val) =
      R / (Real.exp (s * depth d.val) + R - 1) :=
    PurePrivacy1694Utility.one_sub_mixingWeight hR
  exact hm.trans_eq hw

/-- Full distributional conclusion of submitted Lemma 5.1, including its
explicit total-variation estimate and logarithmic depth threshold. -/
theorem lemma_5_1 (cert : D → Prop) (adj : D → D → Prop) (_hsymm : Symmetric adj)
    (U : ProbabilityMeasure Ω) (P : {d : D // cert d} → ProbabilityMeasure Ω)
    (depth : D → ℝ) (R s ε : ℝ) (hR : 1 ≤ R) (hs : 0 < s) (hε : 0 ≤ ε)
    (hdepth : ∀ d, 0 ≤ depth d)
    (hout : ∀ d, ¬cert d → depth d = 0)
    (hstable : ∀ d d', adj d d' → |depth d - depth d'| ≤ 1)
    (hdom : ∀ d : {d : D // cert d}, ∀ A : Set Ω, MeasurableSet A →
      (P d : Measure Ω).real A ≤ R * (U : Measure Ω).real A)
    (hpriv : ∀ d d' : {d : D // cert d}, adj d.val d'.val →
      ∀ A : Set Ω, MeasurableSet A →
      (P d : Measure Ω).real A ≤ Real.exp ε * (P d' : Measure Ω).real A) :
    let M := extension cert U P depth R s hR hs.le hdepth
    PureDP adj (ε + s) M ∧
    (∀ d : {d : D // cert d},
      PurePrivacy1694Measure.totalVariation (M d.val) (P d) ≤
        R / (Real.exp (s * depth d.val) + R - 1) ∧
      R / (Real.exp (s * depth d.val) + R - 1) ≤ R * Real.exp (-(s * depth d.val))) ∧
    (∀ (d : {d : D // cert d}) (η : ℝ), 0 < η → η < 1 →
      s⁻¹ * (Real.log R + Real.log (1 / η)) ≤ depth d.val →
      PurePrivacy1694Measure.totalVariation (M d.val) (P d) ≤ η) := by
  dsimp only
  refine ⟨extension_private cert adj U P depth R s ε hR hs.le hε hdepth hout hstable hdom hpriv, ?_, ?_⟩
  · intro d
    refine ⟨extension_totalVariation_le cert U P depth R s hR hs.le hdepth d, ?_⟩
    have h := PurePrivacy1694Utility.one_sub_mixingWeight_le_exp (s := s) (t := depth d.val) hR
    rwa [PurePrivacy1694Utility.one_sub_mixingWeight hR] at h
  · intro d η hη _ ht
    apply (extension_totalVariation_le cert U P depth R s hR hs.le hdepth d).trans
    have h := PurePrivacy1694Utility.one_sub_mixingWeight_le_exp (s := s) (t := depth d.val) hR
    rw [PurePrivacy1694Utility.one_sub_mixingWeight hR] at h
    exact h.trans (PurePrivacy1694Utility.exponential_error_le hR hs hη ht)

end PurePrivacy1694
