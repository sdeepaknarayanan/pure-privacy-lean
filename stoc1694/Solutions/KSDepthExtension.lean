import Solutions.KSCertifiedDepth
import Solutions.PrivacyExtension

set_option autoImplicit false

/-!
The numerical depth of Lemma A.25 plugged into the actual probability-measure
extension (A.57). The computed depth's sensitivity is derived from certified
optimum errors. Privacy of the certified component and reference domination
remain explicit hypotheses; these require the localized-powering analysis.
-/

open MeasureTheory
open PurePrivacy1694KSCertifiedDepth

namespace KS1694Extension

def computedDepth {D : Type*} (n : ℕ) (Δ h : ℚ) (lowerV lowerW : D → ℚ) (d : D) : ℝ :=
  numericalDepth n Δ h (lowerV d) (lowerW d)

def computedCertified {D : Type*} (n : ℕ) (Δ h : ℚ) (lowerV lowerW : D → ℚ) (d : D) : Prop :=
  0 < numericalDepth n Δ h (lowerV d) (lowerW d)

theorem computedDepth_nonnegative {D : Type*} (n : ℕ) (Δ h : ℚ)
    (lowerV lowerW : D → ℚ) (hΔ : 0 < Δ) (d : D) :
    0 ≤ computedDepth n Δ h lowerV lowerW d := by
  unfold computedDepth
  exact_mod_cast numericalDepth_nonnegative n Δ h (lowerV d) (lowerW d) hΔ

/-- Equation (A.57), with the exact rational computed depth and certified class. -/
noncomputable def numericalExtension {D Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (Δ h : ℚ) (lowerV lowerW : D → ℚ)
    (U : ProbabilityMeasure Ω)
    (P : {d : D // computedCertified n Δ h lowerV lowerW d} → ProbabilityMeasure Ω)
    (R s : ℝ) (hΔ : 0 < Δ) (hR : 1 ≤ R) (hs : 0 ≤ s) : D → ProbabilityMeasure Ω :=
  PurePrivacy1694.extension (computedCertified n Δ h lowerV lowerW) U P
    (computedDepth n Δ h lowerV lowerW) R s hR hs
    (computedDepth_nonnegative n Δ h lowerV lowerW hΔ)

/-- Privacy on every input, including pairs crossing the numerical certification boundary. -/
theorem numerical_extension_private {D Ω : Type*} [MeasurableSpace Ω]
    (adj : D → D → Prop) (n : ℕ) (Δ h : ℚ) (V W : D → ℝ) (lowerV lowerW : D → ℚ)
    (hn : 0 < n) (hΔ : 0 < Δ)
    (hcertV : ∀ d, CertifiedLower (V d) (lowerV d) (certificateTolerance n Δ h))
    (hcertW : ∀ d, CertifiedLower (W d) (lowerW d) (certificateTolerance n Δ h))
    (hV : ∀ d d', adj d d' → |V d - V d'| ≤ (guard n Δ : ℚ))
    (hW : ∀ d d', adj d d' → |W d - W d'| ≤ (guard n Δ : ℚ))
    (U : ProbabilityMeasure Ω)
    (P : {d : D // computedCertified n Δ h lowerV lowerW d} → ProbabilityMeasure Ω)
    (R s ε : ℝ) (hR : 1 ≤ R) (hs : 0 ≤ s) (hε : 0 ≤ ε)
    (hdom : ∀ d, ∀ A : Set Ω, MeasurableSet A →
      (P d : Measure Ω).real A ≤ R * (U : Measure Ω).real A)
    (hpriv : ∀ d d', adj d.val d'.val → ∀ A : Set Ω, MeasurableSet A →
      (P d : Measure Ω).real A ≤ Real.exp ε * (P d' : Measure Ω).real A) :
    PurePrivacy1694.PureDP adj (ε + s)
      (numericalExtension n Δ h lowerV lowerW U P R s hΔ hR hs) := by
  apply PurePrivacy1694.extension_private
    (computedCertified n Δ h lowerV lowerW) adj U P
    (computedDepth n Δ h lowerV lowerW) R s ε hR hs hε
    (computedDepth_nonnegative n Δ h lowerV lowerW hΔ)
  · intro d hout
    have h0 := numericalDepth_nonnegative n Δ h (lowerV d) (lowerW d) hΔ
    have h1 : numericalDepth n Δ h (lowerV d) (lowerW d) ≤ 0 := le_of_not_gt hout
    have hz := le_antisymm h1 h0
    simp [computedDepth, hz]
  · intro d d' hadj
    exact numericalDepth_sensitivity_real n Δ h (lowerV d) (lowerW d)
      (lowerV d') (lowerW d') (V d) (W d) (V d') (W d') hn hΔ
      (hcertV d) (hcertW d) (hcertV d') (hcertW d') (hV d d' hadj) (hW d d' hadj)
  · exact hdom
  · exact hpriv

/-- The useful graph margin produces the exponential extension-loss bound used in A.62. -/
theorem numerical_extension_tv_on_deep_input {D Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (Δ h : ℚ) (lowerV lowerW : D → ℚ) (V W : D → ℝ)
    (hn : 0 < n) (hΔ : 0 < Δ) (hh : 0 < h) (hcutoff : 4 * Δ / h ≤ (n : ℚ))
    (U : ProbabilityMeasure Ω)
    (P : {d : D // computedCertified n Δ h lowerV lowerW d} → ProbabilityMeasure Ω)
    (R s : ℝ) (hR : 1 ≤ R) (hs : 0 ≤ s)
    (d : {d : D // computedCertified n Δ h lowerV lowerW d})
    (hcertV : CertifiedLower (V d) (lowerV d) (certificateTolerance n Δ h))
    (hcertW : CertifiedLower (W d) (lowerW d) (certificateTolerance n Δ h))
    (hdeep : 2 * (h : ℝ) ≤ V d - W d) :
    PurePrivacy1694Measure.totalVariation
      (numericalExtension n Δ h lowerV lowerW U P R s hΔ hR hs d) (P d) ≤
      R * Real.exp (-(s * ((h : ℝ) * n / (8 * Δ)))) := by
  have hdQ := numericalDepth_deep_margin n Δ h (lowerV d) (lowerW d) (V d) (W d)
    hn hΔ hh hcutoff hcertV hcertW hdeep
  have hd : (h : ℝ) * n / (8 * Δ) ≤ computedDepth n Δ h lowerV lowerW d := by
    unfold computedDepth
    exact_mod_cast hdQ
  have ht := PurePrivacy1694.extension_totalVariation_le
    (computedCertified n Δ h lowerV lowerW) U P (computedDepth n Δ h lowerV lowerW)
    R s hR hs (computedDepth_nonnegative n Δ h lowerV lowerW hΔ) d
  have he := PurePrivacy1694Utility.one_sub_mixingWeight_le_exp
    (s := s) (t := computedDepth n Δ h lowerV lowerW d) hR
  rw [PurePrivacy1694Utility.one_sub_mixingWeight hR] at he
  apply (ht.trans he).trans
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  apply Real.exp_le_exp.mpr
  exact neg_le_neg (mul_le_mul_of_nonneg_left hd hs)

end KS1694Extension
