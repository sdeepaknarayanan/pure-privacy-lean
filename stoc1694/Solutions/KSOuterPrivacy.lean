import Solutions.KSDepthExtension
import Solutions.KSCanonicalRounding

set_option autoImplicit false

/-!
The outer privacy chain of A.57--A.61: certified component -> numerical-depth
extension -> canonical labels -> finite simulation -> exact dyadic repair.
The theorem derives comparison-law privacy; it does not take it as an extra
assumption. Certified-component privacy/domination, optimum certificates and
the finite simulator's every-input TV guarantee remain explicit obligations.
It contains no claim about the simulator's implementation or bit complexity.
-/

open MeasureTheory
open PurePrivacy1694KSCertifiedDepth
open KS1694Extension

namespace PurePrivacy1694.KS

/-- Post-processing from the measure-level extension theorem to genuine
canonical-label PMFs, on every event. -/
theorem canonicalLaw_private {D : Type*} (adj : D → D → Prop) (n : ℕ)
    (M : D → ProbabilityMeasure (Fin n → Bool)) (ε : ℝ)
    (hM : PurePrivacy1694.PureDP adj ε M) :
    SBM.Gated.PureDP adj (fun d => canonicalLaw n (M d : Measure (Fin n → Bool))) ε := by
  intro d d' hadj A
  change SBM.eventMass (SBM1694FiniteWalk.mass (canonicalLaw n (M d : Measure (Fin n → Bool)))) A ≤
    Real.exp ε * SBM.eventMass
      (SBM1694FiniteWalk.mass (canonicalLaw n (M d' : Measure (Fin n → Bool)))) A
  rw [canonicalLaw_eventMass, canonicalLaw_eventMass]
  exact hM d d' hadj ((canonicalize n) ⁻¹' A) (Set.to_countable _).measurableSet

/-- The comparison canonical-label law (A.58) with the actual computed depth. -/
noncomputable def canonicalExtension {D : Type*}
    (n : ℕ) (Δ h : ℚ) (lowerV lowerW : D → ℚ)
    (U : ProbabilityMeasure (Fin n → Bool))
    (P : {d : D // computedCertified n Δ h lowerV lowerW d} →
      ProbabilityMeasure (Fin n → Bool))
    (R s : ℝ) (hΔ : 0 < Δ) (hR : 1 ≤ R) (hs : 0 ≤ s) (d : D) :
    PMF (CanonicalLabel n) :=
  canonicalLaw n (numericalExtension n Δ h lowerV lowerW U P R s hΔ hR hs d :
    Measure (Fin n → Bool))

/-- All-event privacy of the final repaired finite law, derived through every
outer comparison step. For n=0 the graph-independent result in KSPrivacyRepair
applies directly; this theorem handles the numerical routines at positive n. -/
theorem outer_algorithm_private {D : Type*}
    (adj : D → D → Prop) (n cutoff q0 : ℕ) (Δ h : ℚ)
    (V W : D → ℝ) (lowerV lowerW : D → ℚ) (hn : 0 < n) (hΔ : 0 < Δ)
    (hcertV : ∀ d, CertifiedLower (V d) (lowerV d) (certificateTolerance n Δ h))
    (hcertW : ∀ d, CertifiedLower (W d) (lowerW d) (certificateTolerance n Δ h))
    (hV : ∀ d d', adj d d' → |V d - V d'| ≤ (guard n Δ : ℚ))
    (hW : ∀ d d', adj d d' → |W d - W d'| ≤ (guard n Δ : ℚ))
    (U : ProbabilityMeasure (Fin n → Bool))
    (P : {d : D // computedCertified n Δ h lowerV lowerW d} →
      ProbabilityMeasure (Fin n → Bool))
    (R s εp ε : ℝ) (hR : 1 ≤ R) (hs : 0 ≤ s) (hεp : 0 ≤ εp)
    (hdom : ∀ d, ∀ A : Set (Fin n → Bool), MeasurableSet A →
      (P d : Measure (Fin n → Bool)).real A ≤ R * (U : Measure (Fin n → Bool)).real A)
    (hpriv : ∀ d d', adj d.val d'.val → ∀ A : Set (Fin n → Bool), MeasurableSet A →
      (P d : Measure (Fin n → Bool)).real A ≤
        Real.exp εp * (P d' : Measure (Fin n → Bool)).real A)
    (hb : 0 < εp + s) (hb1 : εp + s ≤ 1) (hq0 : 2 / (εp + s) ≤ (q0 : ℝ))
    (hweight : cutoff ≤ n → repairWeight n q0 ≤ 1 / 2) (hε : 2 * (εp + s) ≤ ε)
    (simulator : D → PMF (CanonicalLabel n))
    (hTV : ∀ d, SBM1694FiniteWalk.totalVariation (simulator d)
      (canonicalExtension n Δ h lowerV lowerW U P R s hΔ hR hs d) ≤ simulationTolerance n) :
    SBM.Gated.PureDP adj (fun d => finalLaw n cutoff q0 (simulator d)) ε := by
  have hext := numerical_extension_private adj n Δ h V W lowerV lowerW hn hΔ
    hcertV hcertW hV hW U P R s εp hR hs hεp hdom hpriv
  have hcanonical : SBM.Gated.PureDP adj
      (canonicalExtension n Δ h lowerV lowerW U P R s hΔ hR hs) (εp + s) :=
    canonicalLaw_private adj n
      (numericalExtension n Δ h lowerV lowerW U P R s hΔ hR hs) (εp + s) hext
  exact finalLaw_private adj n cutoff q0 simulator
    (canonicalExtension n Δ h lowerV lowerW U P R s hΔ hR hs) (εp + s) ε
    hb hb1 hq0 hweight hε hcanonical hTV

end PurePrivacy1694.KS
