import Solutions.SBMPartialTapeCost
import Solutions.SBMPartialRecoveryLaw
import Solutions.SBMPartialRIP

set_option autoImplicit false

namespace PurePrivacy1694.SBMPartial

open KSMain KST81

/-- The last law and bit-time composition for Theorem 7.1, once the three
A.18 evaluators have been implemented. -/
theorem privatePartialRecovery_of_numerics
    (hRIP : Cited.RandomSignRIP) (hP : Cited.WeightedPoincare) (hGroth : Cited.RealGrothendieck)
    (hNum : ∀ (C₀ : ℕ) (ε₀ : ℚ), 0 < C₀ → 0 < ε₀ → ∃ N : Numerics C₀ ε₀, N.Computable) :
    PrivatePartialRecovery := by
  obtain ⟨C₀, hC, hRip⟩ := rank_four_rip hRIP
  have hC' : 0 < C₀ := hC
  apply privatePartialRecovery_of_tape (C := a22Constant C₀) (a22Constant_pos C₀)
  intro ε hε
  obtain ⟨ε₀, _, _, hεlo, hεhi⟩ := exists_working_privacy hε
  have hε₀ : 0 < ε₀ := by
    exact_mod_cast (show (0 : ℝ) < ε₀ by linarith only [hε, hεlo])
  obtain ⟨N, hN⟩ := hNum C₀ ε₀ hC' hε₀
  refine ⟨N.implementation, N.implementation_computable hC' hε₀ hN, ?_⟩
  intro α hα hαhalf m hm n hn
  let edges (G : Graph n) := Scalar.releaseLaw n ε₀ 1 (Numerics.scalarCenterEdges G)
  let scores (G : Graph n) := Scalar.releaseLaw n ε₀ 2 (N.scalarCenterScore G)
  let sketch (G : Graph n) (ξ : SketchSignMap n C₀) :=
    sketchLaw ε₀ (N.lower G ξ) (Numerics.start n C₀)
  let dec (ξ : SketchSignMap n C₀) (v : SketchVertex n C₀) := N.decoder ξ (meshPointQ v)
  have hEq (G : Graph n) :
      N.implementation.labelLaw m G =
        recoveryLaw C₀ m ε₀ edges scores Scalar.numericValue Scalar.numericValue sketch dec G :=
    N.labelLaw_implementation m G
  simp only [hEq]
  obtain ⟨⟨heDP, heTail⟩, ⟨hsDP, hsTail⟩⟩ := N.scalar_laws (n := n) hn hε₀
  constructor
  · apply recoveryLaw_private C₀ m hε hεlo hεhi (sketchOmega_nonneg hε₀) (sketchOmega_le ε₀)
    · exact heDP
    · exact hsDP
    · intro ξ
      exact (N.sketch_laws hn hC' hε₀ hP ξ).1
  · intro d γ hd hγ hγ1 hvalid hsignal hthreshold x
    refine recoveryLaw_utility hGroth hn C₀ hα hαhalf hm hε hεlo hd ⟨hγ, hγ1⟩ hvalid hsignal hthreshold
      edges scores Scalar.numericValue Scalar.numericValue sketch (fun v => sketchPoint v) dec
      heTail hsTail (hRip n (by omega)) ?_ ?_ x
    · intro G ξ
      simpa only [a22ScoreSlack, a22Penalty, sketchScore, sketchPenaltyQ_cast, sketch] using
        (N.sketch_laws hn hC' hε₀ hP ξ).2 G
    · intro ξ v
      exact N.decoder_ok ξ v hn

end PurePrivacy1694.SBMPartial
