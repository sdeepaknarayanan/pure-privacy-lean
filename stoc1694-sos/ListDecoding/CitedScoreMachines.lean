module

public import ListDecoding.ScoreDrawWidth

/-!
# Instantiating the two frozen HKMN contracts on the public sampler inputs
-/

@[expose] public section

namespace ListDecoding

theorem exists_citedScoreMachines
    (hsample : Cited.HKMNConvexBodySampling) (hcount : Cited.HKMNConvexBodyCounting) :
    ∃ (Cs cs ks Cc cc kc : ℕ) (S : Type) (_ : Finite S) (M : Turing.MultiTapePTM ks Bool S Unit)
      (C : Type) (_ : Finite C) (N : Turing.MultiTapePTM kc Bool C Unit),
      0 < Cs ∧ 0 < cs ∧ 0 < Cc ∧ 0 < cc ∧
      ∀ p : ScoreSamplerParameters, 0 < p.dimension → 0 < p.epsilon → p.epsilon ≤ 1 →
        1 ≤ p.radius → 0 < p.tolerance →
        ScoreSamplingCorrect M p Cs cs ∧ ScoreCountingCorrect N p Cc cc := by
  obtain ⟨Cs, cs, ks, S, hS, M, hCs, hcs, hM⟩ := hsample
  obtain ⟨Cc, cc, kc, C, hC, N, hCc, hcc, hN⟩ := hcount
  refine ⟨Cs, cs, ks, Cc, cc, kc, S, hS, M, C, hC, N, hCs, hcs, hCc, hcc, ?_⟩
  intro p hd hε hε₁ hρ hη
  obtain ⟨hp, hζ, hζ₁, hβ, hβ₁, hm⟩ := scoreSampler_inputs_valid p hd hε hε₁ hρ hη
  constructor
  · unfold ScoreSamplingCorrect
    rw [sampleClock_eq Cs cs p.grid hp]
    exact (hM p.grid hp).2
  · unfold ScoreCountingCorrect
    dsimp only
    intro K₁ K₂ O hbody horacle
    exact (hN p.grid (p.zeta / 2) (p.failureBudget / (2 * p.maxCalls)) hp hζ hζ₁ hβ hβ₁ hm).2
      K₁ K₂ O hbody horacle

end ListDecoding
