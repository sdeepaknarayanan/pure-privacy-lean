import Solutions.PolyEvalLogEstimate
import Solutions.PolyEvalGaussianLog
import Solutions.PolyEvalBallLogExecutable

set_option autoImplicit false

/-! The complete elementary evaluation of the paper's A.28 log formula. -/

namespace PurePrivacy1694.PolyEval

open PolyComputable PolyRational MeasureTheory Metric

/-- Assemble the log estimate with the computed unit-ball and Gaussian factors. -/
def paperLogEstimate (k n m : ℕ) (σ C Vhat : ℚ) : ℚ :=
  logHLEstimate k (Vhat, logBallEvenRat k m, C, gaussianLogCenter k n σ)

/-- The exact `hL` inequality for a good volume estimate in even lift dimension. -/
theorem paperLogEstimate_hL {T : Type*} (k n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (σ C : ℚ) (hσ : 0 < σ) (Vhat : T → ℚ) {Vol Cσ ζ : ℝ}
    (hCσ : Real.log Cσ = (n : ℝ) / 2 * Real.log ((n : ℝ) / (2 * Real.pi * (σ : ℝ) ^ 2)))
    (hVol : 0 < Vol) (hζ : ζ ≤ 1) (hk : 1 / (2 : ℝ) ^ k ≤ ζ / 32) :
    ∀ τ, |(Vhat τ : ℝ) - Vol| ≤ ζ / 32 * Vol →
      |(paperLogEstimate k n m σ C (Vhat τ) : ℝ) -
        (Real.log (Vhat τ : ℝ) - Real.log (volume (closedBall (0 : Cited.E (2 * m)) 1)).toReal +
          (C : ℝ) + Real.log Cσ)| ≤ ζ / 8 := by
  have h0 : 0 ≤ ζ / 32 := le_trans (by positivity) hk
  have hb := (logBallEvenRat_error k m hm).trans hk
  have hs := (gaussianLogCenter_error k n hn σ hσ).trans hk
  rw [← hCσ] at hs
  exact logHLEstimate_hL k Vhat _ C _ hVol hζ hk hb (by simpa using h0) hs

private abbrev inputCodec :=
  Codec.bits.prod (Codec.bits.prod ((Codec.list Codec.bool).prod
    (citedCodec.prod (citedCodec.prod citedCodec))))

/-- End-to-end polynomial bit cost of the elementary part of a good log estimate.
The lift half-dimension, Gaussian dimension and accuracy take unary words. -/
theorem poly_paperLogEstimate :
    PolyComputable inputCodec citedCodec
      (fun p => paperLogEstimate p.1.length p.2.1.length p.2.2.1.length
        p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  obtain ⟨B, hB, eB⟩ := poly_logBallEvenRat
  obtain ⟨G, hG, eG⟩ := poly_gaussianLogCenter
  obtain ⟨L, hL, eL⟩ := poly_logHLEstimate
  let tail₂ := fun w => bitSnd (bitSnd w)
  let tail₃ := fun w => bitSnd (tail₂ w)
  let tail₄ := fun w => bitSnd (tail₃ w)
  have ht₂ : PolyBit tail₂ := PolyBit.comp PolyBit.snd PolyBit.snd
  have ht₃ : PolyBit tail₃ := PolyBit.comp PolyBit.snd ht₂
  have ht₄ : PolyBit tail₄ := PolyBit.comp PolyBit.snd ht₃
  let ball := fun w => B (bitPair (bitFst w) (bitFst (tail₂ w)))
  have hb : PolyBit ball :=
    PolyBit.comp hB (PolyBit.pair PolyBit.fst (PolyBit.comp PolyBit.fst ht₂))
  let gauss := fun w => G (bitPair (bitFst w) (bitPair (bitFst (bitSnd w)) (bitFst (tail₃ w))))
  have hg : PolyBit gauss := PolyBit.comp hG (PolyBit.pair PolyBit.fst
    (PolyBit.pair (PolyBit.comp PolyBit.fst PolyBit.snd) (PolyBit.comp PolyBit.fst ht₃)))
  refine ⟨fun w => L (bitPair (bitFst w) (bitPair (bitSnd (tail₄ w))
      (bitPair (ball w) (bitPair (bitFst (tail₄ w)) (gauss w))))),
    PolyBit.comp hL (PolyBit.pair PolyBit.fst (PolyBit.pair (PolyBit.comp PolyBit.snd ht₄)
      (PolyBit.pair hb (PolyBit.pair (PolyBit.comp PolyBit.fst ht₄) hg)))), ?_⟩
  rintro ⟨k, n, m, σ, C, V⟩
  simp only [inputCodec, Codec.prod_encode, Codec.bits_encode, ball, gauss, tail₂, tail₃,
    tail₄, bitFst_bitPair, bitSnd_bitPair]
  have heB := eB (k, m)
  have heG := eG (k, n, σ)
  simp only [Codec.prod_encode, Codec.bits_encode] at heB heG
  rw [heB, heG]
  exact eL (k, V, logBallEvenRat k.length m.length, C, gaussianLogCenter k.length n.length σ)

end PurePrivacy1694.PolyEval
