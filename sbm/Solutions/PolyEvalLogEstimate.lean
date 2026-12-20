import Solutions.PolyEvalLogContract
import Solutions.PolyEvalLogCost

set_option autoImplicit false

/-! Uniform cost for evaluating the log of the rational volume estimate in a good run. -/

namespace PurePrivacy1694.PolyEval

open PolyComputable PolyRational

/-- Evaluate the rational volume logarithm and assemble the public log offsets. -/
def logHLEstimate (k : ℕ) (x : ℚ × ℚ × ℚ × ℚ) : ℚ :=
  logEstimateOfCenters ((logBounds k x.1).1, x.2)

private abbrev inputCodec :=
  Codec.bits.prod (citedCodec.prod (citedCodec.prod (citedCodec.prod citedCodec)))

theorem poly_logHLEstimate : PolyComputable inputCodec citedCodec
    (fun p => logHLEstimate p.1.length p.2) := by
  have w : PolyComputable inputCodec Codec.bits Prod.fst := fst
  have x : PolyComputable inputCodec citedCodec (fun p => p.2.1) := fst.comp snd
  have rest : PolyComputable inputCodec
      (citedCodec.prod (citedCodec.prod citedCodec)) (fun p => p.2.2) := snd.comp snd
  have v := fst.comp (poly_logBounds.comp (w.pair x))
  exact poly_logEstimateOfCenters.comp (v.pair rest)

theorem logHLEstimate_hL {T : Type*} (k : ℕ) (Vhat : T → ℚ)
    (b c s : ℚ) {Vol volBall C Cσ ζ : ℝ} (hVol : 0 < Vol) (hζ1 : ζ ≤ 1)
    (hk : 1 / (2 : ℝ) ^ k ≤ ζ / 32)
    (hb : |(b : ℝ) - Real.log volBall| ≤ ζ / 32)
    (hc : |(c : ℝ) - C| ≤ ζ / 32) (hs : |(s : ℝ) - Real.log Cσ| ≤ ζ / 32) :
    ∀ τ, |(Vhat τ : ℝ) - Vol| ≤ ζ / 32 * Vol →
      |(logHLEstimate k (Vhat τ, b, c, s) : ℝ) -
        (Real.log (Vhat τ : ℝ) - Real.log volBall + C + Real.log Cσ)| ≤ ζ / 8 := by
  refine logEstimateOfCenters_hL (fun τ => (Vhat τ : ℝ))
    (fun τ => (logBounds k (Vhat τ)).1) b c s hVol hζ1 ?_ hb hc hs
  intro τ hτ
  exact (logBounds_lower_error k (by exact_mod_cast hτ : 0 < Vhat τ)).trans hk

end PurePrivacy1694.PolyEval
