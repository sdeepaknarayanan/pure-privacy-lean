import Solutions.PolyRationalEncoding
import Solutions.KSLogIntegral

set_option autoImplicit false

/-! Rational assembly of the logarithmic estimate in the `hL` hypotheses. -/

namespace PurePrivacy1694.PolyEval

open PolyComputable PolyRational

/-- Assemble the three logarithmic interval centers and the additive offset. The
nested pairs hold the volume logarithm, ball-volume logarithm, offset and
normalizer logarithm, respectively. -/
def logEstimateOfCenters (x : ℚ × ℚ × ℚ × ℚ) : ℚ :=
  x.1 - x.2.1 + x.2.2.1 + x.2.2.2

private abbrev centersCodec :=
  citedCodec.prod (citedCodec.prod (citedCodec.prod citedCodec))

/-- The arithmetic assembly preserves polynomial bit cost of the four input approximations. -/
theorem poly_logEstimateOfCenters :
    PolyComputable centersCodec citedCodec logEstimateOfCenters := by
  have hV : PolyComputable centersCodec citedCodec Prod.fst := fst
  have hb : PolyComputable centersCodec citedCodec (fun x => x.2.1) := fst.comp snd
  have hC : PolyComputable centersCodec citedCodec (fun x => x.2.2.1) := fst.comp (snd.comp snd)
  have hs : PolyComputable centersCodec citedCodec (fun x => x.2.2.2) := snd.comp (snd.comp snd)
  have hd := poly_rat_sub.comp (hV.pair hb)
  have h := poly_rat_add.comp (hd.pair hC)
  exact poly_rat_add.comp (h.pair hs)

/-- On a good volume run, the relative tolerance in `hL` places the estimate
in the positive domain of the logarithm. -/
theorem logEstimate_volume_pos {Vol Vhat ζ : ℝ} (hVol : 0 < Vol) (hζ1 : ζ ≤ 1)
    (hV : |Vhat - Vol| ≤ ζ / 32 * Vol) : 0 < Vhat := by
  have h := (abs_le.mp hV).1
  have hu : ζ / 32 * Vol ≤ 1 / 32 * Vol :=
    mul_le_mul_of_nonneg_right (by linarith) hVol.le
  linarith

/-- The error budget of the `hL` hypothesis for a single estimate. -/
theorem logEstimateOfCenters_error (x : ℚ × ℚ × ℚ × ℚ) {Vhat volBall C Cσ ζ : ℝ}
    (hV : |(x.1 : ℝ) - Real.log Vhat| ≤ ζ / 32)
    (hb : |(x.2.1 : ℝ) - Real.log volBall| ≤ ζ / 32)
    (hC : |(x.2.2.1 : ℝ) - C| ≤ ζ / 32)
    (hs : |(x.2.2.2 : ℝ) - Real.log Cσ| ≤ ζ / 32) :
    |(logEstimateOfCenters x : ℝ) - (Real.log Vhat - Real.log volBall + C + Real.log Cσ)| ≤
      ζ / 8 := by
  rw [abs_le] at *
  simp only [logEstimateOfCenters, Rat.cast_add, Rat.cast_sub]
  exact ⟨by linarith [hV.1, hb.2, hC.1, hs.1], by linarith [hV.2, hb.1, hC.2, hs.2]⟩

/-- The estimator supplies the `hL` hypothesis, indexed by the tape of the volume run. -/
theorem logEstimateOfCenters_hL {T : Type*} (Vhat : T → ℝ) (v : T → ℚ)
    (b c s : ℚ) {Vol volBall C Cσ ζ : ℝ} (hVol : 0 < Vol) (hζ1 : ζ ≤ 1)
    (hV : ∀ τ, 0 < Vhat τ → |(v τ : ℝ) - Real.log (Vhat τ)| ≤ ζ / 32)
    (hb : |(b : ℝ) - Real.log volBall| ≤ ζ / 32)
    (hC : |(c : ℝ) - C| ≤ ζ / 32) (hs : |(s : ℝ) - Real.log Cσ| ≤ ζ / 32) :
    ∀ τ, |Vhat τ - Vol| ≤ ζ / 32 * Vol →
      |(logEstimateOfCenters (v τ, b, c, s) : ℝ) -
        (Real.log (Vhat τ) - Real.log volBall + C + Real.log Cσ)| ≤ ζ / 8 := by
  intro τ hτ
  exact logEstimateOfCenters_error _ (hV τ (logEstimate_volume_pos hVol hζ1 hτ)) hb hC hs

end PurePrivacy1694.PolyEval
