import Solutions.KSA28LiftGeometry
import Solutions.KSSketchRational
import Solutions.PolyEvalRootPower

set_option autoImplicit false

/-! Rescale the normalized [LV06] estimate to the volume in Lemma A.28. -/

namespace PurePrivacy1694.KST81.A28

open KSA37 KSField KSLogInt MeasureTheory Metric PolyComputable

variable {d γ ε : ℝ} (pub : A37Public d γ ε)

def cacheVolumeScale (B n : ℕ) : ℚ :=
  (liftScale pub) ^ (KSParams.sketchDim pub.prm.CT n + liftDim pub B n)

theorem cacheVolumeScale_pos (B n : ℕ) : 0 < cacheVolumeScale pub B n :=
  pow_pos (liftScale_pos pub) _

theorem pc_cacheVolumeScale (B : ℕ) :
    PolyComputable unaryCodec ratCodec (cacheVolumeScale pub B) := by
  have hdim : PolyComputable unaryCodec unaryCodec
      (fun n => KSParams.sketchDim pub.prm.CT n + liftDim pub B n) :=
    pc_unaryAdd.comp ((pc_sketchDim pub.prm.CT).pair (pc_liftDim pub B))
  have hpow : PolyComputable (unaryCodec.prod ratCodec) ratCodec (fun p => p.2 ^ p.1) := by
    refine PolyEvalRoot.poly_ratPowUnary.encode_congr
      (fun p => (unary p.1, p.2)) (fun _ => rfl) ?_
    intro p
    simp [unary, PolyRational.citedCodec]
  exact hpow.comp (hdim.pair (const (liftScale pub)))

/-- The lift in the product Euclidean space used by the integral identity. -/
abbrev unnormalizedLift {m n : ℕ} (B : ℕ) (D : ComponentData m n) (y : Cited.E n) :=
  lift (V := Cited.E (liftDim pub B n)) (closedBall D.c D.ρ)
    (gY pub.prm.β pub.prm.σ n (liftConstant pub B n) D.F D.u y) (liftDim pub B n)

theorem volume_normalizedLift_rescale {m n B : ℕ} {D : ComponentData m n}
    (hD : D.Valid (pub.prm.β : ℝ) (pub.prm.σ : ℝ) (pub.prm.R : ℝ))
    (zbar : Fin m → ℚ) (y : Cited.E n) :
    (liftScale pub : ℝ) ^ (m + liftDim pub B n) * (volume (normalizedLift pub B D zbar y)).toReal =
      (volume (unnormalizedLift pub B D y)).toReal := by
  have hs : (0 : ℝ) < liftScale pub := by exact_mod_cast liftScale_pos pub
  have hg : ContinuousOn (gY pub.prm.β pub.prm.σ n (liftConstant pub B n) D.F D.u y)
      (closedBall D.c D.ρ) :=
    gY_continuousOn hD.contF (hD.contDiff.continuousOn.mono hD.ball_sub) y
  have hmeas : MeasurableSet (unnormalizedLift pub B D y) :=
    (lift_isClosed isClosed_closedBall hg).measurableSet
  rw [normalizedLift, volume_normBody _ _ hs, volume_liftFin _ _ hmeas,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), one_mul]

theorem unnormalizedLift_volume_pos {m n B : ℕ} {D : ComponentData m n}
    (hD : D.Valid (pub.prm.β : ℝ) (pub.prm.σ : ℝ) (pub.prm.R : ℝ))
    (hF : ∀ z ∈ closedBall D.c D.ρ, |D.F z| ≤ (a28ScoreBound pub B n : ℝ))
    (y : Cited.E n) (hy : ‖y‖ ≤ (pub.prm.R : ℝ) + 1) :
    0 < (volume (unnormalizedLift pub B D y)).toReal := by
  have hj : (0 : ℝ) < liftDim pub B n := by exact_mod_cast liftDim_pos pub B n
  obtain ⟨hin, hout⟩ := lift_sandwich (V := Cited.E (liftDim pub B n)) hj
    (gY_bounds pub hD hF y hy) (liftDim_bounds pub B n).1
  change 0 < (@volume (Cited.E m × Cited.E (liftDim pub B n)) _
    (unnormalizedLift pub B D y)).toReal
  rw [Measure.volume_eq_prod]
  refine ENNReal.toReal_pos ?_ ?_
  · refine (lt_of_lt_of_le ?_ (measure_mono hin)).ne'
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos (measure_closedBall_pos _ _ hD.ρ_pos).ne'
      (measure_closedBall_pos _ _ (by norm_num)).ne'
  · refine ne_top_of_le_ne_top ?_ (measure_mono hout)
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne

end PurePrivacy1694.KST81.A28
