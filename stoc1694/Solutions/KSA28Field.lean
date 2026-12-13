import Solutions.KSA28Amplification
import Solutions.KSA28Instance
import Solutions.KSA28LogBound
import Solutions.KSA28TapeSize
import Solutions.KSA28VolumeRescale

set_option autoImplicit false

/-! The guarded, tape-computable A.28 field and its amplified probability guarantee. -/

namespace PurePrivacy1694.KST81.A28

open KSA37 KSField KSLogInt MeasureTheory Metric PolyComputable Polynomial

variable {d γ ε : ℝ} (pub : A37Public d γ ε)

private def cacheWidth (V : RandAlg) (U : Polynomial ℕ) (n : ℕ) : ℕ :=
  V.bits.eval (U.eval n)

private theorem pc_cacheWidth (V : RandAlg) (U : Polynomial ℕ) :
    PolyComputable unaryCodec unaryCodec (cacheWidth V U) :=
  ⟨_, PolyBit.unaryPoly (V.bits.comp U), fun n => by simp [cacheWidth, eval_comp]⟩

private def cacheAmplified (B k : ℕ) (V : RandAlg) (U : Polynomial ℕ)
    (n : ℕ) (name tape : List Bool) : ℚ :=
  amplifiedEstimate V (pub.prm.σ : ℚ) (fun _ => k) (liftHalf pub B) (a28Reps pub)
    (cacheWidth V U) (cacheVolumeScale pub B) (liftConstant pub B)
    (fun n => -a28Wout pub B n) (a28Wout pub B) n (cacheVolumeQuery pub B name) tape

private def cacheEstimate (B k : ℕ) (V : RandAlg) (U : Polynomial ℕ)
    (n : ℕ) (name tape : List Bool) : ℚ :=
  bif cacheKeyOK pub name then cacheAmplified pub B k V U n name tape else 0

private abbrev fieldCodec := Codec.bits.prod (Codec.bits.prod (Codec.bits.prod Codec.bits))

private def fieldName (s : List Bool × List Bool × List Bool × List Bool) : List Bool :=
  bitPair s.1 (bitPair s.2.1 s.2.2.1)

private theorem pc_fieldName : PolyComputable fieldCodec Codec.bits fieldName :=
  (pc_runEncode (Codec.bits.prod (Codec.bits.prod Codec.bits))).comp
    (fst.pair ((fst.comp snd).pair (fst.comp (snd.comp snd))))

set_option maxHeartbeats 1000000 in
private theorem pc_cacheEstimate (B k : ℕ) (V : RandAlg) (U : Polynomial ℕ) :
    PolyComputable fieldCodec ratCodec
      (fun s => cacheEstimate pub B k V U (cacheOrder (fieldName s)) (fieldName s) s.2.2.2) := by
  have hn : PolyComputable fieldCodec unaryCodec (fun s => cacheOrder (fieldName s)) :=
    pc_cacheOrder.comp pc_fieldName
  have hq : PolyComputable fieldCodec Codec.bits (fun s => cacheVolumeQuery pub B (fieldName s)) :=
    (pc_cacheVolumeQuery pub B).comp pc_fieldName
  have ht : PolyComputable fieldCodec Codec.bits (fun s => s.2.2.2) := snd.comp (snd.comp snd)
  have h := pc_amplifiedEstimate V (pub.prm.σ : ℚ) (fun _ => k) (liftHalf pub B) (a28Reps pub)
    (cacheWidth V U) (cacheVolumeScale pub B) (liftConstant pub B)
    (fun n => -a28Wout pub B n) (a28Wout pub B) (const k) (pc_liftHalf pub B)
    (pc_a28Reps pub) (pc_cacheWidth V U) (pc_cacheVolumeScale pub B) (pc_liftConstant pub B)
    (pc_runNeg.comp (pc_a28Wout pub B)) (pc_a28Wout pub B)
  obtain ⟨order, hOrder, eOrder⟩ := hn
  obtain ⟨query, hQuery, eQuery⟩ := hq
  obtain ⟨tape, hTape, eTape⟩ := ht
  obtain ⟨run, hRun, eRun⟩ := h
  have hrun : PolyComputable fieldCodec ratCodec
      (fun s => cacheAmplified pub B k V U (cacheOrder (fieldName s)) (fieldName s) s.2.2.2) := by
    refine ⟨fun w => run (bitPair (order w) (bitPair (query w) (tape w))),
      PolyBit.comp hRun (PolyBit.pair hOrder (PolyBit.pair hQuery hTape)), ?_⟩
    intro s
    dsimp only
    rw [eOrder, eQuery, eTape]
    simpa only [Codec.prod_encode, Codec.bits_encode, cacheAmplified] using
      eRun (cacheOrder (fieldName s), cacheVolumeQuery pub B (fieldName s), s.2.2.2)
  unfold cacheEstimate
  exact PolyComputable.cond ((pc_cacheKeyOK pub).comp pc_fieldName) hrun (const 0)

noncomputable def cacheOutputs (B k : ℕ) (V : RandAlg) (U : Polynomial ℕ) :
    A28Outputs pub where
  mT := a28TapeSize pub V U
  fieldQ n G T g t := cacheEstimate pub B k V U n (cacheName pub G T g) (List.ofFn t)
  Cσ := a28Cσ pub
  Wout n := (a28Wout pub B n : ℝ)

theorem cacheOutputs_computable (B k : ℕ) (V : RandAlg) (U : Polynomial ℕ) :
    (cacheOutputs pub B k V U).Computable := by
  constructor
  · obtain ⟨f, hf, ef⟩ := pc_a28TapeSize pub V U
    exact ⟨f, hf, ef⟩
  · obtain ⟨f, hf, ef⟩ := pc_cacheEstimate pub B k V U
    refine ⟨f, hf, fun n G T g t => ?_⟩
    have e := ef (KSMain.encodeGraph G, encSketch T, encZVec g, List.ofFn t)
    change f (bitPair (KSMain.encodeGraph G) (bitPair (encSketch T) (bitPair (encZVec g) (List.ofFn t)))) =
      Cited.encRat (cacheEstimate pub B k V U (cacheOrder (cacheName pub G T g))
        (cacheName pub G T g) (List.ofFn t)) at e
    rw [cacheOrder_name] at e
    exact e

theorem cacheOutputs_bound (B k : ℕ) (V : RandAlg) (U : Polynomial ℕ)
    (n : ℕ) (G : KSMain.Graph n) (T : SignSketch pub.prm.CT n) (g : Fin n → ℤ)
    (t : Fin ((cacheOutputs pub B k V U).mT n) → Bool) :
    |((cacheOutputs pub B k V U).fieldQ n G T g t : ℝ)| ≤
      (cacheOutputs pub B k V U).Wout n := by
  have hW := a28Wout_nonneg pub B n
  have h : |cacheEstimate pub B k V U n (cacheName pub G T g) (List.ofFn t)| ≤ a28Wout pub B n := by
    cases e : cacheKeyOK pub (cacheName pub G T g)
    · simp [cacheEstimate, e, hW]
    · have hclamp := amplifiedEstimate_ofFn_bounds V (pub.prm.σ : ℚ) (fun _ => k)
        (liftHalf pub B) (a28Reps pub) (cacheWidth V U) (cacheVolumeScale pub B)
        (liftConstant pub B) (fun n => -a28Wout pub B n) (a28Wout pub B)
        n (cacheVolumeQuery pub B (cacheName pub G T g)) t (by linarith)
      rw [cacheEstimate, e, cond_true, abs_le]
      exact hclamp
  change |(cacheEstimate pub B k V U n (cacheName pub G T g) (List.ofFn t) : ℝ)| ≤
    (a28Wout pub B n : ℝ)
  exact_mod_cast h

private theorem cacheEventProb_mono {Y : Type*} (P : PMF Y) {E F : Set Y} (h : E ⊆ F) :
    KSMain.eventProb P E ≤ KSMain.eventProb P F := by
  have h1 : P.toOuterMeasure Set.univ = 1 :=
    (P.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)
  have hF : P.toOuterMeasure F ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono (Set.subset_univ F)).trans_eq h1)
  exact ENNReal.toReal_mono hF (measure_mono h)

theorem exists_cachePrecision : ∃ k : ℕ, 1 / (2 : ℝ) ^ k ≤ (liftAccuracy pub : ℝ) / 32 := by
  have hζ : (0 : ℝ) < liftAccuracy pub := by exact_mod_cast liftAccuracy_pos pub
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
    (show 0 < (liftAccuracy pub : ℝ) / 32 by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
  exact ⟨k, by simpa [div_pow] using hk.le⟩

set_option maxHeartbeats 800000 in
theorem cache_amplification
    (B k : ℕ) (V : RandAlg) (U : Polynomial ℕ)
    (hk : 1 / (2 : ℝ) ^ k ≤ (liftAccuracy pub : ℝ) / 32)
    (a24 : A24Outputs) {n : ℕ} (hn : pub.prm.n0 ≤ n)
    (G : KSMain.Graph n)
    (hG : CertifiedGraph pub.prm (pub.certificate n G) (a24.Xbar n G)
      (a24.lowerV n G) (a24.lowerW n G))
    (T : SignSketch pub.prm.CT n) (hT : KSMain.RankTwoRIP (pub.prm.r : ℝ) T)
    (hB : ∀ i j, |pub.certificate n G i j| ≤ (B : ℝ))
    (g : Fin n → ℤ) (hy : ‖ratPoint (gridPointQ pub g)‖ ≤ (pub.prm.R : ℝ) + 1)
    (hU : (cacheVolumeQuery pub B (cacheName pub G T g)).length ≤ U.eval n)
    (hLV :
      let q := cacheVolumeQuery pub B (cacheName pub G T g)
      let D := componentOf pub.prm (pub.certificate n) (a24.Xbar n) G T
      let zbar := centerRat pub T (KSLocal.rationalAnchor (a24.Xbar n G) pub.prm.r)
      let v := (volume (normalizedLift pub B D zbar (ratPoint (gridPointQ pub g)))).toReal
      1 - (1 / 32 : ℝ) ≤ Cited.probOf (V.law q)
        {out | ∃ a : ℚ, out = Cited.encRat a ∧
          (1 - 1 / (volumeAccuracy pub : ℝ)) * v ≤ a ∧
          (a : ℝ) ≤ (1 + 1 / (volumeAccuracy pub : ℝ)) * v}) :
    let o := cacheOutputs pub B k V U
    let I := rawInputs pub a24 o n
    1 - cacheFailure I ≤ KSMain.eventProb (PMF.uniformOfFintype (Fin (o.mT n) → Bool))
      {t | |I.field G T g t -
        logJOf pub.prm.β pub.prm.σ (o.Cσ n)
          (componentOf pub.prm (pub.certificate n) (a24.Xbar n)) G T (I.gridPoint g)| ≤
          (pub.prm.ξ : ℝ) / 32} := by
  let o := cacheOutputs pub B k V U
  let I := rawInputs pub a24 o n
  let y := ratPoint (gridPointQ pub g)
  let D := componentOf pub.prm (pub.certificate n) (a24.Xbar n) G T
  let q := cacheVolumeQuery pub B (cacheName pub G T g)
  let vol := (volume (unnormalizedLift pub B D y)).toReal
  let ζ : ℝ := liftAccuracy pub
  let ϑ := cacheFailure I
  let W : ℝ := a28Wout pub B n
  let Vhat (τ : Fin (cacheWidth V U n) → Bool) :=
    volumeTapeEstimate V (cacheVolumeScale pub B n) q (List.ofFn τ)
  let L (τ : Fin (cacheWidth V U n) → Bool) :=
    (PolyEval.paperLogEstimate k n (liftHalf pub B n) (pub.prm.σ : ℚ)
      (liftConstant pub B n) (Vhat τ) : ℝ)
  have hn0 : 0 < n := by have h := pub.prm.four_le_n0; omega
  have ey : y = I.gridPoint g := ratPoint_gridPointQ pub a24 o g
  have hy' : ‖I.gridPoint g‖ ≤ (pub.prm.R : ℝ) + 1 := by rw [← ey]; exact hy
  have hgKey : g ∈ keyBoxAt pub n := mem_keyBoxAt pub hn0 g hy'
  have hkey := (cacheKeyOK_name pub G T g).2 hgKey
  have hD : D.Valid pub.prm.β pub.prm.σ pub.prm.R :=
    componentOf_valid pub.prm hn (pub.certificate n) (a24.Xbar n) hG hT
  have hz : ∀ z ∈ closedBall D.c D.ρ, ‖z‖ ≤ (n : ℝ) + 1 :=
    fun z hz => (A27.componentOf_anchor_alignment pub.prm hn (pub.certificate n) (a24.Xbar n) hG hT hz).2.2
  have hF : ∀ z ∈ closedBall D.c D.ρ, |D.F z| ≤ (a28ScoreBound pub B n : ℝ) :=
    fun z hz' => abs_componentOf_F_le pub B hn0 (a24.Xbar n) G T hB z (hz z hz')
  have hvol : 0 < vol := unnormalizedLift_volume_pos pub hD hF y hy
  let zbar := centerRat pub T (KSLocal.rationalAnchor (a24.Xbar n G) pub.prm.r)
  have hscale : (cacheVolumeScale pub B n : ℝ) * (volume (normalizedLift pub B D zbar y)).toReal =
      vol := by
    rw [cacheVolumeScale, Rat.cast_pow]
    exact volume_normalizedLift_rescale pub hD zbar y
  have hprefix : V.bits.eval q.length ≤ cacheWidth V U n := polyEval_mono V.bits hU
  have hbad := volumeTape_failure V q hprefix (cacheVolumeScale_pos pub B n).le hLV
  rw [hscale] at hbad
  have hrun : KSMain.eventProb (PMF.uniformOfFintype (Fin (cacheWidth V U n) → Bool))
      {τ | ζ / 32 * vol < |(Vhat τ : ℝ) - vol|} ≤ 1 / 8 := by
    have hth := mul_le_mul_of_nonneg_right (volumeAccuracy_error pub) hvol.le
    have hsub : {τ : Fin (cacheWidth V U n) → Bool | ζ / 32 * vol < |(Vhat τ : ℝ) - vol|} ⊆
        {τ | (1 / (volumeAccuracy pub : ℝ)) * vol < |(Vhat τ : ℝ) - vol|} :=
      fun τ hτ => lt_of_le_of_lt hth hτ
    exact (cacheEventProb_mono _ hsub).trans (hbad.trans (by norm_num))
  have hζ : 0 ≤ ζ := by
    change (0 : ℝ) ≤ liftAccuracy pub
    exact_mod_cast (liftAccuracy_pos pub).le
  have hϑ : 0 < ϑ := by
    apply inv_pos.mp
    change 0 < (cacheFailure (rawInputs pub a24 o n))⁻¹
    rw [cacheFailure_inv_eq_a28RepDenominator]
    exact_mod_cast a28RepDenominator_pos pub n
  have hσ : (0 : ℚ) < (pub.prm.σ : ℚ) := by
    exact_mod_cast (zero_lt_one.trans_le pub.prm.one_le_σ)
  have hL := PolyEval.paperLogEstimate_hL k n (liftHalf pub B n) hn0 (liftHalf_pos pub B n)
    (pub.prm.σ : ℚ) (liftConstant pub B n) hσ Vhat (a28Cσ_log pub n) hvol
    (liftAccuracy_le_one pub) hk
  have hBnd := abs_logJOf_le_a28Wout pub B hn0 (a24.Xbar n) G T hB hD hz y hy
  have hlo : -W ≤ Real.log (a28Cσ pub n * D.J pub.prm.β pub.prm.σ y) := (abs_le.mp hBnd).1
  have hhi : Real.log (a28Cσ pub n * D.J pub.prm.β pub.prm.σ y) ≤ W := (abs_le.mp hBnd).2
  have hamp := logIntegral_median_J y hD.ρ_pos hD.contF
    (hD.contDiff.continuousOn.mono hD.ball_sub) (liftDim_pos pub B n)
    (gY_bounds pub hD hF y hy) (liftDim_bounds pub B n).1 (liftDim_bounds pub B n).2
    hζ (liftAccuracy_le_one pub) hϑ (a28Cσ_pos pub n) hlo hhi (fun τ => (Vhat τ : ℝ)) L hrun hL
  have hreps : a28Reps pub n = logReps ϑ := a28Reps_eq_logReps pub a24 o n
  rw [← hreps] at hamp
  let A : Set (Fin (2 * a28Reps pub n + 1) → Fin (cacheWidth V U n) → Bool) :=
    {τ | |median (fun i => clamp (-W) W (L (τ i))) -
      Real.log (a28Cσ pub n * D.J pub.prm.β pub.prm.σ y)| ≤ ζ}
  change 1 - ϑ ≤ KSMain.eventProb (PMF.uniformOfFintype _) A at hamp
  rw [← blockTapeEquiv_eventProb] at hamp
  change 1 - ϑ ≤ KSMain.eventProb (PMF.uniformOfFintype (Fin (o.mT n) → Bool))
    {t | |I.field G T g t -
      logJOf pub.prm.β pub.prm.σ (o.Cσ n)
        (componentOf pub.prm (pub.certificate n) (a24.Xbar n)) G T (I.gridPoint g)| ≤
        (pub.prm.ξ : ℝ) / 32}
  refine hamp.trans_eq ?_
  congr 1
  ext t
  have et : I.field G T g t =
      (cacheAmplified pub B k V U n (cacheName pub G T g) (List.ofFn t) : ℝ) := by
    change (cacheEstimate pub B k V U n (cacheName pub G T g) (List.ofFn t) : ℝ) = _
    simp only [cacheEstimate, hkey, cond_true]
  have hmed := amplifiedEstimate_ofFn_cast V (pub.prm.σ : ℚ) (fun _ => k) (liftHalf pub B)
    (a28Reps pub) (cacheWidth V U) (cacheVolumeScale pub B) (liftConstant pub B)
    (fun n => -a28Wout pub B n) (a28Wout pub B) n q t
  have eζ : ζ = (pub.prm.ξ : ℝ) / 32 := by simp [ζ, liftAccuracy]
  change (|(median (fun i => clamp (-W) W
      (L (blockTapeEquiv (2 * a28Reps pub n + 1) (cacheWidth V U n) t i)))) -
        Real.log (a28Cσ pub n * D.J pub.prm.β pub.prm.σ y)| ≤ ζ) ↔
    (|I.field G T g t - Real.log (a28Cσ pub n * D.J pub.prm.β pub.prm.σ (I.gridPoint g))| ≤
      (pub.prm.ξ : ℝ) / 32)
  rw [← ey, et]
  unfold cacheAmplified
  rw [hmed]
  simp only [Rat.cast_neg, W, L, Vhat, eζ]

end PurePrivacy1694.KST81.A28
