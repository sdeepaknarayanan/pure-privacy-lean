module

public import ListDecoding.FiniteScoreUtility
public import ListDecoding.NearBestCertificate
public import ListDecoding.MainInlierScore
public import ListDecoding.FarPoints
public import ListDecoding.FiniteSignRIP
public import ListDecoding.PreciseSampleMass

/-!
# Accuracy of the finite first stage for each successful public sketch
-/

@[expose] public section

open MvPolynomial Matrix MaxCut ListDecoding.Recovery
open scoped ENNReal

namespace ListDecoding

private theorem rawCertificateSystem_zeroSlack {q : ℕ} (p : CertificateProgramParams)
    (Z : Fin q → ℕ → ℕ → ℚ) :
    rawCertificateSystem {p with nu := 0} Z = {rawCertificateSystem p Z with ν := 0} := by
  have hIndex : certificateMomentIndex {p with nu := 0} = certificateMomentIndex p := by
    funext i
    rfl
  simp only [rawCertificateSystem, Rat.cast_zero, hIndex]
  rfl

theorem finiteSketchWithMap_failure_of_RIP {ks kc : ℕ} {S C : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    (solve : SoS.Solver.Input → SoS.Solver.Output) (hsolve : ScoreSolverCorrect solve)
    (c : FiniteConstants) (p : Parameters) (n d T ell : ℕ)
    (hv : p.Valid n d 1) (hMass : 2 ≤ (p.α : ℝ) ^ 2 * (n : ℝ))
    (hC : 1 ≤ c.C_RIP) (hc : 0 < c.c_RIP) (hDegree : 6 ≤ c.degreeMultiplier)
    (hPrecision : 100 ≤ c.precisionMultiplier)
    (hSize : subspaceThreshold c.C_RIP c.c_RIP p d ≤ n)
    (X : QData n d) (μ : Vec d) (hμ : ‖μ‖ ≤ (p.R : ℝ))
    (hMoments : InputMoments p.model (inlierCount p.α n) p.t (fun i => ofRat (X i)) μ) :
    let f := chooseFiniteParameters c p n d T ell
    let b := f.score.levels * f.offsetWidth + f.countCalls * f.countWidth + f.scoreDrawWidth + f.sampleWidth
    ∀ (Z : Fin (f.signsSide ^ 2) → Matrix (Fin d) (Fin d) ℚ),
      RIP (realSketch Z) (4 * finiteRecoveryRank p) (1 / 10) →
      scoreSufficientDrawWidth f.score ≤ f.scoreDrawWidth →
      ScoreSamplingCorrect sample f.score c.samplerConstant c.samplerExponent →
      ScoreCountingCorrect count f.score c.counterConstant c.counterExponent →
      (((MaxCut.coins b).map (fun tape => finiteSketchWithMap sample count solve f d
        (List.ofFn (fun i => List.ofFn (X i))) tape rfl Z)).map
          (finiteRecoverWithMap solve f d rfl Z)).toOuterMeasure
            {u | ¬ FiniteE1FrameGood p μ u} ≤ ENNReal.ofReal ((p.β : ℝ) / 8) := by
  intro f b Z hRIP hwidth hsampling hcounting
  let records := List.ofFn (fun i => List.ofFn (X i))
  let raw := finiteRecoveryClipped f.Rbar d records
  let read := fun (i : Fin n) (j : Fin d) => raw i j
  let Z' := utilitySketchRows Z
  let m := f.score.levels
  have hClip : read = fun i => clipPoint (finiteFarBound p n) (X i) := by
    funext i j
    exact finiteRecoveryClipped_read_ofFn f.Rbar X i j
  have hObs := inputMoments_clip_finiteFarBound p hv.1 hv.2.2.1 hv.2.2.2.1 hμ hMoments
  have hReadMoments : InputMoments p.model (inlierCount p.α n) p.t (fun i => ofRat (read i)) μ := by
    rw [hClip]
    exact hObs
  have hα : (0 : ℝ) < p.α := by exact_mod_cast hv.2.2.2.2.1
  have hα₁ : (p.α : ℝ) ≤ 1 := by exact_mod_cast hv.2.2.2.2.2.1
  have hMass1 : (1 : ℝ) ≤ (p.α : ℝ) * (n : ℝ) := by
    have hpow : (p.α : ℝ) ^ 2 ≤ (p.α : ℝ) := by
      simpa only [pow_one] using pow_le_pow_of_le_one hα.le hα₁ (show 1 ≤ 2 by decide)
    linarith only [hMass, mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg n)]
  have hlevels : (m : ℝ) = (p.α : ℝ) * n := hv.2.2.2.2.2.2.2.2.2.2.2
  have mpos : 0 < m := by exact_mod_cast (show (0 : ℝ) < m by rw [hlevels]; linarith)
  have hRank : 1 ≤ 4 * finiteRecoveryRank p := by
    have hn : 0 < finiteRecoveryRank p := by
      rw [finiteRecoveryRank_eq p (by have := hv.2.2.1; omega) hv.2.2.2.2.1, recoveryRank]
      apply Nat.ceil_pos.mpr
      split <;> positivity
    omega
  have heZ : (fun (l : Fin (f.signsSide ^ 2)) (i j : Fin d) => (Z' l i j : ℝ)) = realSketch Z := by
    funext l i j
    simp [Z', utilitySketchRows, realSketch, i.isLt, j.isLt]
  obtain ⟨I, L, hI, hEmp, hWeights, hSk, hExact⟩ :=
    chooseFiniteInitialScoreCertificate c p n d T ell hv hMass1 read μ hμ hReadMoments Z'
      (by rw [heZ]; exact hRIP) hRank
  let S' := rawCertificateSystem f.certificate Z'
  have hM : (m : ℝ) = (f.certificate.inliers : ℝ) := by
    change (m : ℝ) = (((m : ℕ) : ℚ) : ℝ)
    norm_cast
  have h0 := rawCertificateSystem_zeroSlack f.certificate Z'
  have hcfg := chooseFinite_certificateSamplerValid c p n d T ell hv hMass1 hC hc
    (by omega : 1 ≤ c.degreeMultiplier) hPrecision
  have hEta : (0 : ℝ) < f.certificate.eta := by exact_mod_cast hcfg.search.tolerance
  have hNu : (0 : ℝ) ≤ f.certificate.nu := by exact_mod_cast hcfg.search.slack.le
  have hRadius : (0 : ℝ) ≤ f.certificate.momentRadius := by exact_mod_cast hcfg.search.momentRadius.le
  have hLam : (0 : ℝ) < f.score.lambda := by exact_mod_cast hcfg.lambda_pos
  have hDegree' : 2 ≤ f.certificate.degree := hcfg.search.orderMin.trans hcfg.search.degreeBound
  have hpoints (k : ℝ) (hk : k ≤ (f.certificate.inliers : ℝ)) :
      ScoreCertificate {S' with ν := 0} read k ((m : ℝ) / 16) (S'.sketch L) L := by
    have hx := hExact k ((m : ℝ) / 16) (S'.sketch L) hk (by rw [hM])
      (by rw [show S'.sketch L = _ from hSk, sub_self, norm_zero]; exact hEta.le)
    rw [h0] at hx
    exact hx.2
  let opt := bestCertificateScore f.certificate read Z' (f.score.lambda : ℝ) m mpos
  have hopt : (15 / 16 : ℝ) * m ≤ opt :=
    bestCertificateScore_lower f.certificate read Z' hLam mpos hNu hEta.le hRadius hM ⟨_, L, hpoints m hM.le⟩
  have hBad := chooseFinite_badScoreLaw_bound sample count solve hsolve c p n d T ell hv hMass1 hC hc
    (by omega : 1 ≤ c.degreeMultiplier) hPrecision hSize raw Z' mpos hopt hwidth hsampling hcounting
  have hNum := chooseFinitePrecision_small c p n d T ell hv hMass1 hPrecision
  have hN : (f.certificate.nu : ℝ) * ((p.α : ℝ) * (n : ℝ) + 1) ≤ (p.α : ℝ) / 30 := hNum.2.2.2
  have hIndicator i : L (MvPolynomial.X (.inl i)) = if i ∈ I then 1 else 0 := by
    exact hWeights i
  change (((MaxCut.coins b).map (fun tape => finiteSketchWithMap sample count solve f d
    records tape rfl Z)).map (finiteRecoverWithMap solve f d rfl Z)).toOuterMeasure
      {u | ¬ FiniteE1FrameGood p μ u} ≤ ENNReal.ofReal ((p.β : ℝ) / 8)
  have hLaw := finiteSketchWithMap_law sample count solve c p n d T ell records Z
  rw [hLaw]
  have hshape : f.score.dimension = f.signsSide ^ 2 := rfl
  let recovery := finiteRecoverWithMap solve f d hshape Z
  let Q : PMF (QPoint f.score.dimension) := certificateSamplerLaw sample count solve
    f.score f.certificate raw Z' c.samplerConstant c.samplerExponent c.counterConstant c.counterExponent f.scoreDrawWidth
  let bad : Set (Option (Matrix (Fin d) (Fin (min f.rank d)) ℚ)) := {u | ¬ FiniteE1FrameGood p μ u}
  change (Q.map recovery).toOuterMeasure bad ≤ _
  rw [PMF.toOuterMeasure_map_apply recovery Q bad]
  refine (Q.toOuterMeasure.mono ?_).trans hBad
  intro x hx
  change ¬ FiniteE1FrameGood p μ (finiteRecoverWithMap solve f d rfl Z x) at hx
  change ∀ j < m, certificateScore S' read (f.score.lambda : ℝ) (ofRat x) (j + 1) ≤
    opt - CertificateOverlap.gap (p.α : ℝ) n
  by_contra! hf
  obtain ⟨j, hj, hjScore⟩ := hf
  have hlev : ((j + 1 : ℕ) : ℝ) ≤ (f.certificate.inliers : ℝ) := by
    rw [← hM]
    exact_mod_cast Nat.succ_le_of_lt hj
  obtain ⟨W, hW, hk, hoverlap⟩ := nearBestCertificate_overlap f.certificate read Z' hLam hα hα₁
    mpos hv.1 hDegree' hNu hEta.le hRadius hlevels hM hN hopt j hj (ofRat x) hjScore
    I hI L (S'.sketch L) (hpoints ((j + 1 : ℕ) : ℝ) hlev) hIndicator
  let σ := certificateDeficit S' read (f.score.lambda : ℝ) (j + 1) (ofRat x)
  have hσ := certificateSamplerDeficit_bounds f.score f.certificate hcfg raw Z' (j + 1) (ofRat x)
  have hσcap : σ ≤ (f.score.cap f.score.levels : ℝ) := by
    have hmj := Nat.succ_le_of_lt hj
    apply hσ.2.trans
    unfold ScoreSamplerParameters.cap
    push_cast
    gcongr
    change (j : ℝ) + 1 ≤ (m : ℝ)
    exact_mod_cast hmj
  have hk' : (959 / 1024 : ℝ) * (f.certificate.inliers : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
    rwa [← hM]
  have ho : (p.α : ℝ) / 2 < W (∑ i ∈ I, MvPolynomial.X (.inl i)) / (f.certificate.inliers : ℝ) := by
    rw [map_sum, ← hM]
    exact hoverlap
  obtain ⟨U, hrecover, horth, hb⟩ := finiteRecoverWithMap_of_score c p n d T ell hv hMass
    hDegree hPrecision solve hsolve records μ hμ I hI Z x W ((j + 1 : ℕ) : ℝ) σ hRIP hW
      hσ.1 hσcap hk' hlev ho hEmp
  rw [hrecover] at hx
  exact hx ⟨horth, hb⟩

/-- The sign and score failures each consume at most β/8. -/
theorem finiteProjection_failure {ks kc : ℕ} {S C : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    (solve : SoS.Solver.Input → SoS.Solver.Output) (hsolve : ScoreSolverCorrect solve)
    (c : FiniteConstants) (p : Parameters) (n d T ell : ℕ)
    (hv : p.Valid n d 1) {Csize : ℝ} (hSamples : PreciseSamples c.C_RIP c.c_RIP Csize p n d T)
    (hC : 1 ≤ c.C_RIP) (hc : 0 < c.c_RIP) (hRIP : FiniteSignRIPBudget c.C_RIP c.c_RIP)
    (hDegree : 6 ≤ c.degreeMultiplier) (hPrecision : 100 ≤ c.precisionMultiplier)
    (X : QData n d) (μ : Vec d) (hμ : ‖μ‖ ≤ (p.R : ℝ))
    (hMoments : InputMoments p.model (inlierCount p.α n) p.t (fun i => ofRat (X i)) μ) :
    let f := chooseFiniteParameters c p n d T ell
    scoreSufficientDrawWidth f.score ≤ f.scoreDrawWidth →
    ScoreSamplingCorrect sample f.score c.samplerConstant c.samplerExponent →
    ScoreCountingCorrect count f.score c.counterConstant c.counterExponent →
    ((MaxCut.coins (projectionDrawBudget f d)).map (fun tape =>
      finiteProjection sample count solve f d (List.ofFn (fun i => List.ofFn (X i))) tape rfl)).toOuterMeasure
      {u | ¬ FiniteE1FrameGood p μ u} ≤ ENNReal.ofReal ((p.β : ℝ) / 4) := by
  intro f hw hs hcount
  let data := List.ofFn fun i => List.ofFn (X i)
  let a := f.signsSide ^ 2 * (d * d)
  let b := f.score.levels * f.offsetWidth + f.countCalls * f.countWidth + f.scoreDrawWidth + f.sampleWidth
  let Z := fun tape : List Bool => MaxCut.signZ f.signsSide (MaxCut.signsOf (f.signsSide ^ 2) d tape)
  let good : Set (List Bool) := {tape | RIP (realSketch (Z tape)) (4 * finiteRecoveryRank p) (1 / 10)}
  let law : List Bool → PMF (Option (Matrix (Fin d) (Fin (min f.rank d)) ℚ)) := fun first =>
    ((MaxCut.coins b).map (fun tape => finiteSketchWithMap sample count solve f d data tape rfl (Z first))).map
      (finiteRecoverWithMap solve f d rfl (Z first))
  let F : Set (Option (Matrix (Fin d) (Fin (min f.rank d)) ℚ)) := {u | ¬ FiniteE1FrameGood p μ u}
  have hEq : ((MaxCut.coins (projectionDrawBudget f d)).map (fun tape =>
      finiteProjection sample count solve f d data tape rfl)) = (MaxCut.coins a).bind law :=
    finiteProjection_law sample count solve f d data rfl
  have hβ : (0 : ℝ) ≤ p.β := by exact_mod_cast hv.2.2.2.2.2.2.2.2.1.le
  change (((MaxCut.coins (projectionDrawBudget f d)).map (fun tape =>
    finiteProjection sample count solve f d data tape rfl))).toOuterMeasure F ≤ _
  rw [hEq]
  calc
    _ ≤ (MaxCut.coins a).toOuterMeasure goodᶜ + ENNReal.ofReal ((p.β : ℝ) / 8) :=
      Cslib.Probability.PMF.toOuterMeasure_bind_failure_le _ law good F _
        (fun t _ h => finiteSketchWithMap_failure_of_RIP sample count solve hsolve c p n d T ell
          hv (preciseSamples_mass hv hSamples) hC hc hDegree hPrecision hSamples.1
          X μ hμ hMoments (Z t) h hw hs hcount)
    _ ≤ ENNReal.ofReal ((p.β : ℝ) / 8) + ENNReal.ofReal ((p.β : ℝ) / 8) :=
      add_le_add (finiteSignRIP_failure c hRIP p T ell hv) le_rfl
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end ListDecoding
