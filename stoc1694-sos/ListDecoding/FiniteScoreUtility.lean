module

public import ListDecoding.FiniteSketchLaw
public import ListDecoding.CertificateOptimum
public import ListDecoding.CertificateOverlap
public import ListDecoding.BadGridProbability

/-!
# The E1 score bound with the unchanged A.73 sample-size threshold
-/

@[expose] public section

open Metric Finset Cslib.Privacy
open scoped ENNReal

namespace ListDecoding

theorem chooseFinite_badScoreLaw_bound {ks kc : ℕ} {S C : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    (solve : SoS.Solver.Input → SoS.Solver.Output) (hsolve : ScoreSolverCorrect solve)
    (c : FiniteConstants) (p : Parameters) (n d T ell : ℕ)
    (hv : p.Valid n d 1) (hMass : (1 : ℝ) ≤ (p.α : ℝ) * n)
    (hC : 1 ≤ c.C_RIP) (hc : 0 < c.c_RIP) (hDegree : 1 ≤ c.degreeMultiplier)
    (hPrecision : 100 ≤ c.precisionMultiplier)
    (hSampleSize : subspaceThreshold (c.C_RIP : ℝ) (c.c_RIP : ℝ) p d ≤ n)
    (X : ℕ → ℕ → ℚ) :
    let f := chooseFiniteParameters c p n d T ell
    let S' := fun Z => rawCertificateSystem f.certificate Z
    ∀ (Z : Fin f.score.dimension → ℕ → ℕ → ℚ) (hm : 0 < f.score.levels),
      let opt := bestCertificateScore f.certificate (fun i j => X i j) Z (f.score.lambda : ℝ)
        f.score.levels hm
      15 / 16 * (f.score.levels : ℝ) ≤ opt →
      scoreSufficientDrawWidth f.score ≤ f.scoreDrawWidth →
      ScoreSamplingCorrect sample f.score c.samplerConstant c.samplerExponent →
      ScoreCountingCorrect count f.score c.counterConstant c.counterExponent →
      (certificateSamplerLaw sample count solve f.score f.certificate X Z
        c.samplerConstant c.samplerExponent c.counterConstant c.counterExponent f.scoreDrawWidth).toOuterMeasure
        {θ | ∀ j < f.score.levels,
          certificateScore (S' Z) (fun i j => X i j) (f.score.lambda : ℝ) (ofRat θ) (j + 1) ≤
            opt - CertificateOverlap.gap (p.α : ℝ) n} ≤ ENNReal.ofReal ((p.β : ℝ) / 8) := by
  intro f S' Z hm opt hopt hwidth hsampling hcounting
  let D := f.score.grid.dimension
  let scores (x : QPoint D) (k : ℕ) :=
    certificateScore (S' Z) (fun i j => X i j) (f.score.lambda : ℝ) (ofRat x) k
  let Q := certificateSamplerLaw sample count solve f.score f.certificate X Z
    c.samplerConstant c.samplerExponent c.counterConstant c.counterExponent f.scoreDrawWidth
  let gap := CertificateOverlap.gap (p.α : ℝ) n
  have hcfg := chooseFinite_certificateSamplerValid c p n d T ell hv hMass hC hc hDegree hPrecision
  have hDim := chooseFinite_score_dimension_ge_two c p n d T ell hv hC hc
  have hηQ := hcfg.tolerance.symm ▸ hcfg.search.tolerance
  have hη : (0 : ℝ) < f.score.tolerance := by exact_mod_cast hηQ
  have hρQ : 0 ≤ f.score.radius := zero_le_one.trans hcfg.radiusOne
  have hlamPos : (0 : ℝ) < f.score.lambda := by exact_mod_cast hcfg.lambda_pos
  have hν : (0 : ℝ) ≤ f.certificate.nu := by exact_mod_cast hcfg.search.slack.le
  have hMoment : (0 : ℝ) ≤ f.certificate.momentRadius := by exact_mod_cast hcfg.search.momentRadius.le
  have hDegree₂ := hcfg.search.orderMin.trans hcfg.search.degreeBound
  have hslack : (f.certificate.nu : ℝ) * ((f.score.levels : ℝ) + 1 / (f.score.lambda : ℝ)) ≤
      (f.certificate.eta : ℝ) / 4 := by
    have h := hcfg.maxSlack
    unfold ScoreSamplerParameters.cap at h
    exact_mod_cast h
  obtain ⟨hn, hd, ht, htEven, hα, hα₁, hε, hε₁, hβ, hβ₁, hR, hmAlpha⟩ := hv
  have hlevels : (f.score.levels : ℝ) = (p.α : ℝ) * n := hmAlpha
  have hβR : (0 : ℝ) < p.β := by exact_mod_cast hβ
  have hβR₁ : (p.β : ℝ) ≤ 1 / 2 := by
    have h : (p.β : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr hβ₁
    norm_num at h ⊢
    exact h
  have hαR : (0 : ℝ) < p.α := by exact_mod_cast hα
  have hαR₁ : (p.α : ℝ) ≤ 1 := by exact_mod_cast hα₁
  have hηR : (f.score.tolerance : ℝ) = (f.certificate.eta : ℝ) := by rw [hcfg.tolerance]
  have hBallR : (f.score.radius : ℝ) =
      2 * (f.certificate.R : ℝ) ^ 2 + (f.certificate.eta : ℝ) := by exact_mod_cast hcfg.radius
  have hηρ : (f.score.tolerance : ℝ) ≤ f.score.radius := by
    rw [hηR, hBallR]
    nlinarith only [sq_nonneg (f.certificate.R : ℝ)]
  have hErr : (0 : ℝ) ≤ 7 * (f.score.zeta : ℝ) := by
    have hh : (0 : ℝ) < f.score.epsilon := by exact_mod_cast hcfg.epsilon
    unfold ScoreSamplerParameters.zeta
    push_cast
    positivity
  have hErr' : 7 * (f.score.zeta : ℝ) ≤ 1 / 4 := by
    have h : (f.score.epsilon : ℝ) ≤ 1 := by exact_mod_cast hcfg.epsilonLe
    unfold ScoreSamplerParameters.zeta
    push_cast
    linarith only [h]
  have hgap : gap ≤ (f.score.levels : ℝ) / 1024 := by
    have hp : (p.α : ℝ) ^ 3 ≤ (p.α : ℝ) := by
      simpa only [pow_one] using pow_le_pow_of_le_one hαR.le hαR₁ (show 1 ≤ 3 by decide)
    dsimp only [gap, CertificateOverlap.gap]
    rw [hlevels]
    linarith only [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg n)]
  have hlevelPos : (0 : ℝ) < f.score.levels := by exact_mod_cast hm
  have hb : 0 < opt := by linarith only [hopt, hlevelPos]
  have hbgap : 0 ≤ opt - gap := by linarith only [hopt, hgap, hlevelPos]
  obtain ⟨hp, _⟩ := scoreSamplerGrid_valid f.score hcfg.dimension hcfg.epsilon hcfg.epsilonLe
    hcfg.radiusOne hηQ
  have hi : (f.score.grid.innerRadius : ℝ) ≤ (f.score.tolerance : ℝ) := by
    change ((min f.score.tolerance 1 / 4 : ℚ) : ℝ) ≤ _ 
    exact_mod_cast (show min f.score.tolerance 1 / 4 ≤ f.score.tolerance from
      (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num : (0 : ℚ) ≤ 4)).trans (by linarith))
  obtain ⟨j, hj, ctr, hball⟩ := exists_bestCertificateBall f.certificate (fun i j => X i j) Z
    hlamPos hm hDegree₂ hν hMoment hslack hb
  have hBall (z : Vec D) (hz : z ∈ closedBall ctr (f.score.tolerance : ℝ)) :
      z ∈ closedBall 0 (f.score.radius : ℝ) ∧
      opt ≤ certificateScore (S' Z) (fun i j => X i j) (f.score.lambda : ℝ) z (j + 1) := by
    rw [hηR] at hz
    obtain ⟨hz', hs⟩ := hball z hz
    rw [hBallR]
    exact ⟨hz', hs⟩
  let G := levelMixtureGrid f.score.grid hp f.score.radius
  let good := localBallGrid f.score.grid hp ctr (f.score.tolerance : ℝ)
  have hsub : good ⊆ G :=
    localBallGrid_subset f.score.grid hp f.score.radius ctr (f.score.tolerance : ℝ)
      (fun x hx => (hBall x hx).1)
  obtain ⟨hne, hRatio⟩ := localBallGrid_ratio f.score.grid hp hDim hi hηρ ctr
  have hhit : ∃ i < f.score.levels, ∀ θ ∈ good, opt ≤ scores θ (i + 1) := by
    refine ⟨j, hj, fun θ hθ => ?_⟩
    exact (hBall (ofRat θ) (mem_localBallGrid_ball f.score.grid hp hθ)).2
  have hSize : D = sketchDimension (c.C_RIP : ℝ) (c.c_RIP : ℝ) p d :=
    finiteSketchSide_sq_eq c.C_RIP c.c_RIP p hd (by omega) hα hβ (zero_lt_one.trans_le hC) hc
  have hTol : (f.score.tolerance : ℝ) = sketchTolerance p :=
    finiteSketchTolerance_eq p (by omega) hα (zero_lt_one.trans_le hR)
  have hRadius : (f.score.radius : ℝ) = 2 * (p.R : ℝ) ^ 2 + sketchTolerance p := by
    rw [hBallR, ← hηR, hTol]
    rfl
  have hLam : (f.score.lambda : ℝ) = (p.ε : ℝ) / 8 := by
    change (((p.ε / 2) / 4 : ℚ) : ℝ) = _
    push_cast
    ring
  have hSamples : 32768 / ((p.ε : ℝ) * (p.α : ℝ) ^ 3) *
      (D * Real.log ((f.score.radius : ℝ) / f.score.tolerance) + Real.log (12 / (p.β : ℝ)) +
        Real.log (32768 / ((p.ε : ℝ) * (p.α : ℝ) ^ 2))) ≤ n := by
    rw [hSize, hRadius, hTol]
    exact hSampleSize
  have hBudget : (ScoreMixture.baseline (f.score.lambda : ℝ) + f.score.levels) *
      Real.exp (-(f.score.lambda : ℝ) * gap) * ((f.score.radius : ℝ) / f.score.tolerance) ^ D ≤ (p.β : ℝ) / 12 := by
    rw [hLam, hlevels]
    exact subspaceBadScore_budget (by exact_mod_cast hε) (by exact_mod_cast hε₁) hαR hαR₁ hβR
      hβR₁ hη hηρ hSamples
  have hsupp : Q.support ⊆ (G : Set (QPoint D)) :=
    scoreSamplerLaw_support sample count f.score hp hρQ _ _ _ _ _ _ _
  refine badScore_probability Q G good hsupp hsub hne scores hlamPos hErr hErr' hbgap
    hhit hRatio hβR.le hBudget ?_
  intro θ hθ
  have hh := certificateSamplerLaw_expBounds sample count solve hsolve
    f.score f.certificate hcfg X Z c.samplerConstant c.samplerExponent c.counterConstant c.counterExponent
    f.scoreDrawWidth hwidth hsampling hcounting hp hθ
  exact hh.2

end ListDecoding
