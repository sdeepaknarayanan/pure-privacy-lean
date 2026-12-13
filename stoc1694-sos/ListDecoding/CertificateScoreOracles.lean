module

public import ListDecoding.CertificateLowBall
public import ListDecoding.ScoreOraclePromises

/-!
# The score sampler's executable membership functions
-/

@[expose] public section

open Metric

namespace ListDecoding

structure CertificateSamplerValid (p : ScoreSamplerParameters) (c : CertificateProgramParams) : Prop where
  search : CertificateSearchValid c
  dimension : 0 < p.dimension
  epsilon : 0 < p.epsilon
  epsilonLe : p.epsilon ≤ 1
  radiusOne : 1 ≤ p.radius
  radius : p.radius = 2 * c.R ^ 2 + c.eta
  tolerance : p.tolerance = c.eta
  slack : p.slack = c.nu
  levels : (p.levels : ℚ) ≤ c.inliers
  maxSlack : c.nu * p.cap p.levels ≤ c.eta / 4

theorem CertificateSamplerValid.lambda_pos {p : ScoreSamplerParameters} {c : CertificateProgramParams}
    (h : CertificateSamplerValid p c) : 0 < p.lambda := by
  unfold ScoreSamplerParameters.lambda
  have he := h.epsilon
  positivity

def certificateSamplerLowBall (solve : SoS.Solver.Input → SoS.Solver.Output)
    (p : ScoreSamplerParameters) (c : CertificateProgramParams)
    (X : ℕ → ℕ → ℚ) (Z : Fin p.dimension → ℕ → ℕ → ℚ) (k : ℕ) :
    ℚ × QPoint p.dimension :=
  certificateLowBall solve c X Z k (p.cap k) (1 / 32)

def certificateSamplerEstimate (solve : SoS.Solver.Input → SoS.Solver.Output)
    (p : ScoreSamplerParameters) (c : CertificateProgramParams)
    (X : ℕ → ℕ → ℚ) (Z : Fin p.dimension → ℕ → ℕ → ℚ) (width k : ℕ)
    (θ : QPoint p.dimension) : ℚ :=
  estimateCertificateDeficit solve c X Z k (p.cap k) (offsetMesh width / 2) θ

noncomputable def certificateSamplerDeficit (p : ScoreSamplerParameters) (c : CertificateProgramParams)
    (X : ℕ → ℕ → ℚ) (Z : Fin p.dimension → ℕ → ℕ → ℚ) (k : ℕ) :
    Vec p.dimension → ℝ :=
  certificateDeficit (rawCertificateSystem c Z) (fun i j => X i j) (p.lambda : ℝ) k

theorem certificateSamplerEstimate_range (solve : SoS.Solver.Input → SoS.Solver.Output)
    (p : ScoreSamplerParameters) (c : CertificateProgramParams)
    (hv : CertificateSamplerValid p c) (X : ℕ → ℕ → ℚ) (Z : Fin p.dimension → ℕ → ℕ → ℚ)
    (width k : ℕ) (θ : QPoint p.dimension) :
    0 ≤ certificateSamplerEstimate solve p c X Z width k θ ∧
      certificateSamplerEstimate solve p c X Z width k θ ≤ p.cap k := by
  have hcap : 0 ≤ p.cap k := by
    unfold ScoreSamplerParameters.cap
    have := hv.lambda_pos
    positivity
  unfold certificateSamplerEstimate estimateCertificateDeficit searchDeficit
  dsimp only
  obtain ⟨ha, hb, hc⟩ := scoreInterval_bounds _ hcap
    (scoreBisectionSteps (p.cap k) (offsetMesh width / 2 / 2))
  constructor <;> linarith only [ha, hb, hc]

theorem certificateSamplerLowBall_valid (solve : SoS.Solver.Input → SoS.Solver.Output)
    (hsolve : ScoreSolverCorrect solve) (p : ScoreSamplerParameters) (c : CertificateProgramParams)
    (hv : CertificateSamplerValid p c) (X : ℕ → ℕ → ℚ) (Z : Fin p.dimension → ℕ → ℕ → ℚ)
    (k : ℕ) (hk : k ≤ p.levels) :
    let low := certificateSamplerLowBall solve p c X Z k
    let deficit := certificateSamplerDeficit p c X Z k
    (0 ≤ low.1 ∧ low.1 ≤ p.cap k) ∧
    (∀ x, (low.1 : ℝ) ≤ deficit x + 1 / 32) ∧
    closedBall (ofRat low.2) ((p.tolerance : ℝ) / 2) ⊆
      scoreGlobalBody p deficit ((low.1 : ℝ) + 1 / 16) := by
  have hk' : (k : ℚ) ≤ p.levels := by exact_mod_cast hk
  have hcap : p.cap k ≤ p.cap p.levels := by
    unfold ScoreSamplerParameters.cap
    gcongr
  have hslack := (mul_le_mul_of_nonneg_left hcap hv.search.slack.le).trans hv.maxSlack
  have hh := certificateLowBall_valid solve hsolve hv.search X Z k p.lambda (1 / 32)
    (hk'.trans hv.levels) hv.lambda_pos (by norm_num) hslack
  let low := certificateSamplerLowBall solve p c X Z k
  let deficit := certificateSamplerDeficit p c X Z k
  change (0 ≤ low.1 ∧ low.1 ≤ p.cap k) ∧ (∀ x, (low.1 : ℝ) ≤ deficit x + 1 / 32) ∧
    closedBall (ofRat low.2) ((p.tolerance : ℝ) / 2) ⊆ scoreGlobalBody p deficit ((low.1 : ℝ) + 1 / 16)
  change (0 ≤ low.1 ∧ low.1 ≤ p.cap k) ∧ (∀ x, (low.1 : ℝ) ≤ deficit x + ((1 / 32 : ℚ) : ℝ) / 8) ∧
    closedBall (ofRat low.2) ((c.eta : ℝ) / 2) ⊆
      closedBall 0 (2 * (c.R : ℝ) ^ 2 + c.eta) ∩
        {z | deficit z ≤ (low.1 : ℝ) + ((1 / 32 : ℚ) : ℝ) / 32} at hh
  refine ⟨hh.1, fun x => ?_, ?_⟩
  · have h := hh.2.1 x
    norm_num at h
    linarith only [h]
  · rw [hv.tolerance]
    intro x hx
    obtain ⟨hr, hD⟩ := hh.2.2 hx
    change deficit x ≤ (low.1 : ℝ) + ((1 / 32 : ℚ) : ℝ) / 32 at hD
    have hR : (p.radius : ℝ) = 2 * (c.R : ℝ) ^ 2 + c.eta := by exact_mod_cast hv.radius
    refine ⟨by rwa [hR], ?_⟩
    change deficit x ≤ (low.1 : ℝ) + 1 / 16
    norm_num at hD
    linarith only [hD]

theorem certificateSamplerDeficit_bounds (p : ScoreSamplerParameters) (c : CertificateProgramParams)
    (hv : CertificateSamplerValid p c) (X : ℕ → ℕ → ℚ) (Z : Fin p.dimension → ℕ → ℕ → ℚ)
    (k : ℕ) (v : Vec p.dimension) :
    0 ≤ certificateSamplerDeficit p c X Z k v ∧
      certificateSamplerDeficit p c X Z k v ≤ (p.cap k : ℝ) := by
  have hl : (0 : ℝ) < p.lambda := by exact_mod_cast hv.lambda_pos
  unfold certificateSamplerDeficit certificateDeficit
  unfold ScoreSamplerParameters.cap
  push_cast
  exact cappedDeficit_bounds (by positivity) _

theorem certificateSamplerEstimate_close (solve : SoS.Solver.Input → SoS.Solver.Output)
    (hsolve : ScoreSolverCorrect solve) (p : ScoreSamplerParameters) (c : CertificateProgramParams)
    (hv : CertificateSamplerValid p c) (X : ℕ → ℕ → ℚ) (Z : Fin p.dimension → ℕ → ℕ → ℚ)
    (width k : ℕ) (hk : k ≤ p.levels) :
    ∀ x : QPoint p.dimension, ofRat x ∈ closedBall 0 (p.radius : ℝ) →
      |(certificateSamplerEstimate solve p c X Z width k
          (fun j => nearestMesh (p.queryMesh width) (x j)) : ℝ) -
        certificateSamplerDeficit p c X Z k (ofRat x)| ≤ (offsetMesh width : ℝ) := by
  have hν : 0 < p.slack := hv.slack.symm ▸ hv.search.slack
  have hh : (0 : ℝ) < p.lambda := by exact_mod_cast hv.lambda_pos
  have hk' : (k : ℚ) ≤ c.inliers :=
    (show (k : ℚ) ≤ p.levels by exact_mod_cast hk).trans hv.levels
  have hk'' : (k : ℝ) ≤ (rawCertificateSystem c Z).inliers := by
    change (k : ℝ) ≤ (c.inliers : ℝ)
    exact_mod_cast hk'
  apply scoreRoundedEstimate_close p hv.dimension hν width (certificateSamplerDeficit p c X Z k)
    (certificateSamplerEstimate solve p c X Z width k)
  · intro a b
    have hν' : 0 < (rawCertificateSystem c Z).ν := by
      change (0 : ℝ) < (c.nu : ℝ)
      exact_mod_cast hv.search.slack
    have hR' : 0 ≤ (rawCertificateSystem c Z).momentRadius := by
      change (0 : ℝ) ≤ (c.momentRadius : ℝ)
      exact_mod_cast hv.search.momentRadius.le
    have h₁ := certificateDeficit_query_le (rawCertificateSystem c Z) (fun i j => X i j)
      hh k hk'' hν' hR' a b
    have h₂ := certificateDeficit_query_le (rawCertificateSystem c Z) (fun i j => X i j)
      hh k hk'' hν' hR' b a
    rw [norm_sub_rev b a] at h₂
    have hνeq : (rawCertificateSystem c Z).ν = (p.slack : ℝ) := by
      change (c.nu : ℝ) = (p.slack : ℝ)
      rw [hv.slack]
    rw [hνeq] at h₁ h₂
    rw [abs_le]
    unfold certificateSamplerDeficit
    constructor <;> linarith only [h₁, h₂]
  · intro x _
    dsimp only
    let q := fun j => nearestMesh (p.queryMesh width) (x j)
    have hacc := offsetMesh_pos width
    have h := estimateCertificateDeficit_close solve hsolve hv.search X Z k p.lambda
      (offsetMesh width / 2) q hk' hv.lambda_pos (by positivity)
    change |(certificateSamplerEstimate solve p c X Z width k q : ℝ) -
      certificateSamplerDeficit p c X Z k (ofRat q)| ≤ _
    have h' : ((offsetMesh width / 2 : ℚ) : ℝ) / 2 ≤ (offsetMesh width : ℝ) / 2 := by
      push_cast
      have hp : (0 : ℝ) ≤ offsetMesh width := by exact_mod_cast hacc.le
      linarith
    exact h.trans h'

end ListDecoding
