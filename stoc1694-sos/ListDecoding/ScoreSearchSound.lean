module

public import ListDecoding.RawScoreFeasible
public import ListDecoding.RawScoreSound
public import ListDecoding.ThresholdSearch
public import ListDecoding.ScoreGeometry

/-!
# The executable deficit search computes the certificate score
-/

@[expose] public section

open MvPolynomial Matrix Finset

namespace ListDecoding

structure CertificateSearchValid (p : CertificateProgramParams) : Prop where
  orderMin : 2 ≤ p.layout.order
  degreeBound : p.layout.order ≤ p.degree
  slack : 0 < p.nu
  momentRadius : 0 < p.momentRadius
  radius : 0 < 2 * p.R ^ 2 - p.eta / 4
  tolerance : 0 < p.eta

theorem CertificateSearchValid.positive {p : CertificateProgramParams} (h : CertificateSearchValid p)
    {T : ℚ} (hT : 0 ≤ T) :
    0 < p.momentRadius + p.nu * T ∧ 0 < 1 + p.nu * T ∧
    0 < 2 * p.R ^ 2 - p.eta / 4 + p.nu * T ∧ 0 < p.eta + p.nu * T := by
  have hn := mul_nonneg h.slack.le hT
  exact ⟨add_pos_of_pos_of_nonneg h.momentRadius hn, add_pos_of_pos_of_nonneg zero_lt_one hn,
    add_pos_of_pos_of_nonneg h.radius hn, add_pos_of_pos_of_nonneg h.tolerance hn⟩

abbrev ScoreSolverCorrect (solve : SoS.Solver.Input → SoS.Solver.Output) : Prop :=
  ∀ P : SoS.Solver.Problem, P.Valid → ∀ η γ : ℚ, 0 < η → 0 < γ →
    SoS.Solver.Correct P η γ (solve (P, η, γ))

theorem solveCertificateAt_of_score {q : ℕ} {p : CertificateProgramParams}
    (solve : SoS.Solver.Input → SoS.Solver.Output) (hsolve : ScoreSolverCorrect solve)
    (hv : CertificateSearchValid p) {X : ℕ → ℕ → ℚ} {Z : Fin q → ℕ → ℕ → ℚ}
    {k T a : ℚ} {query : Vec q} {θ : Option (QPoint q)}
    {L : SelectionPoly p.layout.records p.layout.Auxiliary →ₗ[ℝ] ℝ}
    (hT : 0 ≤ T) (ha : 0 < a) (hquery : ∀ v, θ = some v → query = ofRat v)
    (h : ScoreCertificate (rawCertificateSystem p Z) (fun i j => X i j) k T query L) :
    (solveCertificateAt solve p X Z k T a θ).isSome := by
  obtain ⟨hM, hS, hR, hθ⟩ := hv.positive hT
  apply solveCertificateAt_complete solve hsolve p X Z k T a θ hM.le (mul_pos hv.slack ha)
    (readCertificateMoments p L)
  · have hm := readCertificateMoments_ball h
    linarith only [hm]
  · exact h.rawFeasible hquery hv.orderMin hv.degreeBound hM hS hR hθ

theorem solveCertificateAt_score {q : ℕ} {p : CertificateProgramParams}
    (solve : SoS.Solver.Input → SoS.Solver.Output) (hsolve : ScoreSolverCorrect solve)
    (hv : CertificateSearchValid p) {X : ℕ → ℕ → ℚ} {Z : Fin q → ℕ → ℕ → ℚ}
    {k T a : ℚ} {θ : QPoint q}
    (hk : k ≤ p.inliers) (hT : 0 ≤ T) (ha : 0 < a)
    (hs : (solveCertificateAt solve p X Z k T a (some θ)).isSome) :
    ∃ L, ScoreCertificate (rawCertificateSystem p Z) (fun i j => X i j) k
      ((T : ℝ) + a) (ofRat θ) L := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hs
  have hh := solveCertificateAt_feasible solve hsolve p X Z k T a (some θ) hk
    (hv.positive hT).1.le (mul_pos hv.slack ha) ha hy
  obtain ⟨hM, hS, hR, hθ⟩ := hv.positive (add_nonneg hT ha.le)
  have hcert := hh.scoreCertificate hM hS hR hθ
  exact ⟨_, by simpa only [Rat.cast_add] using hcert⟩

theorem estimateCertificateDeficit_close {q : ℕ} {p : CertificateProgramParams}
    (solve : SoS.Solver.Input → SoS.Solver.Output) (hsolve : ScoreSolverCorrect solve)
    (hv : CertificateSearchValid p) (X : ℕ → ℕ → ℚ) (Z : Fin q → ℕ → ℕ → ℚ)
    (k : ℕ) (l accuracy : ℚ) (θ : QPoint q) (hk : (k : ℚ) ≤ p.inliers)
    (hl : 0 < l) (ha : 0 < accuracy) :
    |(estimateCertificateDeficit solve p X Z k ((k : ℚ) + 1 / l) accuracy θ : ℝ) -
      certificateDeficit (rawCertificateSystem p Z) (fun i j => X i j) (l : ℝ) k (ofRat θ)| ≤
      (accuracy : ℝ) / 2 := by
  let cap := (k : ℚ) + 1 / l
  let F := fun T => ∃ L, ScoreCertificate (rawCertificateSystem p Z)
    (fun i j => X i j) (k : ℝ) T (ofRat θ) L
  let test := fun T => (solveCertificateAt solve p X Z k T (accuracy / 4) (some θ)).isSome
  have hcap : 0 ≤ cap := by dsimp [cap]; positivity
  have hw : |(searchDeficit test cap (scoreBisectionSteps cap (accuracy / 2)) : ℝ) -
      cappedDeficit (cap : ℝ) F| ≤ (accuracy : ℝ) / 2 := by
    apply estimateDeficit_of_certified_test test hcap ha F
    · intro T T' hT hT' h
      obtain ⟨L, hL⟩ := h
      refine ⟨L, hL.threshold_mono ?_ hT hT' ?_ ?_⟩
      · change (k : ℝ) ≤ (p.inliers : ℝ)
        exact_mod_cast hk
      · change (0 : ℝ) ≤ (p.nu : ℝ)
        exact_mod_cast hv.slack.le
      · change (0 : ℝ) ≤ (p.momentRadius : ℝ)
        exact_mod_cast hv.momentRadius.le
    · intro T hT _ h
      have hh := solveCertificateAt_score solve hsolve hv hk hT (show 0 < accuracy / 4 by positivity) h
      simpa only [F, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using hh
    · intro T hT _ h
      obtain ⟨L, hL⟩ := h
      have hh := solveCertificateAt_of_score solve hsolve hv (X := X) (Z := Z) (θ := some θ)
        hT (show 0 < accuracy / 4 by positivity) (by intro v hv; cases hv; rfl) (by
          push_cast
          exact hL)
      exact hh
  simpa only [test, cap, F, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_natCast,
    estimateCertificateDeficit, certificateDeficit] using hw

end ListDecoding
