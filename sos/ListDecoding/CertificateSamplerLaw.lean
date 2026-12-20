module

public import ListDecoding.FiniteScoreBounds
public import ListDecoding.ScoreDrawWidth

/-!
# The executable certificate grid law
-/

@[expose] public section

open Metric

namespace ListDecoding

theorem certificateLowBall_range {q : ℕ} (solve : SoS.Solver.Input → SoS.Solver.Output)
    (c : CertificateProgramParams) (X : ℕ → ℕ → ℚ) (Z : Fin q → ℕ → ℕ → ℚ)
    (k cap accuracy : ℚ) (hcap : 0 ≤ cap) :
    0 ≤ (certificateLowBall solve c X Z k cap accuracy).1 ∧
      (certificateLowBall solve c X Z k cap accuracy).1 ≤ cap := by
  unfold certificateLowBall
  dsimp only
  split
  · exact ⟨hcap, le_rfl⟩
  · split
    · exact ⟨hcap, le_rfl⟩
    · split
      · exact ⟨hcap, le_rfl⟩
      · obtain ⟨h0, h1, h2⟩ := scoreInterval_bounds (fun T =>
          (solveCertificateAt solve c X Z k T (accuracy / 32) none).isSome) hcap
            (scoreBisectionSteps cap (accuracy / 32))
        exact ⟨h0.trans h1, h2⟩

noncomputable def certificateSamplerLaw {ks kc : ℕ} {S C : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    (solve : SoS.Solver.Input → SoS.Solver.Output)
    (p : ScoreSamplerParameters) (c : CertificateProgramParams)
    (X : ℕ → ℕ → ℚ) (Z : Fin p.dimension → ℕ → ℕ → ℚ)
    (Cs cs Cc cc q : ℕ) : PMF (QPoint p.grid.dimension) :=
  scoreSamplerLaw sample count p Cs cs Cc cc q (certificateSamplerLowBall solve p c X Z)
    (certificateSamplerEstimate solve p c X Z (p.offsetWidth Cs cs Cc cc))

theorem certificateSamplerLaw_expBounds {ks kc : ℕ} {S C : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    (solve : SoS.Solver.Input → SoS.Solver.Output) (hsolve : ScoreSolverCorrect solve)
    (p : ScoreSamplerParameters) (c : CertificateProgramParams) (hv : CertificateSamplerValid p c)
    (X : ℕ → ℕ → ℚ) (Z : Fin p.dimension → ℕ → ℕ → ℚ)
    (Cs cs Cc cc q : ℕ) (hwidth : scoreSufficientDrawWidth p ≤ q)
    (hSample : ScoreSamplingCorrect sample p Cs cs) (hCount : ScoreCountingCorrect count p Cc cc)
    (hp : p.grid.Valid) {x : QPoint p.grid.dimension} (hx : x ∈ levelMixtureGrid p.grid hp p.radius) :
    let ideal := ScoreDensitySchedule.idealDensity p (certificateSamplerDeficit p c X Z)
    ScoreMixture.ExpBounds (7 * (p.zeta : ℝ)) (7 * (p.zeta : ℝ))
      ((certificateSamplerLaw sample count solve p c X Z Cs cs Cc cc q) x).toReal
      (ideal x / ∑ z ∈ levelMixtureGrid p.grid hp p.radius, ideal z) := by
  let D := certificateSamplerDeficit p c X Z
  let L := certificateSamplerLowBall solve p c X Z
  let E := certificateSamplerEstimate solve p c X Z (p.offsetWidth Cs cs Cc cc)
  let S' := rawCertificateSystem c Z
  have hlam : (0 : ℝ) < p.lambda := by exact_mod_cast hv.lambda_pos
  have hη : 0 < p.tolerance := hv.tolerance.symm ▸ hv.search.tolerance
  have hν : 0 < S'.ν := by
    change (0 : ℝ) < c.nu
    exact_mod_cast hv.search.slack
  have hM : 0 ≤ S'.momentRadius := by
    change (0 : ℝ) ≤ c.momentRadius
    exact_mod_cast hv.search.momentRadius.le
  have hlevel (i : ℕ) (hi : i < p.levels) : ((i + 1 : ℕ) : ℝ) ≤ S'.inliers := by
    have hNat := Nat.succ_le_of_lt hi
    have hRat : ((i + 1 : ℕ) : ℚ) ≤ p.levels := by exact_mod_cast hNat
    change ((i + 1 : ℕ) : ℝ) ≤ (c.inliers : ℝ)
    exact_mod_cast hRat.trans hv.levels
  have hrange (k : ℕ) : 0 ≤ (L k).1 ∧ (L k).1 ≤ p.cap k := by
    have hp : 0 ≤ p.cap k := by
      unfold ScoreSamplerParameters.cap
      have := hv.lambda_pos
      positivity
    exact certificateLowBall_range solve c X Z k (p.cap k) (1 / 32) hp
  have hcontinuous (i : ℕ) (hi : i < p.levels) : Continuous (D (i + 1)) :=
    certificateDeficit_continuous S' (fun i j => X i j) hlam (i + 1) (hlevel i hi) hν hM
  have hconv (i : ℕ) (hi : i < p.levels) (t : ℝ) : Convex ℝ {x | D (i + 1) x ≤ t} :=
    certificateDeficit_sublevel_convex S' (fun i j => X i j) hlam (i + 1) (hlevel i hi) hν.le hM t
  have hlow (i : ℕ) (hi : i < p.levels) :=
    certificateSamplerLowBall_valid solve hsolve p c hv X Z (i + 1) (Nat.succ_le_of_lt hi)
  have hestimate (i : ℕ) (hi : i < p.levels) :=
    certificateSamplerEstimate_close solve hsolve p c hv X Z (p.offsetWidth Cs cs Cc cc)
      (i + 1) (Nat.succ_le_of_lt hi)
  have hE (k : ℕ) (y : QPoint p.dimension) : E k y ≤ p.cap k :=
    (certificateSamplerEstimate_range solve p c hv X Z (p.offsetWidth Cs cs Cc cc) k y).2
  have hnonneg (k : ℕ) (z : Vec p.dimension) : 0 ≤ D k z :=
    (certificateSamplerDeficit_bounds p c hv X Z k z).1
  have hc := scoreSamplerWidthCorrect_of_le count p hv.dimension hv.epsilon hv.epsilonLe
    hv.radiusOne hη Cs cs Cc cc q L E D (fun k => (hrange k).1)
    (fun i _ => (hrange (i + 1)).2) hcontinuous hconv (fun i hi => (hlow i hi).2.2) hestimate hwidth
  exact scoreSamplerLaw_expBounds sample count p hv.dimension hv.epsilon hv.epsilonLe
    hv.radiusOne hη Cs cs Cc cc q L E D (fun k => (hrange k).1) hcontinuous hconv
    (fun i hi => (hlow i hi).2.2) (fun i hi z _ => (hlow i hi).2.1 z)
    (fun i _ z _ => hnonneg (i + 1) z) hE hestimate hSample hCount hc hp hx

/-- Replacement of one record preserves the exact DP guarantee of the implemented
certificate score, for any representation of the same rational data. -/
theorem certificateSamplerLaw_private {ks kc : ℕ} {S C : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    (solve : SoS.Solver.Input → SoS.Solver.Output) (hsolve : ScoreSolverCorrect solve)
    (p : ScoreSamplerParameters) (c : CertificateProgramParams) (hv : CertificateSamplerValid p c)
    (Z : Fin p.dimension → ℕ → ℕ → ℚ)
    (record : QPoint c.layout.dimension → QPoint c.layout.dimension)
    (read : QData c.layout.records c.layout.dimension → ℕ → ℕ → ℚ)
    (hread : ∀ X (i : Fin c.layout.records) (j : Fin c.layout.dimension), read X i j = record (X i) j)
    (Cs cs Cc cc : ℕ) (q : QData c.layout.records c.layout.dimension → ℕ)
    (hwidth : ∀ X, scoreSufficientDrawWidth p ≤ q X)
    (hSample : ScoreSamplingCorrect sample p Cs cs) (hCount : ScoreCountingCorrect count p Cc cc) :
    Cslib.Privacy.DifferentiallyPrivate Replacement
      (fun X => certificateSamplerLaw sample count solve p c (read X) Z Cs cs Cc cc (q X))
      (p.epsilon : ℝ) 0 := by
  have hη : 0 < p.tolerance := hv.tolerance.symm ▸ hv.search.tolerance
  have hρ : 0 ≤ p.radius := zero_le_one.trans hv.radiusOne
  obtain ⟨hp, _⟩ := scoreSamplerGrid_valid p hv.dimension hv.epsilon hv.epsilonLe hv.radiusOne hη
  let S' := rawCertificateSystem c Z
  have hν : 0 ≤ S'.ν := by change (0 : ℝ) ≤ c.nu; exact_mod_cast hv.search.slack.le
  have hl : (p.levels : ℝ) ≤ S'.inliers := by
    change (p.levels : ℝ) ≤ (c.inliers : ℝ)
    exact_mod_cast hv.levels
  have hlam : 0 < (p.lambda : ℝ) := by exact_mod_cast hv.lambda_pos
  have hbudget : 2 * (p.lambda : ℝ) + 2 * (7 * (p.zeta : ℝ)) ≤ (p.epsilon : ℝ) := by
    have hε : 0 < (p.epsilon : ℝ) := by exact_mod_cast hv.epsilon
    unfold ScoreSamplerParameters.lambda ScoreSamplerParameters.zeta
    push_cast
    linarith
  have hsym : Std.Symm (Replacement : QData c.layout.records c.layout.dimension →
      QData c.layout.records c.layout.dimension → Prop) :=
    ⟨fun _ _ ⟨j, hj⟩ => ⟨j, hj.1.symm, fun i hi => (hj.2 i hi).symm⟩⟩
  apply ScoreMixture.private_of_shiftedScores hsym ⟨0, zero_mem_scoreGrid p hp hρ⟩ hlam hbudget p.levels
    (fun X z k => certificateScore S' (record ∘ X) (p.lambda : ℝ) (ofRat z) k)
  · intro X z _
    simpa only [Nat.cast_one] using certificateScore_le_level S' (record ∘ X) hlam (ofRat z) 1
  · intro X Y hXY z _ k hk
    obtain ⟨i, _, hi⟩ := hXY
    have ht : ((k + 2 : ℕ) : ℝ) ≤ p.levels := by exact_mod_cast Nat.succ_le_of_lt hk
    exact certificateScore_shift_of_agreeExcept S' hν i (fun j hj => by
      change record (X j) = record (Y j)
      rw [hi j hj]) hlam (ofRat z) (k + 1) (ht.trans hl)
  · intro X
    exact scoreSamplerLaw_support sample count p hp hρ _ _ _ _ _ _ _
  · intro X x hx
    have he : (fun (i : Fin c.layout.records) (j : Fin c.layout.dimension) => read X i j) = record ∘ X := by
      funext i j
      exact hread X i j
    have h := certificateSamplerLaw_expBounds sample count solve hsolve p c hv (read X) Z
      Cs cs Cc cc (q X) (hwidth X) hSample hCount hp hx
    unfold certificateSamplerDeficit at h
    rw [he] at h
    exact h

end ListDecoding
