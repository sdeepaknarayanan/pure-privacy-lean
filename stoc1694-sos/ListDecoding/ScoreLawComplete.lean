module

public import ListDecoding.ScoreLaw

/-! The unconditional pointwise comparison and pure-privacy consequence of A.69. -/

@[expose] public section

namespace ListDecoding

open MeasureTheory Metric Set
open scoped ENNReal BigOperators

/-- Conditional width requirements for the exact weights on all good first-stage outcomes. -/
def ScoreSamplerWidthCorrect {kc : ℕ} {C : Type}
    (count : Turing.MultiTapePTM kc Bool C Unit) (p : ScoreSamplerParameters)
    (Cs cs Cc cc q : ℕ) (lowBall : ℕ → ℚ × QPoint p.dimension)
    (estimate : ℕ → QPoint p.dimension → ℚ) (deficit : ℕ → Vec p.dimension → ℝ) : Prop :=
  let width := p.offsetWidth Cs cs Cc cc
  let clock := countClock Cc cc p.grid (p.zeta / 2) (p.failureBudget / (2 * p.maxCalls))
  ∀ offset counts : List Bool,
    offset.length = p.levels * width → counts.length = ⌈p.maxCalls⌉₊ * clock →
    scoreOffsetsAccurate p Cs cs Cc cc lowBall deficit offset →
    scoreCountTapesAccurate count p width clock lowBall estimate offset counts →
    let s : ScoreDensitySchedule p := ⟨width, lowBall, estimate, offset⟩
    ScoreDrawWidthAdequate q p.zeta (scoreTapeWeight count s clock counts none)
      (fun i => scoreTapeWeight count s clock counts (some i))

/-- The law of the actual score sampler on its independent offset, count, and draw tape intervals. -/
noncomputable def scoreSamplerLaw {ks kc : ℕ} {S C : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    (p : ScoreSamplerParameters) (Cs cs Cc cc q : ℕ)
    (lowBall : ℕ → ℚ × QPoint p.dimension) (estimate : ℕ → QPoint p.dimension → ℚ) :
    PMF (QPoint p.grid.dimension) :=
  let width := p.offsetWidth Cs cs Cc cc
  let clock := countClock Cc cc p.grid (p.zeta / 2) (p.failureBudget / (2 * p.maxCalls))
  let slots := ⌈p.maxCalls⌉₊
  let a := p.levels * width
  let b := slots * clock
  (MaxCut.coins (a + (b + (q + sampleClock Cs cs p.grid)))).map fun bits =>
    runScoreSampler sample count p width q lowBall estimate
      (scoreOffsetTape width (bits.take a)) (scoreOffsetTape clock ((bits.drop a).take b))
      ((bits.drop a).drop b)

private theorem levelMixture_gridGate {ks kc m : ℕ} {S C : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    (p : Cited.HKMNGridParams) (radius ζ β₀ : ℚ)
    (component : Option (Fin m) → LevelMixtureComponent p.dimension)
    (counts : Option (Fin m) → List Bool) (q : ℕ) (tape : List Bool)
    (hzero : inLevelMixtureGrid p radius 0 = true) :
    inLevelMixtureGrid p radius (runLevelMixture sample count p radius ζ β₀ component counts q tape) = true := by
  unfold runLevelMixture
  dsimp only
  split
  · exact hzero
  · split
    · exact hzero
    · rename_i base _ _
      generalize chooseLevelMixture sample p component q base
        (fun i => (levelMixtureWeight count p ζ β₀ (component (some i)) (counts (some i))).getD 0) tape = out
      cases out with
      | none => exact hzero
      | some x =>
        cases hx : inLevelMixtureGrid p radius x <;> simp [Option.filter, hx, hzero]

theorem zero_mem_scoreGrid (p : ScoreSamplerParameters) (hp : p.grid.Valid)
    (hρ : 0 ≤ p.radius) : (0 : QPoint p.grid.dimension) ∈ levelMixtureGrid p.grid hp p.radius := by
  apply (mem_levelMixtureGrid_iff p.grid hp p.radius hρ _).2
  simp [inLevelMixtureGrid, sq_nonneg]

theorem scoreSamplerLaw_support {ks kc : ℕ} {S C : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    (p : ScoreSamplerParameters) (hp : p.grid.Valid) (hρ : 0 ≤ p.radius) (Cs cs Cc cc q : ℕ)
    (lowBall : ℕ → ℚ × QPoint p.dimension) (estimate : ℕ → QPoint p.dimension → ℚ) :
    (scoreSamplerLaw sample count p Cs cs Cc cc q lowBall estimate).support ⊆
      (levelMixtureGrid p.grid hp p.radius : Set (QPoint p.grid.dimension)) := by
  intro x hx
  unfold scoreSamplerLaw at hx
  obtain ⟨bits, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  apply (mem_levelMixtureGrid_iff p.grid hp p.radius hρ _).2
  unfold runScoreSampler
  exact levelMixture_gridGate sample count p.grid p.radius _ _ _ _ _ _
    ((mem_levelMixtureGrid_iff p.grid hp p.radius hρ _).1 (zero_mem_scoreGrid p hp hρ))

/-- Every tape gives either an explicitly validated grid point or zero. -/
theorem runScoreSampler_onGrid {ks kc : ℕ} {S C : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    (p : ScoreSamplerParameters) (hp : p.grid.Valid) (hρ : 0 ≤ p.radius)
    (width q : ℕ) (lowBall : ℕ → ℚ × QPoint p.dimension) (estimate : ℕ → QPoint p.dimension → ℚ)
    (offsetTape countTape : ℕ → List Bool) (drawTape : List Bool) :
    inLevelMixtureGrid p.grid p.radius
      (runScoreSampler sample count p width q lowBall estimate offsetTape countTape drawTape) = true := by
  unfold runScoreSampler
  exact levelMixture_gridGate sample count p.grid p.radius _ _ _ _ _ _
    ((mem_levelMixtureGrid_iff p.grid hp p.radius hρ _).1 (zero_mem_scoreGrid p hp hρ))

/-- The pointwise A.69 bound uses the exact law, all failure branches, and the public grid. -/
theorem scoreSamplerLaw_expBounds {ks kc : ℕ} {S C : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    (p : ScoreSamplerParameters) (hd : 0 < p.dimension) (hε : 0 < p.epsilon) (hε₁ : p.epsilon ≤ 1)
    (hρ : 1 ≤ p.radius) (hη : 0 < p.tolerance) (Cs cs Cc cc q : ℕ)
    (lowBall : ℕ → ℚ × QPoint p.dimension) (estimate : ℕ → QPoint p.dimension → ℚ)
    (deficit : ℕ → Vec p.dimension → ℝ)
    (hNonneg : ∀ k, 0 ≤ (lowBall k).1)
    (hcont : ∀ i < p.levels, Continuous (deficit (i + 1)))
    (hconv : ∀ i < p.levels, ∀ t, Convex ℝ {x | deficit (i + 1) x ≤ t})
    (hLow : ∀ i < p.levels, closedBall (ofRat (lowBall (i + 1)).2) ((p.tolerance : ℝ) / 2) ⊆
      scoreGlobalBody p (deficit (i + 1)) (((lowBall (i + 1)).1 : ℝ) + 1 / 16))
    (hLowMin : ∀ i < p.levels, ∀ x : Vec p.dimension, x ∈ closedBall 0 (p.radius : ℝ) →
      ((lowBall (i + 1)).1 : ℝ) ≤ deficit (i + 1) x + 1 / 32)
    (hNonnegDeficit : ∀ i < p.levels, ∀ x : Vec p.dimension, x ∈ closedBall 0 (p.radius : ℝ) →
      0 ≤ deficit (i + 1) x)
    (hEstimateCap : ∀ k x, estimate k x ≤ p.cap k)
    (hEstimate : ∀ i < p.levels, ∀ x : QPoint p.dimension, ofRat x ∈ closedBall 0 (p.radius : ℝ) →
      |(estimate (i + 1) (fun l => nearestMesh (p.queryMesh (p.offsetWidth Cs cs Cc cc)) (x l)) : ℝ) -
        deficit (i + 1) (ofRat x)| ≤ (offsetMesh (p.offsetWidth Cs cs Cc cc) : ℝ))
    (hSample : ScoreSamplingCorrect sample p Cs cs) (hCount : ScoreCountingCorrect count p Cc cc)
    (hWidth : ScoreSamplerWidthCorrect count p Cs cs Cc cc q lowBall estimate deficit)
    (hp : p.grid.Valid) {x : QPoint p.grid.dimension} (hx : x ∈ levelMixtureGrid p.grid hp p.radius) :
    let ideal := ScoreDensitySchedule.idealDensity p deficit
    ScoreMixture.ExpBounds (7 * (p.zeta : ℝ)) (7 * (p.zeta : ℝ))
      ((scoreSamplerLaw sample count p Cs cs Cc cc q lowBall estimate) x).toReal
      (ideal x / ∑ z ∈ levelMixtureGrid p.grid hp p.radius, ideal z) := by
  classical
  intro ideal
  let width := p.offsetWidth Cs cs Cc cc
  let clock := countClock Cc cc p.grid (p.zeta / 2) (p.failureBudget / (2 * p.maxCalls))
  let sampleWidth := sampleClock Cs cs p.grid
  let slots := ⌈p.maxCalls⌉₊
  let firstStage := scoreSamplerFirstLaw (p.levels * width) (slots * clock)
  let lastStage (t : List Bool × List Bool) :=
    (MaxCut.coins (q + sampleWidth)).map (runScoreSampler sample count p width q lowBall estimate
      (scoreOffsetTape width t.1) (scoreOffsetTape clock t.2))
  let good : Set (List Bool × List Bool) := {t |
    scoreOffsetsAccurate p Cs cs Cc cc lowBall deficit t.1 ∧
    scoreCountTapesAccurate count p width clock lowBall estimate t.1 t.2}
  let G := levelMixtureGrid p.grid hp p.radius
  let atom : ℝ := ideal x / ∑ z ∈ G, ideal z
  have hζQ : 0 < p.zeta := div_pos hε (by norm_num)
  have hζ : 0 ≤ (p.zeta : ℝ) := by exact_mod_cast hζQ.le
  have hζ₁ : (p.zeta : ℝ) ≤ 1 := by
    exact_mod_cast (show p.zeta ≤ 1 by unfold ScoreSamplerParameters.zeta; linarith)
  have hρ₀ : 0 ≤ p.radius := zero_le_one.trans hρ
  have hIdeal (z : QPoint p.grid.dimension) : 0 < ideal z :=
    ScoreDensitySchedule.idealDensity_pos (p := p) hε deficit z
  have hIdealSum : 0 < ∑ z ∈ G, ideal z := Finset.sum_pos (fun z _ => hIdeal z) ⟨x, hx⟩
  have hAtom : 0 ≤ atom := div_nonneg (hIdeal x).le hIdealSum.le
  have hAtom₁ : atom ≤ 1 := (div_le_one₀ hIdealSum).2
    (Finset.single_le_sum (f := ideal) (fun z _ => (hIdeal z).le) hx)
  have hbudget : (p.failureBudget : ℝ) ≤ (p.zeta : ℝ) * atom / 2 := by
    have h := scoreSampler_failureBudget_le_atom p hp hε hρ hx
      (fun z k => (k : ℝ) - deficit k (ofRat z)) (fun z hz i hi => by
        push_cast
        exact sub_le_self _ (hNonnegDeficit i hi _ (scoreGrid_inBall p hp hρ₀ hz)))
    change (p.failureBudget : ℝ) ≤ (p.zeta : ℝ) / 2 * atom at h
    linarith only [h, show (p.zeta : ℝ) * atom / 2 = (p.zeta : ℝ) / 2 * atom by ring]
  have hfailure : (firstStage.toOuterMeasure goodᶜ).toReal ≤ (p.failureBudget : ℝ) :=
    scoreSampler_firstStage_failure_le count p hd hε hε₁ hρ hη Cs cs Cc cc lowBall deficit estimate
      hNonneg hcont hconv hLow hEstimate hCount
  have hcond : ∀ t ∈ firstStage.support, t ∈ good →
      ScoreMixture.ExpBounds (6 * (p.zeta : ℝ)) (6 * (p.zeta : ℝ)) (lastStage t x).toReal atom := by
    rintro ⟨offset, counts⟩ ht hg
    obtain ⟨hOffset, hCounts⟩ := hg
    let s : ScoreDensitySchedule p := ⟨width, lowBall, estimate, offset⟩
    have hOracle : ∀ idx, ScoreComponentPromises p Cs cs Cc cc (s.component idx) :=
      scoreSampler_allComponentPromises p hd hε hε₁ hρ hη Cs cs Cc cc lowBall deficit estimate
        (scoreOffsetTape width offset) hcont hconv hLow hEstimate
        (fun i hi j hj => hOffset i hi j (by rwa [scoreLevelComponents_length] at hj))
    obtain ⟨off, hoff, hremaining⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
    obtain ⟨ct, hct, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hremaining
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj heq
    have hol : offset.length = p.levels * width := h₁ ▸ MaxCut.mem_support_coins.mp hoff
    have hcl : counts.length = slots * clock := h₂ ▸ MaxCut.mem_support_coins.mp hct
    exact scoreSampler_conditional_bounds sample count p hp hε hε₁ hρ Cs cs Cc cc q clock s counts
      deficit hLowMin hEstimateCap hEstimate (scoreMeshAccuracy_le_zeta_quarter p hd hε hε₁ hρ hη)
      hOracle hCounts hSample (hWidth offset counts hol hcl hOffset hCounts) hx
  have hLaw : scoreSamplerLaw sample count p Cs cs Cc cc q lowBall estimate = firstStage.bind lastStage :=
    scoreSampler_law_from_firstStage sample count p width slots clock q sampleWidth lowBall estimate
  rw [hLaw]
  exact levelMixture_absorb_bad_event firstStage lastStage good x hζ hζ₁ hAtom hAtom₁ hbudget hfailure hcond

/-- The A.69 grid law is purely private whenever the deficits come from the certificate score. -/
theorem certificateGridLaw_private {n d : ℕ} {ι : Type} [DecidableEq ι]
    (p : ScoreSamplerParameters) (hp : p.grid.Valid) (hε : 0 < p.epsilon) (hρ : 0 ≤ p.radius)
    (system : CertificateSystem n d p.grid.dimension ι) (hν : 0 ≤ system.ν)
    (hlevel : (p.levels : ℝ) ≤ system.inliers) (law : QData n d → PMF (QPoint p.grid.dimension))
    (hsupport : ∀ data, (law data).support ⊆ (levelMixtureGrid p.grid hp p.radius : Set (QPoint p.grid.dimension)))
    (happrox : ∀ data x, x ∈ levelMixtureGrid p.grid hp p.radius →
      let ideal := ScoreDensitySchedule.idealDensity p (fun k z => certificateDeficit system data (p.lambda : ℝ) k z)
      ScoreMixture.ExpBounds (7 * (p.zeta : ℝ)) (7 * (p.zeta : ℝ)) (law data x).toReal
        (ideal x / ∑ z ∈ levelMixtureGrid p.grid hp p.radius, ideal z)) :
    Cslib.Privacy.DifferentiallyPrivate Replacement law (p.epsilon : ℝ) 0 := by
  have hsym : Std.Symm (Replacement : QData n d → QData n d → Prop) :=
    ⟨fun _ _ ⟨j, hj⟩ => ⟨j, hj.1.symm, fun i hi => (hj.2 i hi).symm⟩⟩
  have hlam : 0 < (p.lambda : ℝ) := by
    exact_mod_cast (div_pos hε (by norm_num) : (0 : ℚ) < p.epsilon / 4)
  have hbudget : 2 * (p.lambda : ℝ) + 2 * (7 * (p.zeta : ℝ)) ≤ (p.epsilon : ℝ) := by
    have hεR : 0 < (p.epsilon : ℝ) := by exact_mod_cast hε
    unfold ScoreSamplerParameters.lambda ScoreSamplerParameters.zeta
    push_cast
    linarith
  apply ScoreMixture.private_of_shiftedScores hsym ⟨0, zero_mem_scoreGrid p hp hρ⟩
    hlam hbudget p.levels (fun data z k => certificateScore system data (p.lambda : ℝ) (ofRat z) k) law
  · intro data z _
    simpa using certificateScore_le_level system data hlam (ofRat z) 1
  · intro data neighbor hadj z _ k hk
    have ht : ((k + 2 : ℕ) : ℝ) ≤ p.levels := by exact_mod_cast Nat.succ_le_of_lt hk
    exact certificateScore_shift system hν hadj hlam (ofRat z) (k + 1) (ht.trans hlevel)
  · exact hsupport
  · exact happrox

end ListDecoding
