module

public import ListDecoding.ScoreOffsetLaw
public import CslibFrontier.Probability.PMF.EventBind

/-! The joint good-shell and accurate-count event of A.69, on its actual finite tape. -/

@[expose] public section

namespace ListDecoding

open MeasureTheory Metric
open scoped ENNReal

/-- The exact first-stage component enumeration determined by the offset block. -/
def scoreScheduledComponents (p : ScoreSamplerParameters) (width : ℕ)
    (lowBall : ℕ → ℚ × QPoint p.dimension) (estimate : ℕ → QPoint p.dimension → ℚ)
    (offset : List Bool) : List (LevelMixtureComponent p.dimension) :=
  (List.range p.levels).flatMap fun i =>
    scoreLevelComponents p width (i + 1) (lowBall (i + 1)) (estimate (i + 1))
      (scoreOffsetTape width offset i)

/-- Slot zero is assigned to the baseline. Other indices follow the executable ordering. -/
def scoreCountSlot {m : ℕ} (idx : Option (Fin m)) : ℕ :=
  idx.elim 0 (·.val + 1)

theorem scoreCountSlot_lt {m slots : ℕ} (h : 1 + m ≤ slots) (idx : Option (Fin m)) :
    scoreCountSlot idx < slots := by
  cases idx with
  | none => change 0 < slots; omega
  | some i => have hi := i.isLt; change i.val + 1 < slots; omega

/-- The test parameters and count tape slices are the ones used by `runScoreSampler`. -/
def scoreCountTapesAccurate {k : ℕ} {State : Type}
    (M : Turing.MultiTapePTM k Bool State Unit) (p : ScoreSamplerParameters)
    (width clock : ℕ) (lowBall : ℕ → ℚ × QPoint p.dimension)
    (estimate : ℕ → QPoint p.dimension → ℚ) (offset counts : List Bool) : Prop :=
  let components := scoreScheduledComponents p width lowBall estimate offset
  ∀ idx : Option (Fin components.length),
    let component := idx.elim (scoreBaseComponent p) (fun i => components[i.val])
    scoreCountAccurate M p component.reply (scoreOffsetTape clock counts (scoreCountSlot idx))

/-- The two initial tape intervals are independent. Conditioning on the offsets fixes all
membership oracles before the count replays use the second interval. -/
noncomputable def scoreSamplerFirstLaw (offsetBudget countBudget : ℕ) : PMF (List Bool × List Bool) :=
  (MaxCut.coins offsetBudget).bind fun offset =>
    (MaxCut.coins countBudget).map fun counts => (offset, counts)

theorem scoreSamplerFirstLaw_eq (offsetBudget countBudget : ℕ) :
    scoreSamplerFirstLaw offsetBudget countBudget =
      (MaxCut.coins (offsetBudget + countBudget)).map
        (fun bits => (bits.take offsetBudget, bits.drop offsetBudget)) :=
  (mapCoins_split offsetBudget countBudget Prod.mk).symm

/-- Both the actual offsets and all decoded counts are good except with the allocated
overall failure probability. -/
theorem scoreSampler_firstStage_failure_le {kc : ℕ} {State : Type}
    (count : Turing.MultiTapePTM kc Bool State Unit) (p : ScoreSamplerParameters)
    (hd : 0 < p.dimension) (hε : 0 < p.epsilon) (hε₁ : p.epsilon ≤ 1)
    (hρ : 1 ≤ p.radius) (hη : 0 < p.tolerance) (Cs cs Cc cc : ℕ)
    (lowBall : ℕ → ℚ × QPoint p.dimension) (deficit : ℕ → Vec p.dimension → ℝ)
    (estimate : ℕ → QPoint p.dimension → ℚ)
    (hNonneg : ∀ k, 0 ≤ (lowBall k).1)
    (hcont : ∀ i < p.levels, Continuous (deficit (i + 1)))
    (hconv : ∀ i < p.levels, ∀ t, Convex ℝ {x | deficit (i + 1) x ≤ t})
    (hLow : ∀ i < p.levels, closedBall (ofRat (lowBall (i + 1)).2) ((p.tolerance : ℝ) / 2) ⊆
      scoreGlobalBody p (deficit (i + 1)) (((lowBall (i + 1)).1 : ℝ) + 1 / 16))
    (hEstimate : ∀ i < p.levels, ∀ x : QPoint p.dimension, ofRat x ∈ closedBall 0 (p.radius : ℝ) →
      |(estimate (i + 1) (fun l => nearestMesh (p.queryMesh (p.offsetWidth Cs cs Cc cc)) (x l)) : ℝ) -
        deficit (i + 1) (ofRat x)| ≤ (offsetMesh (p.offsetWidth Cs cs Cc cc) : ℝ))
    (hCount :
      let ζ := p.zeta / 2
      let β₀ := p.failureBudget / (2 * p.maxCalls)
      let input := Cited.hkmnCountBits p.grid ζ β₀
      let clock := Cc * (Cited.hkmnCountSize p.grid ζ β₀ + input.length) ^ cc
      ∀ (K₁ K₂ : Set (Vec p.grid.dimension)) (O : Set (List Bool)),
        Cited.HKMNBodyPromise p.grid (Cited.hkmnShellTolerance Cc cc p.grid) K₁ K₂ →
        Cited.HKMNMembershipOracle K₁ K₂ O →
        (Cited.hkmnLaw count input O clock (Encoding.encRat 0)).toOuterMeasure
          {w | ¬ ∃ q, w = Encoding.encRat q ∧ relativeCountGood ζ (Cited.hkmnAcceptedGrid p.grid O).ncard q}
          ≤ ENNReal.ofReal β₀) :
    let width := p.offsetWidth Cs cs Cc cc
    let clock := countClock Cc cc p.grid (p.zeta / 2) (p.failureBudget / (2 * p.maxCalls))
    let slots := ⌈p.maxCalls⌉₊
    ((scoreSamplerFirstLaw (p.levels * width) (slots * clock)).toOuterMeasure
      {bits | ¬ (scoreOffsetsAccurate p Cs cs Cc cc lowBall deficit bits.1 ∧
        scoreCountTapesAccurate count p width clock lowBall estimate bits.1 bits.2)}).toReal
      ≤ (p.failureBudget : ℝ) := by
  classical
  intro width clock slots
  obtain ⟨hp, _⟩ := scoreSamplerGrid_valid p hd hε hε₁ hρ hη
  let pre : Set (List Bool) := {bits | scoreOffsetsAccurate p Cs cs Cc cc lowBall deficit bits}
  let failure : Set (List Bool × List Bool) := {bits | ¬
    (scoreOffsetsAccurate p Cs cs Cc cc lowBall deficit bits.1 ∧
      scoreCountTapesAccurate count p width clock lowBall estimate bits.1 bits.2)}
  have hβ : 0 ≤ (p.failureBudget : ℝ) := by
    exact_mod_cast (scoreSampler_failureBudget_bounds p hp hε hρ).1.le
  have hpre : ((MaxCut.coins (p.levels * width)).toOuterMeasure preᶜ).toReal ≤
      (p.failureBudget : ℝ) / 2 :=
    scoreSampler_offsetTapes_failure_le p hp hε hρ Cs cs Cc cc lowBall deficit
      (fun i _ => hNonneg (i + 1)) hcont
  change ((scoreSamplerFirstLaw (p.levels * width) (slots * clock)).toOuterMeasure failure).toReal ≤ _
  unfold scoreSamplerFirstLaw
  apply (Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le _ _ pre failure
    (show 0 ≤ (p.failureBudget : ℝ) / 2 by positivity) ?_).trans
    (by linarith only [hpre])
  intro off _ hoff
  let components := scoreScheduledComponents p width lowBall estimate off
  let J := Option (Fin components.length)
  let component (idx : J) := idx.elim (scoreBaseComponent p) (fun i => components[i.val])
  have hnum := scoreLevels_countCalls_le_rat p width lowBall estimate (scoreOffsetTape width off) hε hNonneg
  change ((1 + components.length : ℕ) : ℚ) ≤ p.maxCalls at hnum
  have hJ : (Fintype.card J : ℚ) ≤ p.maxCalls := by
    simpa only [J, Fintype.card_option, Fintype.card_fin, Nat.succ_eq_add_one, Nat.add_comm] using hnum
  have hs : 1 + components.length ≤ slots := by
    exact_mod_cast hnum.trans (Nat.le_ceil p.maxCalls)
  let whereInTape (idx : J) : Fin slots := ⟨scoreCountSlot idx, scoreCountSlot_lt hs idx⟩
  have hgood : scoreOffsetsAccurate p Cs cs Cc cc lowBall deficit off := hoff
  have hprom := scoreSampler_allComponentPromises p hd hε hε₁ hρ hη Cs cs Cc cc
    lowBall deficit estimate (scoreOffsetTape width off) hcont hconv hLow hEstimate
    (fun i hi j hj => hgood i hi j (by rwa [scoreLevelComponents_length] at hj))
  let K₁ (idx : J) : Set (Vec p.dimension) := Classical.choose (hprom idx)
  let K₂ (idx : J) : Set (Vec p.dimension) := Classical.choose (Classical.choose_spec (hprom idx))
  have hbody (idx : J) := (Classical.choose_spec (Classical.choose_spec (hprom idx))).2.1
  have horacle (idx : J) := (Classical.choose_spec (Classical.choose_spec (hprom idx))).2.2.1
  have hrelative := scoreSampler_countTapes_failure_le count p hp hε hε₁ hρ Cc cc slots whereInTape
    (fun idx => (component idx).reply) hJ K₁ K₂ hbody horacle
    (fun idx => hCount (K₁ idx) (K₂ idx) _ (hbody idx) (horacle idx))
  rw [PMF.toOuterMeasure_map_apply]
  change ((MaxCut.coins (slots * clock)).toOuterMeasure
    {tape | ¬ (scoreOffsetsAccurate p Cs cs Cc cc lowBall deficit off ∧
      scoreCountTapesAccurate count p width clock lowBall estimate off tape)}).toReal ≤ _
  simpa only [hgood, true_and, scoreCountTapesAccurate, not_forall, scoreOffsetTape] using hrelative

/-- The executable score sampler is the first-stage law followed by independent draw
and convex-body sample tapes of the specified lengths. -/
theorem scoreSampler_law_from_firstStage {ks kc : ℕ} {SampleState CountState : Type}
    (sample : Turing.MultiTapePTM ks Bool SampleState Unit)
    (count : Turing.MultiTapePTM kc Bool CountState Unit)
    (p : ScoreSamplerParameters) (width slots countWidth q sampleWidth : ℕ)
    (lowBall : ℕ → ℚ × QPoint p.dimension) (estimate : ℕ → QPoint p.dimension → ℚ) :
    let a := p.levels * width
    let b := slots * countWidth
    let draw (offset counts fresh : List Bool) := runScoreSampler sample count p width q lowBall estimate
      (scoreOffsetTape width offset) (scoreOffsetTape countWidth counts) fresh
    (MaxCut.coins (a + (b + (q + sampleWidth)))).map (fun bits =>
      draw (bits.take a) ((bits.drop a).take b) ((bits.drop a).drop b)) =
      (scoreSamplerFirstLaw a b).bind fun bits =>
        (MaxCut.coins (q + sampleWidth)).map (draw bits.1 bits.2) := by
  intro a b draw
  rw [mapCoins_split a (b + (q + sampleWidth))
    (fun offset rest => draw offset (rest.take b) (rest.drop b))]
  simp_rw [mapCoins_split b (q + sampleWidth), scoreSamplerFirstLaw, PMF.bind_bind, PMF.bind_map,
    Function.comp_def]

end ListDecoding
