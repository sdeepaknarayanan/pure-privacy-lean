module

public import ListDecoding.ScoreDensity

/-! Pointwise comparison of the executable A.69 sampler with its finite ideal law. -/

@[expose] public section

namespace ListDecoding

open MeasureTheory Metric Set
open scoped ENNReal BigOperators

/-- The exact atomwise bit condition for categorical selection from the decoded weights. -/
def ScoreDrawWidthAdequate {m : ℕ} (q : ℕ) (ζ : ℚ) (baseline : ℚ) (weights : Fin m → ℚ) : Prop :=
  ∀ i : Option (Fin m), (m + 1) * (2 ^ q : ℝ)⁻¹ ≤
    ((ζ : ℝ) / 4) * MaxCut.idealAtom (categoricalLower baseline weights) i / 16

private theorem scoreCategorical_bounds {m : ℕ} (q : ℕ) {ζ baseline : ℚ} {weights : Fin m → ℚ}
    (hζ : 0 < (ζ : ℝ)) (hζ₁ : (ζ : ℝ) ≤ 1) (hb : 0 < baseline) (hw : ∀ i, 0 ≤ weights i)
    (hWidth : ScoreDrawWidthAdequate q ζ baseline weights) (idx : Option (Fin m)) :
    ScoreMixture.ExpBounds ((ζ : ℝ) / 4) ((ζ : ℝ) / 4)
      (((MaxCut.coins q).map (finiteCategorical q baseline weights)) idx).toReal
      ((idx.elim (baseline : ℝ) (fun i => (weights i : ℝ))) /
        ∑ i : Option (Fin m), i.elim (baseline : ℝ) (fun i => (weights i : ℝ))) := by
  let p₀ : ℝ := (m + 1) * (2 ^ q : ℝ)⁻¹ * 16 / ((ζ : ℝ) / 4)
  have h₀ : 0 ≤ p₀ := by dsimp [p₀]; positivity
  have hA : ∀ i, p₀ ≤ MaxCut.idealAtom (categoricalLower baseline weights) i := by
    intro i
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (ζ : ℝ) / 4)).2
    have h := hWidth i
    linarith only [h, show (ζ : ℝ) / 4 * MaxCut.idealAtom (categoricalLower baseline weights) i =
      MaxCut.idealAtom (categoricalLower baseline weights) i * ((ζ : ℝ) / 4) by ring]
  have hBits : (m + 1) * (2 ^ q : ℝ)⁻¹ ≤ ((ζ : ℝ) / 4) * p₀ / 16 := by
    apply le_of_eq
    dsimp [p₀]
    field_simp
  have h := finiteCategorical_envelope q hb hw h₀ hA
    (show 0 ≤ (ζ : ℝ) / 4 by positivity) (show (ζ : ℝ) / 4 ≤ 1 by linarith) hBits idx
  have hden : (categoricalTotal baseline weights : ℝ) = ∑ i : Option (Fin m),
      i.elim (baseline : ℝ) (fun i => (weights i : ℝ)) := by
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, categoricalTotal_eq,
      Rat.cast_add, Rat.cast_sum]
  have heq : MaxCut.idealAtom (categoricalLower baseline weights) idx =
      ((idx.elim (baseline : ℝ) (fun i => (weights i : ℝ))) /
        ∑ i : Option (Fin m), i.elim (baseline : ℝ) (fun i => (weights i : ℝ))) := by
    cases idx with
    | none => exact (categorical_ideal_baseline hb hw).trans (by rw [hden]; rfl)
    | some i =>
      change (categoricalLower baseline weights i : ℝ) = _
      unfold categoricalLower
      simp only [Rat.cast_div, hden, Option.elim_some]
  rw [← heq]
  exact h

/-- The checked weights of the exact count tape, with the same default as the executable. -/
def scoreTapeWeight {kc : ℕ} {C : Type}
    (count : Turing.MultiTapePTM kc Bool C Unit) {p : ScoreSamplerParameters}
    (s : ScoreDensitySchedule p) (clock : ℕ) (counts : List Bool) (idx : s.Index) : ℚ :=
  (levelMixtureWeight count p.grid (p.zeta / 2) (p.failureBudget / (2 * p.maxCalls))
    (s.component idx) (scoreOffsetTape clock counts (scoreCountSlot idx))).getD 0

/-- The A.9 pointwise guarantee in the notation of the exact replay. -/
def ScoreSamplingCorrect {ks : ℕ} {S : Type} (sample : Turing.MultiTapePTM ks Bool S Unit)
    (p : ScoreSamplerParameters) (Cs cs : ℕ) : Prop :=
  ∀ (K₁ K₂ : Set (Vec p.grid.dimension)) (O : Set (List Bool)),
    Cited.HKMNBodyPromise p.grid (Cited.hkmnShellTolerance Cs cs p.grid) K₁ K₂ →
    Cited.HKMNMembershipOracle K₁ K₂ O →
    let G := Cited.hkmnAcceptedGrid p.grid O
    let law := Cited.hkmnLaw sample (Cited.hkmnGridBits p.grid) O
      (sampleClock Cs cs p.grid) (hkmnLatticeWord (d := p.grid.dimension) 0)
    (∀ w ∈ law.support, ∃ z ∈ G, w = hkmnLatticeWord z) ∧
    ∀ z ∈ G, ENNReal.ofReal ((1 - (p.grid.meshAccuracy : ℝ)) / (G.ncard : ℝ)) ≤ law (hkmnLatticeWord z) ∧
      law (hkmnLatticeWord z) ≤ ENNReal.ofReal ((1 + (p.grid.meshAccuracy : ℝ)) / (G.ncard : ℝ))

/-- The A.10 relative count guarantee in the notation of the exact replay. -/
def ScoreCountingCorrect {kc : ℕ} {C : Type} (count : Turing.MultiTapePTM kc Bool C Unit)
    (p : ScoreSamplerParameters) (Cc cc : ℕ) : Prop :=
  let ζ := p.zeta / 2
  let β₀ := p.failureBudget / (2 * p.maxCalls)
  let input := Cited.hkmnCountBits p.grid ζ β₀
  let clock := Cc * (Cited.hkmnCountSize p.grid ζ β₀ + input.length) ^ cc
  ∀ (K₁ K₂ : Set (Vec p.grid.dimension)) (O : Set (List Bool)),
    Cited.HKMNBodyPromise p.grid (Cited.hkmnShellTolerance Cc cc p.grid) K₁ K₂ →
    Cited.HKMNMembershipOracle K₁ K₂ O →
    (Cited.hkmnLaw count input O clock (Encoding.encRat 0)).toOuterMeasure
      {w | ¬ ∃ q, w = Encoding.encRat q ∧ relativeCountGood ζ (Cited.hkmnAcceptedGrid p.grid O).ncard q}
      ≤ ENNReal.ofReal β₀

private theorem outputFilter_apply {d : ℕ} (P : PMF (Option (QPoint d))) (gate : QPoint d → Bool)
    (hP : ∀ y ∈ P.support, ∃ x, y = some x ∧ gate x = true)
    {x : QPoint d} (hx : gate x = true) :
    (P.map (fun y => (y.filter gate).getD 0)) x = P (some x) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (some x)]
  · simp [Option.filter, hx]
  · intro y hy
    by_cases hys : y ∈ P.support
    · obtain ⟨z, rfl, hz⟩ := hP y hys
      have he : x ≠ z := fun he => hy (congrArg some he.symm)
      simp [Option.filter, hz, he]
    · simp [(P.apply_eq_zero_iff y).mpr hys]

theorem scoreGrid_inBall (p : ScoreSamplerParameters) (hp : p.grid.Valid) (hρ₀ : 0 ≤ p.radius)
    {z : QPoint p.grid.dimension} (hz : z ∈ levelMixtureGrid p.grid hp p.radius) :
    ofRat z ∈ closedBall (0 : Vec p.dimension) (p.radius : ℝ) := by
  have h := (mem_levelMixtureGrid_iff p.grid hp p.radius hρ₀ z).1 hz
  rw [inLevelMixtureGrid, decide_eq_true_eq] at h
  apply mem_closedBall_zero_iff.mpr
  have hρR : 0 ≤ (p.radius : ℝ) := by exact_mod_cast hρ₀
  apply (sq_le_sq₀ (norm_nonneg _) hρR).1
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ i : Fin p.grid.dimension, (z i : ℝ) ^ 2) ≤ (p.radius : ℝ) ^ 2
  exact_mod_cast h.1

/-- Conditional A.69 comparison on one fixed good offset and count block. -/
theorem scoreSampler_conditional_bounds {ks kc : ℕ} {S C : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    (p : ScoreSamplerParameters) (hp : p.grid.Valid)
    (hε : 0 < p.epsilon) (hε₁ : p.epsilon ≤ 1) (hρ : 1 ≤ p.radius)
    (Cs cs Cc cc q clock : ℕ) (s : ScoreDensitySchedule p) (counts : List Bool)
    (deficit : ℕ → Vec p.dimension → ℝ)
    (hLowMin : ∀ i < p.levels, ∀ x : Vec p.dimension, x ∈ closedBall 0 (p.radius : ℝ) →
      ((s.lowBall (i + 1)).1 : ℝ) ≤ deficit (i + 1) x + 1 / 32)
    (hEstimateCap : ∀ k x, s.estimate k x ≤ p.cap k)
    (hEstimate : ∀ i < p.levels, ∀ x : QPoint p.dimension, ofRat x ∈ closedBall 0 (p.radius : ℝ) →
      |(s.roundedEstimate i x : ℝ) - deficit (i + 1) (ofRat x)| ≤ (offsetMesh s.width : ℝ))
    (hmesh : (p.grid.meshAccuracy : ℝ) ≤ (p.zeta : ℝ) / 4)
    (hOracle : ∀ idx, ScoreComponentPromises p Cs cs Cc cc (s.component idx))
    (hCounts : scoreCountTapesAccurate count p s.width clock s.lowBall s.estimate s.offset counts)
    (hSample : ScoreSamplingCorrect sample p Cs cs)
    (hWidth : ScoreDrawWidthAdequate q p.zeta (scoreTapeWeight count s clock counts none)
      (fun i => scoreTapeWeight count s clock counts (some i)))
    {x : QPoint p.grid.dimension} (hx : x ∈ levelMixtureGrid p.grid hp p.radius) :
    let ideal := ScoreDensitySchedule.idealDensity p deficit
    ScoreMixture.ExpBounds (6 * (p.zeta : ℝ)) (6 * (p.zeta : ℝ))
      (((MaxCut.coins (q + sampleClock Cs cs p.grid)).map
        (runScoreSampler sample count p s.width q s.lowBall s.estimate
          (scoreOffsetTape s.width s.offset) (scoreOffsetTape clock counts))) x).toReal
      (ideal x / ∑ z ∈ levelMixtureGrid p.grid hp p.radius, ideal z) := by
  classical
  intro ideal
  let I := s.Index
  let coeff (idx : I) := s.idealCoefficient idx
  let N (idx : I) : ℕ := (s.accepted hp idx).card
  let w (idx : I) := scoreTapeWeight count s clock counts idx
  let weights (i : Fin s.components.length) := w (some i)
  let W (idx : I) : ℝ := coeff idx * N idx
  let localMass (idx : I) : ℝ := if x ∈ s.accepted hp idx then 1 / (N idx : ℝ) else 0
  let ζ : ℝ := p.zeta
  let sampleTime := sampleClock Cs cs p.grid
  have hζ : 0 < ζ := by
    change 0 < (p.zeta : ℝ)
    exact_mod_cast (div_pos hε (by norm_num) : (0 : ℚ) < p.epsilon / 32)
  have hζ₁ : ζ ≤ 1 := by
    have h : p.zeta ≤ 1 := by unfold ScoreSamplerParameters.zeta; linarith
    change (p.zeta : ℝ) ≤ 1
    exact_mod_cast h
  have hρ₀ : 0 ≤ p.radius := zero_le_one.trans hρ
  have hxGate : inLevelMixtureGrid p.grid p.radius x = true :=
    (mem_levelMixtureGrid_iff p.grid hp p.radius hρ₀ x).1 hx
  have hN (idx : I) : 0 < N idx := by
    obtain ⟨K₁, K₂, hbody, _, horacle, _⟩ := hOracle idx
    have h := acceptedCount_pos p.grid hp hbody horacle
    rwa [s.accepted_card hp hρ idx] at h
  have hcoeff (idx : I) : 0 < coeff idx := s.idealCoefficient_pos hε idx
  have hW (idx : I) : 0 < W idx := mul_pos (hcoeff idx) (Nat.cast_pos.mpr (hN idx))
  have hWsum : 0 < ∑ idx : I, W idx := Finset.sum_pos (fun idx _ => hW idx) Finset.univ_nonempty
  have hLocal (idx : I) : 0 ≤ localMass idx := by dsimp [localMass]; split <;> positivity
  have hApprox (idx : I) :
      levelMixtureWeight count p.grid (p.zeta / 2) (p.failureBudget / (2 * p.maxCalls))
        (s.component idx) (scoreOffsetTape clock counts (scoreCountSlot idx)) = some (w idx) ∧
      0 < w idx ∧ ScoreMixture.ExpBounds (ζ + ζ / 8) (ζ + ζ / 8) (w idx : ℝ) (W idx) := by
    obtain ⟨n, hdecode, hcount⟩ := hCounts idx
    change checkedCountHKMN count p.grid (s.component idx).reply (p.zeta / 2)
      (p.failureBudget / (2 * p.maxCalls)) (scoreOffsetTape clock counts (scoreCountSlot idx)) = some n at hdecode
    change relativeCountGood (p.zeta / 2)
      (Cited.hkmnAcceptedGrid p.grid {w | (s.component idx).reply w = true}).ncard n at hcount
    rw [s.accepted_card hp hρ idx] at hcount
    have hNreal : (0 : ℝ) < N idx := Nat.cast_pos.mpr (hN idx)
    have hζhalf : ((p.zeta / 2 : ℚ) : ℝ) = ζ / 2 := by dsimp [ζ]; push_cast; rfl
    have hnR : (0 : ℝ) < n := (mul_pos (by linarith : 0 < 1 - ζ / 2) hNreal).trans_le
      (by simpa only [relativeCountGood, hζhalf] using hcount.1)
    have hn : 0 < n := by exact_mod_cast hnR
    have hweight : levelMixtureWeight count p.grid (p.zeta / 2) (p.failureBudget / (2 * p.maxCalls))
        (s.component idx) (scoreOffsetTape clock counts (scoreCountSlot idx)) =
        some ((s.component idx).coefficient * n) := by
      unfold levelMixtureWeight
      rw [hdecode]
      change (if n < 0 then none else some ((s.component idx).coefficient * n)) = _
      rw [ite_eq_right hn.not_gt]
    have hw : w idx = (s.component idx).coefficient * n := by
      dsimp only [w, scoreTapeWeight]
      rw [hweight]
      rfl
    have hc := s.coefficient_bounds hε hε₁ idx
    have ht := ScoreMixture.relative_bounds (show 0 ≤ ζ / 2 by positivity)
      (show ζ / 2 ≤ 1 / 2 by linarith) hNreal.le
      (by simpa only [relativeCountGood, hζhalf] using hcount.1)
      (by simpa only [relativeCountGood, hζhalf] using hcount.2)
    have he := ht.mul hc hNreal.le (hcoeff idx).le
    have himp : ScoreMixture.ExpBounds (ζ + ζ / 8) (ζ + ζ / 8) (w idx : ℝ) (W idx) := by
      rw [hw, Rat.cast_mul]
      simpa only [W, coeff, mul_comm (n : ℝ), mul_comm (N idx : ℝ), show 2 * (ζ / 2) = ζ by ring] using he
    have hwR : (0 : ℝ) < w idx := (mul_pos (Real.exp_pos _) (hW idx)).trans_le himp.1
    exact ⟨hweight.trans (congrArg some hw.symm), by exact_mod_cast hwR, himp⟩
  have hbase : 0 < w none := (hApprox none).2.1
  have hweights (i : Fin s.components.length) : 0 ≤ weights i := (hApprox (some i)).2.1.le
  have hCat := scoreCategorical_bounds q hζ hζ₁ hbase hweights hWidth
  let localLaw (idx : I) := Cited.hkmnLaw sample (Cited.hkmnGridBits p.grid)
    {word | (s.component idx).reply word = true} sampleTime (hkmnLatticeWord (d := p.grid.dimension) 0)
  have hLocalRaw (idx : I) :
      (∀ word ∈ (localLaw idx).support,
        ∃ z ∈ Cited.hkmnAcceptedGrid p.grid {word | (s.component idx).reply word = true},
          word = hkmnLatticeWord z) ∧
      ∀ z ∈ Cited.hkmnAcceptedGrid p.grid {word | (s.component idx).reply word = true},
        ENNReal.ofReal ((1 - (p.grid.meshAccuracy : ℝ)) / (N idx : ℝ)) ≤ localLaw idx (hkmnLatticeWord z) ∧
          localLaw idx (hkmnLatticeWord z) ≤ ENNReal.ofReal ((1 + (p.grid.meshAccuracy : ℝ)) / (N idx : ℝ)) := by
    obtain ⟨K₁, K₂, hbody, _, horacle, _⟩ := hOracle idx
    have h := hSample K₁ K₂ _ hbody horacle
    dsimp only [ScoreSamplingCorrect] at h
    rw [s.accepted_card hp hρ idx] at h
    exact h
  let translate (idx : I) : List Bool → Option (QPoint p.grid.dimension) :=
    translateHKMNWord p.grid.mesh (s.component idx).center
  have hLocalBound (idx : I) :
      ScoreMixture.ExpBounds (2 * (p.grid.meshAccuracy : ℝ)) (2 * (p.grid.meshAccuracy : ℝ))
        (((localLaw idx).map (translate idx)) (some x)).toReal (localMass idx) := by
    have hγ : (p.grid.meshAccuracy : ℝ) ≤ 1 / 2 := by linarith
    have hraw := (hLocalRaw idx).2
    have h := translatedSampler_exp_bounds sample p.grid hp (s.component idx).reply
      (s.component idx).center sampleTime hγ (hLocalRaw idx).1
      (fun z hz => by rw [s.accepted_card hp hρ idx]; exact hraw z hz) x
    let accepted := Cited.hkmnAcceptedGrid p.grid {w | (s.component idx).reply w = true}
    let center : QPoint p.grid.dimension := (s.component idx).center
    let localPoint : (Fin p.grid.dimension → ℤ) → QPoint p.grid.dimension :=
      fun z i => center i + p.grid.mesh * (z i : ℚ)
    let P : PMF (Option (QPoint p.grid.dimension)) := (MaxCut.coins sampleTime).map
      (sampleHKMNTranslated sample p.grid (s.component idx).reply center)
    have hP : P = (localLaw idx).map (translate idx) :=
      sampleHKMNTranslated_law sample p.grid (s.component idx).reply center sampleTime
    have hc : (if x ∈ localPoint '' accepted then 1 / (accepted.ncard : ℝ) else 0) = localMass idx := by
      have hacc : localPoint '' accepted = (s.accepted hp idx : Set (QPoint p.grid.dimension)) :=
        s.accepted_eq hp hρ idx
      have hcard : accepted.ncard = N idx := s.accepted_card hp hρ idx
      rw [hacc, hcard]
      by_cases hx : x ∈ s.accepted hp idx <;> simp [localMass, hx]
    change ScoreMixture.ExpBounds _ _ (P (some x)).toReal
      (if x ∈ localPoint '' accepted then 1 / (accepted.ncard : ℝ) else 0) at h
    rw [hP, hc] at h
    exact h
  have hIdealPos (z : QPoint p.grid.dimension) : 0 < ideal z :=
    ScoreDensitySchedule.idealDensity_pos (p := p) hε deficit z
  have hIdealSum : 0 < ∑ z ∈ levelMixtureGrid p.grid hp p.radius, ideal z :=
    Finset.sum_pos (fun z _ => hIdealPos z) ⟨x, hx⟩
  have hRoundDensity (z : QPoint p.grid.dimension) (hz : z ∈ levelMixtureGrid p.grid hp p.radius) :=
    s.roundedDensity_bounds hp hε deficit hz (fun i hi => hLowMin i hi _ (scoreGrid_inBall p hp hρ₀ hz))
      (fun i _ => hEstimateCap (i + 1) _) (fun i hi => hEstimate i hi z (scoreGrid_inBall p hp hρ₀ hz))
  have hRoundSum := ScoreMixture.normalized_bounds hRoundDensity hIdealSum hx (hIdealPos x).le
  have hNumerator : ∑ idx : I, W idx * localMass idx = s.roundedDensity hp x := by
    apply Finset.sum_congr rfl
    intro idx _
    by_cases hacc : x ∈ s.accepted hp idx
    · simp only [W, localMass, hacc, ite_true]
      field_simp [(Nat.cast_pos.mpr (hN idx) : (0 : ℝ) < N idx).ne']
      rfl
    · simp [localMass, hacc]
  have hRound : ScoreMixture.ExpBounds (3 * ζ) (3 * ζ)
      ((∑ idx : I, W idx * localMass idx) / ∑ idx : I, W idx)
      (ideal x / ∑ z ∈ levelMixtureGrid p.grid hp p.radius, ideal z) := by
    rw [hNumerator, ← s.roundedDensity_total hp]
    convert hRoundSum using 1 <;> dsimp [ζ] <;> ring
  have hIdeal : 0 ≤ ideal x / ∑ z ∈ levelMixtureGrid p.grid hp p.radius, ideal z :=
    div_nonneg (hIdealPos x).le hIdealSum.le
  have hMix := chooseLevelMixture_bounds sample p.grid s.component q sampleTime (w none) weights
    (some x) ζ (p.grid.meshAccuracy : ℝ) hmesh W localMass _ hIdeal
    (fun idx => (hW idx).le) hWsum hLocal hRound
    (fun idx => by cases idx <;> exact (hApprox _).2.2) hCat hLocalBound
  let P := (MaxCut.coins (q + sampleTime)).map
    (chooseLevelMixture sample p.grid s.component q (w none) weights)
  have hSupport (out : Option (QPoint p.grid.dimension)) (hout : out ∈ P.support) :
      ∃ z, out = some z ∧ inLevelMixtureGrid p.grid p.radius z = true := by
    have hP := chooseLevelMixture_law sample p.grid s.component q sampleTime (w none) weights
    change out ∈ ((MaxCut.coins (q + sampleTime)).map
      (chooseLevelMixture sample p.grid s.component q (w none) weights)).support at hout
    rw [hP] at hout
    obtain ⟨idx, _, hf⟩ := (PMF.mem_support_bind_iff _ _ _).mp hout
    obtain ⟨word, hword, hout⟩ := (PMF.mem_support_map_iff _ _ _).mp hf
    obtain ⟨z, hz, he⟩ := (hLocalRaw idx).1 word hword
    subst word
    rw [translateHKMNWord_lattice] at hout
    let center : QPoint p.grid.dimension := (s.component idx).center
    refine ⟨fun l => center l + p.grid.mesh * (z l : ℚ), hout.symm, ?_⟩
    obtain ⟨_, _, _, _, _, hgate⟩ := hOracle idx
    exact hgate z hz
  have hrun := runLevelMixture_of_weights sample count p.grid p.radius (p.zeta / 2)
    (p.failureBudget / (2 * p.maxCalls)) s.component
    (fun idx => scoreOffsetTape clock counts (scoreCountSlot idx)) q
  let run : List Bool → QPoint p.grid.dimension :=
    runScoreSampler sample count p s.width q s.lowBall s.estimate
      (scoreOffsetTape s.width s.offset) (scoreOffsetTape clock counts)
  have hEq : (MaxCut.coins (q + sampleTime)).map run =
        P.map (fun out => (out.filter (inLevelMixtureGrid p.grid p.radius)).getD 0) := by
    dsimp only [P]
    rw [PMF.map_comp]
    congr 1
    funext tape
    exact hrun tape hbase weights (hApprox none).1 (fun idx => (hApprox (some idx)).1)
  change ScoreMixture.ExpBounds _ _ (((MaxCut.coins (q + sampleTime)).map run) x).toReal _
  rw [hEq, outputFilter_apply P _ hSupport hxGate]
  exact hMix

end ListDecoding
