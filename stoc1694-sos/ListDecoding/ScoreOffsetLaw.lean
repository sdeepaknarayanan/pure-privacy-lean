module

public import ListDecoding.ScoreOraclePromises
public import CslibFrontier.Probability.PMF.Union
public import CslibFrontier.Probability.PMF.Uniform

/-! Probability of the good-shell event for the exact offset tapes of A.69. -/

@[expose] public section

namespace ListDecoding

open MeasureTheory Metric Set Turing.MultiTapeTM
open scoped ENNReal BigOperators
open Cslib.Probability.PMF (uniformOfFintype)

private theorem volume_scoreBall_le {d : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    volume (closedBall (0 : Vec d) R) ≤ ENNReal.ofReal ((2 * R) ^ d) := by
  let a : Fin d → ℝ := fun _ => -R
  let b : Fin d → ℝ := fun _ => R
  let box : Set (Vec d) := WithLp.ofLp ⁻¹' Icc a b
  have hsub : closedBall (0 : Vec d) R ⊆ box := by
    intro x hx
    have hn := mem_closedBall_zero_iff.mp hx
    change a ≤ WithLp.ofLp x ∧ WithLp.ofLp x ≤ b
    constructor <;> intro i
    · exact (abs_le.mp ((PiLp.norm_apply_le x i).trans hn)).1
    · exact (abs_le.mp ((PiLp.norm_apply_le x i).trans hn)).2
  refine (measure_mono hsub).trans_eq ?_
  dsimp only [box]
  rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi]
  simp only [a, b, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  exact (ENNReal.ofReal_pow (show 0 ≤ 2 * R by positivity) d).symm

private theorem scoreShellVolume_pos (p : ScoreSamplerParameters) (hp : p.grid.Valid)
    (Cs cs Cc cc : ℕ) : 0 < p.shellVolume Cs cs Cc cc := by
  have hd : 0 < p.dimension := hp.1
  have hr : 0 < p.grid.innerRadius := hp.2.1
  unfold ScoreSamplerParameters.shellVolume jointShellTolerance
  positivity

private theorem coinOffset_law (width : ℕ) :
    (MaxCut.coins width).map (scoreOffsetIndex width) =
      (uniformOfFintype (Fin (2 ^ width))).map Fin.val := by
  let e := Cslib.BitString.equivFin width
  unfold MaxCut.coins
  rw [PMF.map_comp, ← Cslib.Probability.PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
  congr 1
  funext bits
  change ofBits ((List.ofFn bits).take width) = (e bits).val
  rw [List.take_of_length_le (by simp)]
  exact ofBits_ofFn bits

private theorem fairOffsetWindow (width offset total : ℕ) (h : offset + width ≤ total) :
    (MaxCut.coins total).map (fun tape => (tape.drop offset).take width) = MaxCut.coins width := by
  have hoff : offset + (total - offset) = total := by omega
  have hwidth : width + (total - offset - width) = total - offset := by omega
  have hdrop := mapCoins_split offset (total - offset) (fun _ tape => tape.take width)
  rw [hoff, PMF.bind_const] at hdrop
  exact hdrop.trans (hwidth ▸ MaxCut.coins_map_take width (total - offset - width))

private theorem scoreOffset_count_budget (p : ScoreSamplerParameters) (hp : p.grid.Valid)
    (hε : 0 < p.epsilon) (hρ : 1 ≤ p.radius) (Cs cs Cc cc : ℕ) :
    (2 : ℝ) * (2 * (p.radius : ℝ)) ^ p.dimension / (p.shellVolume Cs cs Cc cc : ℝ) /
      2 ^ (p.offsetWidth Cs cs Cc cc) ≤
      (p.failureBudget : ℝ) / (2 * (p.maxCalls : ℝ)) := by
  let V := p.shellVolume Cs cs Cc cc
  let U := (2 * p.radius) ^ p.dimension
  let w := p.offsetWidth Cs cs Cc cc
  have hV : 0 < V := scoreShellVolume_pos p hp Cs cs Cc cc
  have hU : 0 < U := by dsimp [U]; positivity [zero_lt_one.trans_le hρ]
  have hβ := (scoreSampler_failureBudget_bounds p hp hε hρ).1
  have hM : 0 < p.maxCalls := zero_lt_one.trans_le (scoreSampler_maxCalls_ge_one p hε)
  have hq : 4 * p.maxCalls * U / (p.failureBudget * V) ≤ (2 : ℚ) ^ w :=
    (MaxCut.le_two_pow_clogQ _).trans (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
  have h : 2 * U / V / (2 : ℚ) ^ w ≤ p.failureBudget / (2 * p.maxCalls) := calc
    _ ≤ 2 * U / V / (4 * p.maxCalls * U / (p.failureBudget * V)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hq
    _ = _ := by field_simp; norm_num
  exact_mod_cast h

/-- Each scheduled test fails with probability at most the count call's numerical budget. -/
theorem scoreOffset_one_failure_le (p : ScoreSamplerParameters) (hp : p.grid.Valid)
    (hε : 0 < p.epsilon) (hρ : 1 ≤ p.radius) (Cs cs Cc cc : ℕ)
    (score : Vec p.dimension → ℝ) (hscore : Continuous score) (m : ℚ) (j : ℕ) :
    let width := p.offsetWidth Cs cs Cc cc
    ((MaxCut.coins width).toOuterMeasure {tape |
      ENNReal.ofReal (p.shellVolume Cs cs Cc cc : ℝ) <
        volume (scoreOffsetShell p score m j width tape)}).toReal ≤
      (p.failureBudget : ℝ) / (2 * p.maxCalls) := by
  classical
  intro w
  let Θ := closedBall (0 : Vec p.dimension) (p.radius : ℝ)
  let V : ℝ := p.shellVolume Cs cs Cc cc
  let U : ℝ := (2 * (p.radius : ℝ)) ^ p.dimension
  let base : ℝ := (m : ℝ) + 1 / 16 + (j : ℝ) / 8
  let δ : ℝ := offsetMesh w
  let bad (i : ℕ) : Prop := ENNReal.ofReal V < volume (offsetShell Θ score base δ i)
  have hV : 0 < V := by dsimp [V]; exact_mod_cast scoreShellVolume_pos p hp Cs cs Cc cc
  have hR : 0 ≤ (p.radius : ℝ) := by exact_mod_cast (zero_le_one.trans hρ)
  have hδ : 0 < δ := by dsimp [δ]; exact_mod_cast offsetMesh_pos w
  have hM := offsetShell_bad_card_le (domain := Θ)
    isClosed_closedBall.measurableSet hscore.measurable volume (2 ^ w) base δ hδ
    (ENNReal.ofReal V) (ENNReal.ofReal_pos.mpr hV) ENNReal.ofReal_ne_top
  change (((Finset.range (2 ^ w)).filter bad).card : ℝ≥0∞) ≤ _ at hM
  let A := (Finset.univ : Finset (Fin (2 ^ w))).filter fun i => bad i.val
  have hA : A.card ≤ ((Finset.range (2 ^ w)).filter bad).card := by
    refine Finset.card_le_card_of_injOn Fin.val (fun i hi => ?_) (fun i _ j _ hij => Fin.ext hij)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, (Finset.mem_filter.mp hi).2⟩
  have hvol : volume Θ ≤ ENNReal.ofReal U := volume_scoreBall_le hR
  have hUpper : (A.card : ℝ≥0∞) ≤ ENNReal.ofReal (2 * U / V) := calc
    _ ≤ (((Finset.range (2 ^ w)).filter bad).card : ℝ≥0∞) := by exact_mod_cast hA
    _ ≤ 2 * volume Θ / ENNReal.ofReal V := hM
    _ ≤ 2 * ENNReal.ofReal U / ENNReal.ofReal V := by gcongr
    _ = _ := by
      rw [ENNReal.ofReal_div_of_pos hV, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
  have hEq :
      (MaxCut.coins w).toOuterMeasure {tape | bad (scoreOffsetIndex w tape)} =
        (uniformOfFintype (Fin (2 ^ w))).toOuterMeasure {i | bad i.val} := by
    change (MaxCut.coins w).toOuterMeasure ((scoreOffsetIndex w) ⁻¹' {i | bad i}) = _
    rw [← PMF.toOuterMeasure_map_apply, coinOffset_law, PMF.toOuterMeasure_map_apply]
    rfl
  change ((MaxCut.coins w).toOuterMeasure {tape | bad (scoreOffsetIndex w tape)}).toReal ≤ _
  rw [hEq, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  change (A.card : ℝ) / (Fintype.card (Fin (2 ^ w)) : ℝ) ≤ _
  simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hA' : (A.card : ℝ) ≤ 2 * U / V := by
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hUpper
    rwa [ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at ht
  exact (div_le_div_of_nonneg_right hA' (by positivity)).trans
    (scoreOffset_count_budget p hp hε hρ Cs cs Cc cc)

/-- Offset coins for a level, using exactly the slices in `finiteStages`. -/
def scoreOffsetTape (width : ℕ) (bits : List Bool) (i : ℕ) : List Bool :=
  (bits.drop (i * width)).take width

/-- Every threshold in the actual list of level components has a shell within budget. -/
def scoreOffsetsAccurate (p : ScoreSamplerParameters) (Cs cs Cc cc : ℕ)
    (lowBall : ℕ → ℚ × QPoint p.dimension) (score : ℕ → Vec p.dimension → ℝ)
    (bits : List Bool) : Prop :=
  let width := p.offsetWidth Cs cs Cc cc
  ∀ i < p.levels, ∀ j < levelLastIndex (lowBall (i + 1)).1 (p.cap (i + 1)) + 1,
    volume (scoreOffsetShell p (score (i + 1)) (lowBall (i + 1)).1 j width
      (scoreOffsetTape width bits i)) ≤ ENNReal.ofReal (p.shellVolume Cs cs Cc cc : ℝ)

/-- On the exact outer offset block, all the scheduled shells satisfy their volume budgets
except with probability at most half the full A.69 failure budget. -/
theorem scoreSampler_offsetTapes_failure_le (p : ScoreSamplerParameters) (hp : p.grid.Valid)
    (hε : 0 < p.epsilon) (hρ : 1 ≤ p.radius) (Cs cs Cc cc : ℕ)
    (lowBall : ℕ → ℚ × QPoint p.dimension) (score : ℕ → Vec p.dimension → ℝ)
    (hnonneg : ∀ i < p.levels, 0 ≤ (lowBall (i + 1)).1)
    (hscore : ∀ i < p.levels, Continuous (score (i + 1))) :
    let width := p.offsetWidth Cs cs Cc cc
    ((MaxCut.coins (p.levels * width)).toOuterMeasure
      {bits | ¬ scoreOffsetsAccurate p Cs cs Cc cc lowBall score bits}).toReal
      ≤ (p.failureBudget : ℝ) / 2 := by
  classical
  intro w
  let b := ⌈8 * p.cap p.levels⌉₊ + 1
  let J := Fin p.levels × Fin b
  let P := MaxCut.coins (p.levels * w)
  let B (idx : J) : Set (List Bool) := {bits |
    ENNReal.ofReal (p.shellVolume Cs cs Cc cc : ℝ) <
      volume (scoreOffsetShell p (score (idx.1.val + 1)) (lowBall (idx.1.val + 1)).1 idx.2.val w
        (scoreOffsetTape w bits idx.1.val))}
  have hlast (i : ℕ) (hi : i < p.levels) :
      levelLastIndex (lowBall (i + 1)).1 (p.cap (i + 1)) + 1 ≤ b := by
    dsimp only [b, levelLastIndex]
    refine Nat.add_le_add_right (Nat.ceil_mono ?_) _
    have hcast : ((i + 1 : ℕ) : ℚ) ≤ (p.levels : ℚ) := by exact_mod_cast (Nat.succ_le_of_lt hi)
    unfold ScoreSamplerParameters.cap
    linarith only [hcast, hnonneg i hi]
  have hsub : {bits | ¬ scoreOffsetsAccurate p Cs cs Cc cc lowBall score bits} ⊆
      ⋃ idx ∈ (Finset.univ : Finset J), B idx := by
    intro bits hb
    simp only [Set.mem_ofPred_eq, scoreOffsetsAccurate, not_forall, not_le] at hb
    obtain ⟨i, hi, j, hj, hbad⟩ := hb
    let idx : J := (⟨i, hi⟩, ⟨j, hj.trans_le (hlast i hi)⟩)
    exact Set.mem_iUnion.2 ⟨idx, Set.mem_iUnion.2 ⟨Finset.mem_univ idx, hbad⟩⟩
  have heach (idx : J) : (P.toOuterMeasure (B idx)).toReal ≤
      (p.failureBudget : ℝ) / (2 * p.maxCalls) := by
    have hwin : P.map (fun bits => scoreOffsetTape w bits idx.1.val) = MaxCut.coins w := by
      apply fairOffsetWindow
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right w (Nat.succ_le_of_lt idx.1.isLt)
    let bad : Set (List Bool) := {tape | ENNReal.ofReal (p.shellVolume Cs cs Cc cc : ℝ) <
      volume (scoreOffsetShell p (score (idx.1.val + 1)) (lowBall (idx.1.val + 1)).1 idx.2.val w tape)}
    have hB : P.toOuterMeasure (B idx) = (MaxCut.coins w).toOuterMeasure bad :=
      ((PMF.toOuterMeasure_map_apply (fun bits => scoreOffsetTape w bits idx.1.val) P bad).symm).trans
        (congrArg (fun law => law.toOuterMeasure bad) hwin)
    rw [hB]
    exact scoreOffset_one_failure_le p hp hε hρ Cs cs Cc cc (score (idx.1.val + 1))
      (hscore idx.1.val idx.1.isLt) (lowBall (idx.1.val + 1)).1 idx.2.val
  have hcard : (Fintype.card J : ℚ) ≤ p.maxCalls := by
    have hlam : 0 < p.lambda := div_pos hε (by norm_num)
    have hc : 0 ≤ 8 * p.cap p.levels := by unfold ScoreSamplerParameters.cap; positivity
    have hb : (b : ℚ) ≤ 8 * p.cap p.levels + 3 := by
      have ht := Nat.ceil_lt_add_one hc
      dsimp [b]
      push_cast
      linarith
    simp only [J, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ScoreSamplerParameters.maxCalls]
    exact (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans (by linarith)
  calc
    _ ≤ (P.toOuterMeasure (⋃ idx ∈ (Finset.univ : Finset J), B idx)).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top P _) (P.toOuterMeasure.mono hsub)
    _ ≤ ∑ idx : J, (P.toOuterMeasure (B idx)).toReal :=
      Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le P Finset.univ B
    _ ≤ ∑ _ : J, ((p.failureBudget : ℝ) / (2 * p.maxCalls)) :=
      Finset.sum_le_sum (fun idx _ => heach idx)
    _ = (Fintype.card J : ℝ) * (p.failureBudget : ℝ) / (2 * p.maxCalls) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc]
    _ ≤ _ := by
      rw [mul_div_assoc]
      have h := scoreSampler_countUnion_budget p hε hp hρ _ hcard
      push_cast at h
      exact h

end ListDecoding
