module

public import ListDecoding.ScoreLawComplete

/-! A public sufficient draw width for the exact good-stage categorical weights. -/

@[expose] public section

namespace ListDecoding

open scoped BigOperators
open MeasureTheory Metric

/-- A sufficient number of fresh categorical bits, before any complexity padding. -/
def scoreSufficientDrawWidth (p : ScoreSamplerParameters) : ℕ :=
  MaxCut.clogQ (4096 * p.maxCalls ^ 2 / (p.failureBudget * p.zeta ^ 2))

private theorem clogQ_le_of_le_two_pow {x : ℚ} {k : ℕ} (h : x ≤ (2 : ℚ) ^ k) :
    MaxCut.clogQ x ≤ k := by
  unfold MaxCut.clogQ
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2
  apply Nat.ceil_le.2
  exact_mod_cast h

/-- Direct logarithmic upper bound on the prescribed width in public magnitudes. -/
theorem scoreSufficientDrawWidth_le (p : ScoreSamplerParameters) (hp : p.grid.Valid)
    (hε : 0 < p.epsilon) (hρ : 1 ≤ p.radius) :
    scoreSufficientDrawWidth p ≤ 14 + 2 * MaxCut.clogQ p.maxCalls +
      3 * MaxCut.clogQ (1 / p.zeta) + p.dimension * MaxCut.clogQ (3 * p.radius / p.grid.mesh) +
      ⌈2 * p.lambda * p.levels⌉₊ := by
  let M := p.maxCalls
  let z := p.zeta
  let r := 3 * p.radius / p.grid.mesh
  let j := ⌈2 * p.lambda * p.levels⌉₊
  have hM : 0 < M := zero_lt_one.trans_le (scoreSampler_maxCalls_ge_one p hε)
  have hz : 0 < z := div_pos hε (by norm_num)
  have hm := hkmnMesh_pos p.grid hp
  have hR := zero_lt_one.trans_le hρ
  have hr : 0 < r := by dsimp [r]; positivity
  have hj : 0 < (2 : ℚ) ^ j := by positivity
  have hβ : p.failureBudget = z / 4 * (r ^ p.dimension)⁻¹ * ((2 : ℚ) ^ j)⁻¹ := by
    have he : (p.grid.mesh / (3 * p.radius)) ^ p.dimension = (r ^ p.dimension)⁻¹ := by
      unfold r
      rw [← inv_pow, inv_div]
    unfold ScoreSamplerParameters.failureBudget
    rw [he]
  unfold scoreSufficientDrawWidth
  apply clogQ_le_of_le_two_pow
  change 4096 * M ^ 2 / (p.failureBudget * z ^ 2) ≤
    (2 : ℚ) ^ (14 + 2 * MaxCut.clogQ M + 3 * MaxCut.clogQ (1 / z) +
      p.dimension * MaxCut.clogQ r + j)
  calc
    _ = (2 : ℚ) ^ 14 * M ^ 2 * (1 / z) ^ 3 * r ^ p.dimension * 2 ^ j := by
      rw [hβ]
      field_simp
      norm_num
    _ ≤ (2 : ℚ) ^ 14 * ((2 : ℚ) ^ MaxCut.clogQ M) ^ 2 *
        ((2 : ℚ) ^ MaxCut.clogQ (1 / z)) ^ 3 * ((2 : ℚ) ^ MaxCut.clogQ r) ^ p.dimension * 2 ^ j := by
      gcongr
      · exact MaxCut.le_two_pow_clogQ M
      · exact MaxCut.le_two_pow_clogQ (1 / z)
      · exact MaxCut.le_two_pow_clogQ r
    _ = _ := by simp only [← pow_mul, ← pow_add, Nat.mul_comm]

private theorem one_sub_exp_neg_ge_half {y : ℝ} (hy : 0 ≤ y) (hy₁ : y ≤ 1) :
    y / 2 ≤ 1 - Real.exp (-y) := by
  have h := Real.add_one_le_exp y
  have ht : 0 < 1 + y := by positivity
  have hiz := inv_anti₀ ht (by linarith : 1 + y ≤ Real.exp y)
  rw [Real.exp_neg]
  have hf : (y / 2) * (1 + y) ≤ y := by nlinarith only [mul_le_mul_of_nonneg_left hy₁ hy]
  have he := (le_div_iff₀ ht).2 hf
  have hdiff : y / (1 + y) = 1 - (1 + y)⁻¹ := by field_simp; ring
  linarith only [hiz, he, hdiff]

private theorem scoreThreshold_bounds {p : ScoreSamplerParameters} (s : ScoreDensitySchedule p)
    (i j : ℕ) (hj : j ≤ s.last i) (hLow : 0 ≤ (s.lowBall (i + 1)).1)
    (hHigh : (s.lowBall (i + 1)).1 ≤ p.cap (i + 1)) :
    0 ≤ s.threshold i j ∧ s.threshold i j ≤ p.cap (i + 1) + 1 := by
  have hδ := scoreOffset_bounds s.width (scoreOffsetTape s.width s.offset i)
  have ho : 0 ≤ scoreOffset s.width (scoreOffsetTape s.width s.offset i) :=
    (offsetMesh_pos s.width).le.trans hδ.1
  have hd : 0 ≤ 8 * (p.cap (i + 1) - (s.lowBall (i + 1)).1) := by linarith
  have hCeil := Nat.ceil_lt_add_one hd
  have hjQ : (j : ℚ) ≤ s.last i := by exact_mod_cast hj
  unfold ScoreDensitySchedule.last levelLastIndex at hjQ
  unfold ScoreDensitySchedule.threshold levelThreshold
  exact ⟨by positivity, by linarith only [hCeil, hjQ, hδ.2]⟩

private theorem scoreIdealCoefficient_bounds {p : ScoreSamplerParameters} (s : ScoreDensitySchedule p)
    (hε : 0 < p.epsilon) (hε₁ : p.epsilon ≤ 1)
    (hLow : ∀ i < p.levels, 0 ≤ (s.lowBall (i + 1)).1)
    (hHigh : ∀ i < p.levels, (s.lowBall (i + 1)).1 ≤ p.cap (i + 1)) (idx : s.Index) :
    (p.zeta : ℝ) / 32 ≤ s.idealCoefficient idx ∧
      s.idealCoefficient idx ≤ 2 * (2 : ℝ) ^ ⌈2 * p.lambda * p.levels⌉₊ / (p.lambda : ℝ) := by
  let lamVal : ℝ := p.lambda
  let ζval : ℝ := p.zeta
  let dyadic : ℝ := (2 : ℝ) ^ ⌈2 * p.lambda * p.levels⌉₊
  have hlamQ : 0 < p.lambda := div_pos hε (by norm_num)
  have hlam : 0 < lamVal := by dsimp [lamVal]; exact_mod_cast hlamQ
  have hzeta : 0 < ζval := by dsimp [ζval]; exact_mod_cast (div_pos hε (by norm_num) : 0 < p.zeta)
  have hlam₁ : lamVal ≤ 1 := by
    have h : p.lambda ≤ 1 := by unfold ScoreSamplerParameters.lambda; linarith
    dsimp [lamVal]
    exact_mod_cast h
  have hzeta₁ : ζval ≤ 1 := by
    have h : p.zeta ≤ 1 := by unfold ScoreSamplerParameters.zeta; linarith
    dsimp [ζval]
    exact_mod_cast h
  have hdy : 1 ≤ dyadic := one_le_pow₀ (by norm_num)
  have hexp : Real.exp (lamVal * (p.levels : ℝ)) ≤ dyadic := by
    have h := dyadic_negative_ceil_le_exp (x := p.lambda * p.levels) (by positivity)
    have h' : dyadic⁻¹ ≤ Real.exp (-(lamVal * (p.levels : ℝ))) := by
      dsimp [dyadic, lamVal]
      rw [mul_assoc]
      simpa only [Rat.cast_mul, Rat.cast_natCast] using h
    rw [Real.exp_neg] at h'
    exact (inv_le_inv₀ (by linarith) (Real.exp_pos _)).mp h'
  cases idx with
  | none =>
    change ζval / 32 ≤ (1 - Real.exp (-lamVal))⁻¹ ∧
      (1 - Real.exp (-lamVal))⁻¹ ≤ 2 * dyadic / lamVal
    have hh := one_sub_exp_neg_ge_half hlam.le hlam₁
    have hv : 0 < 1 - Real.exp (-lamVal) := by linarith
    have hbase : 1 ≤ (1 - Real.exp (-lamVal))⁻¹ := by
      rw [← one_div]
      apply (le_div_iff₀ hv).2
      have hf := Real.exp_pos (-lamVal)
      linarith
    have hup : (1 - Real.exp (-lamVal))⁻¹ ≤ 2 / lamVal := by
      have h := inv_anti₀ (show 0 < lamVal / 2 by positivity) hh
      simpa [inv_div] using h
    exact ⟨(by linarith : ζval / 32 ≤ 1).trans hbase,
      hup.trans (div_le_div_of_nonneg_right (by linarith) hlam.le)⟩
  | some idx =>
    rcases he : s.key idx with ⟨i, j⟩
    have hi := s.key_bounds idx
    rw [he] at hi
    have ⟨hT₀, hT₁⟩ := scoreThreshold_bounds s i j hi.2 (hLow i hi.1) (hHigh i hi.1)
    have hT₀R : 0 ≤ (s.threshold i j : ℝ) := by exact_mod_cast hT₀
    have hT₁R : (s.threshold i j : ℝ) ≤ (i + 1 : ℕ) + 1 / lamVal + 1 := by
      unfold ScoreSamplerParameters.cap at hT₁
      push_cast
      dsimp [lamVal]
      exact_mod_cast hT₁
    have hexpArg₀ : -2 ≤ lamVal * ((i + 1 : ℕ) - (s.threshold i j : ℝ)) := by
      have h := mul_le_mul_of_nonneg_left hT₁R hlam.le
      have hv : lamVal * (1 / lamVal) = 1 := by field_simp
      nlinarith only [h, hv, hlam₁]
    have hexpArg₁ : lamVal * ((i + 1 : ℕ) - (s.threshold i j : ℝ)) ≤ lamVal * p.levels := by
      apply mul_le_mul_of_nonneg_left _ hlam.le
      exact (sub_le_self _ hT₀R).trans (by exact_mod_cast Nat.succ_le_of_lt hi.1)
    have hsmall : (1 / 16 : ℝ) ≤ Real.exp (-2) := by
      rw [Real.exp_neg, ← one_div]
      apply (le_div_iff₀ (Real.exp_pos (2 : ℝ))).2
      have h := Real.exp_one_lt_three.le
      have hsq := mul_le_mul h h (Real.exp_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
      have he : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      linarith only [hsq, he]
    have hE₀ : (1 / 16 : ℝ) ≤ s.idealExp i j := hsmall.trans (Real.exp_le_exp.mpr hexpArg₀)
    have hE₁ : s.idealExp i j ≤ dyadic := (Real.exp_le_exp.mpr hexpArg₁).trans hexp
    let factor : ℝ := if j == s.last i then 1 else 1 - Real.exp (-ζval)
    have hF₀ : ζval / 2 ≤ factor := by
      dsimp [factor]
      split
      · linarith
      · exact one_sub_exp_neg_ge_half hzeta.le hzeta₁
    have hF₁ : factor ≤ 1 := by
      dsimp [factor]
      split
      · exact le_rfl
      · linarith only [Real.exp_nonneg (-ζval)]
    change ζval / 32 ≤ s.coefficientAt (s.key idx) ∧
      s.coefficientAt (s.key idx) ≤ 2 * dyadic / lamVal
    rw [he, s.coefficientAt_eq i j hi.2]
    change ζval / 32 ≤ s.idealExp i j * factor ∧ s.idealExp i j * factor ≤ 2 * dyadic / lamVal
    refine ⟨?_, ?_⟩
    · have h := mul_le_mul hE₀ hF₀ (by positivity : 0 ≤ ζval / 2) (Real.exp_nonneg _)
      nlinarith only [h]
    · have h := mul_le_mul hE₁ hF₁ ((by positivity : 0 ≤ ζval / 2).trans hF₀)
        (by linarith : 0 ≤ dyadic)
      refine (h.trans_eq (mul_one _)).trans ((le_div_iff₀ hlam).2 ?_)
      have hh := mul_le_mul_of_nonneg_left hlam₁ (by linarith : 0 ≤ dyadic)
      nlinarith only [hh, hdy]

private theorem scoreTapeWeight_publicBounds {kc : ℕ} {C : Type}
    (count : Turing.MultiTapePTM kc Bool C Unit) {p : ScoreSamplerParameters}
    (hp : p.grid.Valid) (hε : 0 < p.epsilon) (hε₁ : p.epsilon ≤ 1) (hρ : 1 ≤ p.radius)
    (Cs cs Cc cc clock : ℕ) (s : ScoreDensitySchedule p) (counts : List Bool)
    (hLow : ∀ i < p.levels, 0 ≤ (s.lowBall (i + 1)).1)
    (hHigh : ∀ i < p.levels, (s.lowBall (i + 1)).1 ≤ p.cap (i + 1))
    (hOracle : ∀ idx, ScoreComponentPromises p Cs cs Cc cc (s.component idx))
    (hCounts : scoreCountTapesAccurate count p s.width clock s.lowBall s.estimate s.offset counts)
    (idx : s.Index) :
    (p.zeta : ℝ) / 128 ≤ (scoreTapeWeight count s clock counts idx : ℝ) ∧
      (scoreTapeWeight count s clock counts idx : ℝ) ≤
        16 * (2 : ℝ) ^ ⌈2 * p.lambda * p.levels⌉₊ *
          (levelMixtureGrid p.grid hp p.radius).card / (p.lambda : ℝ) := by
  let ζval : ℝ := p.zeta
  let lamVal : ℝ := p.lambda
  let dyadic : ℝ := (2 : ℝ) ^ ⌈2 * p.lambda * p.levels⌉₊
  let G := levelMixtureGrid p.grid hp p.radius
  let N := (s.accepted hp idx).card
  have hlam : 0 < lamVal := by
    dsimp [lamVal]
    exact_mod_cast (div_pos hε (by norm_num) : (0 : ℚ) < p.epsilon / 4)
  have hzeta : 0 < ζval := by
    dsimp [ζval]
    exact_mod_cast (div_pos hε (by norm_num) : 0 < p.zeta)
  have hzeta₁ : ζval ≤ 1 := by
    have h : p.zeta ≤ 1 := by unfold ScoreSamplerParameters.zeta; linarith
    dsimp [ζval]
    exact_mod_cast h
  obtain ⟨K₁, K₂, hbody, _, horacle, _⟩ := hOracle idx
  have hN : 0 < N := by
    have hh := acceptedCount_pos p.grid hp hbody horacle
    rwa [s.accepted_card hp hρ idx] at hh
  have hN₀ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNG : (N : ℝ) ≤ G.card := by
    exact_mod_cast Finset.card_le_card (s.accepted_subset hp idx)
  obtain ⟨n, hdecode, hn⟩ := hCounts idx
  change relativeCountGood (p.zeta / 2)
    (Cited.hkmnAcceptedGrid p.grid {w | (s.component idx).reply w = true}).ncard n at hn
  rw [s.accepted_card hp hρ idx] at hn
  have hn₁ : (1 / 2 : ℝ) ≤ n := by
    have h := hn.1
    norm_num [Rat.cast_div] at h
    have hm : (1 / 2 : ℝ) * 1 ≤ (1 - ζval / 2) * N :=
      mul_le_mul (by linarith) hN₀ (by positivity) (by linarith)
    simpa only [mul_one] using hm.trans h
  have hn₂ : (n : ℝ) ≤ 2 * G.card := by
    have h := hn.2
    norm_num [Rat.cast_div] at h
    exact h.trans (mul_le_mul (by linarith) hNG (by positivity) (by positivity))
  have hnQ : 0 ≤ n := by exact_mod_cast ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hn₁)
  have hw : scoreTapeWeight count s clock counts idx = (s.component idx).coefficient * n := by
    change checkedCountHKMN count p.grid (s.component idx).reply (p.zeta / 2)
      (p.failureBudget / (2 * p.maxCalls)) (scoreOffsetTape clock counts (scoreCountSlot idx)) = some n at hdecode
    unfold scoreTapeWeight levelMixtureWeight
    rw [hdecode]
    change (if n < 0 then none else some ((s.component idx).coefficient * n)).getD 0 = _
    rw [ite_eq_right (not_lt.mpr hnQ)]
    rfl
  obtain ⟨hc₁, hc₂⟩ := scoreIdealCoefficient_bounds s hε hε₁ hLow hHigh idx
  have hC := s.coefficient_bounds hε hε₁ idx
  have hb₁ : (1 / 2 : ℝ) ≤ Real.exp (- (ζval / 8)) := by
    linarith only [Real.add_one_le_exp (-(ζval / 8)), hzeta₁]
  have hb₂ : Real.exp (ζval / 8) ≤ 4 := (Real.exp_le_exp.mpr (by linarith)).trans
    (Real.exp_one_lt_three.le.trans (by norm_num))
  have hco₁ : ζval / 64 ≤ ((s.component idx).coefficient : ℝ) := by
    have h := mul_le_mul hb₁ hc₁ (by positivity : 0 ≤ ζval / 32) (Real.exp_nonneg _)
    linarith only [h, hC.1]
  have hco₂ : ((s.component idx).coefficient : ℝ) ≤ 8 * dyadic / lamVal := by
    have h := mul_le_mul hb₂ hc₂ (s.idealCoefficient_pos hε idx).le (by norm_num : (0 : ℝ) ≤ 4)
    exact hC.2.trans (h.trans_eq (by dsimp [dyadic, lamVal]; ring))
  rw [hw, Rat.cast_mul]
  change ζval / 128 ≤ ((s.component idx).coefficient : ℝ) * n ∧
    ((s.component idx).coefficient : ℝ) * n ≤ 16 * dyadic * G.card / lamVal
  constructor
  · have h := mul_le_mul hco₁ hn₁ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      ((by positivity : 0 ≤ ζval / 64).trans hco₁)
    linarith only [h]
  · exact (mul_le_mul hco₂ hn₂ (by exact_mod_cast hnQ) (by dsimp [dyadic]; positivity)).trans_eq
      (by ring)

private theorem scoreCategorical_atom_lower {p : ScoreSamplerParameters} (hp : p.grid.Valid)
    (hε : 0 < p.epsilon) (hρ : 1 ≤ p.radius) {m : ℕ} (hM : (m + 1 : ℝ) ≤ p.maxCalls)
    (w : Option (Fin m) → ℚ)
    (hw : ∀ idx, (p.zeta : ℝ) / 128 ≤ (w idx : ℝ) ∧ (w idx : ℝ) ≤
      16 * (2 : ℝ) ^ ⌈2 * p.lambda * p.levels⌉₊ *
        (levelMixtureGrid p.grid hp p.radius).card / (p.lambda : ℝ)) (idx : Option (Fin m)) :
    (p.failureBudget : ℝ) * (p.zeta : ℝ) / (64 * (p.maxCalls : ℝ)) ≤
      MaxCut.idealAtom (categoricalLower (w none) (fun i => w (some i))) idx := by
  let ζval : ℝ := p.zeta
  let lamVal : ℝ := p.lambda
  let dyadic : ℝ := (2 : ℝ) ^ ⌈2 * p.lambda * p.levels⌉₊
  let G : ℝ := (levelMixtureGrid p.grid hp p.radius).card
  let U : ℝ := (3 * (p.radius : ℝ) / p.grid.mesh) ^ p.dimension
  let M : ℝ := p.maxCalls
  have hMG : G ≤ U := levelMixtureGrid_card_le p.grid hp p.radius (scoreSamplerGrid_mesh_le p hp hρ)
  have hmesh : 0 < (p.grid.mesh : ℝ) := by exact_mod_cast hkmnMesh_pos p.grid hp
  have hR : 0 < (p.radius : ℝ) := by exact_mod_cast zero_lt_one.trans_le hρ
  have hU : 0 < U := by dsimp [U]; positivity
  have hD : 0 < dyadic := by dsimp [dyadic]; positivity
  have hMpos : 0 < M := by
    dsimp [M]
    exact_mod_cast zero_lt_one.trans_le (scoreSampler_maxCalls_ge_one p hε)
  have hlam : 0 < lamVal := by
    dsimp [lamVal]
    exact_mod_cast (div_pos hε (by norm_num) : (0 : ℚ) < p.epsilon / 4)
  have hζ : 0 < ζval := by
    dsimp [ζval]
    exact_mod_cast (div_pos hε (by norm_num) : 0 < p.zeta)
  have hrel : lamVal = 8 * ζval := by
    dsimp [lamVal, ζval, ScoreSamplerParameters.lambda, ScoreSamplerParameters.zeta]
    push_cast
    ring
  have hpos (i : Option (Fin m)) : 0 < (w i : ℝ) := (by positivity : 0 < ζval / 128).trans_le (hw i).1
  have hbase : 0 < w none := by exact_mod_cast hpos none
  have hweights (i : Fin m) : 0 ≤ w (some i) := by exact_mod_cast (hpos (some i)).le
  let total : ℝ := categoricalTotal (w none) (fun i => w (some i))
  have htotal : 0 < total := by
    dsimp [total]
    exact_mod_cast categoricalTotal_pos hbase hweights
  have htotal_eq : total = ∑ i, (w i : ℝ) := by
    simp only [total, categoricalTotal_eq, Rat.cast_add, Rat.cast_sum, Fintype.sum_option]
  have htotal_upper : total ≤ 16 * M * dyadic * U / lamVal := calc
    _ = ∑ i, (w i : ℝ) := htotal_eq
    _ ≤ ∑ _ : Option (Fin m), 16 * dyadic * G / lamVal :=
      Finset.sum_le_sum fun i _ => (hw i).2
    _ = (m + 1 : ℝ) * (16 * dyadic * G / lamVal) := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_option,
        Fintype.card_fin, Nat.cast_succ]
    _ ≤ M * (16 * dyadic * U / lamVal) := by gcongr
    _ = _ := by ring
  have hatom : MaxCut.idealAtom (categoricalLower (w none) (fun i => w (some i))) idx =
      (w idx : ℝ) / total := by
    cases idx with
    | none => exact categorical_ideal_baseline hbase hweights
    | some i => exact Rat.cast_div _ _
  rw [hatom]
  have hβ : (p.failureBudget : ℝ) = ζval / 4 * U⁻¹ * dyadic⁻¹ := by
    have he : ((p.grid.mesh : ℝ) / (3 * p.radius)) ^ p.dimension = U⁻¹ := by
      unfold U
      rw [← inv_pow, inv_div]
    unfold ScoreSamplerParameters.failureBudget
    push_cast
    rw [he]
  calc
    _ = (ζval / 128) / (16 * M * dyadic * U / lamVal) := by
      change (p.failureBudget : ℝ) * ζval / (64 * M) = _
      rw [hβ, hrel]
      field_simp
      ring
    _ ≤ (ζval / 128) / total := div_le_div_of_nonneg_left (by positivity) htotal htotal_upper
    _ ≤ _ := div_le_div_of_nonneg_right (hw idx).1 htotal.le

/-- The public logarithmic condition implies the exact atomwise width test on every
good offset and count tape. -/
theorem scoreSamplerWidthCorrect_of_le {kc : ℕ} {C : Type}
    (count : Turing.MultiTapePTM kc Bool C Unit) (p : ScoreSamplerParameters)
    (hd : 0 < p.dimension) (hε : 0 < p.epsilon) (hε₁ : p.epsilon ≤ 1)
    (hρ : 1 ≤ p.radius) (hη : 0 < p.tolerance) (Cs cs Cc cc q : ℕ)
    (lowBall : ℕ → ℚ × QPoint p.dimension) (estimate : ℕ → QPoint p.dimension → ℚ)
    (deficit : ℕ → Vec p.dimension → ℝ)
    (hNonneg : ∀ k, 0 ≤ (lowBall k).1)
    (hLowCap : ∀ i < p.levels, (lowBall (i + 1)).1 ≤ p.cap (i + 1))
    (hcont : ∀ i < p.levels, Continuous (deficit (i + 1)))
    (hconv : ∀ i < p.levels, ∀ t, Convex ℝ {x | deficit (i + 1) x ≤ t})
    (hLow : ∀ i < p.levels, closedBall (ofRat (lowBall (i + 1)).2) ((p.tolerance : ℝ) / 2) ⊆
      scoreGlobalBody p (deficit (i + 1)) (((lowBall (i + 1)).1 : ℝ) + 1 / 16))
    (hEstimate : ∀ i < p.levels, ∀ x : QPoint p.dimension, ofRat x ∈ closedBall 0 (p.radius : ℝ) →
      |(estimate (i + 1) (fun l => nearestMesh (p.queryMesh (p.offsetWidth Cs cs Cc cc)) (x l)) : ℝ) -
        deficit (i + 1) (ofRat x)| ≤ (offsetMesh (p.offsetWidth Cs cs Cc cc) : ℝ))
    (hWidth : scoreSufficientDrawWidth p ≤ q) :
    ScoreSamplerWidthCorrect count p Cs cs Cc cc q lowBall estimate deficit := by
  intro offset counts _ _ hOffset hCounts s idx
  let width := p.offsetWidth Cs cs Cc cc
  let clock := countClock Cc cc p.grid (p.zeta / 2) (p.failureBudget / (2 * p.maxCalls))
  obtain ⟨hp, _⟩ := scoreSamplerGrid_valid p hd hε hε₁ hρ hη
  have hOracle : ∀ idx, ScoreComponentPromises p Cs cs Cc cc (s.component idx) :=
    scoreSampler_allComponentPromises p hd hε hε₁ hρ hη Cs cs Cc cc lowBall deficit estimate
      (scoreOffsetTape width offset) hcont hconv hLow hEstimate
      (fun i hi j hj => hOffset i hi j (by rwa [scoreLevelComponents_length] at hj))
  have hnum := scoreLevels_countCalls_le_rat p width lowBall estimate (scoreOffsetTape width offset) hε hNonneg
  change ((1 + s.components.length : ℕ) : ℚ) ≤ p.maxCalls at hnum
  have hM : (s.components.length + 1 : ℝ) ≤ p.maxCalls := by
    have h := (Rat.cast_le (K := ℝ)).mpr hnum
    push_cast at h
    linarith only [h]
  let w := scoreTapeWeight count s clock counts
  have hweights := scoreTapeWeight_publicBounds count hp hε hε₁ hρ Cs cs Cc cc clock s counts
    (fun i _ => hNonneg (i + 1)) hLowCap hOracle hCounts
  have ha := scoreCategorical_atom_lower hp hε hρ hM w hweights idx
  have hζ : (0 : ℝ) < p.zeta := by exact_mod_cast (div_pos hε (by norm_num) : 0 < p.zeta)
  have hβ : (0 : ℝ) < p.failureBudget := by
    exact_mod_cast (scoreSampler_failureBudget_bounds p hp hε hρ).1
  have hm : (0 : ℝ) < p.maxCalls := by
    exact_mod_cast zero_lt_one.trans_le (scoreSampler_maxCalls_ge_one p hε)
  have hpow : (4096 : ℝ) * (p.maxCalls : ℝ) ^ 2 / ((p.failureBudget : ℝ) * (p.zeta : ℝ) ^ 2)
      ≤ (2 : ℝ) ^ q := by
    have h := (MaxCut.le_two_pow_clogQ (4096 * p.maxCalls ^ 2 / (p.failureBudget * p.zeta ^ 2))).trans
      (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hWidth)
    exact_mod_cast h
  have h₁ := inv_anti₀ (by positivity : (0 : ℝ) <
    4096 * (p.maxCalls : ℝ) ^ 2 / ((p.failureBudget : ℝ) * (p.zeta : ℝ) ^ 2)) hpow
  have hbound : (p.maxCalls : ℝ) * ((2 : ℝ) ^ q)⁻¹ ≤
      (p.zeta : ℝ) / 4 *
        ((p.failureBudget : ℝ) * (p.zeta : ℝ) / (64 * (p.maxCalls : ℝ))) / 16 := by
    refine (mul_le_mul_of_nonneg_left h₁ hm.le).trans_eq ?_
    field_simp
    ring
  apply (mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ ((2 : ℝ) ^ q)⁻¹)).trans
  exact hbound.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by positivity)) (by norm_num))

end ListDecoding
