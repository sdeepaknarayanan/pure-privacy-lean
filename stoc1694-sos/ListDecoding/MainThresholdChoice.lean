module

public import ListDecoding.MainThresholdAnalysis
public import ListDecoding.MainPreprocessing

@[expose] public section

namespace ListDecoding


/-- A binary ceiling bound for the precise natural logarithm on rational public inputs. -/
def mainLogUpper (p : Parameters) (n d : ℕ) : ℕ :=
  Nat.clog 2 ⌈2 * (d : ℚ) * p.R / (p.α * p.β) * n⌉₊

private theorem rationalCLog_bounds {x : ℚ} (hx : 4 ≤ x) :
    let k := Nat.clog 2 ⌈x⌉₊
    Real.log (x : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ 3 * Real.log (x : ℝ) := by
  intro k
  let q := ⌈x⌉₊
  have hq4 : 4 ≤ q := by exact_mod_cast hx.trans (Nat.le_ceil x)
  have hq : 1 < q := by omega
  have hk : 0 < k := Nat.clog_pos (by decide) hq
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2' : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hx4 : (4 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx : 1 ≤ Real.log (x : ℝ) := by
    apply le_trans _ (Real.log_le_log (by norm_num) hx4)
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
    linarith
  have hlo := Nat.le_pow_clog (by decide : 1 < 2) q
  have hlorat : x ≤ (2 : ℚ) ^ k := (Nat.le_ceil x).trans (by exact_mod_cast hlo)
  have hloreal : (x : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hlorat
  have hloLog := Real.log_le_log hx0 hloreal
  rw [Real.log_pow] at hloLog
  refine ⟨hloLog.trans (by simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hlog2' (Nat.cast_nonneg k)), ?_⟩
  have hhi := Nat.pow_pred_clog_lt_self 2 hq
  have hhirat : (2 : ℚ) ^ k.pred < x := by exact_mod_cast Nat.lt_ceil.mp hhi
  have hhireal : (2 : ℝ) ^ k.pred < (x : ℝ) := by exact_mod_cast hhirat
  have hhipred := Real.log_lt_log (by positivity : 0 < (2 : ℝ) ^ k.pred) hhireal
  rw [Real.log_pow] at hhipred
  have hpred : (k.pred : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.succ_pred_eq_of_pos hk
  have hmul := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg k.pred)
  linarith

theorem mainLogUpper_bounds {p : Parameters} {n d : ℕ} (hv : p.Valid n d 2) :
    mainBlockLog p d n ≤ (mainLogUpper p n d : ℝ) ∧
      (mainLogUpper p n d : ℝ) ≤ 3 * mainBlockLog p d n := by
  obtain ⟨hn, hd, _, _, ha, ha1, _, _, hb, hb1, hR, _⟩ := hv
  have hn1 : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have hd1 : (1 : ℚ) ≤ d := by exact_mod_cast hd
  have hb1' : p.β ≤ 1 := by linarith
  let x : ℚ := 2 * (d : ℚ) * p.R / (p.α * p.β) * n
  have hx : 4 ≤ x := calc
    (4 : ℚ) = (2 : ℚ) * 1 * 2 / (1 * 1) * 1 := by norm_num
    _ ≤ _ := by dsimp [x]; gcongr
  have hlogx : Real.log (x : ℝ) = mainBlockLog p d n := by
    unfold mainBlockLog
    dsimp [x]
    push_cast
    rfl
  have h := rationalCLog_bounds hx
  rw [hlogx] at h
  exact h

/-- The public block count before truncation on the precise parameters. -/
noncomputable def mainPublicBlockCount (C : ℝ) (p : Parameters) (n d : ℕ) : ℕ :=
  ⌈max 1 (8 * C) * rank p.model ((p.α : ℝ) / 2) p.t * mainLogUpper p n d /
    ((p.ε : ℝ) * (p.α : ℝ) ^ 2)⌉₊

private theorem rank_positive (m : Model) {a : ℝ} (ha : 0 < a) (t : ℕ) :
    0 < rank m a t := by
  unfold rank
  exact Nat.ceil_pos.mpr (mul_pos (by split <;> norm_num) (Real.rpow_pos_of_pos ha _))

private theorem rank_antitone {m : Model} {a b : ℝ} {t : ℕ}
    (ha : 0 < a) (hab : a ≤ b) (ht : 2 ≤ t) : rank m b t ≤ rank m a t := by
  have htr : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have htPos : (0 : ℝ) < t := by linarith
  have hz : -2 + 2 / (t : ℝ) ≤ 0 := by
    have h := (div_le_iff₀ htPos).2 (show (2 : ℝ) ≤ 1 * t by simpa only [one_mul] using htr)
    linarith
  unfold rank
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hab hz)
    (by split <;> norm_num))

private theorem subsampleFactor_positive {t r : ℕ} (hr : 0 < r) :
    0 < subsampleFactor t r := by unfold subsampleFactor; split <;> positivity

private theorem subsampleFactor_monotone (t : ℕ) : Monotone (subsampleFactor t) := by
  intro r s h
  unfold subsampleFactor
  split
  · exact h
  · exact Nat.pow_le_pow_left h _

private theorem log_pair_lower {p : Parameters} {n d : ℕ} (hv : p.Valid n d 2) :
    1 ≤ mainBlockLog p d n ∧ 1 ≤ mainSubsampleLog p n := by
  obtain ⟨hn, hd, _, _, ha, ha1, _, _, hb, hb1, hR, _⟩ := hv
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ha0 : (0 : ℝ) < p.α := by exact_mod_cast ha
  have ha1' : (p.α : ℝ) ≤ 1 := by exact_mod_cast ha1
  have hb0 : (0 : ℝ) < p.β := by exact_mod_cast hb
  have hb1' : (p.β : ℝ) ≤ 1 / 2 := by
    have hh := (Rat.cast_le (K := ℝ)).mpr hb1
    push_cast at hh
    exact hh
  have hbOne : (p.β : ℝ) ≤ 1 := by linarith
  have hR2 : (2 : ℝ) ≤ p.R := by exact_mod_cast hR
  have hA : (4 : ℝ) ≤ 2 * (d : ℝ) * (p.R : ℝ) / ((p.α : ℝ) * p.β) * n := calc
    (4 : ℝ) = (2 : ℝ) * 1 * 2 / (1 * 1) * 1 := by norm_num
    _ ≤ _ := by gcongr
  have hB : (4 : ℝ) ≤ 3 / (p.β : ℝ) * n := calc
    _ ≤ (3 : ℝ) / (1 / 2) * 1 := by norm_num
    _ ≤ _ := by gcongr
  have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9]
  exact ⟨hlog4.trans (Real.log_le_log (by norm_num) hA),
    hlog4.trans (Real.log_le_log (by norm_num) hB)⟩

/-- The frozen main threshold gives the two exact block inequalities on the retained input. -/
theorem exists_main_block_choice (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℕ, (4 : ℝ) ≤ K ∧ ∀ (p : Parameters) (n d : ℕ), p.Valid n d 2 →
      mainThreshold K p d ≤ n →
      let T := mainPublicBlockCount C p n d
      let n' := T * (n / T)
      let p' : Parameters := {p with α := preprocessedAlpha p.α n'}
      n' ≤ n ∧ (7 : ℝ) * n / 8 ≤ n' ∧ (n : ℝ) - n' ≤ (p.α : ℝ) * n / 8 ∧
      16 ≤ (p.α : ℝ) * n ∧ (p.α : ℝ) / 2 ≤ p'.α ∧
      p'.Valid n' d 1 ∧ BlockShape p' n' T ∧
      (C * rank p'.model p'.α p'.t / ((p'.ε : ℝ) * (p'.α : ℝ) ^ 2) *
        Real.log (2 * n' * d * (p'.R : ℝ) / ((p'.α : ℝ) * p'.β)) ≤ T) ∧
      (C * subsampleFactor p'.t (rank p'.model p'.α p'.t) / (p'.α : ℝ) *
        Real.log (3 * n' / (p'.β : ℝ)) ≤ (n' : ℝ) / T) := by
  let c := max 1 (8 * C)
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc0 : 0 < c := by linarith
  have hcC : 8 * C ≤ c := le_max_right _ _
  let M := 48 * c * (1 + C)
  obtain ⟨K, hK, hBudget⟩ := exists_main_block_budget M (by positivity)
  refine ⟨K, hK, ?_⟩
  intro p n d hv hN T n' p'
  let a : ℝ := p.α
  let e : ℝ := p.ε
  let b : ℝ := p.β
  let R : ℝ := p.R
  let r := rank p.model (a / 2) p.t
  let f := subsampleFactor p.t r
  let A := mainBlockLog p d n
  let B := mainSubsampleLog p n
  let H := c * (r : ℝ) * mainLogUpper p n d / (e * a ^ 2)
  have ha : 0 < a := by dsimp [a]; exact_mod_cast hv.2.2.2.2.1
  have ha1 : a ≤ 1 := by dsimp [a]; exact_mod_cast hv.2.2.2.2.2.1
  have he : 0 < e := by dsimp [e]; exact_mod_cast hv.2.2.2.2.2.2.1
  have he1 : e ≤ 1 := by dsimp [e]; exact_mod_cast hv.2.2.2.2.2.2.2.1
  have hb : 0 < b := by dsimp [b]; exact_mod_cast hv.2.2.2.2.2.2.2.2.1
  have hR : 0 < R := by
    dsimp [R]
    exact_mod_cast (show 0 < p.R by linarith [hv.2.2.2.2.2.2.2.2.2.2.1])
  have hd : (0 : ℝ) < d := by exact_mod_cast hv.2.1
  obtain ⟨hA, hB⟩ := log_pair_lower hv
  obtain ⟨hloglo, hloghi⟩ := mainLogUpper_bounds hv
  have hlog1 : (1 : ℝ) ≤ mainLogUpper p n d := hA.trans hloglo
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hr : 0 < r := rank_positive _ (by positivity) _
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hf1 : (1 : ℝ) ≤ f := by exact_mod_cast subsampleFactor_positive hr
  have hx1 : 1 ≤ H := calc
    (1 : ℝ) = (1 : ℝ) * 1 * 1 / (1 * 1 ^ 2) := by norm_num
    _ ≤ _ := by dsimp only [H]; gcongr
  have hx0 : 0 < H := by linarith
  have hT : 0 < T := Nat.ceil_pos.2 hx0
  have hTlow : H ≤ (T : ℝ) := Nat.le_ceil H
  have hThi : (T : ℝ) ≤ 2 * H := by
    have h := Nat.ceil_lt_add_one hx0.le
    change (T : ℝ) < H + 1 at h
    linarith
  have hTupper : (T : ℝ) ≤ 6 * c * (r : ℝ) * A / (e * a ^ 2) := calc
    _ ≤ 2 * H := hThi
    _ ≤ 2 * (c * (r : ℝ) * (3 * A) / (e * a ^ 2)) := by dsimp only [H]; gcongr
    _ = _ := by ring
  have hBlockBound : (r : ℝ) * (f : ℝ) / a ^ 3 ≤ blockTerm p.t p.α :=
    blockTerm_dominates_halfFraction hv
  have hProd : (M / e) * ((r : ℝ) * f / a ^ 3) * (A * B) ≤ n :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBlockBound (by positivity))
      (by positivity)).trans (hBudget p n d hv hN)
  have hProd' : 48 * c * (1 + C) * (r : ℝ) * f * A * B / (e * a ^ 3) ≤ n := by
    convert hProd using 1
    dsimp only [M]
    ring
  have hTbound : (T : ℝ) ≤ a * n / 8 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
    calc
      _ ≤ (6 * c * (r : ℝ) * A / (e * a ^ 2)) * 8 :=
        mul_le_mul_of_nonneg_right hTupper (by norm_num)
      _ = a * (48 * c * (r : ℝ) * A / (e * a ^ 3)) := by field_simp; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ ha.le
        refine le_trans ?_ hProd'
        have hAB : A ≤ (1 + C) * f * A * B := calc
          _ = (1 : ℝ) * 1 * A * 1 := by ring
          _ ≤ _ := by gcongr; linarith
        calc
          _ ≤ (48 * c * (r : ℝ)) * ((1 + C) * f * A * B) / (e * a ^ 3) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hAB (by positivity)) (by positivity)
          _ = _ := by ring
  have han : (16 : ℝ) ≤ a * n := by
    have hwa := (mainScale_bounds hv).2.1
    rw [mainThreshold_eq_mul_scale] at hN
    calc
      _ = (4 : ℝ) * 4 := by norm_num
      _ ≤ (K : ℝ) * (a * mainScale p d) := by gcongr
      _ = a * ((K : ℝ) * mainScale p d) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hN ha.le
  obtain ⟨hn'le, hn'ratio, hdrop, hdiv⟩ := mainTruncation_bounds hT ha1 hTbound
  obtain ⟨hn'0, _, _, ha'⟩ := preprocessedCount_bounds hn'le hn'ratio hv.2.2.2.2.1 han
  have hv' := preprocessed_valid hv hn'le hn'ratio han
  have hShape := preprocessed_blockShape hv.2.2.2.2.1 hn'le hn'ratio han hT hdiv hTbound
  have hnR' : (0 : ℝ) < n' := by exact_mod_cast hn'0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hv.1
  have hnle : (n' : ℝ) ≤ n := by exact_mod_cast hn'le
  let a' : ℝ := p'.α
  have ha'0 : 0 < a' := (show 0 < a / 2 by positivity).trans_le ha'
  have hαLow : a / 2 ≤ a' := ha'
  have hr' : (rank p'.model a' p'.t : ℝ) ≤ r := by
    exact_mod_cast rank_antitone (m := p.model) (show 0 < a / 2 by positivity) hαLow hv.2.2.1
  have hf' : (subsampleFactor p'.t (rank p'.model a' p'.t) : ℝ) ≤ f := by
    exact_mod_cast subsampleFactor_monotone p.t (show rank p.model a' p.t ≤ r by exact_mod_cast hr')
  let U := 2 * (n : ℝ) * d * R / (a * b)
  let U' := 2 * (n' : ℝ) * d * R / (a' * b)
  have hU0 : 0 < U := by dsimp [U]; positivity
  have hU'0 : 0 < U' := by dsimp [U']; positivity
  have hU : Real.log U = A := by dsimp [U, A, mainBlockLog]; congr 1; ring
  have hU'b : U' ≤ 2 * U := calc
    _ ≤ 2 * (n : ℝ) * d * R / ((a / 2) * b) := by dsimp only [U']; gcongr
    _ = _ := by dsimp only [U]; field_simp
  have hLogFirst : Real.log U' ≤ 2 * A := calc
    _ ≤ Real.log (2 * U) := Real.log_le_log hU'0 hU'b
    _ = Real.log 2 + A := by rw [Real.log_mul (by norm_num) hU0.ne', hU]
    _ ≤ _ := by linarith [Real.log_two_lt_d9]
  have hLogSecond : Real.log (3 * (n' : ℝ) / b) ≤ B := by
    change _ ≤ Real.log ((3 / b) * n)
    apply Real.log_le_log (by positivity)
    rw [show 3 / b * (n : ℝ) = 3 * (n : ℝ) / b by ring]
    gcongr
  refine ⟨hn'le, hn'ratio, hdrop, han, ha', hv', hShape, ?_, ?_⟩
  · change C * (rank p'.model a' p'.t : ℝ) / (e * a' ^ 2) * Real.log U' ≤ (T : ℝ)
    have hFactor : C * (rank p'.model a' p'.t : ℝ) / (e * a' ^ 2) ≤
        (C * r) / (e * (a / 2) ^ 2) := by gcongr
    calc
      _ ≤ (C * r) / (e * (a / 2) ^ 2) * (2 * A) :=
        (mul_le_mul_of_nonneg_left hLogFirst (by positivity)).trans
          (mul_le_mul_of_nonneg_right hFactor (by positivity))
      _ = 8 * C * (r : ℝ) * A / (e * a ^ 2) := by field_simp; ring
      _ ≤ H := by dsimp only [H]; gcongr
      _ ≤ _ := hTlow
  · change C * (subsampleFactor p'.t (rank p'.model a' p'.t) : ℝ) / a' *
      Real.log (3 * (n' : ℝ) / b) ≤ (n' : ℝ) / T
    have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
    apply (le_div_iff₀ hT0).2
    have hFirst : C * (subsampleFactor p'.t (rank p'.model a' p'.t) : ℝ) / a' ≤
        C * f / (a / 2) := by gcongr
    calc
      _ ≤ (C * f / (a / 2) * B) * (6 * c * (r : ℝ) * A / (e * a ^ 2)) := by
        apply (mul_le_mul_of_nonneg_right _ hT0.le).trans
          (mul_le_mul_of_nonneg_left hTupper (by positivity))
        exact (mul_le_mul_of_nonneg_left hLogSecond (by positivity)).trans
          (mul_le_mul_of_nonneg_right hFirst hB0.le)
      _ = (12 * c * C * (r : ℝ) * f * A * B / (e * a ^ 3)) := by field_simp; ring
      _ ≤ (n : ℝ) / 4 := by
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).2
        refine le_trans ?_ hProd'
        rw [show (12 * c * C * (r : ℝ) * f * A * B / (e * a ^ 3)) * 4 =
          48 * c * C * (r : ℝ) * f * A * B / (e * a ^ 3) by ring]
        gcongr
        linarith
      _ ≤ _ := by linarith

end ListDecoding
