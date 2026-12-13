module

public import ListDecoding.MainComputableChoice

@[expose] public section

namespace ListDecoding

/-- A computable upper estimate of the natural logarithm on positive rational inputs. -/
def rationalLogUpper (x : ℚ) : ℕ := Nat.clog 2 ⌈x⌉₊

theorem rationalLogUpper_bounds {x : ℚ} (hx : 1 ≤ x) :
    Real.log (x : ℝ) ≤ (rationalLogUpper x : ℝ) ∧
      (rationalLogUpper x : ℝ) ≤ 1 + 2 * Real.log (x : ℝ) := by
  let q := ⌈x⌉₊
  let k := rationalLogUpper x
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := zero_lt_one.trans_le hx1
  have hxlog := Real.log_nonneg hx1
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2' : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlo := Nat.le_pow_clog (by decide : 1 < 2) q
  have hlorat : x ≤ (2 : ℚ) ^ k := (Nat.le_ceil x).trans (by exact_mod_cast hlo)
  have hloreal : (x : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hlorat
  have hloLog := Real.log_le_log hx0 hloreal
  rw [Real.log_pow] at hloLog
  refine ⟨hloLog.trans (by simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hlog2' (Nat.cast_nonneg k)), ?_⟩
  by_cases hq : 1 < q
  · have hk : 0 < k := Nat.clog_pos (by decide) hq
    have hhi := Nat.pow_pred_clog_lt_self 2 hq
    have hhirat : (2 : ℚ) ^ k.pred < x := by exact_mod_cast Nat.lt_ceil.mp hhi
    have hhireal : (2 : ℝ) ^ k.pred < (x : ℝ) := by exact_mod_cast hhirat
    have hhipred := Real.log_lt_log (by positivity : 0 < (2 : ℝ) ^ k.pred) hhireal
    rw [Real.log_pow] at hhipred
    have hpred : (k.pred : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.succ_pred_eq_of_pos hk
    have hmul := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg k.pred)
    linarith
  · have hzero : k = 0 := Nat.clog_of_right_le_one (Nat.le_of_not_gt hq) 2
    change (k : ℝ) ≤ _
    simp only [hzero, Nat.cast_zero]
    linarith

/-- The nested logarithms in the frozen sample rate have a computable common majorant. -/
def rationalPublicLog (p : Parameters) (d : ℕ) : ℕ :=
  1 + rationalLogUpper (d + 1 : ℚ) +
    rationalLogUpper (1 + (rationalLogUpper p.R : ℚ)) +
    rationalLogUpper (1 / p.α) + rationalLogUpper (1 / p.ε) +
    rationalLogUpper (1 / p.β)

theorem rationalPublicLog_bounds {p : Parameters} {n d : ℕ} (hv : p.Valid n d 2) :
    publicLog p d ≤ (rationalPublicLog p d : ℝ) ∧
      (rationalPublicLog p d : ℝ) ≤ 10 * publicLog p d := by
  obtain ⟨_, hd, _, _, ha, ha1, he, he1, hb, hb1, hR, _⟩ := hv
  have hR1 : (1 : ℚ) ≤ p.R := by linarith
  have hd1 : (1 : ℚ) ≤ (d : ℚ) + 1 := by linarith [Nat.cast_nonneg (α := ℚ) d]
  have ha2 : (1 : ℚ) ≤ 1 / p.α := (le_div_iff₀ ha).2 (by simpa using ha1)
  have he2 : (1 : ℚ) ≤ 1 / p.ε := (le_div_iff₀ he).2 (by simpa using he1)
  have hb2 : (1 : ℚ) ≤ 1 / p.β := (le_div_iff₀ hb).2 (by linarith)
  have hR2 : (2 : ℝ) ≤ p.R := by exact_mod_cast hR
  let r := rationalLogUpper p.R
  let ℓ := Real.log (p.R : ℝ)
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2' : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hℓ : (1 / 2 : ℝ) ≤ ℓ := hlog2.trans (Real.log_le_log (by norm_num) hR2)
  obtain ⟨hRlo, hRhi⟩ := rationalLogUpper_bounds hR1
  have hr4 : (r : ℝ) ≤ 4 * ℓ := by linarith
  have hNested1 : (1 : ℚ) ≤ 1 + (r : ℚ) := by linarith [Nat.cast_nonneg (α := ℚ) r]
  obtain ⟨hNlo, hNhi⟩ := rationalLogUpper_bounds hNested1
  push_cast at hNlo hNhi
  have hNestedLow : Real.log (1 + ℓ) ≤ Real.log (1 + (r : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hNestedHigh : Real.log (1 + (r : ℝ)) ≤ 2 + Real.log (1 + ℓ) := calc
    _ ≤ Real.log (4 * (1 + ℓ)) := Real.log_le_log (by positivity) (by linarith)
    _ = Real.log 4 + Real.log (1 + ℓ) := Real.log_mul (by norm_num) (by linarith)
    _ ≤ _ := by
      have hh : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        norm_num
        linarith
      linarith
  obtain ⟨hdlo, hdhi⟩ := rationalLogUpper_bounds hd1
  obtain ⟨halo, hahi⟩ := rationalLogUpper_bounds ha2
  obtain ⟨helo, hehi⟩ := rationalLogUpper_bounds he2
  obtain ⟨hblo, hbhi⟩ := rationalLogUpper_bounds hb2
  push_cast at hdlo hdhi halo hahi helo hehi hblo hbhi
  have hdlog := Real.log_nonneg (show (1 : ℝ) ≤ d + 1 by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hNlog := Real.log_nonneg (show (1 : ℝ) ≤ 1 + ℓ by linarith)
  have halog := Real.log_nonneg (show (1 : ℝ) ≤ 1 / (p.α : ℝ) by exact_mod_cast ha2)
  have helog := Real.log_nonneg (show (1 : ℝ) ≤ 1 / (p.ε : ℝ) by exact_mod_cast he2)
  have hblog := Real.log_nonneg (show (1 : ℝ) ≤ 1 / (p.β : ℝ) by exact_mod_cast hb2)
  unfold rationalPublicLog publicLog
  push_cast
  dsimp only [ℓ, r] at *
  exact ⟨by linarith, by linarith⟩

/-- A rational comparison for the exact inverse fractional power in the frozen rate. -/
def inversePowerTest (p : Parameters) (k : ℕ) : Bool :=
  decide (1 ≤ (k : ℚ) ^ p.t * p.α ^ 2)

def inversePowerCeil (p : Parameters) (n : ℕ) : ℕ :=
  ((List.range (n ^ 2 + 1)).find? (inversePowerTest p)).getD 1

theorem inversePowerCeil_eq {p : Parameters} {n d : ℕ} (hv : p.Valid n d 2) :
    inversePowerCeil p n = ⌈(p.α : ℝ) ^ (-(2 : ℝ) / (p.t : ℝ))⌉₊ := by
  let a : ℝ := p.α
  let z : ℝ := -(2 : ℝ) / (p.t : ℝ)
  let q := ⌈a ^ z⌉₊
  have ha : 0 < a := by dsimp [a]; exact_mod_cast hv.2.2.2.2.1
  have ha1 : a ≤ 1 := by dsimp [a]; exact_mod_cast hv.2.2.2.2.2.1
  have hn : (0 : ℝ) < n := by exact_mod_cast hv.1
  have ht' := hv.2.2.1
  have ht : 0 < p.t := by omega
  have ht2 : (2 : ℝ) ≤ p.t := by exact_mod_cast ht'
  have htR : (0 : ℝ) < p.t := by exact_mod_cast ht
  have hzt : z * (p.t : ℝ) = -2 := by dsimp [z]; field_simp
  have hpow : (a ^ z) ^ p.t = (1 : ℝ) / a ^ 2 := by
    rw [← Real.rpow_natCast (a ^ z), ← Real.rpow_mul ha.le, hzt,
      Real.rpow_neg ha.le, Real.rpow_two, one_div]
  have htest (k : ℕ) : inversePowerTest p k = true ↔ q ≤ k := by
    rw [inversePowerTest, decide_eq_true_eq, ← Rat.cast_le (K := ℝ)]
    push_cast
    change (1 : ℝ) ≤ (k : ℝ) ^ p.t * a ^ 2 ↔ q ≤ k
    rw [← div_le_iff₀ (show 0 < a ^ 2 by positivity), ← hpow,
      pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg _) ht.ne']
    exact Nat.ceil_le.symm
  have hCount : (inlierCount p.α n : ℝ) = a * n := hv.2.2.2.2.2.2.2.2.2.2.2
  have hcount : 0 < inlierCount p.α n := by
    have hh : (0 : ℝ) < inlierCount p.α n := hCount.symm ▸ mul_pos ha hn
    exact_mod_cast hh
  have hnα : a⁻¹ ≤ (n : ℝ) := by
    rw [← one_div, div_le_iff₀ ha, mul_comm]
    have hh : (1 : ℝ) ≤ inlierCount p.α n := by exact_mod_cast hcount
    exact hCount ▸ hh
  have hExp : -2 ≤ z := by
    dsimp [z]
    apply (le_div_iff₀ htR).2
    linarith
  have hhi : a ^ z ≤ (n : ℝ) ^ 2 := calc
    _ ≤ a ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ha ha1 hExp
    _ = (a⁻¹) ^ 2 := by rw [Real.rpow_neg ha.le, Real.rpow_two, inv_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hnα _
  have hq : q ≤ n ^ 2 := Nat.ceil_le.mpr (by push_cast; exact hhi)
  have hfind : (List.range (n ^ 2 + 1)).find? (inversePowerTest p) = some q := by
    apply List.find?_eq_some_iff_getElem.mpr
    refine ⟨(htest q).mpr le_rfl, q, ?_, List.getElem_range _, ?_⟩
    · rw [List.length_range]
      omega
    · intro j hj
      rw [List.getElem_range]
      have hno : ¬ inversePowerTest p j = true := fun h ↦ (not_le_of_gt hj) ((htest j).mp h)
      simpa using hno
  unfold inversePowerCeil
  rw [hfind, Option.getD_some]

/-- The rational replacement for the common fractional factor in the frozen sample rate. -/
def rationalPowerUpper (p : Parameters) (n : ℕ) : ℚ := 2 / (inversePowerCeil p n : ℚ)

theorem rationalPowerUpper_bounds {p : Parameters} {n d : ℕ} (hv : p.Valid n d 2) :
    (p.α : ℝ) ^ (2 / (p.t : ℝ)) ≤ (rationalPowerUpper p n : ℝ) ∧
      (rationalPowerUpper p n : ℝ) ≤ 2 * (p.α : ℝ) ^ (2 / (p.t : ℝ)) := by
  let a : ℝ := p.α
  let z : ℝ := 2 / (p.t : ℝ)
  let m := a ^ (-z)
  have ha : 0 < a := by dsimp [a]; exact_mod_cast hv.2.2.2.2.1
  have ha1 : a ≤ 1 := by dsimp [a]; exact_mod_cast hv.2.2.2.2.2.1
  have ht' := hv.2.2.1
  have htR : (0 : ℝ) < p.t := by exact_mod_cast (show 0 < p.t by omega)
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hm : 1 ≤ m := rpow_ge_one ha ha1 (neg_nonpos.mpr hz0)
  have hQ : inversePowerCeil p n = ⌈m⌉₊ := by
    rw [inversePowerCeil_eq hv]
    congr 2
    dsimp [z]
    ring
  have hQlo : m ≤ (inversePowerCeil p n : ℝ) := hQ ▸ Nat.le_ceil m
  have hQhi : (inversePowerCeil p n : ℝ) ≤ 2 * m := by
    rw [hQ]
    linarith [Nat.ceil_lt_add_one (show 0 ≤ m by linarith)]
  have hQpos : (0 : ℝ) < inversePowerCeil p n := by linarith
  have hm0 : 0 < m := by linarith
  have hinv : 1 / m = a ^ z := by dsimp [m]; rw [Real.rpow_neg ha.le, one_div, inv_inv]
  have hR : (rationalPowerUpper p n : ℝ) = 2 / (inversePowerCeil p n : ℝ) := by
    simp [rationalPowerUpper]
  rw [hR, ← show 1 / m = (p.α : ℝ) ^ (2 / (p.t : ℝ)) from hinv]
  refine ⟨?_, ?_⟩
  · calc
      _ = 2 / (2 * m) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hQpos hQhi
  · calc
      _ ≤ 2 / m := div_le_div_of_nonneg_left (by norm_num) hm0 hQlo
      _ = _ := by ring


def rationalDimensionMass (p : Parameters) (n d : ℕ) : ℚ :=
  d * rationalPowerUpper p n ^ 2 / p.α ^ 7

def rationalBlockTerm (p : Parameters) (n : ℕ) : ℚ :=
  if p.t = 2 then 70 ^ 2 / p.α ^ 5
  else 70 ^ (p.t + 1) * rationalPowerUpper p n / p.α ^ (2 * p.t + 3)

def rationalMainScale (p : Parameters) (n d : ℕ) : ℚ :=
  ((p.t : ℚ) + 1) ^ 2 * rationalLogUpper p.R * (rationalPublicLog p 1 : ℚ) ^ 2 / p.ε *
    (rationalDimensionMass p n d + rationalBlockTerm p n)

/-- The rational sample check has constant-factor slack in both directions. -/
theorem rationalMainScale_bounds {p : Parameters} {n d : ℕ} (hv : p.Valid n d 2) :
    mainScale p d ≤ (rationalMainScale p n d : ℝ) ∧
      (rationalMainScale p n d : ℝ) ≤ 1600 * mainScale p d := by
  let a : ℝ := p.α
  let z : ℝ := 2 / (p.t : ℝ)
  let r := a ^ z
  let u : ℝ := rationalPowerUpper p n
  let F := dimensionMass p d
  let G := blockTerm p.t p.α
  let L := mainPublicLog p
  let L' : ℝ := rationalPublicLog p 1
  let ℓ := Real.log (p.R : ℝ)
  let ℓ' : ℝ := rationalLogUpper p.R
  have ha : 0 < a := by dsimp [a]; exact_mod_cast hv.2.2.2.2.1
  have he : (0 : ℝ) < p.ε := by exact_mod_cast hv.2.2.2.2.2.2.1
  have hR2 : (2 : ℝ) ≤ p.R := by exact_mod_cast hv.2.2.2.2.2.2.2.2.2.2.1
  have hR1 : (1 : ℚ) ≤ p.R := by linarith [hv.2.2.2.2.2.2.2.2.2.2.1]
  have hℓhalf : (1 / 2 : ℝ) ≤ ℓ :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) hR2)
  obtain ⟨hℓlo, hℓhi⟩ := rationalLogUpper_bounds hR1
  have hℓ4 : ℓ' ≤ 4 * ℓ := by linarith
  have hℓ0 : 0 ≤ ℓ := by linarith
  obtain ⟨hLlo, hLhi⟩ := rationalPublicLog_bounds hv.unitDimension
  obtain ⟨hL, _, _, _, _, _⟩ := publicLog_bounds hv.unitDimension
  have hL0 : 0 ≤ L := by linarith
  obtain ⟨hRlo, hRhi⟩ := rationalPowerUpper_bounds hv
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hu0 : 0 ≤ u := hr0.trans hRlo
  have hF : F = (d : ℝ) * r ^ 2 / a ^ 7 := by
    dsimp only [F, dimensionMass, r]
    rw [show -7 + 4 / (p.t : ℝ) = z * 2 - 7 by dsimp [z]; ring,
      Real.rpow_sub ha, Real.rpow_mul ha.le, Real.rpow_two,
      show (7 : ℝ) = (7 : ℕ) by norm_num, Real.rpow_natCast, ← mul_div_assoc]
  have hF' : (rationalDimensionMass p n d : ℝ) = d * u ^ 2 / a ^ 7 := by
    dsimp only [rationalDimensionMass, u, a]
    push_cast
    rfl
  have hFlo : F ≤ (rationalDimensionMass p n d : ℝ) := by
    rw [hF, hF']
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hRlo 2) (Nat.cast_nonneg d)) (by positivity)
  have hFhi : (rationalDimensionMass p n d : ℝ) ≤ 4 * F := by
    rw [hF, hF']
    calc
      _ ≤ (d : ℝ) * (2 * r) ^ 2 / a ^ 7 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0 hRhi 2) (Nat.cast_nonneg d)) (by positivity)
      _ = _ := by ring
  have hGlohi : G ≤ (rationalBlockTerm p n : ℝ) ∧
      (rationalBlockTerm p n : ℝ) ≤ 4 * G := by
    by_cases ht : p.t = 2
    · have hEq : (rationalBlockTerm p n : ℝ) = G := by
        simp only [rationalBlockTerm, G, blockTerm, ht, ite_true]
        push_cast
        rfl
      rw [hEq]
      have hG0 : 0 ≤ G := by simp only [G, blockTerm, ht, ite_true]; positivity
      exact ⟨le_rfl, by linarith⟩
    have hG : G = (70 : ℝ) ^ (p.t + 1) * r / a ^ (2 * p.t + 3) := by
      dsimp only [G, blockTerm]
      rw [ite_eq_right ht]
      rw [show -2 * (p.t : ℝ) - 3 + 2 / (p.t : ℝ) = z - ((2 * p.t + 3 : ℕ) : ℝ) by
          dsimp [z]; push_cast; ring,
        Real.rpow_sub ha, Real.rpow_natCast, ← mul_div_assoc]
    have hG' : (rationalBlockTerm p n : ℝ) = (70 : ℝ) ^ (p.t + 1) * u / a ^ (2 * p.t + 3) := by
      simp only [rationalBlockTerm, ite_eq_right ht, u, a]
      push_cast
      rfl
    rw [hG, hG']
    refine ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRlo (by positivity)) (by positivity), ?_⟩
    calc
      _ ≤ (70 : ℝ) ^ (p.t + 1) * (2 * r) / a ^ (2 * p.t + 3) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRhi (by positivity)) (by positivity)
      _ = 2 * ((70 : ℝ) ^ (p.t + 1) * r / a ^ (2 * p.t + 3)) := by ring
      _ ≤ _ := by
        have hh : 0 ≤ (70 : ℝ) ^ (p.t + 1) * r / a ^ (2 * p.t + 3) := by positivity
        linarith only [hh]
  have hForm : mainScale p d = ((p.t : ℝ) + 1) ^ 2 * ℓ * L ^ 2 / (p.ε : ℝ) * (F + G) := by
    simp only [mainScale, mainThreshold, one_mul, F, dimensionMass, G, ℓ, L]
  let V := (rationalDimensionMass p n d : ℝ) + (rationalBlockTerm p n : ℝ)
  have hForm' : (rationalMainScale p n d : ℝ) =
      ((p.t : ℝ) + 1) ^ 2 * ℓ' * L' ^ 2 / (p.ε : ℝ) * V := by
    dsimp only [rationalMainScale, ℓ', L', V]
    push_cast
    rfl
  have hVlo : F + G ≤ V := add_le_add hFlo hGlohi.1
  have hVhi : V ≤ 4 * (F + G) := by
    have h := add_le_add hFhi hGlohi.2
    dsimp only [V]
    linarith only [h]
  obtain ⟨hf1, hg1, _, _⟩ := mainMass_bounds hv
  have hFG0 : 0 ≤ F + G := by linarith
  have hV0 : 0 ≤ V := hFG0.trans hVlo
  have hℓ'0 : 0 ≤ ℓ' := hℓ0.trans hℓlo
  have hL'0 : 0 ≤ L' := hL0.trans hLlo
  rw [hForm, hForm']
  refine ⟨?_, ?_⟩
  · gcongr
  calc
    _ ≤ ((p.t : ℝ) + 1) ^ 2 * (4 * ℓ) * (10 * L) ^ 2 / (p.ε : ℝ) * (4 * (F + G)) := by
      gcongr
    _ = _ := by ring

/-- The wrapper can test this public sample condition using only rational arithmetic. -/
def mainSampleGate (K : ℕ) (p : Parameters) (n d : ℕ) : Bool :=
  decide ((K : ℚ) * rationalMainScale p n d ≤ n)

theorem mainSampleGate_sound {K n d : ℕ} {p : Parameters} (hv : p.Valid n d 2)
    (h : mainSampleGate K p n d = true) : mainThreshold K p d ≤ n := by
  rw [mainSampleGate, decide_eq_true_eq] at h
  have hR : ((K : ℚ) * rationalMainScale p n d : ℝ) ≤ n := by exact_mod_cast h
  push_cast at hR
  rw [mainThreshold_eq_mul_scale]
  exact (mul_le_mul_of_nonneg_left (rationalMainScale_bounds hv).1 (Nat.cast_nonneg K)).trans hR

theorem mainSampleGate_complete {K n d : ℕ} {p : Parameters} (hv : p.Valid n d 2)
    (h : mainThreshold (1600 * (K : ℝ)) p d ≤ n) : mainSampleGate K p n d = true := by
  rw [mainSampleGate, decide_eq_true_eq, ← Rat.cast_le (K := ℝ)]
  push_cast
  rw [mainThreshold_eq_mul_scale] at h
  calc
    _ ≤ (K : ℝ) * (1600 * mainScale p d) :=
      mul_le_mul_of_nonneg_left (rationalMainScale_bounds hv).2 (Nat.cast_nonneg K)
    _ = 1600 * (K : ℝ) * mainScale p d := by ring
    _ ≤ _ := h

end ListDecoding
