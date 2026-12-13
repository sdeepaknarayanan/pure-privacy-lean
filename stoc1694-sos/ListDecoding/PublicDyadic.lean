module

public import ListDecoding.PublicRoots

/-!
# Exact dyadic parameter choices

The binary floor identifies the largest power of two below a positive rational.
Integer division of that floor obtains the dyadic cutoff for a positive root.
-/

@[expose] public section

namespace ListDecoding

private theorem clogQ_int_eq_ceil {x : ℚ} (hx : 1 ≤ x) :
    (MaxCut.clogQ x : ℤ) = ⌈Real.log (x : ℝ) / Real.log 2⌉ := by
  rw [← hkmnCeilLog_eq_clogQ (show 0 < x by linarith), Cited.hkmnCeilLog]
  apply Int.natCast_ceil_eq_ceil
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast hx)) (Real.log_nonneg (by norm_num))

theorem rationalBinaryFloor_eq {x : ℚ} (hx : 0 < x) :
    rationalBinaryFloor x = ⌊Real.log (x : ℝ) / Real.log 2⌋ := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold rationalBinaryFloor
  split
  · rename_i h1
    have hInv : 1 ≤ x⁻¹ := (le_inv_comm₀ zero_lt_one hx).mpr (by simpa using h1.le)
    rw [clogQ_int_eq_ceil hInv, Rat.cast_inv, Real.log_inv, neg_div, Int.ceil_neg, neg_neg]
  · rename_i h1
    have h1' : 1 ≤ x := le_of_not_gt h1
    let j := MaxCut.clogQ x
    have hj : (j : ℤ) = ⌈Real.log (x : ℝ) / Real.log 2⌉ := clogQ_int_eq_ceil h1'
    dsimp only
    change (if x = (2 : ℚ) ^ j then (j : ℤ) else (j : ℤ) - 1) = _
    split
    · rename_i he
      have heR : (x : ℝ) = (2 : ℝ) ^ j := by exact_mod_cast he
      rw [heR, Real.log_pow, mul_div_cancel_right₀ _ hl2.ne', Int.floor_natCast]
    · rename_i he
      symm
      apply Int.floor_eq_iff.mpr
      push_cast
      have hlog : Real.log (x : ℝ) / Real.log 2 < (j : ℝ) := by
        apply (div_lt_iff₀ hl2).mpr
        rw [← Real.log_pow]
        apply Real.log_lt_log hxR
        exact_mod_cast (lt_of_le_of_ne (MaxCut.le_two_pow_clogQ x) he)
      have hjlt := Int.ceil_lt_add_one (Real.log (x : ℝ) / Real.log 2)
      rw [← hj, Int.cast_natCast] at hjlt
      constructor <;> linarith

theorem rationalPowerFloor_eq {t : ℕ} {value : ℚ} {cutoff : ℝ} (ht : 0 < t)
    (hc : 0 < cutoff) (hvalue : (value : ℝ) = cutoff ^ t) :
    (rationalPowerFloor t value : ℝ) =
      (2 : ℝ) ^ (⌊Real.log cutoff / Real.log 2⌋ : ℤ) := by
  have hv : 0 < value := by
    have hvR : (0 : ℝ) < value := hvalue ▸ pow_pos hc t
    exact_mod_cast hvR
  have htR : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  unfold rationalPowerFloor
  push_cast
  rw [rationalBinaryFloor_eq hv, ← Int.floor_div_natCast, hvalue, Real.log_pow]
  congr 2
  field_simp

theorem finiteSketchTolerance_eq (p : Parameters) (ht : 0 < p.t) (hα : 0 < p.α) (hR : 0 < p.R) :
    (finiteSketchTolerance p : ℝ) = sketchTolerance p := by
  let k : ℕ := if p.model = .additive then 2 else 4
  let a : ℝ := p.α
  let R : ℝ := p.R
  let t : ℝ := p.t
  let b := t * a ^ (1 - (k : ℝ) / t) / 6
  let c := min b (R ^ 2)
  let value := min (((p.t : ℚ) / 6) ^ p.t * p.α ^ p.t / p.α ^ k) ((p.R ^ 2) ^ p.t)
  have ha : 0 < a := by dsimp [a]; exact_mod_cast hα
  have hr : 0 < R := by dsimp [R]; exact_mod_cast hR
  have htR : 0 < t := by dsimp [t]; exact_mod_cast ht
  have hb : 0 < b := by dsimp [b]; positivity
  have hc : 0 < c := lt_min hb (by positivity)
  have hpow : b ^ p.t = (t / 6) ^ p.t * a ^ p.t / a ^ k := by
    have he : (1 - (k : ℝ) / t) * (p.t : ℝ) = (p.t : ℝ) - k := by
      change (1 - (k : ℝ) / t) * t = t - k
      field_simp
    have hαpow : (a ^ (1 - (k : ℝ) / t)) ^ p.t = a ^ p.t / a ^ k := by
      rw [← Real.rpow_natCast (a ^ _), ← Real.rpow_mul ha.le, he, Real.rpow_sub ha,
        Real.rpow_natCast, Real.rpow_natCast]
    dsimp [b]
    rw [show t * a ^ (1 - (k : ℝ) / t) / 6 = (t / 6) * a ^ (1 - (k : ℝ) / t) by ring,
      mul_pow, hαpow, mul_div_assoc]
  have hmin : c ^ p.t = min (b ^ p.t) ((R ^ 2) ^ p.t) := by
    dsimp [c]
    by_cases h : b ≤ R ^ 2
    · rw [min_eq_left h, min_eq_left (pow_le_pow_left₀ hb.le h _)]
    · have hh := le_of_not_ge h
      rw [min_eq_right hh, min_eq_right (pow_le_pow_left₀ (sq_nonneg R) hh _)]
  have hv : (value : ℝ) = c ^ p.t := by
    dsimp [value]
    push_cast
    rw [hmin, hpow]
  change (rationalPowerFloor p.t value : ℝ) = _
  rw [rationalPowerFloor_eq ht hc hv]
  unfold sketchTolerance
  dsimp only [c, b, a, t, R, k]
  congr 4
  split <;> norm_num

end ListDecoding
