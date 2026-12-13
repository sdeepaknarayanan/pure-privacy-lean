module

public import ListDecoding.MainThresholdAnalysis

@[expose] public section

namespace ListDecoding

/-- The exact A.73 tolerance is at least one sixth of the effective inlier fraction. -/
theorem sketchTolerance_ge_fraction {p : Parameters} (ht : 2 ≤ p.t)
    (ha : (0 : ℝ) < p.α) (ha1 : (p.α : ℝ) ≤ 1) (hR : (1 : ℝ) ≤ p.R) :
    (p.α : ℝ) / 6 ≤ sketchTolerance p := by
  let a : ℝ := p.α
  let t : ℝ := p.t
  let k : ℝ := if p.model = .additive then 2 else 4
  let u := min (t * a ^ (1 - k / t) / 6) ((p.R : ℝ) ^ 2)
  let z := ⌊Real.log u / Real.log 2⌋
  have ht' : 2 ≤ t := by dsimp [t]; exact_mod_cast ht
  have ht0 : 0 < t := by linarith
  have hk : 0 ≤ k := by dsimp [k]; split <;> norm_num
  have hz : 1 - k / t ≤ 1 := by linarith [div_nonneg hk ht0.le]
  have haPower : a ≤ a ^ (1 - k / t) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ha ha1 hz
  have hu : a / 3 ≤ u := by
    apply le_min
    · have h := mul_le_mul ht' haPower ha.le ht0.le
      linarith
    · nlinarith [sq_nonneg ((p.R : ℝ) - 1)]
  have hu0 : 0 < u := (show 0 < a / 3 by positivity).trans_le hu
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hf := Int.lt_floor_add_one (Real.log u / Real.log 2)
  change Real.log u / Real.log 2 < (z : ℝ) + 1 at hf
  have hf' := (div_lt_iff₀ hlog2).1 hf
  have hDyadic : u / 2 ≤ (2 : ℝ) ^ z := by
    apply (Real.le_zpow_iff_log_le (by positivity) (by norm_num)).2
    rw [Real.log_div hu0.ne' (by norm_num)]
    linarith
  change a / 6 ≤ (2 : ℝ) ^ z
  exact (by linarith : a / 6 ≤ u / 2).trans hDyadic

private theorem recoveryRank_le_fraction {p : Parameters} {n d : ℕ} (hv : p.Valid n d 2)
    {a' : ℝ} (ha' : (p.α : ℝ) / 2 ≤ a') :
    (recoveryRank p.model a' p.t : ℝ) ≤ 12545 * (p.α : ℝ) ^ (-4 + 4 / (p.t : ℝ)) := by
  let a : ℝ := p.α
  let z : ℝ := -4 + 4 / (p.t : ℝ)
  have ha : 0 < a := by dsimp [a]; exact_mod_cast hv.2.2.2.2.1
  have ha1 : a ≤ 1 := by dsimp [a]; exact_mod_cast hv.2.2.2.2.2.1
  have ht : (2 : ℝ) ≤ p.t := by exact_mod_cast hv.2.2.1
  have ht0 : (0 : ℝ) < p.t := by linarith
  have hz0 : z ≤ 0 := by
    have := (div_le_iff₀ ht0).2 (show (4 : ℝ) ≤ 2 * p.t by linarith)
    dsimp [z]
    linarith
  have hz4 : -4 ≤ z := by dsimp [z]; linarith [div_nonneg (show (0 : ℝ) ≤ 4 by norm_num) ht0.le]
  have hae : 1 ≤ a ^ z := rpow_ge_one ha ha1 hz0
  have hpow : a' ^ z ≤ 16 * a ^ z := calc
    _ ≤ (a / 2) ^ z := Real.rpow_le_rpow_of_nonpos (by positivity) ha' hz0
    _ = a ^ z * (2 : ℝ) ^ (-z) := by
      rw [Real.div_rpow ha.le (by norm_num), Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), div_eq_mul_inv]
    _ ≤ a ^ z * (2 : ℝ) ^ (4 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity)
    _ = _ := by rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; ring
  unfold recoveryRank
  let k : ℝ := if p.model = .additive then 324 else 784
  change (⌈k * a' ^ z⌉₊ : ℝ) ≤ 12545 * a ^ z
  have ha'0 : 0 < a' := (by positivity : 0 < a / 2).trans_le ha'
  have hk : 0 ≤ k ∧ k ≤ 784 := by dsimp [k]; split <;> norm_num
  have hceil := Nat.ceil_lt_add_one (mul_nonneg hk.1 (by positivity : 0 ≤ a' ^ z))
  have hnum : k * a' ^ z ≤ 784 * (16 * a ^ z) :=
    mul_le_mul hk.2 hpow (by positivity) (by norm_num)
  linarith

private theorem log_natBound {x k : ℕ} (hx : 0 < x) (hle : x ≤ 2 ^ k) :
    Real.log (x : ℝ) ≤ (k : ℝ) := by
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have hh := Real.log_le_log hx' (show (x : ℝ) ≤ (2 : ℝ) ^ k by exact_mod_cast hle)
  rw [Real.log_pow] at hh
  exact hh.trans (by simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9] : Real.log 2 ≤ 1) (Nat.cast_nonneg k))

private theorem sketchDimension_le_scale {p : Parameters} {n d : ℕ} (hv : p.Valid n d 2)
    {α' : ℚ} (ha' : (p.α : ℝ) / 2 ≤ α') {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) :
    (sketchDimension C c {p with α := α'} d : ℝ) ≤
      (100360 * C + 2 + 22 / c) *
      ((d : ℝ) * (p.α : ℝ) ^ (-4 + 4 / (p.t : ℝ))) * mainPublicLog p := by
  let a : ℝ := p.α
  let b : ℝ := p.β
  let z : ℝ := -4 + 4 / (p.t : ℝ)
  let S := (d : ℝ) * a ^ z
  let L := mainPublicLog p
  let u := ⌈Real.log (16 / b) / Real.log 2⌉₊
  let r := recoveryRank p.model α' p.t
  let q := 4 * C * (d : ℝ) * (r : ℝ) + (u : ℝ) / c
  have ha : 0 < a := by dsimp [a]; exact_mod_cast hv.2.2.2.2.1
  have ha1 : a ≤ 1 := by dsimp [a]; exact_mod_cast hv.2.2.2.2.2.1
  have hb : 0 < b := by dsimp [b]; exact_mod_cast hv.2.2.2.2.2.2.2.2.1
  have hb1 : b ≤ 1 := by
    dsimp [b]
    exact_mod_cast (show p.β ≤ 1 by linarith [hv.2.2.2.2.2.2.2.2.2.1])
  have ht : (2 : ℝ) ≤ p.t := by exact_mod_cast hv.2.2.1
  have ht0 : (0 : ℝ) < p.t := by linarith
  have hz0 : z ≤ 0 := by
    have := (div_le_iff₀ ht0).2 (show (4 : ℝ) ≤ 2 * p.t by linarith)
    dsimp [z]
    linarith
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast hv.2.1
  have hS : 1 ≤ S := one_le_mul_of_one_le_of_one_le hd (rpow_ge_one ha ha1 hz0)
  obtain ⟨hL, _, _, _, _, hbL⟩ := publicLog_bounds hv.unitDimension
  have h16 : Real.log (16 / b) ≤ 5 * L := by
    rw [Real.log_div (by norm_num) hb.ne']
    have hd16 : Real.log 16 ≤ 4 := by exact_mod_cast log_natBound (x := 16) (k := 4) (by decide) (by decide)
    have hbL' : -Real.log b ≤ L := by simpa only [log_div_one] using hbL
    linarith
  have h16n : 0 ≤ Real.log (16 / b) := Real.log_nonneg ((le_div_iff₀ hb).2 (by linarith))
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hu : (u : ℝ) ≤ 11 * L := by
    have hceil := Nat.ceil_lt_add_one (div_nonneg h16n (show 0 ≤ Real.log 2 by linarith))
    have htwo : Real.log (16 / b) / Real.log 2 ≤ 10 * L := calc
      _ ≤ Real.log (16 / b) / (1 / 2) := div_le_div_of_nonneg_left h16n (by norm_num) hl2
      _ ≤ _ := by linarith
    dsimp only [u]
    linarith
  have hr : (r : ℝ) ≤ 12545 * a ^ z := recoveryRank_le_fraction hv ha'
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq : q ≤ 50180 * C * S + (11 * L) / c := by
    dsimp only [q, S]
    calc
      _ ≤ 4 * C * (d : ℝ) * (12545 * a ^ z) + (11 * L) / c := by gcongr
      _ = _ := by ring
  have hceil := Nat.ceil_lt_add_one (Real.sqrt_nonneg q)
  have hceil2 := (pow_le_pow_left₀ (Nat.cast_nonneg (⌈Real.sqrt q⌉₊)) hceil.le 2)
  have hs : (Real.sqrt q + 1) ^ 2 ≤ 2 * q + 2 := by
    nlinarith [Real.sq_sqrt hq0, sq_nonneg (Real.sqrt q - 1)]
  have hDim : (sketchDimension C c {p with α := α'} d : ℝ) =
      (⌈Real.sqrt q⌉₊ : ℝ) ^ 2 := by
    simp only [sketchDimension, q, r, u, b, Nat.cast_pow]
  rw [hDim]
  calc
    _ ≤ 2 * q + 2 := hceil2.trans hs
    _ ≤ 2 * (50180 * C * S + (11 * L) / c) + 2 := by linarith only [hq]
    _ = 100360 * C * S + 2 + 22 * L / c := by ring
    _ ≤ _ := by
      change _ ≤ (100360 * C + 2 + 22 / c) * S * L
      have hSL := one_le_mul_of_one_le_of_one_le hS hL
      calc
        _ ≤ 100360 * C * S * L + 2 * (S * L) + 22 * (S * L) / c := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · simpa only [mul_one] using
              (mul_le_mul_of_nonneg_left hL (show 0 ≤ 100360 * C * S by positivity))
          · simpa only [mul_one] using
              (mul_le_mul_of_nonneg_left hSL (by norm_num : (0 : ℝ) ≤ 2))
          · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (le_mul_of_one_le_left (show 0 ≤ L by linarith) hS) (by norm_num)) hc.le
        _ = _ := by ring


/-- The explicit A.73 threshold on any retained fraction at least half the original fraction. -/
theorem subspaceThreshold_le_mainScale {p : Parameters} {n d : ℕ} (hv : p.Valid n d 2)
    {α' : ℚ} (ha' : (p.α : ℝ) / 2 ≤ α') (ha'1 : (α' : ℝ) ≤ 1)
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) :
    subspaceThreshold C c {p with α := α'} d ≤
      (262144 * (14 * (100360 * C + 2 + 22 / c) + 50)) * mainScale p d := by
  let p' : Parameters := {p with α := α'}
  let a : ℝ := p.α
  let a' : ℝ := α'
  let e : ℝ := p.ε
  let b : ℝ := p.β
  let R : ℝ := p.R
  let ℓ := Real.log R
  let L := mainPublicLog p
  let S := (d : ℝ) * a ^ (-4 + 4 / (p.t : ℝ))
  let η := sketchTolerance p'
  let D := (sketchDimension C c p' d : ℝ)
  let J := 100360 * C + 2 + 22 / c
  have ha : 0 < a := by dsimp [a]; exact_mod_cast hv.2.2.2.2.1
  have ha1 : a ≤ 1 := by dsimp [a]; exact_mod_cast hv.2.2.2.2.2.1
  have ha'0 : 0 < a' := (show 0 < a / 2 by positivity).trans_le ha'
  have he : 0 < e := by dsimp [e]; exact_mod_cast hv.2.2.2.2.2.2.1
  have he1 : e ≤ 1 := by dsimp [e]; exact_mod_cast hv.2.2.2.2.2.2.2.1
  have hb : 0 < b := by dsimp [b]; exact_mod_cast hv.2.2.2.2.2.2.2.2.1
  have hb1 : b ≤ 1 := by
    dsimp [b]
    exact_mod_cast (show p.β ≤ 1 by linarith [hv.2.2.2.2.2.2.2.2.2.1])
  have hR2 : 2 ≤ R := by dsimp [R]; exact_mod_cast hv.2.2.2.2.2.2.2.2.2.2.1
  have hR0 : 0 < R := by linarith
  have hℓ : (1 / 2 : ℝ) ≤ ℓ := by
    dsimp only [ℓ]
    exact (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) hR2)
  have hℓ0 : 0 < ℓ := by linarith
  have ht : (2 : ℝ) ≤ p.t := by exact_mod_cast hv.2.2.1
  have ht0 : (0 : ℝ) < p.t := by linarith
  have hz0 : -4 + 4 / (p.t : ℝ) ≤ 0 := by
    have := (div_le_iff₀ ht0).2 (show (4 : ℝ) ≤ 2 * p.t by linarith)
    linarith
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast hv.2.1
  have hS : 1 ≤ S := one_le_mul_of_one_le_of_one_le hd (rpow_ge_one ha ha1 hz0)
  obtain ⟨hL, _, _, haL, heL, hbL⟩ := publicLog_bounds hv.unitDimension
  have haL' : -Real.log a ≤ L := by simpa only [log_div_one] using haL
  have heL' : -Real.log e ≤ L := by simpa only [log_div_one] using heL
  have hbL' : -Real.log b ≤ L := by simpa only [log_div_one] using hbL
  have hη : a' / 6 ≤ η :=
    sketchTolerance_ge_fraction (p := p') hv.2.2.1 ha'0 ha'1
      (show 1 ≤ R by linarith)
  have hη0 : 0 < η := (show 0 < a' / 6 by positivity).trans_le hη
  have hD : D ≤ J * S * L := sketchDimension_le_scale hv ha' hC hc
  have hRdiv : 1 ≤ R ^ 2 / a := by
    apply (le_div_iff₀ ha).2
    nlinarith
  have hηratio : (2 * R ^ 2 + η) / η ≤ 25 * R ^ 2 / a := calc
    _ = 1 + 2 * R ^ 2 / η := by field_simp; ring
    _ ≤ 1 + 2 * R ^ 2 / (a' / 6) := by gcongr
    _ = 1 + 12 * R ^ 2 / a' := by ring
    _ ≤ 1 + 12 * R ^ 2 / (a / 2) := by gcongr
    _ ≤ _ := by
      have hh : 12 * R ^ 2 / (a / 2) = 24 * (R ^ 2 / a) := by ring
      rw [hh, mul_div_assoc]
      linarith
  have hηlog : Real.log ((2 * R ^ 2 + η) / η) ≤ 14 * ℓ * L := calc
    _ ≤ Real.log (25 * R ^ 2 / a) := Real.log_le_log (by positivity) hηratio
    _ = Real.log 25 + 2 * ℓ - Real.log a := by
      rw [Real.log_div (by positivity) ha.ne', Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast
      rfl
    _ ≤ _ := by
      have hlog25 : Real.log 25 ≤ 5 := by exact_mod_cast log_natBound (x := 25) (k := 5) (by decide) (by decide)
      have h1 := mul_le_mul_of_nonneg_left hL hℓ0.le
      have h2 := mul_le_mul_of_nonneg_right hℓ (show 0 ≤ L by linarith)
      nlinarith
  have hηlog0 : 0 ≤ Real.log ((2 * R ^ 2 + η) / η) := by
    apply Real.log_nonneg ((le_div_iff₀ hη0).2 ?_)
    linarith [sq_nonneg R]
  have hlog12 : Real.log (12 / b) ≤ 5 * L := by
    rw [Real.log_div (by norm_num) hb.ne']
    have hlog : Real.log 12 ≤ 4 := by exact_mod_cast log_natBound (x := 12) (k := 4) (by decide) (by decide)
    linarith
  have hlog32768 : Real.log (32768 / (e * a' ^ 2)) ≤ 20 * L := calc
    _ ≤ Real.log (131072 / (e * a ^ 2)) := by
      apply Real.log_le_log (by positivity)
      calc
        _ ≤ 32768 / (e * (a / 2) ^ 2) := by gcongr
        _ = _ := by field_simp; ring
    _ ≤ _ := by
      rw [Real.log_div (by norm_num) (by positivity), Real.log_mul he.ne' (by positivity), Real.log_pow]
      have hlog : Real.log 131072 ≤ 17 := by
        exact_mod_cast log_natBound (x := 131072) (k := 17) (by decide) (by decide)
      push_cast
      linarith
  have hLogs : Real.log (12 / b) + Real.log (32768 / (e * a' ^ 2)) ≤ 50 * (S * ℓ * L ^ 2) := by
    calc
      _ ≤ 25 * L := by linarith
      _ = 50 * (1 * (1 / 2) * (L * 1)) := by ring
      _ ≤ _ := by rw [pow_two]; gcongr
  have hMass : S / a ^ 3 = dimensionMass p d := by
    dsimp only [S, dimensionMass]
    rw [mul_div_assoc, ← Real.rpow_natCast a 3, ← Real.rpow_sub ha]
    change (d : ℝ) * a ^ ((-4 + 4 / (p.t : ℝ)) - 3) = d * a ^ (-7 + 4 / (p.t : ℝ))
    congr 2
    ring
  obtain ⟨hF, hG, _, _⟩ := mainMass_bounds hv
  have hScale : ℓ * L ^ 2 / e * (S / a ^ 3) ≤ mainScale p d := by
    rw [hMass]
    have hs1 : (1 : ℝ) ≤ (p.t : ℝ) + 1 := by linarith
    have hFbound : dimensionMass p d ≤ dimensionMass p d + blockTerm p.t p.α :=
      le_add_of_nonneg_right (by linarith)
    calc
      _ = 1 ^ 2 * ℓ * L ^ 2 / e * dimensionMass p d := by ring
      _ ≤ ((p.t : ℝ) + 1) ^ 2 * ℓ * L ^ 2 / e * (dimensionMass p d + blockTerm p.t p.α) := by gcongr
      _ = _ := by simp only [mainScale, mainThreshold, one_mul, ℓ, L, e, R, dimensionMass]
  have hAbove :
      D * Real.log ((2 * R ^ 2 + η) / η) + Real.log (12 / b) + Real.log (32768 / (e * a' ^ 2)) ≤
        (14 * J + 50) * (S * ℓ * L ^ 2) := by
    have hmain := mul_le_mul hD hηlog hηlog0 (show 0 ≤ J * S * L by positivity)
    linarith only [hmain, hLogs]
  have hAboveNN : 0 ≤ (14 * J + 50) * (S * ℓ * L ^ 2) := by positivity
  change 32768 / (e * a' ^ 3) *
    (D * Real.log ((2 * R ^ 2 + η) / η) + Real.log (12 / b) + Real.log (32768 / (e * a' ^ 2))) ≤
      262144 * (14 * J + 50) * mainScale p d
  calc
    _ ≤ 32768 / (e * a' ^ 3) * ((14 * J + 50) * (S * ℓ * L ^ 2)) :=
      mul_le_mul_of_nonneg_left hAbove (by positivity)
    _ ≤ 32768 / (e * (a / 2) ^ 3) * ((14 * J + 50) * (S * ℓ * L ^ 2)) := by gcongr
    _ = 262144 * (14 * J + 50) * (ℓ * L ^ 2 / e * (S / a ^ 3)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hScale (by positivity)

end ListDecoding
