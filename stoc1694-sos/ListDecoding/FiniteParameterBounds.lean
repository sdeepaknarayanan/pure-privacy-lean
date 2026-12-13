module

public import ListDecoding.PublicDyadic

/-! Analytic specifications of the rational public parameter computations. -/

@[expose] public section

namespace ListDecoding

private theorem pow_lt_of_lt_clogQ {x : ℚ} {k : ℕ} (hk : k < MaxCut.clogQ x) :
    (2 : ℚ) ^ k < x := by
  have h := Nat.pow_lt_of_lt_clog hk
  by_contra! hh
  have h' : ⌈x⌉₊ ≤ 2 ^ k := Nat.ceil_le.mpr (by exact_mod_cast hh)
  exact (not_le_of_gt h) h'

/-- The rational binary floor encloses the positive input between successive powers. -/
theorem rationalBinaryFloor_spec {x : ℚ} (hx : 0 < x) :
    (2 : ℚ) ^ rationalBinaryFloor x ≤ x ∧ x < (2 : ℚ) ^ (rationalBinaryFloor x + 1) := by
  unfold rationalBinaryFloor
  split
  next h =>
    let k := MaxCut.clogQ x⁻¹
    have hX : 1 < x⁻¹ := by
      rw [← one_div]
      exact (lt_div_iff₀ hx).mpr (by simpa using h)
    have hk : 0 < k := by
      by_contra! hk
      have hk' : MaxCut.clogQ x⁻¹ = 0 := Nat.eq_zero_of_le_zero hk
      have h := MaxCut.le_two_pow_clogQ x⁻¹
      rw [hk', pow_zero] at h
      exact (not_le_of_gt hX) h
    have hU := MaxCut.le_two_pow_clogQ x⁻¹
    have hL := pow_lt_of_lt_clogQ (x := x⁻¹) (show k - 1 < k by omega)
    change (2 : ℚ) ^ (-(k : ℤ)) ≤ x ∧ x < (2 : ℚ) ^ (-(k : ℤ) + 1)
    have hStrict : -(k : ℤ) + 1 = -((k - 1 : ℕ) : ℤ) := by omega
    rw [hStrict, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    constructor
    · simpa only [inv_inv] using inv_anti₀ (by positivity : (0 : ℚ) < x⁻¹) hU
    · simpa only [inv_inv] using inv_strictAnti₀ (by positivity : (0 : ℚ) < 2 ^ (k - 1)) hL
  next h =>
    let k := MaxCut.clogQ x
    have hU := MaxCut.le_two_pow_clogQ x
    by_cases he : x = (2 : ℚ) ^ k
    · rw [ite_eq_left he, zpow_natCast]
      refine ⟨he.symm.le, ?_⟩
      change x < (2 : ℚ) ^ ((k : ℤ) + 1)
      rw [zpow_add₀ (by decide : (2 : ℚ) ≠ 0), zpow_natCast, zpow_one]
      have h : (0 : ℚ) < 2 ^ k := by positivity
      linarith only [h, he]
    · rw [ite_eq_right he]
      have hk : 0 < k := by
        by_contra! hk
        have hk' : k = 0 := Nat.eq_zero_of_le_zero hk
        change x ≤ (2 : ℚ) ^ k at hU
        rw [hk', pow_zero] at hU
        have hh : 1 ≤ x := le_of_not_gt h
        have hx' := le_antisymm hU hh
        apply he
        simpa only [hk', pow_zero] using hx'
      have hL := pow_lt_of_lt_clogQ (x := x) (show k - 1 < k by omega)
      change (2 : ℚ) ^ ((k : ℤ) - 1) ≤ x ∧ x < (2 : ℚ) ^ ((k : ℤ) - 1 + 1)
      rw [show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega,
        show ((k - 1 : ℕ) : ℤ) + 1 = (k : ℤ) by omega, zpow_natCast, zpow_natCast]
      exact ⟨hL.le, lt_of_le_of_ne hU he⟩

/-- A positive dyadic power floor is within a factor two of the root. -/
theorem rationalPowerFloor_spec {p : ℕ} (hp : 0 < p) {x : ℚ} (hx : 0 < x) :
    0 < rationalPowerFloor p x ∧ (rationalPowerFloor p x) ^ p ≤ x ∧
      x < (2 * rationalPowerFloor p x) ^ p := by
  let f := rationalBinaryFloor x
  let z := f / (p : ℤ)
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have h₁ : z * p ≤ f := Int.ediv_mul_le f hp'.ne'
  have h₂ : f < (z + 1) * p := by
    have h := Int.emod_lt_of_pos f hp'
    have hEq := Int.emod_add_ediv_mul f (p : ℤ)
    dsimp only [z]
    nlinarith only [h, hEq]
  have hF := rationalBinaryFloor_spec hx
  change (2 : ℚ) ^ f ≤ x ∧ x < (2 : ℚ) ^ (f + 1) at hF
  change 0 < (2 : ℚ) ^ z ∧ ((2 : ℚ) ^ z) ^ p ≤ x ∧ x < (2 * (2 : ℚ) ^ z) ^ p
  refine ⟨by positivity, ?_, ?_⟩
  · rw [← zpow_natCast ((2 : ℚ) ^ z), ← zpow_mul]
    exact (zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) h₁).trans hF.1
  · rw [show 2 * (2 : ℚ) ^ z = (2 : ℚ) ^ (z + 1) by
      rw [zpow_add₀ (by decide : (2 : ℚ) ≠ 0), zpow_one, mul_comm]]
    rw [← zpow_natCast ((2 : ℚ) ^ (z + 1)), ← zpow_mul]
    exact hF.2.trans_le (zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega))

theorem rationalPowerFloor_one_le {x : ℚ} (hx : 0 < x) :
    0 < rationalPowerFloor 1 x ∧ rationalPowerFloor 1 x ≤ x := by
  have h := rationalPowerFloor_spec (p := 1) (by decide) hx
  exact ⟨h.1, by simpa only [pow_one] using h.2.1⟩

theorem rpow_div_pow_nat {a : ℝ} (ha : 0 < a) {p : ℕ} (hp : 0 < p) (b : ℝ) :
    (a ^ (b / (p : ℝ))) ^ p = a ^ b := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [← Real.rpow_natCast (a ^ (b / (p : ℝ))) p, ← Real.rpow_mul ha.le]
  rw [div_mul_cancel₀ _ hp']

/-- The exponent in the A.64 projection error. -/
def utilityExponent (model : Model) : ℝ := if model = .additive then 1 else 2

/-- The nuclear-tail coefficient in A.64. -/
def utilityTailCoefficient (model : Model) : ℝ := if model = .additive then 9 else 14

/-- The exact real root of the rational certificate moment cap. -/
noncomputable def utilityTraceCap (p : Parameters) : ℝ :=
  if p.model = .additive then (p.t : ℝ)
  else (p.t : ℝ) * (p.α : ℝ) ^ (-2 / (p.t : ℝ))

private theorem strong_ne_additive : Model.strong ≠ Model.additive := by decide

theorem finiteRanks_lower {p : Parameters} (hα : 0 < p.α) (ht : 0 < p.t) :
    (utilityTailCoefficient p.model + 3) * (p.α : ℝ) ^ (-2 + 2 / (p.t : ℝ)) ≤
        (finiteSketchRank p : ℝ) ∧
    (2 * utilityTailCoefficient p.model) ^ 2 * (p.α : ℝ) ^ (-4 + 4 / (p.t : ℝ)) ≤
        (finiteRecoveryRank p : ℝ) := by
  rw [finiteSketchRank_eq p ht hα, finiteRecoveryRank_eq p ht hα]
  constructor
  · unfold rank
    cases h : p.model <;> norm_num [utilityTailCoefficient, h] <;> exact Nat.le_ceil _
  · unfold recoveryRank
    cases h : p.model <;> norm_num [utilityTailCoefficient, h] <;> exact Nat.le_ceil _

private theorem nat_half_cast {t : ℕ} (he : Even t) : ((t / 2 : ℕ) : ℝ) = (t : ℝ) / 2 := by
  obtain ⟨k, hk⟩ := he
  have h : t / 2 = k := by omega
  rw [h, hk]
  push_cast
  ring

theorem finiteMomentCaps {p : Parameters} (hα : 0 < p.α) (ht : 0 < p.t) (he : Even p.t) :
    (finiteModelMomentPower p : ℝ) = utilityTraceCap p ^ (p.t / 2) ∧
    (finiteModelMomentPower p : ℝ) =
      (p.t : ℝ) ^ ((p.t : ℝ) / 2) * (p.α : ℝ) ^ (1 - utilityExponent p.model) := by
  have hαR : (0 : ℝ) < p.α := by exact_mod_cast hα
  have htR : (0 : ℝ) < p.t := by exact_mod_cast ht
  have hPow : ((p.α : ℝ) ^ (-2 / (p.t : ℝ))) ^ (p.t / 2) = (p.α : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast ((p.α : ℝ) ^ (-2 / (p.t : ℝ))) (p.t / 2),
      ← Real.rpow_mul hαR.le, nat_half_cast he,
      show (-2 / (p.t : ℝ)) * ((p.t : ℝ) / 2) = -1 by field_simp,
      Real.rpow_neg_one]
  constructor
  · cases h : p.model
    · simp [finiteModelMomentPower, utilityTraceCap, h]
    · simp only [finiteModelMomentPower, utilityTraceCap, h, strong_ne_additive, ite_false,
        Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, mul_pow]
      rw [hPow, div_eq_mul_inv]
  · rw [← nat_half_cast he, Real.rpow_natCast]
    cases h : p.model
    · simp [finiteModelMomentPower, utilityExponent, h]
    · simp only [finiteModelMomentPower, utilityExponent, h, strong_ne_additive, ite_false,
        Rat.cast_pow, Rat.cast_natCast, div_eq_mul_inv,
        show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one,
        Rat.cast_mul, Rat.cast_inv]

theorem utilityTraceCap_bounds {p : Parameters} (hα : (0 : ℝ) < p.α)
    (hα₁ : (p.α : ℝ) ≤ 1) (ht : 2 ≤ p.t) :
    2 ≤ utilityTraceCap p ∧
      utilityTraceCap p ≤ (p.t : ℝ) * (p.α : ℝ)⁻¹ := by
  have htR : (2 : ℝ) ≤ p.t := by exact_mod_cast ht
  have ht₀ : (0 : ℝ) < p.t := by linarith
  have h1 : 1 ≤ (p.α : ℝ) ^ (-2 / (p.t : ℝ)) := by
    rw [← Real.rpow_zero (p.α : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_ge hα hα₁
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) ht₀.le)
  have h2 : (p.α : ℝ) ^ (-2 / (p.t : ℝ)) ≤ (p.α : ℝ)⁻¹ := by
    rw [← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_ge hα hα₁
    exact (le_div_iff₀ ht₀).mpr (by linarith)
  have h3 : 1 ≤ (p.α : ℝ)⁻¹ := h1.trans h2
  have hT : (0 : ℝ) ≤ p.t := Nat.cast_nonneg _
  unfold utilityTraceCap
  split
  · exact ⟨htR, by simpa only [mul_one] using mul_le_mul_of_nonneg_left h3 hT⟩
  · exact ⟨htR.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hT),
      mul_le_mul_of_nonneg_left h2 hT⟩

/-- A.64 uses the trace cap in the additive model and the computable
covariance cap in the strong model. -/
noncomputable def finiteUtilityVariance (p : Parameters) : ℝ :=
  if p.model = .additive then (p.t : ℝ) else (finiteCovarianceBound p : ℝ)

theorem finiteCovarianceBound_limits {p : Parameters} (hα : (0 : ℝ) < p.α)
    (hα₁ : (p.α : ℝ) ≤ 1) (ht : 2 ≤ p.t) :
    0 ≤ (finiteCovarianceBound p : ℝ) ∧
    (finiteCovarianceBound p : ℝ) ≤ finiteUtilityVariance p ∧
    utilityTraceCap p ≤ finiteUtilityVariance p ∧ 2 ≤ finiteUtilityVariance p ∧
    finiteUtilityVariance p ≤ (101 / 100 : ℝ) * (p.t : ℝ) *
      (p.α : ℝ) ^ (-(2 * (utilityExponent p.model - 1)) / (p.t : ℝ)) := by
  have htN : 0 < p.t := by omega
  have htR : (2 : ℝ) ≤ p.t := by exact_mod_cast ht
  have hk := (utilityTraceCap_bounds hα hα₁ ht).1
  cases hm : p.model
  · simp only [finiteCovarianceBound, finiteUtilityVariance, utilityTraceCap, utilityExponent, hm, ite_true,
      Rat.cast_ofNat, sub_self, mul_zero, neg_zero, zero_div, Real.rpow_zero, mul_one]
    refine ⟨by norm_num, htR, le_rfl, htR, ?_⟩
    linarith only [htR]
  · let K := utilityTraceCap p
    let x := (100 : ℝ) * K
    let value := (100 * (p.t : ℚ)) ^ p.t / p.α ^ 2
    have hEq : (value : ℝ) = x ^ p.t := by
      unfold value x K utilityTraceCap
      simp only [hm, strong_ne_additive, ite_false, Rat.cast_div, Rat.cast_pow, Rat.cast_mul,
        Rat.cast_natCast, Rat.cast_ofNat]
      rw [← mul_assoc, mul_pow (100 * (p.t : ℝ)) _ p.t, rpow_div_pow_nat hα htN,
        Real.rpow_neg hα.le, Real.rpow_two, div_eq_mul_inv]
    have hx : 0 < x := mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) hk)
    have hValue : (0 : ℝ) < value := hEq.symm ▸ pow_pos hx p.t
    have hValueQ : 0 < value := by exact_mod_cast hValue
    have hR := ceilPowerRoot_of_real htN hValueQ hx.le hEq.symm
    have hCov : (finiteCovarianceBound p : ℝ) = (⌈x⌉₊ : ℝ) / 100 := by
      simp [finiteCovarianceBound, hm, ← hR, value]
    have hxl : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    have hxu : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx.le
    have hLower : K ≤ (finiteCovarianceBound p : ℝ) := by
      rw [hCov]
      unfold x at hxl
      linarith only [hxl]
    have hUpper : (finiteCovarianceBound p : ℝ) ≤ (101 / 100 : ℝ) * K := by
      rw [hCov]
      unfold x at hxu
      change 2 ≤ K at hk
      linarith only [hxu, hk]
    simp only [finiteUtilityVariance, utilityExponent, hm, strong_ne_additive, ite_false]
    refine ⟨by linarith only [hLower, hk], le_rfl, hLower, hk.trans hLower, ?_⟩
    have he : -(2 * ((2 : ℝ) - 1)) = -2 := by norm_num
    rw [he]
    simpa [K, utilityTraceCap, hm, mul_assoc] using hUpper

theorem finiteFarBound_limits {p : Parameters} {n : ℕ} (hn : 0 < n) (hR : 1 ≤ p.R) (ht : 2 ≤ p.t) :
    3 ≤ (finiteFarBound p n : ℝ) ∧ (p.t : ℝ) ≤ (finiteFarBound p n : ℝ) ^ 2 := by
  let s := ceilPowerRoot 2 (p.t : ℚ)
  let m := ceilPowerRoot p.t (n : ℚ)
  have htQ : (0 : ℚ) < p.t := by exact_mod_cast (show 0 < p.t by omega)
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hs := (ceilPowerRoot_spec (power := 2) (by decide) htQ).1
  have hm := (ceilPowerRoot_spec (by omega : 0 < p.t) hnQ).1
  have hs₂ : 2 ≤ s := by
    by_contra! h
    have hs' : (s : ℚ) ≤ 1 := by exact_mod_cast (show s ≤ 1 by omega)
    have hsq : (s : ℚ) ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (Nat.cast_nonneg s) hs' 2
    have ht' : (2 : ℚ) ≤ p.t := by exact_mod_cast ht
    change (p.t : ℚ) ≤ (s : ℚ) ^ 2 at hs
    linarith only [hs, hsq, ht']
  have hm₁ : 1 ≤ m := by
    by_contra! h
    have hz : (m : ℚ) = 0 := by exact_mod_cast (show m = 0 by omega)
    change (n : ℚ) ≤ (m : ℚ) ^ p.t at hm
    rw [hz, zero_pow (by omega : p.t ≠ 0)] at hm
    linarith only [hnQ, hm]
  have hR' : (1 : ℝ) ≤ p.R := by exact_mod_cast hR
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs₂
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm₁
  have hS : (s : ℝ) ≤ (p.R : ℝ) + (s : ℝ) * (m : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hmR (by positivity : (0 : ℝ) ≤ s)
    linarith only [h, hR']
  unfold finiteFarBound
  push_cast
  change 3 ≤ (p.R : ℝ) + (s : ℝ) * (m : ℝ) ∧
    (p.t : ℝ) ≤ ((p.R : ℝ) + (s : ℝ) * (m : ℝ)) ^ 2
  have hsQ : (p.t : ℝ) ≤ (s : ℝ) ^ 2 := by exact_mod_cast hs
  exact ⟨by linarith only [hS, hsR, hR',
      mul_le_mul_of_nonneg_left hmR (by positivity : (0 : ℝ) ≤ s)],
    hsQ.trans (pow_le_pow_left₀ (Nat.cast_nonneg s) hS 2)⟩

theorem cast_min_rat (x y : ℚ) : ((min x y : ℚ) : ℝ) = min (x : ℝ) (y : ℝ) := by
  by_cases h : x ≤ y
  · have hr : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast h
    rw [min_eq_left h, min_eq_left hr]
  · have hr : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast (le_of_lt (lt_of_not_ge h))
    rw [min_eq_right (le_of_lt (lt_of_not_ge h)), min_eq_right hr]

theorem finiteSketchTolerance_bounds {p : Parameters}
    (hα : (0 : ℝ) < p.α) (hα₁ : (p.α : ℝ) ≤ 1) (ht : 2 ≤ p.t) (hR : (1 : ℝ) ≤ p.R) :
    (p.α : ℝ) / 6 ≤ (finiteSketchTolerance p : ℝ) ∧
    6 * (finiteSketchTolerance p : ℝ) ≤
      (p.t : ℝ) * (p.α : ℝ) ^ (1 - 2 * utilityExponent p.model / (p.t : ℝ)) ∧
    (finiteSketchTolerance p : ℝ) ≤ (p.R : ℝ) ^ 2 ∧
    (finiteSketchTolerance p : ℝ) ≤ (p.t : ℝ) * (p.α : ℝ)⁻¹ := by
  have ha : 0 < p.α := by exact_mod_cast hα
  have hRq : 0 < p.R := by exact_mod_cast (show (0 : ℝ) < p.R by linarith)
  rw [finiteSketchTolerance_eq p (by omega) ha hRq]
  let j : ℝ := 2 * utilityExponent p.model
  let u := (p.t : ℝ) * (p.α : ℝ) ^ (1 - j / (p.t : ℝ)) / 6
  let v := min u ((p.R : ℝ) ^ 2)
  let z := ⌊Real.log v / Real.log 2⌋
  have hj : j = (if p.model = .additive then 2 else 4) := by
    unfold j utilityExponent
    split <;> norm_num
  have ht' : (2 : ℝ) ≤ p.t := by exact_mod_cast ht
  have ht₀ : (0 : ℝ) < p.t := by linarith
  have hj₀ : 0 ≤ j := by rw [hj]; split <;> norm_num
  have hj₄ : j ≤ 4 := by rw [hj]; split <;> norm_num
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := lt_min hu (by positivity)
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hU : (2 : ℝ) ^ z ≤ v := by
    apply (Real.zpow_le_iff_le_log (by norm_num) hv).2
    exact (le_div_iff₀ hlog₂).mp (Int.floor_le (Real.log v / Real.log 2))
  have hL : v ≤ 2 * (2 : ℝ) ^ z := by
    have hh : Real.log v / Real.log 2 < (z : ℝ) + 1 := Int.lt_floor_add_one _
    have hc : v < (2 : ℝ) ^ (z + 1) := by
      apply (Real.lt_zpow_iff_log_lt hv (by norm_num)).2
      have h := (div_lt_iff₀ hlog₂).mp hh
      push_cast
      exact h
    rw [zpow_add₀ (by norm_num), zpow_one, mul_comm] at hc
    exact hc.le
  have hLo : (p.α : ℝ) / 3 ≤ v := by
    have hA : (p.α : ℝ) ≤ (p.α : ℝ) ^ (1 - j / (p.t : ℝ)) := by
      have h : 1 - j / (p.t : ℝ) ≤ 1 := by linarith only [div_nonneg hj₀ ht₀.le]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hα hα₁ h
    have h := mul_le_mul ht' hA hα.le ht₀.le
    apply le_min
    · unfold u; linarith only [h]
    · nlinarith only [hR, hα₁, sq_nonneg ((p.R : ℝ) - 1)]
  have hUp : u ≤ (p.t : ℝ) * (p.α : ℝ)⁻¹ := by
    have ha : (p.α : ℝ) ^ (1 - j / (p.t : ℝ)) ≤ (p.α : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one (p.α : ℝ)]
      apply Real.rpow_le_rpow_of_exponent_ge hα hα₁
      have h := (div_le_iff₀ ht₀).2 (show j ≤ 2 * (p.t : ℝ) by linarith only [hj₄, ht'])
      linarith only [h]
    have h := mul_le_mul_of_nonneg_left ha ht₀.le
    have h0 : 0 ≤ u := hu.le
    unfold u at h0 ⊢
    linarith only [h, h0]
  unfold sketchTolerance
  rw [← hj]
  change (p.α : ℝ) / 6 ≤ (2 : ℝ) ^ z ∧ 6 * (2 : ℝ) ^ z ≤
    (p.t : ℝ) * (p.α : ℝ) ^ (1 - j / (p.t : ℝ)) ∧
    (2 : ℝ) ^ z ≤ (p.R : ℝ) ^ 2 ∧ (2 : ℝ) ^ z ≤ (p.t : ℝ) * (p.α : ℝ)⁻¹
  have hU' : (2 : ℝ) ^ z ≤ u := hU.trans (min_le_left _ _)
  refine ⟨by linarith only [hLo, hL], ?_, hU.trans (min_le_right _ _), hU'.trans hUp⟩
  unfold u at hU'
  linarith only [hU']

theorem dyadicPowerUpper_pos {power : ℕ} (hp : 0 < power) {x : ℚ} (hx : 0 < x) :
    0 < dyadicPowerUpper power x := by
  have hf := (rationalPowerFloor_spec hp hx).1
  unfold dyadicPowerUpper
  dsimp only
  split
  · exact hf
  · positivity

/-- The public main moment radius is positive in either statistical model. -/
theorem chooseFiniteMomentRadius_pos (c : FiniteConstants) (p : Parameters) (n d T ell : ℕ)
    (hv : p.Valid n d 1) :
    0 < (chooseFiniteParameters c p n d T ell).certificate.momentRadius := by
  obtain ⟨hn, hd, ht, _, hα, hα₁, _, _, _, _, hR, _⟩ := hv
  have hκ : 0 < finiteCovarianceBound p := by
    have ha : (0 : ℝ) < p.α := by exact_mod_cast hα
    have ha' : (p.α : ℝ) ≤ 1 := by exact_mod_cast hα₁
    have hk := (utilityTraceCap_bounds ha ha' ht).1
    cases h : p.model
    · simp [finiteCovarianceBound, h]
    · have hCov := (finiteCovarianceBound_limits ha ha' ht).2.2.1
      have hc : (0 : ℝ) < finiteCovarianceBound p := by
        simp only [finiteUtilityVariance, h, strong_ne_additive, ite_false] at hCov
        linarith only [hk, hCov]
      exact_mod_cast hc
  let a : RawCertificate.Layout := ⟨n, d, p.t⟩
  change 0 < dyadicPowerUpper 1 (((a.size + 1 : ℕ) : ℚ) ^ (c.degreeMultiplier * p.t / 2) *
    (if p.model = .additive then 16 * (d : ℚ) * n * p.R ^ 2
     else 8 * finiteCovarianceBound p * (d : ℚ) * n * p.R ^ 2) ^ (c.degreeMultiplier * p.t / 2))
  apply dyadicPowerUpper_pos (by decide)
  have hBase : 0 < (if p.model = .additive then 16 * (d : ℚ) * n * p.R ^ 2
     else 8 * finiteCovarianceBound p * (d : ℚ) * n * p.R ^ 2) := by
    split <;> positivity
  positivity

/-- The strong Gram multiplier rounds `1/α` upward, so the public mass
bound permits the same `n` envelope in both models. -/
theorem chooseFiniteGramScale_limits (c : FiniteConstants) (p : Parameters) (n d T ell : ℕ)
    (hv : p.Valid n d 1) (hMass : 1 ≤ (p.α : ℝ) * (n : ℝ)) :
    let G := ((chooseFiniteParameters c p n d T ell).certificate.momentGramScale : ℝ)
    0 ≤ G ∧ G ≤ (n : ℝ) * ((p.t : ℝ) * ((d : ℝ) + (p.t : ℝ))) ^ (p.t / 2) := by
  intro G
  obtain ⟨hn, _, _, _, hα, _, _, _, _, _, _, _⟩ := hv
  have ha : (0 : ℝ) < p.α := by exact_mod_cast hα
  have hi : (p.α : ℝ)⁻¹ ≤ n := by
    rw [← one_div]
    exact (div_le_iff₀ ha).mpr (by linarith only [hMass])
  have hq : p.α⁻¹ ≤ (n : ℚ) := by exact_mod_cast hi
  have hceil : (⌈p.α⁻¹⌉₊ : ℝ) ≤ n := by exact_mod_cast (Nat.ceil_le.mpr hq)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let a := ((d : ℝ) + (p.t : ℝ)) ^ (p.t / 2) * (p.t : ℝ) ^ (p.t / 2)
  let b : ℝ := if p.model = .additive then 1 else (⌈p.α⁻¹⌉₊ : ℝ)
  have hG : G = a * b := by
    change (((((d + p.t : ℕ) : ℚ) ^ (p.t / 2) * (p.t : ℚ) ^ (p.t / 2) *
      ((if p.model = .additive then 1 else ⌈p.α⁻¹⌉₊ : ℕ) : ℚ)) : ℚ) : ℝ) = a * b
    unfold a b
    by_cases h : p.model = .additive <;> simp only [h, ite_true, ite_false] <;> push_cast <;> rfl
  have hb : 0 ≤ b ∧ b ≤ n := by
    unfold b
    split
    · exact ⟨zero_le_one, hnR⟩
    · exact ⟨Nat.cast_nonneg _, hceil⟩
  rw [hG, mul_pow]
  refine ⟨mul_nonneg (by unfold a; positivity) hb.1, ?_⟩
  calc
    _ ≤ a * (n : ℝ) := mul_le_mul_of_nonneg_left hb.2 (by unfold a; positivity)
    _ = _ := by unfold a; ring

end ListDecoding
