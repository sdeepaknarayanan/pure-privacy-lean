module

public import ListDecoding.Statement
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace ListDecoding

private theorem log_two_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private theorem one_add_log_le_two_sqrt {x : ℝ} (hx : 1 ≤ x) :
    1 + Real.log x ≤ 2 * Real.sqrt x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx0)
  rw [Real.log_sqrt hx0.le] at h
  linarith

/-- A single fixed integer can absorb an arbitrary absolute coefficient times its squared
logarithm. Taking the coefficient to be a square makes this estimate elementary. -/
theorem exists_main_coefficient (M : ℝ) (hM : 0 ≤ M) :
    ∃ K : ℕ, (4 : ℝ) ≤ K ∧ M * (1 + Real.log K) ^ 2 ≤ K := by
  obtain ⟨q, hq⟩ := exists_nat_gt (max 2 (25 * M))
  have hq2 : (2 : ℝ) ≤ q := (le_max_left _ _).trans hq.le
  have hq0 : (0 : ℝ) < q := by linarith
  have hq1 : (1 : ℝ) ≤ q := by linarith
  refine ⟨q ^ 2, ?_, ?_⟩
  · push_cast
    nlinarith
  have hs := Real.sq_sqrt hq0.le
  have hs1 : (1 : ℝ) ≤ Real.sqrt q := by simpa using Real.sqrt_le_sqrt hq1
  have hqlog := one_add_log_le_two_sqrt hq1
  have hlog : 1 + Real.log ((q : ℝ) ^ 2) ≤ 5 * Real.sqrt q := by
    rw [Real.log_pow]
    norm_num
    linarith
  have hlog0 : 0 ≤ 1 + Real.log ((q : ℝ) ^ 2) := by
    have := Real.log_nonneg (show 1 ≤ (q : ℝ) ^ 2 by nlinarith)
    linarith
  have hpow := pow_le_pow_left₀ hlog0 hlog 2
  have hm := (le_max_right 2 (25 * M)).trans hq.le
  push_cast
  calc
    _ ≤ M * (5 * Real.sqrt q) ^ 2 := mul_le_mul_of_nonneg_left hpow hM
    _ = 25 * M * q := by rw [mul_pow, hs]; ring
    _ ≤ _ := by rw [pow_two]; gcongr

/-- A two-log sample inequality at the cutoff extends to every larger sample size.
The cutoff logs must each be at least one. -/
theorem log_product_le_scaled_cutoff {a b N n : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hN : 0 < N) (hn : N ≤ n)
    (haN : 1 ≤ Real.log (a * N)) (hbN : 1 ≤ Real.log (b * N)) :
    Real.log (a * n) * Real.log (b * n) ≤
      4 * (n / N) * (Real.log (a * N) * Real.log (b * N)) := by
  let x := n / N
  have hx : 1 ≤ x := (le_div_iff₀ hN).2 (by simpa)
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hnx : n = N * x := by dsimp [x]; field_simp
  have hlogx := Real.log_nonneg hx
  have hgrow {c : ℝ} (hc : 0 < c) (h : 1 ≤ Real.log (c * N)) :
      Real.log (c * n) ≤ Real.log (c * N) * (1 + Real.log x) := by
    rw [hnx, ← mul_assoc, Real.log_mul (mul_ne_zero hc.ne' hN.ne') hx0.ne']
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hlogx]
  have hga := hgrow ha haN
  have hgb := hgrow hb hbN
  have hbn : 0 ≤ Real.log (b * n) := by
    rw [hnx, ← mul_assoc, Real.log_mul (mul_ne_zero hb.ne' hN.ne') hx0.ne']
    linarith
  have hbase : 0 ≤ Real.log (a * N) * Real.log (b * N) :=
    mul_nonneg (by linarith) (by linarith)
  have hfac : 0 ≤ 1 + Real.log x := by linarith
  have hfacSq := pow_le_pow_left₀ hfac (one_add_log_le_two_sqrt hx) 2
  rw [mul_pow, Real.sq_sqrt hx0.le] at hfacSq
  calc
    _ ≤ (Real.log (a * N) * (1 + Real.log x)) *
          (Real.log (b * N) * (1 + Real.log x)) :=
      mul_le_mul hga hgb hbn (mul_nonneg (by linarith) hfac)
    _ = Real.log (a * N) * Real.log (b * N) * (1 + Real.log x) ^ 2 := by ring
    _ ≤ (Real.log (a * N) * Real.log (b * N)) * ((2 : ℝ) ^ 2 * x) :=
      mul_le_mul_of_nonneg_left hfacSq hbase
    _ = _ := by dsimp [x]; ring

theorem rpow_ge_one {a z : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hz : z ≤ 0) :
    1 ≤ a ^ z := by
  simpa using Real.rpow_le_rpow_of_exponent_ge ha ha1 hz

/-- The rank at half the original inlier fraction is covered by the frozen base 70. -/
theorem halfFraction_rank_le {p : Parameters} {n d : ℕ} (hv : p.Valid n d 2) :
    (rank p.model ((p.α : ℝ) / 2) p.t : ℝ) ≤
      70 * (p.α : ℝ) ^ (-2 + 2 / (p.t : ℝ)) := by
  let a : ℝ := p.α
  let z : ℝ := -2 + 2 / (p.t : ℝ)
  have ha : 0 < a := by dsimp [a]; exact_mod_cast hv.2.2.2.2.1
  have ha1 : a ≤ 1 := by dsimp [a]; exact_mod_cast hv.2.2.2.2.2.1
  have ht : (2 : ℝ) ≤ p.t := by exact_mod_cast hv.2.2.1
  have ht0 : (0 : ℝ) < p.t := by linarith
  have hz0 : z ≤ 0 := by
    have := (div_le_iff₀ ht0).mpr (show 2 ≤ (1 : ℝ) * p.t by simpa only [one_mul] using ht)
    dsimp [z]
    linarith
  have hz2 : -2 ≤ z := by dsimp [z]; linarith [div_nonneg (show (0 : ℝ) ≤ 2 by norm_num) ht0.le]
  have hae : 1 ≤ a ^ z := rpow_ge_one ha ha1 hz0
  have hpow : (a / 2) ^ z ≤ 4 * a ^ z := calc
    _ = a ^ z * (2 : ℝ) ^ (-z) := by
      rw [Real.div_rpow ha.le (by norm_num), Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), div_eq_mul_inv]
    _ ≤ a ^ z * (2 : ℝ) ^ (2 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity)
    _ = _ := by rw [Real.rpow_two]; ring
  unfold rank
  let k : ℝ := if p.model = Model.additive then 12 else 17
  change (⌈k * (a / 2) ^ z⌉₊ : ℝ) ≤ 70 * a ^ z
  have hk : 0 ≤ k ∧ k ≤ 17 := by dsimp [k]; split <;> norm_num
  have hceil := Nat.ceil_lt_add_one (mul_nonneg hk.1 (by positivity : 0 ≤ (a / 2) ^ z))
  have hnum : k * (a / 2) ^ z ≤ 17 * (4 * a ^ z) :=
    mul_le_mul hk.2 hpow (by positivity) (by norm_num)
  linarith

/-- Both degree cases of the exact block term dominate the rank times the subsample factor. -/
theorem blockTerm_dominates_halfFraction {p : Parameters} {n d : ℕ} (hv : p.Valid n d 2) :
    let r := rank p.model ((p.α : ℝ) / 2) p.t
    (r : ℝ) * subsampleFactor p.t r / (p.α : ℝ) ^ 3 ≤ blockTerm p.t p.α := by
  intro r
  let a : ℝ := p.α
  let z : ℝ := -2 + 2 / (p.t : ℝ)
  have ha : 0 < a := by dsimp [a]; exact_mod_cast hv.2.2.2.2.1
  have ht : (0 : ℝ) < p.t := by exact_mod_cast (show 0 < p.t from by have := hv.2.2.1; omega)
  have hr : (r : ℝ) ≤ 70 * a ^ z := halfFraction_rank_le hv
  by_cases h2 : p.t = 2
  · have hz : z = -1 := by simp [z, h2]; norm_num
    have hcast : (subsampleFactor p.t r : ℝ) = r := by simp [subsampleFactor, h2]
    rw [hcast, blockTerm, ite_eq_left h2]
    change (↑r : ℝ) * ↑r / a ^ 3 ≤ _
    rw [← pow_two]
    rw [hz, Real.rpow_neg_one] at hr
    calc
      _ ≤ (70 * a⁻¹) ^ 2 / a ^ 3 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hr 2) (by positivity)
      _ = _ := by change (70 * a⁻¹) ^ 2 / a ^ 3 = 70 ^ 2 / a ^ 5; field_simp
  · unfold blockTerm subsampleFactor
    rw [ite_eq_right h2, ite_eq_right h2]
    push_cast
    change (r : ℝ) * (r : ℝ) ^ p.t / a ^ 3 ≤ _
    rw [← pow_succ']
    have hex : z * ((p.t + 1 : ℕ) : ℝ) - 3 = -2 * (p.t : ℝ) - 3 + 2 / (p.t : ℝ) := by
      push_cast
      dsimp [z]
      field_simp
      ring
    calc
      _ ≤ (70 * a ^ z) ^ (p.t + 1) / a ^ 3 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hr _) (by positivity)
      _ = (70 : ℝ) ^ (p.t + 1) * a ^ (z * ((p.t + 1 : ℕ) : ℝ) - 3) := by
        rw [mul_pow, ← Real.rpow_natCast (a ^ z), ← Real.rpow_mul ha.le, mul_div_assoc,
          ← Real.rpow_natCast a 3, ← Real.rpow_sub ha]
        norm_num
      _ = _ := by rw [hex]


noncomputable def dimensionMass (p : Parameters) (d : ℕ) : ℝ :=
  d * (p.α : ℝ) ^ (-7 + 4 / (p.t : ℝ))

/-- The part of the frozen threshold independent of the absolute coefficient. -/
noncomputable def mainScale (p : Parameters) (d : ℕ) : ℝ := mainThreshold 1 p d

theorem mainThreshold_eq_mul_scale (K : ℝ) (p : Parameters) (d : ℕ) :
    mainThreshold K p d = K * mainScale p d := by simp only [mainScale, mainThreshold]; ring

/-- The elementary nonnegative logarithms entering the public scale. -/
theorem publicLog_bounds {p : Parameters} {n d : ℕ} (hv : p.Valid n d 2) :
    1 ≤ publicLog p d ∧ Real.log d ≤ publicLog p d ∧
    Real.log (1 + Real.log p.R) ≤ publicLog p d ∧
    Real.log (1 / (p.α : ℝ)) ≤ publicLog p d ∧
    Real.log (1 / (p.ε : ℝ)) ≤ publicLog p d ∧
    Real.log (1 / (p.β : ℝ)) ≤ publicLog p d := by
  obtain ⟨_, hd, _, _, ha, ha1, he, he1, hb, hbhalf, hR, _⟩ := hv
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ha' : (0 : ℝ) < p.α := by exact_mod_cast ha
  have he' : (0 : ℝ) < p.ε := by exact_mod_cast he
  have hb' : (0 : ℝ) < p.β := by exact_mod_cast hb
  have ha1' : (p.α : ℝ) ≤ 1 := by exact_mod_cast ha1
  have he1' : (p.ε : ℝ) ≤ 1 := by exact_mod_cast he1
  have hb1' : (p.β : ℝ) ≤ 1 := by exact_mod_cast (show p.β ≤ 1 by linarith)
  have hR' : (1 : ℝ) ≤ p.R := by exact_mod_cast (show (1 : ℚ) ≤ p.R by linarith)
  have hd0 : (0 : ℝ) < d := by linarith
  have hdlog := Real.log_le_log hd0 (show (d : ℝ) ≤ d + 1 by linarith)
  have h1 := Real.log_nonneg (show (1 : ℝ) ≤ d + 1 by linarith)
  have h2 := Real.log_nonneg (show 1 ≤ 1 + Real.log p.R by linarith [Real.log_nonneg hR'])
  have h3 := Real.log_nonneg ((le_div_iff₀ ha').2 (by simpa using ha1'))
  have h4 := Real.log_nonneg ((le_div_iff₀ he').2 (by simpa using he1'))
  have h5 := Real.log_nonneg ((le_div_iff₀ hb').2 (by simpa using hb1'))
  unfold publicLog
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem log_div_one (x : ℝ) : Real.log (1 / x) = -Real.log x := by
  simp [one_div, Real.log_inv]

theorem mainMass_bounds {p : Parameters} {n d : ℕ} (hv : p.Valid n d 2) :
    1 ≤ dimensionMass p d ∧ 1 ≤ blockTerm p.t p.α ∧
      1 ≤ (p.α : ℝ) * dimensionMass p d ∧
      Real.log (dimensionMass p d + blockTerm p.t p.α) ≤ 20 * ((p.t : ℝ) + 1) * publicLog p d := by
  let a : ℝ := p.α
  let t : ℝ := p.t
  let z := -7 + 4 / t
  let L := publicLog p d
  obtain ⟨hL, hdL, _, haL, _, _⟩ := publicLog_bounds hv
  have ht : 2 ≤ t := by dsimp [t]; exact_mod_cast hv.2.2.1
  have ht0 : 0 < t := by linarith
  have ha : 0 < a := by dsimp [a]; exact_mod_cast hv.2.2.2.2.1
  have ha1 : a ≤ 1 := by dsimp [a]; exact_mod_cast hv.2.2.2.2.2.1
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast hv.2.1
  have hd0 : (0 : ℝ) < d := by linarith
  have hz : z ≤ -5 := by
    have h := (div_le_iff₀ ht0).2 (show 4 ≤ 2 * t by linarith)
    dsimp [z]
    linarith
  have hz' : -7 ≤ z := by dsimp [z]; linarith [div_nonneg (show (0 : ℝ) ≤ 4 by norm_num) ht0.le]
  have haLog : 0 ≤ Real.log (1 / a) := Real.log_nonneg ((le_div_iff₀ ha).2 (by simpa))
  have hF : 1 ≤ dimensionMass p d := by
    change 1 ≤ (d : ℝ) * a ^ z
    simpa using mul_le_mul hd (rpow_ge_one ha ha1 (by linarith : z ≤ 0)) zero_le_one hd0.le
  have hFa : 1 ≤ a * dimensionMass p d := by
    change 1 ≤ a * ((d : ℝ) * a ^ z)
    rw [mul_left_comm, show a * a ^ z = a ^ (1 + z) by
      calc
        _ = a ^ (1 : ℝ) * a ^ z := by rw [Real.rpow_one]
        _ = _ := (Real.rpow_add ha 1 z).symm]
    simpa using mul_le_mul hd (rpow_ge_one ha ha1 (by linarith : 1 + z ≤ 0)) zero_le_one hd0.le
  have hFLog : Real.log (dimensionMass p d) ≤ 8 * L := by
    change Real.log ((d : ℝ) * a ^ z) ≤ _
    rw [Real.log_mul hd0.ne' (by positivity), Real.log_rpow ha]
    have hbound : -z * Real.log (1 / a) ≤ 7 * L :=
      mul_le_mul (by linarith) haL haLog (by norm_num)
    rw [log_div_one] at hbound
    nlinarith
  have hgexp : -2 * t - 3 + 2 / t ≤ 0 := by
    have h := (div_le_iff₀ ht0).2 (show 2 ≤ 1 * t by linarith)
    linarith
  have hLog70 : Real.log 70 ≤ 7 := by
    calc
      _ ≤ Real.log (2 ^ (7 : ℕ)) := Real.log_le_log (by norm_num) (by norm_num)
      _ ≤ _ := by rw [Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
  have hG : 1 ≤ blockTerm p.t p.α := by
    unfold blockTerm
    split
    · apply (le_div_iff₀ (by positivity)).2
      simpa using (pow_le_one₀ (n := 5) ha.le ha1).trans (by norm_num : (1 : ℝ) ≤ 70 ^ 2)
    · simpa using mul_le_mul (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 70))
        (rpow_ge_one ha ha1 hgexp) zero_le_one (by positivity : 0 ≤ (70 : ℝ) ^ (p.t + 1))
  have hGLog : Real.log (blockTerm p.t p.α) ≤ (9 * t + 10) * L := by
    unfold blockTerm
    split
    · rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      have he := mul_le_mul_of_nonneg_left haL (by norm_num : (0 : ℝ) ≤ 5)
      rw [log_div_one] at he
      push_cast
      nlinarith [mul_nonneg (show 0 ≤ 9 * t + 5 by linarith) (show 0 ≤ L - 1 by linarith)]
    · rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow ha]
      have he : 2 * t + 3 - 2 / t ≤ 2 * t + 3 := by linarith [div_nonneg (show (0 : ℝ) ≤ 2 by norm_num) ht0.le]
      have h1 := mul_le_mul he haL haLog (show 0 ≤ 2 * t + 3 by linarith)
      rw [log_div_one] at h1
      have h2 : Real.log 70 ≤ 7 * L := hLog70.trans (by linarith)
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ t + 1 by linarith)
      push_cast
      dsimp only [t, a] at *
      nlinarith
  refine ⟨hF, hG, hFa, ?_⟩
  have hF0 : 0 < dimensionMass p d := zero_lt_one.trans_le hF
  have hG0 : 0 < blockTerm p.t p.α := zero_lt_one.trans_le hG
  have hproduct : dimensionMass p d + blockTerm p.t p.α ≤
      2 * (dimensionMass p d * blockTerm p.t p.α) := by
    have h1 := mul_le_mul_of_nonneg_left hG hF0.le
    have h2 := mul_le_mul_of_nonneg_right hF hG0.le
    linarith
  calc
    _ ≤ Real.log (2 * (dimensionMass p d * blockTerm p.t p.α)) :=
      Real.log_le_log (by positivity) hproduct
    _ ≤ _ := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul hF0.ne' hG0.ne']
      nlinarith [Real.log_two_lt_d9]


/-- The quantitative size and logarithm estimates for the frozen sample scale. -/
theorem mainScale_bounds {p : Parameters} {n d : ℕ} (hv : p.Valid n d 2) :
    4 ≤ mainScale p d ∧ 4 ≤ (p.α : ℝ) * mainScale p d ∧
      Real.log (mainScale p d) ≤ 27 * ((p.t : ℝ) + 1) * publicLog p d := by
  let a : ℝ := p.α
  let e : ℝ := p.ε
  let t : ℝ := p.t
  let L := publicLog p d
  let L₀ := mainPublicLog p
  have hL₀ : 1 ≤ L₀ := (publicLog_bounds hv.unitDimension).1
  have hL₀L : L₀ ≤ L := mainPublicLog_le_publicLog p hv.2.1
  let Rlog := Real.log (p.R : ℝ)
  let U := dimensionMass p d + blockTerm p.t p.α
  have hForm : mainScale p d = (t + 1) ^ 2 * Rlog * L₀ ^ 2 * U / e := by
    simp only [mainScale, mainThreshold, one_mul, U, dimensionMass, t, Rlog, L₀, e]
    ring
  have ht : 2 ≤ t := by dsimp [t]; exact_mod_cast hv.2.2.1
  have ha : 0 < a := by dsimp [a]; exact_mod_cast hv.2.2.2.2.1
  have ha1 : a ≤ 1 := by dsimp [a]; exact_mod_cast hv.2.2.2.2.2.1
  have he : 0 < e := by dsimp [e]; exact_mod_cast hv.2.2.2.2.2.2.1
  have he1 : e ≤ 1 := by dsimp [e]; exact_mod_cast hv.2.2.2.2.2.2.2.1
  have hR2 : (2 : ℝ) ≤ p.R := by exact_mod_cast hv.2.2.2.2.2.2.2.2.2.2.1
  have hRlog : (1 / 2 : ℝ) ≤ Rlog :=
    log_two_half.trans (Real.log_le_log (by norm_num) hR2)
  obtain ⟨hL, _, hLR, _, hLe, _⟩ := publicLog_bounds hv
  obtain ⟨hF, hG, hFa, hLU⟩ := mainMass_bounds hv
  have hU : 1 ≤ U := by dsimp [U]; linarith
  have haU : 1 ≤ a * U := by
    dsimp [U]
    rw [mul_add]
    exact hFa.trans (le_add_of_nonneg_right (by positivity))
  have hWa : 4 ≤ a * mainScale p d := calc
    _ ≤ (3 : ℝ) ^ 2 * (1 / 2) * 1 ^ 2 * 1 / 1 := by norm_num
    _ ≤ (t + 1) ^ 2 * Rlog * L₀ ^ 2 * (a * U) / e := by gcongr; linarith
    _ = _ := by rw [hForm]; ring
  have hW0 : 0 ≤ mainScale p d := by rw [hForm]; positivity
  have hW : 4 ≤ mainScale p d := hWa.trans (by simpa using mul_le_mul_of_nonneg_right ha1 hW0)
  refine ⟨hW, hWa, ?_⟩
  have ht1 : 0 < t + 1 := by linarith
  have hlogt := Real.log_le_sub_one_of_pos ht1
  have hlogR : Real.log Rlog ≤ L :=
    (Real.log_le_log (by linarith : 0 < Rlog) (le_add_of_nonneg_left zero_le_one)).trans hLR
  have hlogL := Real.log_le_sub_one_of_pos (by linarith : 0 < L₀)
  have hLgLU : Real.log U ≤ 20 * (t + 1) * L := hLU
  rw [hForm, Real.log_div (by positivity) he.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  have hLoge : -Real.log e ≤ L := by simpa only [log_div_one] using hLe
  have hMono := mul_le_mul_of_nonneg_left hL (show 0 ≤ t by linarith)
  push_cast
  nlinarith

/-- The logarithms in the public block choice and in the required block size. -/
noncomputable def mainBlockLog (p : Parameters) (d : ℕ) (n : ℝ) : ℝ :=
  Real.log ((2 * (d : ℝ) * (p.R : ℝ) / ((p.α : ℝ) * (p.β : ℝ))) * n)

noncomputable def mainSubsampleLog (p : Parameters) (n : ℝ) : ℝ :=
  Real.log ((3 / (p.β : ℝ)) * n)

/-- Solve the implicit block requirement at the dimension-one cutoff. -/
private theorem exists_unit_block_budget (M : ℝ) (hM : 0 ≤ M) :
    ∃ K : ℕ, (4 : ℝ) ≤ K ∧ ∀ (p : Parameters) (n : ℕ), p.Valid n 1 2 →
      mainThreshold K p 1 ≤ n →
      (M / (p.ε : ℝ)) * blockTerm p.t p.α *
        (mainBlockLog p 1 n * mainSubsampleLog p n) ≤ n := by
  obtain ⟨K, hK, hKC⟩ := exists_main_coefficient (4 * 80 * 32 * M) (by positivity)
  refine ⟨K, hK, ?_⟩
  intro p n hv hN
  let d : ℕ := 1
  let e : ℝ := p.ε
  let a : ℝ := p.α
  let b : ℝ := p.β
  let R : ℝ := p.R
  let L := publicLog p d
  let s : ℝ := (p.t : ℝ) + 1
  let W := mainScale p d
  let N := (K : ℝ) * W
  let Q := 1 + Real.log K
  let U := Q * s * L
  let A := 2 * (d : ℝ) * R / (a * b)
  let B := 3 / b
  let ℓ := Real.log R
  have hR : 2 ≤ R := by dsimp [R]; exact_mod_cast hv.2.2.2.2.2.2.2.2.2.2.1
  have hR0 : 0 < R := by linarith
  have ha : 0 < a := by dsimp [a]; exact_mod_cast hv.2.2.2.2.1
  have ha1 : a ≤ 1 := by dsimp [a]; exact_mod_cast hv.2.2.2.2.2.1
  have he : 0 < e := by dsimp [e]; exact_mod_cast hv.2.2.2.2.2.2.1
  have hb : 0 < b := by dsimp [b]; exact_mod_cast hv.2.2.2.2.2.2.2.2.1
  have hb1 : b ≤ 1 := by
    dsimp [b]
    exact_mod_cast (show p.β ≤ 1 by linarith [hv.2.2.2.2.2.2.2.2.2.1])
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast hv.2.1
  have hd0 : (0 : ℝ) < d := by linarith
  have hS : 1 ≤ s := by dsimp [s]; linarith [Nat.cast_nonneg (α := ℝ) p.t]
  have hK0 : (0 : ℝ) < K := by linarith
  have hKlog := Real.log_nonneg (show (1 : ℝ) ≤ K by linarith)
  have hQ : 1 ≤ Q := by dsimp [Q]; linarith
  obtain ⟨hL, hdL, _, haL, _, hbL⟩ := publicLog_bounds hv
  obtain ⟨hW, _, hLogW⟩ := mainScale_bounds hv
  have hW0 : 0 < W := by linarith
  have hNU : N ≤ (n : ℝ) := by simpa only [mainThreshold_eq_mul_scale] using hN
  have hN4 : 4 ≤ N := by
    dsimp [N]
    calc
      _ ≤ (4 : ℝ) * 4 := by norm_num
      _ ≤ _ := mul_le_mul hK hW (by norm_num) hK0.le
  have hN0 : 0 < N := by linarith
  have hℓ : 1 / 2 ≤ ℓ := log_two_half.trans (Real.log_le_log (by norm_num) hR)
  have hU_sL : s * L ≤ U := by
    rw [show U = Q * (s * L) by dsimp [U]; ring]
    exact le_mul_of_one_le_left (by positivity) hQ
  have hU_L : L ≤ U := (le_mul_of_one_le_left (by linarith) hS).trans hU_sL
  have hU1 : 1 ≤ U := hL.trans hU_L
  have hUq : Real.log K ≤ U := by
    have hq : Q ≤ U := by
      rw [show U = Q * (s * L) by dsimp [U]; ring]
      apply le_mul_of_one_le_right (by linarith)
      exact one_le_mul_of_one_le_of_one_le hS hL
    linarith [show Q = 1 + Real.log K by rfl]
  have hLogN : Real.log N ≤ 28 * U := by
    dsimp only [N]
    rw [Real.log_mul hK0.ne' hW0.ne']
    have hmono := mul_le_mul_of_nonneg_left hU_sL (show (0 : ℝ) ≤ 27 by norm_num)
    change Real.log W ≤ 27 * s * L at hLogW
    linarith
  have hA : 1 ≤ A := by
    dsimp [A]
    apply (le_div_iff₀ (mul_pos ha hb)).mpr
    have h1 := mul_le_mul ha1 hb1 hb.le (by norm_num)
    have h2 := mul_le_mul hd hR (by norm_num : (0 : ℝ) ≤ 2) hd0.le
    linarith
  have hB : 1 ≤ B := by dsimp [B]; apply (le_div_iff₀ hb).2; linarith
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hLog4 : (1 : ℝ) ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
    linarith [log_two_half]
  have hLogAN : 1 ≤ Real.log (A * N) := hLog4.trans (Real.log_le_log (by norm_num)
    (hN4.trans (le_mul_of_one_le_left hN0.le hA)))
  have hLogBN : 1 ≤ Real.log (B * N) := hLog4.trans (Real.log_le_log (by norm_num)
    (hN4.trans (le_mul_of_one_le_left hN0.le hB)))
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlog3 : Real.log 3 ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hLogA : Real.log (A * N) ≤ 80 * ℓ * U := by
    rw [Real.log_mul hA0.ne' hN0.ne']
    dsimp [A]
    rw [Real.log_div (by positivity) (mul_ne_zero ha.ne' hb.ne'),
      Real.log_mul (by positivity) hR0.ne', Real.log_mul (by norm_num) hd0.ne',
      Real.log_mul ha.ne' hb.ne']
    rw [log_div_one] at haL hbL
    have hMul := mul_le_mul_of_nonneg_right hℓ (show 0 ≤ U by linarith)
    have hMul' := le_mul_of_one_le_right (show 0 ≤ ℓ by linarith) hU1
    linarith
  have hLogB : Real.log (B * N) ≤ 32 * U := by
    rw [Real.log_mul hB0.ne' hN0.ne']
    dsimp [B]
    rw [Real.log_div (by norm_num) hb.ne']
    have hbL' : -Real.log b ≤ L := by simpa only [log_div_one] using hbL
    linarith
  have hcut :=
    log_product_le_scaled_cutoff hA0 hB0 hN0 hNU hLogAN hLogBN
  have hUV := mul_le_mul hLogA hLogB (show 0 ≤ Real.log (B * N) by linarith) (by positivity)
  let G := blockTerm p.t p.α
  let F := dimensionMass p d
  obtain ⟨hF, hG, _, _⟩ := mainMass_bounds hv
  have hM0 : 0 ≤ M / e * G := by positivity
  have hform : W = s ^ 2 * ℓ * L ^ 2 * (F + G) / e := by
    dsimp only [W, mainScale, mainThreshold, s, ℓ, L, R, F, G, dimensionMass, e, mainPublicLog, d]
    ring
  have hcutBudget : 4 * (M / e * G) * (Real.log (A * N) * Real.log (B * N)) ≤ N := calc
    _ ≤ 4 * (M / e * G) * ((80 * ℓ * U) * (32 * U)) :=
      mul_le_mul_of_nonneg_left hUV (by positivity)
    _ = (4 * 80 * 32 * M) * Q ^ 2 * (s ^ 2 * ℓ * L ^ 2 * G / e) := by
      dsimp only [U]
      ring
    _ ≤ (K : ℝ) * W := by
      rw [hform]
      gcongr
      exact le_add_of_nonneg_left (show 0 ≤ F by linarith)
  change (M / e) * G * (Real.log (A * n) * Real.log (B * n)) ≤ n
  calc
    _ ≤ (M / e * G) * (4 * ((n : ℝ) / N) * (Real.log (A * N) * Real.log (B * N))) :=
      mul_le_mul_of_nonneg_left hcut hM0
    _ = ((n : ℝ) / N) * (4 * (M / e * G) * (Real.log (A * N) * Real.log (B * N))) := by ring
    _ ≤ ((n : ℝ) / N) * N := mul_le_mul_of_nonneg_left hcutBudget (by positivity)
    _ = _ := by field_simp

/-- The block term only needs to pay for the logarithms at the dimension-one cutoff.
For larger dimensions the linear sample term ensures `d ≤ n`, so the actual block
logarithm is at most twice its dimension-one value at the same sample size. -/
theorem exists_main_block_budget (M : ℝ) (hM : 0 ≤ M) :
    ∃ K : ℕ, (4 : ℝ) ≤ K ∧ ∀ (p : Parameters) (n d : ℕ), p.Valid n d 2 →
      mainThreshold K p d ≤ n →
      (M / (p.ε : ℝ)) * blockTerm p.t p.α *
        (mainBlockLog p d n * mainSubsampleLog p n) ≤ n := by
  obtain ⟨K, hK, hBudget⟩ := exists_unit_block_budget (2 * M) (by positivity)
  refine ⟨K, hK, ?_⟩
  intro p n d hv hs
  let F := (p.α : ℝ) ^ (-7 + 4 / (p.t : ℝ))
  let G := blockTerm p.t p.α
  let H := (K : ℝ) * ((p.t : ℝ) + 1) ^ 2 * Real.log p.R * mainPublicLog p ^ 2 / (p.ε : ℝ)
  have hF : 1 ≤ F := by simpa [dimensionMass, F] using (mainMass_bounds hv.unitDimension).1
  have hG : 1 ≤ G := (mainMass_bounds hv).2.1
  have hL : 1 ≤ mainPublicLog p := (publicLog_bounds hv.unitDimension).1
  have he : (0 : ℝ) < p.ε := by exact_mod_cast hv.2.2.2.2.2.2.1
  have he1 : (p.ε : ℝ) ≤ 1 := by exact_mod_cast hv.2.2.2.2.2.2.2.1
  have hR : (2 : ℝ) ≤ p.R := by exact_mod_cast hv.2.2.2.2.2.2.2.2.2.2.1
  have hℓ := log_two_half.trans (Real.log_le_log (by norm_num) hR)
  have ht : (1 : ℝ) ≤ (p.t : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p.t]
  have hH : 1 ≤ H := calc
    _ ≤ (4 : ℝ) * 1 ^ 2 * (1 / 2) * 1 ^ 2 / 1 := by norm_num
    _ ≤ _ := by dsimp only [H]; gcongr
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast hv.2.1
  change H * ((d : ℝ) * F + G) ≤ n at hs
  have hUnit : mainThreshold K p 1 ≤ n := by
    apply le_trans _ hs
    change H * ((1 : ℕ) * F + G) ≤ _
    gcongr
    exact_mod_cast hv.2.1
  have hdn : (d : ℝ) ≤ n := calc
    _ ≤ (d : ℝ) * F := le_mul_of_one_le_right (Nat.cast_nonneg d) hF
    _ ≤ (d : ℝ) * F + G := le_add_of_nonneg_right (by linarith)
    _ ≤ H * ((d : ℝ) * F + G) := le_mul_of_one_le_left (by positivity) hH
    _ ≤ _ := hs
  let x := 2 * (p.R : ℝ) / ((p.α : ℝ) * (p.β : ℝ))
  have ha : (0 : ℝ) < p.α := by exact_mod_cast hv.2.2.2.2.1
  have ha1 : (p.α : ℝ) ≤ 1 := by exact_mod_cast hv.2.2.2.2.2.1
  have hb : (0 : ℝ) < p.β := by exact_mod_cast hv.2.2.2.2.2.2.2.2.1
  have hb1 : (p.β : ℝ) ≤ 1 := by
    exact_mod_cast (show p.β ≤ 1 by linarith [hv.2.2.2.2.2.2.2.2.2.1])
  have hx : 1 ≤ x := by
    apply (le_div_iff₀ (mul_pos ha hb)).2
    linarith [mul_le_mul ha1 hb1 hb.le zero_le_one]
  have hn : (1 : ℝ) ≤ n := hd.trans hdn
  have hxn : (d : ℝ) ≤ x * n := hdn.trans (le_mul_of_one_le_left (Nat.cast_nonneg n) hx)
  have hlog : mainBlockLog p d n ≤ 2 * mainBlockLog p 1 n := calc
    _ = Real.log ((x * n) * d) := by unfold mainBlockLog; congr 1; dsimp [x]; ring
    _ ≤ Real.log ((x * n) ^ 2) := by
      apply Real.log_le_log (by positivity)
      rw [pow_two]
      gcongr
    _ = _ := by rw [Real.log_pow]; simp [mainBlockLog, x]
  have hsub : 0 ≤ mainSubsampleLog p n := by
    apply Real.log_nonneg (one_le_mul_of_one_le_of_one_le _ hn)
    apply (le_div_iff₀ hb).2
    linarith
  calc
    _ ≤ M / (p.ε : ℝ) * G * ((2 * mainBlockLog p 1 n) * mainSubsampleLog p n) := by gcongr
    _ = (2 * M) / (p.ε : ℝ) * G * (mainBlockLog p 1 n * mainSubsampleLog p n) := by ring
    _ ≤ _ := hBudget p n hv.unitDimension hUnit

end ListDecoding
