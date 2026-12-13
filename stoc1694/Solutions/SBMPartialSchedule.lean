import Solutions.SBMPartialGrid
import Solutions.SBMPartialMixing
import Solutions.KSRunWalk

set_option autoImplicit false

open PurePrivacy1694.PolyComputable SBM1694FiniteWalk

namespace PurePrivacy1694.SBMPartial

/-- The exact integer ceiling of a base-two logarithm, clipped below at zero.
The implementation uses the bit length of one less than the integer ceiling. -/
def ceilLog₂ (x : ℚ) : ℕ := (⌈x⌉₊ - 1).size

theorem ceilLog₂_le_iff (x : ℚ) (j : ℕ) :
    ceilLog₂ x ≤ j ↔ (x : ℝ) ≤ (2 : ℝ) ^ j := by
  unfold ceilLog₂
  rw [Nat.size_le]
  have h : ⌈x⌉₊ - 1 < 2 ^ j ↔ ⌈x⌉₊ ≤ 2 ^ j := by
    have hpow : 0 < (2 : ℕ) ^ j := by positivity
    omega
  rw [h, Nat.ceil_le]
  exact_mod_cast Iff.rfl

theorem ceilLog₂_eq {x : ℚ} (hx : 0 < x) : ceilLog₂ x = ⌈Real.logb 2 (x : ℝ)⌉₊ := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have h (j : ℕ) : ⌈Real.logb 2 (x : ℝ)⌉₊ ≤ j ↔ (x : ℝ) ≤ (2 : ℝ) ^ j := by
    rw [Nat.ceil_le, Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hxR,
      Real.rpow_natCast]
  exact le_antisymm ((ceilLog₂_le_iff x _).2 ((h _).1 le_rfl))
    ((h _).2 ((ceilLog₂_le_iff x _).1 le_rfl))

theorem dyadic_ceilLog₂_le {x : ℚ} (hx : 0 < x) :
    1 / (2 : ℝ) ^ ceilLog₂ x ≤ 1 / (x : ℝ) := by
  exact one_div_le_one_div_of_le (by exact_mod_cast hx)
    ((ceilLog₂_le_iff x _).1 le_rfl)

open KST81 in
theorem poly_ceilLog₂ : PolyComputable ratCodec unaryCodec ceilLog₂ := by
  have hceil := pc_runNatCeil
  have hpred := (nat_sub.comp ((id : PolyComputable Codec.nat Codec.nat id).pair (const 1))).comp hceil
  have hsize : PolyComputable Codec.nat unaryCodec Nat.size :=
    (pc_runBitsToUnary.comp nat_toBits).congr Nat.size_eq_bits_len
  exact hsize.comp hpred

/-- The dyadic atom-floor exponent of the paper's grid schedule. -/
def atomExponent (k M : ℕ) (oscillation : ℚ) : ℕ :=
  ⌈2 * oscillation⌉₊ + k + k * M.size + 2

private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h : Real.exp (1 / 2) ≤ 2 := by
    have := Real.exp_bound_div_one_sub_of_interval
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
    norm_num at this
    exact this
  calc
    _ = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos _) h

/-- The public dyadic lower bound for every ideal grid atom. -/
theorem grid_reference_floor {k M : ℕ} (lam W : ℚ) (hlam : 0 ≤ lam)
    (F : Grid.Vertex k M → ℝ) (hosc : ∀ v w, F v - F w ≤ (W : ℝ)) (v : Grid.Vertex k M) :
    1 / (2 : ℝ) ^ atomExponent k M (lam * W) ≤ mass (Grid.reference (lam : ℝ) F) v := by
  have hlamR : (0 : ℝ) ≤ lam := by exact_mod_cast hlam
  let c := ⌈2 * (lam * W)⌉₊
  have hc : 2 * (lam : ℝ) * (W : ℝ) ≤ (c : ℝ) := by
    have h : 2 * lam * W ≤ (c : ℚ) := by
      simpa only [c, mul_assoc] using Nat.le_ceil (2 * (lam * W))
    exact_mod_cast h
  have hc' : Real.exp ((lam : ℝ) * (W : ℝ)) ≤ (2 : ℝ) ^ c := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg c)
    linarith only [hc, h]
  have hM : (M : ℝ) + 1 ≤ (2 : ℝ) ^ M.size := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_size_self M))
  have hbase : Real.exp ((lam : ℝ) * W) * (2 : ℝ) ^ k * ((M : ℝ) + 1) ^ k ≤
      (2 : ℝ) ^ atomExponent k M (lam * W) := by
    calc
      _ ≤ (2 : ℝ) ^ c * (2 : ℝ) ^ k * ((2 : ℝ) ^ M.size) ^ k :=
        mul_le_mul (mul_le_mul_of_nonneg_right hc' (by positivity))
          (pow_le_pow_left₀ (by positivity) hM k) (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (c + k + M.size * k) := by rw [← pow_mul, ← pow_add, ← pow_add]
      _ ≤ _ := by
        apply pow_le_pow_right₀ (by norm_num)
        unfold atomExponent
        rw [mul_comm M.size k]
        dsimp [c]
        omega
  calc
    _ ≤ 1 / (Real.exp ((lam : ℝ) * W) * (2 : ℝ) ^ k * ((M : ℝ) + 1) ^ k) :=
      one_div_le_one_div_of_le (by positivity) hbase
    _ = Real.exp (-(lam : ℝ) * W) / ((2 : ℝ) ^ k * ((M : ℝ) + 1) ^ k) := by
      rw [neg_mul, Real.exp_neg]
      field_simp
    _ ≤ _ := Grid.reference_atom_floor hlamR F hosc v

/-- The exact public number of walk steps in the grid sampler. -/
def walkSteps (k M B J : ℕ) : ℕ := 64 * k ^ 2 * M ^ 2 * (B + J + 2)

/-- The grid walk schedule makes the ideal-chain error at most half the
allowed error as soon as `2⁻ᴶ ≤ δ`. -/
theorem ideal_mixing_budget {S : Type*} [Fintype S] {P : S → PMF S} {π : PMF S}
    {k M : ℕ} (hk : 0 < k) (hM : 0 < M) (B J : ℕ)
    (hP : Mixing.Reversible P π) (hL : Mixing.Lazy P)
    (hgap : Mixing.HasGap P π (1 / (64 * (k : ℝ) ^ 2 * (M : ℝ) ^ 2)))
    (hfloor : ∀ v, 1 / (2 : ℝ) ^ B ≤ mass π v)
    {δ : ℝ} (hδ : 1 / (2 : ℝ) ^ J ≤ δ) (s : S) :
    totalVariation (walkLaw P (walkSteps k M B J) s) π ≤ δ / 2 := by
  let R : ℝ := 64 * (k : ℝ) ^ 2 * (M : ℝ) ^ 2
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Nat.succ_le_of_lt hk)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (Nat.succ_le_of_lt hM)
  have hR : 0 < R := by dsimp [R]; positivity
  have hR1 : 1 ≤ R := by
    dsimp [R]
    have hkn : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1
    have hMn : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ hM1
    exact (by norm_num : (1 : ℝ) ≤ 64 * 1 * 1).trans (by gcongr)
  have hgap1 : 1 / R ≤ 1 := (div_le_one hR).mpr hR1
  have hp (v : S) : 0 < mass π v := (by positivity : 0 < 1 / (2 : ℝ) ^ B).trans_le (hfloor v)
  have hmix := Mixing.totalVariation_walkLaw_le hP hL hgap hgap1 hp s (walkSteps k M B J)
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ B := one_le_pow₀ (by norm_num)
  have hinv : (mass π s)⁻¹ ≤ (2 : ℝ) ^ B := by
    calc
      _ ≤ (1 / (2 : ℝ) ^ B)⁻¹ := (inv_le_inv₀ (hp s) (by positivity)).mpr (hfloor s)
      _ = _ := by simp
  have hsqrt : Real.sqrt ((mass π s)⁻¹ - 1) ≤ (2 : ℝ) ^ B := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith only [hinv, mul_nonneg (sub_nonneg.mpr hpow) (show 0 ≤ (2 : ℝ) ^ B by positivity)]
  have htime : -(1 / R) * (walkSteps k M B J : ℝ) = -((B + J + 2 : ℕ) : ℝ) := by
    unfold walkSteps
    push_cast
    change -(1 / R) * (R * ((B : ℝ) + J + 2)) = -((B : ℝ) + J + 2)
    field_simp [hR.ne']
  have hbase : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
    rw [Real.exp_neg]
    simpa only [one_div] using
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) Real.exp_one_gt_two.le)
  have he : Real.exp (-((B + J + 2 : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) ^ (B + J + 2) := by
    rw [show (-((B + J + 2 : ℕ) : ℝ)) = ((B + J + 2 : ℕ) : ℝ) * (-1) by ring,
      Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hbase _
  change totalVariation (walkLaw P (walkSteps k M B J) s) π ≤ _ at hmix
  change _ ≤ (1 / 2) * Real.sqrt ((mass π s)⁻¹ - 1) *
    Real.exp (-(1 / R) * (walkSteps k M B J : ℝ)) at hmix
  rw [htime] at hmix
  refine hmix.trans ?_
  calc
    _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ B * (1 / 2 : ℝ) ^ (B + J + 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsqrt (by norm_num)) he (Real.exp_pos _).le
        (by positivity)
    _ = (1 / (2 : ℝ) ^ J) / 8 := by
      rw [pow_add, pow_add, div_pow, one_pow, div_pow, one_pow]
      field_simp
      norm_num
    _ ≤ (1 / (2 : ℝ) ^ J) / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
    _ ≤ _ := div_le_div_of_nonneg_right hδ (by norm_num)

end PurePrivacy1694.SBMPartial
