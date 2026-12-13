import SparseMean.Deficit.Defs

/-!
# The slack schedule `F(T) = 2^{⌊κT⌋}(1 + {κT})`

`SparseMean/Bit/DEFICIT.md` §1.5, facts (F1)–(F5) about `slackF` and the slack `slack P = ν_c F`.
Everything is first proved for `slackG x = 2^{⌊x⌋}(1 + {x})`, so that `slackF κ T = slackG (κT)`.

* (F1) `slackF_zero`, `slackF_pos`, `one_le_slackF`, `slackF_strictMono`, `slackF_mono`,
  `continuous_slackF`.
* (F2) `slackF_add_inv`, `slackF_add_one`.
* (F3) `slackF_add_ge`.
* (F4) `slackF_add_ge_one_add`.
* (F5) `slackF_le` (rpow form) and `slackF_le_two_mul_zpow`.

The `slack_*` lemmas restate these for `slack P T = P.nuc * slackF P.kappa T`.
-/

noncomputable section

namespace SparseMean.Deficit

/-! ### The unscaled schedule `G(x) = 2^{⌊x⌋}(1 + {x})` -/

/-- `G(x) = 2^{⌊x⌋}(1 + {x})`, so that `F(T) = G(κT)` (`DEFICIT.md` §1.5). -/
def slackG (x : ℝ) : ℝ := (2 : ℝ) ^ ⌊x⌋ * (1 + Int.fract x)

theorem slackF_eq_slackG (κ : ℕ) (T : ℝ) : slackF κ T = slackG ((κ : ℝ) * T) := rfl

/-- On `[k, k + 1)` the schedule is the affine map `2^k (1 + (x - k))`. -/
theorem slackG_eq_of_floor {x : ℝ} {k : ℤ} (h₁ : (k : ℝ) ≤ x) (h₂ : x < k + 1) :
    slackG x = (2 : ℝ) ^ k * (1 + (x - k)) := by
  have hk : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨h₁, h₂⟩
  rw [slackG, ← Int.self_sub_floor, hk]

theorem slackG_pos (x : ℝ) : 0 < slackG x :=
  mul_pos (zpow_pos (by norm_num) _) (by linarith [Int.fract_nonneg x])

theorem slackG_add_one (x : ℝ) : slackG (x + 1) = 2 * slackG x := by
  simp only [slackG, Int.floor_add_one, Int.fract_add_one,
    zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
  ring

theorem slackG_add_nat (x : ℝ) (N : ℕ) : slackG (x + N) = 2 ^ N * slackG x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.cast_succ, ← add_assoc, slackG_add_one, ih, pow_succ]
    ring

theorem slackG_lt_zpow_succ (x : ℝ) : slackG x < (2 : ℝ) ^ (⌊x⌋ + 1) := by
  rw [zpow_add_one₀ two_ne_zero, slackG]
  have := Int.fract_lt_one x
  have := zpow_pos (two_pos : (0 : ℝ) < 2) ⌊x⌋
  nlinarith

theorem zpow_floor_le_slackG (x : ℝ) : (2 : ℝ) ^ ⌊x⌋ ≤ slackG x := by
  rw [slackG]
  have := Int.fract_nonneg x
  have := zpow_pos (two_pos : (0 : ℝ) < 2) ⌊x⌋
  nlinarith

theorem slackG_strictMono : StrictMono slackG := by
  intro x y hxy
  rcases lt_or_eq_of_le (Int.floor_mono hxy.le) with h | h
  · calc slackG x < (2 : ℝ) ^ (⌊x⌋ + 1) := slackG_lt_zpow_succ x
      _ ≤ (2 : ℝ) ^ ⌊y⌋ := zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ ≤ slackG y := zpow_floor_le_slackG y
  · have hf : Int.fract x < Int.fract y := by
      rw [← Int.self_sub_floor, ← Int.self_sub_floor, h]
      linarith
    rw [slackG, slackG, h]
    have := zpow_pos (two_pos : (0 : ℝ) < 2) ⌊y⌋
    nlinarith

/-- `G(x) = 2^x · p({x})` with `p(φ) = (1 + φ) / 2^φ`, which is continuous and `p 0 = p 1`. -/
theorem slackG_eq_rpow_mul (x : ℝ) :
    slackG x = (2 : ℝ) ^ x * ((1 + Int.fract x) / (2 : ℝ) ^ Int.fract x) := by
  have h2 : (2 : ℝ) ^ x = (2 : ℝ) ^ ⌊x⌋ * (2 : ℝ) ^ Int.fract x := by
    conv_lhs => rw [← Int.floor_add_fract x]
    rw [Real.rpow_add (by norm_num), Real.rpow_intCast]
  have hp : (0 : ℝ) < (2 : ℝ) ^ Int.fract x := Real.rpow_pos_of_pos (by norm_num) _
  rw [h2, slackG]
  field_simp

theorem continuous_slackG : Continuous slackG := by
  have hc : Continuous fun φ : ℝ => (1 + φ) / (2 : ℝ) ^ φ :=
    (continuous_const.add continuous_id).div
      (Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0))
      (fun φ => (Real.rpow_pos_of_pos (by norm_num) φ).ne')
  have hf : Continuous ((fun φ : ℝ => (1 + φ) / (2 : ℝ) ^ φ) ∘ Int.fract) :=
    ContinuousOn.comp_fract'' hc.continuousOn (by norm_num)
  have he : slackG = fun x => (2 : ℝ) ^ x * ((fun φ : ℝ => (1 + φ) / (2 : ℝ) ^ φ) ∘ Int.fract) x :=
    funext slackG_eq_rpow_mul
  rw [he]
  exact (Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).mul hf

/-- (F3) for `G`: `G(x)(1 + u/2) ≤ G(x + u)` for `0 ≤ u ≤ 1`. -/
theorem slackG_add_ge (x : ℝ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    slackG x * (1 + u / 2) ≤ slackG (x + u) := by
  have hφ0 := Int.fract_nonneg x
  have hφ1 := Int.fract_lt_one x
  have hx : (⌊x⌋ : ℝ) + Int.fract x = x := Int.floor_add_fract x
  have hp := zpow_pos (two_pos : (0 : ℝ) < 2) ⌊x⌋
  rw [slackG_eq_of_floor (k := ⌊x⌋) (by linarith) (by linarith)]
  by_cases hc : Int.fract x + u < 1
  · rw [slackG_eq_of_floor (k := ⌊x⌋) (by linarith) (by linarith), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp.le
    nlinarith [mul_nonneg hu0 (sub_nonneg.2 hφ1.le)]
  · push Not at hc
    rw [slackG_eq_of_floor (k := ⌊x⌋ + 1) (by push_cast; linarith) (by push_cast; linarith),
      zpow_add_one₀ two_ne_zero, mul_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp.le
    push_cast
    nlinarith [sq_nonneg (1 - Int.fract x),
      mul_nonneg (sub_nonneg.2 hc) (by linarith : (0 : ℝ) ≤ 3 - Int.fract x)]

theorem one_add_nat_le_two_pow (N : ℕ) : (1 + N : ℝ) ≤ 2 ^ N := by
  have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) N
  norm_num at this
  linarith

/-- (F4) for `G`: `(1 + u/2) G(x) ≤ G(x + u)` for all `u ≥ 0`. -/
theorem slackG_add_ge_of_nonneg (x : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    (1 + u / 2) * slackG x ≤ slackG (x + u) := by
  set N := ⌊u⌋₊ with hN
  set r := u - N with hr
  have hr0 : 0 ≤ r := sub_nonneg.2 (Nat.floor_le hu)
  have hr1 : r < 1 := by
    have := Nat.lt_floor_add_one u
    rw [hr]
    linarith
  have hsplit : x + u = (x + r) + N := by rw [hr]; ring
  rw [hsplit, slackG_add_nat]
  have h3 := slackG_add_ge x hr0 hr1.le
  have hpow := one_add_nat_le_two_pow N
  have hg := slackG_pos x
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hcoef : 1 + u / 2 ≤ 2 ^ N * (1 + r / 2) := by
    have hu' : u = N + r := by rw [hr]; ring
    nlinarith [mul_le_mul_of_nonneg_right hpow (by linarith : (0 : ℝ) ≤ 1 + r / 2)]
  calc (1 + u / 2) * slackG x ≤ 2 ^ N * (slackG x * (1 + r / 2)) := by
        nlinarith [mul_le_mul_of_nonneg_right hcoef hg.le]
    _ ≤ 2 ^ N * slackG (x + r) := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- (F5) for `G`: `G(x) ≤ 2 · 2^{⌊x⌋}`. -/
theorem slackG_le_two_mul_zpow (x : ℝ) : slackG x ≤ 2 * (2 : ℝ) ^ ⌊x⌋ := by
  have := slackG_lt_zpow_succ x
  rw [zpow_add_one₀ two_ne_zero] at this
  linarith

/-- (F5) for `G`: `G(x) ≤ 2^{x + 1}`. -/
theorem slackG_le_rpow (x : ℝ) : slackG x ≤ (2 : ℝ) ^ (x + 1) := by
  have h := (slackG_lt_zpow_succ x).le
  rw [← Real.rpow_intCast] at h
  refine h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  push_cast
  linarith [Int.floor_le x]

/-! ### The schedule `F(T) = G(κT)` -/

variable {κ : ℕ}

/-- (F1) `F > 0`. -/
theorem slackF_pos (κ : ℕ) (T : ℝ) : 0 < slackF κ T := slackG_pos _

/-- (F1) `F(0) = 1`. -/
theorem slackF_zero (κ : ℕ) : slackF κ 0 = 1 := by
  simp [slackF]

/-- (F1) `F(T) ≥ 1` for `T ≥ 0` (any `κ`, including `κ = 0`). -/
theorem one_le_slackF (κ : ℕ) {T : ℝ} (hT : 0 ≤ T) : 1 ≤ slackF κ T := by
  have hx : 0 ≤ (κ : ℝ) * T := mul_nonneg (Nat.cast_nonneg κ) hT
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ⌊(κ : ℝ) * T⌋ :=
    one_le_zpow₀ (by norm_num) (Int.floor_nonneg.mpr hx)
  exact h1.trans (zpow_floor_le_slackG _)

/-- (F1) `F` is continuous. -/
theorem continuous_slackF (κ : ℕ) : Continuous (slackF κ) :=
  continuous_slackG.comp (continuous_const.mul continuous_id)

/-- (F1) `F` is strictly increasing for `κ ≥ 1`. -/
theorem slackF_strictMono (hκ : 1 ≤ κ) : StrictMono (slackF κ) := by
  have hκ' : (0 : ℝ) < κ := by exact_mod_cast hκ
  intro T T' h
  exact slackG_strictMono (mul_lt_mul_of_pos_left h hκ')

/-- (F1) `F` is monotone for `κ ≥ 1`. -/
theorem slackF_mono (hκ : 1 ≤ κ) : Monotone (slackF κ) := (slackF_strictMono hκ).monotone

/-- (F2) `F(T + 1/κ) = 2F(T)`. -/
theorem slackF_add_inv (hκ : 1 ≤ κ) (T : ℝ) : slackF κ (T + 1 / κ) = 2 * slackF κ T := by
  have hκ' : (κ : ℝ) ≠ 0 := by positivity
  rw [slackF_eq_slackG, slackF_eq_slackG, mul_add, mul_one_div_cancel hκ', slackG_add_one]

/-- (F2) `F(T + 1) = 2^κ F(T)`. -/
theorem slackF_add_one (κ : ℕ) (T : ℝ) : slackF κ (T + 1) = 2 ^ κ * slackF κ T := by
  rw [slackF_eq_slackG, slackF_eq_slackG, mul_add, mul_one, slackG_add_nat]

/-- (F3) `F(T)(1 + κδ/2) ≤ F(T + δ)` for `0 ≤ δ ≤ 1/κ`. -/
theorem slackF_add_ge (hκ : 1 ≤ κ) {T δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / κ) :
    slackF κ T * (1 + κ * δ / 2) ≤ slackF κ (T + δ) := by
  have hκ' : (0 : ℝ) < κ := by exact_mod_cast hκ
  have hu1 : (κ : ℝ) * δ ≤ 1 := by
    calc (κ : ℝ) * δ ≤ κ * (1 / κ) := mul_le_mul_of_nonneg_left hδ1 hκ'.le
      _ = 1 := mul_one_div_cancel hκ'.ne'
  rw [slackF_eq_slackG, slackF_eq_slackG, mul_add (κ : ℝ) T δ]
  exact slackG_add_ge _ (mul_nonneg hκ'.le hδ0) hu1

/-- (F4) `(1 + δ) F(T) ≤ F(T + δ)` for `δ ≥ 0`, when `κ ≥ 2`. -/
theorem slackF_add_ge_one_add (hκ : 2 ≤ κ) {T δ : ℝ} (hδ : 0 ≤ δ) :
    (1 + δ) * slackF κ T ≤ slackF κ (T + δ) := by
  have hκ' : (2 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hcoef : 1 + δ ≤ 1 + (κ : ℝ) * δ / 2 := by nlinarith
  rw [slackF_eq_slackG, slackF_eq_slackG, mul_add (κ : ℝ) T δ]
  calc (1 + δ) * slackG (κ * T) ≤ (1 + (κ : ℝ) * δ / 2) * slackG (κ * T) :=
        mul_le_mul_of_nonneg_right hcoef (slackG_pos _).le
    _ ≤ slackG (κ * T + κ * δ) :=
        slackG_add_ge_of_nonneg _ (mul_nonneg (by linarith) hδ)

/-- (F5) `F(T) ≤ 2 · 2^{⌊κT⌋}`. -/
theorem slackF_le_two_mul_zpow (κ : ℕ) (T : ℝ) :
    slackF κ T ≤ 2 * (2 : ℝ) ^ ⌊(κ : ℝ) * T⌋ := slackG_le_two_mul_zpow _

/-- (F5) `F(T) ≤ 2^{κT + 1}` (for every real `T`). -/
theorem slackF_le (κ : ℕ) (T : ℝ) : slackF κ T ≤ (2 : ℝ) ^ ((κ : ℝ) * T + 1) :=
  slackG_le_rpow _

/-! ### The slack `η(T) = ν_c F(T)` -/

variable {d m : ℕ}

theorem slack_pos (P : Params d m) (h : 0 < P.nuc) (T : ℝ) : 0 < slack P T :=
  mul_pos h (slackF_pos _ _)

theorem slack_nonneg (P : Params d m) (h : 0 ≤ P.nuc) (T : ℝ) : 0 ≤ slack P T :=
  mul_nonneg h (slackF_pos _ _).le

theorem slack_zero (P : Params d m) : slack P 0 = P.nuc := by
  rw [slack, slackF_zero, mul_one]

theorem slack_mono (P : Params d m) (h : 0 ≤ P.nuc) (hκ : 1 ≤ P.kappa) : Monotone (slack P) :=
  fun _ _ hT => mul_le_mul_of_nonneg_left (slackF_mono hκ hT) h

theorem slack_strictMono (P : Params d m) (h : 0 < P.nuc) (hκ : 1 ≤ P.kappa) :
    StrictMono (slack P) :=
  fun _ _ hT => mul_lt_mul_of_pos_left (slackF_strictMono hκ hT) h

theorem continuous_slack (P : Params d m) : Continuous (slack P) :=
  continuous_const.mul (continuous_slackF _)

/-- (F2) for `η`. -/
theorem slack_add_inv (P : Params d m) (hκ : 1 ≤ P.kappa) (T : ℝ) :
    slack P (T + 1 / P.kappa) = 2 * slack P T := by
  rw [slack, slack, slackF_add_inv hκ]
  ring

/-- (F2) for `η`. -/
theorem slack_add_one (P : Params d m) (T : ℝ) : slack P (T + 1) = 2 ^ P.kappa * slack P T := by
  rw [slack, slack, slackF_add_one]
  ring

/-- (F3) for `η`. -/
theorem slack_add_ge (P : Params d m) (h : 0 ≤ P.nuc) (hκ : 1 ≤ P.kappa) {T δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / P.kappa) :
    slack P T * (1 + P.kappa * δ / 2) ≤ slack P (T + δ) := by
  rw [slack, slack, mul_assoc]
  exact mul_le_mul_of_nonneg_left (slackF_add_ge hκ hδ0 hδ1) h

/-- (F4) for `η`. -/
theorem slack_add_ge_one_add (P : Params d m) (h : 0 ≤ P.nuc) (hκ : 2 ≤ P.kappa) {T δ : ℝ}
    (hδ : 0 ≤ δ) : (1 + δ) * slack P T ≤ slack P (T + δ) := by
  rw [slack, slack, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (slackF_add_ge_one_add hκ hδ) h

/-- (F5) for `η`. -/
theorem slack_le (P : Params d m) (h : 0 ≤ P.nuc) (T : ℝ) :
    slack P T ≤ P.nuc * (2 : ℝ) ^ ((P.kappa : ℝ) * T + 1) :=
  mul_le_mul_of_nonneg_left (slackF_le _ _) h

end SparseMean.Deficit
