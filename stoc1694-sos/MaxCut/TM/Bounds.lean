module

public import MaxCut.TM.ParamsCert

@[expose] public section

/-!
# The capped quantities are at most the number of coins

`one_le_walkBits`: the walk reads at least one coin per step. Hence `M` and `⌈2λW⌉` are at most
`c₃ = walkSteps · walkBits ≤ coinsOf` (`M_le_coinsOf`, `atom_le_coinsOf`). `M_le_poly` and
`atom_le_poly` bound both by `K (n + 1)^8`.
-/

set_option autoImplicit false

open SBM1694FiniteWalk PurePrivacy1694.SBMPartial PurePrivacy1694.SBMPartial.Grid

namespace MaxCut.TM

theorem one_le_ceilLog₂ {x : ℚ} (hx : 1 < x) : 1 ≤ ceilLog₂ x := by
  unfold ceilLog₂
  have h1 : 1 < ⌈x⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast hx)
  rw [Nat.one_le_iff_ne_zero, Ne, Nat.size_eq_zero]
  omega

theorem logError_le (lam : ℚ) : logError lam ≤ 1 / 1000 := min_le_right _ _

theorem one_le_rowBits {k M : ℕ} {lam : ℚ} (W : ℚ) (hk : 0 < k) (hM : 0 < M) (hlam : 0 < lam) :
    1 ≤ rowBits k M lam W := by
  unfold rowBits
  apply one_le_ceilLog₂
  have hw := rowWidth_pos (W := W) hk hM hlam
  have hlt : rowWidth k M lam W < 1 := by
    unfold rowWidth
    have he := walkError_pos (k := k) (M := M) (W := W) hlam
    have he1 : walkError k M lam W < 1 := by
      unfold walkError
      have h1 := logError_le lam
      have h2 : (0 : ℚ) < 1 / 2 ^ atomExponent k M (lam * W) := by positivity
      have h3 : (1 : ℚ) / 2 ^ atomExponent k M (lam * W) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
      have h4 := (logError_pos hlam).le
      nlinarith
    have hs : (1 : ℚ) ≤ steps k M lam W := by exact_mod_cast steps_pos hk hM lam W
    have hk' : (1 : ℚ) ≤ k := by exact_mod_cast hk
    rw [div_lt_one (by positivity)]
    nlinarith
  rw [lt_div_iff₀ hw]
  linarith

variable (c : Const) {n : ℕ}

theorem lam_pos (he : 0 < c.e) : 0 < c.lam := by unfold Const.lam; positivity

theorem one_le_walkBits (he : 0 < c.e) : 1 ≤ (c.par n).walkBits :=
  one_le_rowBits _ (c.k_pos n) (c.M_pos n) (lam_pos c he)

theorem M_le_steps : c.M n ≤ steps (c.k n) (c.M n) c.lam (c.Wq n) := by
  unfold steps walkSteps
  have h1 : 1 ≤ c.k n ^ 2 := Nat.one_le_pow _ _ (c.k_pos n)
  have h2 : c.M n ≤ c.M n ^ 2 := Nat.le_self_pow (by norm_num) _
  have h3 : 1 ≤ 64 * (atomExponent (c.k n) (c.M n) (c.lam * c.Wq n) +
      ceilLog₂ (1 / walkError (c.k n) (c.M n) c.lam (c.Wq n)) + 2) := by omega
  calc c.M n ≤ c.M n ^ 2 := h2
    _ ≤ 64 * c.k n ^ 2 * c.M n ^ 2 * (atomExponent (c.k n) (c.M n) (c.lam * c.Wq n) +
        ceilLog₂ (1 / walkError (c.k n) (c.M n) c.lam (c.Wq n)) + 2) := by
      have := Nat.mul_le_mul h1 (Nat.le_refl (c.M n ^ 2))
      nlinarith

theorem atom_le_steps : ⌈2 * (c.lam * c.Wq n)⌉₊ ≤ steps (c.k n) (c.M n) c.lam (c.Wq n) := by
  unfold steps walkSteps
  have h1 : 1 ≤ 64 * c.k n ^ 2 * c.M n ^ 2 := by
    have := Nat.one_le_pow 2 _ (c.k_pos n); have := Nat.one_le_pow 2 _ (c.M_pos n); nlinarith
  have h2 : ⌈2 * (c.lam * c.Wq n)⌉₊ ≤ atomExponent (c.k n) (c.M n) (c.lam * c.Wq n) +
      ceilLog₂ (1 / walkError (c.k n) (c.M n) c.lam (c.Wq n)) + 2 := by
    unfold atomExponent; omega
  nlinarith

theorem steps_le_c₃ (he : 0 < c.e) : (c.par n).walkSteps ≤ (c.par n).c₃ := by
  unfold Par.c₃
  exact Nat.le_mul_of_pos_right _ (one_le_walkBits c he)

theorem c₃_le_coinsOf : (c.par n).c₃ ≤ coinsOf (c.par n) n := by unfold coinsOf; omega

theorem M_le_coinsOf (he : 0 < c.e) : c.M n ≤ coinsOf (c.par n) n :=
  (M_le_steps c).trans ((steps_le_c₃ c he).trans (c₃_le_coinsOf c))

theorem atom_le_coinsOf (he : 0 < c.e) : ⌈2 * (c.lam * c.Wq n)⌉₊ ≤ coinsOf (c.par n) n :=
  (atom_le_steps c).trans ((steps_le_c₃ c he).trans (c₃_le_coinsOf c))

/-! ### Polynomial bounds -/

/-- `k ≤ Kk (n + 1)`. -/
def Kk : ℕ := 3 * (4 * c.Dr * c.s' + c.K₀) + 1

theorem k_le (n : ℕ) : c.k n ≤ Kk c * (n + 1) := by
  unfold Const.k Const.s Kk
  have h1 := Nat.sqrt_le' (c.X n)
  have h2 := Nat.sqrt_le_self (c.X n)
  have hX : c.X n ≤ (4 * c.Dr * c.s' + c.K₀) * (n + 1) := by
    unfold Const.X; nlinarith
  nlinarith

/-- The constant of `M ≤ KM (n + 1)^8`. -/
def KM : ℕ := ⌈40 * |c.lam| * (c.lp : ℚ) ^ 2 * (2 + 6 * Kk c) * Kk c⌉₊ + 2

theorem M_le_poly (n : ℕ) : c.M n ≤ KM c * (n + 1) ^ 8 := by
  unfold Const.M KM
  have hk : (c.k n : ℚ) ≤ Kk c * (n + 1) := by exact_mod_cast k_le c n
  have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  have hk0 : (0 : ℚ) ≤ c.k n := Nat.cast_nonneg _
  have hR : c.R n ≤ ((n : ℚ) + 1) ^ 3 := by unfold Const.R; gcongr; linarith
  have hR0 : 0 ≤ c.R n := by unfold Const.R; positivity
  have hKk : (1 : ℚ) ≤ Kk c := by unfold Kk; norm_cast; omega
  have hLv : c.Lv n ≤ (c.lp : ℚ) ^ 2 * (2 + 6 * Kk c) * ((n : ℚ) + 1) ^ 4 := by
    unfold Const.Lv
    have h1 : (n : ℚ) ^ 3 ≤ ((n : ℚ) + 1) ^ 3 := by gcongr; linarith
    have h2 : (c.k n : ℚ) * c.R n ≤ Kk c * ((n : ℚ) + 1) ^ 4 := by
      calc (c.k n : ℚ) * c.R n ≤ (Kk c * (n + 1)) * ((n : ℚ) + 1) ^ 3 :=
            mul_le_mul hk hR hR0 (by positivity)
        _ = Kk c * ((n : ℚ) + 1) ^ 4 := by ring
    have h3 : ((n : ℚ) + 1) ^ 3 ≤ ((n : ℚ) + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have : (2 * (n : ℚ) ^ 3 + 6 * ((c.k n : ℚ) * c.R n)) ≤ (2 + 6 * Kk c) * ((n : ℚ) + 1) ^ 4 := by nlinarith
    have hlp : (0 : ℚ) ≤ (c.lp : ℚ) ^ 2 := by positivity
    calc (c.lp : ℚ) ^ 2 * (2 * (n : ℚ) ^ 3 + 6 * ((c.k n : ℚ) * c.R n))
        ≤ (c.lp : ℚ) ^ 2 * ((2 + 6 * Kk c) * ((n : ℚ) + 1) ^ 4) := mul_le_mul_of_nonneg_left this hlp
      _ = _ := by ring
  have hLv0 : 0 ≤ c.Lv n := by unfold Const.Lv; positivity
  have hx : 40 * c.lam * c.Lv n * c.R n * c.k n ≤
      (40 * |c.lam| * (c.lp : ℚ) ^ 2 * (2 + 6 * Kk c) * Kk c) * ((n : ℚ) + 1) ^ 8 := by
    have e1 : 40 * c.lam * c.Lv n * c.R n * c.k n ≤ 40 * |c.lam| * c.Lv n * c.R n * c.k n := by
      have := le_abs_self c.lam
      have : 0 ≤ c.Lv n * c.R n * c.k n := by positivity
      nlinarith
    have e2 : 40 * |c.lam| * c.Lv n * c.R n * c.k n ≤ 40 * |c.lam| *
        ((c.lp : ℚ) ^ 2 * (2 + 6 * Kk c) * ((n : ℚ) + 1) ^ 4) * ((n : ℚ) + 1) ^ 3 * (Kk c * (n + 1)) := by
      have ha : 0 ≤ 40 * |c.lam| := by positivity
      gcongr
    refine e1.trans (e2.trans (le_of_eq ?_))
    ring
  set K := 40 * |c.lam| * (c.lp : ℚ) ^ 2 * (2 + 6 * Kk c) * Kk c
  have hceil : ⌈40 * c.lam * c.Lv n * c.R n * c.k n⌉₊ ≤ ⌈K⌉₊ * (n + 1) ^ 8 + 1 := by
    rw [Nat.ceil_le]
    push_cast
    have hK : K ≤ ⌈K⌉₊ := Nat.le_ceil K
    have hp : (0 : ℚ) ≤ ((n : ℚ) + 1) ^ 8 := by positivity
    nlinarith
  have hp : 1 ≤ (n + 1) ^ 8 := Nat.one_le_pow _ _ (Nat.succ_pos n)
  nlinarith

/-- The constant of `⌈2λW⌉ ≤ KA (n + 1)^8`. -/
def KA : ℕ := ⌈2 * |c.lam| * (1 + (c.lp : ℚ) ^ 2 * (1 + Kk c) ^ 2)⌉₊ + 1

theorem atom_le_poly (n : ℕ) : ⌈2 * (c.lam * c.Wq n)⌉₊ ≤ KA c * (n + 1) ^ 8 := by
  unfold KA
  have hk : (c.k n : ℚ) ≤ Kk c * (n + 1) := by exact_mod_cast k_le c n
  have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  have hW : c.Wq n ≤ (1 + (c.lp : ℚ) ^ 2 * (1 + Kk c) ^ 2) * ((n : ℚ) + 1) ^ 8 := by
    unfold Const.Wq Const.R
    have h1 : (n : ℚ) ^ 2 ≤ ((n : ℚ) + 1) ^ 8 := by
      calc (n : ℚ) ^ 2 ≤ ((n : ℚ) + 1) ^ 2 := by gcongr; linarith
        _ ≤ ((n : ℚ) + 1) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2 : (n : ℚ) ^ 3 + c.k n * (n : ℚ) ^ 3 ≤ (1 + Kk c) * ((n : ℚ) + 1) ^ 4 := by
      have e1 : (n : ℚ) ^ 3 ≤ ((n : ℚ) + 1) ^ 4 := by
        calc (n : ℚ) ^ 3 ≤ ((n : ℚ) + 1) ^ 3 := by gcongr; linarith
          _ ≤ ((n : ℚ) + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have e2 : (c.k n : ℚ) * (n : ℚ) ^ 3 ≤ Kk c * ((n : ℚ) + 1) ^ 4 := by
        calc (c.k n : ℚ) * (n : ℚ) ^ 3 ≤ (Kk c * (n + 1)) * ((n : ℚ) + 1) ^ 3 := by
              gcongr; linarith
          _ = Kk c * ((n : ℚ) + 1) ^ 4 := by ring
      nlinarith
    have h3 : ((n : ℚ) ^ 3 + c.k n * (n : ℚ) ^ 3) ^ 2 ≤ (1 + Kk c) ^ 2 * ((n : ℚ) + 1) ^ 8 := by
      have h0 : 0 ≤ (n : ℚ) ^ 3 + c.k n * (n : ℚ) ^ 3 := by positivity
      calc ((n : ℚ) ^ 3 + c.k n * (n : ℚ) ^ 3) ^ 2 ≤ ((1 + Kk c) * ((n : ℚ) + 1) ^ 4) ^ 2 := by gcongr
        _ = (1 + Kk c) ^ 2 * ((n : ℚ) + 1) ^ 8 := by ring
    have hlp : (0 : ℚ) ≤ (c.lp : ℚ) ^ 2 := by positivity
    nlinarith
  have hW0 : 0 ≤ c.Wq n := by unfold Const.Wq; positivity
  set K := 2 * |c.lam| * (1 + (c.lp : ℚ) ^ 2 * (1 + Kk c) ^ 2)
  have hx : 2 * (c.lam * c.Wq n) ≤ K * ((n : ℚ) + 1) ^ 8 := by
    have e1 : 2 * (c.lam * c.Wq n) ≤ 2 * (|c.lam| * c.Wq n) := by
      have := le_abs_self c.lam; nlinarith
    have e2 : 2 * (|c.lam| * c.Wq n) ≤ 2 * (|c.lam| * ((1 + (c.lp : ℚ) ^ 2 * (1 + Kk c) ^ 2) *
        ((n : ℚ) + 1) ^ 8)) := by
      have := abs_nonneg c.lam; gcongr
    refine e1.trans (e2.trans (le_of_eq ?_)); ring
  rw [Nat.ceil_le]
  push_cast
  have hK : K ≤ ⌈K⌉₊ := Nat.le_ceil K
  have hp : (0 : ℚ) ≤ ((n : ℚ) + 1) ^ 8 := by positivity
  have hp1 : (1 : ℚ) ≤ ((n : ℚ) + 1) ^ 8 := one_le_pow₀ (by linarith)
  nlinarith

end MaxCut.TM
