module

public import MaxCut.Params

@[expose] public section

/-!
# The parameters meet the utility conditions

`ConstOK` relates the numbers of `Const` to the input parameters `(d₀, η, τ, ε, r)`, the constants
`(A₀, D₀, c₀)` of the cited RIP statement at distortion `1/10`, and the absolute constant `C` of the
theorem. `Const.utilOK`: under `ConstOK`, the parameters for every `n ≥ 1` meet `UtilOK`.
-/

set_option autoImplicit false

open MvPolynomial SoS SoS.Solver PurePrivacy1694 PurePrivacy1694.SBMPartial
  PurePrivacy1694.SBMPartial.Grid PurePrivacy1694.SBMPartial.Cited SBM1694FiniteWalk
  PurePrivacy1694.SBM

namespace MaxCut

/-- The constant of the privacy budget, from the RIP constants. -/
def Cabs (Dr K₀ : ℕ) : ℝ := 6 * 10 ^ 9 + 2560 * (14416 * Dr + 4 * K₀ + 8)

/-- The conditions relating `Const` to the inputs. -/
structure ConstOK (c : Const) (ε η τ r d₀ A₀ D₀ c₀ : ℝ) : Prop where
  hη : 0 < η
  hη1 : η < 1 / 10
  hτ0 : 0 < τ
  hτ : τ ≤ η / 16
  hr : 2 ≤ r
  hd₀ : 0 < d₀
  hε : Cabs c.Dr c.K₀ * r / (η ^ 3 * d₀) ≤ ε
  he : ε / 2 ≤ c.e
  he1 : (c.e : ℝ) ≤ ε
  hηq : 0 < c.ηq
  hηqη : (c.ηq : ℝ) ≤ η
  hrN : r ≤ c.rN
  hs'lo : 900 * r / η ^ 2 ≤ c.s'
  hs'hi : (c.s' : ℝ) ≤ 900 * r / η ^ 2 + 1
  ht : 225 * r / η ^ 2 ≤ ((2 ^ c.t : ℕ) : ℝ)
  hw : 7200 / η ^ 2 ≤ c.w
  hlp : 180 * r / η ≤ c.lp
  hA₀ : 0 < A₀
  hD₀ : 0 < D₀
  hc₀ : 0 < c₀
  hDr : D₀ ≤ c.Dr
  hK₀ : Real.log (1000 * A₀) / c₀ ≤ c.K₀
  hβR0 : 0 < c.βR
  hβR : (c.e : ℝ) / 96 ≤ Real.log c.βR ∧ Real.log c.βR ≤ (c.e : ℝ) / 48
  hβS0 : 0 < c.βS
  hβS : (c.e : ℝ) / 48 ≤ Real.log c.βS ∧ Real.log c.βS ≤ (c.e : ℝ) / 24
  hRIP : ∀ n m r : ℕ, 1 ≤ n → 1 ≤ r → r ≤ n → D₀ * n * r ≤ m →
    1 - A₀ * Real.exp (-c₀ * m) ≤
      KSMain.eventProb (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → Fin n → Bool))
        {ξ | RankRIP r (1 / 10) ξ}

namespace ConstOK

variable {c : Const} {ε η τ r d₀ A₀ D₀ c₀ : ℝ} (h : ConstOK c ε η τ r d₀ A₀ D₀ c₀)
include h

theorem e_pos : 0 < c.e := by
  have hC : 0 < Cabs c.Dr c.K₀ := by unfold Cabs; positivity
  have : 0 < Cabs c.Dr c.K₀ * r / (η ^ 3 * d₀) := by
    have := h.hr; have := h.hη; have := h.hd₀; positivity
  have : (0 : ℝ) < c.e := by linarith [h.hε, h.he]
  exact_mod_cast this

/-- `C r ≤ ε η³ d₀`. -/
theorem key : Cabs c.Dr c.K₀ * r ≤ ε * (η ^ 3 * d₀) := by
  have := h.hε
  have hp : 0 < η ^ 3 * d₀ := by have := h.hη; have := h.hd₀; positivity
  rwa [div_le_iff₀ hp] at this

theorem η_le_one : η ≤ 1 := by linarith [h.hη1]

theorem one_le_rη : 1 ≤ r / η ^ 2 := by
  have := h.hη; have := h.hr
  rw [le_div_iff₀ (by positivity)]
  nlinarith [h.hη1]

theorem w_pos : 0 < c.w := by
  have : (0 : ℝ) < c.w := lt_of_lt_of_le (by have := h.hη; positivity) h.hw
  exact_mod_cast this

theorem s'_pos : 1 ≤ c.s' := by
  have : (0 : ℝ) < c.s' := lt_of_lt_of_le (by have := h.hη; have := h.hr; positivity) h.hs'lo
  exact_mod_cast this

theorem lp_pos : 1 ≤ c.lp := by
  have : (0 : ℝ) < c.lp := lt_of_lt_of_le (by have := h.hη; have := h.hr; positivity) h.hlp
  exact_mod_cast this

theorem rN_pos : 1 ≤ c.rN := by
  have : (1 : ℝ) ≤ c.rN := by linarith [h.hrN, h.hr]
  exact_mod_cast this

theorem Dr_pos : 1 ≤ c.Dr := by
  have : (0 : ℝ) < c.Dr := lt_of_lt_of_le h.hD₀ h.hDr
  exact_mod_cast this

end ConstOK

theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have := Real.log_two_lt_d9; linarith

theorem exp_pow_ge (k : ℕ) : (2.7182818283 : ℝ) ^ k ≤ Real.exp k := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le k

theorem log_1000_le : Real.log 1000 ≤ 7 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have := exp_pow_ge 7
  push_cast at this
  linarith [show (1000 : ℝ) ≤ 2.7182818283 ^ 7 by norm_num]

theorem log_16_add_log_1000_le : Real.log 16 + Real.log 1000 ≤ 10 := by
  rw [← Real.log_mul (by norm_num) (by norm_num), Real.log_le_iff_le_exp (by norm_num)]
  have := exp_pow_ge 10
  push_cast at this
  linarith [show (16 * 1000 : ℝ) ≤ 2.7182818283 ^ 10 by norm_num]

theorem exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have h1 := Real.exp_one_lt_d9
  have h0 := Real.exp_pos (1 / 2)
  nlinarith

namespace ConstOK

variable {c : Const} {ε η τ r d₀ A₀ D₀ c₀ : ℝ} (h : ConstOK c ε η τ r d₀ A₀ D₀ c₀)
include h

theorem k_le (n : ℕ) (hn : 0 < n) :
    (c.k n : ℝ) ≤ 4 * (n * (4 * c.Dr * c.s' + c.K₀)) := by
  have hX1 : 1 ≤ c.X n := by
    unfold Const.X
    have := h.Dr_pos; have := h.s'_pos
    have : 1 ≤ c.Dr * n * (4 * c.s') := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  have hk : c.k n ≤ 4 * c.X n := by
    unfold Const.k Const.s
    have h1 := Nat.sqrt_le' (c.X n)
    have h2 := Nat.sqrt_le_self (c.X n)
    nlinarith
  have hX : (c.X n : ℝ) ≤ n * (4 * c.Dr * c.s' + c.K₀) := by
    unfold Const.X; push_cast
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (0 : ℝ) ≤ c.K₀ := Nat.cast_nonneg _
    nlinarith
  have : (c.k n : ℝ) ≤ 4 * c.X n := by exact_mod_cast hk
  linarith

/-- The walk's loss. -/
theorem loss_ok (n : ℕ) (hn : 0 < n) :
    (c.par n).loss (Real.log 1000) ≤ η * (d₀ * n / 2) / 40 := by
  have hη := h.hη; have hd := h.hd₀; have hr := h.hr
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have heR : (0 : ℝ) < c.e := by exact_mod_cast h.e_pos
  have hεpos : 0 < ε := by linarith [h.he1]
  have hk := h.k_le n hn
  set Cl : ℝ := 14416 * c.Dr + 4 * c.K₀ + 8
  have hs' := h.hs'hi
  have hrη := h.one_le_rη
  -- `4k + 8 ≤ 4 n Cl r/η²`
  have hX : 4 * (n * (4 * (c.Dr : ℝ) * c.s' + c.K₀)) + 8 ≤ n * Cl * (r / η ^ 2) := by
    have hDr0 : (0 : ℝ) ≤ c.Dr := Nat.cast_nonneg _
    have hK0 : (0 : ℝ) ≤ c.K₀ := Nat.cast_nonneg _
    have h1 : (c.s' : ℝ) ≤ 901 * (r / η ^ 2) := by
      have : 900 * r / η ^ 2 = 900 * (r / η ^ 2) := by ring
      linarith
    have h2 : 16 * (c.Dr : ℝ) * c.s' ≤ 14416 * c.Dr * (r / η ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 16 * c.Dr by positivity)]
    have h3 : (4 * c.K₀ + 8 : ℝ) ≤ (4 * c.K₀ + 8) * (r / η ^ 2) := le_mul_of_one_le_right
      (by positivity) hrη
    have h4 : (8 : ℝ) ≤ 8 * n := by linarith
    simp only [Cl]
    nlinarith
  have hloss : (c.par n).loss (Real.log 1000) ≤ 32 * (n * Cl * (r / η ^ 2)) / ε := by
    unfold Par.loss
    have hlam : (((c.par n).lam : ℚ) : ℝ) = c.e / 8 := by
      show ((c.e / 8 : ℚ) : ℝ) = _; push_cast; ring
    rw [hlam]
    have h1 := log_two_le_one
    have h2 := log_1000_le
    have hk' : ((c.par n).k : ℝ) = c.k n := rfl
    rw [hk']
    have hk0 : (0 : ℝ) ≤ c.k n := Nat.cast_nonneg _
    have hnum : 2 * ((c.k n : ℝ) * Real.log 2 + Real.log 1000 + 1) ≤ 2 * (n * Cl * (r / η ^ 2)) := by
      have : (c.k n : ℝ) * Real.log 2 ≤ c.k n := by nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
      nlinarith
    calc 2 * ((c.k n : ℝ) * Real.log 2 + Real.log 1000 + 1) / (c.e / 8)
        ≤ 2 * (n * Cl * (r / η ^ 2)) / (c.e / 8) := by gcongr
      _ = 16 * (n * Cl * (r / η ^ 2)) / c.e := by field_simp; ring
      _ ≤ 16 * (n * Cl * (r / η ^ 2)) / (ε / 2) := by
          have hCl : (0 : ℝ) ≤ Cl := by simp only [Cl]; positivity
          have : (0 : ℝ) ≤ r / η ^ 2 := by positivity
          exact div_le_div_of_nonneg_left (by positivity) (by linarith) h.he
      _ = 32 * (n * Cl * (r / η ^ 2)) / ε := by field_simp; ring
  refine hloss.trans ?_
  have hkey := h.key
  have hC : 2560 * Cl ≤ Cabs c.Dr c.K₀ := by unfold Cabs; simp only [Cl]; linarith
  rw [div_le_iff₀ hεpos]
  have : 2560 * Cl * r ≤ ε * (η ^ 3 * d₀) := by nlinarith
  have e1 : 32 * (n * Cl * (r / η ^ 2)) * η ^ 2 = 32 * n * Cl * r := by field_simp
  have e2 : η * (d₀ * n / 2) / 40 * ε * η ^ 2 = n * (ε * (η ^ 3 * d₀)) / 80 := by ring
  have hη2 : 0 < η ^ 2 := by positivity
  rw [← mul_le_mul_iff_left₀ hη2, e1, e2]
  nlinarith

theorem rel_ok (n : ℕ) (hn : 0 < n) :
    Real.exp (n * ((c.aR n : ℚ) : ℝ)) *
        (n * (2 / Real.log c.βR) / (η ^ 2 * (d₀ * n / 2) / 7200)) ≤ 1 / 500 := by
  have hη := h.hη; have hd := h.hd₀; have hr := h.hr
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have heR : (0 : ℝ) < c.e := by exact_mod_cast h.e_pos
  have hεpos : 0 < ε := by linarith [h.he1]
  obtain ⟨-, -, -, hna⟩ := c.aR_facts h.e_pos hn
  have hnaR : (n : ℝ) * ((c.aR n : ℚ) : ℝ) ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 hna; push_cast at this; exact this
  have hexp : Real.exp (n * ((c.aR n : ℚ) : ℝ)) ≤ 2 :=
    (Real.exp_le_exp.2 hnaR).trans exp_half_le_two
  have hlog : ε / 192 ≤ Real.log c.βR := by linarith [h.hβR.1, h.he]
  have hlogpos : 0 < Real.log c.βR := lt_of_lt_of_le (by positivity) hlog
  have hfrac : n * (2 / Real.log c.βR) / (η ^ 2 * (d₀ * n / 2) / 7200) ≤
      5529600 / (ε * η ^ 2 * d₀) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 2 / Real.log c.βR ≤ 384 / ε := by
      rw [div_le_div_iff₀ hlogpos hεpos]; linarith
    have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ n * (ε * η ^ 2 * d₀) by positivity)
    have e : n * (ε * η ^ 2 * d₀) * (384 / ε) = 384 * n * η ^ 2 * d₀ := by field_simp
    rw [e] at this
    have e2 : n * (2 / Real.log c.βR) * (ε * η ^ 2 * d₀) =
        n * (ε * η ^ 2 * d₀) * (2 / Real.log c.βR) := by ring
    rw [e2]
    nlinarith
  have hbig : 5529600000 ≤ ε * η ^ 2 * d₀ := by
    have hkey := h.key
    have hC : 6 * 10 ^ 9 ≤ Cabs c.Dr c.K₀ := by
      unfold Cabs
      have : (0 : ℝ) ≤ 2560 * (14416 * c.Dr + 4 * c.K₀ + 8) := by positivity
      linarith
    have hη1 := h.hη1
    -- `ε η² d₀ ≥ C r/η ≥ 20 C`
    have h1 : Cabs c.Dr c.K₀ * r ≤ ε * η ^ 2 * d₀ * η := by nlinarith
    have h2 : 6 * 10 ^ 9 * 2 ≤ Cabs c.Dr c.K₀ * r := by nlinarith
    have h3 : ε * η ^ 2 * d₀ * η ≤ ε * η ^ 2 * d₀ * (1 / 10) := by
      have : 0 ≤ ε * η ^ 2 * d₀ := by positivity
      nlinarith
    linarith
  calc Real.exp (n * ((c.aR n : ℚ) : ℝ)) * (n * (2 / Real.log c.βR) / (η ^ 2 * (d₀ * n / 2) / 7200))
      ≤ 2 * (5529600 / (ε * η ^ 2 * d₀)) := by
        gcongr
    _ ≤ 1 / 500 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

theorem sel_ok (n : ℕ) (hn : 0 < n) :
    1 / Real.log c.βS * (Real.log ((15 + 1 : ℕ) : ℝ) + Real.log 1000) ≤ η * (d₀ * n / 2) / 4 := by
  have hη := h.hη; have hd := h.hd₀; have hr := h.hr
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hεpos : 0 < ε := by have : (0 : ℝ) < c.e := by exact_mod_cast h.e_pos
                           linarith [h.he1]
  have hlog : ε / 96 ≤ Real.log c.βS := by linarith [h.hβS.1, h.he]
  have hlogpos : 0 < Real.log c.βS := lt_of_lt_of_le (by positivity) hlog
  have hL : Real.log ((15 + 1 : ℕ) : ℝ) + Real.log 1000 ≤ 10 := by
    have := log_16_add_log_1000_le; norm_num at this ⊢; linarith
  have hbig : 7680 ≤ ε * η * d₀ := by
    have hkey := h.key
    have hC : 6 * 10 ^ 9 ≤ Cabs c.Dr c.K₀ := by
      unfold Cabs
      have : (0 : ℝ) ≤ 2560 * (14416 * c.Dr + 4 * c.K₀ + 8) := by positivity
      linarith
    have hη1 := h.hη1
    have h2 : 6 * 10 ^ 9 * 2 ≤ Cabs c.Dr c.K₀ * r := by nlinarith
    have h3 : ε * (η ^ 3 * d₀) ≤ ε * η * d₀ * (1 / 100) := by
      have h0 : 0 ≤ ε * η * d₀ := by positivity
      have hη2 : η ^ 2 ≤ 1 / 100 := by nlinarith
      have := mul_le_mul_of_nonneg_left hη2 h0
      have e : ε * (η ^ 3 * d₀) = ε * η * d₀ * η ^ 2 := by ring
      linarith
    linarith
  have hL0 : 0 ≤ Real.log ((15 + 1 : ℕ) : ℝ) + Real.log 1000 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ ((15 + 1 : ℕ) : ℝ) by norm_num)
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1000 by norm_num)
    linarith
  calc 1 / Real.log c.βS * (Real.log ((15 + 1 : ℕ) : ℝ) + Real.log 1000)
      ≤ 1 / (ε / 96) * 10 := by
        gcongr
    _ = 960 / ε := by field_simp; ring
    _ ≤ η * (d₀ * n / 2) / 4 := by
        rw [div_le_div_iff₀ hεpos (by norm_num)]
        have : ε * η * d₀ ≤ ε * η * d₀ * n := le_mul_of_one_le_right (by positivity) hnR
        nlinarith

theorem xi_ok (n : ℕ) (hn : 0 < n) : Real.sqrt r * (c.par n).ξ n ≤ η / 40 := by
  have hη := h.hη; have hr := h.hr
  obtain ⟨hι0, hιY, -, hι12⟩ := c.ι₂_le h.e_pos hn h.hηq (by
    have : (c.ηq : ℝ) ≤ 1 := h.hηqη.trans h.η_le_one
    exact_mod_cast this) h.rN_pos
  set ι : ℝ := ((c.ι₂ n : ℚ) : ℝ)
  have hιR : 0 < ι := Rat.cast_pos.2 hι0
  have hι12R : ι ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 hι12; simpa using this
  set Q₂ : ℝ := (n : ℝ) ^ 3 + ((c.R n : ℚ) : ℝ)
  have hQ₂0 : 0 ≤ Q₂ := by
    simp only [Q₂, Const.R]; push_cast; positivity
  have hδ := enclδ_le (n := n) c.D hι0.le hι12R hQ₂0
  set Kd : ℝ := ((c.Kδ n (c.Q₂ n) : ℚ) : ℝ)
  have hKd : 4 * Q₂ + 2 * c.D * 2 ^ n * (Q₂ + Q₂ * (1 + 3 * n) ^ (c.D / 2)) = Kd := by
    simp only [Kd, Q₂, Const.Kδ, Const.Q₂, Const.Bq]; push_cast; ring
  rw [hKd] at hδ
  have hKd0 : 0 ≤ Kd := by
    have := (c.Kδ_ge (Q := c.Q₂ n) (by
      unfold Const.Q₂ Const.R
      have : (1 : ℚ) ≤ n := by exact_mod_cast hn
      nlinarith [pow_le_pow_left₀ (show (0 : ℚ) ≤ 1 by norm_num) this 3]) n).2
    show (0 : ℝ) ≤ ((c.Kδ n (c.Q₂ n) : ℚ) : ℝ)
    exact_mod_cast this
  have hsR : ((c.s n : ℕ) : ℝ) = Real.sqrt ((c.par n).k) := by
    show _ = Real.sqrt (((c.s n ^ 2 : ℕ) : ℝ))
    push_cast; rw [Real.sqrt_sq (Nat.cast_nonneg _)]
  -- `ξ ≤ √ι (1 + s Kd)`
  have hξ : (c.par n).ξ n ≤ Real.sqrt ι * (1 + c.s n * Kd) := by
    unfold Par.ξ
    show Real.sqrt ι + Real.sqrt ((c.par n).k) * enclδ n c.D (c.ι₂ n) (c.ι₂ n)
        (2 * c.ι₂ n * c.D * 2 ^ n) ((n : ℝ) ^ 3 + ((c.R n : ℚ) : ℝ)) ≤ _
    rw [← hsR]
    have hι1 : ι ≤ Real.sqrt ι := by
      have hsq := Real.sq_sqrt hιR.le
      have : Real.sqrt ι ≤ 1 := by rw [Real.sqrt_le_one]; linarith
      nlinarith [Real.sqrt_nonneg ι]
    have : enclδ n c.D (c.ι₂ n) (c.ι₂ n) (2 * c.ι₂ n * c.D * 2 ^ n) Q₂ ≤ Real.sqrt ι * Kd :=
      hδ.trans (mul_le_mul_of_nonneg_right hι1 hKd0)
    have hs0 : (0 : ℝ) ≤ c.s n := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left this hs0]
  -- the square
  have hY : ι * (1600 * r * (1 + c.s n * Kd) ^ 2) ≤ η ^ 2 := by
    have h1 : ι ≤ ((c.ηq : ℚ) : ℝ) ^ 2 / (1600 * c.rN * (1 + c.s n * Kd) ^ 2) := by
      have := (Rat.cast_le (K := ℝ)).2 hιY
      simpa [Kd] using this
    have hpos : 0 < 1600 * (c.rN : ℝ) * (1 + c.s n * Kd) ^ 2 := by
      have : (1 : ℝ) ≤ c.rN := by exact_mod_cast h.rN_pos
      positivity
    rw [le_div_iff₀ hpos] at h1
    have hηq := h.hηqη
    have hηq0 : (0 : ℝ) ≤ c.ηq := by exact_mod_cast h.hηq.le
    have hrN := h.hrN
    have : ι * (1600 * r * (1 + c.s n * Kd) ^ 2) ≤ ι * (1600 * c.rN * (1 + c.s n * Kd) ^ 2) := by
      gcongr
    nlinarith
  refine (mul_le_mul_of_nonneg_left hξ (Real.sqrt_nonneg r)).trans ?_
  refine le_of_sq_le_sq' (by positivity) ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hιR.le]
  nlinarith

theorem rip_ok (n : ℕ) (hn : 0 < n) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin (c.par n).k → Fin n → Fin n → Bool)).toOuterMeasure
      {ξ | RankRIP (min (4 * c.s') n) (1 / 10) ξ}ᶜ ≤ ENNReal.ofReal (1 / 1000) := by
  have hs' := h.s'_pos
  have hrr1 : 1 ≤ min (4 * c.s') n := le_min (by omega) hn
  have hX : c.X n < c.k n := by
    unfold Const.k Const.s
    exact Nat.lt_succ_sqrt' (c.X n) |>.trans_le (by rw [Nat.succ_eq_add_one])
  have hDm : D₀ * n * (min (4 * c.s') n : ℕ) ≤ ((c.par n).k : ℕ) := by
    have h1 : (min (4 * c.s') n : ℝ) ≤ 4 * c.s' := by exact_mod_cast min_le_left _ _
    have h2 : (c.Dr : ℝ) * n * (4 * c.s') ≤ c.X n := by unfold Const.X; push_cast; linarith [(Nat.cast_nonneg c.K₀ : (0 : ℝ) ≤ c.K₀)]
    have h3 : (c.X n : ℝ) ≤ c.k n := by exact_mod_cast hX.le
    have hD := h.hDr
    have hD0 := h.hD₀
    have : D₀ * n * (min (4 * c.s') n : ℕ) ≤ c.Dr * n * (4 * c.s') := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hm0 : (0 : ℝ) ≤ (min (4 * c.s') n : ℕ) := Nat.cast_nonneg _
      calc D₀ * n * (min (4 * c.s') n : ℕ) ≤ c.Dr * n * (min (4 * c.s') n : ℕ) := by gcongr
        _ ≤ c.Dr * n * (4 * c.s') := by push_cast at h1 ⊢; gcongr
    show _ ≤ ((c.k n : ℕ) : ℝ)
    linarith
  have hcite := h.hRIP n ((c.par n).k) (min (4 * c.s') n) hn hrr1 (min_le_right _ _) hDm
  refine eventProb_compl_le _ _ (hcite.trans' ?_)
  -- `A e^{-c k} ≤ 1/1000`
  have hk : (c.K₀ : ℝ) ≤ (c.par n).k := by
    have : c.K₀ ≤ c.X n := by unfold Const.X; omega
    exact_mod_cast this.trans hX.le
  have hc := h.hc₀
  have hA := h.hA₀
  have hlog : Real.log (1000 * A₀) ≤ c₀ * (c.par n).k := by
    have := h.hK₀
    rw [div_le_iff₀ hc] at this
    nlinarith
  have : A₀ * Real.exp (-c₀ * (c.par n).k) ≤ 1 / 1000 := by
    have h1 : Real.exp (-c₀ * (c.par n).k) ≤ Real.exp (-Real.log (1000 * A₀)) :=
      Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_neg, Real.exp_log (by positivity)] at h1
    calc A₀ * Real.exp (-c₀ * (c.par n).k) ≤ A₀ * (1000 * A₀)⁻¹ := by gcongr
      _ = 1 / 1000 := by field_simp
  linarith

theorem le_sqrt_of_sq {a x : ℝ} (ha : 0 ≤ a) (h : a ^ 2 ≤ x) : a ≤ Real.sqrt x := by
  rw [show a = Real.sqrt (a ^ 2) by rw [Real.sqrt_sq ha]]
  exact Real.sqrt_le_sqrt h

/-- **The parameters meet the utility conditions.** -/
theorem utilOK (n : ℕ) (hn : 0 < n) :
    UtilOK (c.par n) n (c.aR n) c.aS η τ r (d₀ * n / 2) (η ^ 2 * (d₀ * n / 2) / 7200) c.s'
      (min (4 * c.s') n) := by
  have hη := h.hη; have hr := h.hr; have hd := h.hd₀
  have heR : (0 : ℝ) < c.e := by exact_mod_cast h.e_pos
  have hβRlog : 0 < Real.log c.βR := lt_of_lt_of_le (by positivity) h.hβR.1
  have hβSlog : 0 < Real.log c.βS := lt_of_lt_of_le (by positivity) h.hβS.1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hrpos : (0 : ℝ) < r := by linarith
  refine ⟨c.privOK h.e_pos hn h.w_pos h.hβR0 hβRlog h.hβS0 hβSlog,
    c.decOK h.e_pos hn h.hηq (by
      have : (c.ηq : ℝ) ≤ 1 := h.hηqη.trans h.η_le_one
      exact_mod_cast this) h.rN_pos,
    hη, h.η_le_one, h.hτ0.le, h.hτ, hrpos, ?_, rfl, ?_, h.s'_pos, ?_, le_rfl,
    h.rip_ok n hn, h.loss_ok n hn, ?_, h.xi_ok n hn, ?_, ?_, by positivity, le_rfl, ?_,
    Const.one_lt_of_log_pos h.hβR0 hβRlog, h.rel_ok n hn, rfl, Const.one_lt_of_log_pos h.hβS0 hβSlog,
    h.sel_ok n hn, by positivity⟩
  · show (n : ℝ) ^ 3 ≤ (((n : ℚ) ^ 3 : ℚ) : ℝ); push_cast; rfl
  · show (0 : ℚ) < (c.lp : ℚ); exact_mod_cast h.lp_pos
  · -- `30 √r / η ≤ √s'`
    refine h.le_sqrt_of_sq (a := 30 * Real.sqrt r / η)
      (div_nonneg (mul_nonneg (show (0 : ℝ) ≤ 30 by norm_num) (Real.sqrt_nonneg r)) hη.le) ?_
    rw [div_pow, mul_pow, Real.sq_sqrt hrpos.le]
    have := h.hs'lo
    linarith [show 900 * r / η ^ 2 = 30 ^ 2 * r / η ^ 2 by norm_num]
  · -- `180 r/η ≤ lp²`
    show 180 * r / η ≤ (((c.lp : ℕ) : ℚ) : ℝ) ^ 2
    push_cast
    have h1 := h.hlp
    have h2 : (1 : ℝ) ≤ c.lp := by exact_mod_cast h.lp_pos
    nlinarith
  · -- `15 √r / η ≤ √ℓ`
    refine h.le_sqrt_of_sq (a := 15 * Real.sqrt r / η)
      (div_nonneg (mul_nonneg (show (0 : ℝ) ≤ 15 by norm_num) (Real.sqrt_nonneg r)) hη.le) ?_
    rw [div_pow, mul_pow, Real.sq_sqrt hrpos.le]
    have := h.ht
    show 15 ^ 2 * r / η ^ 2 ≤ ((2 ^ c.t : ℕ) : ℝ)
    linarith [show 225 * r / η ^ 2 = 15 ^ 2 * r / η ^ 2 by norm_num]
  · -- the rounding bits
    show (2 + ((2 ^ c.t : ℕ) : ℝ) * (4 + n * n)) * (2 ^ c.qr n : ℝ)⁻¹ ≤ η / 40
    have hx : 0 < 40 * (2 + 2 ^ c.t * (4 + (n : ℚ) * n)) / c.ηq := by
      have := h.hηq; positivity
    have h1 := inv_two_pow_clogQ_le hx
    have hηq : (0 : ℝ) < c.ηq := by exact_mod_cast h.hηq
    have hA : (0 : ℝ) < 2 + ((2 ^ c.t : ℕ) : ℝ) * (4 + n * n) := by positivity
    calc (2 + ((2 ^ c.t : ℕ) : ℝ) * (4 + n * n)) * (2 ^ c.qr n : ℝ)⁻¹
        ≤ (2 + ((2 ^ c.t : ℕ) : ℝ) * (4 + n * n)) *
          (1 / ((40 * (2 + 2 ^ c.t * (4 + (n : ℚ) * n)) / c.ηq : ℚ) : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 hA.le
      _ = (c.ηq : ℝ) / 40 := by push_cast; field_simp
      _ ≤ η / 40 := by linarith [h.hηqη]
  · -- the weights
    show (1 : ℝ) / c.w ≤ η ^ 2 / 7200
    have hw := h.hw
    have hwpos : (0 : ℝ) < c.w := by exact_mod_cast h.w_pos
    rw [div_le_div_iff₀ hwpos (by norm_num)]
    rw [div_le_iff₀ (by positivity)] at hw
    linarith

end ConstOK

end MaxCut
