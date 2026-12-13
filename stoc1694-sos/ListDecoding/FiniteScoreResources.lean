module

public import ListDecoding.ScoreResourceBounds
public import ListDecoding.FiniteParameterBounds

/-! Public padding for the actual score stage on the valid precise input family. -/

@[expose] public section

namespace ListDecoding

open Turing.MultiTapeTM

/-- A.73 alone supplies the magnitude used for the unary count precision. -/
theorem precise_inverse_epsilon_le {p : Parameters} {n d T : ℕ} {C_RIP c_RIP C : ℝ}
    (hv : p.Valid n d 1) (hs : PreciseSamples C_RIP c_RIP C p n d T) :
    1 / p.ε ≤ (n : ℚ) := by
  obtain ⟨_, _, _, _, ha, ha₁, he, he₁, hb, hb₁, hR, _⟩ := hv
  have haR : (0 : ℝ) < p.α := by exact_mod_cast ha
  have haR₁ : (p.α : ℝ) ≤ 1 := by exact_mod_cast ha₁
  have heR : (0 : ℝ) < p.ε := by exact_mod_cast he
  have heR₁ : (p.ε : ℝ) ≤ 1 := by exact_mod_cast he₁
  have hbR : (0 : ℝ) < p.β := by exact_mod_cast hb
  have hbR₁ : (p.β : ℝ) ≤ 1 / 2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hb₁
    norm_num at h ⊢
    exact h
  have hRR : (1 : ℝ) ≤ p.R := by exact_mod_cast hR
  let η := sketchTolerance p
  have hη : 0 < η := by dsimp [η, sketchTolerance]; positivity
  have hRo : 1 ≤ (2 * (p.R : ℝ) ^ 2 + η) / η :=
    (le_div_iff₀ hη).2 (by linarith only [sq_nonneg (p.R : ℝ)])
  have hBeta : (1 : ℝ) ≤ 12 / (p.β : ℝ) :=
    (le_div_iff₀ hbR).2 (by linarith)
  have hA : (p.α : ℝ) ^ 2 ≤ 1 := by nlinarith only [mul_le_mul_of_nonneg_left haR₁ haR.le, haR₁]
  have hDen : 0 < (p.ε : ℝ) * (p.α : ℝ) ^ 2 := by positivity
  have hDen₁ : (p.ε : ℝ) * (p.α : ℝ) ^ 2 ≤ 1 :=
    (mul_le_of_le_one_right heR.le hA).trans heR₁
  have hArg : (2 : ℝ) ≤ 32768 / ((p.ε : ℝ) * (p.α : ℝ) ^ 2) := by
    apply (le_div_iff₀ hDen).2
    linarith only [hDen₁]
  have hLog : (1 / 2 : ℝ) ≤ Real.log (32768 / ((p.ε : ℝ) * (p.α : ℝ) ^ 2)) :=
    (by linarith only [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) hArg)
  have hS := hs.1
  change 32768 / ((p.ε : ℝ) * (p.α : ℝ) ^ 3) *
    (sketchDimension C_RIP c_RIP p d * Real.log ((2 * (p.R : ℝ) ^ 2 + η) / η) +
      Real.log (12 / (p.β : ℝ)) + Real.log (32768 / ((p.ε : ℝ) * (p.α : ℝ) ^ 2))) ≤ n at hS
  have hInv : (1 : ℝ) / (p.ε : ℝ) ≤ n := calc
    _ ≤ 32768 / ((p.ε : ℝ) * (p.α : ℝ) ^ 3) * (1 / 2) := by
      have hAlpha : (p.α : ℝ) ^ 3 ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ haR.le haR₁ 3
      rw [div_mul_eq_mul_div]
      apply (div_le_div_iff₀ heR (by positivity)).2
      nlinarith only [mul_le_mul_of_nonneg_left hAlpha heR.le, heR.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_trans hLog (le_add_of_nonneg_left (add_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hRo)) (Real.log_nonneg hBeta)))) (by positivity)
    _ ≤ _ := hS
  exact_mod_cast hInv

/-- Integrality and positivity of the precise sample mass bound the inverse fraction by n. -/
theorem valid_inv_alpha_le {p : Parameters} {n d : ℕ} (hv : p.Valid n d 1) : p.α⁻¹ ≤ (n : ℚ) := by
  obtain ⟨hn, _, _, _, ha, _, _, _, _, _, _, hh⟩ := hv
  have hαR : (0 : ℝ) < p.α := by exact_mod_cast ha
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hMassPos : 0 < (inlierCount p.α n : ℝ) := hh ▸ mul_pos hαR hnR
  have hNat : 0 < inlierCount p.α n := by exact_mod_cast hMassPos
  have hh₁ : (1 : ℝ) ≤ inlierCount p.α n := by exact_mod_cast hNat
  rw [hh] at hh₁
  have h : (p.α : ℝ)⁻¹ ≤ (n : ℝ) := by
    rw [← one_div]
    exact (div_le_iff₀ hαR).2 (by simpa only [mul_comm] using hh₁)
  exact_mod_cast h

private theorem ceilPowerRoot_le_of_le_pow {x : ℚ} {power m : ℕ} (hx : 0 < x)
    (hp : 0 < power) (hm : x ≤ (m : ℚ) ^ power) : ceilPowerRoot power x ≤ m := by
  exact le_of_not_gt (fun h => (not_lt_of_ge hm) ((ceilPowerRoot_spec hp hx).2 m h))

private theorem finiteRecoveryRank_le {p : Parameters} {n d : ℕ} (hv : p.Valid n d 1) :
    finiteRecoveryRank p ≤ 784 * n ^ 4 := by
  let coeff : ℚ := if p.model = .additive then 324 else 784
  have hα := valid_inv_alpha_le hv
  obtain ⟨hn, _, ht, _, ha, _, _, _, _, _, _, _⟩ := hv
  have hC₀ : 0 < coeff := by dsimp [coeff]; split <;> norm_num
  have hC₁ : coeff ≤ 784 := by dsimp [coeff]; split <;> norm_num
  change ceilPowerRoot p.t (coeff ^ p.t / p.α ^ (4 * p.t - 4)) ≤ 784 * n ^ 4
  apply ceilPowerRoot_le_of_le_pow (by positivity) (by omega)
  push_cast
  have hn₁ : (1 : ℚ) ≤ n := by exact_mod_cast hn
  calc
    _ = coeff ^ p.t * p.α⁻¹ ^ (4 * p.t - 4) := by rw [div_eq_mul_inv, inv_pow]
    _ ≤ (784 : ℚ) ^ p.t * (n : ℚ) ^ (4 * p.t - 4) :=
      mul_le_mul (pow_le_pow_left₀ hC₀.le hC₁ _) (pow_le_pow_left₀ (by positivity) hα _) (by positivity) (by positivity)
    _ ≤ (784 : ℚ) ^ p.t * (n : ℚ) ^ (4 * p.t) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn₁ (Nat.sub_le _ _)) (by positivity)
    _ = _ := by rw [mul_pow, pow_mul]

theorem finiteSketchSide_upper (c : FiniteConstants) {p : Parameters} {n d : ℕ}
    (hv : p.Valid n d 1) (hc : 0 < c.C_RIP) (hc' : 0 < c.c_RIP) :
    finiteSketchSide c.C_RIP c.c_RIP p d ≤
      ⌈4 * c.C_RIP⌉₊ * d * (784 * n ^ 4) + ⌈1 / c.c_RIP⌉₊ * (16 * ⌈1 / p.β⌉₊) + 1 := by
  have hrank := finiteRecoveryRank_le hv
  obtain ⟨_, hd, ht, _, ha, _, _, _, hb, _, _, _⟩ := hv
  let v := 4 * c.C_RIP * (d : ℚ) * (finiteRecoveryRank p : ℚ) +
    (MaxCut.clogQ (16 / p.β) : ℚ) / c.c_RIP
  have hr : 0 < finiteRecoveryRank p := by
    unfold finiteRecoveryRank
    let C : ℚ := if p.model = .additive then 324 else 784
    have hC : 0 < C := by dsimp [C]; split <;> norm_num
    have hx : 0 < C ^ p.t / p.α ^ (4 * p.t - 4) := by positivity
    have hpow := (ceilPowerRoot_spec (by omega : 0 < p.t) hx).1
    by_contra! hz
    change ceilPowerRoot p.t (C ^ p.t / p.α ^ (4 * p.t - 4)) ≤ 0 at hz
    have h0 : ceilPowerRoot p.t (C ^ p.t / p.α ^ (4 * p.t - 4)) = 0 := by omega
    rw [h0, Nat.cast_zero, zero_pow (by omega)] at hpow
    linarith
  have hv₀ : 0 < v := by
    dsimp [v]
    positivity
  let m := ⌈4 * c.C_RIP⌉₊ * d * (784 * n ^ 4) + ⌈1 / c.c_RIP⌉₊ * (16 * ⌈1 / p.β⌉₊) + 1
  have hm : (1 : ℚ) ≤ m := by exact_mod_cast (show 1 ≤ m by dsimp [m]; omega)
  have hLog : MaxCut.clogQ (16 / p.β) ≤ 16 * ⌈1 / p.β⌉₊ := by
    unfold MaxCut.clogQ
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2
    apply Nat.ceil_le.2
    calc
      _ ≤ ((16 * ⌈1 / p.β⌉₊ : ℕ) : ℚ) := by
        push_cast
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)
      _ ≤ _ := by exact_mod_cast Nat.lt_two_pow_self.le
  change ceilPowerRoot 2 v ≤ m
  apply ceilPowerRoot_le_of_le_pow hv₀ (by decide)
  have hup : v ≤ m := by
    dsimp [v, m]
    push_cast
    apply le_trans (add_le_add ?_ ?_) (le_add_of_nonneg_right (by norm_num))
    · apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg d)
      · exact_mod_cast hrank
      · positivity
      · positivity
    · rw [div_eq_mul_one_div, mul_comm (MaxCut.clogQ (16 / p.β) : ℚ)]
      exact mul_le_mul (Nat.le_ceil _) (by exact_mod_cast hLog) (by positivity) (by positivity)
  exact hup.trans (le_self_pow₀ hm (by decide : 2 ≠ 0))

theorem finiteToleranceBits_le {p : Parameters} {n d ell : ℕ} (hv : p.Valid n d 1)
    (hRbits : scoreRatBits p.R ≤ ell) :
    scoreRatBits (finiteSketchTolerance p) ≤
      2 * (6 + (6 * n + 2 * ell) * scoreRatBits 2) := by
  have hα := valid_inv_alpha_le hv
  obtain ⟨hn, _, ht, _, ha, ha₁, _, _, _, _, hR, _⟩ := hv
  let η := finiteSketchTolerance p
  obtain ⟨z, hz⟩ : ∃ z : ℤ, η = (2 : ℚ) ^ z := ⟨_, rfl⟩
  have hη := finiteSketchTolerance_bounds (p := p) (by exact_mod_cast ha) (by exact_mod_cast ha₁) ht (by exact_mod_cast hR)
  have hη₀ : p.α / 6 ≤ η := by exact_mod_cast hη.1
  have hη₁ : η ≤ p.R ^ 2 := by exact_mod_cast hη.2.2.1
  have hSmall : (2 : ℚ) ^ (-((6 * n : ℕ) : ℤ)) ≤ η := by
    rw [zpow_neg, zpow_natCast]
    have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
    have hle : (6 * (n : ℚ)) ≤ (2 : ℚ) ^ (6 * n) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := 6 * n)).le
    refine (inv_anti₀ (by positivity) hle).trans ?_
    refine LE.le.trans ?_ hη₀
    rw [mul_inv, div_eq_mul_inv, mul_comm (6 : ℚ)⁻¹]
    exact mul_le_mul_of_nonneg_right (by
      simpa only [inv_inv] using inv_anti₀ (by positivity : 0 < p.α⁻¹) hα) (by norm_num)
  have hLarge : η ≤ (2 : ℚ) ^ ((2 * ell : ℕ) : ℤ) := by
    rw [zpow_natCast, Nat.mul_comm 2 ell, pow_mul]
    exact hη₁.trans (pow_le_pow_left₀ (zero_le_one.trans hR)
      ((MaxCut.le_two_pow_clogQ p.R).trans (pow_le_pow_right₀ (by norm_num)
        ((scoreClogQ_le_ratBits p.R).trans hRbits))) 2)
  have hzl := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).mp (hSmall.trans_eq hz)
  have hzu := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).mp (hz.symm.trans_le hLarge)
  have habs : z.natAbs ≤ 6 * n + 2 * ell := by
    cases z with
    | ofNat k =>
      change (k : ℤ) ≤ ((2 * ell : ℕ) : ℤ) at hzu
      have h : k ≤ 2 * ell := by exact_mod_cast hzu
      change k ≤ _
      omega
    | negSucc k =>
      change -((6 * n : ℕ) : ℤ) ≤ -((k + 1 : ℕ) : ℤ) at hzl
      have h : k + 1 ≤ 6 * n := by exact_mod_cast neg_le_neg_iff.mp hzl
      change k + 1 ≤ _
      omega
  change scoreRatBits η ≤ _
  rw [hz]
  exact (scoreRatBits_dyadic_le z).trans (Nat.mul_le_mul_left 2
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ habs) _))

/-- Well-formed public input and its canonical encoded data. -/
structure ValidScoreInput (c : FiniteConstants) where
  p : Parameters
  n : ℕ
  d : ℕ
  blocks : ℕ
  data : QData n d
  valid : p.Valid n d 1

namespace ValidScoreInput

variable {c : FiniteConstants}

def bits (a : ValidScoreInput c) : ℕ := (encInput (mkInput a.p a.blocks a.data)).length

def scale (a : ValidScoreInput c) : ℕ :=
  (a.n + a.d ^ a.p.t + 1) * (a.bits + 1) * (⌈1 / a.p.β⌉₊ + 1)

def config (a : ValidScoreInput c) : FiniteStageParameters :=
  chooseFiniteParameters c a.p a.n a.d a.blocks a.bits

theorem scalarBits (a : ValidScoreInput c) :
    scoreRatBits a.p.ε ≤ a.bits ∧ scoreRatBits a.p.R ≤ a.bits := by
  let input := encPair encNat (encPair encBool (encPair encNat (encPair encNat (encPair encRat
    (encPair encRat (encPair encRat (encPair encRat (encList (encList encRat)))))))))
  have h : a.bits = (input
    (a.d, decide (a.p.model = .strong), a.p.t, a.blocks, a.p.α, a.p.ε, a.p.β, a.p.R,
      List.ofFn fun i => List.ofFn (a.data i))).length := rfl
  rw [h]
  simp only [input, length_encPair, scoreRatBits]
  omega

theorem scale_pos (a : ValidScoreInput c) : 0 < a.scale := by unfold scale; positivity

private theorem size_core_le (a : ValidScoreInput c) : a.n + a.d ^ a.p.t + 1 ≤ a.scale := by
  unfold scale
  exact (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))

private theorem size_bits_le (a : ValidScoreInput c) : a.bits + 1 ≤ a.scale := by
  unfold scale
  exact (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))

private theorem size_beta_le (a : ValidScoreInput c) : ⌈1 / a.p.β⌉₊ + 1 ≤ a.scale := by
  unfold scale
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))

theorem n_le_scale (a : ValidScoreInput c) : a.n ≤ a.scale :=
  (by omega : a.n ≤ a.n + a.d ^ a.p.t + 1).trans (size_core_le a)

theorem d_le_scale (a : ValidScoreInput c) : a.d ≤ a.scale := by
  have ht : a.p.t ≠ 0 := by have := a.valid.2.2.1; omega
  have hd : 1 ≤ a.d := a.valid.2.1
  exact (le_self_pow₀ hd ht).trans ((by omega : a.d ^ a.p.t ≤ a.n + a.d ^ a.p.t + 1).trans (size_core_le a))

theorem config_scoreValid (a : ValidScoreInput c) (hc : 0 < c.C_RIP) (hc' : 0 < c.c_RIP) :
    let s := a.config.score
    0 < s.dimension ∧ 0 < s.epsilon ∧ s.epsilon ≤ 1 ∧ 1 ≤ s.radius ∧ 0 < s.tolerance := by
  intro s
  obtain ⟨_, hd, ht, _, ha, ha₁, hε, hε₁, _, hb₁, hR, _⟩ := a.valid
  have hz := finiteSketchTolerance_bounds (p := a.p) (by exact_mod_cast ha) (by exact_mod_cast ha₁) ht (by exact_mod_cast hR)
  have hη : 0 < finiteSketchTolerance a.p := by
    have hh : (0 : ℝ) < a.p.α := by exact_mod_cast ha
    exact_mod_cast (div_pos hh (by norm_num : (0 : ℝ) < 6)).trans_le hz.1
  have hLog : 0 ≤ (MaxCut.clogQ (16 / a.p.β) : ℚ) := Nat.cast_nonneg _
  have hLogPos : 0 < MaxCut.clogQ (16 / a.p.β) := by
    by_contra! h
    have h0 : MaxCut.clogQ (16 / a.p.β) = 0 := by omega
    have hle := MaxCut.le_two_pow_clogQ (16 / a.p.β)
    rw [h0, pow_zero] at hle
    have h := (div_le_iff₀ a.valid.2.2.2.2.2.2.2.2.1).mp hle
    linarith
  let v := 4 * c.C_RIP * (a.d : ℚ) * (finiteRecoveryRank a.p : ℚ) +
    (MaxCut.clogQ (16 / a.p.β) : ℚ) / c.c_RIP
  have hv : 0 < v := by
    exact add_pos_of_nonneg_of_pos (by positivity)
      (div_pos (Nat.cast_pos.mpr hLogPos) hc')
  have hSide : 0 < finiteSketchSide c.C_RIP c.c_RIP a.p a.d := by
    change 0 < ceilPowerRoot 2 v
    have hh := (ceilPowerRoot_spec (by decide : 0 < 2) hv).1
    by_contra! h
    rw [show ceilPowerRoot 2 v = 0 by omega] at hh
    norm_num at hh
    linarith
  change 0 < (finiteSketchSide c.C_RIP c.c_RIP a.p a.d) ^ 2 ∧ 0 < a.p.ε / 2 ∧ a.p.ε / 2 ≤ 1 ∧
    1 ≤ 2 * a.p.R ^ 2 + finiteSketchTolerance a.p ∧ 0 < finiteSketchTolerance a.p
  exact ⟨by positivity, by positivity, by linarith, by nlinarith [sq_nonneg (a.p.R - 1)], hη⟩

end ValidScoreInput

/-- The precise public input family, additionally satisfying A.80's sample conditions. -/
structure PreciseScoreInput (c : FiniteConstants) (C : ℝ) extends ValidScoreInput c where
  samples : PreciseSamples c.C_RIP c.c_RIP C p n d blocks

namespace PreciseScoreInput

variable {c : FiniteConstants} {C : ℝ}

abbrev bits (x : PreciseScoreInput c C) := x.toValidScoreInput.bits
abbrev scale (x : PreciseScoreInput c C) := x.toValidScoreInput.scale
abbrev config (x : PreciseScoreInput c C) := x.toValidScoreInput.config

end PreciseScoreInput

/-- The complete score-only resources, excluding the configurable padding itself. -/
def scorePublicBudget (c : FiniteStageParameters) : ℕ :=
  c.score.levels * c.offsetWidth + c.countCalls * c.countWidth + c.sampleWidth +
    scoreSufficientDrawWidth c.score

private theorem validScoreResources_polyBound (c : FiniteConstants)
    (hc : 0 < c.C_RIP) (hc' : 0 < c.c_RIP) :
    PolyBounded (fun a : ValidScoreInput c => a.scale)
      (fun a => scoreSufficientDrawWidth a.config.score) ∧
    (∀ {A : Type} (get : A → ValidScoreInput c) {size : A → ℕ},
      PolyBounded size (fun a => (get a).scale) →
      PolyBounded size (fun a => ⌈1 / ((get a).config.score.zeta / 2)⌉₊) →
      PolyBounded size (fun a =>
        (get a).config.score.dimension * (get a).d ^ 2 + scorePublicBudget (get a).config)) := by
  let A := ValidScoreInput c
  let size (a : A) := a.scale
  let p (a : A) := a.config.score
  have hn : PolyBounded size (fun a => a.n) := PolyBounded.self.mono fun a => a.n_le_scale
  have hd : PolyBounded size (fun a => a.d) := PolyBounded.self.mono fun a => a.d_le_scale
  have hBits : PolyBounded size (fun a => a.bits) := PolyBounded.self.mono fun a =>
    (Nat.le_succ _).trans (ValidScoreInput.size_bits_le a)
  have hβ : PolyBounded size (fun a => ⌈1 / a.p.β⌉₊) := PolyBounded.self.mono fun a =>
    (Nat.le_succ _).trans (ValidScoreInput.size_beta_le a)
  have hSide : PolyBounded size (fun a => a.config.signsSide) := by
    apply ((((PolyBounded.const ⌈4 * c.C_RIP⌉₊).mul hd).mul ((PolyBounded.const 784).mul (hn.pow 4))).add
      ((PolyBounded.const ⌈1 / c.c_RIP⌉₊).mul ((PolyBounded.const 16).mul hβ)) |>.add (PolyBounded.const 1)).mono
    intro a
    exact finiteSketchSide_upper c a.valid hc hc'
  have hDim : PolyBounded size (fun a => (p a).dimension) := hSide.pow 2
  have hLevels : PolyBounded size (fun a => (p a).levels) := hn.mono fun a => by
    have ha : (a.p.α : ℝ) ≤ 1 := by exact_mod_cast a.valid.2.2.2.2.2.1
    have hm := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg a.n)
    have hEq := a.valid.2.2.2.2.2.2.2.2.2.2.2
    change inlierCount a.p.α a.n ≤ a.n
    exact_mod_cast hEq.trans_le (hm.trans_eq (one_mul _))
  have hInputε : PolyBounded size (fun a => scoreRatBits a.p.ε) := hBits.mono fun a => a.scalarBits.1
  have hInputR : PolyBounded size (fun a => scoreRatBits a.p.R) := hBits.mono fun a => a.scalarBits.2
  have hε : PolyBounded size (fun a => scoreRatBits (p a).epsilon) :=
    (hInputε.add (PolyBounded.const (2 * scoreRatBits 2))).mono fun _ => length_encRat_div_le _ _
  have hη : PolyBounded size (fun a => scoreRatBits (p a).tolerance) := by
    apply ((PolyBounded.const 2).mul ((PolyBounded.const 6).add
      (((PolyBounded.const 6).mul hn).add ((PolyBounded.const 2).mul hBits) |>.mul
        (PolyBounded.const (scoreRatBits 2))))).mono
    intro a
    exact finiteToleranceBits_le a.valid a.scalarBits.2
  have hρ : PolyBounded size (fun a => scoreRatBits (p a).radius) := by
    apply ((PolyBounded.const 3).mul
      (((PolyBounded.const (scoreRatBits 2 + 6)).add ((PolyBounded.const 2).mul hInputR)).add hη)).mono
    intro a
    let R := a.p.R
    let η := (p a).tolerance
    have h₁ := length_encRat_mul_le 2 (R ^ 2)
    have h₂ := scoreRatBits_pow_le R 2
    have h₃ := length_encRat_add_le (2 * R ^ 2) η
    change scoreRatBits (2 * R ^ 2 + η) ≤ 3 * (scoreRatBits 2 + 6 + 2 * scoreRatBits R + scoreRatBits η)
    change scoreRatBits (2 * R ^ 2) ≤ scoreRatBits 2 + scoreRatBits (R ^ 2) at h₁
    change scoreRatBits (2 * R ^ 2 + η) ≤ 3 * (scoreRatBits (2 * R ^ 2) + scoreRatBits η) at h₃
    omega
  have hvalid (a : A) := a.config_scoreValid hc hc'
  refine ⟨(scorePublicResourceBounds size p
    c.samplerConstant c.samplerExponent c.counterConstant c.counterExponent
    hDim hLevels hε hρ hη hvalid).1, ?_⟩
  intro B get bsize hget hInv
  have hResource := scorePublicResources_polyBound bsize (p ∘ get)
    c.samplerConstant c.samplerExponent c.counterConstant c.counterExponent
    (hDim.comp hget) (hLevels.comp hget) (hε.comp hget) (hρ.comp hget) (hη.comp hget)
    hInv (fun a => hvalid (get a))
  exact ((hDim.comp hget).mul (hd.comp hget |>.pow 2)).add hResource

theorem finiteScorePublicBudget_polyBound (c : FiniteConstants) (C : ℝ)
    (hc : 0 < c.C_RIP) (hc' : 0 < c.c_RIP) :
    PolyBounded (fun a : PreciseScoreInput c C => a.scale)
      (fun a => a.config.score.dimension * a.d ^ 2 + scorePublicBudget a.config) := by
  let A := PreciseScoreInput c C
  let size (a : A) := a.scale
  let p (a : A) := a.config.score
  have hn : PolyBounded size (fun a => a.n) :=
    PolyBounded.self.mono fun a => a.toValidScoreInput.n_le_scale
  have hInv : PolyBounded size (fun a => ⌈1 / ((p a).zeta / 2)⌉₊) := by
    apply ((PolyBounded.const (size := size) 128).mul hn).mono
    intro a
    have hh := precise_inverse_epsilon_le a.valid a.samples
    apply Nat.ceil_le.2
    change 1 / (a.p.ε / 2 / 32 / 2) ≤ ((128 * a.n : ℕ) : ℚ)
    have hp : 0 < a.p.ε := a.valid.2.2.2.2.2.2.1
    push_cast
    rw [show (1 : ℚ) / (a.p.ε / 2 / 32 / 2) = 128 * (1 / a.p.ε) by field_simp; ring]
    exact mul_le_mul_of_nonneg_left hh (by norm_num)
  exact (validScoreResources_polyBound c hc hc').2
    PreciseScoreInput.toValidScoreInput PolyBounded.self hInv

/-- The width bound uses encoded lengths only and applies even below the utility threshold. -/
theorem finiteScoreDrawWidth_polyBound (c : FiniteConstants)
    (hc : 0 < c.C_RIP) (hc' : 0 < c.c_RIP) :
    PolyBounded (fun a : ValidScoreInput c => a.scale)
      (fun a => scoreSufficientDrawWidth a.config.score) :=
  (validScoreResources_polyBound c hc hc').1

private theorem scale_pow_le_bitBound (c k e : ℕ) {p : Parameters} {n d ell : ℕ}
    (ht : 1 ≤ p.t) (he : e ≤ c) :
    k * ((n + d ^ p.t + 1) * (ell + 1) * (⌈1 / p.β⌉₊ + 1)) ^ e
      ≤ bitBound k c c n d p.t p.β ell := by
  unfold bitBound
  simp only [mul_pow, mul_assoc]
  have h₀ : e ≤ c * p.t := he.trans (by simpa using Nat.mul_le_mul_left c ht)
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) h₀)
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) he) (Nat.pow_le_pow_right (by omega) he)

/-- One absolute choice of padding dominates the draw width on every valid input and
the entire oracle/offset budget on the precise family. -/
theorem exists_finiteScorePadding_complete (c : FiniteConstants) (C : ℝ)
    (hc : 0 < c.C_RIP) (hc' : 0 < c.c_RIP) :
    ∃ K a : ℕ, 0 < K ∧ 0 < a ∧
      (∀ x : ValidScoreInput c,
        let cfg := chooseFiniteParameters {c with paddingConstant := K, paddingExponent := a}
          x.p x.n x.d x.blocks x.bits
        scoreSufficientDrawWidth cfg.score ≤ cfg.scoreDrawWidth) ∧
      (∀ x : PreciseScoreInput c C,
        let cfg := chooseFiniteParameters {c with paddingConstant := K, paddingExponent := a}
          x.p x.n x.d x.blocks x.bits
        cfg.score.dimension * x.d ^ 2 + scorePublicBudget cfg ≤ cfg.scoreDrawWidth) := by
  obtain ⟨Kdraw, edraw, hdraw⟩ := (finiteScoreDrawWidth_polyBound c hc hc').exists_le
  obtain ⟨Kprecise, eprecise, hprecise⟩ := (finiteScorePublicBudget_polyBound c C hc hc').exists_le
  let K := Kdraw * 2 ^ edraw + Kprecise * 2 ^ eprecise + 1
  let a := max edraw eprecise + 1
  have hfit (x : ValidScoreInput c) {cost B e : ℕ} (hcost : cost ≤ B * (x.scale + 1) ^ e)
      (hB : B * 2 ^ e ≤ K) (he : e ≤ a) : cost ≤ bitBound K a a x.n x.d x.p.t x.p.β x.bits := by
    have ht : 1 ≤ x.p.t := by have := x.valid.2.2.1; omega
    have hsize : x.scale + 1 ≤ 2 * x.scale := by have := x.scale_pos; omega
    calc
      _ ≤ B * (x.scale + 1) ^ e := hcost
      _ ≤ B * (2 * x.scale) ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsize _)
      _ = (B * 2 ^ e) * x.scale ^ e := by rw [mul_pow, mul_assoc]
      _ ≤ K * x.scale ^ e := Nat.mul_le_mul_right _ hB
      _ ≤ _ := scale_pow_le_bitBound a _ e ht he
  refine ⟨K, a, by dsimp [K]; omega, by dsimp [a]; omega, ?_, ?_⟩
  · intro x cfg
    exact hfit x (hdraw x) (by dsimp [K]; omega) ((le_max_left _ _).trans (Nat.le_succ _))
  · intro x cfg
    exact hfit x.toValidScoreInput (hprecise x) (by dsimp [K]; omega)
      ((le_max_right _ _).trans (Nat.le_succ _))

/-- The precise-only consequence for the full score stage. -/
theorem exists_finiteScorePadding (c : FiniteConstants) (C : ℝ)
    (hc : 0 < c.C_RIP) (hc' : 0 < c.c_RIP) :
    ∃ K a : ℕ, 0 < K ∧ 0 < a ∧ ∀ x : PreciseScoreInput c C,
      let cfg := chooseFiniteParameters {c with paddingConstant := K, paddingExponent := a}
        x.p x.n x.d x.blocks x.bits
      cfg.score.dimension * x.d ^ 2 + scorePublicBudget cfg ≤ cfg.scoreDrawWidth := by
  obtain ⟨K, a, hK, ha, _, hp⟩ := exists_finiteScorePadding_complete c C hc hc'
  exact ⟨K, a, hK, ha, hp⟩

end ListDecoding
