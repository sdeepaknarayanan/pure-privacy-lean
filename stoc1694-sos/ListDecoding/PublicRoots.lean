module

public import ListDecoding.FiniteParameters

/-!
# Exact ranks and sketch dimension for the rational program
-/

@[expose] public section

namespace ListDecoding

theorem ceilPowerRoot_of_real {t : ℕ} (ht : 0 < t) {a : ℚ} (ha : 0 < a)
    {u : ℝ} (hu : 0 ≤ u) (hpow : u ^ t = (a : ℝ)) :
    ceilPowerRoot t a = ⌈u⌉₊ := by
  obtain ⟨hl, hs⟩ := ceilPowerRoot_spec ht ha
  apply le_antisymm
  · by_contra! h
    have hr : ((⌈u⌉₊ : ℕ) : ℝ) ^ t < (a : ℝ) := by exact_mod_cast hs _ h
    have he := pow_le_pow_left₀ hu (Nat.le_ceil u) t
    linarith
  · apply Nat.ceil_le.mpr
    apply (pow_le_pow_iff_left₀ hu (Nat.cast_nonneg _) ht.ne').mp
    rw [hpow]
    exact_mod_cast hl

private theorem power_rank_eq {m t : ℕ} (hm : m ≤ m * t) (ht : 0 < t)
    {a s : ℚ} (ha : 0 < a) (hs : 0 ≤ s) :
    ((s : ℝ) * (a : ℝ) ^ (-(m : ℝ) + (m : ℝ) / (t : ℝ))) ^ t =
      ((s ^ t / a ^ (m * t - m) : ℚ) : ℝ) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hx : (-(m : ℝ) + (m : ℝ) / (t : ℝ)) * (t : ℝ) = -((m * t - m : ℕ) : ℝ) := by
    rw [Nat.cast_sub hm, Nat.cast_mul]
    field_simp
    ring
  rw [mul_pow, ← Real.rpow_natCast ((a : ℝ) ^ (-(m : ℝ) + (m : ℝ) / (t : ℝ))),
    ← Real.rpow_mul ha'.le, hx, Real.rpow_neg ha'.le, Real.rpow_natCast]
  push_cast
  rw [div_eq_mul_inv]

theorem finiteSketchRank_eq (p : Parameters) (ht : 0 < p.t) (hα : 0 < p.α) :
    finiteSketchRank p = rank p.model p.α p.t := by
  have hs : 0 < rankCoefficient p.model := by unfold rankCoefficient; split <;> norm_num
  have hr : 2 ≤ 2 * p.t := by omega
  unfold finiteSketchRank rank
  have h := power_rank_eq (m := 2) hr ht hα hs.le
  have hh := ceilPowerRoot_of_real ht (by positivity :
      0 < rankCoefficient p.model ^ p.t / p.α ^ (2 * p.t - 2))
      (show 0 ≤ (rankCoefficient p.model : ℝ) *
        (p.α : ℝ) ^ (-(2 : ℝ) + 2 / (p.t : ℝ)) by positivity) (by simpa using h)
  rw [hh]
  unfold rankCoefficient
  split <;> norm_num

theorem finiteRecoveryRank_eq (p : Parameters) (ht : 0 < p.t) (hα : 0 < p.α) :
    finiteRecoveryRank p = recoveryRank p.model p.α p.t := by
  let s : ℚ := if p.model = .additive then 324 else 784
  have hs : 0 < s := by dsimp [s]; split <;> norm_num
  have hr : 4 ≤ 4 * p.t := by omega
  unfold finiteRecoveryRank recoveryRank
  have h := power_rank_eq (m := 4) hr ht hα hs.le
  have hh := ceilPowerRoot_of_real ht (by positivity : 0 < s ^ p.t / p.α ^ (4 * p.t - 4))
    (show 0 ≤ (s : ℝ) * (p.α : ℝ) ^ (-(4 : ℝ) + 4 / (p.t : ℝ)) by positivity) (by simpa using h)
  change ceilPowerRoot p.t (s ^ p.t / p.α ^ (4 * p.t - 4)) = _
  rw [hh]
  dsimp [s]
  split <;> norm_num

theorem finiteSketchSide_sq_eq (C_RIP c_RIP : ℚ) (p : Parameters) {d : ℕ}
    (hd : 0 < d) (ht : 0 < p.t) (hα : 0 < p.α) (hβ : 0 < p.β)
    (hC : 0 < C_RIP) (hc : 0 < c_RIP) :
    finiteSketchSide C_RIP c_RIP p d ^ 2 = sketchDimension C_RIP c_RIP p d := by
  let a : ℚ := 4 * C_RIP * d * finiteRecoveryRank p + MaxCut.clogQ (16 / p.β) / c_RIP
  have hr : 0 < finiteRecoveryRank p := by
    rw [finiteRecoveryRank_eq p ht hα, recoveryRank]
    apply Nat.ceil_pos.mpr
    have hα' : (0 : ℝ) < p.α := by exact_mod_cast hα
    split <;> positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha.le
  have he := ceilPowerRoot_of_real (by decide : 0 < 2) ha (Real.sqrt_nonneg _)
    (Real.sq_sqrt ha')
  unfold finiteSketchSide sketchDimension
  change ceilPowerRoot 2 a ^ 2 = _
  rw [he]
  congr 3
  dsimp [a]
  push_cast
  rw [finiteRecoveryRank_eq p ht hα]
  have hx := hkmnCeilLog_eq_clogQ (q := 16 / p.β) (by positivity : 0 < (16 : ℚ) / p.β)
  push_cast at hx
  rw [← hx]
  rfl

end ListDecoding
