import Solutions.SBMPartialStatement

set_option autoImplicit false

namespace PurePrivacy1694.SBMPartial

/-- For every requested error there is an accuracy word as in the paper's finite algorithm. -/
theorem exists_accuracyEncoding {α : ℝ} (hα : 0 < α) (hαhalf : α < 1 / 2) :
    ∃ m : ℕ, AccuracyEncoding α m := by
  have htarget : 0 < α / 2 := by positivity
  obtain ⟨k, hklo, hkhi⟩ := exists_nat_pow_near_of_lt_one htarget
    (show α / 2 ≤ 1 by linarith) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 : ℝ) / 2 < 1)
  have hnext : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k / 2 := by
    rw [pow_succ, mul_one_div]
  have hpow (i : ℕ) : (1 : ℝ) / ((2 ^ i : ℕ) : ℝ) = (1 / 2 : ℝ) ^ i := by
    push_cast
    rw [div_pow, one_pow]
  rcases eq_or_lt_of_le hkhi with heq | hlt
  · refine ⟨2 ^ k, ⟨k, rfl⟩, ?_, ?_⟩
    · rw [hpow, ← heq]
      linarith
    · rw [hpow, ← heq]
  · refine ⟨2 ^ (k + 1), ⟨k + 1, rfl⟩, ?_, ?_⟩ <;> rw [hpow]
    · rw [hnext]
      linarith
    · exact hklo.le

/-- The reciprocal of the dyadic working accuracy is within a constant factor
of the reciprocal of the requested accuracy. -/
theorem accuracyEncoding_bounds {α : ℝ} {m : ℕ} (hα : 0 < α)
    (hm : AccuracyEncoding α m) : 2 / α ≤ (m : ℝ) ∧ (m : ℝ) < 4 / α := by
  obtain ⟨⟨k, rfl⟩, hlo, hhi⟩ := hm
  have hpow : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have h₁ := (div_le_iff₀ hpow).mp hhi
  have h₂ := (lt_div_iff₀ hpow).mp hlo
  constructor
  · apply (div_le_iff₀ hα).mpr
    linarith only [h₁]
  · apply (lt_div_iff₀ hα).mpr
    linarith only [h₂]

theorem input_length {n m : ℕ} (G : KSMain.Graph n) :
    (input m G).length = 2 * m + 1 + (n + 1 + n * n) := by
  rw [input, bitPair_length, List.length_replicate, KSMain.encodeGraph_length]

/-- A single input length bound uniform in the real target error. -/
theorem input_length_lt {α : ℝ} {m n : ℕ} (hα : 0 < α) (hm : AccuracyEncoding α m)
    (G : KSMain.Graph n) :
    ((input m G).length : ℝ) < 8 / α + (n : ℝ) + (n : ℝ) ^ 2 + 2 := by
  rw [input_length]
  push_cast
  simp only [pow_two]
  have hm' : 2 * (m : ℝ) < 8 / α :=
    (mul_lt_mul_of_pos_left (accuracyEncoding_bounds hα hm).2
      (by norm_num : (0 : ℝ) < 2)).trans_eq (by ring)
  linarith only [hm']

/-- The privacy constant is dyadic and may be fixed once for the algorithm. -/
theorem exists_working_privacy {ε : ℝ} (hε : 0 < ε) :
    ∃ (ε₀ : ℚ) (k : ℤ), ε₀ = (2 : ℚ) ^ k ∧
      ε / 4 < (ε₀ : ℝ) ∧ (ε₀ : ℝ) ≤ ε / 2 := by
  obtain ⟨k, hklo, hkhi⟩ := exists_mem_Ico_zpow
    (show 0 < ε / 2 by positivity) (by norm_num : (1 : ℝ) < 2)
  refine ⟨(2 : ℚ) ^ k, k, rfl, ?_, ?_⟩ <;> push_cast
  · rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one] at hkhi
    linarith
  · exact hklo

/-- The two signal assumptions in the headline imply the stronger bounds at
the dyadic parameters used by the finite implementation. -/
theorem working_signal {C α α₀ ε ε₀ d γ : ℝ} (hC : 0 < C) (hα : 0 < α)
    (hα₀ : α / 4 < α₀) (hε₀ : ε / 4 < ε₀) (hd : 0 < d) (hγ : 0 < γ)
    (hsignal : 256 * C / α ^ 4 ≤ γ ^ 2 * d)
    (hprivacy : 256 * C / α ^ 2 ≤ ε * γ * d) :
    C / α₀ ^ 4 ≤ γ ^ 2 * d ∧ C / α₀ ^ 2 ≤ ε₀ * γ * d := by
  have hscale : 0 < α / 4 := by positivity
  have hα₀pos : 0 < α₀ := hscale.trans hα₀
  constructor
  · calc
      C / α₀ ^ 4 ≤ C / (α / 4) ^ 4 :=
        div_le_div_of_nonneg_left hC.le (by positivity)
          (pow_le_pow_left₀ hscale.le hα₀.le 4)
      _ = 256 * C / α ^ 4 := by field_simp; ring
      _ ≤ γ ^ 2 * d := hsignal
  · have hlower : 64 * C / α ^ 2 ≤ ε * γ * d := by
      refine le_trans ?_ hprivacy
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    calc
      C / α₀ ^ 2 ≤ C / (α / 4) ^ 2 :=
        div_le_div_of_nonneg_left hC.le (by positivity)
          (pow_le_pow_left₀ hscale.le hα₀.le 2)
      _ = (64 * C / α ^ 2) / 4 := by field_simp; ring
      _ ≤ (ε * γ * d) / 4 := div_le_div_of_nonneg_right hlower (by norm_num)
      _ = (ε / 4) * γ * d := by ring
      _ ≤ ε₀ * γ * d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε₀.le hγ.le) hd.le

end PurePrivacy1694.SBMPartial
