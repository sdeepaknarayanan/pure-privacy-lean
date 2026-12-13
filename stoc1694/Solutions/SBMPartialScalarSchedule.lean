import Solutions.SBMPartialScalarLower
import Solutions.SBMPartialSchedule

set_option autoImplicit false

namespace PurePrivacy1694.SBMPartial.Scalar

open Set SBM1694FiniteWalk

/-- Public exponent in the lower bound for the rounded scalar atoms. -/
def atomBits (N : ℕ) (ρ : ℚ) : ℕ := ⌈2 * ρ * ((N : ℚ) + 1)⌉₊

def atomFloor (N J : ℕ) (ρ : ℚ) : ℚ := (ρ / (2 * (J : ℚ))) / (2 : ℚ) ^ atomBits N ρ

def ticketBits (N J : ℕ) (ρ a : ℚ) : ℕ :=
  ceilLog₂ (8 * (((N * J : ℕ) : ℚ) + 1) / (a * atomFloor N J ρ))

def centerWidth (N J : ℕ) (ρ a : ℚ) : ℚ :=
  1 / ((2 : ℚ) ^ ticketBits N J ρ a * (8 * ρ))

theorem atomFloor_pos {N J : ℕ} {ρ : ℚ} (hJ : 0 < J) (hρ : 0 < ρ) :
    0 < atomFloor N J ρ := by unfold atomFloor; positivity

theorem atomFloor_le (N J : ℕ) {ρ : ℚ} (hρ : 0 < ρ) :
    (atomFloor N J ρ : ℝ) ≤
      ((ρ : ℝ) / (2 * (J : ℝ))) * Real.exp (-(ρ : ℝ) * (N + 1)) := by
  have hB : 2 * (ρ : ℝ) * ((N : ℝ) + 1) ≤ atomBits N ρ := by
    unfold atomBits
    exact_mod_cast (Nat.le_ceil (2 * ρ * ((N : ℚ) + 1)))
  have hl : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.exp_bound_div_one_sub_of_interval
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
    norm_num at h
    rw [← Real.log_exp (1 / 2 : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) h
  have hpow : Real.exp ((ρ : ℝ) * (N + 1)) ≤ 2 ^ atomBits N ρ := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (atomBits N ρ))
    linarith only [hB, h]
  have h := one_div_le_one_div_of_le (Real.exp_pos _) hpow
  unfold atomFloor
  push_cast
  rw [div_eq_mul_one_div, neg_mul, Real.exp_neg, ← one_div]
  have hρR : 0 ≤ (ρ : ℝ) := by exact_mod_cast hρ.le
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem ticketBits_bound (N : ℕ) {J : ℕ} {ρ a : ℚ} (hJ : 0 < J) (hρ : 0 < ρ)
    (ha : 0 < a) : (2 ^ ticketBits N J ρ a : ℝ)⁻¹ ≤
      (a : ℝ) * (atomFloor N J ρ : ℝ) / (8 * (((N * J : ℕ) : ℝ) + 1)) := by
  have hf := atomFloor_pos (N := N) hJ hρ
  have h := dyadic_ceilLog₂_le (x := 8 * (((N * J : ℕ) : ℚ) + 1) / (a * atomFloor N J ρ))
    (by positivity)
  push_cast at h
  simpa only [ticketBits, one_div, inv_div, Nat.cast_mul] using h

/-- The deterministic lower endpoints for the rounded scalar law with the
public schedule. The real center may be supplied by a certified interval. -/
def scheduledLower (N J : ℕ) (ρ a t₀ : ℚ) (i : ℕ) : ℚ :=
  scalarLower J (atomBits N ρ) (ticketBits N J ρ a + 2) ρ t₀ (centerWidth N J ρ a) i

theorem scheduledLower_certified {N J : ℕ} (hN : 0 < N) (hJ : 0 < J)
    (ρ a t₀ : ℚ) (hρ : 0 < ρ) (t : ℝ) (ht₀ : (t₀ : ℝ) ∈ Icc 0 (N : ℝ))
    (ht : |t - (t₀ : ℝ)| ≤ (centerWidth N J ρ a : ℝ)) (j : Fin (N * J)) :
    let p := mass (referenceOption N J (ρ : ℝ) t (by exact_mod_cast hρ)) (some j)
    let l := (scheduledLower N J ρ a t₀ j.val : ℝ)
    l ≤ p ∧ p - l ≤ (2 ^ ticketBits N J ρ a : ℝ)⁻¹ := by
  have hρR : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have hB (i : ℕ) (hi : i < N * J) : |(ρ : ℝ) * ((cutRat J i : ℝ) - t₀)| ≤ atomBits N ρ := by
    have hiR : (i : ℝ) + 1 ≤ (N : ℝ) * (J : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hi)
    have hcut₀ : (0 : ℝ) ≤ (cutRat J i : ℝ) := by unfold cutRat; push_cast; positivity
    have hcut₁ : (cutRat J i : ℝ) ≤ N := by
      unfold cutRat
      push_cast
      exact (div_le_iff₀ hJR).2 (by linarith only [hiR])
    have hN' : |(cutRat J i : ℝ) - t₀| ≤ N :=
      abs_le.mpr ⟨by linarith only [hcut₀, ht₀.2], by linarith only [hcut₁, ht₀.1]⟩
    have hc : 2 * (ρ : ℝ) * ((N : ℝ) + 1) ≤ atomBits N ρ := by
      unfold atomBits
      exact_mod_cast (Nat.le_ceil (2 * ρ * ((N : ℚ) + 1)))
    rw [abs_mul, abs_of_pos hρR]
    apply (mul_le_mul_of_nonneg_left hN' hρR.le).trans
    nlinarith only [hρR, hc, show (0 : ℝ) ≤ N by positivity]
  obtain ⟨hlo, hw⟩ := scalarLower_bounds hN hJ ρ t₀ (centerWidth N J ρ a) hρR t ht hB j
  refine ⟨hlo, hw.trans ?_⟩
  unfold centerWidth
  push_cast
  rw [pow_add]
  have hP : (2 : ℝ) ^ ticketBits N J ρ a ≠ 0 := by positivity
  field_simp [hP, hρR.ne'] <;> nlinarith

end PurePrivacy1694.SBMPartial.Scalar
