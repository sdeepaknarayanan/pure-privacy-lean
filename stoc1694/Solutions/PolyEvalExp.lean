import Solutions.PolyRationalEncoding
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false

namespace PurePrivacy1694.PolyEval

open scoped BigOperators

/-- The first `n` terms of the exponential series, evaluated in the rationals. -/
def expSeries (x : ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, x ^ i / (i.factorial : ℚ)

def expRounds (B k : ℕ) : ℕ := 2 * (2 * B ^ 2 + k + 2)

private theorem real_exp_remainder {x : ℝ} {n : ℕ}
    (h : |x| / (n.succ : ℝ) ≤ 1 / 2) :
    |Real.exp x - ∑ i ∈ Finset.range n, x ^ i / (i.factorial : ℝ)| ≤
      |x| ^ n / (n.factorial : ℝ) * 2 := by
  have hc : ‖(x : ℂ)‖ / (n.succ : ℝ) ≤ 1 / 2 := by simpa using h
  convert Complex.exp_bound' hc using 1 <;> norm_cast

/-- The Taylor approximation for bounded arguments has error at most
half the requested interval width. The magnitude bound is a numerical input. -/
theorem expSeries_error {x : ℚ} (B k : ℕ) (hx : |(x : ℝ)| ≤ B) :
    |Real.exp (x : ℝ) - (expSeries x (expRounds B k) : ℝ)| ≤
      1 / (2 : ℝ) ^ (k + 1) := by
  let m := 2 * B ^ 2 + k + 2
  have hm : 0 < m := by dsimp [m]; omega
  have hmk : k + 2 ≤ m := by dsimp [m]; omega
  have hmB : 2 * B ^ 2 ≤ m := by dsimp [m]; omega
  have hBn : 2 * B ≤ (2 * m).succ := by
    have hBB : B ≤ B ^ 2 := by
      cases B with
      | zero => simp
      | succ b =>
        rw [pow_two]
        exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hremReq : |(x : ℝ)| / ((2 * m).succ : ℝ) ≤ 1 / 2 := by
    have hn : 0 < ((2 * m).succ : ℝ) := by positivity
    have hb : 2 * (B : ℝ) ≤ ((2 * m).succ : ℝ) := by exact_mod_cast hBn
    apply (div_le_iff₀ hn).2
    linarith
  have hfacN : m ^ m ≤ (2 * m).factorial := by
    have h := Nat.factorial_mul_pow_sub_le_factorial (n := m) (m := 2 * m) (by omega)
    have hsub : 2 * m - m = m := by omega
    rw [hsub] at h
    exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans h
  have hfac : (m : ℝ) ^ m ≤ ((2 * m).factorial : ℝ) := by exact_mod_cast hfacN
  have hmp : 0 < (m : ℝ) := by exact_mod_cast hm
  have hhalf : |(x : ℝ)| ^ 2 / (m : ℝ) ≤ 1 / 2 := by
    apply (div_le_iff₀ hmp).2
    have hBreal : 2 * (B : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hmB
    have hsquare := pow_le_pow_left₀ (abs_nonneg (x : ℝ)) hx 2
    linarith
  have hpower : |(x : ℝ)| ^ (2 * m) / ((2 * m).factorial : ℝ) ≤
      (1 / 2 : ℝ) ^ m := by
    calc
      _ ≤ |(x : ℝ)| ^ (2 * m) / (m : ℝ) ^ m :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
      _ = (|(x : ℝ)| ^ 2 / (m : ℝ)) ^ m := by rw [div_pow, ← pow_mul]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hhalf _
  have hmterm : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ (k + 2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hmk
  have htwice : (1 / 2 : ℝ) ^ (k + 2) * 2 = 1 / (2 : ℝ) ^ (k + 1) := by
    rw [div_pow, one_pow, show k + 2 = (k + 1) + 1 by omega, pow_succ]
    ring
  calc
    _ ≤ |(x : ℝ)| ^ (2 * m) / ((2 * m).factorial : ℝ) * 2 := by
      simpa [expSeries, expRounds, m] using real_exp_remainder hremReq
    _ ≤ (1 / 2 : ℝ) ^ (k + 2) * 2 :=
      mul_le_mul_of_nonneg_right (hpower.trans hmterm) (by norm_num)
    _ = _ := htwice

/-- Enclose an exponential at a rational argument with an explicit magnitude bound. -/
def expBounds (B k : ℕ) (x : ℚ) : ℚ × ℚ :=
  let center := expSeries x (expRounds B k)
  let radius := 1 / (2 : ℚ) ^ (k + 1)
  (center - radius, center + radius)

theorem expBounds_correct {x : ℚ} (B k : ℕ) (hx : |(x : ℝ)| ≤ B) :
    ((expBounds B k x).1 : ℝ) ≤ Real.exp x ∧
    Real.exp x ≤ ((expBounds B k x).2 : ℝ) ∧
    ((expBounds B k x).2 : ℝ) - (expBounds B k x).1 ≤ 1 / (2 : ℝ) ^ k := by
  have h := abs_sub_le_iff.mp (expSeries_error B k hx)
  simp only [expBounds, Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_one,
    Rat.cast_pow, Rat.cast_ofNat]
  refine ⟨by linarith [h.2], by linarith [h.1], ?_⟩
  rw [pow_succ]
  field_simp
  norm_num

/-- Approximate the clipped exponential for arbitrary rational input. The entire
negative tail beyond the requested precision is approximated by zero. -/
def clippedExp (k : ℕ) (x : ℚ) : ℚ :=
  if 0 ≤ x then 1 else
    if x < -(k : ℚ) then 0 else expSeries x (expRounds k k)

theorem clippedExp_error (k : ℕ) (x : ℚ) :
    |min 1 (Real.exp (x : ℝ)) - (clippedExp k x : ℝ)| ≤ 1 / (2 : ℝ) ^ k := by
  by_cases hx : 0 ≤ x
  · have h : (0 : ℝ) ≤ x := by exact_mod_cast hx
    have he : (1 : ℝ) ≤ Real.exp x := by simpa using Real.exp_monotone h
    rw [min_eq_left he]
    simp [clippedExp, hx]
  · have hx' : (x : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hx
    have he : Real.exp (x : ℝ) ≤ 1 := by simpa using Real.exp_monotone hx'.le
    rw [min_eq_right he]
    by_cases ht : x < -(k : ℚ)
    · have htail : (x : ℝ) ≤ -(k : ℝ) := le_of_lt (by exact_mod_cast ht)
      have hpow : Real.exp (-(k : ℝ)) ≤ 1 / (2 : ℝ) ^ k := by
        rw [show -(k : ℝ) = (k : ℝ) * (-1) by ring, Real.exp_nat_mul]
        simpa only [div_pow, one_pow] using
          pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_neg_one_lt_half.le k
      simpa [clippedExp, hx, ht, abs_of_nonneg (Real.exp_pos _).le] using
        (Real.exp_monotone htail).trans hpow
    · have hl : -(k : ℝ) ≤ (x : ℝ) := by exact_mod_cast le_of_not_gt ht
      have ha : |(x : ℝ)| ≤ (k : ℝ) := by
        rw [abs_of_nonpos hx'.le]
        linarith
      have hprecision : 1 / (2 : ℝ) ^ (k + 1) ≤ 1 / (2 : ℝ) ^ k := by
        simpa only [div_pow, one_pow] using
          (pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
            (Nat.le_succ k))
      simpa [clippedExp, hx, ht] using (expSeries_error k k ha).trans hprecision

end PurePrivacy1694.PolyEval
