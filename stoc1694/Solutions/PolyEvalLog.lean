import Solutions.PolyRationalEncoding
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false

namespace PurePrivacy1694.PolyEval

open scoped BigOperators

/-- A lower Taylor approximation on the normalized logarithm interval. -/
def logUnitSeries (k : ℕ) (x : ℚ) : ℚ :=
  let t := (x - 1) / (x + 1)
  2 * ∑ i ∈ Finset.range (k + 1), t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℚ)

theorem logUnitSeries_correct {x : ℚ} (k : ℕ) (hlo : 1 ≤ x) (hhi : x ≤ 2) :
    (logUnitSeries k x : ℝ) ≤ Real.log x ∧
    Real.log x ≤ (logUnitSeries k x : ℝ) + 1 / (2 : ℝ) ^ k := by
  let t : ℝ := (x - 1) / (x + 1)
  have hl : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hlo
  have hu : (x : ℝ) ≤ 2 := by exact_mod_cast hhi
  have hd : 0 < (x : ℝ) + 1 := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
  have ht2 : t ≤ 1 / 2 := (div_le_iff₀ hd).2 (by linarith)
  have ht1 : t < 1 := lt_of_le_of_lt ht2 (by norm_num)
  have hr : (1 + t) / (1 - t) = (x : ℝ) := by
    have hn : 1 - t ≠ 0 := by linarith
    apply (div_eq_iff hn).2
    dsimp [t]
    field_simp
    ring
  have hs : (logUnitSeries k x : ℝ) =
      2 * ∑ i ∈ Finset.range (k + 1), t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ) := by
    simp [logUnitSeries, t]
  have hb₀ := Real.sum_range_le_log_div ht0 ht1 (k + 1)
  have hb₁ := Real.log_div_le_sum_range_add ht0 ht1 (k + 1)
  rw [hr] at hb₀ hb₁
  have hd₂ : 3 / 4 ≤ 1 - t ^ 2 := by
    have hh := pow_le_pow_left₀ ht0 ht2 2
    linarith
  have he : 2 * (t ^ (2 * (k + 1) + 1) / (1 - t ^ 2)) ≤
      (1 / 2 : ℝ) ^ k := by
    have he₀ : t ^ (2 * (k + 1) + 1) ≤ (1 / 2 : ℝ) ^ (k + 3) := by
      refine (pow_le_pow_left₀ ht0 ht2 _).trans ?_
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have he₁ : (1 / 2 : ℝ) ^ (k + 3) = (1 / 2 : ℝ) ^ k / 8 := by
      rw [pow_add]
      norm_num
      ring
    have hepos : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0 < 1 - t ^ 2)).2
    calc
      _ ≤ 2 * ((1 / 2 : ℝ) ^ k / 8) := by linarith [he₀, he₁]
      _ ≤ (1 / 2 : ℝ) ^ k * (3 / 4) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hd₂ hepos
  have hdyad : (1 / 2 : ℝ) ^ k = 1 / 2 ^ k := by simp only [div_pow, one_pow]
  rw [hdyad] at he
  push_cast at hs
  exact ⟨by linarith [hs], by linarith [hs, he]⟩

/-- The binary magnitude exponent of a positive natural. -/
def binaryScale (n : ℕ) : ℕ := n.size - 1

/-- The rational lower approximation obtained after binary normalization. -/
def logNatCenter (k n : ℕ) : ℚ :=
  let e := binaryScale n
  logUnitSeries k ((n : ℚ) / (2 : ℚ) ^ e) + (e : ℚ) * logUnitSeries k 2

private theorem logNatCenter_correct {n : ℕ} (k : ℕ) (hn : 0 < n) :
    (logNatCenter k n : ℝ) ≤ Real.log (n : ℝ) ∧
    Real.log (n : ℝ) ≤ (logNatCenter k n : ℝ) + (binaryScale n + 1 : ℝ) / (2 : ℝ) ^ k := by
  let e := binaryScale n
  let r : ℚ := (n : ℚ) / (2 : ℚ) ^ e
  have hs : 0 < n.size := Nat.size_pos.mpr hn
  have he : e + 1 = n.size := by dsimp [e, binaryScale]; omega
  have hsmall : 2 ^ e ≤ n := Nat.lt_size.mp (by omega)
  have hbig : n < 2 ^ (e + 1) := he ▸ Nat.lt_size_self n
  have hr₀ : 1 ≤ r := by
    apply (le_div_iff₀ (by positivity)).2
    simpa only [one_mul] using (by exact_mod_cast hsmall : (2 : ℚ) ^ e ≤ n)
  have hr₁ : r ≤ 2 := by
    apply (div_le_iff₀ (by positivity)).2
    rw [← pow_succ']
    exact_mod_cast hbig.le
  have hepos : 0 ≤ (e : ℝ) := by positivity
  have hfactor : (n : ℝ) = (r : ℝ) * (2 : ℝ) ^ e := by
    simp only [r, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
    field_simp
  have hlog : Real.log (n : ℝ) = Real.log r + (e : ℝ) * Real.log 2 := by
    conv_lhs => rw [hfactor]
    have hrpos : (0 : ℝ) < r := by
      have hrge : (1 : ℝ) ≤ r := by exact_mod_cast hr₀
      linarith
    rw [Real.log_mul hrpos.ne' (by positivity), Real.log_pow]
  have hnorm := logUnitSeries_correct k hr₀ hr₁
  have htwo := logUnitSeries_correct k (x := 2) (by norm_num) le_rfl
  norm_num only [Rat.cast_ofNat] at htwo
  have hlo := mul_le_mul_of_nonneg_left htwo.1 hepos
  have hhi := mul_le_mul_of_nonneg_left htwo.2 hepos
  change (logNatCenter k n : ℝ) ≤ Real.log (n : ℝ) ∧
    Real.log (n : ℝ) ≤ (logNatCenter k n : ℝ) + ((e : ℝ) + 1) / (2 : ℝ) ^ k
  change ((logUnitSeries k r + (e : ℚ) * logUnitSeries k 2 : ℚ) : ℝ) ≤ _ ∧
    _ ≤ ((logUnitSeries k r + (e : ℚ) * logUnitSeries k 2 : ℚ) : ℝ) + _
  push_cast
  rw [hlog]
  constructor
  · linarith [hnorm.1]
  · calc
      _ ≤ ((logUnitSeries k r : ℝ) + 1 / (2 : ℝ) ^ k) +
          (e : ℝ) * ((logUnitSeries k 2 : ℝ) + 1 / (2 : ℝ) ^ k) :=
        add_le_add hnorm.2 hhi
      _ = _ := by ring

/-- Enclose the logarithm of any positive rational. Normalize the co-prime
numerator and denominator separately, using their binary lengths. -/
def logBounds (k : ℕ) (x : ℚ) : ℚ × ℚ :=
  let a := x.num.natAbs
  let b := x.den
  let eA := binaryScale a + 1
  let eB := binaryScale b + 1
  let p := k + eA + eB
  let center := logNatCenter p a - logNatCenter p b
  (center - (eB : ℚ) / (2 : ℚ) ^ p, center + (eA : ℚ) / (2 : ℚ) ^ p)

theorem logBounds_correct (k : ℕ) {x : ℚ} (hx : 0 < x) :
    ((logBounds k x).1 : ℝ) ≤ Real.log x ∧
    Real.log x ≤ ((logBounds k x).2 : ℝ) ∧
    ((logBounds k x).2 : ℝ) - (logBounds k x).1 ≤ 1 / (2 : ℝ) ^ k := by
  let a := x.num.natAbs
  let b := x.den
  let eA := binaryScale a + 1
  let eB := binaryScale b + 1
  let p := k + eA + eB
  have hn : 0 < x.num := Rat.num_pos.mpr hx
  have ha : 0 < a := Int.natAbs_pos.mpr (ne_of_gt hn)
  have hb : 0 < b := x.den_pos
  have hcast : (x : ℝ) = (a : ℝ) / (b : ℝ) := by
    have hInt : ((a : ℕ) : ℤ) = x.num := Int.natAbs_of_nonneg hn.le
    rw [Rat.cast_def, ← hInt, Int.cast_natCast]
  have hlog : Real.log (x : ℝ) = Real.log (a : ℝ) - Real.log (b : ℝ) := by
    rw [hcast, Real.log_div (by positivity) (by positivity)]
  have hA := logNatCenter_correct p ha
  have hB := logNatCenter_correct p hb
  push_cast at hA hB
  have heA : (eA : ℝ) = (binaryScale a : ℝ) + 1 := by simp [eA]
  have heB : (eB : ℝ) = (binaryScale b : ℝ) + 1 := by simp [eB]
  have hprec : ((eA : ℝ) + (eB : ℝ)) / (2 : ℝ) ^ p ≤ 1 / (2 : ℝ) ^ k := by
    have hNat : eA + eB ≤ 2 ^ (eA + eB) := Nat.lt_two_pow_self.le
    have he : (eA : ℝ) + (eB : ℝ) ≤ (2 : ℝ) ^ (eA + eB) := by exact_mod_cast hNat
    rw [show p = k + (eA + eB) by dsimp [p]; omega, pow_add]
    calc
      _ ≤ (2 : ℝ) ^ (eA + eB) / ((2 : ℝ) ^ k * (2 : ℝ) ^ (eA + eB)) :=
        div_le_div_of_nonneg_right he (by positivity)
      _ = _ := by field_simp
  change (((logNatCenter p a - logNatCenter p b - (eB : ℚ) / (2 : ℚ) ^ p : ℚ) : ℝ) ≤ _) ∧
    (_ ≤ ((logNatCenter p a - logNatCenter p b + (eA : ℚ) / (2 : ℚ) ^ p : ℚ) : ℝ)) ∧
    _ ≤ _
  simp only [logBounds, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_pow,
    Rat.cast_natCast, Rat.cast_ofNat]
  change _ ∧ _ ∧
    ((logNatCenter p a : ℝ) - logNatCenter p b + (eA : ℝ) / (2 : ℝ) ^ p) -
    ((logNatCenter p a : ℝ) - logNatCenter p b - (eB : ℝ) / (2 : ℝ) ^ p) ≤ _
  rw [hlog, heA, heB]
  rw [heA, heB, add_div] at hprec
  exact ⟨by linarith [hA.1, hA.2, hB.1, hB.2], by linarith [hA.1, hA.2, hB.1, hB.2],
    by linarith [hprec]⟩

/-- Either endpoint can be used as a rational estimate at the requested precision. -/
theorem logBounds_lower_error (k : ℕ) {x : ℚ} (hx : 0 < x) :
    |((logBounds k x).1 : ℝ) - Real.log x| ≤ 1 / (2 : ℝ) ^ k := by
  obtain ⟨hl, hu, hw⟩ := logBounds_correct k hx
  rw [abs_of_nonpos (sub_nonpos.mpr hl)]
  linarith

end PurePrivacy1694.PolyEval
