import Solutions.PolyRationalEncoding

set_option autoImplicit false

/-!
# Rational series enclosures for trigonometric functions and π

The sine and cosine use their factorial series. The bound on the argument
sets the initial cutoff at which factorial growth gives a geometric tail.
The π enclosure uses the sum of arctangents at one half and one third.
-/

namespace PurePrivacy1694.PolyEvalTrig

open scoped BigOperators

/-- The number of trigonometric terms for absolute argument bound B and precision k. -/
def trigTerms (B k : ℕ) : ℕ := 4 * (B + 1) ^ 2 + k + 2

/-- One rational coefficient in the cosine or sine series. -/
def trigCoeff (e : ℕ) (x : ℚ) (j : ℕ) : ℚ :=
  (-1 : ℚ) ^ j * x ^ (2 * j + e) / ((2 * j + e).factorial : ℚ)

/-- Rational center for sine when odd is true and for cosine otherwise. -/
def trigApprox (odd : Bool) (x : ℚ) (B k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (trigTerms B k), trigCoeff odd.toNat x j

/-- One rational coefficient in the arctangent series. -/
def atanCoeff (x : ℚ) (j : ℕ) : ℚ :=
  (-1 : ℚ) ^ j * x ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℚ)

/-- Rational arctangent partial sum. -/
def atanApprox (x : ℚ) (m : ℕ) : ℚ := ∑ j ∈ Finset.range m, atanCoeff x j

/-- Rational center for π using arctangents of one half and one third. -/
def piApprox (k : ℕ) : ℚ :=
  4 * (atanApprox (1 / 2) (k + 5) + atanApprox (1 / 3) (k + 5))

private theorem half_tail {f : ℕ → ℝ} {z : ℝ} (h : HasSum f z) (N : ℕ)
    (hterm : ∀ j ≥ N, |f j| ≤ (1 / 2 : ℝ) ^ j) :
    |(∑ j ∈ Finset.range N, f j) - z| ≤ 2 * (1 / 2 : ℝ) ^ N := by
  have hsplit : z - (∑ j ∈ Finset.range N, f j) = ∑' i, f (i + N) := by
    rw [← h.tsum_eq, ← h.summable.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have hgeo : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ N) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_right _
  have hcomp (i : ℕ) : |f (i + N)| ≤ (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ N := by
    rw [← pow_add]
    exact hterm _ (Nat.le_add_left N i)
  have hsum : Summable (fun i : ℕ => |f (i + N)|) :=
    hgeo.of_nonneg_of_le (fun _ => abs_nonneg _) hcomp
  rw [abs_sub_comm, hsplit]
  calc
    |∑' i, f (i + N)| ≤ ∑' i, |f (i + N)| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
        (f := fun i : ℕ => f (i + N)) (by simpa only [Real.norm_eq_abs] using hsum)
    _ ≤ ∑' i : ℕ, (1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ N :=
      hsum.tsum_le_tsum hcomp hgeo
    _ = 2 * (1 / 2 : ℝ) ^ N := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num

private theorem factorial_ge_tail (j e : ℕ) :
    (j + 1) ^ j ≤ (2 * j + e).factorial := by
  calc
    (j + 1) ^ j = 1 * (j + 1) ^ j := by simp
    _ ≤ j.factorial * (j + 1) ^ j :=
      Nat.mul_le_mul_right _ (Nat.factorial_pos j)
    _ ≤ (j + j).factorial := Nat.factorial_mul_pow_le_factorial
    _ ≤ (2 * j + e).factorial := Nat.factorial_le (by omega)

private theorem trigCoeff_bound (e B j : ℕ) (he : e ≤ 1) (x : ℝ)
    (hx : |x| ≤ B) (hj : 4 * (B + 1) ^ 2 ≤ j) :
    |(-1 : ℝ) ^ j * x ^ (2 * j + e) / ((2 * j + e).factorial : ℝ)| ≤
      (1 / 2 : ℝ) ^ j := by
  let T : ℝ := (B : ℝ) + 1
  have hT : 1 ≤ T := le_add_of_nonneg_left (Nat.cast_nonneg B)
  have hratio : T ^ 2 / ((j : ℝ) + 1) ≤ 1 / 4 := by
    have hj' : 4 * ((B : ℝ) + 1) ^ 2 ≤ (j : ℝ) := by exact_mod_cast hj
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1)).2
    dsimp [T]
    linarith
  have hTj : T ≤ (2 : ℝ) ^ j := by
    have hbj : B + 1 ≤ j := by nlinarith [hj]
    have hjtwo : j < (2 : ℕ) ^ j := Nat.lt_pow_self (by decide)
    dsimp [T]
    exact_mod_cast hbj.trans hjtwo.le
  have hn : |x| ^ (2 * j + e) ≤ (T ^ 2) ^ j * T := by
    have hx' : |x| ≤ T := hx.trans (by dsimp [T]; linarith)
    calc
      |x| ^ (2 * j + e) ≤ T ^ (2 * j + e) :=
        pow_le_pow_left₀ (abs_nonneg x) hx' _
      _ ≤ T ^ (2 * j + 1) := pow_le_pow_right₀ hT (by omega)
      _ = (T ^ 2) ^ j * T := by rw [pow_succ, pow_mul]
  have hden : ((j : ℝ) + 1) ^ j ≤ ((2 * j + e).factorial : ℝ) := by
    exact_mod_cast factorial_ge_tail j e
  have hr0 : 0 ≤ T ^ 2 / ((j : ℝ) + 1) := by positivity
  calc
    _ = |x| ^ (2 * j + e) / ((2 * j + e).factorial : ℝ) := by
      simp [abs_div, abs_mul, abs_pow]
    _ ≤ ((T ^ 2) ^ j * T) / ((j : ℝ) + 1) ^ j :=
      (div_le_div_of_nonneg_right hn (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    _ = (T ^ 2 / ((j : ℝ) + 1)) ^ j * T := by rw [div_pow]; ring
    _ ≤ (1 / 4 : ℝ) ^ j * T :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0 hratio _) (by positivity)
    _ ≤ (1 / 4 : ℝ) ^ j * (2 : ℝ) ^ j :=
      mul_le_mul_of_nonneg_left hTj (by positivity)
    _ = (1 / 2 : ℝ) ^ j := by rw [← mul_pow]; norm_num

private theorem trig_error {e B k : ℕ} (he : e ≤ 1) (x : ℚ) (z : ℝ)
    (hx : |(x : ℝ)| ≤ B)
    (h : HasSum (fun j : ℕ => (-1 : ℝ) ^ j * (x : ℝ) ^ (2 * j + e) /
      ((2 * j + e).factorial : ℝ)) z) :
    |((∑ j ∈ Finset.range (trigTerms B k), trigCoeff e x j : ℚ) : ℝ) - z| ≤
      (1 / 2 : ℝ) ^ (k + 1) := by
  push_cast [trigCoeff]
  refine (half_tail h (trigTerms B k) (fun j hj => ?_)).trans ?_
  · exact trigCoeff_bound e B j he (x : ℝ) hx
      (show 4 * (B + 1) ^ 2 ≤ j by unfold trigTerms at hj; omega)
  · calc
      2 * (1 / 2 : ℝ) ^ trigTerms B k ≤ 2 * (1 / 2 : ℝ) ^ (k + 2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num)
          (by norm_num) (by unfold trigTerms; omega)) (by norm_num)
      _ = (1 / 2 : ℝ) ^ (k + 1) := by rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]; ring

/-- Half-width error bound for the rational sine and cosine centers. -/
theorem trigApprox_spec (odd : Bool) (x : ℚ) (B k : ℕ) (hx : |(x : ℝ)| ≤ B) :
    |(trigApprox odd x B k : ℝ) - (bif odd then Real.sin (x : ℝ) else Real.cos (x : ℝ))| ≤
      (1 / 2 : ℝ) ^ (k + 1) := by
  cases odd
  · exact trig_error (e := 0) (by decide) x _ hx (by simpa using Real.hasSum_cos (x : ℝ))
  · exact trig_error (e := 1) (by decide) x _ hx (Real.hasSum_sin (x : ℝ))

private theorem atanCoeff_bound (x : ℝ) (hx : |x| ≤ 1 / 2) (j : ℕ) :
    |(-1 : ℝ) ^ j * x ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)| ≤ (1 / 2 : ℝ) ^ j := by
  have hden : (1 : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le (2 * j)))
  calc
    _ = |x| ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ) := by
      simp only [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (show (0 : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) by positivity)]
    _ ≤ |x| ^ (2 * j + 1) := div_le_self (by positivity) hden
    _ ≤ (1 / 2 : ℝ) ^ (2 * j + 1) := pow_le_pow_left₀ (abs_nonneg x) hx _
    _ ≤ (1 / 2 : ℝ) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

private theorem atanApprox_bound (x : ℚ) (hx : |(x : ℝ)| ≤ 1 / 2) (m : ℕ) :
    |(atanApprox x m : ℝ) - Real.arctan (x : ℝ)| ≤ 2 * (1 / 2 : ℝ) ^ m := by
  have hh : ‖(x : ℝ)‖ < 1 := by rw [Real.norm_eq_abs]; linarith
  unfold atanApprox
  push_cast [atanCoeff]
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
    half_tail (Real.hasSum_arctan hh) m (fun j _ => atanCoeff_bound x hx j)

/-- Half-width error bound for the rational π center. -/
theorem piApprox_spec (k : ℕ) : |(piApprox k : ℝ) - Real.pi| ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  have h₁ := atanApprox_bound (1 / 2) (by norm_num) (k + 5)
  have h₂ := atanApprox_bound (1 / 3) (by norm_num) (k + 5)
  have hπ : Real.pi = 4 * (Real.arctan (1 / 2 : ℝ) + Real.arctan (1 / 3 : ℝ)) := by
    have h := Real.arctan_inv_2_add_arctan_inv_3
    rw [← one_div, ← one_div] at h
    linarith
  have hnorm₁ : (((1 / 2 : ℚ) : ℝ)) = (1 / 2 : ℝ) := by norm_num
  have hnorm₂ : (((1 / 3 : ℚ) : ℝ)) = (1 / 3 : ℝ) := by norm_num
  rw [hnorm₁] at h₁
  rw [hnorm₂] at h₂
  unfold piApprox
  push_cast
  rw [hπ, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (4 : ℝ))]
  have hh := abs_add_le
    ((atanApprox (1 / 2) (k + 5) : ℝ) - Real.arctan (1 / 2))
    ((atanApprox (1 / 3) (k + 5) : ℝ) - Real.arctan (1 / 3))
  rw [show k + 5 = (k + 1) + 4 by omega, pow_add] at h₁ h₂
  norm_num at h₁ h₂
  have heq :
      (atanApprox (1 / 2) (k + 5) : ℝ) + (atanApprox (1 / 3) (k + 5) : ℝ) -
        (Real.arctan (1 / 2) + Real.arctan (1 / 3)) =
      ((atanApprox (1 / 2) (k + 5) : ℝ) - Real.arctan (1 / 2)) +
        ((atanApprox (1 / 3) (k + 5) : ℝ) - Real.arctan (1 / 3)) := by ring
  rw [heq]
  linarith

/-- Rational half-width for an enclosure of width two to the minus k. -/
def halfWidth (k : ℕ) : ℚ := (1 / 2 : ℚ) ^ (k + 1)

/-- Form a rational interval around a center. -/
def enclosure (a : ℚ) (k : ℕ) : ℚ × ℚ := (a - halfWidth k, a + halfWidth k)

private theorem enclosure_spec (a : ℚ) (k : ℕ) (x : ℝ)
    (h : |(a : ℝ) - x| ≤ (1 / 2 : ℝ) ^ (k + 1)) :
    ((enclosure a k).1 : ℝ) ≤ x ∧ x ≤ ((enclosure a k).2 : ℝ) ∧
    (enclosure a k).2 - (enclosure a k).1 = (1 / 2 : ℚ) ^ k := by
  have h₁ := (abs_le.mp h).1
  have h₂ := (abs_le.mp h).2
  refine ⟨?_, ?_, ?_⟩
  · simp only [enclosure, halfWidth, Rat.cast_sub, Rat.cast_pow, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat]
    linarith
  · simp only [enclosure, halfWidth, Rat.cast_add, Rat.cast_pow, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat]
    linarith
  · simp only [enclosure, halfWidth, pow_succ]
    ring

/-- Exact-width rational enclosure of sine or cosine on the supplied bounded interval. -/
theorem trigInterval_spec (odd : Bool) (x : ℚ) (B k : ℕ) (hx : |(x : ℝ)| ≤ B) :
    ((enclosure (trigApprox odd x B k) k).1 : ℝ) ≤
      (bif odd then Real.sin (x : ℝ) else Real.cos (x : ℝ)) ∧
    (bif odd then Real.sin (x : ℝ) else Real.cos (x : ℝ)) ≤
      ((enclosure (trigApprox odd x B k) k).2 : ℝ) ∧
    (enclosure (trigApprox odd x B k) k).2 - (enclosure (trigApprox odd x B k) k).1 =
      (1 / 2 : ℚ) ^ k :=
  enclosure_spec _ _ _ (trigApprox_spec odd x B k hx)

/-- Exact-width rational enclosure of π. -/
theorem piInterval_spec (k : ℕ) :
    ((enclosure (piApprox k) k).1 : ℝ) ≤ Real.pi ∧
    Real.pi ≤ ((enclosure (piApprox k) k).2 : ℝ) ∧
    (enclosure (piApprox k) k).2 - (enclosure (piApprox k) k).1 = (1 / 2 : ℚ) ^ k :=
  enclosure_spec _ _ _ (piApprox_spec k)

end PurePrivacy1694.PolyEvalTrig
