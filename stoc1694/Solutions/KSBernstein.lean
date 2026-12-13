import Mathlib

/-!
# Sharp Bernstein exponential bound for submitted Lemma 8.4

Source: “Pure privacy for structured problems in polynomial time”, submitted
STOC 2027 paper 1694, printed page 66 (PDF page 67).  This file proves the
one-coordinate exponential estimate used by the sparse bounded-differences
argument.  It does not assume a concentration theorem.
-/

open CauSeq Finset IsAbsoluteValue

namespace KS1694Bernstein

private theorem complex_exp_remainder {x : ℂ} (hx : ‖x‖ < 3) :
    ‖Complex.exp x - ∑ m ∈ range 2, x ^ m / m.factorial‖ ≤
      ‖x‖ ^ 2 / 2 / (1 - ‖x‖ / 3) := by
  rw [← lim_const (abv := norm) (∑ m ∈ range 2, _),
    Complex.exp, sub_eq_add_neg, ← lim_neg, lim_add, ← Complex.lim_norm]
  refine lim_le (CauSeq.le_of_exists ⟨2, fun j hj => ?_⟩)
  simp_rw [← sub_eq_add_neg]
  change ‖(∑ m ∈ range j, x ^ m / m.factorial) -
    ∑ m ∈ range 2, x ^ m / m.factorial‖ ≤ _
  let k := j - 2
  have hj' : j = 2 + k := (add_tsub_cancel_of_le hj).symm
  rw [hj', sum_range_add_sub_sum_range]
  calc
    ‖∑ i ∈ range k, x ^ (2 + i) / ((2 + i).factorial : ℂ)‖ ≤
        ∑ i ∈ range k, ‖x ^ (2 + i) / ((2 + i).factorial : ℂ)‖ :=
      IsAbsoluteValue.abv_sum _ _ _
    _ = ∑ i ∈ range k, ‖x‖ ^ (2 + i) / ((2 + i).factorial : ℝ) := by
      simp [norm_natCast, Complex.norm_pow]
    _ ≤ ∑ i ∈ range k, ‖x‖ ^ (2 + i) / (2 * (3 : ℝ) ^ i) := by
      apply Finset.sum_le_sum
      intro i hi
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have h := Nat.factorial_mul_pow_le_factorial (m := 2) (n := i)
      norm_num at h ⊢
      exact_mod_cast h
    _ = ‖x‖ ^ 2 / 2 * ∑ i ∈ range k, (‖x‖ / 3) ^ i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [pow_add, div_pow]
      ring
    _ ≤ ‖x‖ ^ 2 / 2 * (1 / (1 - ‖x‖ / 3)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := k)
        (show 0 ≤ ‖x‖ / 3 by positivity) (show ‖x‖ / 3 < 1 by linarith)
      simpa using h
    _ = _ := by simp only [CauSeq.const_apply]; ring

/-- The scalar remainder estimate with the exact Bernstein constant `1/3`. -/
theorem exp_le_quadratic {x s : ℝ} (hs : s < 3) (hx : |x| ≤ s) :
    Real.exp x ≤ 1 + x + x ^ 2 / (2 * (1 - s / 3)) := by
  have hx3 : ‖(x : ℂ)‖ < 3 := by simpa using hx.trans_lt hs
  have h := complex_exp_remainder hx3
  have hreal : |Real.exp x - (1 + x)| ≤ |x| ^ 2 / 2 / (1 - |x| / 3) := by
    norm_cast at h
    simpa [Finset.sum_range_succ] using h
  have hden : 0 < 1 - s / 3 := by linarith
  have hdenx : 0 < 1 - |x| / 3 := by linarith
  have hbound : |x| ^ 2 / 2 / (1 - |x| / 3) ≤
      x ^ 2 / (2 * (1 - s / 3)) := by
    rw [sq_abs, div_div]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have := (le_abs_self (Real.exp x - (1 + x))).trans (hreal.trans hbound)
  linarith

/-- Exact two-point centered Bernoulli MGF, using the sparse variance upper bound `p c²`. -/
theorem bernoulli_mgf_le {p a c θ : ℝ} (hp : p ∈ Set.Icc 0 1)
    (ha : |a| ≤ c) (hθ : 0 ≤ θ) (hθc : θ * c < 3) :
    (1 - p) * Real.exp (θ * p * a) + p * Real.exp (-θ * (1 - p) * a) ≤
      Real.exp (θ ^ 2 * p * c ^ 2 / (2 * (1 - θ * c / 3))) := by
  have hc : 0 ≤ c := (abs_nonneg a).trans ha
  have hp0 := hp.1
  have hp1 := hp.2
  have hp' : 0 ≤ 1 - p := by linarith
  have ha2 : a ^ 2 ≤ c ^ 2 := by
    simpa using (sq_le_sq₀ (abs_nonneg a) hc).2 ha
  have hxa : |θ * p * a| ≤ θ * c := by
    rw [abs_mul, abs_mul, abs_of_nonneg hθ, abs_of_nonneg hp0]
    calc
      θ * p * |a| ≤ θ * p * c := mul_le_mul_of_nonneg_left ha (mul_nonneg hθ hp0)
      _ ≤ θ * c := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          mul_le_mul_of_nonneg_left hp1 (mul_nonneg hθ hc)
  have hxb : |-θ * (1 - p) * a| ≤ θ * c := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hθ, abs_of_nonneg hp']
    calc
      θ * (1 - p) * |a| ≤ θ * (1 - p) * c :=
        mul_le_mul_of_nonneg_left ha (mul_nonneg hθ hp')
      _ ≤ θ * c := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          mul_le_mul_of_nonneg_left (show 1 - p ≤ 1 by linarith) (mul_nonneg hθ hc)
  have he0 := exp_le_quadratic hθc hxa
  have he1 := exp_le_quadratic hθc hxb
  have hden : 0 < 2 * (1 - θ * c / 3) := by linarith
  have hv : p * (1 - p) * a ^ 2 ≤ p * c ^ 2 := by
    calc
      p * (1 - p) * a ^ 2 ≤ p * a ^ 2 := by nlinarith [sq_nonneg a, sq_nonneg p]
      _ ≤ p * c ^ 2 := mul_le_mul_of_nonneg_left ha2 hp0
  calc
    _ ≤ (1 - p) * (1 + θ * p * a + (θ * p * a) ^ 2 / (2 * (1 - θ * c / 3))) +
        p * (1 + -θ * (1 - p) * a + (-θ * (1 - p) * a) ^ 2 / (2 * (1 - θ * c / 3))) :=
      add_le_add (mul_le_mul_of_nonneg_left he0 hp') (mul_le_mul_of_nonneg_left he1 hp0)
    _ = 1 + θ ^ 2 * (p * (1 - p) * a ^ 2) / (2 * (1 - θ * c / 3)) := by ring
    _ ≤ 1 + θ ^ 2 * (p * c ^ 2) / (2 * (1 - θ * c / 3)) := by gcongr
    _ ≤ _ := by
      simpa [mul_assoc, add_comm] using
        (Real.add_one_le_exp (θ ^ 2 * (p * c ^ 2) / (2 * (1 - θ * c / 3))))

end KS1694Bernstein
