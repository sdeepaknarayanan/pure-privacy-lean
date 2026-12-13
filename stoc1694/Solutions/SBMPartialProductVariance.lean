import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

set_option autoImplicit false

open scoped BigOperators

namespace PurePrivacy1694.SBMPartial.ProductVariance

variable {k : ℕ}

/-- The probability of one bit, parameterized by the probability of `true`. -/
noncomputable def bitMass (s : ℝ) (b : Bool) : ℝ :=
  if b then s else 1 - s

/-- Product weight at a vertex of a cell. -/
noncomputable def mass (s : Fin k → ℝ) (b : Fin k → Bool) : ℝ :=
  ∏ i, bitMass (s i) (b i)

noncomputable def expect (s : Fin k → ℝ) (f : (Fin k → Bool) → ℝ) : ℝ :=
  ∑ b, mass s b * f b

noncomputable def variance (s : Fin k → ℝ) (f : (Fin k → Bool) → ℝ) : ℝ :=
  expect s (fun b => f b ^ 2) - expect s f ^ 2

noncomputable def diff (f : (Fin k → Bool) → ℝ) (i : Fin k) (b : Fin k → Bool) : ℝ :=
  f (Function.update b i true) - f (Function.update b i false)

private theorem mass_nonneg (s : Fin k → ℝ) (hs : ∀ i, s i ∈ Set.Icc (0 : ℝ) 1)
    (b : Fin k → Bool) : 0 ≤ mass s b := by
  apply Finset.prod_nonneg
  intro i _
  unfold bitMass
  split_ifs
  · exact (hs i).1
  · exact sub_nonneg.mpr (hs i).2

private theorem expect_cons (s : Fin (k + 1) → ℝ) (f : (Fin (k + 1) → Bool) → ℝ) :
    expect s f =
      s 0 * expect (s ∘ Fin.succ) (fun b => f (Fin.cons true b)) +
      (1 - s 0) * expect (s ∘ Fin.succ) (fun b => f (Fin.cons false b)) := by
  conv_lhs => rw [expect, ← (Fin.consEquiv (fun _ : Fin (k + 1) => Bool)).sum_comp
    (fun b => mass s b * f b), Fintype.sum_prod_type, Fintype.sum_bool]
  unfold expect mass
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Function.comp_apply, bitMass, Bool.false_eq_true, if_true, if_false]
  have hcons (a : Bool) (b : Fin k → Bool) :
      (Fin.consEquiv (fun _ : Fin (k + 1) => Bool)) (a, b) = Fin.cons a b := rfl
  simp only [hcons, Finset.mul_sum, mul_assoc]

theorem expect_one (s : Fin k → ℝ) : expect s (fun _ => 1) = 1 := by
  induction k with
  | zero => simp [expect, mass]
  | succ k ih =>
      rw [expect_cons, ih]
      ring

private theorem expect_sub (s : Fin k → ℝ) (f g : (Fin k → Bool) → ℝ) :
    expect s (fun b => f b - g b) = expect s f - expect s g := by
  simp [expect, mul_sub, Finset.sum_sub_distrib]

private theorem expect_sq_le (s : Fin k → ℝ) (hs : ∀ i, s i ∈ Set.Icc (0 : ℝ) 1)
    (f : (Fin k → Bool) → ℝ) :
    expect s f ^ 2 ≤ expect s (fun b => f b ^ 2) := by
  let a := fun b => Real.sqrt (mass s b)
  have ha (b : Fin k → Bool) : a b ^ 2 = mass s b := Real.sq_sqrt (mass_nonneg s hs b)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun b => a b * f b)
  have hcross (b : Fin k → Bool) : a b * (a b * f b) = mass s b * f b := by
    rw [← mul_assoc, ← pow_two, ha]
  have hcross' (b : Fin k → Bool) : (a b * f b) ^ 2 = mass s b * f b ^ 2 := by
    rw [mul_pow, ha]
  simp_rw [hcross, hcross', ha] at h
  have hsum : ∑ b, mass s b = 1 := by
    simpa only [expect, mul_one] using expect_one s
  rw [hsum, one_mul] at h
  exact h

private theorem variance_cons (s : Fin (k + 1) → ℝ) (f : (Fin (k + 1) → Bool) → ℝ) :
    variance s f =
      s 0 * variance (s ∘ Fin.succ) (fun b => f (Fin.cons true b)) +
      (1 - s 0) * variance (s ∘ Fin.succ) (fun b => f (Fin.cons false b)) +
      s 0 * (1 - s 0) *
        (expect (s ∘ Fin.succ) (fun b => f (Fin.cons true b)) -
          expect (s ∘ Fin.succ) (fun b => f (Fin.cons false b))) ^ 2 := by
  unfold variance
  rw [expect_cons s (fun b => f b ^ 2), expect_cons s f]
  ring

private theorem expect_diff_zero (s : Fin (k + 1) → ℝ) (f : (Fin (k + 1) → Bool) → ℝ) :
    expect s (fun b => diff f 0 b ^ 2) =
      expect (s ∘ Fin.succ) (fun b => (f (Fin.cons true b) - f (Fin.cons false b)) ^ 2) := by
  rw [expect_cons]
  simp only [diff, Fin.update_cons_zero]
  ring

private theorem expect_diff_succ (s : Fin (k + 1) → ℝ) (f : (Fin (k + 1) → Bool) → ℝ) (i : Fin k) :
    expect s (fun b => diff f i.succ b ^ 2) =
      s 0 * expect (s ∘ Fin.succ) (fun b => diff (fun z => f (Fin.cons true z)) i b ^ 2) +
      (1 - s 0) * expect (s ∘ Fin.succ) (fun b => diff (fun z => f (Fin.cons false z)) i b ^ 2) := by
  rw [expect_cons]
  simp only [diff, ← Fin.cons_update]

/-- Tensorization of variance on a product of independent Bernoulli bits.
The expectation of each edge difference integrates all coordinates. The
updated coordinate contributes total weight one. -/
theorem variance_le (s : Fin k → ℝ) (hs : ∀ i, s i ∈ Set.Icc (0 : ℝ) 1)
    (f : (Fin k → Bool) → ℝ) :
    variance s f ≤ ∑ i, s i * (1 - s i) * expect s (fun b => diff f i b ^ 2) := by
  induction k with
  | zero => simp [variance, expect, mass]
  | succ k ih =>
      let s' := s ∘ Fin.succ
      let f₁ := fun b => f (Fin.cons true b)
      let f₀ := fun b => f (Fin.cons false b)
      have h₁ := ih s' (fun i => hs i.succ) f₁
      have h₀ := ih s' (fun i => hs i.succ) f₀
      have hp := (hs 0).1
      have hq := sub_nonneg.mpr (hs 0).2
      have hcross : (expect s' f₁ - expect s' f₀) ^ 2 ≤
          expect s' (fun b => (f₁ b - f₀ b) ^ 2) := by
        rw [← expect_sub s' f₁ f₀]
        exact expect_sq_le s' (fun i => hs i.succ) _
      rw [variance_cons, Fin.sum_univ_succ, expect_diff_zero]
      simp_rw [expect_diff_succ]
      calc
        _ ≤
            s 0 * (∑ i, s' i * (1 - s' i) * expect s' (fun b => diff f₁ i b ^ 2)) +
            (1 - s 0) * (∑ i, s' i * (1 - s' i) * expect s' (fun b => diff f₀ i b ^ 2)) +
            s 0 * (1 - s 0) * expect s' (fun b => (f₁ b - f₀ b) ^ 2) :=
          add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left h₁ hp) (mul_le_mul_of_nonneg_left h₀ hq))
            (mul_le_mul_of_nonneg_left hcross (mul_nonneg hp hq))
        _ = _ := by
          simp only [s', f₁, f₀, Function.comp_apply]
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          have hc (a b c d : ℝ) : a * (b * c * d) = b * c * (a * d) := by ring
          simp_rw [hc]
          ring

end PurePrivacy1694.SBMPartial.ProductVariance
