module

public import ListDecoding.DecoderMomentTransfer
public import Mathlib.Data.Nat.Choose.Sum

/-! A quantitative even-power triangle certificate for a defective moment functional. -/

@[expose] public section

namespace ListDecoding

open MvPolynomial SoS Finset
open scoped BigOperators

noncomputable section

private theorem even_binomial_square_gap {R : Type*} [CommRing R] (a b : R) (s : ℕ) :
    (a + b) ^ (2 * s) + (a - b) ^ (2 * s) - 2 * a ^ (2 * s) =
      ∑ j ∈ (range (2 * s + 1)).filter (fun j => j ≠ 0 ∧ j % 2 = 0),
        2 * ((2 * s).choose j : R) * (a ^ ((2 * s - j) / 2) * b ^ (j / 2)) ^ 2 := by
  rw [add_comm a b, sub_eq_add_neg a b, add_comm a (-b), add_pow, add_pow, ← sum_add_distrib]
  let F := fun j : ℕ => 2 * ((2 * s).choose j : R) *
    (a ^ ((2 * s - j) / 2) * b ^ (j / 2)) ^ 2
  have hterm (j : ℕ) (hj : j ∈ range (2 * s + 1)) :
      (b ^ j * a ^ (2 * s - j) * ((2 * s).choose j : R) +
        (-b) ^ j * a ^ (2 * s - j) * ((2 * s).choose j : R)) =
      if j % 2 = 0 then F j else 0 := by
    have hj' : j ≤ 2 * s := by simpa using hj
    have hb : 2 * (j / 2) + j % 2 = j := by omega
    by_cases he : j % 2 = 0
    · rw [ite_eq_left he]
      have hb' : (j / 2) * 2 = j := by omega
      have ha' : ((2 * s - j) / 2) * 2 = 2 * s - j := by omega
      have hev : Even j := ⟨j / 2, by omega⟩
      rw [hev.neg_pow]
      dsimp [F]
      rw [mul_pow, ← pow_mul, ← pow_mul, ha', hb']
      ring
    · rw [ite_eq_right he]
      have hjodd : j % 2 = 1 := by omega
      have hev : Odd j := ⟨j / 2, by omega⟩
      rw [hev.neg_pow]
      ring
  rw [sum_congr rfl hterm]
  have hzero : ∑ j ∈ range (2 * s + 1), (if j = 0 then F j else 0) = 2 * a ^ (2 * s) := by
    rw [sum_ite_eq', ite_eq_left (by simp)]
    dsimp [F]
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    simp [← pow_mul, Nat.mul_comm s 2]
  have hsplit : ∑ j ∈ range (2 * s + 1), (if j % 2 = 0 then F j else 0) =
      2 * a ^ (2 * s) +
        ∑ j ∈ range (2 * s + 1), (if j ≠ 0 ∧ j % 2 = 0 then F j else 0) := by
    rw [← hzero, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    by_cases hj0 : j = 0
    · subst j
      simp
    · simp [hj0]
  rw [hsplit, add_sub_cancel_left, sum_filter]

/-- An even-power triangle inequality with a coefficient-controlled error. The
functional can already include any desired Boolean selectors. -/
theorem decoder_approximate_triangle {σ : Type*} (F : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (x y : MvPolynomial σ ℝ) (k d : ℕ) {B e : ℝ}
    (hx : x.totalDegree ≤ d) (hy : y.totalDegree ≤ d)
    (hxB : coeffNorm1 x ≤ B) (hyB : coeffNorm1 y ≤ B) (he : 0 ≤ e)
    (hpos : ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ (k + 1) * d →
      -(e * coeffNorm1 p ^ 2) ≤ F (p ^ 2)) :
    F ((x + y) ^ (2 * k + 2)) ≤ (2 : ℝ) ^ (2 * k + 1) *
      (F (x ^ (2 * k + 2)) + F (y ^ (2 * k + 2))) +
      e * (2 : ℝ) ^ (4 * (k + 1)) * B ^ (2 * k + 2) := by
  let s := k + 1
  let a := C (1 / 2 : ℝ) * (x + y)
  let b := C (1 / 2 : ℝ) * (x - y)
  let S := (range (2 * s + 1)).filter (fun j => j ≠ 0 ∧ j % 2 = 0)
  let p := fun j => a ^ ((2 * s - j) / 2) * b ^ (j / 2)
  let c := fun j => 2 * ((2 * s).choose j : ℝ)
  have hB : 0 ≤ B := (coeffNorm1_nonneg x).trans hxB
  have hda : a.totalDegree ≤ d :=
    (totalDegree_C_mul_le _ _).trans ((totalDegree_add _ _).trans (max_le hx hy))
  have hdb : b.totalDegree ≤ d :=
    (totalDegree_C_mul_le _ _).trans ((totalDegree_sub _ _).trans (max_le hx hy))
  have haB : coeffNorm1 a ≤ B := by
    dsimp [a]
    rw [coeffNorm1_C_mul, abs_of_nonneg (by norm_num)]
    linarith only [coeffNorm1_add_le x y, hxB, hyB]
  have hbB : coeffNorm1 b ≤ B := by
    dsimp [b]
    rw [coeffNorm1_C_mul, abs_of_nonneg (by norm_num)]
    linarith only [coeffNorm1_sub_le x y, hxB, hyB]
  have hsum (j : ℕ) (hj : j ∈ S) : (2 * s - j) / 2 + j / 2 = s := by
    obtain ⟨hj, _, heven⟩ := mem_filter.mp hj
    have hj' : j ≤ 2 * s := by simpa using hj
    omega
  have hpd (j : ℕ) (hj : j ∈ S) : (p j).totalDegree ≤ s * d := by
    dsimp [p]
    apply (totalDegree_mul _ _).trans
    have hab := Nat.add_le_add (totalDegree_pow_le_of_le ((2 * s - j) / 2) hda)
      (totalDegree_pow_le_of_le (j / 2) hdb)
    exact hab.trans_eq (by rw [← Nat.add_mul, hsum j hj])
  have hpB (j : ℕ) (hj : j ∈ S) : coeffNorm1 (p j) ≤ B ^ s := by
    refine (coeffNorm1_mul_le_of_le (coeffNorm1_pow_le_of_le haB _) (coeffNorm1_pow_le_of_le hbB _)).trans_eq ?_
    rw [← pow_add, hsum j hj]
  have hlin (r : ℝ) (q : MvPolynomial σ ℝ) : F (C r * q) = r * F q := by
    rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
  have hlow (j : ℕ) (hj : j ∈ S) :
      c j * -(e * B ^ (2 * s)) ≤ F (C (c j) * p j ^ 2) := by
    rw [hlin]
    apply mul_le_mul_of_nonneg_left _ (by dsimp [c]; positivity)
    have hn := pow_le_pow_left₀ (coeffNorm1_nonneg _) (hpB j hj) 2
    rw [← pow_mul, show s * 2 = 2 * s by omega] at hn
    have hp := hpos _ (hpd j hj)
    linarith only [hp, mul_le_mul_of_nonneg_left hn he]
  have hlow' := Finset.sum_le_sum hlow
  rw [← Finset.sum_mul, ← map_sum] at hlow'
  have hcSum : (∑ j ∈ S, c j) ≤ 2 * (2 : ℝ) ^ (2 * s) := by
    dsimp [c]
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      _ ≤ ∑ j ∈ range (2 * s + 1), ((2 * s).choose j : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
      _ = _ := by exact_mod_cast Nat.sum_range_choose (2 * s)
  have hac : a + b = x := by
    dsimp [a, b]
    have hc : (C (1 / 2 : ℝ) : MvPolynomial σ ℝ) * 2 = 1 := by
      rw [← map_ofNat C, ← C_mul]
      norm_num
    linear_combination x * hc
  have hab : a - b = y := by
    dsimp [a, b]
    have hc : (C (1 / 2 : ℝ) : MvPolynomial σ ℝ) * 2 = 1 := by
      rw [← map_ofNat C, ← C_mul]
      norm_num
    linear_combination y * hc
  have hpow : 2 * a ^ (2 * s) =
      C ((2 : ℝ) ^ (2 * k + 1))⁻¹ * (x + y) ^ (2 * s) := by
    dsimp [a, s]
    rw [mul_pow, ← C_pow, ← map_ofNat C, ← mul_assoc, ← C_mul,
      show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ' (1 / 2 : ℝ), ← mul_assoc]
    norm_num
    simp [← map_pow, one_div, inv_pow]
  have heq : (∑ j ∈ S, C (c j) * p j ^ 2) =
      x ^ (2 * s) + y ^ (2 * s) - 2 * a ^ (2 * s) := by
    rw [← hac, ← hab, even_binomial_square_gap]
    apply sum_congr rfl
    intro j hj
    dsimp [c, p]
    rw [map_mul, map_ofNat, C_eq_natCast]
  rw [heq, map_sub, map_add, hpow, hlin] at hlow'
  have hc' := mul_le_mul_of_nonpos_right hcSum (neg_nonpos.mpr (by positivity : 0 ≤ e * B ^ (2 * s)))
  have hmain : ((2 : ℝ) ^ (2 * k + 1))⁻¹ * F ((x + y) ^ (2 * s)) ≤
      F (x ^ (2 * s)) + F (y ^ (2 * s)) + 2 * 2 ^ (2 * s) * e * B ^ (2 * s) := by
    nlinarith only [hlow', hc']
  have hh := mul_le_mul_of_nonneg_left hmain (show 0 ≤ (2 : ℝ) ^ (2 * k + 1) by positivity)
  have hprod : (2 : ℝ) ^ (2 * k + 1) * ((2 : ℝ) ^ (2 * k + 1))⁻¹ = 1 :=
    mul_inv_cancel₀ (by positivity)
  have hpow₂ : (2 : ℝ) ^ (2 * k + 1) * (2 * 2 ^ (2 * s)) = (2 : ℝ) ^ (4 * s) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    dsimp [s]
    omega
  rw [← mul_assoc, hprod, one_mul, mul_add] at hh
  change F ((x + y) ^ (2 * s)) ≤ _ + e * (2 : ℝ) ^ (4 * s) * B ^ (2 * s)
  dsimp [s] at *
  simp only [show 2 * (k + 1) = 2 * k + 2 by omega] at *
  nlinarith only [hh, congrArg (fun y => y * (e * B ^ (2 * k + 2))) hpow₂]

end

end ListDecoding
