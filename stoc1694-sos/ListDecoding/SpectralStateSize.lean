module

public import ListDecoding.SpectralFrameSize
public import SumOfSquaresSolver.Algorithm.Sizes

/-! A polynomial encoding bound for intermediate matrices in exact Jacobi iteration. -/

@[expose] public section

namespace ListDecoding.SpectralDecode

open Matrix Turing.MultiTapeTM
open scoped BigOperators

private theorem matrix_integralScale {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (b : ℕ)
    (hA : ∀ i j, (encRat (A i j)).length ≤ b) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ (d ^ 2 * b) ∧ IntegralScale A D := by
  let D := ∏ ij : Fin d × Fin d, (A ij.1 ij.2).den
  refine ⟨D, Finset.prod_pos (fun _ _ => Rat.den_pos _), ?_, ?_⟩
  · have h (ij : Fin d × Fin d) : (A ij.1 ij.2).den ≤ 2 ^ b := by
      have hd : (A ij.1 ij.2).den ≤ 2 ^ (encRat (A ij.1 ij.2)).length := by
        exact_mod_cast SoS.Solver.Correctness.den_le_two_pow_length (A ij.1 ij.2)
      exact hd.trans (Nat.pow_le_pow_right (by decide) (hA _ _))
    calc
      D ≤ ∏ _ij : Fin d × Fin d, (2 : ℕ) ^ b := Finset.prod_le_prod (fun _ _ => h _)
      _ = _ := by simp [← pow_mul, pow_two, Nat.mul_comm b]
  · intro i j
    have hD : (A i j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ (i, j))
    obtain ⟨m, hm⟩ := hD
    refine ⟨(m : ℤ) * (A i j).num, ?_⟩
    rw [hm, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    have h := Rat.num_div_den (A i j)
    have hp : ((A i j).den : ℚ) ≠ 0 := by exact_mod_cast (Rat.den_nz (A i j))
    rw [div_eq_iff hp] at h
    rw [mul_comm ((A i j).den : ℚ) _, mul_assoc, mul_comm _ (A i j), ← h]

theorem rat_natAbs_num_le_mul_den (q B : ℚ) (h : |q| ≤ B) : (q.num.natAbs : ℚ) ≤ B * q.den := by
  have hden : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hEq : |q| = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    rw [abs_div, abs_of_nonneg hden.le]
    congr 1
    rw [← Int.cast_abs]
    exact (congrArg (fun z : ℤ => (z : ℚ)) (Int.natCast_natAbs q.num).symm).trans (Int.cast_natCast _)
  rw [hEq, div_le_iff₀ hden] at h
  exact h

private theorem abs_mul_entry_le {d : ℕ} {U V : Matrix (Fin d) (Fin d) ℚ} {B C : ℚ}
    (hU : ∀ i j, |U i j| ≤ B) (hV : ∀ i j, |V i j| ≤ C) (hB : 0 ≤ B) (_hC : 0 ≤ C)
    (i j : Fin d) : |(U * V) i j| ≤ d * (B * C) := by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    (∑ k : Fin d, |U i k * V k j|) ≤ ∑ _k : Fin d, B * C :=
      Finset.sum_le_sum (fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (hU i k) (hV k j) (abs_nonneg _) hB)
    _ = _ := by simp

private theorem abs_orthogonal_entry_le {d : ℕ} {U : Matrix (Fin d) (Fin d) ℚ}
    (h : Uᵀ * U = 1) (i j : Fin d) : |U i j| ≤ 1 := by
  have hsum : (∑ k : Fin d, (U k j) ^ 2) = 1 := by
    have hh := congrArg (fun M : Matrix (Fin d) (Fin d) ℚ => M j j) h
    simpa [Matrix.mul_apply, pow_two] using hh
  have hsq := (Finset.single_le_sum (f := fun k : Fin d => (U k j) ^ 2)
    (fun k _ => sq_nonneg (U k j)) (Finset.mem_univ i)).trans_eq hsum
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  simpa only [sq_abs, one_pow] using hsq

/-- A uniform bound on the encoding of each intermediate transformed entry. -/
theorem jacobiState_matrix_coordinateBits {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (τ : ℚ)
    (p N b : ℕ) (hA : ∀ i j, (encRat (A i j)).length ≤ b) (i j : Fin d) :
    (encRat ((jacobiState A τ p N).1 i j)).length ≤
      3 * (d ^ 2 * b + 2 * ((2 * p + 1) * N)) + 2 * (2 * d + b) + 6 := by
  let X := (jacobiState A τ p N).1
  let U := (jacobiState A τ p N).2
  let e := d ^ 2 * b + 2 * ((2 * p + 1) * N)
  let f := 2 * d + b
  obtain ⟨D, hD₀, hD, hInt⟩ := matrix_integralScale A b hA
  obtain ⟨E, hE₀, hE, hFrame⟩ := jacobiState_frame_integralScale A τ p N
  obtain ⟨hU, _, hX⟩ := jacobiState_orthogonal A τ p N
  change X = Uᵀ * A * U at hX
  have hXInt : IntegralScale X (E * D * E) := hX ▸ (hFrame.transpose.mul hInt).mul hFrame
  have hC : E * D * E ≤ 2 ^ e := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul hE hD) hE).trans
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [e]; omega)
  have hxd : (X i j).den ≤ 2 ^ e :=
    (Nat.le_of_dvd (by positivity) (hXInt.den_dvd (by positivity) i j)).trans hC
  have hAabs (a b' : Fin d) : |A a b'| ≤ (2 : ℚ) ^ b := by
    have ha : |A a b'| ≤ (2 : ℚ) ^ (encRat (A a b')).length := by
      exact_mod_cast SoS.Solver.Correctness.abs_le_two_pow_length (A a b')
    exact ha.trans (pow_le_pow_right₀ (by decide) (hA a b'))
  have hu := abs_orthogonal_entry_le hU
  have hut (a b' : Fin d) : |Uᵀ a b'| ≤ 1 := hu b' a
  have ha1 := abs_mul_entry_le hut hAabs zero_le_one (by positivity)
  have ha2 := abs_mul_entry_le ha1 hu (by positivity) zero_le_one i j
  have hdx : (d : ℚ) ≤ 2 ^ d := by
    have hn : ∀ k : ℕ, k + 1 ≤ 2 ^ k := by
      intro k
      induction k with
      | zero => decide
      | succ k ih => rw [pow_succ]; omega
    exact_mod_cast (Nat.le_succ d).trans (hn d)
  have habs : |X i j| ≤ (2 : ℚ) ^ f := by
    rw [hX]
    refine ha2.trans ?_
    simp only [one_mul, mul_one]
    dsimp only [f]
    rw [pow_add, show 2 * d = d * 2 by omega, pow_mul]
    calc
      (d : ℚ) * ((d : ℚ) * (2 : ℚ) ^ b) ≤ 2 ^ d * (2 ^ d * (2 : ℚ) ^ b) :=
        mul_le_mul hdx (mul_le_mul_of_nonneg_right hdx (by positivity)) (by positivity) (by positivity)
      _ = (2 ^ d : ℚ) ^ 2 * (2 : ℚ) ^ b := by ring
  have hnum : (X i j).num.natAbs ≤ 2 ^ (f + e) := by
    have hxq : ((X i j).den : ℚ) ≤ (2 : ℚ) ^ e := by exact_mod_cast hxd
    have hh := (rat_natAbs_num_le_mul_den (X i j) ((2 : ℚ) ^ f) habs).trans
      (mul_le_mul_of_nonneg_left hxq (by positivity))
    rw [← pow_add] at hh
    exact_mod_cast hh
  have h := length_encRat_le (X i j) hnum hxd
  rw [Nat.size_pow, Nat.size_pow] at h
  change (encRat (X i j)).length ≤ 3 * e + 2 * f + 6
  exact h.trans (by omega)

end ListDecoding.SpectralDecode
