module

public import ListDecoding.SpectralDecode
public import ListDecoding.FiniteStagesRuntime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat

/-! Polynomial bit growth through exact rational Jacobi rotations. -/

@[expose] public section

namespace ListDecoding.SpectralDecode

open Matrix Turing.MultiTapeTM
open scoped BigOperators

/-- All matrix entries share an integer multiplier clearing denominators. -/
def IntegralScale {ι κ : Type*} (A : Matrix ι κ ℚ) (D : ℕ) : Prop :=
  ∀ i j, ∃ z : ℤ, (D : ℚ) * A i j = (z : ℚ)

theorem integralScale_one {ι : Type*} [DecidableEq ι] (D : ℕ) :
    IntegralScale (1 : Matrix ι ι ℚ) D := by
  intro i j
  by_cases h : i = j
  · subst j
    exact ⟨D, by simp⟩
  · exact ⟨0, by simp [h]⟩

theorem IntegralScale.transpose {ι κ : Type*} {A : Matrix ι κ ℚ} {D : ℕ}
    (h : IntegralScale A D) : IntegralScale Aᵀ D := fun i j => h j i

theorem IntegralScale.mul {ι κ μ : Type*} [Fintype κ] {A : Matrix ι κ ℚ} {B : Matrix κ μ ℚ}
    {D E : ℕ} (hA : IntegralScale A D) (hB : IntegralScale B E) : IntegralScale (A * B) (D * E) := by
  classical
  intro i j
  choose a ha using hA i
  choose b hb using fun k => hB k j
  refine ⟨∑ k, a k * b k, ?_⟩
  rw [Matrix.mul_apply, Nat.cast_mul, Finset.mul_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Int.cast_mul, ← ha, ← hb]
  ring

theorem IntegralScale.den_dvd {ι κ : Type*} {A : Matrix ι κ ℚ} {D : ℕ}
    (h : IntegralScale A D) (hD : 0 < D) (i : ι) (j : κ) : (A i j).den ∣ D := by
  obtain ⟨z, hz⟩ := h i j
  have hq : A i j = (z : ℚ) / (D : ℚ) := by
    apply (eq_div_iff (by positivity : (D : ℚ) ≠ 0)).2
    simpa only [mul_comm] using hz
  have he : A i j = Rat.divInt z (D : ℤ) := by
    rw [Rat.divInt_eq_div, Int.cast_natCast]
    exact hq
  rw [he, ← Int.natCast_dvd_natCast]
  exact Rat.den_dvd _ _

private theorem bisectedParameter_nat (a b c : ℚ) (p : ℕ) :
    ∃ x : ℕ, x ≤ 2 ^ p ∧ bisectedParameter a b c p = (x : ℚ) / (2 ^ p : ℕ) := by
  have hsign : pivotPolynomial a b c 0 * pivotPolynomial a b c 1 ≤ 0 := by
    rw [(pivotPolynomial_endpoints a b c).1, (pivotPolynomial_endpoints a b c).2]
    nlinarith only [sq_nonneg b]
  obtain ⟨hlo, hmid, hlu, _, _⟩ := bisect_bracket (pivotPolynomial a b c) hsign p
  obtain ⟨x, _, hx, _⟩ := bisect_dyadic (pivotPolynomial a b c) p
  have hB : 0 < (2 : ℚ) ^ p := by positivity
  have hx₀ : 0 ≤ x := by
    rw [hx] at hlo
    have hxQ : (0 : ℚ) ≤ x := by simpa only [zero_mul] using (le_div_iff₀ hB).mp hlo
    exact_mod_cast hxQ
  have hxNat : ((x.toNat : ℕ) : ℚ) = (x : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hx₀
  refine ⟨x.toNat, ?_, ?_⟩
  · have h := hmid.trans hlu
    rw [hx] at h
    have hu := (div_le_iff₀ hB).mp h
    rw [one_mul, ← hxNat] at hu
    exact_mod_cast hu
  · change (bisect (pivotPolynomial a b c) p).1 = _
    rw [hx, hxNat, Nat.cast_pow, Nat.cast_ofNat]

private theorem integralScale_rotation {x B : ℕ} (hB : 0 < B) :
    IntegralScale (rotation ((x : ℚ) / (B : ℚ))) (B ^ 2 + x ^ 2) := by
  have hb : (B : ℚ) ≠ 0 := by positivity
  have hDen : (B : ℚ) ^ 2 + (x : ℚ) ^ 2 ≠ 0 := by positivity
  have hc : (((B ^ 2 + x ^ 2 : ℕ) : ℚ)) * rotationCos ((x : ℚ) / (B : ℚ)) =
      (((B : ℤ) ^ 2 - (x : ℤ) ^ 2 : ℤ) : ℚ) := by
    push_cast
    unfold rotationCos
    rw [div_pow]
    field_simp
  have hs : (((B ^ 2 + x ^ 2 : ℕ) : ℚ)) * rotationSin ((x : ℚ) / (B : ℚ)) =
      (((2 : ℤ) * (B : ℤ) * (x : ℤ) : ℤ) : ℚ) := by
    push_cast
    unfold rotationSin
    rw [div_pow]
    field_simp
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨(B : ℤ) ^ 2 - (x : ℤ) ^ 2, hc⟩
  · refine ⟨-((2 : ℤ) * (B : ℤ) * (x : ℤ)), ?_⟩
    change (↑(B ^ 2 + x ^ 2) : ℚ) * -rotationSin ((x : ℚ) / (B : ℚ)) = _
    rw [mul_neg, hs, Int.cast_neg]
  · exact ⟨2 * (B : ℤ) * (x : ℤ), hs⟩
  · exact ⟨(B : ℤ) ^ 2 - (x : ℤ) ^ 2, hc⟩

private theorem IntegralScale.blockRotation {ι : Type*} [DecidableEq ι] {q : ℚ} {D : ℕ}
    (h : IntegralScale (rotation q) D) : IntegralScale (blockRotation (n := ι) q) D := by
  intro i j
  cases i <;> cases j
  · exact h _ _
  · exact ⟨0, by change (D : ℚ) * 0 = (0 : ℤ); simp⟩
  · exact ⟨0, by change (D : ℚ) * 0 = (0 : ℤ); simp⟩
  · exact integralScale_one D _ _

/-- A selected rotation has a common denominator of at most `2^(2p+1)`.
The bound follows from the dyadic bisection and is uniform in the matrix. -/
theorem selectedRotation_integralScale {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (τ : ℚ) (p : ℕ) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ (2 * p + 1) ∧ IntegralScale (selectedRotation A τ p) D := by
  unfold selectedRotation
  split
  · exact ⟨1, by decide, one_le_pow₀ (by decide), integralScale_one 1⟩
  · rename_i ij _
    split
    · rename_i hne
      split
      · obtain ⟨x, hx, h⟩ := bisectedParameter_nat (A ij.1 ij.1) (A ij.1 ij.2) (A ij.2 ij.2) p
        let B := 2 ^ p
        let D := B ^ 2 + x ^ 2
        have hD : D ≤ 2 ^ (2 * p + 1) := by
          have hh := Nat.pow_le_pow_left hx 2
          change x ^ 2 ≤ B ^ 2 at hh
          rw [pow_succ, show 2 * p = p * 2 by omega, pow_mul]
          change B ^ 2 + x ^ 2 ≤ B ^ 2 * 2
          omega
        refine ⟨D, by positivity, hD, ?_⟩
        rw [h]
        intro i j
        exact (integralScale_rotation (B := B) (x := x) (by positivity)).blockRotation
          ((pivotEquiv ij.1 ij.2 hne).symm i) ((pivotEquiv ij.1 ij.2 hne).symm j)
      · exact ⟨1, by decide, one_le_pow₀ (by decide), integralScale_one 1⟩
    · exact ⟨1, by decide, one_le_pow₀ (by decide), integralScale_one 1⟩

/-- Products of the same rotations accumulate denominator bits linearly in
both precision and the number of iterations. -/
theorem jacobiState_frame_integralScale {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (τ : ℚ) (p N : ℕ) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ ((2 * p + 1) * N) ∧ IntegralScale (jacobiState A τ p N).2 D := by
  induction N with
  | zero => exact ⟨1, by decide, by simp, integralScale_one 1⟩
  | succ N ih =>
    obtain ⟨D, hD, hDle, hU⟩ := ih
    obtain ⟨E, hE, hEle, hG⟩ := selectedRotation_integralScale (jacobiState A τ p N).1 τ p
    refine ⟨D * E, Nat.mul_pos hD hE, ?_, hU.mul hG⟩
    rw [Nat.mul_succ, pow_add]
    exact Nat.mul_le_mul hDle hEle

private theorem abs_le_one_of_orthonormal {d k : ℕ} (U : Matrix (Fin d) (Fin k) ℚ)
    (hU : Uᵀ * U = 1) (i : Fin d) (j : Fin k) : |U i j| ≤ 1 := by
  have hCol : (∑ z, U z j ^ 2) = 1 := by
    have h := congrArg (fun M : Matrix (Fin k) (Fin k) ℚ => M j j) hU
    simpa [Matrix.mul_apply, pow_two] using h
  have hx := Finset.single_le_sum (f := fun z : Fin d => U z j ^ 2)
    (fun z _ => sq_nonneg (U z j)) (Finset.mem_univ i)
  rw [hCol, ← sq_abs] at hx
  exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa using hx)

private theorem rat_num_le_den_of_abs_le_one {q : ℚ} (hq : |q| ≤ 1) : q.num.natAbs ≤ q.den := by
  have hden : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hEq : |q| = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q]
    rw [abs_div, abs_of_nonneg hden.le]
    congr 1
    rw [← Int.cast_abs]
    exact (congrArg (fun z : ℤ => (z : ℚ)) (Int.natCast_natAbs q.num).symm).trans (Int.cast_natCast _)
  rw [hEq, div_le_iff₀ hden, one_mul] at hq
  exact_mod_cast hq

/-- Every entry in the intermediate frame has at most a linear number of
bits in the common denominator exponent. -/
theorem jacobiState_frame_coordinateBits {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (τ : ℚ)
    (p N : ℕ) (i j : Fin d) :
    (encRat ((jacobiState A τ p N).2 i j)).length ≤ 3 * ((2 * p + 1) * N) + 6 := by
  let U := (jacobiState A τ p N).2
  obtain ⟨D, hD, hDle, hDen⟩ := jacobiState_frame_integralScale A τ p N
  have hU : Uᵀ * U = 1 := (jacobiState_orthogonal A τ p N).1
  have hratio := rat_num_le_den_of_abs_le_one (abs_le_one_of_orthonormal U hU i j)
  have hdiv := Nat.le_of_dvd hD (hDen.den_dvd hD i j)
  have h := length_encRat_le (U i j) (hratio.trans (hdiv.trans hDle)) (hdiv.trans hDle)
  rw [Nat.size_pow] at h
  exact h.trans (by omega)

/-- The same coordinate bound applies after retaining only the selected columns. -/
theorem rationalSpectralColumns_coordinateBits {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ)
    (error : ℚ) (r : ℕ) (i : Fin d) (j : Fin (min r d)) :
    let B := 1 + squareEnergy A
    let τ := error / (d : ℚ)
    let p := dyadicBudget (64 * B / τ)
    let N := d ^ 2 * dyadicBudget (B ^ 2 / error ^ 2)
    (encRat (rationalSpectralColumns A error r i j)).length ≤ 3 * ((2 * p + 1) * N) + 6 := by
  intro B τ p N
  let R := jacobiState A τ p N
  change (encRat (R.2 i (topDiagonalIndex R.1 r j))).length ≤ _
  exact jacobiState_frame_coordinateBits A τ p N i (topDiagonalIndex R.1 r j)

end ListDecoding.SpectralDecode
