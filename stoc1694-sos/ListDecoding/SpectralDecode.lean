module

public import MaxCut.Recovery
public import SumOfSquares.PseudoExpectation
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Nat.Size
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Rational plane rotations for approximate spectral decoding

Algorithm A.48 (`alg:approxdecoding`) requires exactly orthonormal rational columns.
The rotations here use rational points on the unit circle, so conjugation introduces
no orthogonality error. A sign bracket for the pivot gives a rational rotation
without computing an eigenvector or dividing by an eigenvalue gap.
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace ListDecoding.SpectralDecode

/-- Cosine of the rational plane rotation parametrized by `q`. -/
def rotationCos (q : ℚ) : ℚ := (1 - q ^ 2) / (1 + q ^ 2)

/-- Sine of the rational plane rotation parametrized by `q`. -/
def rotationSin (q : ℚ) : ℚ := 2 * q / (1 + q ^ 2)

theorem rotation_unit (q : ℚ) : rotationCos q ^ 2 + rotationSin q ^ 2 = 1 := by
  have h : 1 + q ^ 2 ≠ 0 := by positivity
  unfold rotationCos rotationSin
  field_simp
  ring

/-- A two-coordinate rational Givens rotation. -/
def rotation (q : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![rotationCos q, -rotationSin q; rotationSin q, rotationCos q]

theorem rotation_transpose_mul (q : ℚ) : (rotation q)ᵀ * rotation q = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith only [rotation_unit q]

theorem rotation_mul_transpose (q : ℚ) : rotation q * (rotation q)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith only [rotation_unit q]

/-- The symmetric block selected for the Jacobi pivot. -/
def symmetricBlock (a b d : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := !![a, b; b, d]

/-- The new off-diagonal entry after rational conjugation of the pivot block. -/
def pivotValue (a b d q : ℚ) : ℚ :=
  b * (rotationCos q ^ 2 - rotationSin q ^ 2) + (d - a) * rotationCos q * rotationSin q

theorem rotation_pivot (a b d q : ℚ) :
    ((rotation q)ᵀ * symmetricBlock a b d * rotation q) 0 1 = pivotValue a b d q := by
  simp [rotation, symmetricBlock, pivotValue, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Clearing the positive denominator yields a polynomial for exact comparison. -/
def pivotPolynomial (a b d q : ℚ) : ℚ :=
  b * (q ^ 4 - 6 * q ^ 2 + 1) + 2 * (d - a) * (q - q ^ 3)

theorem pivotPolynomial_eq (a b d q : ℚ) :
    pivotPolynomial a b d q = (1 + q ^ 2) ^ 2 * pivotValue a b d q := by
  have h : 1 + q ^ 2 ≠ 0 := by positivity
  unfold pivotPolynomial pivotValue rotationCos rotationSin
  field_simp
  ring

theorem pivotPolynomial_endpoints (a b d : ℚ) :
    pivotPolynomial a b d 0 = b ∧ pivotPolynomial a b d 1 = -(4 * b) := by
  constructor
  · simp [pivotPolynomial]
  · simp [pivotPolynomial]
    ring

/-- Apply the rational rotation to the first two coordinates, leaving the others fixed. -/
def blockRotation {n : Type*} [DecidableEq n] (q : ℚ) : Matrix (Fin 2 ⊕ n) (Fin 2 ⊕ n) ℚ :=
  Matrix.fromBlocks (rotation q) 0 0 1

theorem blockRotation_transpose_mul {n : Type*} [Fintype n] [DecidableEq n] (q : ℚ) :
    (blockRotation (n := n) q)ᵀ * blockRotation q = 1 := by
  simp [blockRotation, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    rotation_transpose_mul]

theorem blockRotation_mul_transpose {n : Type*} [Fintype n] [DecidableEq n] (q : ℚ) :
    blockRotation (n := n) q * (blockRotation q)ᵀ = 1 := by
  simp [blockRotation, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    rotation_mul_transpose]

/-- Conjugation rotates the pivot block and preserves the block on untouched coordinates. -/
theorem block_conjugation {n : Type*} [Fintype n] [DecidableEq n] (q : ℚ)
    (A : Matrix (Fin 2) (Fin 2) ℚ) (B : Matrix (Fin 2) n ℚ) (C : Matrix n (Fin 2) ℚ)
    (D : Matrix n n ℚ) :
    (blockRotation q)ᵀ * Matrix.fromBlocks A B C D * blockRotation q =
      Matrix.fromBlocks ((rotation q)ᵀ * A * rotation q) ((rotation q)ᵀ * B)
        (C * rotation q) D := by
  simp [blockRotation, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]

/-- Squared Frobenius norm, computed with exact rational arithmetic. -/
def squareEnergy {n : Type*} [Fintype n] (A : Matrix n n ℚ) : ℚ :=
  ∑ i, ∑ j, A i j ^ 2

/-- Squared contribution of the diagonal to the Frobenius norm. -/
def diagonalEnergy {n : Type*} [Fintype n] (A : Matrix n n ℚ) : ℚ :=
  ∑ i, A i i ^ 2

/-- Squared Frobenius norm of the off-diagonal part. -/
def offDiagonalEnergy {n : Type*} [Fintype n] (A : Matrix n n ℚ) : ℚ :=
  squareEnergy A - diagonalEnergy A

theorem offDiagonalEnergy_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℚ) :
    offDiagonalEnergy A = ∑ i, ∑ j, if j = i then 0 else A i j ^ 2 := by
  rw [offDiagonalEnergy, squareEnergy, diagonalEnergy, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [ite_true, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  rw [ite_eq_right (Finset.ne_of_mem_erase hj)]

theorem squareEnergy_eq_trace {n : Type*} [Fintype n] (A : Matrix n n ℚ) :
    squareEnergy A = Matrix.trace (A * Aᵀ) := by
  simp [squareEnergy, Matrix.trace, Matrix.mul_apply, sq]

theorem squareEnergy_conjugation {n : Type*} [Fintype n] [DecidableEq n]
    (A R : Matrix n n ℚ) (hR : R * Rᵀ = 1) :
    squareEnergy (Rᵀ * A * R) = squareEnergy A := by
  rw [squareEnergy_eq_trace, squareEnergy_eq_trace, transpose_mul, transpose_mul,
    transpose_transpose]
  have heq : Rᵀ * A * R * (Rᵀ * (Aᵀ * R)) = Rᵀ * (A * Aᵀ) * R := by
    calc
      _ = Rᵀ * A * (R * Rᵀ) * Aᵀ * R := by noncomm_ring
      _ = _ := by rw [hR, Matrix.mul_one, Matrix.mul_assoc Rᵀ A Aᵀ]
  rw [heq, Matrix.mul_assoc Rᵀ (A * Aᵀ) R, Matrix.trace_mul_comm Rᵀ,
    Matrix.mul_assoc _ R Rᵀ, hR, Matrix.mul_one]

private theorem diagonalEnergy_fromBlocks {n : Type*} [Fintype n]
    (A : Matrix (Fin 2) (Fin 2) ℚ) (B : Matrix (Fin 2) n ℚ) (C : Matrix n (Fin 2) ℚ)
    (D : Matrix n n ℚ) :
    diagonalEnergy (Matrix.fromBlocks A B C D) = diagonalEnergy A + diagonalEnergy D := by
  simp [diagonalEnergy, Fintype.sum_sum_type]

private theorem offDiagonalEnergy_two (A : Matrix (Fin 2) (Fin 2) ℚ) (hA : A.IsSymm) :
    offDiagonalEnergy A = 2 * A 0 1 ^ 2 := by
  have hs : A 1 0 = A 0 1 := congr_fun₂ hA.eq 0 1
  rw [offDiagonalEnergy_eq_sum]
  simp [Fin.sum_univ_two, hs]
  ring

/-- Exact off-diagonal energy change. The off-diagonal blocks can be arbitrary because
    their squared norms are conserved by the rotations of their rows and columns. -/
theorem block_energy_change {n : Type*} [Fintype n] [DecidableEq n] (q : ℚ)
    (A : Matrix (Fin 2) (Fin 2) ℚ) (B : Matrix (Fin 2) n ℚ) (C : Matrix n (Fin 2) ℚ)
    (D : Matrix n n ℚ) (hA : A.IsSymm) :
    let G := blockRotation (n := n) q
    let X := Matrix.fromBlocks A B C D
    offDiagonalEnergy (Gᵀ * X * G) = offDiagonalEnergy X - 2 * A 0 1 ^ 2 +
      2 * (((rotation q)ᵀ * A * rotation q) 0 1) ^ 2 := by
  dsimp only
  let G := blockRotation (n := n) q
  let X := Matrix.fromBlocks A B C D
  let H := rotation q
  have hfull := squareEnergy_conjugation X G (blockRotation_mul_transpose q)
  have hpart := squareEnergy_conjugation A H (rotation_mul_transpose q)
  have hsymm : (Hᵀ * A * H).IsSymm := by
    unfold Matrix.IsSymm
    rw [transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]
  have hab := offDiagonalEnergy_two A hA
  have hrot := offDiagonalEnergy_two (Hᵀ * A * H) hsymm
  have hdiag : diagonalEnergy (Gᵀ * X * G) = diagonalEnergy (Hᵀ * A * H) + diagonalEnergy D := by
    dsimp only [G, X, H]
    rw [block_conjugation, diagonalEnergy_fromBlocks]
  change offDiagonalEnergy (Gᵀ * X * G) = offDiagonalEnergy X - 2 * A 0 1 ^ 2 +
    2 * ((Hᵀ * A * H) 0 1) ^ 2
  unfold offDiagonalEnergy at hab hrot ⊢
  rw [hfull, hdiag, show diagonalEnergy X = diagonalEnergy A + diagonalEnergy D from
    diagonalEnergy_fromBlocks A B C D]
  linarith only [hpart, hab, hrot]

/-- One exact dyadic sign-bisection step, storing the two endpoints of the bracket. -/
def bisectStep (f : ℚ → ℚ) (p : ℚ × ℚ) : ℚ × ℚ :=
  let mid := (p.1 + p.2) / 2
  if f p.1 * f mid ≤ 0 then (p.1, mid) else (mid, p.2)

theorem bisectStep_bracket (f : ℚ → ℚ) (p : ℚ × ℚ)
    (hp : 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 ∧ f p.1 * f p.2 ≤ 0) :
    let p' := bisectStep f p
    0 ≤ p'.1 ∧ p'.1 ≤ p'.2 ∧ p'.2 ≤ 1 ∧ f p'.1 * f p'.2 ≤ 0 ∧
      p'.2 - p'.1 = (p.2 - p.1) / 2 := by
  obtain ⟨hlo, hle, hhi, hs⟩ := hp
  dsimp only [bisectStep]
  split
  next h =>
    exact ⟨hlo, by linarith, by linarith, h, by ring⟩
  next h =>
    refine ⟨by linarith, by linarith, hhi, ?_, by ring⟩
    rcases (mul_pos_iff.mp (lt_of_not_ge h)) with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have hz : f p.2 ≤ 0 := by
        rcases mul_nonpos_iff.mp hs with ⟨_, hz⟩ | ⟨hz, _⟩ <;> linarith
      exact mul_nonpos_of_nonneg_of_nonpos hy.le hz
    · have hz : 0 ≤ f p.2 := by
        rcases mul_nonpos_iff.mp hs with ⟨hz, _⟩ | ⟨_, hz⟩ <;> linarith
      exact mul_nonpos_of_nonpos_of_nonneg hy.le hz

/-- A bounded run from the rational endpoints `0` and `1`. -/
def bisect (f : ℚ → ℚ) : ℕ → ℚ × ℚ
  | 0 => (0, 1)
  | steps + 1 => bisectStep f (bisect f steps)

theorem bisect_bracket (f : ℚ → ℚ) (h : f 0 * f 1 ≤ 0) (steps : ℕ) :
    let p := bisect f steps
    0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 1 ∧ f p.1 * f p.2 ≤ 0 ∧
      p.2 - p.1 = (1 / 2 : ℚ) ^ steps := by
  induction steps with
  | zero => simp [bisect, h]
  | succ steps ih =>
    obtain ⟨hlo, hle, hhi, hs, hwidth⟩ := ih
    obtain ⟨hlo', hle', hhi', hs', hw'⟩ := bisectStep_bracket f _ ⟨hlo, hle, hhi, hs⟩
    refine ⟨hlo', hle', hhi', hs', ?_⟩
    rw [bisect, hw', hwidth, pow_succ]
    ring

/-- Both stored endpoints use a common dyadic denominator and therefore only one
    additional denominator bit at each iteration. -/
theorem bisect_dyadic (f : ℚ → ℚ) (steps : ℕ) :
    ∃ lo hi : ℤ, (bisect f steps).1 = (lo : ℚ) / (2 : ℚ) ^ steps ∧
      (bisect f steps).2 = (hi : ℚ) / (2 : ℚ) ^ steps := by
  induction steps with
  | zero => exact ⟨0, 1, by simp [bisect]⟩
  | succ steps h =>
    obtain ⟨lo, hi, hlo, hhi⟩ := h
    rw [bisect, bisectStep]
    dsimp only
    split
    · refine ⟨2 * lo, lo + hi, ?_, ?_⟩
      · rw [hlo, pow_succ]
        push_cast
        field_simp
      · rw [hlo, hhi, pow_succ]
        push_cast
        ring
    · refine ⟨lo + hi, 2 * hi, ?_, ?_⟩
      · rw [hlo, hhi, pow_succ]
        push_cast
        ring
      · rw [hhi, pow_succ]
        push_cast
        field_simp

private theorem pow_sub_le {x y : ℚ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (k : ℕ) :
    0 ≤ y ^ k - x ^ k ∧ y ^ k - x ^ k ≤ (k : ℚ) * (y - x) := by
  have hy0 := hx.trans hxy
  have hx1 := hxy.trans hy
  constructor
  · exact sub_nonneg.mpr (pow_le_pow_left₀ hx hxy _)
  induction k with
  | zero => simp
  | succ k hk =>
    have h₀ : 0 ≤ y ^ k - x ^ k := sub_nonneg.mpr (pow_le_pow_left₀ hx hxy _)
    have h₁ : y * (y ^ k - x ^ k) ≤ y ^ k - x ^ k := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hy h₀
    have h₂ : (y - x) * x ^ k ≤ y - x := by
      have hpower : x ^ k ≤ 1 := by
        simpa using pow_le_pow_left₀ hx hx1 k
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hpower (sub_nonneg.mpr hxy)
    rw [pow_succ, pow_succ, Nat.cast_succ]
    nlinarith only [h₁, h₂, hk]

/-- A polynomial Lipschitz bound on the fixed dyadic search interval. -/
theorem pivotPolynomial_lipschitz (a b d : ℚ) {x y : ℚ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    |pivotPolynomial a b d y - pivotPolynomial a b d x| ≤
      (16 * |b| + 8 * |d - a|) * (y - x) := by
  obtain ⟨h2, h2'⟩ := pow_sub_le hx hxy hy 2
  obtain ⟨h3, h3'⟩ := pow_sub_le hx hxy hy 3
  obtain ⟨h4, h4'⟩ := pow_sub_le hx hxy hy 4
  norm_num at h2' h3' h4'
  let u := (y ^ 4 - x ^ 4) - 6 * (y ^ 2 - x ^ 2)
  let v := (y - x) - (y ^ 3 - x ^ 3)
  have hu : |u| ≤ 16 * (y - x) := by
    unfold u
    have htriangle := abs_add_le (y ^ 4 - x ^ 4) (-(6 * (y ^ 2 - x ^ 2)))
    rw [abs_neg, abs_of_nonneg h4, abs_of_nonneg (mul_nonneg (by norm_num) h2),
      ← sub_eq_add_neg] at htriangle
    linarith
  have hv : |v| ≤ 4 * (y - x) := by
    unfold v
    have htriangle := abs_add_le (y - x) (-(y ^ 3 - x ^ 3))
    rw [abs_neg, abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg h3,
      ← sub_eq_add_neg] at htriangle
    linarith
  have hdiff : pivotPolynomial a b d y - pivotPolynomial a b d x = b * u + 2 * (d - a) * v := by
    unfold pivotPolynomial u v
    ring
  rw [hdiff]
  calc
    _ ≤ |b * u| + |2 * (d - a) * v| := abs_add_le _ _
    _ = |b| * |u| + (2 * |d - a|) * |v| := by simp [abs_mul]
    _ ≤ |b| * (16 * (y - x)) + (2 * |d - a|) * (4 * (y - x)) :=
      add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hv (by positivity))
    _ = _ := by ring

private theorem abs_left_le_abs_sub_of_mul_nonpos {x y : ℚ} (h : x * y ≤ 0) :
    |x| ≤ |y - x| := by
  rcases mul_nonpos_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [abs_of_nonneg hx, abs_of_nonpos (sub_nonpos.mpr (hy.trans hx))]
    linarith
  · rw [abs_of_nonpos hx, abs_of_nonneg (sub_nonneg.mpr (hx.trans hy))]
    linarith

/-- Rational bounded-time choice of the plane-rotation parameter. -/
def bisectedParameter (a b d : ℚ) (steps : ℕ) : ℚ :=
  (bisect (pivotPolynomial a b d) steps).1

/-- Uniform precision bound without any nonzero pivot or eigengap assumption. -/
theorem pivot_residual_le (a b d : ℚ) (steps : ℕ) :
    |pivotValue a b d (bisectedParameter a b d steps)| ≤
      (16 * |b| + 8 * |d - a|) * (1 / 2 : ℚ) ^ steps := by
  have hsign : pivotPolynomial a b d 0 * pivotPolynomial a b d 1 ≤ 0 := by
    rw [(pivotPolynomial_endpoints a b d).1, (pivotPolynomial_endpoints a b d).2]
    nlinarith only [sq_nonneg b]
  let p := bisect (pivotPolynomial a b d) steps
  obtain ⟨hlo, hle, hhi, hs, hwidth⟩ := bisect_bracket _ hsign steps
  change 0 ≤ p.1 at hlo
  change p.1 ≤ p.2 at hle
  change p.2 ≤ 1 at hhi
  change pivotPolynomial a b d p.1 * pivotPolynomial a b d p.2 ≤ 0 at hs
  change p.2 - p.1 = (1 / 2 : ℚ) ^ steps at hwidth
  have hres := (abs_left_le_abs_sub_of_mul_nonpos hs).trans
    (pivotPolynomial_lipschitz a b d hlo hle hhi)
  rw [hwidth, pivotPolynomial_eq a b d p.1, abs_mul,
    abs_of_nonneg (sq_nonneg (1 + p.1 ^ 2))] at hres
  have hden : 1 ≤ (1 + p.1 ^ 2) ^ 2 := by
    have h : 1 ≤ 1 + p.1 ^ 2 := by linarith only [sq_nonneg p.1]
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one h 2
  have hlores : |pivotValue a b d p.1| ≤ (1 + p.1 ^ 2) ^ 2 * |pivotValue a b d p.1| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hden
      (abs_nonneg (pivotValue a b d p.1))
  change |pivotValue a b d p.1| ≤ _
  exact hlores.trans hres

/-- Bounding every off-diagonal entry bounds the total squared off-diagonal energy. -/
theorem offDiagonalEnergy_le {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℚ)
    {b : ℚ} (hmax : ∀ i j, j ≠ i → |A i j| ≤ b) :
    offDiagonalEnergy A ≤ (Fintype.card n : ℚ) ^ 2 * b ^ 2 := by
  rw [offDiagonalEnergy_eq_sum]
  calc
    _ ≤ ∑ _i : n, ∑ _j : n, b ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases h : j = i
      · rw [ite_eq_left h]
        positivity
      · rw [ite_eq_right h, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hmax i j h) _
    _ = _ := by simp [nsmul_eq_mul]; ring

private theorem symmetricBlock_isSymm (a b d : ℚ) : (symmetricBlock a b d).IsSymm := by
  unfold Matrix.IsSymm
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symmetricBlock]

/-- A bisection at a maximal pivot removes at least a `1 / D²` fraction of squared
    off-diagonal energy when its certified residual is at most half the pivot size. -/
theorem bisected_rotation_contract {n : Type*} [Fintype n] [DecidableEq n] (a b d : ℚ)
    (B : Matrix (Fin 2) n ℚ) (C : Matrix n (Fin 2) ℚ) (D : Matrix n n ℚ) (steps : ℕ)
    (hprecision : (16 * |b| + 8 * |d - a|) * (1 / 2 : ℚ) ^ steps ≤ |b| / 2)
    (hmax : let X := Matrix.fromBlocks (symmetricBlock a b d) B C D
      ∀ i j, j ≠ i → |X i j| ≤ |b|) :
    let X := Matrix.fromBlocks (symmetricBlock a b d) B C D
    let G := blockRotation (n := n) (bisectedParameter a b d steps)
    offDiagonalEnergy (Gᵀ * X * G) ≤
      (1 - 1 / (Fintype.card (Fin 2 ⊕ n) : ℚ) ^ 2) * offDiagonalEnergy X := by
  let X := Matrix.fromBlocks (symmetricBlock a b d) B C D
  let q := bisectedParameter a b d steps
  let N := (Fintype.card (Fin 2 ⊕ n) : ℚ) ^ 2
  have hN : 0 < N := by
    unfold N
    positivity
  have hE := offDiagonalEnergy_le X hmax
  rw [sq_abs] at hE
  have hratio : offDiagonalEnergy X / N ≤ b ^ 2 :=
    (div_le_iff₀ hN).2 (by simpa only [N, mul_comm] using hE)
  have hres : |pivotValue a b d q| ≤ |b| / 2 :=
    (pivot_residual_le a b d steps).trans hprecision
  have hs := pow_le_pow_left₀ (abs_nonneg _) hres 2
  rw [sq_abs] at hs
  rw [show (|b| / 2) ^ 2 = b ^ 2 / 4 by rw [div_pow, sq_abs]; norm_num] at hs
  have hbb : 0 ≤ b ^ 2 := sq_nonneg b
  have hchange := block_energy_change q (symmetricBlock a b d) B C D
    (symmetricBlock_isSymm a b d)
  have heq : (symmetricBlock a b d) 0 1 = b := by simp [symmetricBlock]
  change offDiagonalEnergy ((blockRotation q)ᵀ * X * blockRotation q) ≤
    (1 - 1 / N) * offDiagonalEnergy X
  change offDiagonalEnergy ((blockRotation q)ᵀ * X * blockRotation q) =
    offDiagonalEnergy X - 2 * (symmetricBlock a b d) 0 1 ^ 2 +
      2 * (((rotation q)ᵀ * symmetricBlock a b d * rotation q) 0 1) ^ 2 at hchange
  rw [hchange, heq, rotation_pivot, sub_mul, one_mul, one_div, ← div_eq_inv_mul]
  nlinarith only [hs, hbb, hratio]

/-- Scan the off-diagonal coordinates in a fixed, public order. -/
def offDiagonalPairs (d : ℕ) : List (Fin d × Fin d) :=
  ((List.finRange d).flatMap fun i => (List.finRange d).map fun j => (i, j)).filter
    fun p => decide (p.1 ≠ p.2)

private theorem mem_offDiagonalPairs {d : ℕ} (p : Fin d × Fin d) :
    p ∈ offDiagonalPairs d ↔ p.1 ≠ p.2 := by
  rcases p with ⟨i, j⟩
  simp [offDiagonalPairs, List.mem_flatMap, List.mem_map]

/-- Return a maximal absolute off-diagonal entry, or `none` when there are no such entries. -/
def selectPivot {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) : Option (Fin d × Fin d) :=
  (offDiagonalPairs d).argmax fun p => |A p.1 p.2|

theorem selectPivot_max {d : ℕ} {A : Matrix (Fin d) (Fin d) ℚ} {p : Fin d × Fin d}
    (h : selectPivot A = some p) :
    p.1 ≠ p.2 ∧ ∀ i j, j ≠ i → |A i j| ≤ |A p.1 p.2| := by
  let f : Fin d × Fin d → ℚ := fun ij => |A ij.1 ij.2|
  have hp : p ∈ (offDiagonalPairs d).argmax f := h
  have hmem : p ∈ offDiagonalPairs d := List.argmax_mem (f := f) hp
  refine ⟨(mem_offDiagonalPairs p).1 hmem, ?_⟩
  intro i j hij
  change f (i, j) ≤ f p
  exact List.le_of_mem_argmax (f := f) (l := offDiagonalPairs d) (a := (i, j)) (m := p)
    ((mem_offDiagonalPairs (i, j)).2 hij.symm) hp

private theorem selectPivot_none {d : ℕ} {A : Matrix (Fin d) (Fin d) ℚ}
    (h : selectPivot A = none) (i j : Fin d) : i = j := by
  rw [selectPivot, List.argmax_eq_none] at h
  by_contra! hij
  have hm := (mem_offDiagonalPairs (i, j)).2 hij
  simp [h] at hm

/-- The unchanged coordinates, indexed by their original positions. -/
abbrev OutsidePivot {d : ℕ} (i j : Fin d) := {p : Fin d // p ≠ i ∧ p ≠ j}

/-- Put arbitrary selected distinct coordinates in front of the unchanged coordinates. -/
def pivotEquiv {d : ℕ} (i j : Fin d) (h : i ≠ j) : (Fin 2 ⊕ OutsidePivot i j) ≃ Fin d where
  toFun
    | .inl k => if k = 0 then i else j
    | .inr p => p.1
  invFun k :=
    if hi : k = i then .inl 0
    else if hj : k = j then .inl 1
    else .inr ⟨k, hi, hj⟩
  left_inv := by
    rintro (k | p)
    · fin_cases k <;> simp [h.symm]
    · simp [p.2.1, p.2.2]
  right_inv := by
    intro k
    by_cases hi : k = i
    · simp [hi]
    · by_cases hj : k = j
      · simp [hj, h.symm]
      · simp [hi, hj]

private theorem pull_mul {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    (A B : Matrix n n ℚ) : (A * B).submatrix e e = A.submatrix e e * B.submatrix e e :=
  (Matrix.submatrix_mul_equiv A B e e e).symm

private theorem pull_transpose {m n : Type*} (e : m ≃ n) (A : Matrix n n ℚ) :
    Aᵀ.submatrix e e = (A.submatrix e e)ᵀ := rfl

private theorem push_pull {m n : Type*} (e : m ≃ n) (A : Matrix m m ℚ) :
    (A.submatrix e.symm e.symm).submatrix e e = A := by
  ext i j
  simp

private theorem pull_injective {m n : Type*} (e : m ≃ n) :
    Function.Injective (fun A : Matrix n n ℚ => A.submatrix e e) := by
  intro A B h
  ext i j
  simpa using congr_fun₂ h (e.symm i) (e.symm j)

private theorem offDiagonalEnergy_pull {m n : Type*} [Fintype m] [Fintype n]
    (e : m ≃ n) (A : Matrix n n ℚ) : offDiagonalEnergy (A.submatrix e e) = offDiagonalEnergy A := by
  simp only [offDiagonalEnergy, squareEnergy, diagonalEnergy, Matrix.submatrix_apply]
  have hrow (i : m) : (∑ j : m, A (e i) (e j) ^ 2) = ∑ j : n, A (e i) j ^ 2 :=
    e.sum_comp (fun j => A (e i) j ^ 2)
  simp_rw [hrow]
  rw [e.sum_comp (fun i => ∑ j : n, A i j ^ 2), e.sum_comp (fun i => A i i ^ 2)]

/-- Embed a plane rotation at its selected indices in the original coordinate order. -/
def pivotRotation {d : ℕ} (i j : Fin d) (h : i ≠ j) (q : ℚ) : Matrix (Fin d) (Fin d) ℚ :=
  let e := pivotEquiv i j h
  (blockRotation q).submatrix e.symm e.symm

private theorem pivotRotation_orthogonal {d : ℕ} (i j : Fin d) (h : i ≠ j) (q : ℚ) :
    let G := pivotRotation i j h q
    Gᵀ * G = 1 ∧ G * Gᵀ = 1 := by
  dsimp only
  let e := pivotEquiv i j h
  have hpush : (pivotRotation i j h q).submatrix e e = blockRotation q := push_pull e _
  constructor
  · apply pull_injective e
    dsimp only
    rw [pull_mul, pull_transpose, hpush, blockRotation_transpose_mul, Matrix.submatrix_one_equiv]
  · apply pull_injective e
    dsimp only
    rw [pull_mul, pull_transpose, hpush, blockRotation_mul_transpose, Matrix.submatrix_one_equiv]

private theorem pull_toBlocks₁₁ {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (hA : A.IsSymm)
    (i j : Fin d) (h : i ≠ j) :
    let e := pivotEquiv i j h
    Matrix.toBlocks₁₁ (A.submatrix e e) = symmetricBlock (A i i) (A i j) (A j j) := by
  have hs : A j i = A i j := congr_fun₂ hA.eq i j
  dsimp only
  ext x y
  fin_cases x <;> fin_cases y <;> simp [Matrix.toBlocks₁₁, pivotEquiv, symmetricBlock, hs]

private theorem pivotRotation_contract {d : ℕ} {A : Matrix (Fin d) (Fin d) ℚ} (hA : A.IsSymm)
    {i j : Fin d} (hij : i ≠ j) (steps : ℕ)
    (hprecision : (16 * |A i j| + 8 * |A j j - A i i|) * (1 / 2 : ℚ) ^ steps ≤ |A i j| / 2)
    (hmax : ∀ x y, y ≠ x → |A x y| ≤ |A i j|) :
    let G := pivotRotation i j hij (bisectedParameter (A i i) (A i j) (A j j) steps)
    offDiagonalEnergy (Gᵀ * A * G) ≤ (1 - 1 / (d : ℚ) ^ 2) * offDiagonalEnergy A := by
  let e := pivotEquiv i j hij
  let q := bisectedParameter (A i i) (A i j) (A j j) steps
  let X := A.submatrix e e
  let G := pivotRotation i j hij q
  have hpull : G.submatrix e e = blockRotation q := push_pull e _
  have hconj : (Gᵀ * A * G).submatrix e e = (blockRotation q)ᵀ * X * blockRotation q := by
    rw [pull_mul, pull_mul, pull_transpose, hpull]
  have hblocks : fromBlocks (symmetricBlock (A i i) (A i j) (A j j))
      X.toBlocks₁₂ X.toBlocks₂₁ X.toBlocks₂₂ = X := by
    rw [← pull_toBlocks₁₁ A hA i j hij, Matrix.fromBlocks_toBlocks]
  have hlocal : ∀ x y, y ≠ x → |X x y| ≤ |A i j| := fun x y hne =>
    hmax (e x) (e y) (fun he => hne (e.injective he))
  have hres := bisected_rotation_contract (A i i) (A i j) (A j j)
    X.toBlocks₁₂ X.toBlocks₂₁ X.toBlocks₂₂ steps hprecision (by simpa [hblocks] using hlocal)
  dsimp only at hres
  change offDiagonalEnergy (Gᵀ * A * G) ≤ _
  rw [hblocks, Fintype.card_congr e, Fintype.card_fin] at hres
  rw [← offDiagonalEnergy_pull e (Gᵀ * A * G), hconj, ← offDiagonalEnergy_pull e A]
  exact hres

/-- A rotation at the maximal pivot, with an identity step if the pivot is within tolerance. -/
def selectedRotation {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (τ : ℚ) (precision : ℕ) :
    Matrix (Fin d) (Fin d) ℚ :=
  match selectPivot A with
  | none => 1
  | some p =>
    if hneq : p.1 ≠ p.2 then
      if τ < |A p.1 p.2| then
        pivotRotation p.1 p.2 hneq
          (bisectedParameter (A p.1 p.1) (A p.1 p.2) (A p.2 p.2) precision)
      else 1
    else 1

theorem selectedRotation_orthogonal {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (τ : ℚ)
    (precision : ℕ) :
    let G := selectedRotation A τ precision
    Gᵀ * G = 1 ∧ G * Gᵀ = 1 := by
  cases h : selectPivot A with
  | none => simp [selectedRotation, h]
  | some p =>
    have hneq := (selectPivot_max h).1
    by_cases ht : τ < |A p.1 p.2|
    · simpa [selectedRotation, h, hneq, ht] using
        pivotRotation_orthogonal p.1 p.2 hneq
          (bisectedParameter (A p.1 p.1) (A p.1 p.2) (A p.2 p.2) precision)
    · simp [selectedRotation, h, hneq, ht]

private theorem abs_entry_le_of_energy {n : Type*} [Fintype n] (A : Matrix n n ℚ)
    {B : ℚ} (hB : 0 ≤ B) (hE : squareEnergy A ≤ B ^ 2) (i j : n) : |A i j| ≤ B := by
  have hp : A i j ^ 2 ≤ ∑ z : n, A i z ^ 2 :=
    Finset.single_le_sum (fun z _ => sq_nonneg (A i z)) (Finset.mem_univ j)
  have hq : (∑ z : n, A i z ^ 2) ≤ squareEnergy A :=
    Finset.single_le_sum (fun x _ => Finset.sum_nonneg (fun z _ => sq_nonneg (A x z)))
      (Finset.mem_univ i)
  have ht : |A i j| ^ 2 ≤ B ^ 2 := by rw [sq_abs]; exact hp.trans (hq.trans hE)
  by_contra! h
  exact (not_lt_of_ge ht) (pow_lt_pow_left₀ h hB (by decide))

private theorem selectedRotation_energy {d : ℕ} {A : Matrix (Fin d) (Fin d) ℚ}
    (hA : A.IsSymm) {B τ : ℚ} (hB : 0 ≤ B) (hE : squareEnergy A ≤ B ^ 2)
    (precision : ℕ) (hp : 32 * B * (1 / 2 : ℚ) ^ precision ≤ τ / 2) :
    let G := selectedRotation A τ precision
    offDiagonalEnergy (Gᵀ * A * G) ≤
      max ((d : ℚ) ^ 2 * τ ^ 2) ((1 - 1 / (d : ℚ) ^ 2) * offDiagonalEnergy A) := by
  cases h : selectPivot A with
  | none =>
    have hz : offDiagonalEnergy A = 0 := by
      rw [offDiagonalEnergy_eq_sum]
      have hterm (i j : Fin d) : (if j = i then 0 else A i j ^ 2) = 0 :=
        ite_eq_left (selectPivot_none h j i)
      simp only [hterm, Finset.sum_const_zero]
    simp [selectedRotation, h, hz]
  | some p =>
    obtain ⟨hneq, hmax⟩ := selectPivot_max h
    by_cases ht : τ < |A p.1 p.2|
    · have hent := abs_entry_le_of_energy A hB hE
      have hd := abs_sub_le (A p.2 p.2) 0 (A p.1 p.1)
      simp only [sub_zero, zero_sub, abs_neg] at hd
      have hcoef : 16 * |A p.1 p.2| + 8 * |A p.2 p.2 - A p.1 p.1| ≤ 32 * B := by
        linarith only [hent p.1 p.2, hent p.1 p.1, hent p.2 p.2, hd]
      have hprec : (16 * |A p.1 p.2| + 8 * |A p.2 p.2 - A p.1 p.1|) *
          (1 / 2 : ℚ) ^ precision ≤ |A p.1 p.2| / 2 :=
        (mul_le_mul_of_nonneg_right hcoef (by positivity)).trans (hp.trans (by linarith))
      exact (by simpa [selectedRotation, h, hneq, ht] using
        (pivotRotation_contract hA hneq precision hprec hmax).trans (le_max_right _ _))
    · have hbound : offDiagonalEnergy A ≤ (d : ℚ) ^ 2 * τ ^ 2 := by
        simpa only [Fintype.card_fin] using
          offDiagonalEnergy_le A (fun i j hij => (hmax i j hij).trans (le_of_not_gt ht))
      simpa [selectedRotation, h, hneq, ht] using hbound.trans (le_max_left _ _)

/-- The transformed matrix and the accumulated rational orthogonal frame after a fixed
    number of Jacobi steps. -/
def jacobiState {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (τ : ℚ) (precision : ℕ) :
    ℕ → Matrix (Fin d) (Fin d) ℚ × Matrix (Fin d) (Fin d) ℚ
  | 0 => (A, 1)
  | steps + 1 =>
    let (X, U) := jacobiState A τ precision steps
    let G := selectedRotation X τ precision
    (Gᵀ * X * G, U * G)

/-- Every finite run is an exact rational orthogonal change of basis. -/
theorem jacobiState_orthogonal {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (τ : ℚ)
    (precision steps : ℕ) :
    let (X, U) := jacobiState A τ precision steps
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ X = Uᵀ * A * U := by
  induction steps with
  | zero => simp [jacobiState]
  | succ steps ih =>
    obtain ⟨hleft, hright, hX⟩ := ih
    let X := (jacobiState A τ precision steps).1
    let U := (jacobiState A τ precision steps).2
    let G := selectedRotation X τ precision
    obtain ⟨hg₁, hg₂⟩ := selectedRotation_orthogonal X τ precision
    change (U * G)ᵀ * (U * G) = 1 ∧ (U * G) * (U * G)ᵀ = 1 ∧
      Gᵀ * X * G = (U * G)ᵀ * A * (U * G)
    change Uᵀ * U = 1 at hleft
    change U * Uᵀ = 1 at hright
    change X = Uᵀ * A * U at hX
    change Gᵀ * G = 1 at hg₁
    change G * Gᵀ = 1 at hg₂
    simp only [transpose_mul]
    constructor
    · calc Gᵀ * Uᵀ * (U * G) = Gᵀ * (Uᵀ * U) * G := by noncomm_ring
        _ = _ := by rw [hleft, Matrix.mul_one, hg₁]
    constructor
    · calc U * G * (Gᵀ * Uᵀ) = U * (G * Gᵀ) * Uᵀ := by noncomm_ring
        _ = _ := by rw [hg₂, Matrix.mul_one, hright]
    · rw [hX]
      noncomm_ring

private theorem jacobiDecay_nonneg {d : ℕ} (hd : 0 < d) : 0 ≤ 1 - 1 / (d : ℚ) ^ 2 := by
  have hd₁ : (1 : ℚ) ≤ d := by exact_mod_cast Nat.succ_le_of_lt hd
  have hs : (1 : ℚ) ≤ (d : ℚ) ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hd₁ 2
  exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).2 (by simpa only [one_mul] using hs))

/-- After `steps` rotations, either the stopping threshold bounds the squared residual or
    the initial residual has contracted by the geometric factor in every step. -/
theorem jacobiState_energy {d : ℕ} (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℚ) (hA : A.IsSymm)
    {B τ : ℚ} (hB : 0 ≤ B) (hE : squareEnergy A ≤ B ^ 2) (precision : ℕ)
    (hp : 32 * B * (1 / 2 : ℚ) ^ precision ≤ τ / 2) (steps : ℕ) :
    offDiagonalEnergy (jacobiState A τ precision steps).1 ≤
      max ((d : ℚ) ^ 2 * τ ^ 2) ((1 - 1 / (d : ℚ) ^ 2) ^ steps * offDiagonalEnergy A) := by
  let T : ℚ := (d : ℚ) ^ 2 * τ ^ 2
  let q : ℚ := 1 - 1 / (d : ℚ) ^ 2
  have hq₀ : 0 ≤ q := jacobiDecay_nonneg hd
  have hq₁ : q ≤ 1 := sub_le_self _ (by positivity)
  have hT : 0 ≤ T := by unfold T; positivity
  change offDiagonalEnergy (jacobiState A τ precision steps).1 ≤
    max T (q ^ steps * offDiagonalEnergy A)
  induction steps with
  | zero => simpa only [jacobiState, pow_zero, one_mul] using le_max_right T (offDiagonalEnergy A)
  | succ steps ih =>
    let X := (jacobiState A τ precision steps).1
    let U := (jacobiState A τ precision steps).2
    let G := selectedRotation X τ precision
    obtain ⟨_, hU, hX⟩ := jacobiState_orthogonal A τ precision steps
    change U * Uᵀ = 1 at hU
    change X = Uᵀ * A * U at hX
    have hsym : X.IsSymm := by
      rw [hX, Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, hA.eq,
        Matrix.mul_assoc]
    have hcur : squareEnergy X ≤ B ^ 2 := by rw [hX, squareEnergy_conjugation A U hU]; exact hE
    change offDiagonalEnergy X ≤ max T (q ^ steps * offDiagonalEnergy A) at ih
    change offDiagonalEnergy (Gᵀ * X * G) ≤ _
    calc
      _ ≤ max T (q * offDiagonalEnergy X) := selectedRotation_energy hsym hB hcur precision hp
      _ ≤ max T (q * max T (q ^ steps * offDiagonalEnergy A)) :=
        max_le_max le_rfl (mul_le_mul_of_nonneg_left ih hq₀)
      _ ≤ _ := by
        apply max_le (le_max_left _ _)
        rcases le_total T (q ^ steps * offDiagonalEnergy A) with h | h
        · rw [max_eq_right h]
          have hmul : q * (q ^ steps * offDiagonalEnergy A) =
              q ^ (steps + 1) * offDiagonalEnergy A := by rw [pow_succ]; ring
          rw [hmul]
          exact le_max_right _ _
        · rw [max_eq_left h]
          have hsmall : q * T ≤ T := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hq₁ hT
          exact hsmall.trans (le_max_left _ _)

private theorem decay_block_le_half {m : ℕ} (hm : 0 < m) :
    (1 - 1 / (m : ℚ)) ^ m ≤ 1 / 2 := by
  have hm₀ : (0 : ℚ) < m := by exact_mod_cast hm
  have hm₁ : (1 : ℚ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt hm
  let v := (1 : ℚ) / m
  have hv₀ : 0 ≤ v := by unfold v; positivity
  have hv₁ : v ≤ 1 := (div_le_iff₀ hm₀).2 (by simpa only [one_mul] using hm₁)
  have hq : 1 - v ≤ (1 + v)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ (by positivity)).2
    nlinarith only [sq_nonneg v]
  have hBern := one_add_mul_le_pow (show -(2 : ℚ) ≤ v by linarith) m
  have hmV : (m : ℚ) * v = 1 := by
    unfold v
    rw [one_div, mul_inv_cancel₀ hm₀.ne']
  rw [hmV] at hBern
  change (1 - v) ^ m ≤ _
  calc
    _ ≤ ((1 + v)⁻¹) ^ m := pow_le_pow_left₀ (sub_nonneg.mpr hv₁) hq m
    _ = ((1 + v) ^ m)⁻¹ := inv_pow _ _
    _ ≤ (1 + 1 : ℚ)⁻¹ := inv_anti₀ (by norm_num) hBern
    _ = _ := by norm_num

/-- In `d² * rounds` rational steps the second term is at most `2^(-rounds)` times the
    initial squared off-diagonal residual. -/
theorem jacobiState_energy_dyadic {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℚ) (hA : A.IsSymm) {B τ : ℚ} (hB : 0 ≤ B)
    (hE : squareEnergy A ≤ B ^ 2) (precision : ℕ)
    (hp : 32 * B * (1 / 2 : ℚ) ^ precision ≤ τ / 2) (rounds : ℕ) :
    offDiagonalEnergy (jacobiState A τ precision (d ^ 2 * rounds)).1 ≤
      max ((d : ℚ) ^ 2 * τ ^ 2) ((1 / 2 : ℚ) ^ rounds * offDiagonalEnergy A) := by
  have hblock : (1 - 1 / (d : ℚ) ^ 2) ^ (d ^ 2 : ℕ) ≤ 1 / 2 := by
    have hcast : ((d ^ 2 : ℕ) : ℚ) = (d : ℚ) ^ 2 := by exact_mod_cast rfl
    rw [← hcast]
    exact decay_block_le_half (m := d ^ 2) (by positivity)
  have hdecay : (1 - 1 / (d : ℚ) ^ 2) ^ (d ^ 2 * rounds) ≤ (1 / 2 : ℚ) ^ rounds := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (jacobiDecay_nonneg hd) _) hblock rounds
  have hnonneg : 0 ≤ offDiagonalEnergy A := by rw [offDiagonalEnergy_eq_sum]; positivity
  exact (jacobiState_energy hd A hA hB hE precision hp _).trans
    (max_le_max le_rfl (mul_le_mul_of_nonneg_right hdecay hnonneg))

/-- The binary length of the numerator is an executable conservative dyadic budget. -/
def dyadicBudget (q : ℚ) : ℕ := q.num.natAbs.size

private theorem rat_lt_dyadicBudget (q : ℚ) (hq : 0 ≤ q) : q < (2 : ℚ) ^ dyadicBudget q := by
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hd₁ : (1 : ℚ) ≤ q.den := by exact_mod_cast Nat.succ_le_of_lt q.den_pos
  have hl : q ≤ (q.num.natAbs : ℚ) := calc
    q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    _ ≤ (q.num : ℚ) := (div_le_iff₀ hd).2
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hd₁ (by exact_mod_cast hn))
    _ = _ := by
      have heq : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hn
      simpa only [Int.cast_natCast] using congrArg (fun x : ℤ => (x : ℚ)) heq.symm
  have hsize : (q.num.natAbs : ℚ) < (2 : ℚ) ^ dyadicBudget q := by
    exact_mod_cast Nat.lt_size_self q.num.natAbs
  exact hl.trans_lt hsize

/-- A rational approximate diagonalization with an input-determined schedule. The result
    stores the transformed matrix and the exact orthogonal frame. -/
def rationalDiagonalize {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (error : ℚ) :
    Matrix (Fin d) (Fin d) ℚ × Matrix (Fin d) (Fin d) ℚ :=
  let B := 1 + squareEnergy A
  let τ := error / (d : ℚ)
  let precision := dyadicBudget (64 * B / τ)
  let rounds := dyadicBudget (B ^ 2 / error ^ 2)
  jacobiState A τ precision (d ^ 2 * rounds)

/-- The exact similarity and prescribed squared residual for rational diagonalization. -/
theorem rationalDiagonalize_correct {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℚ) (hA : A.IsSymm) {error : ℚ} (herror : 0 < error) :
    let (X, U) := rationalDiagonalize A error
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ X = Uᵀ * A * U ∧ offDiagonalEnergy X ≤ error ^ 2 := by
  let B := 1 + squareEnergy A
  let τ := error / (d : ℚ)
  let precision := dyadicBudget (64 * B / τ)
  let rounds := dyadicBudget (B ^ 2 / error ^ 2)
  have hA₀ : 0 ≤ squareEnergy A := by unfold squareEnergy; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hd₀ : (0 : ℚ) < d := by exact_mod_cast hd
  have hτ : 0 < τ := div_pos herror hd₀
  have hE : squareEnergy A ≤ B ^ 2 := by
    unfold B
    nlinarith only [hA₀, sq_nonneg (squareEnergy A)]
  have htail : offDiagonalEnergy A ≤ B ^ 2 := by
    have hdiag : 0 ≤ diagonalEnergy A := by unfold diagonalEnergy; positivity
    unfold offDiagonalEnergy
    exact (sub_le_self _ hdiag).trans hE
  have hprec : 32 * B * (1 / 2 : ℚ) ^ precision ≤ τ / 2 := by
    have hp := rat_lt_dyadicBudget (64 * B / τ) (by positivity)
    change 64 * B / τ < (2 : ℚ) ^ precision at hp
    have hmul := (div_lt_iff₀ hτ).1 hp
    rw [div_pow, one_pow, mul_one_div]
    apply (div_le_iff₀ (by positivity)).2
    linarith only [hmul]
  have hdecay : (1 / 2 : ℚ) ^ rounds * offDiagonalEnergy A ≤ error ^ 2 := by
    have hr := rat_lt_dyadicBudget (B ^ 2 / error ^ 2) (by positivity)
    change B ^ 2 / error ^ 2 < (2 : ℚ) ^ rounds at hr
    have hmul := (div_lt_iff₀ (sq_pos_of_pos herror)).1 hr
    rw [div_pow, one_pow, one_div, ← div_eq_inv_mul]
    apply (div_le_iff₀ (by positivity)).2
    exact htail.trans (by simpa only [mul_comm] using hmul.le)
  have heq : (d : ℚ) ^ 2 * τ ^ 2 = error ^ 2 := by
    unfold τ
    rw [div_pow]
    field_simp
  obtain ⟨hU₁, hU₂, hsim⟩ := jacobiState_orthogonal A τ precision (d ^ 2 * rounds)
  refine ⟨hU₁, hU₂, hsim, ?_⟩
  change offDiagonalEnergy (jacobiState A τ precision (d ^ 2 * rounds)).1 ≤ _
  exact (jacobiState_energy_dyadic hd A hA hB hE precision hprec rounds).trans
    (max_le heq.le hdecay)

/-- The selected coordinates, ordered by decreasing diagonal entry. The public order
    of `Fin d` determines the starting list for the stable sort. -/
def topDiagonalIndices {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (r : ℕ) : List (Fin d) :=
  ((List.finRange d).mergeSort fun i j => decide (A j j ≤ A i i)).take r

theorem topDiagonalIndices_length {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (r : ℕ) :
    (topDiagonalIndices A r).length = min r d := by
  simp only [topDiagonalIndices, List.length_take, (List.mergeSort_perm _ _).length_eq,
    List.length_finRange]

theorem topDiagonalIndices_nodup {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (r : ℕ) :
    (topDiagonalIndices A r).Nodup := by
  unfold topDiagonalIndices
  exact (List.take_sublist _ _).nodup
    ((List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_finRange d))

theorem topDiagonalIndices_order {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (r : ℕ)
    {i j : Fin d} (hi : i ∈ topDiagonalIndices A r) (hj : j ∉ topDiagonalIndices A r) :
    A j j ≤ A i i := by
  let cmp : Fin d → Fin d → Bool := fun x y => decide (A y y ≤ A x x)
  let L := (List.finRange d).mergeSort cmp
  have hsort : L.Pairwise (fun i j => cmp i j = true) := by
    apply List.pairwise_mergeSort
    · intro x y z hxy hyz
      simpa [cmp] using (of_decide_eq_true hyz).trans (of_decide_eq_true hxy)
    · intro x y
      simpa [cmp] using le_total (A y y) (A x x)
  change i ∈ L.take r at hi
  change j ∉ L.take r at hj
  obtain ⟨a, ha, hei⟩ := List.mem_take_iff_getElem.mp hi
  have hjL : j ∈ L := (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_finRange j)
  obtain ⟨b, hb, hej⟩ := List.getElem_of_mem hjL
  have hble : min r L.length ≤ b := le_of_not_gt fun hb' =>
    hj (List.mem_take_iff_getElem.mpr ⟨b, hb', hej⟩)
  have ha' : a < L.length := ha.trans_le (Nat.min_le_right _ _)
  have hz := List.pairwise_iff_getElem.mp hsort a b ha' hb (ha.trans_le hble)
  rw [hei, hej] at hz
  exact of_decide_eq_true hz

private theorem topDiagonalIndices_cut {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (r : ℕ) :
    let s := (topDiagonalIndices A r).toFinset
    ∃ cut : ℚ, (∀ i ∈ s, cut ≤ A i i) ∧ ∀ j ∉ s, A j j ≤ cut := by
  let s := (topDiagonalIndices A r).toFinset
  let selected := s.image fun i => A i i
  change ∃ cut : ℚ, (∀ i ∈ s, cut ≤ A i i) ∧ ∀ j ∉ s, A j j ≤ cut
  by_cases hs : s.Nonempty
  · have hn : selected.Nonempty := Finset.image_nonempty.mpr hs
    refine ⟨selected.min' hn,
      fun i hi => Finset.min'_le selected _ (Finset.mem_image_of_mem _ hi), ?_⟩
    intro j hj
    refine Finset.le_min' selected hn _ fun y hy => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    exact topDiagonalIndices_order A r (List.mem_toFinset.mp hi)
      (fun h => hj (List.mem_toFinset.mpr h))
  · let all := Finset.univ.image fun i : Fin d => A i i
    by_cases hall : all.Nonempty
    · refine ⟨all.max' hall, fun i hi => (hs ⟨i, hi⟩).elim, fun j _ => ?_⟩
      exact Finset.le_max' all _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    · exact ⟨0, fun i hi => (hs ⟨i, hi⟩).elim,
        fun j _ => (hall ⟨A j j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩).elim⟩

/-- Index the selected list by its prescribed length. -/
def topDiagonalIndex {d : ℕ} (X : Matrix (Fin d) (Fin d) ℚ) (r : ℕ)
    (i : Fin (min r d)) : Fin d :=
  (topDiagonalIndices X r)[i.val]'(by
    rw [topDiagonalIndices_length]
    exact i.isLt)

private theorem topDiagonalIndex_injective {d : ℕ} (X : Matrix (Fin d) (Fin d) ℚ) (r : ℕ) :
    Function.Injective (topDiagonalIndex X r) := by
  intro i j hij
  apply Fin.ext
  exact (List.Nodup.getElem_inj (topDiagonalIndices_nodup X r)).mp hij

private theorem topDiagonalIndex_image {d : ℕ} (X : Matrix (Fin d) (Fin d) ℚ) (r : ℕ) :
    Finset.univ.image (topDiagonalIndex X r) = (topDiagonalIndices X r).toFinset := by
  ext i
  rw [Finset.mem_image, List.mem_toFinset, List.mem_iff_getElem]
  constructor
  · rintro ⟨j, -, hj⟩
    exact ⟨j.val, by rw [topDiagonalIndices_length]; exact j.isLt, hj⟩
  · rintro ⟨j, hj, heq⟩
    exact ⟨⟨j, by rw [← topDiagonalIndices_length X r]; exact hj⟩, Finset.mem_univ _, heq⟩

/-- Exact rational columns from the selected coordinate frame. -/
def rationalSpectralColumns {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (error : ℚ) (r : ℕ) :
    Matrix (Fin d) (Fin (min r d)) ℚ :=
  let (X, U) := rationalDiagonalize A error
  U.submatrix id (topDiagonalIndex X r)

/-- Extracting the selected columns preserves exact rational orthonormality. -/
theorem rationalSpectralColumns_orthonormal {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℚ) (hA : A.IsSymm) {error : ℚ} (herror : 0 < error) (r : ℕ) :
    (rationalSpectralColumns A error r)ᵀ * rationalSpectralColumns A error r = 1 := by
  let R := rationalDiagonalize A error
  let index := topDiagonalIndex R.1 r
  have hU : R.2ᵀ * R.2 = 1 := (rationalDiagonalize_correct hd A hA herror).1
  ext i j
  have h := congr_fun₂ hU (index i) (index j)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h ⊢
  simpa [rationalSpectralColumns, R, index, Function.Injective.eq_iff (topDiagonalIndex_injective R.1 r)]
    using h

theorem rationalSpectralColumns_trace {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℚ) (hA : A.IsSymm) {error : ℚ} (herror : 0 < error) (r : ℕ) :
    let X := (rationalDiagonalize A error).1
    let V := rationalSpectralColumns A error r
    Matrix.trace (Vᵀ * A * V) = ∑ i ∈ (topDiagonalIndices X r).toFinset, X i i := by
  let X := (rationalDiagonalize A error).1
  let U := (rationalDiagonalize A error).2
  let V := rationalSpectralColumns A error r
  let index := topDiagonalIndex X r
  have hsim : X = Uᵀ * A * U := (rationalDiagonalize_correct hd A hA herror).2.2.1
  change Matrix.trace (Vᵀ * A * V) = ∑ i ∈ (topDiagonalIndices X r).toFinset, X i i
  rw [← topDiagonalIndex_image, Finset.sum_image (fun i _ j _ h => topDiagonalIndex_injective X r h)]
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    (Vᵀ * A * V).diag i = (Uᵀ * A * U) (index i) (index i) := by
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rfl
    _ = X (index i) (index i) := congr_fun₂ hsim.symm _ _

/-- Selecting the largest diagonal entries maximizes the diagonal part of the trace
    among all weights in `[0, 1]` with the same sum. `cut` may be any separating value,
    including a shared value when diagonal entries tie. -/
theorem weighted_diagonal_le {n : Type*} [Fintype n] [DecidableEq n]
    (s : Finset n) (weight diag : n → ℝ) (cut : ℝ)
    (hw : ∀ i, 0 ≤ weight i ∧ weight i ≤ 1)
    (htotal : ∑ i, weight i = (s.card : ℝ))
    (hlo : ∀ i ∈ s, cut ≤ diag i) (hhi : ∀ i ∉ s, diag i ≤ cut) :
    ∑ i, weight i * diag i ≤ ∑ i ∈ s, diag i := by
  have hsum : (∑ i, weight i * (diag i - cut)) ≤ ∑ i ∈ s, (diag i - cut) := by
    have hfilter : (Finset.univ.filter fun i => i ∈ s) = s := by ext i; simp
    conv_rhs => rw [← hfilter]
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw i).2 (sub_nonneg.mpr (hlo i hi))
    · rw [ite_eq_right hi]
      exact mul_nonpos_of_nonneg_of_nonpos (hw i).1 (sub_nonpos.mpr (hhi i hi))
  calc
    _ = (∑ i, weight i * (diag i - cut)) + (∑ i, weight i) * cut := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sub_add_cancel]
    _ ≤ (∑ i ∈ s, (diag i - cut)) + (∑ i, weight i) * cut := add_le_add_left hsum _
    _ = _ := by simp [Finset.sum_sub_distrib, htotal, nsmul_eq_mul]

private theorem projection_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) (hP : P.IsSymm) (hPP : P * P = P) (i : n) :
    0 ≤ P i i ∧ P i i ≤ 1 := by
  have hsum : ∑ j, P i j ^ 2 = P i i := by
    have hm := congr_fun₂ hPP i i
    rw [Matrix.mul_apply] at hm
    rw [← hm]
    apply Finset.sum_congr rfl
    intro j _
    have hs : P j i = P i j := congr_fun₂ hP.eq i j
    rw [hs, sq]
  have hle : P i i ^ 2 ≤ ∑ j, P i j ^ 2 :=
    Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [hsum] at hle
  constructor
  · rw [← hsum]
    positivity
  · by_contra! h
    have hpos := mul_pos (zero_lt_one.trans h) (sub_pos.mpr h)
    nlinarith only [hle, hpos]

/-- The trace achieved by selecting the largest diagonal entries differs from the trace
    of any equal-rank orthogonal projection by at most the Frobenius residual times the
    square root of the rank. This comparison also holds when eigenvalues coincide. -/
theorem projection_trace_le_top_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (A P : Matrix n n ℝ) (hA : A.IsSymm) (hP : P.IsSymm) (hPP : P * P = P)
    (s : Finset n) (cut : ℝ) (htr : Matrix.trace P = (s.card : ℝ))
    (hlo : ∀ i ∈ s, cut ≤ A i i) (hhi : ∀ i ∉ s, A i i ≤ cut) :
    Matrix.trace (P * A) ≤ (∑ i ∈ s, A i i) +
      Real.sqrt (s.card : ℝ) * MaxCut.frobNorm (A - Matrix.diagonal fun i => A i i) := by
  let E := A - Matrix.diagonal fun i => A i i
  have htrace : Matrix.trace (P * A) = MaxCut.frob P A := by
    unfold Matrix.trace MaxCut.frob
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hs : A j i = A i j := congr_fun₂ hA.eq i j
    rw [hs]
  have hsplit : A = Matrix.diagonal (fun i => A i i) + E := by simp [E]
  have hdiag : MaxCut.frob P (Matrix.diagonal fun i => A i i) = ∑ i, P i i * A i i := by
    simp [MaxCut.frob, Matrix.diagonal_apply, mul_ite]
  have hcompare := weighted_diagonal_le s (fun i => P i i) (fun i => A i i) cut
    (projection_diagonal P hP hPP) htr hlo hhi
  have hself : MaxCut.frob P P = (s.card : ℝ) := by
    rw [MaxCut.frob_eq_trace_mul_transpose, hP.eq, hPP, htr]
  have hPnorm : MaxCut.frobNorm P = Real.sqrt (s.card : ℝ) := by
    rw [MaxCut.frobNorm, hself]
  have herror := (le_abs_self (MaxCut.frob P E)).trans (MaxCut.abs_frob_le P E)
  rw [hPnorm] at herror
  rw [htrace]
  conv_lhs => rw [hsplit]
  rw [MaxCut.frob_add_right, hdiag]
  exact add_le_add hcompare herror

/-- The trace advantage of any projector over the selected diagonal entries is bounded by
the off-diagonal Frobenius error times the square root of its rank. -/
theorem projection_trace_le_selectedDiagonal {d : ℕ} (X : Matrix (Fin d) (Fin d) ℚ)
    (hX : X.IsSymm) (r : ℕ) {error : ℚ} (herror : 0 ≤ error)
    (hres : offDiagonalEnergy X ≤ error ^ 2)
    (P : Matrix (Fin d) (Fin d) ℝ) (hP : P.IsSymm) (hPP : P * P = P)
    (htr : Matrix.trace P = ((min r d : ℕ) : ℝ)) :
    Matrix.trace (P * X.map (Rat.castHom ℝ)) ≤
      (∑ i ∈ (topDiagonalIndices X r).toFinset, (X i i : ℝ)) +
        Real.sqrt ((min r d : ℕ) : ℝ) * (error : ℝ) := by
  let s := (topDiagonalIndices X r).toFinset
  let Y := X.map (Rat.castHom ℝ)
  have hY : Y.IsSymm := by
    refine Matrix.IsSymm.ext fun i j => ?_
    exact congrArg (Rat.castHom ℝ) (congr_fun₂ hX.eq i j)
  have hs : s.card = min r d :=
    (List.toFinset_card_of_nodup (topDiagonalIndices_nodup X r)).trans (topDiagonalIndices_length X r)
  obtain ⟨cut, hlo, hhi⟩ := topDiagonalIndices_cut X r
  have hC := projection_trace_le_top_diagonal Y P hY hP hPP s (cut : ℝ)
    (by simpa only [hs] using htr)
    (fun i hi => by simpa [Y] using (Rat.cast_le.mpr (hlo i hi) : (cut : ℝ) ≤ (X i i : ℝ)))
    (fun i hi => by simpa [Y] using (Rat.cast_le.mpr (hhi i hi) : (X i i : ℝ) ≤ (cut : ℝ)))
  have hnormEq : MaxCut.frobNorm (Y - Matrix.diagonal fun i => Y i i) =
      Real.sqrt (offDiagonalEnergy X : ℝ) := by
    unfold MaxCut.frobNorm
    congr 1
    unfold MaxCut.frob
    rw [offDiagonalEnergy_eq_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst j
      simp [Y]
    · simp [Y, h, Ne.symm h, pow_two]
  rw [hnormEq, hs] at hC
  have hbound : Real.sqrt (offDiagonalEnergy X : ℝ) ≤ (error : ℝ) := by
    have h : (offDiagonalEnergy X : ℝ) ≤ (error : ℝ) ^ 2 := by exact_mod_cast hres
    exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (by exact_mod_cast herror))
  exact hC.trans (add_le_add_right (mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg _)) _)

/-- The rational columns achieve the trace of every real orthogonal projector of the same
rank, up to the diagonalization error times the square root of that rank. -/
theorem rationalSpectralColumns_trace_comparison {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℚ) (hA : A.IsSymm) {error : ℚ} (herror : 0 < error) (r : ℕ)
    (P : Matrix (Fin d) (Fin d) ℝ) (hP : P.IsSymm) (hPP : P * P = P)
    (htr : Matrix.trace P = ((min r d : ℕ) : ℝ)) :
    let M := A.map (Rat.castHom ℝ)
    let V := (rationalSpectralColumns A error r).map (Rat.castHom ℝ)
    Matrix.trace (P * M) ≤ Matrix.trace (Vᵀ * M * V) +
      Real.sqrt ((min r d : ℕ) : ℝ) * (error : ℝ) := by
  let R := rationalDiagonalize A error
  let X := R.1
  let W := R.2.map (Rat.castHom ℝ)
  let M := A.map (Rat.castHom ℝ)
  let Y := X.map (Rat.castHom ℝ)
  let V := (rationalSpectralColumns A error r).map (Rat.castHom ℝ)
  let Q := Wᵀ * P * W
  obtain ⟨_, hUq, hsimq, hres⟩ := rationalDiagonalize_correct hd A hA herror
  change R.2 * R.2ᵀ = 1 at hUq
  change X = R.2ᵀ * A * R.2 at hsimq
  have hU : W * Wᵀ = 1 := by
    have h := congrArg (fun B : Matrix (Fin d) (Fin d) ℚ => B.map (Rat.castHom ℝ)) hUq
    simpa only [W, Matrix.map_mul, Matrix.transpose_map,
      Matrix.map_one _ (map_zero _) (map_one _)]
      using h
  have hsim : Y = Wᵀ * M * W := by
    have h := congrArg (fun B : Matrix (Fin d) (Fin d) ℚ => B.map (Rat.castHom ℝ)) hsimq
    simpa only [Y, W, M, Matrix.map_mul, Matrix.transpose_map] using h
  have hX : X.IsSymm := by
    rw [hsimq, Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, hA.eq,
      Matrix.mul_assoc]
  have hQ : Q.IsSymm := by
    unfold Q Matrix.IsSymm
    rw [transpose_mul, transpose_mul, transpose_transpose, hP.eq, Matrix.mul_assoc]
  have hQQ : Q * Q = Q := calc
    _ = Wᵀ * P * (W * Wᵀ) * P * W := by unfold Q; noncomm_ring
    _ = Wᵀ * (P * P) * W := by rw [hU, mul_one]; noncomm_ring
    _ = _ := by rw [hPP]
  have htrQ : Matrix.trace Q = ((min r d : ℕ) : ℝ) := by
    unfold Q
    rw [Matrix.trace_mul_cycle, hU, one_mul, htr]
  have htrQY : Matrix.trace (Q * Y) = Matrix.trace (P * M) := calc
    _ = Matrix.trace (Wᵀ * P * (W * Wᵀ) * M * W) := by rw [hsim]; unfold Q; congr 1; noncomm_ring
    _ = Matrix.trace (Wᵀ * (P * M) * W) := by rw [hU, mul_one]; congr 1; noncomm_ring
    _ = Matrix.trace (P * M) := by rw [Matrix.trace_mul_cycle, hU, one_mul]
  have htrV : Matrix.trace (Vᵀ * M * V) =
      ∑ i ∈ (topDiagonalIndices X r).toFinset, (X i i : ℝ) := by
    let Vq := rationalSpectralColumns A error r
    have hprod : Vᵀ * M * V = (Vqᵀ * A * Vq).map (Rat.castHom ℝ) := by
      simp only [Matrix.map_mul, Matrix.transpose_map, Vq, V, M]
    have htrq := congrArg (Rat.castHom ℝ) (rationalSpectralColumns_trace hd A hA herror r)
    have hcast (q : ℚ) : (Rat.castHom ℝ) q = (q : ℝ) := rfl
    rw [hprod]
    simp only [Vq, X, R, Matrix.trace, Matrix.diag_apply, Matrix.map_apply, hcast] at htrq ⊢
    push_cast at htrq
    exact htrq
  have h := projection_trace_le_selectedDiagonal X hX r herror.le hres Q hQ hQQ htrQ
  change Matrix.trace (Q * Y) ≤ _ at h
  rw [htrQY, ← htrV] at h
  exact h

private theorem trace_specIdx {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (w : Fin d → ℝ) :
    Matrix.trace (MaxCut.specIdx hA w) = ∑ i, w i := by
  unfold MaxCut.specIdx
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, MaxCut.eigU_transpose_mul, Matrix.one_mul,
    Matrix.trace_diagonal]

/-- The approximate spectral decoder, called with diagonalization accuracy `δ / d`,
achieves the selected top eigenvalue sum up to `δ`. The comparison holds for any
set of the prescribed number of eigen-indices, including ties at the cutoff. -/
theorem rationalSpectralColumns_eigenvalue_sum {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℚ) (hA : A.IsSymm) {δ : ℚ} (hδ : 0 < δ)
    (r : ℕ) (s : Finset (Fin d)) (hs : s.card = min r d)
    (hM : (A.map (Rat.castHom ℝ)).IsHermitian) :
    let M := A.map (Rat.castHom ℝ)
    let V := (rationalSpectralColumns A (δ / (d : ℚ)) r).map (Rat.castHom ℝ)
    (∑ i ∈ s, hM.eigenvalues i) ≤ Matrix.trace (Vᵀ * M * V) + (δ : ℝ) := by
  let M := A.map (Rat.castHom ℝ)
  let V := (rationalSpectralColumns A (δ / (d : ℚ)) r).map (Rat.castHom ℝ)
  let w : Fin d → ℝ := fun i => if i ∈ s then 1 else 0
  let P := MaxCut.specIdx hM w
  let U := MaxCut.eigU hM
  have hP := MaxCut.specIdx_isSymm hM w
  have hPP : P * P = P := by
    change (U * Matrix.diagonal w * Uᵀ) * (U * Matrix.diagonal w * Uᵀ) = U * Matrix.diagonal w * Uᵀ
    calc
      _ = U * Matrix.diagonal w * (Uᵀ * U) * Matrix.diagonal w * Uᵀ := by noncomm_ring
      _ = _ := by
        have hU : Uᵀ * U = 1 := MaxCut.eigU_transpose_mul hM
        have hD : Matrix.diagonal w * Matrix.diagonal w = Matrix.diagonal w := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 1
          funext i
          by_cases hi : i ∈ s <;> simp [w, hi]
        rw [hU, mul_one, Matrix.mul_assoc U, hD]
  have htr : Matrix.trace P = ((min r d : ℕ) : ℝ) := by
    rw [trace_specIdx]
    simp [w, Finset.sum_ite_mem, hs]
  have htrM : Matrix.trace (P * M) = ∑ i ∈ s, hM.eigenvalues i := by
    change Matrix.trace (MaxCut.specIdx hM w * M) = _
    calc
      _ = MaxCut.frob (MaxCut.specIdx hM w) (MaxCut.specIdx hM hM.eigenvalues) := by
        rw [MaxCut.specIdx_eigenvalues, MaxCut.frob_eq_trace_mul_transpose', hM.isSymm.eq]
      _ = _ := by rw [MaxCut.frob_specIdx]; simp [w, ite_mul, Finset.sum_ite_mem]
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
  have hε := div_pos hδ hdQ
  have htrace := rationalSpectralColumns_trace_comparison hd A hA hε r P hP hPP htr
  change Matrix.trace (P * M) ≤ Matrix.trace (Vᵀ * M * V) +
    Real.sqrt ((min r d : ℕ) : ℝ) * ((δ / (d : ℚ) : ℚ) : ℝ) at htrace
  rw [htrM] at htrace
  have hcast : ((δ / (d : ℚ) : ℚ) : ℝ) = (δ : ℝ) / d := by push_cast; rfl
  have hsqrt : Real.sqrt ((min r d : ℕ) : ℝ) ≤ (d : ℝ) := by
    apply (Real.sqrt_le_left (by positivity)).2
    have ht : ((min r d : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.min_le_right r d
    exact ht.trans (by nlinarith only [hdR, sq_nonneg ((d : ℝ) - 1)])
  exact htrace.trans (add_le_add_right (calc
    Real.sqrt ((min r d : ℕ) : ℝ) * ((δ / (d : ℚ) : ℚ) : ℝ) ≤
        (d : ℝ) * ((δ / (d : ℚ) : ℚ) : ℝ) :=
      mul_le_mul_of_nonneg_right hsqrt (by exact_mod_cast hε.le)
    _ = (δ : ℝ) := by rw [hcast]; field_simp) _)

/-! ### The signed Gram objective for the nuclear-norm recovery program -/

private theorem sqrtFactor_gram {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (w : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i) :
    let G := MaxCut.eigU hA * Matrix.diagonal (fun i => Real.sqrt (w i))
    G * Gᵀ = MaxCut.specIdx hA w := by
  let U := MaxCut.eigU hA
  let D := Matrix.diagonal fun i => Real.sqrt (w i)
  change (U * D) * (U * D)ᵀ = U * Matrix.diagonal w * Uᵀ
  have hD : Dᵀ = D := Matrix.diagonal_transpose _
  have hD₂ : D * D = Matrix.diagonal w := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hw i)
  rw [transpose_mul, hD]
  calc
    _ = U * (D * D) * Uᵀ := by noncomm_ring
    _ = _ := by rw [hD₂]

/-- A symmetric matrix has signed Gram factors achieving its nuclear norm exactly. These
    real factors provide evaluation witnesses for the rational SoS recovery problem. -/
theorem nuclearNorm_signed_factors {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    ∃ Gplus Gminus : Matrix (Fin d) (Fin d) ℝ,
      A = Gplus * Gplusᵀ - Gminus * Gminusᵀ ∧
      MaxCut.frob Gplus Gplus + MaxCut.frob Gminus Gminus = ∑ i, |hA.eigenvalues i| := by
  let wplus := fun i => max (hA.eigenvalues i) 0
  let wminus := fun i => max (-hA.eigenvalues i) 0
  let Gplus := MaxCut.eigU hA * Matrix.diagonal (fun i => Real.sqrt (wplus i))
  let Gminus := MaxCut.eigU hA * Matrix.diagonal (fun i => Real.sqrt (wminus i))
  have hplus : Gplus * Gplusᵀ = MaxCut.specIdx hA wplus :=
    sqrtFactor_gram hA wplus (fun _ => le_max_right _ _)
  have hminus : Gminus * Gminusᵀ = MaxCut.specIdx hA wminus :=
    sqrtFactor_gram hA wminus (fun _ => le_max_right _ _)
  have hsub : wplus - wminus = hA.eigenvalues := by
    funext i
    change max (hA.eigenvalues i) 0 - max (-hA.eigenvalues i) 0 = hA.eigenvalues i
    rcases le_total 0 (hA.eigenvalues i) with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  refine ⟨Gplus, Gminus, ?_, ?_⟩
  · rw [hplus, hminus, MaxCut.specIdx_sub, hsub, MaxCut.specIdx_eigenvalues]
  · rw [MaxCut.frob_eq_trace_mul_transpose, MaxCut.frob_eq_trace_mul_transpose,
      hplus, hminus, trace_specIdx, trace_specIdx, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change max (hA.eigenvalues i) 0 + max (-hA.eigenvalues i) 0 = |hA.eigenvalues i|
    rcases le_total 0 (hA.eigenvalues i) with h | h
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
    · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]

/-- The trace-sum objective upper bounds the nuclear norm of any decoded difference
    of positive semidefinite moment matrices. -/
theorem nuclearNorm_le_psd_traces {d : ℕ} {A P N : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hP : MaxCut.IsPSD P) (hN : MaxCut.IsPSD N) (hm : A = P - N) :
    ∑ i, |hA.eigenvalues i| ≤ Matrix.trace P + Matrix.trace N := by
  subst A
  rw [add_comm]
  exact MaxCut.sum_abs_eigenvalues_le hN hP hA

open MvPolynomial SoS

/-- Applying pseudo-expectation to the entries of a Gram polynomial. -/
noncomputable def momentGram {σ I J : Type*} [Fintype J] {degree : ℕ}
    (E : PseudoExpectation σ degree) (a : I → J → σ) : Matrix I I ℝ :=
  Matrix.of fun i j => ∑ k, E (X (a i k) * X (a j k))

theorem momentGram_apply {σ I J : Type*} [Fintype J] {degree : ℕ}
    (E : PseudoExpectation σ degree) (a : I → J → σ) (i j : I) :
    momentGram E a i j = ∑ k, E (X (a i k) * X (a j k)) := rfl

theorem momentGram_posSemidef {σ I J : Type*} [Fintype I] [Fintype J] {degree : ℕ}
    (E : PseudoExpectation σ degree) (hd : 2 ≤ degree) (a : I → J → σ) :
    (momentGram E a).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp only [conjTranspose_apply, star_trivial, momentGram_apply]
    exact Finset.sum_congr rfl fun k _ => congrArg E (mul_comm _ _)
  · intro x
    let f : J → MvPolynomial σ ℝ := fun k => ∑ i, C (x i) * X (a i k)
    have hf (k : J) : (f k).totalDegree ≤ 1 :=
      totalDegree_finsetSum_le fun i _ => (totalDegree_C_mul_le _ _).trans (totalDegree_X _).le
    have hsum : 0 ≤ ∑ k, E (f k * f k) := Finset.sum_nonneg fun k _ =>
      E.map_mul_self_nonneg ((Nat.mul_le_mul_left 2 (hf k)).trans hd)
    convert hsum using 1
    simp only [star_trivial, dotProduct, mulVec, momentGram_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold f
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
    let term (i j : I) (k : J) := x i * (E (X (a i k) * X (a j k)) * x j)
    calc
      (∑ j, ∑ i, ∑ k, term i j k) = ∑ j, ∑ k, ∑ i, term i j k :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k, ∑ j, ∑ i, term i j k := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        rw [show C (x i) * X (a i k) * (C (x j) * X (a j k)) =
          C (x i) * (C (x j) * (X (a i k) * X (a j k))) by ring]
        rw [E.map_C_mul, E.map_C_mul]
        simp [term, mul_left_comm, mul_comm]

/-- The factors' squared-entry objective evaluates to the decoded Gram trace. -/
theorem trace_momentGram {σ I J : Type*} [Fintype I] [Fintype J] {degree : ℕ}
    (E : PseudoExpectation σ degree) (a : I → J → σ) :
    Matrix.trace (momentGram E a) = E (∑ i, ∑ k, X (a i k) ^ 2) := by
  simp only [Matrix.trace, Matrix.diag_apply, momentGram_apply, map_sum, pow_two]

/-- A single quadratic sketch residual for the signed Gram polynomial. -/
noncomputable def signedSketchResidual {σ : Type*} {d : ℕ}
    (a b : Fin d → Fin d → σ) (Z : Matrix (Fin d) (Fin d) ℝ) (v : ℝ) :
    MvPolynomial σ ℝ :=
  (∑ i, ∑ j, C (Z i j) * ∑ k, (X (a i k) * X (a j k) - X (b i k) * X (b j k))) - C v

private theorem signedSketchResidual_degree {σ : Type*} {d : ℕ}
    (a b : Fin d → Fin d → σ) (Z : Matrix (Fin d) (Fin d) ℝ) (v : ℝ) :
    (signedSketchResidual a b Z v).totalDegree ≤ 2 := by
  unfold signedSketchResidual
  apply (totalDegree_sub _ _).trans
  refine max_le ?_ (by simp)
  apply totalDegree_finsetSum_le
  intro i _
  apply totalDegree_finsetSum_le
  intro j _
  apply (totalDegree_C_mul_le _ _).trans
  apply totalDegree_finsetSum_le
  intro k _
  apply (totalDegree_sub _ _).trans
  refine max_le ?_ ?_ <;> apply (totalDegree_mul _ _).trans <;> simp

theorem apply_signedSketchResidual {σ : Type*} {d degree : ℕ}
    (E : PseudoExpectation σ degree) (a b : Fin d → Fin d → σ)
    (Z : Matrix (Fin d) (Fin d) ℝ) (v : ℝ) :
    E (signedSketchResidual a b Z v) =
      MaxCut.frob Z (momentGram E a - momentGram E b) - v := by
  simp only [signedSketchResidual, MaxCut.frob, Matrix.sub_apply, momentGram_apply,
    map_sub, map_sum, PseudoExpectation.map_C_mul, PseudoExpectation.map_C, Finset.sum_sub_distrib]

/-- A degree-four pseudo-expectation's expected squared residual bounds the squared
sketch error of its decoded signed moment matrix. -/
theorem sketch_momentGram_error {σ : Type*} {d k : ℕ}
    (E : PseudoExpectation σ 4) (a b : Fin d → Fin d → σ)
    (Z : Fin k → Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    ‖MaxCut.sketch Z (momentGram E a - momentGram E b) - v‖ ^ 2 ≤
      E (∑ l, signedSketchResidual a b (Z l) (v l) ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, map_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  change (MaxCut.frob (Z l) (momentGram E a - momentGram E b) - v l) ^ 2 ≤ _
  rw [← apply_signedSketchResidual]
  have hdeg := signedSketchResidual_degree a b (Z l) (v l)
  have h := E.isPosSemidef.sq_apply_mul_le (f := signedSketchResidual a b (Z l) (v l))
    (g := 1) (by omega) (by simp)
  simpa [pow_two] using h

/-- Approximate satisfaction of the sketch-radius constraint gives explicit squared
sketch-error slack through the coefficient norm of that constraint. -/
theorem sketch_momentGram_error_of_approxSatisfies {σ : Type*} {d k : ℕ}
    (E : PseudoExpectation σ 4) (a b : Fin d → Fin d → σ)
    (Z : Fin k → Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin k))
    (r η : ℝ) (T : System σ) (hE : E.ApproxSatisfies T η)
    (hmem : C (r ^ 2) - (∑ l, signedSketchResidual a b (Z l) (v l) ^ 2) ∈ T.ineq) :
    ‖MaxCut.sketch Z (momentGram E a - momentGram E b) - v‖ ^ 2 ≤
      r ^ 2 + η * coeffNorm (C (r ^ 2) - ∑ l, signedSketchResidual a b (Z l) (v l) ^ 2) := by
  have hdeg : (C (r ^ 2) - ∑ l, signedSketchResidual a b (Z l) (v l) ^ 2).totalDegree ≤ 4 := by
    apply (totalDegree_sub _ _).trans
    refine max_le (by simpa only [totalDegree_C] using (Nat.zero_le 4)) ?_
    apply totalDegree_finsetSum_le
    intro l _
    have hl := signedSketchResidual_degree a b (Z l) (v l)
    rw [pow_two]
    exact (totalDegree_mul _ _).trans (by omega)
  have h := hE.neg_le_apply_of_mem hmem hdeg
  rw [map_sub, PseudoExpectation.map_C] at h
  refine (sketch_momentGram_error E a b Z v).trans ?_
  linarith

/-- The spectral objective at the decoded signed moment matrix is bounded by the
solver's expected factor objective. -/
theorem nuclearNorm_le_momentObjective {σ : Type*} {d : ℕ} {degree : ℕ}
    (E : PseudoExpectation σ degree) (hd : 2 ≤ degree)
    (a b : Fin d → Fin d → σ) (hA : (momentGram E a - momentGram E b).IsHermitian) :
    ∑ i, |hA.eigenvalues i| ≤ E ((∑ i, ∑ k, X (a i k) ^ 2) + ∑ i, ∑ k, X (b i k) ^ 2) := by
  have hpsd (c : Fin d → Fin d → σ) : MaxCut.IsPSD (momentGram E c) := by
    have h := momentGram_posSemidef E hd c
    exact ⟨h.isHermitian.isSymm, fun x => by simpa using h.dotProduct_mulVec_nonneg x⟩
  simpa only [trace_momentGram, map_add] using
    nuclearNorm_le_psd_traces hA (hpsd a) (hpsd b) rfl

end ListDecoding.SpectralDecode
