module

public import ListDecoding.AffineFeasibility

/-!
# Schur bounds for the finite solver's arrow blocks
-/

@[expose] public section

open Finset Matrix

namespace ListDecoding

def arrowMatrix {q : ℕ} (head body : ℝ) (v : Fin q → ℝ) : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
  Fin.cases (Fin.cases head v) (fun i => Fin.cases (v i) (fun j => if i = j then body else 0))

theorem evalAffineBlock_arrow {n q : ℕ} (head body : ℚ) (v : Fin q → AffineScalar n)
    (moments : Fin n → ℝ) :
    evalAffineBlock (arrowBlock head body v) moments =
      arrowMatrix head body (fun i => ((v i).constant : ℝ) + ∑ j, ((v i).linear j : ℝ) * moments j) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp [arrowMatrix, arrowBlock, evalAffineBlock]
  · simp [arrowMatrix, arrowBlock, evalAffineBlock]
  · simp [arrowMatrix, arrowBlock, evalAffineBlock]
  · by_cases h : i = j <;> simp [arrowMatrix, arrowBlock, evalAffineBlock, h]

theorem arrowMatrix_symm {q : ℕ} (head body : ℝ) (v : Fin q → ℝ) :
    (arrowMatrix head body v).IsSymm := by
  change (arrowMatrix head body v)ᵀ = arrowMatrix head body v
  ext i j
  simp only [Matrix.transpose_apply]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · rfl
  · rfl
  · simp [arrowMatrix, eq_comm]

theorem arrowMatrix_form {q : ℕ} (head body : ℝ) (v : Fin q → ℝ) (x : Fin (q + 1) → ℝ) :
    x ⬝ᵥ ((arrowMatrix head body v) *ᵥ x) =
      head * (x 0) ^ 2 + 2 * x 0 * ∑ i, v i * x i.succ + body * ∑ i : Fin q, x i.succ ^ 2 := by
  have h0 : ((arrowMatrix head body v) *ᵥ x) 0 = head * x 0 + ∑ i, v i * x i.succ := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, arrowMatrix]
  have h1 (i : Fin q) : ((arrowMatrix head body v) *ᵥ x) i.succ =
      v i * x 0 + body * x i.succ := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, arrowMatrix, ite_mul]
  rw [dotProduct, Fin.sum_univ_succ, h0]
  simp only [h1, mul_add, Finset.sum_add_distrib]
  have hl : (∑ i : Fin q, x i.succ * (v i * x 0)) = x 0 * ∑ i : Fin q, v i * x i.succ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hr : (∑ i : Fin q, x i.succ * (body * x i.succ)) = body * ∑ i : Fin q, x i.succ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hl, hr]
  ring

/-- A scalar shift of a computed quadratic form gives the enlarged arrow constraint. -/
theorem arrowMatrix_form_shift {q : ℕ} (head body shift : ℝ) (v : Fin q → ℝ)
    (x : Fin (q + 1) → ℝ) :
    x ⬝ᵥ ((arrowMatrix (head + shift) (body + shift) v) *ᵥ x) =
      x ⬝ᵥ ((arrowMatrix head body v) *ᵥ x) + shift * ∑ i, (x i) ^ 2 := by
  rw [arrowMatrix_form, arrowMatrix_form, Fin.sum_univ_succ]
  ring

theorem arrowMatrix_psd_iff {q : ℕ} (head body : ℝ) (v : Fin q → ℝ) (hb : 0 < body) :
    (arrowMatrix head body v).PosSemidef ↔ ∑ i, (v i) ^ 2 ≤ head * body := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, h⟩
    let x : Fin (q + 1) → ℝ := Fin.cases 1 (fun i => -v i / body)
    have hx := h x
    rw [star_trivial, arrowMatrix_form] at hx
    have h1 : (∑ i, v i * x i.succ) = -(∑ i, (v i) ^ 2) / body := by
      rw [div_eq_mul_inv, ← Finset.sum_neg_distrib, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      change v i * (-v i / body) = -(v i ^ 2) * body⁻¹
      ring
    have h2 : (∑ i : Fin q, x i.succ ^ 2) = (∑ i, (v i) ^ 2) / body ^ 2 := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      change (-v i / body) ^ 2 = v i ^ 2 * (body ^ 2)⁻¹
      rw [div_pow, neg_sq, div_eq_mul_inv]
    rw [h1, h2, show x 0 = 1 from rfl] at hx
    have hcalc : head * (1 : ℝ) ^ 2 + 2 * 1 * (-(∑ i, v i ^ 2) / body) +
      body * ((∑ i, v i ^ 2) / body ^ 2) = head - (∑ i, v i ^ 2) / body := by
      field_simp
      ring
    rw [hcalc] at hx
    exact (div_le_iff₀ hb).mp (sub_nonneg.mp hx)
  · intro h
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      exact arrowMatrix_symm head body v
    · intro x
      rw [star_trivial, arrowMatrix_form]
      have hx : 0 ≤ ∑ i : Fin q, (body * x i.succ + x 0 * v i) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsum : (∑ i : Fin q, (body * x i.succ + x 0 * v i) ^ 2) =
          body ^ 2 * (∑ i : Fin q, x i.succ ^ 2) +
            (2 * body * x 0) * (∑ i : Fin q, v i * x i.succ) +
            x 0 ^ 2 * (∑ i : Fin q, v i ^ 2) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hsum] at hx
      have h' := mul_le_mul_of_nonneg_left h (sq_nonneg (x 0))
      have hp : 0 ≤ body * (head * x 0 ^ 2 + 2 * x 0 * (∑ i : Fin q, v i * x i.succ) +
          body * ∑ i : Fin q, x i.succ ^ 2) := by nlinarith only [hx, h']
      exact nonneg_of_mul_nonneg_right hp hb

end ListDecoding
