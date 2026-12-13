module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Linear algebra for Section 9

Frobenius pairings of real matrices and the two inequalities that replace nuclear norms in the
paper's proofs.

* `MaxCut.frob A B = ∑ᵢⱼ Aᵢⱼ Bᵢⱼ`, the Frobenius inner product `⟨A, B⟩`.
* `MaxCut.frob_sq_le`: Cauchy–Schwarz, `⟨A, B⟩² ≤ ⟨A, A⟩ ⟨B, B⟩`.
* `MaxCut.abs_frob_mul_transpose_le`: if `|yᵀ M y| ≤ ‖y‖²` for all `y` and `M` is symmetric, then
  `|⟨M, P Qᵀ⟩| ≤ ‖P‖_F ‖Q‖_F`. This is the only use of `‖Z‖_op ≤ 1` and of nuclear norms in the
  paper's Lemmas 9.9 and 9.10.
* `MaxCut.frob_ge_of_quad_ge`: if `yᵀ M y ≥ -c ‖y‖²` for all `y`, then `⟨M, BᵀB⟩ ≥ -c tr(BᵀB)`.
-/

@[expose] public section

open Matrix

namespace MaxCut

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The Frobenius inner product `⟨A, B⟩ = ∑ᵢⱼ Aᵢⱼ Bᵢⱼ`. -/
def frob (A B : Matrix ι κ ℝ) : ℝ := ∑ i, ∑ j, A i j * B i j

theorem frob_comm (A B : Matrix ι κ ℝ) : frob A B = frob B A := by
  simp only [frob, mul_comm]

theorem frob_add_right (A B C : Matrix ι κ ℝ) : frob A (B + C) = frob A B + frob A C := by
  simp [frob, mul_add, Finset.sum_add_distrib]

theorem frob_sub_right (A B C : Matrix ι κ ℝ) : frob A (B - C) = frob A B - frob A C := by
  simp [frob, mul_sub, Finset.sum_sub_distrib]

theorem frob_add_left (A B C : Matrix ι κ ℝ) : frob (A + B) C = frob A C + frob B C := by
  simp [frob, add_mul, Finset.sum_add_distrib]

theorem frob_sub_left (A B C : Matrix ι κ ℝ) : frob (A - B) C = frob A C - frob B C := by
  simp [frob, sub_mul, Finset.sum_sub_distrib]

theorem frob_smul_left (c : ℝ) (A B : Matrix ι κ ℝ) : frob (c • A) B = c * frob A B := by
  simp [frob, Finset.mul_sum, mul_assoc]

theorem frob_self_nonneg (A : Matrix ι κ ℝ) : 0 ≤ frob A A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- The Frobenius norm `‖A‖_F = √⟨A, A⟩`. -/
noncomputable def frobNorm (A : Matrix ι κ ℝ) : ℝ := Real.sqrt (frob A A)

theorem frobNorm_nonneg (A : Matrix ι κ ℝ) : 0 ≤ frobNorm A := Real.sqrt_nonneg _

theorem frobNorm_sq (A : Matrix ι κ ℝ) : frobNorm A ^ 2 = frob A A :=
  Real.sq_sqrt (frob_self_nonneg A)

/-- Cauchy–Schwarz for the Frobenius inner product. -/
theorem frob_sq_le (A B : Matrix ι κ ℝ) : frob A B ^ 2 ≤ frob A A * frob B B := by
  classical
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × κ))
    (fun p ↦ A p.1 p.2) (fun p ↦ B p.1 p.2)
  simpa [frob, Finset.sum_product, sq, Fintype.sum_prod_type] using h

theorem abs_frob_le (A B : Matrix ι κ ℝ) : |frob A B| ≤ frobNorm A * frobNorm B := by
  rw [← Real.sqrt_sq_eq_abs, frobNorm, frobNorm, ← Real.sqrt_mul (frob_self_nonneg A)]
  exact Real.sqrt_le_sqrt (frob_sq_le A B)

theorem frobNorm_add_le (A B : Matrix ι κ ℝ) : frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have h1 := abs_frob_le A B
  have hsq : frob (A + B) (A + B) ≤ (frobNorm A + frobNorm B) ^ 2 := by
    rw [frob_add_left, frob_add_right, frob_add_right, frob_comm B A, ← frobNorm_sq A,
      ← frobNorm_sq B]
    nlinarith [le_abs_self (frob A B)]
  rw [frobNorm]
  calc Real.sqrt (frob (A + B) (A + B)) ≤ Real.sqrt ((frobNorm A + frobNorm B) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = frobNorm A + frobNorm B :=
        Real.sqrt_sq (add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B))

theorem frobNorm_sum_le {α : Type*} (s : Finset α) (A : α → Matrix ι κ ℝ) :
    frobNorm (∑ a ∈ s, A a) ≤ ∑ a ∈ s, frobNorm (A a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobNorm, frob]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (frobNorm_add_le _ _).trans (add_le_add le_rfl ih)

/-! ### Bilinear bounds from a quadratic-form bound -/

theorem dot_self_nonneg (a : ι → ℝ) : 0 ≤ a ⬝ᵥ a :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- If `x ≤ (t A + B / t) / 2` for every `t > 0`, with `A, B ≥ 0`, then `x ≤ √A √B`. -/
theorem le_sqrt_mul_sqrt_of_forall {x A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 < t → x ≤ (t * A + B / t) / 2) : x ≤ Real.sqrt A * Real.sqrt B := by
  rcases hA.eq_or_lt with rfl | hA'
  · simp only [Real.sqrt_zero, zero_mul]
    by_contra hx
    push Not at hx
    have := h ((B + 1) / x) (by positivity)
    simp only [mul_zero, zero_add] at this
    rw [div_div_eq_mul_div] at this
    have h1 : B * x / (B + 1) / 2 < x := by
      rw [div_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  rcases hB.eq_or_lt with rfl | hB'
  · simp only [Real.sqrt_zero, mul_zero]
    by_contra hx
    push Not at hx
    have := h (x / (A + 1)) (by positivity)
    rw [zero_div, add_zero] at this
    have h1 : x / (A + 1) * A / 2 < x := by
      rw [div_mul_eq_mul_div, div_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hsa := Real.sqrt_pos.2 hA'
  have hsb := Real.sqrt_pos.2 hB'
  have := h (Real.sqrt B / Real.sqrt A) (div_pos hsb hsa)
  have hA2 : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA
  have hB2 : Real.sqrt B * Real.sqrt B = B := Real.mul_self_sqrt hB
  set sa := Real.sqrt A
  set sb := Real.sqrt B
  calc x ≤ (sb / sa * A + B / (sb / sa)) / 2 := this
    _ = sa * sb := by
      rw [← hA2, ← hB2]
      field_simp
      ring

/-- If `M` is symmetric and `|yᵀ M y| ≤ ‖y‖²` for every `y`, then `|aᵀ M b| ≤ ‖a‖ ‖b‖`
(with `‖·‖` written through dot products). -/
theorem abs_bilin_le {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hq : ∀ y : ι → ℝ, |y ⬝ᵥ (M *ᵥ y)| ≤ y ⬝ᵥ y) (a b : ι → ℝ) :
    |a ⬝ᵥ (M *ᵥ b)| ≤ Real.sqrt (a ⬝ᵥ a) * Real.sqrt (b ⬝ᵥ b) := by
  have hsym : ∀ u v : ι → ℝ, u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
    intro u v
    rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]
  refine le_sqrt_mul_sqrt_of_forall (dot_self_nonneg a) (dot_self_nonneg b) fun t ht ↦ ?_
  -- polarization with `u = t a` and `v = b`
  set u := t • a
  have h4 : 4 * (t * (a ⬝ᵥ (M *ᵥ b))) =
      (u + b) ⬝ᵥ (M *ᵥ (u + b)) - (u - b) ⬝ᵥ (M *ᵥ (u - b)) := by
    simp only [u, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
      dotProduct_sub, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym b a]
    ring
  have hnorm : (u + b) ⬝ᵥ (u + b) + (u - b) ⬝ᵥ (u - b) =
      2 * (t ^ 2 * (a ⬝ᵥ a) + b ⬝ᵥ b) := by
    simp only [u, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm b a]
    ring
  have hbound : |4 * (t * (a ⬝ᵥ (M *ᵥ b)))| ≤ 2 * (t ^ 2 * (a ⬝ᵥ a) + b ⬝ᵥ b) := by
    rw [h4, ← hnorm]
    exact (abs_sub _ _).trans (add_le_add (hq _) (hq _))
  have h2 : t * |a ⬝ᵥ (M *ᵥ b)| ≤ (t ^ 2 * (a ⬝ᵥ a) + b ⬝ᵥ b) / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos ht] at hbound
    norm_num at hbound
    linarith
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have : (t * (a ⬝ᵥ a) + b ⬝ᵥ b / t) = (t ^ 2 * (a ⬝ᵥ a) + b ⬝ᵥ b) / t := by
    field_simp
  rw [this, le_div_iff₀ ht]
  nlinarith

/-- The pairing `⟨M, P Qᵀ⟩ = ∑ₖ (column k of P)ᵀ M (column k of Q)`. -/
theorem frob_mul_transpose (M : Matrix ι ι ℝ) (P Q : Matrix ι κ ℝ) :
    frob M (P * Qᵀ) = ∑ k, (fun i ↦ P i k) ⬝ᵥ (M *ᵥ fun i ↦ Q i k) := by
  calc frob M (P * Qᵀ) = ∑ i, ∑ j, ∑ k, M i j * (P i k * Q j k) := by
        simp [frob, Matrix.mul_apply, Finset.mul_sum]
    _ = ∑ i, ∑ k, ∑ j, M i j * (P i k * Q j k) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, M i j * (P i k * Q j k) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [dotProduct, mulVec]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem frob_self_eq_sum_cols (P : Matrix ι κ ℝ) :
    frob P P = ∑ k, (fun i ↦ P i k) ⬝ᵥ (fun i ↦ P i k) := by
  simp only [frob, dotProduct]
  rw [Finset.sum_comm]

/-- If `M` is symmetric and `|yᵀ M y| ≤ ‖y‖²` for every `y`, then `|⟨M, P Qᵀ⟩| ≤ ‖P‖_F ‖Q‖_F`. -/
theorem abs_frob_mul_transpose_le {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (hq : ∀ y : ι → ℝ, |y ⬝ᵥ (M *ᵥ y)| ≤ y ⬝ᵥ y) (P Q : Matrix ι κ ℝ) :
    |frob M (P * Qᵀ)| ≤ frobNorm P * frobNorm Q := by
  rw [frob_mul_transpose]
  set p : κ → ℝ := fun k ↦ Real.sqrt ((fun i ↦ P i k) ⬝ᵥ (fun i ↦ P i k))
  set q : κ → ℝ := fun k ↦ Real.sqrt ((fun i ↦ Q i k) ⬝ᵥ (fun i ↦ Q i k))
  calc |∑ k, (fun i ↦ P i k) ⬝ᵥ (M *ᵥ fun i ↦ Q i k)|
      ≤ ∑ k, |(fun i ↦ P i k) ⬝ᵥ (M *ᵥ fun i ↦ Q i k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, p k * q k := Finset.sum_le_sum fun k _ ↦ abs_bilin_le hM hq _ _
    _ ≤ Real.sqrt (∑ k, p k ^ 2) * Real.sqrt (∑ k, q k ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = frobNorm P * frobNorm Q := by
        simp only [p, q, frobNorm, frob_self_eq_sum_cols]
        congr 2 <;> refine Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt ?_ <;>
          exact dot_self_nonneg _

/-- If `yᵀ M y ≥ -c ‖y‖²` for every `y`, then `⟨M, B Bᵀ⟩ ≥ -c ⟨B, B⟩`. -/
theorem frob_ge_of_quad_ge {M : Matrix ι ι ℝ} {c : ℝ}
    (hq : ∀ y : ι → ℝ, -(c * (y ⬝ᵥ y)) ≤ y ⬝ᵥ (M *ᵥ y)) (B : Matrix ι κ ℝ) :
    -(c * frob B B) ≤ frob M (B * Bᵀ) := by
  rw [frob_mul_transpose, frob_self_eq_sum_cols, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun k _ ↦ hq _

/-- If `|yᵀ M y| ≤ c ‖y‖²` for every `y`, then `|⟨M, B Bᵀ⟩| ≤ c ⟨B, B⟩`. -/
theorem abs_frob_le_of_quad_le {M : Matrix ι ι ℝ} {c : ℝ}
    (hq : ∀ y : ι → ℝ, |y ⬝ᵥ (M *ᵥ y)| ≤ c * (y ⬝ᵥ y)) (B : Matrix ι κ ℝ) :
    |frob M (B * Bᵀ)| ≤ c * frob B B := by
  rw [frob_mul_transpose, frob_self_eq_sum_cols, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hq _)

end MaxCut
