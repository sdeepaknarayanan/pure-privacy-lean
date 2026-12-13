module

public import ListDecoding.CertificateRawTrace
public import ListDecoding.CertificateDecoder

/-! Moment matrices read directly from a finite certificate functional. -/

@[expose] public section

open Matrix MvPolynomial SoS MaxCut ListDecoding.PSDRepair
open scoped BigOperators

namespace ListDecoding.CertificateMomentMatrices

variable {σ : Type*} {d D : ℕ}

/-- A real linear combination of polynomial coordinates. -/
noncomputable def polynomialDirection (p : Fin d → MvPolynomial σ ℝ) (u : Fin d → ℝ) :
    MvPolynomial σ ℝ := ∑ i, C (u i) * p i

/-- The symmetric second moment obtained by evaluating coordinate products. -/
noncomputable def secondMoment (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (p : Fin d → MvPolynomial σ ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => L (p i * p j)

theorem secondMoment_isSymm (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (p : Fin d → MvPolynomial σ ℝ) : (secondMoment L p).IsSymm := by
  ext i j
  change L (p j * p i) = L (p i * p j)
  rw [mul_comm]

theorem secondMoment_quad (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (p : Fin d → MvPolynomial σ ℝ) (u : Fin d → ℝ) :
    quad (secondMoment L p) u = L (polynomialDirection p u ^ 2) := by
  simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum, polynomialDirection, pow_two,
    Finset.sum_mul, map_sum, secondMoment]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show (C (u j) * p j) * (C (u i) * p i) = C (u i) * (C (u j) * (p i * p j)) by ring]
  simp only [C_mul', map_smul, smul_eq_mul]
  ring

theorem secondMoment_trace (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (p : Fin d → MvPolynomial σ ℝ) : Matrix.trace (secondMoment L p) = L (∑ i, p i ^ 2) := by
  simp only [Matrix.trace, Matrix.diag, secondMoment, pow_two, map_sum]

theorem polynomialDirection_degree (p : Fin d → MvPolynomial σ ℝ) (u : Fin d → ℝ) {b : ℕ}
    (hp : ∀ i, (p i).totalDegree ≤ b) : (polynomialDirection p u).totalDegree ≤ b := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_C_mul_le _ _).trans (hp i)

theorem polynomialDirection_norm (p : Fin d → MvPolynomial σ ℝ) (u : Fin d → ℝ) {B : ℝ}
    (hp : ∀ i, coeffNorm1 (p i) ≤ B) :
    coeffNorm1 (polynomialDirection p u) ≤ (d : ℝ) * (Real.sqrt (u ⬝ᵥ u) * B) := by
  unfold polynomialDirection
  have hu (i : Fin d) : |u i| ≤ Real.sqrt (u ⬝ᵥ u) := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    rw [dot_self_eq_sum]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)
  simpa only [Finset.card_univ, Fintype.card_fin] using
    (coeffNorm1_sum_le_card_mul Finset.univ (fun i => C (u i) * p i) (fun i _ => by
      rw [coeffNorm1_C_mul]
      exact mul_le_mul (hu i) (hp i) (coeffNorm1_nonneg _) (Real.sqrt_nonneg _)))

/-- A uniform quadratic form test on unit vectors implies the dense PSD condition. -/
theorem isPSD_of_unit {A : Matrix (Fin d) (Fin d) ℝ} (hSym : A.IsSymm)
    (h : ∀ u : Fin d → ℝ, u ⬝ᵥ u = 1 → 0 ≤ quad A u) : IsPSD A := by
  refine ⟨hSym, ?_⟩
  intro u
  by_cases hu : u = 0
  · simp [hu]
  have hu₀ : 0 < u ⬝ᵥ u := by
    rw [dot_self_eq_sum]
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := Function.ne_iff.mp hu
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  let r := Real.sqrt (u ⬝ᵥ u)
  let v := r⁻¹ • u
  have hr : 0 < r := Real.sqrt_pos.mpr hu₀
  have hr₂ : r ^ 2 = u ⬝ᵥ u := Real.sq_sqrt hu₀.le
  have hv : v ⬝ᵥ v = 1 := by
    dsimp only [v]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hr₂]
    field_simp
  have hq := h v hv
  have hvu : u = r • v := by
    dsimp only [v]
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  change 0 ≤ quad A u
  rw [hvu, quad, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  exact mul_nonneg hr.le (mul_nonneg hr.le hq)

/-- Local square positivity gives the numerical diagonal repair whenever
the budget absorbs the coefficient norm of a unit test polynomial. -/
theorem secondMoment_shift_psd (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (p : Fin d → MvPolynomial σ ℝ) {b : ℕ} {B δ e : ℝ}
    (hδ : 0 ≤ δ) (hD : 2 * b ≤ D)
    (hpD : ∀ i, (p i).totalDegree ≤ b) (hpB : ∀ i, coeffNorm1 (p i) ≤ B)
    (hpos : LocalCertificate L D 1 δ) (hBudget : δ * ((d : ℝ) * B) ^ 2 ≤ e) :
    IsPSD (secondMoment L p + e • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  apply isPSD_of_unit
  · unfold Matrix.IsSymm
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, (secondMoment_isSymm L p).eq]
  intro u hu
  have hTest := polynomialDirection_degree p u hpD
  have hN := polynomialDirection_norm p u hpB
  rw [hu, Real.sqrt_one, one_mul] at hN
  have hL := decoder_local_square_lower (p := polynomialDirection p u) hδ hpos (by
    simp only [totalDegree_one]
    omega)
  rw [one_mul] at hL
  have hn := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (coeffNorm1_nonneg _) hN 2) hδ
  rw [CertificateUtility.quad_shift, hu, mul_one, secondMoment_quad]
  linarith only [hL, hn, hBudget]

end ListDecoding.CertificateMomentMatrices
