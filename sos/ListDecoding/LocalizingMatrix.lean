module

public import ListDecoding.CertificateSubstitution
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Matrix representations of the certificate inequalities

A coefficient vector represents a test polynomial in a finite monomial basis. Its
quadratic form in the localizing matrix is the certificate evaluation on a localized
square. This gives the affine PSD constraints used by the finite feasibility test.
-/

@[expose] public section

open Matrix MvPolynomial SoS Finset

namespace ListDecoding

/-- The polynomial whose coefficients in the supplied monomial list are `x`. -/
noncomputable def basisPolynomial {σ I : Type*} [Fintype I] (m : I → σ →₀ ℕ)
    (x : I → ℝ) : MvPolynomial σ ℝ :=
  ∑ i, C (x i) * monomial (m i) 1

/-- The localizing matrix has entries given by one moment-functional evaluation. -/
noncomputable def localizingMatrix {σ I : Type*} (m : I → σ →₀ ℕ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (g : MvPolynomial σ ℝ) : Matrix I I ℝ :=
  fun i j => L (g * (monomial (m i) 1 * monomial (m j) 1))

theorem localizingMatrix_form {σ I : Type*} [Fintype I] (m : I → σ →₀ ℕ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (g : MvPolynomial σ ℝ) (x : I → ℝ) :
    x ⬝ᵥ (localizingMatrix m L g *ᵥ x) = L (g * basisPolynomial m x ^ 2) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, localizingMatrix, basisPolynomial, pow_two,
    Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show g * ((C (x j) * monomial (m j) 1) * (C (x i) * monomial (m i) 1)) =
    C (x i) * (C (x j) * (g * (monomial (m i) 1 * monomial (m j) 1))) by ring]
  simp only [C_mul', map_smul, smul_eq_mul]
  ring

private theorem coeff_basisPolynomial_at {σ I : Type*} [Fintype I]
    (m : I → σ →₀ ℕ) (hm : Function.Injective m) (x : I → ℝ) (i : I) :
    (basisPolynomial m x).coeff (m i) = x i := by
  classical
  simp only [basisPolynomial, coeff_sum, C_mul_monomial, mul_one, coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    exact ite_eq_right (fun h => hj (hm h))
  · simp

/-- The coefficient norm of a polynomial in an injective basis is exactly the vector norm. -/
theorem coeffNorm_basisPolynomial {σ I : Type*} [Fintype I]
    (m : I → σ →₀ ℕ) (hm : Function.Injective m) (x : I → ℝ) :
    coeffNorm (basisPolynomial m x) ^ 2 = ∑ i, (x i) ^ 2 := by
  classical
  have hs : (basisPolynomial m x).support ⊆ Finset.univ.image m := by
    intro a ha
    rw [mem_support_iff] at ha
    by_contra h
    apply ha
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at h
    simp [basisPolynomial, C_mul_monomial, coeff_monomial, h]
  rw [coeffNorm_eq_of_support_subset hs, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Finset.sum_image (hm.injOn)]
  simp only [coeff_basisPolynomial_at m hm x]

/-- A semidefinite lower bound on the localizing matrix gives the corresponding
relaxed certificate inequality for every polynomial represented in the basis. -/
theorem localizingMatrix_lower {σ I : Type*} [Fintype I] [DecidableEq I]
    (m : I → σ →₀ ℕ) (hm : Function.Injective m)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (g : MvPolynomial σ ℝ) (s : ℝ)
    (hPSD : (localizingMatrix m L g + s • (1 : Matrix I I ℝ)).PosSemidef) (x : I → ℝ) :
    -(s * coeffNorm (basisPolynomial m x) ^ 2) ≤ L (g * basisPolynomial m x ^ 2) := by
  have h := hPSD.dotProduct_mulVec_nonneg x
  rw [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    localizingMatrix_form] at h
  rw [coeffNorm_basisPolynomial m hm]
  rw [dotProduct] at h
  simp only [smul_eq_mul, pow_two] at h ⊢
  linarith

end ListDecoding
