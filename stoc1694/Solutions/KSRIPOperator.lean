import Solutions.KSRestrictedIsometry

set_option autoImplicit false

/-!
The actual symmetric adjoint and its operator bounds from rank-two RIP.
This is the deterministic p.65 bridge to `KSDecoder`, not the random RIP event.
-/

open scoped BigOperators RealInnerProductSpace Matrix

namespace KS1694RIP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem quadratic_eq_flat_inner (B : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) :
    ⟪u, B.toEuclideanLin u⟫ = ⟪flat B, flat (projector u)⟫ := by
  simp only [Matrix.toEuclideanLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, star_trivial, Matrix.mulVec, flat, projector,
    Matrix.vecMulVec_apply, Fintype.sum_prod_type]
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Unit quadratic-form control implies the actual Euclidean operator norm bound. -/
theorem operator_norm_le_of_unit_quadratic (B : Matrix ι ι ℝ) (hB : B.IsHermitian)
    (C : ℝ) (hC : 0 ≤ C)
    (hquad : ∀ u : EuclideanSpace ℝ ι, ‖u‖ = 1 → |⟪u, B.toEuclideanLin u⟫| ≤ C) :
    ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤ C := by
  let b := hB.eigenvectorBasis
  have hev (i : ι) : |hB.eigenvalues i| ≤ C := by
    have hi := hquad (b i) (b.orthonormal.1 i)
    have he : B.toEuclideanLin (b i) = hB.eigenvalues i • b i := by
      ext j
      exact congrFun (hB.mulVec_eigenvectorBasis i) j
    simpa [he, real_inner_smul_right, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i] using hi
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro u
  have hs : ‖B.toEuclideanLin u‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
    rw [← b.sum_sq_inner_right (B.toEuclideanLin u)]
    calc
      _ = ∑ i, (hB.eigenvalues i) ^ 2 * ⟪b i, u⟫ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [SBM1694Spectral.eigenbasis_coordinate_apply hB]
        ring
      _ ≤ ∑ i, C ^ 2 * ⟪b i, u⟫ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        nlinarith [hev i, abs_nonneg (hB.eigenvalues i), sq_abs (hB.eigenvalues i)]
      _ = _ := by rw [← Finset.mul_sum, b.sum_sq_inner_right]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hs

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The adjoint on symmetric matrices is the symmetric part of the full
Frobenius adjoint; this also handles maps originally defined only on symmetric inputs. -/
noncomputable def symmetricAdjoint
    (A : EuclideanSpace ℝ (ι × ι) →L[ℝ] F) (q : F) : Matrix ι ι ℝ :=
  fun i j => ((A.adjoint q) (i,j) + (A.adjoint q) (j,i)) / 2

theorem symmetricAdjoint_hermitian (A : EuclideanSpace ℝ (ι × ι) →L[ℝ] F) (q : F) :
    (symmetricAdjoint A q).IsHermitian := by
  ext i j
  simp [symmetricAdjoint, Matrix.conjTranspose_apply, add_comm]

theorem symmetricAdjoint_quadratic
    (A : EuclideanSpace ℝ (ι × ι) →L[ℝ] F) (q : F) (u : EuclideanSpace ℝ ι) :
    ⟪u, (symmetricAdjoint A q).toEuclideanLin u⟫ = ⟪q, A (flat (projector u))⟫ := by
  rw [quadratic_eq_flat_inner, ← A.adjoint_inner_left]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
    flat, projector, Matrix.vecMulVec_apply, symmetricAdjoint, Fintype.sum_prod_type]
  have hswap : (∑ i, ∑ j, u i * u j * (A.adjoint q) (j,i)) =
      ∑ i, ∑ j, u i * u j * (A.adjoint q) (i,j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [← mul_div_assoc, mul_add, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [hswap]
  ring

/-- The first p.65 operator inequality, including high-rank PSD inputs. -/
theorem psd_adjoint_error (A : EuclideanSpace ℝ (ι × ι) →L[ℝ] F)
    (δ : ℝ) (hδ : 0 ≤ δ) (hRIP : RankTwoRIP A.toLinearMap δ)
    (X : Matrix ι ι ℝ) (hX : X.PosSemidef) (htrace : X.trace = 1) :
    ‖(symmetricAdjoint A (A (flat X)) - X).toEuclideanLin.toContinuousLinearMap‖ ≤ δ := by
  apply operator_norm_le_of_unit_quadratic _
    ((symmetricAdjoint_hermitian A _).sub hX.isHermitian) δ hδ
  intro u hu
  simpa only [map_sub, LinearMap.sub_apply, inner_sub_right,
    symmetricAdjoint_quadratic, ContinuousLinearMap.coe_coe] using psd_pairing_error A.toLinearMap δ hRIP X hX htrace u hu

theorem projector_sketch_norm (A : EuclideanSpace ℝ (ι × ι) →L[ℝ] F)
    (δ : ℝ) (hδ : 0 ≤ δ) (hRIP : RankTwoRIP A.toLinearMap δ)
    (u : EuclideanSpace ℝ ι) (hu : ‖u‖ = 1) :
    ‖A (flat (projector u))‖ ≤ Real.sqrt (1 + δ) := by
  have hr := hRIP (projector u) (projector_hermitian u)
    ((Matrix.rank_vecMulVec_le _ _).trans (by norm_num))
  simp only [ContinuousLinearMap.coe_coe] at hr
  rw [flat_projector_norm u hu] at hr
  have hh := (abs_le.mp hr).2
  have hs := Real.sq_sqrt (show 0 ≤ 1 + δ by linarith)
  nlinarith [Real.sqrt_nonneg (1 + δ), norm_nonneg (A (flat (projector u)))]

/-- The sketch of every trace-one PSD matrix has norm at most `sqrt(1+δ)`. -/
theorem psd_sketch_norm (A : EuclideanSpace ℝ (ι × ι) →L[ℝ] F)
    (δ : ℝ) (hδ : 0 ≤ δ) (hRIP : RankTwoRIP A.toLinearMap δ)
    (X : Matrix ι ι ℝ) (hX : X.PosSemidef) (htrace : X.trace = 1) :
    ‖A (flat X)‖ ≤ Real.sqrt (1 + δ) := by
  have hsum : ∑ i, hX.isHermitian.eigenvalues i = 1 :=
    hX.isHermitian.trace_eq_sum_eigenvalues.symm.trans htrace
  rw [spectral_decomposition X hX.isHermitian, flat_sum, map_sum]
  calc
    _ ≤ ∑ i, ‖A (flat (hX.isHermitian.eigenvalues i •
        projector (hX.isHermitian.eigenvectorBasis i)))‖ := norm_sum_le _ _
    _ ≤ ∑ i, hX.isHermitian.eigenvalues i * Real.sqrt (1 + δ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [flat_smul, map_smul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (hX.eigenvalues_nonneg i)]
      exact mul_le_mul_of_nonneg_left
        (projector_sketch_norm A δ hδ hRIP _ (hX.isHermitian.eigenvectorBasis.orthonormal.1 i))
        (hX.eigenvalues_nonneg i)
    _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]

/-- The second p.65 operator inequality for arbitrary sketch-space vectors. -/
theorem adjoint_operator_norm (A : EuclideanSpace ℝ (ι × ι) →L[ℝ] F)
    (δ : ℝ) (hδ : 0 ≤ δ) (hRIP : RankTwoRIP A.toLinearMap δ) (q : F) :
    ‖(symmetricAdjoint A q).toEuclideanLin.toContinuousLinearMap‖ ≤
      Real.sqrt (1 + δ) * ‖q‖ := by
  apply operator_norm_le_of_unit_quadratic _ (symmetricAdjoint_hermitian A q) _ (by positivity)
  intro u hu
  rw [symmetricAdjoint_quadratic]
  calc
    _ ≤ ‖q‖ * ‖A (flat (projector u))‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖q‖ * Real.sqrt (1 + δ) := mul_le_mul_of_nonneg_left
      (projector_sketch_norm A δ hδ hRIP u hu) (norm_nonneg _)
    _ = _ := mul_comm _ _

/-- The residual bound is converted into the actual decoded matrix error. -/
theorem decoded_psd_error (A : EuclideanSpace ℝ (ι × ι) →L[ℝ] F)
    (δ r : ℝ) (hδ : 0 ≤ δ) (hr : 0 ≤ r) (hRIP : RankTwoRIP A.toLinearMap δ)
    (X : Matrix ι ι ℝ) (hX : X.PosSemidef) (htrace : X.trace = 1)
    (z : F) (hres : ‖z - A (flat X)‖ ≤ r) :
    ‖(symmetricAdjoint A z - X).toEuclideanLin.toContinuousLinearMap‖ ≤
      δ + Real.sqrt (1 + δ) * r := by
  apply operator_norm_le_of_unit_quadratic _
    ((symmetricAdjoint_hermitian A z).sub hX.isHermitian) _ (by positivity)
  intro u hu
  simp only [map_sub, LinearMap.sub_apply, inner_sub_right, symmetricAdjoint_quadratic]
  have hid : ⟪z, A (flat (projector u))⟫ - ⟪u, X.toEuclideanLin u⟫ =
      (⟪A (flat X), A (flat (projector u))⟫ - ⟪u, X.toEuclideanLin u⟫) +
      ⟪z - A (flat X), A (flat (projector u))⟫ := by
    rw [inner_sub_left]
    ring
  rw [hid]
  have hp := psd_pairing_error A.toLinearMap δ hRIP X hX htrace u hu
  calc
    _ ≤ |⟪A (flat X), A (flat (projector u))⟫ - ⟪u, X.toEuclideanLin u⟫| +
      |⟪z - A (flat X), A (flat (projector u))⟫| := abs_add_le _ _
    _ ≤ δ + ‖z - A (flat X)‖ * ‖A (flat (projector u))‖ :=
      add_le_add hp (abs_real_inner_le_norm _ _)
    _ ≤ δ + r * Real.sqrt (1 + δ) := add_le_add (le_refl δ)
      (mul_le_mul hres (projector_sketch_norm A δ hδ hRIP u hu) (norm_nonneg _) hr)
    _ = _ := by ring

end KS1694RIP
