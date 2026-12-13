import Solutions.KSDecoder
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.LinearAlgebra.Matrix.Rank

set_option autoImplicit false

/-!
# Deterministic consequences of rank-two restricted isometry

The polarization and PSD extension used on submitted printed pp.65 and 73.
The random-sign-map RIP probability is a separate theorem: this file proves
the deterministic consequences of the stated rank-two RIP, without assuming
the resulting operator-error bound.
-/

open scoped BigOperators RealInnerProductSpace Matrix

namespace KS1694RIP

section Polarization

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Polarization loses no constant for two unit vectors. -/
theorem polarization_unit (A : E →ₗ[ℝ] F) (x y : E) (δ : ℝ)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hp : |‖A (x + y)‖ ^ 2 - ‖x + y‖ ^ 2| ≤ δ * ‖x + y‖ ^ 2)
    (hm : |‖A (x - y)‖ ^ 2 - ‖x - y‖ ^ 2| ≤ δ * ‖x - y‖ ^ 2) :
    |⟪A x, A y⟫ - ⟪x, y⟫| ≤ δ := by
  rw [map_add, norm_add_sq_real, norm_add_sq_real, hx, hy] at hp
  rw [map_sub, norm_sub_sq_real, norm_sub_sq_real, hx, hy] at hm
  rcases abs_le.mp hp with ⟨hpl, hpu⟩
  rcases abs_le.mp hm with ⟨hml, hmu⟩
  apply abs_le.mpr
  constructor <;> nlinarith

end Polarization

section Matrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Vectorization equips the matrix space with the genuine Frobenius geometry. -/
def flat (X : Matrix ι ι ℝ) : EuclideanSpace ℝ (ι × ι) :=
  WithLp.toLp 2 (fun ij => X ij.1 ij.2)

@[simp] theorem flat_apply (X : Matrix ι ι ℝ) (i j : ι) : flat X (i,j) = X i j := rfl

@[simp] theorem flat_add (X Y : Matrix ι ι ℝ) : flat (X + Y) = flat X + flat Y := rfl
@[simp] theorem flat_sub (X Y : Matrix ι ι ℝ) : flat (X - Y) = flat X - flat Y := rfl
@[simp] theorem flat_smul (c : ℝ) (X : Matrix ι ι ℝ) : flat (c • X) = c • flat X := rfl

/-- The rank-one projector formula, also for nonunit vectors. -/
def projector (u : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.vecMulVec (fun i => u i) (fun i => u i)

@[simp] theorem projector_apply (u : EuclideanSpace ℝ ι) (i j : ι) :
    projector u i j = u i * u j := rfl

theorem projector_hermitian (u : EuclideanSpace ℝ ι) : (projector u).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, projector, Matrix.vecMulVec, mul_comm]

theorem flat_projector_inner (u v : EuclideanSpace ℝ ι) :
    ⟪flat (projector u), flat (projector v)⟫ = ⟪u, v⟫ ^ 2 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
    flat, Matrix.vecMulVec, projector, Matrix.of_apply, Fintype.sum_prod_type]
  rw [pow_two, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem flat_projector_norm (u : EuclideanSpace ℝ ι) (hu : ‖u‖ = 1) :
    ‖flat (projector u)‖ = 1 := by
  have h := flat_projector_inner u u
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu] at h
  nlinarith [norm_nonneg (flat (projector u))]

theorem projector_action (u v : EuclideanSpace ℝ ι) :
    (projector u).toEuclideanLin v = ⟪u, v⟫ • u := by
  ext i
  simp only [Matrix.toEuclideanLin_apply, projector, Matrix.mulVec, dotProduct,
    Matrix.vecMulVec_apply, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A concrete matrix decomposition, derived from the actual orthonormal eigenbasis. -/
theorem spectral_decomposition (X : Matrix ι ι ℝ) (hX : X.IsHermitian) :
    X = ∑ i, hX.eigenvalues i • projector (hX.eigenvectorBasis i) := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    projector_action, smul_smul]
  have h := hX.eigenvectorBasis.sum_repr' (X.toEuclideanLin x)
  simp only [SBM1694Spectral.eigenbasis_coordinate_apply hX] at h
  exact h.symm

theorem flat_sum {κ : Type*} [Fintype κ] (X : κ → Matrix ι ι ℝ) :
    flat (∑ k, X k) = ∑ k, flat (X k) := by
  ext ij
  simp [flat, Matrix.sum_apply]

/-- A two-column factorization verifies the rank premise for polarization. -/
theorem projector_add_smul_rank (u v : EuclideanSpace ℝ ι) (c : ℝ) :
    (projector u + c • projector v).rank ≤ 2 := by
  let L : Matrix ι (Fin 2) ℝ := fun i k => if k = 0 then u i else v i
  let R : Matrix (Fin 2) ι ℝ := fun k j => if k = 0 then u j else c * v j
  have hfactor : projector u + c • projector v = L * R := by
    ext i j
    rw [Matrix.mul_apply]
    simp [L, R, Fin.sum_univ_two, projector, Matrix.vecMulVec]
    ring
  rw [hfactor]
  exact (Matrix.rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Exactly the squared Frobenius norm form of rank-two RIP in (8.6). -/
def RankTwoRIP (A : EuclideanSpace ℝ (ι × ι) →ₗ[ℝ] F) (δ : ℝ) : Prop :=
  ∀ X : Matrix ι ι ℝ, X.IsHermitian → X.rank ≤ 2 →
    |‖A (flat X)‖ ^ 2 - ‖flat X‖ ^ 2| ≤ δ * ‖flat X‖ ^ 2

theorem projector_pairing_error (A : EuclideanSpace ℝ (ι × ι) →ₗ[ℝ] F)
    (δ : ℝ) (hRIP : RankTwoRIP A δ) (u v : EuclideanSpace ℝ ι)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    |⟪A (flat (projector u)), A (flat (projector v))⟫ - ⟪u, v⟫ ^ 2| ≤ δ := by
  rw [← flat_projector_inner]
  apply polarization_unit A _ _ δ (flat_projector_norm u hu) (flat_projector_norm v hv)
  · simpa using hRIP (projector u + projector v)
      ((projector_hermitian u).add (projector_hermitian v))
      (by simpa using projector_add_smul_rank u v 1)
  · simpa using hRIP (projector u - projector v)
      ((projector_hermitian u).sub (projector_hermitian v))
      (by simpa [sub_eq_add_neg] using projector_add_smul_rank u v (-1))

/-- RIP polarization extends from rank-one projectors to every PSD trace-one
matrix. No rank restriction on `X` is needed or supplied. -/
theorem psd_pairing_error (A : EuclideanSpace ℝ (ι × ι) →ₗ[ℝ] F)
    (δ : ℝ) (hRIP : RankTwoRIP A δ) (X : Matrix ι ι ℝ)
    (hX : X.PosSemidef) (htrace : X.trace = 1) (u : EuclideanSpace ℝ ι)
    (hu : ‖u‖ = 1) :
    |⟪A (flat X), A (flat (projector u))⟫ - ⟪u, X.toEuclideanLin u⟫| ≤ δ := by
  let ev := hX.isHermitian.eigenvalues
  let b := hX.isHermitian.eigenvectorBasis
  have hsum : ∑ i, ev i = 1 := hX.isHermitian.trace_eq_sum_eigenvalues.symm.trans htrace
  have heq : ⟪A (flat X), A (flat (projector u))⟫ - ⟪u, X.toEuclideanLin u⟫ =
      ∑ i, ev i * (⟪A (flat (projector (b i))), A (flat (projector u))⟫ -
        ⟪b i, u⟫ ^ 2) := by
    rw [SBM1694Spectral.rayleigh_eq_sum_eigenvalues hX.isHermitian]
    nth_rw 1 [spectral_decomposition X hX.isHermitian]
    simp only [flat_sum, flat_smul, map_sum, map_smul, sum_inner,
      real_inner_smul_left,
      mul_sub, Finset.sum_sub_distrib, ev, b]
  rw [heq]
  calc
    _ ≤ ∑ i, |ev i * (⟪A (flat (projector (b i))), A (flat (projector u))⟫ -
        ⟪b i, u⟫ ^ 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ev i * δ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (hX.eigenvalues_nonneg i)]
      exact mul_le_mul_of_nonneg_left
        (projector_pairing_error A δ hRIP (b i) u (b.orthonormal.1 i) hu)
        (hX.eigenvalues_nonneg i)
    _ = δ := by rw [← Finset.sum_mul, hsum, one_mul]

end Matrices

end KS1694RIP
