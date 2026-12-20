module

public import MaxCut.LinAlg

/-!
# Spectral calculus for real symmetric matrices

For a real symmetric matrix `M = U diag(λ) Uᵀ` (Mathlib's spectral theorem) and a function
`g : ℝ → ℝ`, `MaxCut.specFun hM g = U diag(g ∘ λ) Uᵀ`. We record the three facts that Section 9
uses about the parts of `M` with large and small eigenvalues:

* `quad_specFun`: `yᵀ g(M) y = ∑ⱼ g(λⱼ) zⱼ²` with `z = Uᵀ y`, and `∑ⱼ zⱼ² = yᵀ y`;
* `frob_specFun_self`: `‖g(M)‖_F² = ∑ⱼ g(λⱼ)²`;
* `specFun_id`, `specFun_sub`: `id(M) = M` and `g(M) - h(M) = (g - h)(M)`.
-/

@[expose] public section

open Matrix

namespace MaxCut

variable {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}

/-- The orthogonal matrix of eigenvectors, as a real matrix. -/
noncomputable def eigU (hM : M.IsHermitian) : Matrix n n ℝ := (hM.eigenvectorUnitary : Matrix n n ℝ)

theorem eigU_transpose_mul (hM : M.IsHermitian) : (eigU hM)ᵀ * eigU hM = 1 := by
  have h := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  simpa [eigU, Unitary.coe_star, Matrix.star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] using h

theorem eigU_mul_transpose (hM : M.IsHermitian) : eigU hM * (eigU hM)ᵀ = 1 := by
  have h := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  simpa [eigU, Unitary.coe_star, Matrix.star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] using h

/-- `g(M) = U diag(g ∘ λ) Uᵀ`. -/
noncomputable def specFun (hM : M.IsHermitian) (g : ℝ → ℝ) : Matrix n n ℝ :=
  eigU hM * diagonal (g ∘ hM.eigenvalues) * (eigU hM)ᵀ

theorem specFun_id (hM : M.IsHermitian) : specFun hM id = M := by
  have h := hM.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial] at h
  rw [specFun, eigU]
  conv_rhs => rw [h]
  rfl

theorem specFun_sub (hM : M.IsHermitian) (g h : ℝ → ℝ) :
    specFun hM g - specFun hM h = specFun hM (g - h) := by
  simp only [specFun]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
  rfl

theorem specFun_isSymm (hM : M.IsHermitian) (g : ℝ → ℝ) : (specFun hM g).IsSymm := by
  simp only [IsSymm, specFun, transpose_mul, transpose_transpose, diagonal_transpose,
    Matrix.mul_assoc]

/-- The coordinates `z = Uᵀ y` of `y` in the eigenbasis. -/
noncomputable def eigCoord (hM : M.IsHermitian) (y : n → ℝ) : n → ℝ := (eigU hM)ᵀ *ᵥ y

theorem sum_eigCoord_sq (hM : M.IsHermitian) (y : n → ℝ) :
    ∑ j, eigCoord hM y j ^ 2 = y ⬝ᵥ y := by
  have : eigCoord hM y ⬝ᵥ eigCoord hM y = y ⬝ᵥ y := by
    rw [eigCoord, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, eigU_mul_transpose,
      one_mulVec]
  rw [← this, dotProduct]
  simp [sq]

theorem quad_specFun (hM : M.IsHermitian) (g : ℝ → ℝ) (y : n → ℝ) :
    y ⬝ᵥ (specFun hM g *ᵥ y) = ∑ j, g (hM.eigenvalues j) * eigCoord hM y j ^ 2 := by
  have e1 : specFun hM g *ᵥ y =
      eigU hM *ᵥ (diagonal (g ∘ hM.eigenvalues) *ᵥ eigCoord hM y) := by
    simp only [specFun, eigCoord, mulVec_mulVec, Matrix.mul_assoc]
  have e2 : ∀ w : n → ℝ, y ⬝ᵥ (eigU hM *ᵥ w) = eigCoord hM y ⬝ᵥ w := by
    intro w
    rw [dotProduct_mulVec, eigCoord, mulVec_transpose]
  rw [e1, e2, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mulVec_diagonal, Function.comp_apply]
  ring

omit [DecidableEq n] in
theorem frob_eq_trace_mul_transpose (A : Matrix n n ℝ) : frob A A = trace (A * Aᵀ) := by
  simp [frob, Matrix.trace, Matrix.mul_apply]

theorem frob_specFun_self (hM : M.IsHermitian) (g : ℝ → ℝ) :
    frob (specFun hM g) (specFun hM g) = ∑ j, g (hM.eigenvalues j) ^ 2 := by
  rw [frob_eq_trace_mul_transpose]
  have hT := specFun_isSymm hM g
  rw [hT.eq, specFun]
  set U := eigU hM
  set D := diagonal (g ∘ hM.eigenvalues)
  have : U * D * Uᵀ * (U * D * Uᵀ) = U * (D * D) * Uᵀ := by
    calc U * D * Uᵀ * (U * D * Uᵀ) = U * D * (Uᵀ * U) * D * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (D * D) * Uᵀ := by rw [eigU_transpose_mul, Matrix.mul_one, Matrix.mul_assoc U]
  rw [this, trace_mul_comm, ← Matrix.mul_assoc, eigU_transpose_mul, Matrix.one_mul,
    diagonal_mul_diagonal, trace_diagonal]
  simp [sq]

/-- `yᵀ M y = ∑ⱼ λⱼ zⱼ²`. -/
theorem quad_eq_sum (hM : M.IsHermitian) (y : n → ℝ) :
    y ⬝ᵥ (M *ᵥ y) = ∑ j, hM.eigenvalues j * eigCoord hM y j ^ 2 := by
  conv_lhs => rw [← specFun_id hM]
  exact quad_specFun hM id y

/-- If `|yᵀ M y| ≤ c yᵀ y` for every `y`, then every eigenvalue satisfies `|λⱼ| ≤ c`. -/
theorem abs_eigenvalue_le (hM : M.IsHermitian) {c : ℝ}
    (hq : ∀ y : n → ℝ, |y ⬝ᵥ (M *ᵥ y)| ≤ c * (y ⬝ᵥ y)) (j : n) :
    |hM.eigenvalues j| ≤ c := by
  set y := eigU hM *ᵥ Pi.single j 1
  have hz : eigCoord hM y = Pi.single j 1 := by
    rw [eigCoord, mulVec_mulVec, eigU_transpose_mul, one_mulVec]
  have hyy : y ⬝ᵥ y = 1 := by
    rw [← sum_eigCoord_sq hM, hz]
    simp [Pi.single_apply]
  have := hq y
  rw [quad_eq_sum hM, hz, hyy, mul_one] at this
  simpa [Pi.single_apply] using this

end MaxCut

namespace MaxCut

variable {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}

open Matrix

/-! ### Weights on eigen-indices -/

/-- `U diag(c) Uᵀ` for weights `c` on the eigen-indices. -/
noncomputable def specIdx (hM : M.IsHermitian) (c : n → ℝ) : Matrix n n ℝ :=
  eigU hM * diagonal c * (eigU hM)ᵀ

theorem specFun_eq_specIdx (hM : M.IsHermitian) (g : ℝ → ℝ) :
    specFun hM g = specIdx hM (g ∘ hM.eigenvalues) := rfl

theorem specIdx_isSymm (hM : M.IsHermitian) (c : n → ℝ) : (specIdx hM c).IsSymm := by
  simp only [IsSymm, specIdx, transpose_mul, transpose_transpose, diagonal_transpose,
    Matrix.mul_assoc]

theorem specIdx_add (hM : M.IsHermitian) (c c' : n → ℝ) :
    specIdx hM c + specIdx hM c' = specIdx hM (c + c') := by
  simp only [specIdx]
  rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
  rfl

theorem specIdx_sub (hM : M.IsHermitian) (c c' : n → ℝ) :
    specIdx hM c - specIdx hM c' = specIdx hM (c - c') := by
  simp only [specIdx]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
  rfl

theorem specIdx_sum {ι : Type*} (hM : M.IsHermitian) (s : Finset ι) (c : ι → n → ℝ) :
    ∑ i ∈ s, specIdx hM (c i) = specIdx hM (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [specIdx]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, specIdx_add]

theorem specIdx_eigenvalues (hM : M.IsHermitian) : specIdx hM hM.eigenvalues = M :=
  specFun_id hM

omit [DecidableEq n] in
theorem frob_eq_trace_mul_transpose' (A B : Matrix n n ℝ) : frob A B = trace (A * Bᵀ) := by
  simp [frob, Matrix.trace, Matrix.mul_apply]

theorem frob_specIdx (hM : M.IsHermitian) (c c' : n → ℝ) :
    frob (specIdx hM c) (specIdx hM c') = ∑ j, c j * c' j := by
  rw [frob_eq_trace_mul_transpose', (specIdx_isSymm hM c').eq, specIdx, specIdx]
  set U := eigU hM
  have : U * diagonal c * Uᵀ * (U * diagonal c' * Uᵀ) = U * (diagonal c * diagonal c') * Uᵀ := by
    calc U * diagonal c * Uᵀ * (U * diagonal c' * Uᵀ)
        = U * diagonal c * (Uᵀ * U) * diagonal c' * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [eigU_transpose_mul, Matrix.mul_one, Matrix.mul_assoc U]
  rw [this, trace_mul_comm, ← Matrix.mul_assoc, eigU_transpose_mul, Matrix.one_mul,
    diagonal_mul_diagonal, trace_diagonal]

theorem quad_specIdx (hM : M.IsHermitian) (c : n → ℝ) (y : n → ℝ) :
    y ⬝ᵥ (specIdx hM c *ᵥ y) = ∑ j, c j * eigCoord hM y j ^ 2 := by
  have e1 : specIdx hM c *ᵥ y = eigU hM *ᵥ (diagonal c *ᵥ eigCoord hM y) := by
    simp only [specIdx, eigCoord, mulVec_mulVec, Matrix.mul_assoc]
  have e2 : ∀ w : n → ℝ, y ⬝ᵥ (eigU hM *ᵥ w) = eigCoord hM y ⬝ᵥ w := by
    intro w
    rw [dotProduct_mulVec, eigCoord, mulVec_transpose]
  rw [e1, e2, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mulVec_diagonal]
  ring

theorem rank_specIdx_le (hM : M.IsHermitian) (c : n → ℝ) :
    (specIdx hM c).rank ≤ (Finset.univ.filter fun j ↦ c j ≠ 0).card := by
  refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
  rw [rank_diagonal, Fintype.card_subtype]

end MaxCut
