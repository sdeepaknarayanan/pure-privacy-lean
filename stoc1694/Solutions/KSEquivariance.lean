import Solutions.KSRelabel

set_option autoImplicit false

/-!
# Permutation equivariance of the certificate construction

Source: STOC 2027 submission 1694, Lemma 8.8 and Proposition 8.5 (printed
pp.68-70): "all operations are permutation-equivariant, so the probability
estimates are uniform over balanced planted vectors".

With `relabel π G` and `MatEquivariant` from `Solutions/KSRelabel.lean`, this
file proves that every matrix in the certificate construction is equivariant
under a relabelling of the vertices:

* the truncated adjacency matrix, the retained degrees, the walk matrix `W_G`,
  the filtered Bethe-Hessian `H_G`, the walk witness `W_G H_G W_G` and the
  certificate matrix `Q_G`;
* `MatEquivariant` is closed under `1`, `+`, `-`, scalar multiples, products,
  powers and transposes.

Consequences of equivariance of `F`: the signed quadratic form of
`F (relabel π G)` at `x` is that of `F G` at `x ∘ π`, the number of positive
eigenvalues is unchanged, and so is `PosIndexLE`.

Everything here is deterministic and holds for every `n`, including `n = 0`.
-/

open scoped BigOperators
open PurePrivacy1694.KSMain

namespace PurePrivacy1694.KSCert

variable {n : ℕ}

/-! ## Adjacency, degrees and walks -/

private theorem adj_of_lt (G : Graph n) {i j : Fin n} (h : i < j) :
    adj G i j = G ⟨(i, j), h⟩ := by
  unfold adj
  rw [dif_pos h]

/-- Adjacency in `relabel π G` at `(i, j)` is adjacency in `G` at `(π⁻¹ i, π⁻¹ j)`. -/
theorem adj_relabel (π : Equiv.Perm (Fin n)) (G : Graph n) (i j : Fin n) :
    adj (relabel π G) i j = adj G (π.symm i) (π.symm j) := by
  rcases lt_trichotomy i j with h | h | h
  · rw [adj_of_lt _ h]
    rfl
  · subst h
    rw [adj_self, adj_self]
  · rw [adj_comm, adj_of_lt _ h, adj_comm G]
    rfl

/-- The degree of `i` in `relabel π G` is the degree of `π⁻¹ i` in `G`. -/
theorem degree_relabel (π : Equiv.Perm (Fin n)) (G : Graph n) (i : Fin n) :
    degree (relabel π G) i = degree G (π.symm i) := by
  unfold degree
  refine Finset.card_equiv π.symm fun j => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, adj_relabel]

/-- Truncated adjacency in `relabel π G` is truncated adjacency in `G` at the preimages. -/
theorem truncAdj_relabel (B : ℕ) (π : Equiv.Perm (Fin n)) (G : Graph n) (i j : Fin n) :
    truncAdj B (relabel π G) i j = truncAdj B G (π.symm i) (π.symm j) := by
  unfold truncAdj
  rw [adj_relabel, degree_relabel, degree_relabel]

/-- Nonbacktracking walks from `i` to `j` in `relabel π G` correspond, by composition with
`π⁻¹`, to nonbacktracking walks from `π⁻¹ i` to `π⁻¹ j` in `G`. -/
theorem nbWalks_relabel (B ℓ : ℕ) (π : Equiv.Perm (Fin n)) (G : Graph n) (i j : Fin n) :
    nbWalks B ℓ (relabel π G) i j = nbWalks B ℓ G (π.symm i) (π.symm j) := by
  unfold nbWalks
  refine Finset.card_equiv (Equiv.arrowCongr (Equiv.refl (Fin (ℓ + 1))) π.symm) fun w => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, truncAdj_relabel,
    Equiv.arrowCongr_apply, Equiv.refl_symm, Function.comp_apply, Equiv.refl_apply,
    EmbeddingLike.apply_eq_iff_eq, ne_eq]

/-! ## Closure rules for `MatEquivariant` -/

/-- The identity matrix is equivariant. -/
theorem MatEquivariant.one :
    MatEquivariant (fun _ : Graph n => (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  intro π G i j
  simp only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]

/-- Sums of equivariant matrices are equivariant. -/
theorem MatEquivariant.add {F F' : Graph n → Matrix (Fin n) (Fin n) ℝ}
    (h : MatEquivariant F) (h' : MatEquivariant F') : MatEquivariant (fun G => F G + F' G) := by
  intro π G i j
  simp only [Matrix.add_apply, h π G, h' π G]

/-- Differences of equivariant matrices are equivariant. -/
theorem MatEquivariant.sub {F F' : Graph n → Matrix (Fin n) (Fin n) ℝ}
    (h : MatEquivariant F) (h' : MatEquivariant F') : MatEquivariant (fun G => F G - F' G) := by
  intro π G i j
  simp only [Matrix.sub_apply, h π G, h' π G]

/-- Scalar multiples of an equivariant matrix are equivariant. -/
theorem MatEquivariant.smul {F : Graph n → Matrix (Fin n) (Fin n) ℝ} (c : ℝ)
    (h : MatEquivariant F) : MatEquivariant (fun G => c • F G) := by
  intro π G i j
  simp only [Matrix.smul_apply, h π G]

/-- Products of equivariant matrices are equivariant. -/
theorem MatEquivariant.mul {F F' : Graph n → Matrix (Fin n) (Fin n) ℝ}
    (h : MatEquivariant F) (h' : MatEquivariant F') : MatEquivariant (fun G => F G * F' G) := by
  intro π G i j
  simp only [Matrix.mul_apply, h π G, h' π G]
  exact Equiv.sum_comp π.symm fun a => F G (π.symm i) a * F' G a (π.symm j)

/-- Powers of an equivariant matrix are equivariant. -/
theorem MatEquivariant.pow {F : Graph n → Matrix (Fin n) (Fin n) ℝ}
    (h : MatEquivariant F) (k : ℕ) : MatEquivariant (fun G => F G ^ k) := by
  induction k with
  | zero =>
    have e : (fun G => F G ^ 0) = fun _ : Graph n => (1 : Matrix (Fin n) (Fin n) ℝ) := by
      funext G
      exact pow_zero (F G)
    rw [e]
    exact MatEquivariant.one
  | succ k ih =>
    have e : (fun G => F G ^ (k + 1)) = fun G => F G ^ k * F G := by
      funext G
      exact pow_succ (F G) k
    rw [e]
    exact ih.mul h

/-- The transpose of an equivariant matrix is equivariant. -/
theorem MatEquivariant.transpose {F : Graph n → Matrix (Fin n) (Fin n) ℝ}
    (h : MatEquivariant F) : MatEquivariant (fun G => (F G).transpose) := by
  intro π G i j
  simp only [Matrix.transpose_apply, h π G]

/-! ## The matrices of the certificate construction -/

/-- The adjacency matrix of the truncated graph is equivariant. -/
theorem truncAdjMatrix_equivariant (B : ℕ) :
    MatEquivariant (fun G : Graph n => truncAdjMatrix B G) := by
  intro π G i j
  simp only [truncAdjMatrix, truncAdj_relabel]

/-- The diagonal matrix of retained degrees is equivariant. -/
theorem retainedDegrees_equivariant (B : ℕ) :
    MatEquivariant (fun G : Graph n => retainedDegrees B G) := by
  intro π G i j
  simp only [retainedDegrees, Matrix.diagonal_apply, degree_relabel,
    EmbeddingLike.apply_eq_iff_eq]

/-- The walk matrix `W_G` is equivariant. -/
theorem walkMatrix_equivariant (B ℓ : ℕ) :
    MatEquivariant (fun G : Graph n => walkMatrix B ℓ G) := by
  intro π G i j
  simp only [walkMatrix, nbWalks_relabel]

/-- The filtered Bethe-Hessian `H_G` is equivariant. -/
theorem filteredBetheHessian_equivariant (B : ℕ) (t : ℝ) :
    MatEquivariant (fun G : Graph n => filteredBetheHessian B t G) :=
  (((truncAdjMatrix_equivariant B).smul t).sub MatEquivariant.one).sub
    (((retainedDegrees_equivariant B).sub MatEquivariant.one).smul (t ^ 2))

/-- The walk witness `W_G H_G W_G` is equivariant. -/
theorem walkWitness_equivariant (B ℓ : ℕ) (t : ℝ) :
    MatEquivariant (fun G : Graph n =>
      walkMatrix B ℓ G * filteredBetheHessian B t G * walkMatrix B ℓ G) :=
  ((walkMatrix_equivariant B ℓ).mul (filteredBetheHessian_equivariant B t)).mul
    (walkMatrix_equivariant B ℓ)

/-- `U_G = I + H_G / K₀` is equivariant. -/
theorem certU_equivariant (B : ℕ) (t K₀ : ℝ) :
    MatEquivariant (fun G : Graph n => certU B t K₀ G) :=
  MatEquivariant.one.add ((filteredBetheHessian_equivariant B t).smul (1 / K₀))

/-- `F_G = W_G H_G U_G^k` is equivariant. -/
theorem certF_equivariant (B ℓ k : ℕ) (t K₀ : ℝ) :
    MatEquivariant (fun G : Graph n => certF B ℓ k t K₀ G) :=
  ((walkMatrix_equivariant B ℓ).mul (filteredBetheHessian_equivariant B t)).mul
    ((certU_equivariant B t K₀).pow k)

/-- `N_G = (U_G^k)ᵀ H_G U_G^k` is equivariant. -/
theorem certN_equivariant (B k : ℕ) (t K₀ : ℝ) :
    MatEquivariant (fun G : Graph n => certN B k t K₀ G) :=
  ((((certU_equivariant B t K₀).pow k).transpose).mul (filteredBetheHessian_equivariant B t)).mul
    ((certU_equivariant B t K₀).pow k)

/-! ## Row sums, totals, and the certificate matrix -/

/-- The row sums of an equivariant matrix are permuted by a relabelling. -/
theorem rowSums_relabel {F : Graph n → Matrix (Fin n) (Fin n) ℝ} (hF : MatEquivariant F)
    (π : Equiv.Perm (Fin n)) (G : Graph n) (i : Fin n) :
    rowSums (F (relabel π G)) i = rowSums (F G) (π.symm i) := by
  unfold rowSums
  simp only [hF π G]
  exact Equiv.sum_comp π.symm fun j => F G (π.symm i) j

/-- The sum of all entries of an equivariant matrix is invariant under a relabelling. -/
theorem total_relabel {F : Graph n → Matrix (Fin n) (Fin n) ℝ} (hF : MatEquivariant F)
    (π : Equiv.Perm (Fin n)) (G : Graph n) :
    total (F (relabel π G)) = total (F G) := by
  have h : ∀ M : Matrix (Fin n) (Fin n) ℝ, total M = ∑ i, rowSums M i := fun _ => rfl
  rw [h, h]
  simp only [rowSums_relabel hF]
  exact Equiv.sum_comp π.symm fun i => rowSums (F G) i

/-- The vector `W_G H_G h_G` is permuted by a relabelling. -/
theorem certVec_relabel (B ℓ k : ℕ) (t K₀ : ℝ) (π : Equiv.Perm (Fin n)) (G : Graph n) (i : Fin n) :
    certVec B ℓ k t K₀ (relabel π G) i = certVec B ℓ k t K₀ G (π.symm i) := by
  rw [certVec_eq, certVec_eq]
  exact rowSums_relabel (certF_equivariant B ℓ k t K₀) π G i

/-- The scalar `h_Gᵀ H_G h_G` is invariant under a relabelling. -/
theorem certForm_relabel (B k : ℕ) (t K₀ : ℝ) (π : Equiv.Perm (Fin n)) (G : Graph n) :
    certForm B k t K₀ (relabel π G) = certForm B k t K₀ G := by
  rw [certForm_eq, certForm_eq]
  exact total_relabel (certN_equivariant B k t K₀) π G

/-- The floored denominator of the certificate is invariant under a relabelling. -/
theorem certDen_relabel (B k : ℕ) (t K₀ : ℝ) (π : Equiv.Perm (Fin n)) (G : Graph n) :
    certDen B k t K₀ (relabel π G) = certDen B k t K₀ G := by
  unfold certDen
  rw [certForm_relabel]

private theorem certRankOne_equivariant (B ℓ k : ℕ) (t K₀ : ℝ) :
    MatEquivariant (fun G : Graph n =>
      rankOneQuot (certVec B ℓ k t K₀ G) (certDen B k t K₀ G)) := by
  intro π G i j
  simp only [rankOneQuot, certVec_relabel, certDen_relabel]

/-- **The certificate matrix `Q_G` is equivariant.** -/
theorem certQ_equivariant (B ℓ k : ℕ) (t K₀ s₀ : ℝ) :
    MatEquivariant (fun G : Graph n => certQ B ℓ k t K₀ s₀ G) :=
  ((walkWitness_equivariant B ℓ t).sub (certRankOne_equivariant B ℓ k t K₀)).sub
    (MatEquivariant.one.smul s₀)

/-! ## Quadratic forms and inertia -/

/-- The signed quadratic form of `F (relabel π G)` at `x` is that of `F G` at `x ∘ π`. -/
theorem signQuadForm_relabel {F : Graph n → Matrix (Fin n) (Fin n) ℝ} (hF : MatEquivariant F)
    (π : Equiv.Perm (Fin n)) (G : Graph n) (x : Label n) :
    signQuadForm (F (relabel π G)) x = signQuadForm (F G) (x ∘ π) := by
  unfold signQuadForm
  refine Fintype.sum_equiv π.symm _ _ fun i => ?_
  refine Fintype.sum_equiv π.symm _ _ fun j => ?_
  simp only [hF π G, Function.comp_apply, Equiv.apply_symm_apply]

/-- The cross term `⟨x, W_G H_G h_G⟩` of `relabel π G` at `x` is that of `G` at `x ∘ π`. -/
theorem cross_relabel (B ℓ k : ℕ) (t K₀ : ℝ) (π : Equiv.Perm (Fin n)) (G : Graph n) (x : Label n) :
    ∑ i, sign (x i) * certVec B ℓ k t K₀ (relabel π G) i =
      ∑ i, sign (x (π i)) * certVec B ℓ k t K₀ G i := by
  refine Fintype.sum_equiv π.symm _ _ fun i => ?_
  simp only [certVec_relabel, Equiv.apply_symm_apply]

private theorem eq_submatrix {F : Graph n → Matrix (Fin n) (Fin n) ℝ} (hF : MatEquivariant F)
    (π : Equiv.Perm (Fin n)) (G : Graph n) :
    F (relabel π G) = (F G).submatrix π.symm π.symm := by
  ext i j
  rw [hF π G i j, Matrix.submatrix_apply]

/-- The number of positive eigenvalues of an equivariant matrix is invariant under a
relabelling. -/
theorem positiveEigenvalues_relabel {F : Graph n → Matrix (Fin n) (Fin n) ℝ}
    (hF : MatEquivariant F) (π : Equiv.Perm (Fin n)) (G : Graph n) :
    positiveEigenvalues (F (relabel π G)) = positiveEigenvalues (F G) := by
  have e : F (relabel π G) = Matrix.reindex π π (F G) := eq_submatrix hF π G
  unfold positiveEigenvalues
  rw [e, Matrix.charpoly_reindex]

private theorem quadForm_submatrix (e : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → ℝ) : quadForm (M.submatrix e e) (y ∘ e) = quadForm M y := by
  unfold quadForm
  refine Fintype.sum_equiv e _ _ fun i => ?_
  refine Fintype.sum_equiv e _ _ fun j => ?_
  simp only [Matrix.submatrix_apply, Function.comp_apply]

private theorem posIndexLE_submatrix {M : Matrix (Fin n) (Fin n) ℝ} {p : ℕ}
    (h : PosIndexLE M p) (e : Equiv.Perm (Fin n)) : PosIndexLE (M.submatrix e e) p := by
  intro V hV
  -- the coordinate permutation `x ↦ x ∘ e⁻¹`
  let L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ e.symm
  have hL : ∀ x : Fin n → ℝ, L x ∘ e = x := by
    intro x
    funext i
    simp only [L, Function.comp_apply, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
      Equiv.symm_apply_apply]
  rw [← LinearEquiv.finrank_map_eq L V]
  refine h _ ?_
  intro y hy hy0
  obtain ⟨x, hxV, rfl⟩ := Submodule.mem_map.mp hy
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hy0 (map_zero _)
  have hpos := hV x hxV hx0
  rw [← hL x, quadForm_submatrix] at hpos
  exact hpos

/-- `PosIndexLE` of an equivariant matrix is invariant under a relabelling. -/
theorem posIndexLE_relabel {F : Graph n → Matrix (Fin n) (Fin n) ℝ} (hF : MatEquivariant F)
    (π : Equiv.Perm (Fin n)) (G : Graph n) (p : ℕ) :
    PosIndexLE (F (relabel π G)) p ↔ PosIndexLE (F G) p := by
  rw [eq_submatrix hF π G]
  constructor
  · intro h
    have h' := posIndexLE_submatrix h π
    have e : ((F G).submatrix π.symm π.symm).submatrix π π = F G := by
      ext i j
      simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rwa [e] at h'
  · intro h
    exact posIndexLE_submatrix h π.symm

end PurePrivacy1694.KSCert
