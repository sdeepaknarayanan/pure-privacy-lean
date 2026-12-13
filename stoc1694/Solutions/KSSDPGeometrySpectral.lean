import Solutions.KSSDPGeometry
import Solutions.KSRestrictedIsometry

/-! Spectral optimization facts for the actual matrices in the KS SDP geometry. -/

open scoped BigOperators Matrix RealInnerProductSpace
open PurePrivacy1694KSScoreSensitivity KS1694SDPGeometry KS1694RIP

namespace KS1694SDPSpectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The genuine matrix pairing, packaged as a linear map in its second argument. -/
def pairingLinear (M : Matrix ι ι ℝ) : Matrix ι ι ℝ →ₗ[ℝ] ℝ where
  toFun := matrixPairing M
  map_add' X Y := by simp [matrixPairing, mul_add, Finset.sum_add_distrib]
  map_smul' c X := pairing_smul_right c M X

theorem pairing_sum_right {κ : Type*} [Fintype κ]
    (M : Matrix ι ι ℝ) (X : κ → Matrix ι ι ℝ) :
    matrixPairing M (∑ i, X i) = ∑ i, matrixPairing M (X i) :=
  map_sum (pairingLinear M) X Finset.univ

theorem pairing_projector (M : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    matrixPairing M (projector v) = ⟪v, M.toEuclideanLin v⟫ := by
  simpa [projector, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
    star_trivial, dotProduct_comm] using pairing_rankOne M (fun i => v i)

theorem pairing_spectral_expansion (M X : Matrix ι ι ℝ) (hX : X.IsHermitian) :
    matrixPairing M X = ∑ i, hX.eigenvalues i *
      ⟪hX.eigenvectorBasis i, M.toEuclideanLin (hX.eigenvectorBasis i)⟫ := by
  nth_rw 1 [spectral_decomposition X hX]
  rw [pairing_sum_right]
  simp only [pairing_smul_right, pairing_projector]

theorem unit_inner_sq_le_one (u v : EuclideanSpace ℝ ι)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ⟪u, v⟫ ^ 2 ≤ 1 := by
  have h := abs_real_inner_le_norm u v
  rw [hu, hv, one_mul] at h
  nlinarith [sq_abs ⟪u, v⟫, abs_nonneg ⟪u, v⟫]

/-- Equality in the unit-vector correlation bound determines the projector,
without selecting an orientation of the eigenvector. -/
theorem projector_eq_of_inner_sq_one (u v : EuclideanSpace ℝ ι)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hinner : ⟪u, v⟫ ^ 2 = 1) :
    projector u = projector v := by
  have hp : (⟪u, v⟫ - 1) * (⟪u, v⟫ + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hp with hpos | hneg
  · have hd : ‖u - v‖ = 0 := by
      have hh := norm_sub_sq_real u v
      rw [hu, hv] at hh
      nlinarith [norm_nonneg (u - v)]
    have huv : u = v := sub_eq_zero.mp (norm_eq_zero.mp hd)
    rw [huv]
  · have hd : ‖u + v‖ = 0 := by
      have hh := norm_add_sq_real u v
      rw [hu, hv] at hh
      nlinarith [norm_nonneg (u + v)]
    have huv : u = -v := eq_neg_of_add_eq_zero_left (norm_eq_zero.mp hd)
    rw [huv]
    ext i j
    simp [projector, Matrix.vecMulVec_apply]

theorem psd_unit_quadratic_le_trace (X : Matrix ι ι ℝ) (hX : X.PosSemidef)
    (v : EuclideanSpace ℝ ι) (hv : ‖v‖ = 1) :
    ⟪v, X.toEuclideanLin v⟫ ≤ X.trace := by
  rw [SBM1694Spectral.rayleigh_eq_sum_eigenvalues hX.isHermitian,
    hX.isHermitian.trace_eq_sum_eigenvalues]
  apply Finset.sum_le_sum
  intro i _
  simpa using mul_le_mul_of_nonneg_left
    (unit_inner_sq_le_one (hX.isHermitian.eigenvectorBasis i) v
      (hX.isHermitian.eigenvectorBasis.orthonormal.1 i) hv) (hX.eigenvalues_nonneg i)

/-- A PSD trace-one matrix saturating one unit quadratic form is exactly the
rank-one projector. This proves the uniqueness step used on printed p.64. -/
theorem psd_trace_one_saturation (X : Matrix ι ι ℝ) (hX : X.PosSemidef)
    (htrace : X.trace = 1) (v : EuclideanSpace ℝ ι) (hv : ‖v‖ = 1)
    (hquad : ⟪v, X.toEuclideanLin v⟫ = 1) : X = projector v := by
  let ev := hX.isHermitian.eigenvalues
  let b := hX.isHermitian.eigenvectorBasis
  have hsum : ∑ i, ev i = 1 := hX.isHermitian.trace_eq_sum_eigenvalues.symm.trans htrace
  have hc (i : ι) : ⟪b i, v⟫ ^ 2 ≤ 1 := unit_inner_sq_le_one (b i) v (b.orthonormal.1 i) hv
  have hq : ∑ i, ev i * ⟪b i, v⟫ ^ 2 = 1 := by
    simpa [SBM1694Spectral.rayleigh_eq_sum_eigenvalues hX.isHermitian] using hquad
  have hzero : ∑ i, ev i * (1 - ⟪b i, v⟫ ^ 2) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum, hq, sub_self]
  have hterms (i : ι) : ev i * (1 - ⟪b i, v⟫ ^ 2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => mul_nonneg (hX.eigenvalues_nonneg k) (sub_nonneg.mpr (hc k)))).mp hzero
      i (Finset.mem_univ i)
  calc
    X = ∑ i, ev i • projector (b i) := spectral_decomposition X hX.isHermitian
    _ = ∑ i, ev i • projector v := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : ev i = 0
      · simp [hi]
      · have heq : ⟪b i, v⟫ ^ 2 = 1 := by
          have hh := (mul_eq_zero.mp (hterms i)).resolve_left hi
          linarith
        rw [projector_eq_of_inner_sq_one (b i) v (b.orthonormal.1 i) hv heq]
    _ = (∑ i, ev i) • projector v := Finset.sum_smul.symm
    _ = projector v := by rw [hsum, one_smul]

/-- With all other eigenvalues nonpositive, only the distinguished eigendirection
can contribute positively to any quadratic form. -/
theorem quadratic_le_single_positive (M : Matrix ι ι ℝ) (hM : M.IsHermitian) (j : ι)
    (hother : ∀ i, i ≠ j → hM.eigenvalues i ≤ 0) (v : EuclideanSpace ℝ ι) :
    ⟪v, M.toEuclideanLin v⟫ ≤ hM.eigenvalues j * ⟪hM.eigenvectorBasis j, v⟫ ^ 2 := by
  rw [SBM1694Spectral.rayleigh_eq_sum_eigenvalues hM]
  calc
    _ ≤ ∑ i, if i = j then hM.eigenvalues j * ⟪hM.eigenvectorBasis j, v⟫ ^ 2 else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i = j
      · simp [hi]
      · simpa [hi] using mul_nonpos_of_nonpos_of_nonneg (hother i hi) (sq_nonneg _)
    _ = _ := by simp

/-- The corresponding linear objective bound for an arbitrary PSD matrix,
derived by its actual spectral decomposition. -/
theorem pairing_le_single_positive (M : Matrix ι ι ℝ) (hM : M.IsHermitian) (j : ι)
    (hother : ∀ i, i ≠ j → hM.eigenvalues i ≤ 0)
    (X : Matrix ι ι ℝ) (hX : X.PosSemidef) :
    matrixPairing M X ≤ hM.eigenvalues j *
      ⟪hM.eigenvectorBasis j, X.toEuclideanLin (hM.eigenvectorBasis j)⟫ := by
  rw [pairing_spectral_expansion M X hX.isHermitian,
    SBM1694Spectral.rayleigh_eq_sum_eigenvalues hX.isHermitian]
  calc
    _ ≤ ∑ i, hX.isHermitian.eigenvalues i *
        (hM.eigenvalues j * ⟪hM.eigenvectorBasis j, hX.isHermitian.eigenvectorBasis i⟫ ^ 2) := by
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
        (quadratic_le_single_positive M hM j hother (hX.isHermitian.eigenvectorBasis i))
        (hX.eigenvalues_nonneg i))
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_comm (hM.eigenvectorBasis j) (hX.isHermitian.eigenvectorBasis i)]
      ring

theorem projector_trace (v : EuclideanSpace ℝ ι) : (projector v).trace = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [projector, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, pow_two]

theorem projector_posSemidef (v : EuclideanSpace ℝ ι) : (projector v).PosSemidef := by
  simpa [projector] using Matrix.posSemidef_vecMulVec_self_star (fun i => v i)

/-- A true linear SDP optimizer is rank one when its matrix has exactly one
positive eigenvalue. Neither rank one nor optimal quadratic alignment is assumed. -/
theorem one_positive_linear_optimizer {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) (j : Fin n)
    (hpos : 0 < hM.eigenvalues j) (hother : ∀ i, i ≠ j → hM.eigenvalues i ≤ 0)
    (X : Matrix (Fin n) (Fin n) ℝ) (hX : X ∈ traceOnePSD)
    (hopt : ∀ Y ∈ traceOnePSD, matrixPairing M Y ≤ matrixPairing M X) :
    X = projector (hM.eigenvectorBasis j) := by
  let w := hM.eigenvectorBasis j
  have hw : ‖w‖ = 1 := hM.eigenvectorBasis.orthonormal.1 j
  have hP : projector w ∈ traceOnePSD :=
    ⟨projector_posSemidef w, by rw [projector_trace, hw, one_pow]⟩
  have hobj : matrixPairing M (projector w) = hM.eigenvalues j := by
    rw [pairing_projector]
    simpa [w, hM.eigenvectorBasis.inner_eq_one] using
      SBM1694Spectral.eigenbasis_coordinate_apply hM (hM.eigenvectorBasis j) j
  have hl := hopt (projector w) hP
  rw [hobj] at hl
  have hu := pairing_le_single_positive M hM j hother X hX.1
  have hqle : ⟪w, X.toEuclideanLin w⟫ ≤ 1 := by
    simpa [hX.2] using psd_unit_quadratic_le_trace X hX.1 w hw
  have hq : ⟪w, X.toEuclideanLin w⟫ = 1 := by dsimp [w] at *; nlinarith
  exact psd_trace_one_saturation X hX.1 hX.2 w hw hq

theorem eigenvector_action (M : Matrix ι ι ℝ) (hM : M.IsHermitian) (i : ι) :
    M.toEuclideanLin (hM.eigenvectorBasis i) =
      hM.eigenvalues i • hM.eigenvectorBasis i := by
  ext k
  exact congrFun (hM.mulVec_eigenvectorBasis i) k

theorem eigenvector_quadratic (M : Matrix ι ι ℝ) (hM : M.IsHermitian) (i : ι) :
    ⟪hM.eigenvectorBasis i, M.toEuclideanLin (hM.eigenvectorBasis i)⟫ = hM.eigenvalues i := by
  rw [eigenvector_action, real_inner_smul_right, hM.eigenvectorBasis.inner_eq_one, mul_one]

/-- Loewner domination gives domination of every actual quadratic form. -/
theorem quadratic_mono_of_psd_sub (Q M : Matrix ι ι ℝ) (h : (Q - M).PosSemidef)
    (v : EuclideanSpace ℝ ι) : ⟪v, M.toEuclideanLin v⟫ ≤ ⟪v, Q.toEuclideanLin v⟫ := by
  have hp := h.dotProduct_mulVec_nonneg (fun i => v i)
  have hh : 0 ≤ ⟪v, Q.toEuclideanLin v⟫ - ⟪v, M.toEuclideanLin v⟫ := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
      Matrix.sub_mulVec, dotProduct_sub, star_trivial, dotProduct_comm] using hp
  linarith

/-- A nonpositive quadratic form on one hyperplane permits at most one positive
eigenvalue. The proof explicitly constructs a vector in that hyperplane from
any two putative positive orthogonal eigenvectors. -/
theorem other_eigenvalues_nonpositive (M : Matrix ι ι ℝ) (hM : M.IsHermitian)
    (q : EuclideanSpace ℝ ι)
    (horth : ∀ v : EuclideanSpace ℝ ι, ⟪q, v⟫ = 0 → ⟪v, M.toEuclideanLin v⟫ ≤ 0)
    (j : ι) (hj : 0 < hM.eigenvalues j) :
    ∀ i, i ≠ j → hM.eigenvalues i ≤ 0 := by
  intro i hi
  by_contra hnot
  have hiPos : 0 < hM.eigenvalues i := lt_of_not_ge hnot
  let b := hM.eigenvectorBasis
  let x := ⟪q, b j⟫
  let y := ⟪q, b i⟫
  have hx : x ≠ 0 := by
    intro hx0
    have hh := horth (b j) hx0
    rw [eigenvector_quadratic] at hh
    linarith
  let v := y • b j - x • b i
  have hvorth : ⟪q, v⟫ = 0 := by
    dsimp [v]
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
    change y * x - x * y = 0
    ring
  have hquad : ⟪v, M.toEuclideanLin v⟫ =
      y ^ 2 * hM.eigenvalues j + x ^ 2 * hM.eigenvalues i := by
    dsimp [v, b]
    simp only [map_sub, map_smul, eigenvector_action, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right]
    simp [hM.eigenvectorBasis.inner_eq_ite, hi, Ne.symm hi]
    ring
  have hh := horth v hvorth
  rw [hquad] at hh
  have hp := mul_pos (sq_pos_of_ne_zero hx) hiPos
  have hn := mul_nonneg (sq_nonneg y) hj.le
  linarith

/-- The source's `λ₂(Q) ≤ 0` hypothesis, expressed in Mathlib's sorted spectrum,
produces the unique possible positive direction used in the inertia argument. -/
theorem second_eigenvalue_nonpositive (Q : Matrix ι ι ℝ) (hQ : Q.IsHermitian)
    (hn : 2 ≤ Fintype.card ι)
    (hsecond : hQ.eigenvalues₀ ⟨1, by omega⟩ ≤ 0) :
    ∃ j : ι, ∀ i, i ≠ j → hQ.eigenvalues i ≤ 0 := by
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  let z : Fin (Fintype.card ι) := ⟨0, by omega⟩
  refine ⟨e z, ?_⟩
  intro i hi
  have hidx : 1 ≤ (e.symm i).val := by
    by_contra hnot
    have hv : (e.symm i).val = 0 := by omega
    have heq : e.symm i = z := Fin.ext hv
    exact hi (by simpa using congrArg e heq)
  change hQ.eigenvalues₀ (e.symm i) ≤ 0
  exact (hQ.eigenvalues₀_antitone (show (⟨1, by omega⟩ : Fin (Fintype.card ι)) ≤ e.symm i from hidx)).trans hsecond

/-- Positive quadratic form forces an actual positive eigenvalue. -/
theorem exists_positive_eigenvalue (M : Matrix ι ι ℝ) (hM : M.IsHermitian)
    (v : EuclideanSpace ℝ ι) (hv : 0 < ⟪v, M.toEuclideanLin v⟫) :
    ∃ j, 0 < hM.eigenvalues j := by
  by_contra hnot
  push_neg at hnot
  have hh : (∑ i, hM.eigenvalues i * ⟪hM.eigenvectorBasis i, v⟫ ^ 2) ≤ 0 :=
    Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonpos_of_nonneg (hnot i) (sq_nonneg _))
  rw [SBM1694Spectral.rayleigh_eq_sum_eigenvalues hM] at hv
  linarith

/-- The full inertia transfer is proved from Loewner domination and the actual
sorted second eigenvalue of the certificate matrix. -/
theorem single_positive_of_psd_domination (Q M : Matrix ι ι ℝ)
    (hQ : Q.IsHermitian) (hM : M.IsHermitian) (hn : 2 ≤ Fintype.card ι)
    (hsecond : hQ.eigenvalues₀ ⟨1, by omega⟩ ≤ 0)
    (hdom : (Q - M).PosSemidef) (v : EuclideanSpace ℝ ι)
    (hv : 0 < ⟪v, M.toEuclideanLin v⟫) :
    ∃ j, 0 < hM.eigenvalues j ∧ ∀ i, i ≠ j → hM.eigenvalues i ≤ 0 := by
  obtain ⟨k, hk⟩ := second_eigenvalue_nonpositive Q hQ hn hsecond
  obtain ⟨j, hj⟩ := exists_positive_eigenvalue M hM v hv
  refine ⟨j, hj, other_eigenvalues_nonpositive M hM (hQ.eigenvectorBasis k) ?_ j hj⟩
  intro u hu
  have hq := quadratic_le_single_positive Q hQ k hk u
  rw [hu, zero_pow (by norm_num : 2 ≠ 0), mul_zero] at hq
  exact (quadratic_mono_of_psd_sub Q M hdom u).trans hq

end KS1694SDPSpectral
