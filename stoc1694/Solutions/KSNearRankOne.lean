import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Symmetric matrices close to a rank-one projector

This file proves the first part of Lemma 8.13 ("Smooth eigenvector"), printed
p.74 of submission 1694. For a symmetric matrix `M` with
`‖M - w wᵀ‖_op ≤ ε` and `ε ≤ 1/100`, there is a unit eigenvector `u` with
eigenvalue `μ ≥ 1 - ε` and `⟪w, u⟫ > 0`, the quadratic form of `M` on `u^⊥` is
at most `ε` (so every other eigenvalue is at most `ε` and the eigengap is at
least `1 - 2ε`), the sine of the angle between `u` and `w` is at most
`ε / (1 - ε)`, and `‖u - w‖ ≤ √2 ε / (1 - ε)`. Any unit eigenvector with
eigenvalue at least `1 - ε` and positive inner product with `w` equals `u`.

Weyl's inequality is replaced by direct arguments. The quadratic form on `u^⊥`
is controlled by testing it on the vector of `span {u, x}` orthogonal to `w`,
and the sine bound projects the eigenvector equation onto `w^⊥`.
-/

open scoped RealInnerProductSpace BigOperators

namespace PurePrivacy1694.KSEigen

section Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quadratic form of `B` differs from `⟪w, x⟫²` by at most `ε ‖x‖²`. -/
private theorem quad_err (B : E →L[ℝ] E) (w x : E) {ε : ℝ}
    (hclose : ‖B - InnerProductSpace.rankOne ℝ w w‖ ≤ ε) :
    |⟪x, B x⟫ - ⟪w, x⟫ ^ 2| ≤ ε * ‖x‖ ^ 2 := by
  have heq : ⟪x, B x⟫ - ⟪w, x⟫ ^ 2 =
      ⟪x, (B - InnerProductSpace.rankOne ℝ w w) x⟫ := by
    simp [InnerProductSpace.rankOne_apply,
      inner_sub_right, real_inner_smul_right, real_inner_comm x w, pow_two]
  rw [heq]
  calc
    _ ≤ ‖x‖ * ‖(B - InnerProductSpace.rankOne ℝ w w) x‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖B - InnerProductSpace.rankOne ℝ w w‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ ‖x‖ * (ε * ‖x‖) := by gcongr
    _ = ε * ‖x‖ ^ 2 := by ring

/-- A unit eigenvector with eigenvalue above `ε` is not orthogonal to `w`. -/
private theorem inner_ne_zero_of_eig (B : E →L[ℝ] E) (w u : E) {ε μ : ℝ}
    (hclose : ‖B - InnerProductSpace.rankOne ℝ w w‖ ≤ ε)
    (hu : ‖u‖ = 1) (heig : B u = μ • u) (hμ : ε < μ) : ⟪w, u⟫ ≠ 0 := by
  intro h0
  have hq := (abs_le.mp (quad_err B w u hclose)).2
  rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, h0] at hq
  norm_num at hq
  linarith

/-- On the orthogonal complement of a unit eigenvector with eigenvalue above `ε`,
the quadratic form is at most `ε`. -/
private theorem form_le_of_perp (B : E →L[ℝ] E) (w u x : E) {ε μ : ℝ}
    (hclose : ‖B - InnerProductSpace.rankOne ℝ w w‖ ≤ ε)
    (hsymm : ∀ y z, ⟪B y, z⟫ = ⟪y, B z⟫)
    (hu : ‖u‖ = 1) (heig : B u = μ • u) (hμ : ε < μ) (hx : ⟪x, u⟫ = 0) :
    ⟪x, B x⟫ ≤ ε * ‖x‖ ^ 2 := by
  have hc := inner_ne_zero_of_eig B w u hclose hu heig hμ
  have hux : ⟪u, x⟫ = 0 := by rw [real_inner_comm]; exact hx
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hBx : ⟪u, B x⟫ = 0 := by
    rw [← hsymm, heig, real_inner_smul_left, hux, mul_zero]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, -⟪w, x⟫ / ⟪w, u⟫ = a := ⟨_, rfl⟩
  have hwy : ⟪w, a • u + x⟫ = 0 := by
    rw [inner_add_right, real_inner_smul_right, ← ha, div_mul_cancel₀ _ hc]
    ring
  have hy : ⟪a • u + x, B (a • u + x)⟫ = a ^ 2 * μ + ⟪x, B x⟫ := by
    rw [map_add, map_smul, heig]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, huu, hx, hBx]
    ring
  have hny : ‖a • u + x‖ ^ 2 = a ^ 2 + ‖x‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_left, hux, norm_smul, hu, Real.norm_eq_abs,
      mul_one, sq_abs]
    ring
  have hq := (abs_le.mp (quad_err B w (a • u + x) hclose)).2
  rw [hy, hwy, hny] at hq
  nlinarith [mul_nonneg (sub_nonneg.mpr hμ.le) (sq_nonneg a)]

/-- Projecting the eigenvector equation onto `w^⊥` bounds the sine of the angle,
and a positively oriented eigenvector is then close to `w`. -/
private theorem dist_le_of_eig (B : E →L[ℝ] E) (w u : E) {ε μ : ℝ}
    (hclose : ‖B - InnerProductSpace.rankOne ℝ w w‖ ≤ ε)
    (hw : ‖w‖ = 1) (hu : ‖u‖ = 1) (heig : B u = μ • u) (hμ : 1 - ε ≤ μ)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hpos : 0 < ⟪w, u⟫) :
    ‖u - w‖ ≤ Real.sqrt 2 * ε / (1 - ε) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ⟪w, u⟫ = c := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : E, u - c • w = p := ⟨_, rfl⟩
  have hww : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw]; norm_num
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have huw : ⟪u, w⟫ = c := by rw [real_inner_comm]; exact hc
  have hpw : ⟪p, w⟫ = 0 := by
    rw [← hp, inner_sub_left, real_inner_smul_left, hww, huw]; ring
  have hpu : ⟪p, u⟫ = 1 - c ^ 2 := by
    rw [← hp, inner_sub_left, real_inner_smul_left, huu, hc]; ring
  have hpp : ‖p‖ ^ 2 = 1 - c ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rewrite 2 [← hp]
    rw [inner_sub_right, real_inner_smul_right, hpu, hpw]; ring
  -- the component of the eigenvector equation orthogonal to `w`
  have hD : ⟪p, (B - InnerProductSpace.rankOne ℝ w w) u⟫ = μ * (1 - c ^ 2) := by
    rw [sub_apply, InnerProductSpace.rankOne_apply, inner_sub_right,
      real_inner_smul_right, hpw, heig, real_inner_smul_right, hpu]
    ring
  have hDu : ‖(B - InnerProductSpace.rankOne ℝ w w) u‖ ≤ ε :=
    (ContinuousLinearMap.le_opNorm _ _).trans (by rw [hu, mul_one]; exact hclose)
  have hs : μ * ‖p‖ ^ 2 ≤ ‖p‖ * ε := by
    rw [hpp, ← hD]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hDu (norm_nonneg _))
  -- the sine bound `‖p‖ ≤ ε / (1 - ε)`
  have hsine : ‖p‖ * (1 - ε) ≤ ε := by
    by_contra hcon'
    have hcon : ε < ‖p‖ * (1 - ε) := not_le.mp hcon'
    have hp0 : 0 < ‖p‖ := by
      rcases (norm_nonneg p).eq_or_lt with h | h
      · rw [← h] at hcon; linarith
      · exact h
    nlinarith [mul_nonneg (sub_nonneg.mpr hμ) (sq_nonneg ‖p‖), mul_lt_mul_of_pos_left hcon hp0]
  have hsine' : ‖p‖ ≤ ε / (1 - ε) := (le_div_iff₀ (by linarith)).mpr hsine
  -- `‖u - w‖² = 2 - 2c ≤ 2 (1 - c²) = 2 ‖p‖²` because `0 < c ≤ 1`
  have hc1 : c ≤ 1 := by nlinarith [sq_nonneg ‖p‖]
  have hdist : ‖u - w‖ ^ 2 = 2 - 2 * c := by
    rw [norm_sub_sq_real, hu, hw, huw]; ring
  have hsq : ‖u - w‖ ^ 2 ≤ (Real.sqrt 2 * ‖p‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hdist, hpp]
    rw [hc] at hpos
    nlinarith
  have hle : ‖u - w‖ ≤ Real.sqrt 2 * ‖p‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
  calc ‖u - w‖ ≤ Real.sqrt 2 * ‖p‖ := hle
    _ ≤ Real.sqrt 2 * (ε / (1 - ε)) :=
      mul_le_mul_of_nonneg_left hsine' (Real.sqrt_nonneg 2)
    _ = Real.sqrt 2 * ε / (1 - ε) := (mul_div_assoc _ _ _).symm

/-- Two positively oriented unit eigenvectors with eigenvalues above `ε` coincide. -/
private theorem eq_of_eig (B : E →L[ℝ] E) (w u u' : E) {ε μ μ' : ℝ}
    (hclose : ‖B - InnerProductSpace.rankOne ℝ w w‖ ≤ ε)
    (hsymm : ∀ y z, ⟪B y, z⟫ = ⟪y, B z⟫)
    (hu : ‖u‖ = 1) (heig : B u = μ • u) (hμ : ε < μ)
    (hu' : ‖u'‖ = 1) (heig' : B u' = μ' • u') (hμ' : ε < μ')
    (hpos : 0 < ⟪w, u⟫) (hpos' : 0 < ⟪w, u'⟫) : u' = u := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, ⟪u, u'⟫ = a := ⟨_, rfl⟩
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hu'u' : ⟪u', u'⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu']; norm_num
  have hu'u : ⟪u', u⟫ = a := by rw [real_inner_comm]; exact ha
  have hx : ⟪u' - a • u, u⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, huu, hu'u]; ring
  have hform := form_le_of_perp B w u (u' - a • u) hclose hsymm hu heig hμ hx
  have hq : ⟪u' - a • u, B (u' - a • u)⟫ = μ' * (1 - a ^ 2) := by
    rw [map_sub, map_smul, heig, heig']
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, huu, hu'u', hu'u, ha]
    ring
  have hnx : ‖u' - a • u‖ ^ 2 = 1 - a ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, huu, hu'u', hu'u, ha]
    ring
  rw [hq, hnx] at hform
  have h1 : 1 - a ^ 2 ≤ 0 := by
    by_contra h'
    have h : 0 < 1 - a ^ 2 := not_le.mp h'
    nlinarith [mul_pos (sub_pos.mpr hμ') h]
  have hsq0 : ‖u' - a • u‖ ^ 2 = 0 := le_antisymm (by rw [hnx]; exact h1) (sq_nonneg _)
  have heq : u' = a • u :=
    sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hsq0))
  have hapos : 0 < a := by
    rw [heq, real_inner_smul_right] at hpos'
    by_contra h'
    have h : a ≤ 0 := not_lt.mp h'
    nlinarith
  have ha1 : a = 1 := by
    have h := hu'
    rw [heq, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hapos] at h
    exact h
  rw [heq, ha1, one_smul]

/-- Every eigenvalue is at most the eigenvalue `μ > ε` of a unit eigenvector. -/
private theorem eigenvalue_le_of_eig (B : E →L[ℝ] E) (w u v : E) {ε μ ν : ℝ}
    (hclose : ‖B - InnerProductSpace.rankOne ℝ w w‖ ≤ ε)
    (hsymm : ∀ y z, ⟪B y, z⟫ = ⟪y, B z⟫)
    (hu : ‖u‖ = 1) (heig : B u = μ • u) (hμ : ε < μ)
    (hv : v ≠ 0) (heigv : B v = ν • v) : ν ≤ μ := by
  have hcross : ν * ⟪u, v⟫ = μ * ⟪u, v⟫ := by
    have h := hsymm u v
    rw [heig, heigv, real_inner_smul_left, real_inner_smul_right] at h
    linarith
  by_cases ha : ⟪u, v⟫ = 0
  · have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact ha
    have hform := form_le_of_perp B w u v hclose hsymm hu heig hμ hvu
    rw [heigv, real_inner_smul_right, real_inner_self_eq_norm_sq] at hform
    have hv0 : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) 2
    have : ν ≤ ε := le_of_mul_le_mul_right hform hv0
    linarith
  · exact (mul_right_cancel₀ ha hcross).le

end Operators

section Matrix

variable {n : ℕ}

private theorem toCLM_apply (M : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    M.toEuclideanLin.toContinuousLinearMap x = M.toEuclideanLin x :=
  congrFun (LinearMap.coe_toContinuousLinearMap' _) x

private theorem toCLM_symm (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian)
    (y z : EuclideanSpace ℝ (Fin n)) :
    ⟪M.toEuclideanLin.toContinuousLinearMap y, z⟫ =
      ⟪y, M.toEuclideanLin.toContinuousLinearMap z⟫ := by
  rw [toCLM_apply, toCLM_apply]
  exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM) y z

/-- The Rayleigh quotient at `w` is at least `1 - ε`, so some eigenvalue is too. -/
private theorem exists_eig_ge (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian)
    (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖ = 1) {ε : ℝ}
    (hclose : ‖M.toEuclideanLin.toContinuousLinearMap - InnerProductSpace.rankOne ℝ w w‖ ≤ ε) :
    ∃ (u : EuclideanSpace ℝ (Fin n)) (μ : ℝ),
      ‖u‖ = 1 ∧ M.toEuclideanLin u = μ • u ∧ 1 - ε ≤ μ := by
  let b := hM.eigenvectorBasis
  have hsumw : ∑ i, ⟪b i, w⟫ ^ 2 = 1 := by rw [b.sum_sq_inner_right, hw, one_pow]
  have hne : ∑ i, ⟪b i, w⟫ ^ 2 ≠ 0 := by rw [hsumw]; norm_num
  obtain ⟨i₀, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have : Nonempty (Fin n) := ⟨i₀⟩
  obtain ⟨j, hj⟩ := Finite.exists_max hM.eigenvalues
  have hvec : ∀ i, M.toEuclideanLin (b i) = hM.eigenvalues i • b i := fun i => by
    ext k
    exact congrFun (hM.mulVec_eigenvectorBasis i) k
  have hcoord : ∀ i, ⟪b i, M.toEuclideanLin w⟫ = hM.eigenvalues i * ⟪b i, w⟫ := fun i => by
    have hs := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM) (b i) w
    rw [hvec, real_inner_smul_left] at hs
    exact hs.symm
  have hray : ⟪w, M.toEuclideanLin w⟫ = ∑ i, hM.eigenvalues i * ⟪b i, w⟫ ^ 2 := by
    rw [← b.sum_inner_mul_inner w (M.toEuclideanLin w)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcoord, real_inner_comm w (b i)]
    ring
  have hlow : 1 - ε ≤ ⟪w, M.toEuclideanLin w⟫ := by
    have h := (abs_le.mp (quad_err _ w w hclose)).1
    rw [toCLM_apply, real_inner_self_eq_norm_sq, hw] at h
    norm_num at h
    linarith
  refine ⟨b j, hM.eigenvalues j, b.orthonormal.1 j, hvec j, ?_⟩
  calc 1 - ε ≤ ⟪w, M.toEuclideanLin w⟫ := hlow
    _ = ∑ i, hM.eigenvalues i * ⟪b i, w⟫ ^ 2 := hray
    _ ≤ ∑ i, hM.eigenvalues j * ⟪b i, w⟫ ^ 2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hj i) (sq_nonneg _)
    _ = hM.eigenvalues j := by rw [← Finset.mul_sum, hsumw, mul_one]

/-- A symmetric matrix within `ε ≤ 1/100` of `w wᵀ` has an oriented unit top eigenvector
`u` with eigenvalue at least `1 - ε`, form at most `ε` on `u^⊥`, and
`‖u - w‖ ≤ √2 ε / (1 - ε)`. -/
theorem nearRankOne_topEigenvector (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian)
    (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖ = 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 100)
    (hclose : ‖M.toEuclideanLin.toContinuousLinearMap - InnerProductSpace.rankOne ℝ w w‖ ≤ ε) :
    ∃ (u : EuclideanSpace ℝ (Fin n)) (μ : ℝ),
      ‖u‖ = 1 ∧ 0 < ⟪w, u⟫ ∧ M.toEuclideanLin u = μ • u ∧ 1 - ε ≤ μ ∧
      (∀ x, ⟪x, u⟫ = 0 → ⟪x, M.toEuclideanLin x⟫ ≤ ε * ‖x‖ ^ 2) ∧
      ‖u - w‖ ≤ Real.sqrt 2 * ε / (1 - ε) := by
  set B := M.toEuclideanLin.toContinuousLinearMap with hB
  have hsymm : ∀ y z, ⟪B y, z⟫ = ⟪y, B z⟫ := toCLM_symm M hM
  -- the two properties of an oriented eigenvector with eigenvalue at least `1 - ε`
  have key : ∀ (u : EuclideanSpace ℝ (Fin n)) (μ : ℝ), ‖u‖ = 1 → 0 < ⟪w, u⟫ →
      M.toEuclideanLin u = μ • u → 1 - ε ≤ μ →
      (∀ x, ⟪x, u⟫ = 0 → ⟪x, M.toEuclideanLin x⟫ ≤ ε * ‖x‖ ^ 2) ∧
        ‖u - w‖ ≤ Real.sqrt 2 * ε / (1 - ε) := by
    intro u μ hu hpos heig hμ
    have heigB : B u = μ • u := by rw [hB, toCLM_apply]; exact heig
    refine ⟨fun x hx => ?_, dist_le_of_eig B w u hclose hw hu heigB hμ hε0 (by linarith) hpos⟩
    have h := form_le_of_perp B w u x hclose hsymm hu heigB (by linarith) hx
    rwa [hB, toCLM_apply] at h
  obtain ⟨u₀, μ, hu₀, heig₀, hμ⟩ := exists_eig_ge M hM w hw hclose
  have heigB₀ : B u₀ = μ • u₀ := by rw [hB, toCLM_apply]; exact heig₀
  have hc := inner_ne_zero_of_eig B w u₀ hclose hu₀ heigB₀ (by linarith)
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have hu : ‖-u₀‖ = 1 := by rw [norm_neg, hu₀]
    have hpos : 0 < ⟪w, -u₀⟫ := by rw [inner_neg_right]; linarith
    have heig : M.toEuclideanLin (-u₀) = μ • -u₀ := by rw [map_neg, heig₀, smul_neg]
    exact ⟨-u₀, μ, hu, hpos, heig, hμ, key _ _ hu hpos heig hμ⟩
  · exact ⟨u₀, μ, hu₀, hpos, heig₀, hμ, key _ _ hu₀ hpos heig₀ hμ⟩

/-- Two unit eigenvectors with eigenvalues at least `1 - ε` and positive inner product with `w`
are equal. -/
theorem nearRankOne_unique (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian)
    (w : EuclideanSpace ℝ (Fin n)) (_hw : ‖w‖ = 1) {ε : ℝ} (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 100)
    (hclose : ‖M.toEuclideanLin.toContinuousLinearMap - InnerProductSpace.rankOne ℝ w w‖ ≤ ε)
    (u u' : EuclideanSpace ℝ (Fin n)) (μ μ' : ℝ)
    (hu : ‖u‖ = 1 ∧ 0 < ⟪w, u⟫ ∧ M.toEuclideanLin u = μ • u ∧ 1 - ε ≤ μ)
    (hu' : ‖u'‖ = 1 ∧ 0 < ⟪w, u'⟫ ∧ M.toEuclideanLin u' = μ' • u' ∧ 1 - ε ≤ μ') :
    u' = u := by
  obtain ⟨hu, hpos, heig, hμ⟩ := hu
  obtain ⟨hu', hpos', heig', hμ'⟩ := hu'
  have heigB : M.toEuclideanLin.toContinuousLinearMap u = μ • u := by
    rw [toCLM_apply]; exact heig
  have heigB' : M.toEuclideanLin.toContinuousLinearMap u' = μ' • u' := by
    rw [toCLM_apply]; exact heig'
  exact eq_of_eig _ w u u' hclose (toCLM_symm M hM) hu heigB (by linarith)
    hu' heigB' (by linarith) hpos hpos'

/-- For a unit eigenvector with eigenvalue `μ ≥ 1 - ε`, the quadratic form on `u^⊥` is at
most `μ - (1 - 2ε)`, so the eigengap is at least `1 - 2ε`. -/
theorem nearRankOne_eigengap (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian)
    (w : EuclideanSpace ℝ (Fin n)) (_hw : ‖w‖ = 1) {ε : ℝ} (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 100)
    (hclose : ‖M.toEuclideanLin.toContinuousLinearMap - InnerProductSpace.rankOne ℝ w w‖ ≤ ε)
    (u : EuclideanSpace ℝ (Fin n)) (μ : ℝ)
    (hu : ‖u‖ = 1) (heig : M.toEuclideanLin u = μ • u) (hμ : 1 - ε ≤ μ) :
    ∀ x, ⟪x, u⟫ = 0 → ⟪x, M.toEuclideanLin x⟫ ≤ (μ - (1 - 2 * ε)) * ‖x‖ ^ 2 := by
  intro x hx
  have heigB : M.toEuclideanLin.toContinuousLinearMap u = μ • u := by
    rw [toCLM_apply]; exact heig
  have h := form_le_of_perp _ w u x hclose (toCLM_symm M hM) hu heigB (by linarith) hx
  rw [toCLM_apply] at h
  have hgap : ε * ‖x‖ ^ 2 ≤ (μ - (1 - 2 * ε)) * ‖x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

/-- Every eigenvalue of `M` is at most the eigenvalue `μ ≥ 1 - ε` of a unit eigenvector, so that
eigenvector is a top eigenvector. -/
theorem nearRankOne_eigenvalue_le (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian)
    (w : EuclideanSpace ℝ (Fin n)) (_hw : ‖w‖ = 1) {ε : ℝ} (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 100)
    (hclose : ‖M.toEuclideanLin.toContinuousLinearMap - InnerProductSpace.rankOne ℝ w w‖ ≤ ε)
    (u : EuclideanSpace ℝ (Fin n)) (μ : ℝ)
    (hu : ‖u‖ = 1) (heig : M.toEuclideanLin u = μ • u) (hμ : 1 - ε ≤ μ) :
    ∀ i, hM.eigenvalues i ≤ μ := by
  intro i
  have heigB : M.toEuclideanLin.toContinuousLinearMap u = μ • u := by
    rw [toCLM_apply]; exact heig
  have hvi : M.toEuclideanLin.toContinuousLinearMap (hM.eigenvectorBasis i) =
      hM.eigenvalues i • hM.eigenvectorBasis i := by
    rw [toCLM_apply]
    ext k
    exact congrFun (hM.mulVec_eigenvectorBasis i) k
  have hne : hM.eigenvectorBasis i ≠ 0 := by
    intro h0
    have h1 := hM.eigenvectorBasis.orthonormal.1 i
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  exact eigenvalue_le_of_eig _ w u _ hclose (toCLM_symm M hM) hu heigB (by linarith) hne hvi

end Matrix

/-- With the paper's parameters `ε ≤ (2 + 1/1000) r` and `0 < r ≤ 1/2000`, the distance bound
`√2 ε / (1 - ε)` is less than `3 r`. -/
theorem sqrt_two_mul_div_lt_three {ε r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 2000) (hε0 : 0 ≤ ε)
    (hε : ε ≤ (2 + 1 / 1000) * r) : Real.sqrt 2 * ε / (1 - ε) < 3 * r := by
  have hs : Real.sqrt 2 < 1415 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hεs : ε ≤ 2001 / 2000000 := by linarith
  have h1 : 0 < 1 - ε := by linarith
  rw [div_lt_iff₀ h1]
  nlinarith [mul_le_mul_of_nonneg_right hs.le hε0, mul_le_mul_of_nonneg_left hεs hr.le]

end PurePrivacy1694.KSEigen
