import Solutions.SBMPartialEmpirical
import Solutions.KSGlue
import Solutions.CitedAlgorithms

set_option autoImplicit false

/-!
# Rank-four RIP transfer for finite SBM decoding

This proves the decoding estimate used by `sha:lem:empirical-decoding` and
`sha:prop:finite-current`. It uses the encoded sign map and the same two
unit-residual premises as the paper.

The proof only needs to bound the deficit along the planted direction. For
unit planted direction `z`, let `P = I - zzᵀ`, `H = Y - X`, `R = PHP`,
and `U = H - R`. Then `U = zzᵀH + PHzzᵀ` has rank at most two.
Each nonzero spectral component of `R` is a projector orthogonal to `U`.
If `τ = tr(PXP)`, the sum of the absolute eigenvalues of `R` is at most
`tr(PXP) + tr(PYP) ≤ 2τ + ‖U‖_F`, by testing both PSD matrices in the
eigenbasis of `R`. This avoids bounding the full Frobenius error via
nuclear-norm blocks. With `a = ‖U‖_F`, RIP and the residual give
`(9/10)a² ≤ (12/5)a + (1/10)a(2τ+a)`. Thus `a ≤ 3+τ`, so the
decoded deficit is at most twice the witness deficit plus `3/n`.
The paper's stated constants 3 and 6 follow.
-/

open scoped BigOperators Matrix RealInnerProductSpace
open PurePrivacy1694.KSMain
open KS1694RIP (flat flat_add flat_sub flat_smul flat_sum projector projector_action
  projector_hermitian flat_projector_norm spectral_decomposition quadratic_eq_flat_inner)

namespace PurePrivacy1694.SBMPartial

variable {n m : ℕ}

private theorem matrixRank_add (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  have h : LinearMap.range (A.mulVecLin + B.mulVecLin) ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin :=
    LinearMap.range_add_le A.mulVecLin B.mulVecLin
  exact (Submodule.finrank_mono h).trans
    (Submodule.finrank_add_le_finrank_add_finrank
      (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin))

private theorem matrixRank_smul (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (c • A).rank ≤ A.rank := calc
  _ = ((c • (1 : Matrix (Fin n) (Fin n) ℝ)) * A).rank := by rw [smul_mul_assoc, one_mul]
  _ ≤ A.rank := Matrix.rank_mul_le_right _ _

private theorem rankFour_norm_bounds (ξ : Fin m → Fin n → Fin n → Bool)
    (hRIP : Cited.RankRIP 4 (1 / 10) ξ) (X : Matrix (Fin n) (Fin n) ℝ)
    (hX : X.IsHermitian) (hr : X.rank ≤ 4) :
    (9 / 10 : ℝ) * ‖flat X‖ ^ 2 ≤ ‖KSGlue.signSketchCLM ξ (flat X)‖ ^ 2 ∧
    ‖KSGlue.signSketchCLM ξ (flat X)‖ ^ 2 ≤ (11 / 10 : ℝ) * ‖flat X‖ ^ 2 := by
  rw [KSGlue.norm_sq_flat, KSGlue.norm_sq_signSketchCLM_flat]
  obtain ⟨h₁, h₂⟩ := hRIP X (Matrix.isHermitian_iff_isSymm.mp hX) hr
  exact ⟨by linarith, by linarith⟩

private theorem rankFour_pairing_bound (ξ : Fin m → Fin n → Fin n → Bool)
    (hRIP : Cited.RankRIP 4 (1 / 10) ξ) (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : U.IsHermitian) (hrank : U.rank ≤ 2) (v : EuclideanSpace ℝ (Fin n))
    (hv : ‖v‖ = 1) (horth : ⟪flat U, flat (projector v)⟫ = 0) :
    |⟪KSGlue.signSketchCLM ξ (flat U), KSGlue.signSketchCLM ξ (flat (projector v))⟫| ≤
      (1 / 10 : ℝ) * ‖flat U‖ := by
  let a := ‖flat U‖
  let T := KSGlue.signSketchCLM ξ
  by_cases hz : a = 0
  · have hzero : flat U = 0 := norm_eq_zero.mp hz
    simp [hzero]
  have ha : 0 < a := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  let V := a⁻¹ • U
  let Q := projector v
  have hV : V.IsHermitian := hU.smul (by simp [IsSelfAdjoint])
  have hQr : Q.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
  have hVr : V.rank ≤ 2 := (matrixRank_smul _ U).trans hrank
  have hplus : (V + Q).rank ≤ 4 := (matrixRank_add V Q).trans (by omega)
  have hminus : (V - Q).rank ≤ 4 := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ Q]
    exact (matrixRank_add V _).trans (by have hh := matrixRank_smul (-1) Q; omega)
  have hVunit : ‖flat V‖ = 1 := by
    dsimp [V]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ha.le)]
    exact inv_mul_cancel₀ ha.ne'
  have hb (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) (hr : M.rank ≤ 4) :
      |‖T (flat M)‖ ^ 2 - ‖flat M‖ ^ 2| ≤ (1 / 10 : ℝ) * ‖flat M‖ ^ 2 := by
    obtain ⟨hlo, hhi⟩ := rankFour_norm_bounds ξ hRIP M hM hr
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hp := hb (V + Q) (hV.add (projector_hermitian v)) hplus
  have hm := hb (V - Q) (hV.sub (projector_hermitian v)) hminus
  have hh := KS1694RIP.polarization_unit T.toLinearMap (flat V) (flat Q) (1 / 10)
    hVunit (flat_projector_norm v hv)
    (by simpa only [flat_add, ContinuousLinearMap.coe_coe] using hp)
    (by simpa only [flat_sub, ContinuousLinearMap.coe_coe] using hm)
  change |⟪T (flat V), T (flat Q)⟫ - ⟪flat V, flat Q⟫| ≤ (1 / 10 : ℝ) at hh
  simp only [V, flat_smul, map_smul, real_inner_smul_left, Q, horth, mul_zero, sub_zero,
    abs_mul, abs_of_nonneg (inv_nonneg.mpr ha.le)] at hh
  change |⟪T (flat U), T (flat Q)⟫| ≤ (1 / 10 : ℝ) * a
  exact (div_le_iff₀ ha).mp (by simpa [div_eq_mul_inv, mul_comm] using hh)

private theorem sum_orthonormal_quadratic_eq_trace
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) :
    (∑ i, ⟪b i, M.toEuclideanLin (b i)⟫) = M.trace := by
  simp_rw [SBM1694Spectral.rayleigh_eq_sum_eigenvalues hM]
  rw [Finset.sum_comm, hM.trace_eq_sum_eigenvalues]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum, b.sum_sq_inner_left, hM.eigenvectorBasis.orthonormal.1 j,
    one_pow, mul_one]
  rfl

private theorem quadratic_nonneg (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosSemidef)
    (v : EuclideanSpace ℝ (Fin n)) : 0 ≤ ⟪v, M.toEuclideanLin v⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
    dotProduct_comm]
  simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg v.ofLp

private theorem trace_mul_projector (M : Matrix (Fin n) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : (M * projector z).trace = ⟪z, M.toEuclideanLin z⟫ := by
  unfold projector
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]

private theorem eNorm_eq_norm_toLp (v : Fin m → ℝ) :
    PurePrivacy1694.Cited.eNorm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m))‖ := by
  unfold PurePrivacy1694.Cited.eNorm
  rw [← EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v)]
  exact Real.sqrt_sq (norm_nonneg _)

private theorem eNorm_signSketch_eq (ξ : Fin m → Fin n → Fin n → Bool)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    PurePrivacy1694.Cited.eNorm (KSMain.signSketch ξ X) = ‖KSGlue.signSketchCLM ξ (flat X)‖ := by
  unfold PurePrivacy1694.Cited.eNorm
  rw [← KSGlue.norm_sq_signSketchCLM_flat]
  exact Real.sqrt_sq (norm_nonneg _)

private theorem toEuclideanLin_mul_apply (A B : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  rw [Matrix.toLpLin_mul_same]
  rfl

private theorem unit_quadratic_deficit (ξ : Fin m → Fin n → Fin n → Bool)
    (hRIP : Cited.RankRIP 4 (1 / 10) ξ) (X Y : Matrix (Fin n) (Fin n) ℝ)
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (htrace : Y.trace = X.trace)
    (z : EuclideanSpace ℝ (Fin n)) (hz : ‖z‖ = 1)
    (hres : ‖KSGlue.signSketchCLM ξ (flat (Y - X))‖ ≤ 2) :
    Y.trace - ⟪z, Y.toEuclideanLin z⟫ ≤ 2 * (X.trace - ⟪z, X.toEuclideanLin z⟫) + 3 := by
  let Q := projector z
  let P : Matrix (Fin n) (Fin n) ℝ := 1 - Q
  let H := Y - X
  let R := P * H * P
  let U := H - R
  let a := ‖flat U‖
  let T := KSGlue.signSketchCLM ξ
  let τ := (P * X * P).trace
  have hd : ⟪z, z⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hz]; norm_num
  have hzDot : (fun i => z i) ⬝ᵥ (fun i => z i) = 1 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using hd
  have hQQ : Q * Q = Q := by
    dsimp [Q, projector]
    rw [Matrix.vecMulVec_mul_vecMulVec, hzDot, one_smul]
  have hPP : P * P = P := calc
    _ = 1 - Q - Q + Q * Q := by dsimp [P]; noncomm_ring
    _ = P := by rw [hQQ]; dsimp [P]; abel
  have hP : P.IsHermitian := Matrix.isHermitian_one.sub (projector_hermitian z)
  have hH : H.IsHermitian := hY.isHermitian.sub hX.isHermitian
  have hR : R.IsHermitian := by
    simpa only [hP.eq] using Matrix.isHermitian_conjTranspose_mul_mul P hH
  have hU : U.IsHermitian := hH.sub hR
  have hUdecomp : U = Q * H + P * H * Q := by dsimp [U, R, P]; noncomm_ring
  have hQrank : Q.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
  have hUrank : U.rank ≤ 2 := by
    rw [hUdecomp]
    have h₁ := (Matrix.rank_mul_le_left Q H).trans hQrank
    have h₂ := (Matrix.rank_mul_le_right (P * H) Q).trans hQrank
    exact (matrixRank_add _ _).trans (by omega)
  have hPz : P.toEuclideanLin z = 0 := by
    dsimp [P, Q]
    rw [map_sub, LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply,
      projector_action, hd, one_smul, sub_self]
  have hRz : R.toEuclideanLin z = 0 := by
    simp only [R, toEuclideanLin_mul_apply, hPz, map_zero]
  have hAz : U.toEuclideanLin z = H.toEuclideanLin z := by
    simp only [U, map_sub, LinearMap.sub_apply, hRz, sub_zero]
  have hHead : |⟪z, H.toEuclideanLin z⟫| ≤ a := by
    rw [← hAz, quadratic_eq_flat_inner]
    simpa only [Q, flat_projector_norm z hz, mul_one] using
      abs_real_inner_le_norm (flat U) (flat Q)
  have hPX : (P * X * P).PosSemidef := by
    simpa only [hP.eq] using hX.conjTranspose_mul_mul_same P
  have hPY : (P * Y * P).PosSemidef := by
    simpa only [hP.eq] using hY.conjTranspose_mul_mul_same P
  have hτ : 0 ≤ τ := by
    unfold τ Matrix.trace Matrix.diag
    exact Finset.sum_nonneg fun i _ => hPX.diag_nonneg
  have traceP (M : Matrix (Fin n) (Fin n) ℝ) :
      (P * M * P).trace = M.trace - ⟪z, M.toEuclideanLin z⟫ := calc
    _ = (M * P * P).trace := (Matrix.trace_mul_cycle M P P).symm
    _ = _ := by
      rw [Matrix.mul_assoc, hPP]
      dsimp [P, Q]
      rw [mul_sub, mul_one, Matrix.trace_sub, trace_mul_projector]
  have htraceBound : (P * X * P).trace + (P * Y * P).trace ≤ 2 * τ + a := by
    have h₁ := (abs_le.mp hHead).1
    change -a ≤ ⟪z, H.toEuclideanLin z⟫ at h₁
    simp only [H, map_sub, LinearMap.sub_apply, inner_sub_right] at h₁
    dsimp [τ]
    rw [traceP X, traceP Y, htrace]
    linarith
  let b := hR.eigenvectorBasis
  let ev := hR.eigenvalues
  have hbUnit (i : Fin n) : ‖b i‖ = 1 := b.orthonormal.1 i
  have hEig (i : Fin n) : R.toEuclideanLin (b i) = ev i • b i := by
    ext j
    exact congrFun (hR.mulVec_eigenvectorBasis i) j
  have hRdiff : R = P * Y * P - P * X * P := by dsimp [R, H]; noncomm_ring
  have hEigDiff (i : Fin n) :
      ev i = ⟪b i, (P * Y * P).toEuclideanLin (b i)⟫ -
        ⟪b i, (P * X * P).toEuclideanLin (b i)⟫ := calc
    _ = ⟪b i, R.toEuclideanLin (b i)⟫ := by
      rw [hEig, real_inner_smul_right, real_inner_self_eq_norm_sq, hbUnit, one_pow, mul_one]
    _ = _ := by rw [hRdiff, map_sub, LinearMap.sub_apply, inner_sub_right]
  have hEigenBound : (∑ i, |ev i|) ≤ 2 * τ + a := calc
    _ ≤ ∑ i, (⟪b i, (P * X * P).toEuclideanLin (b i)⟫ +
        ⟪b i, (P * Y * P).toEuclideanLin (b i)⟫) := by
      apply Finset.sum_le_sum
      intro i _
      rw [hEigDiff]
      refine (abs_sub _ _).trans_eq ?_
      rw [abs_of_nonneg (quadratic_nonneg _ hPY _), abs_of_nonneg (quadratic_nonneg _ hPX _), add_comm]
    _ = (P * X * P).trace + (P * Y * P).trace := by
      rw [Finset.sum_add_distrib, sum_orthonormal_quadratic_eq_trace b _ hPX.isHermitian,
        sum_orthonormal_quadratic_eq_trace b _ hPY.isHermitian]
    _ ≤ _ := htraceBound
  have hOrth (i : Fin n) (hi : ev i ≠ 0) : ⟪flat U, flat (projector (b i))⟫ = 0 := by
    have h := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hR) z (b i)
    rw [hRz, hEig, inner_zero_left, real_inner_smul_right] at h
    have hzbi : ⟪z, b i⟫ = 0 := (mul_eq_zero.mp h.symm).resolve_left hi
    have hQv : Q.toEuclideanLin (b i) = 0 := by
      dsimp [Q]
      rw [projector_action, hzbi, zero_smul]
    rw [← quadratic_eq_flat_inner, hUdecomp, map_add, LinearMap.add_apply,
      toEuclideanLin_mul_apply Q H, toEuclideanLin_mul_apply (P * H) Q, hQv, map_zero, add_zero]
    dsimp [Q]
    rw [projector_action, real_inner_smul_right, real_inner_comm z (b i), hzbi, mul_zero]
  have hTail : |⟪T (flat U), T (flat R)⟫| ≤ (1 / 10 : ℝ) * a * (2 * τ + a) := by
    have heq : ⟪T (flat U), T (flat R)⟫ =
        ∑ i, ev i * ⟪T (flat U), T (flat (projector (b i)))⟫ := by
      nth_rw 1 [spectral_decomposition R hR]
      simp only [flat_sum, flat_smul, map_sum, map_smul, inner_sum, real_inner_smul_right, ev, b]
    rw [heq]
    calc
      _ ≤ ∑ i, |ev i * ⟪T (flat U), T (flat (projector (b i)))⟫| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ((1 / 10 : ℝ) * a) * |ev i| := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : ev i = 0
        · simp [hi]
        rw [abs_mul, mul_comm ((1 / 10 : ℝ) * a)]
        exact mul_le_mul_of_nonneg_left (rankFour_pairing_bound ξ hRIP U hU hUrank
          (b i) (hbUnit i) (hOrth i hi)) (abs_nonneg _)
      _ = ((1 / 10 : ℝ) * a) * ∑ i, |ev i| := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hEigenBound (by dsimp [a]; positivity)
  have ha : 0 ≤ a := norm_nonneg _
  have hRIP_U := rankFour_norm_bounds ξ hRIP U hU (hUrank.trans (by norm_num))
  have hNormU : ‖T (flat U)‖ ≤ (6 / 5 : ℝ) * a := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    change ‖T (flat U)‖ ^ 2 ≤ ((6 / 5 : ℝ) * a) ^ 2
    nlinarith only [hRIP_U.2, sq_nonneg a]
  have hInner : ⟪T (flat U), T (flat H)⟫ ≤ (12 / 5 : ℝ) * a := calc
    _ ≤ |⟪T (flat U), T (flat H)⟫| := le_abs_self _
    _ ≤ ‖T (flat U)‖ * ‖T (flat H)‖ := abs_real_inner_le_norm _ _
    _ ≤ ((6 / 5 : ℝ) * a) * 2 :=
      mul_le_mul hNormU hres (norm_nonneg _) (by positivity)
    _ = _ := by ring
  have hNormSq : ‖T (flat U)‖ ^ 2 =
      ⟪T (flat U), T (flat H)⟫ - ⟪T (flat U), T (flat R)⟫ := by
    have hSplit : H = U + R := by dsimp [U]; abel
    rw [hSplit, flat_add, map_add, inner_add_right, real_inner_self_eq_norm_sq]
    ring
  have haBound : a ≤ 3 + τ := by
    by_cases hzero : a = 0
    · linarith
    have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm hzero)
    have hh : (9 / 10 : ℝ) * a ^ 2 ≤ (12 / 5 : ℝ) * a + (1 / 10 : ℝ) * a * (2 * τ + a) := by
      have hlow := hRIP_U.1
      change (9 / 10 : ℝ) * a ^ 2 ≤ ‖T (flat U)‖ ^ 2 at hlow
      rw [hNormSq] at hlow
      linarith only [hlow, hInner, (abs_le.mp hTail).1]
    have hc : ((4 / 5 : ℝ) * a) * a ≤ ((12 / 5 : ℝ) + (1 / 5 : ℝ) * τ) * a := by
      nlinarith only [hh]
    have hc' := le_of_mul_le_mul_right hc hapos
    linarith
  have hquad := (abs_le.mp hHead).1
  simp only [H, map_sub, LinearMap.sub_apply, inner_sub_right] at hquad
  have hτeq : τ = X.trace - ⟪z, X.toEuclideanLin z⟫ := traceP X
  linarith [htrace, hτeq]

private theorem decode_planted_deficit_strong (hn : 0 < n)
    (ξ : Fin m → Fin n → Fin n → Bool) (hRIP : Cited.RankRIP 4 (1 / 10) ξ)
    (x : Label n) {X Y : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ elliptope n)
    (hY : Y ∈ elliptope n)
    (hres : PurePrivacy1694.Cited.eNorm (KSMain.signSketch ξ (Y - X)) ≤ 2) :
    1 - plantedQuadratic x Y / (n : ℝ) ^ 2 ≤
      2 * (1 - plantedQuadratic x X / (n : ℝ) ^ 2) + 3 / n := by
  let v : Fin n → ℝ := fun i => sign (x i)
  let z₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  let r := Real.sqrt (n : ℝ)
  let z := r⁻¹ • z₀
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 < r := Real.sqrt_pos.2 hnR
  have hrsq : r ^ 2 = (n : ℝ) := Real.sq_sqrt hnR.le
  have hv (i : Fin n) : v i ^ 2 = 1 := by
    cases hi : x i <;> norm_num [v, KSMain.sign, hi]
  have hnormSq : ‖z₀‖ ^ 2 = (n : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [z₀, hv]
  have hnorm : ‖z₀‖ = r := by
    rw [← Real.sqrt_sq (norm_nonneg z₀), hnormSq]
  have hz : ‖z‖ = 1 := by
    dsimp [z]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le), hnorm,
      inv_mul_cancel₀ hr.ne']
  have trace_elliptope (M : Matrix (Fin n) (Fin n) ℝ) (hM : M ∈ elliptope n) :
      M.trace = (n : ℝ) := by simp [Matrix.trace, Matrix.diag, hM.2]
  have hQ (M : Matrix (Fin n) (Fin n) ℝ) :
      ⟪z, M.toEuclideanLin z⟫ = plantedQuadratic x M / n := by
    have hquad : ⟪z₀, M.toEuclideanLin z₀⟫ = plantedQuadratic x M := by
      rw [plantedQuadratic_eq_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, dotProduct_comm]
    dsimp [z]
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← pow_two,
      inv_pow, hrsq, hquad, div_eq_mul_inv, mul_comm]
  have hscaled := unit_quadratic_deficit ξ hRIP X Y hX.1 hY.1
    ((trace_elliptope Y hY).trans (trace_elliptope X hX).symm) z hz
    (by rwa [← eNorm_signSketch_eq])
  rw [trace_elliptope X hX, trace_elliptope Y hY, hQ X, hQ Y] at hscaled
  have hfactor (M : Matrix (Fin n) (Fin n) ℝ) :
      (n : ℝ) * (1 - plantedQuadratic x M / (n : ℝ) ^ 2) =
        (n : ℝ) - plantedQuadratic x M / n := by field_simp [hnR.ne']
  rw [← hfactor X, ← hfactor Y] at hscaled
  apply le_of_mul_le_mul_left _ hnR
  have hthree : (n : ℝ) * (3 / (n : ℝ)) = 3 := by field_simp [hnR.ne']
  rw [mul_add, hthree]
  linarith only [hscaled, show (n : ℝ) * (2 * (1 - plantedQuadratic x X / (n : ℝ) ^ 2)) =
    2 * ((n : ℝ) * (1 - plantedQuadratic x X / (n : ℝ) ^ 2)) by ring]

/-- The correlation transfer with the paper's constants. -/
theorem decode_planted_deficit (hn : 0 < n)
    (ξ : Fin m → Fin n → Fin n → Bool) (hRIP : Cited.RankRIP 4 (1 / 10) ξ)
    (x : Label n) {X Y : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ elliptope n)
    (hY : Y ∈ elliptope n)
    (hres : PurePrivacy1694.Cited.eNorm (KSMain.signSketch ξ (Y - X)) ≤ 2) :
    1 - plantedQuadratic x Y / (n : ℝ) ^ 2 ≤
      3 * (1 - plantedQuadratic x X / (n : ℝ) ^ 2) + 6 / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : 0 ≤ 1 - plantedQuadratic x X / (n : ℝ) ^ 2 := by
    apply sub_nonneg.mpr
    exact (div_le_iff₀ (by positivity)).mpr (by simpa using plantedQuadratic_le x hX)
  apply (decode_planted_deficit_strong hn ξ hRIP x hX hY hres).trans
  rw [show (6 : ℝ) / n = 3 / n + 3 / n by ring]
  linarith only [hx, show 0 ≤ (3 : ℝ) / n by positivity]

/-- The witness and decoded matrix may each have residual at most one from
the same sketch. No further relation between the two matrices is required. -/
theorem decode_planted_deficit_of_residuals (hn : 0 < n)
    (ξ : Fin m → Fin n → Fin n → Bool) (hRIP : Cited.RankRIP 4 (1 / 10) ξ)
    (x : Label n) {X Y : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ elliptope n)
    (hY : Y ∈ elliptope n) (y : Fin m → ℝ)
    (hresX : PurePrivacy1694.Cited.eNorm (fun k => KSMain.signSketch ξ X k - y k) ≤ 1)
    (hresY : PurePrivacy1694.Cited.eNorm (fun k => KSMain.signSketch ξ Y k - y k) ≤ 1) :
    1 - plantedQuadratic x Y / (n : ℝ) ^ 2 ≤
      3 * (1 - plantedQuadratic x X / (n : ℝ) ^ 2) + 6 / n := by
  apply decode_planted_deficit hn ξ hRIP x hX hY
  let yE : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 y
  let T := KSGlue.signSketchCLM ξ
  have he (M : Matrix (Fin n) (Fin n) ℝ) :
      WithLp.toLp 2 (fun k => KSMain.signSketch ξ M k - y k) = T (flat M) - yE := by
    ext k
    simp only [T, yE, PiLp.sub_apply, KSGlue.signSketchCLM_flat]
  rw [eNorm_eq_norm_toLp, he] at hresX hresY
  rw [eNorm_signSketch_eq, flat_sub, map_sub]
  have h := dist_triangle (T (flat Y)) yE (T (flat X))
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev yE] at h
  exact h.trans (by linarith only [hresX, hresY])

end PurePrivacy1694.SBMPartial
