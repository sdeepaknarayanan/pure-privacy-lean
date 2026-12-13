import Solutions.KSSDP
import Solutions.KSRIPLocalization

set_option autoImplicit false

/-!
Common-direction geometry on certified graphs, submitted Lemma 8.10 (p.72).
This file derives the `1-5ν` quadratic alignment from actual PSD trace-one
matrices and the spectral cap on their midpoint. The sketch localization
consequence uses rank-two RIP directly, avoiding a separate nuclear norm API.
-/

open scoped BigOperators Matrix RealInnerProductSpace
open PurePrivacy1694KSScoreSensitivity KS1694RIP KS1694SDPSpectral KS1694SDP

namespace KS1694Direction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem flat_inner_eq_pairing (X Y : Matrix ι ι ℝ) :
    ⟪flat X, flat Y⟫ = matrixPairing X Y := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
    flat, Fintype.sum_prod_type, matrixPairing]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem frobenius_sq_eq_eigenvalues (X : Matrix ι ι ℝ) (hX : X.IsHermitian) :
    ‖flat X‖ ^ 2 = ∑ i, hX.eigenvalues i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, flat_inner_eq_pairing, pairing_spectral_expansion X X hX]
  apply Finset.sum_congr rfl
  intro i _
  rw [eigenvector_quadratic]
  ring

theorem psd_frobenius_sq_le_one (X : Matrix ι ι ℝ) (hX : X.PosSemidef)
    (htrace : X.trace = 1) : ‖flat X‖ ^ 2 ≤ 1 := by
  rw [frobenius_sq_eq_eigenvalues X hX.isHermitian]
  have hs := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (f := hX.isHermitian.eigenvalues) (fun i _ => hX.eigenvalues_nonneg i)
  have hsum : ∑ i, hX.isHermitian.eigenvalues i = 1 :=
    hX.isHermitian.trace_eq_sum_eigenvalues.symm.trans htrace
  simpa only [hsum,one_pow] using hs

theorem eigenvalue_sq_le_frobenius_sq (X : Matrix ι ι ℝ) (hX : X.IsHermitian) (i : ι) :
    hX.eigenvalues i ^ 2 ≤ ‖flat X‖ ^ 2 := by
  rw [frobenius_sq_eq_eigenvalues X hX]
  exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- An eigenvalue bound is converted to the actual PSD/Loewner cap. -/
theorem cap_posSemidef_of_eigenvalues_le (X : Matrix ι ι ℝ) (hX : X.IsHermitian)
    (c : ℝ) (hev : ∀ i, hX.eigenvalues i ≤ c) :
    (c • (1 : Matrix ι ι ℝ) - X).PosSemidef := by
  have hherm : (c • (1 : Matrix ι ι ℝ) - X).IsHermitian := by
    apply Matrix.IsHermitian.sub _ hX
    apply Matrix.IsHermitian.smul Matrix.isHermitian_one
    simp [IsSelfAdjoint]
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨hherm, ?_⟩
  intro v
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hupper : ⟪u, X.toEuclideanLin u⟫ ≤ c * ‖u‖ ^ 2 := by
    rw [SBM1694Spectral.rayleigh_eq_sum_eigenvalues hX]
    calc
      _ ≤ ∑ i, c * ⟪hX.eigenvectorBasis i,u⟫ ^ 2 :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hev i) (sq_nonneg _))
      _ = _ := by rw [← Finset.mul_sum, hX.eigenvectorBasis.sum_sq_inner_right]
  have hform : ⟪u, (c • (1 : Matrix ι ι ℝ) - X).toEuclideanLin u⟫ =
      c * ‖u‖ ^ 2 - ⟪u, X.toEuclideanLin u⟫ := by
    simp [Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hp : 0 ≤ ⟪u, (c • (1 : Matrix ι ι ℝ) - X).toEuclideanLin u⟫ := by
    rw [hform]
    linarith
  rw [euclidean_quadratic_eq_dot] at hp
  simpa only [u, WithLp.ofLp_toLp, star_trivial] using hp

theorem exists_eigenvalue_gt_of_not_cap (X : Matrix ι ι ℝ) (hX : X.IsHermitian)
    (c : ℝ) (hnot : ¬ (c • (1 : Matrix ι ι ℝ) - X).PosSemidef) :
    ∃ i, c < hX.eigenvalues i := by
  by_contra h
  push_neg at h
  exact hnot (cap_posSemidef_of_eigenvalues_le X hX c h)

/-- A nearly rank-one midpoint forces a large Frobenius pairing. -/
theorem midpoint_pairing_gt (X Y : Matrix ι ι ℝ) (hX : X.PosSemidef)
    (hY : Y.PosSemidef) (htraceX : X.trace = 1) (htraceY : Y.trace = 1)
    (ν : ℝ) (hν : ν < 1)
    (hmid : ¬ ((1 - ν) • (1 : Matrix ι ι ℝ) - (1 / 2 : ℝ) • (X + Y)).PosSemidef) :
    1 - 4 * ν < matrixPairing X Y := by
  let M := (1 / 2 : ℝ) • (X + Y)
  have hM : M.PosSemidef := (hX.add hY).smul (by norm_num)
  obtain ⟨i,hi⟩ := exists_eigenvalue_gt_of_not_cap M hM.isHermitian (1-ν) hmid
  have hlow := eigenvalue_sq_le_frobenius_sq M hM.isHermitian i
  have hXnorm := psd_frobenius_sq_le_one X hX htraceX
  have hYnorm := psd_frobenius_sq_le_one Y hY htraceY
  have heq : ‖flat M‖ ^ 2 =
      (‖flat X‖ ^ 2 + ‖flat Y‖ ^ 2 + 2 * matrixPairing X Y) / 4 := by
    rw [show flat M = (1 / 2 : ℝ) • (flat X + flat Y) by rfl,
      norm_smul, mul_pow, norm_add_sq_real, flat_inner_eq_pairing]
    norm_num
    ring
  rw [heq] at hlow
  nlinarith [sq_nonneg ν]

/-- The high eigenvalue leaves at most `ν` trace in all other directions. -/
theorem near_rankOne_quadratic_upper (Y : Matrix ι ι ℝ) (hY : Y.PosSemidef)
    (htrace : Y.trace = 1) (j : ι) (ν : ℝ) (hν : 0 ≤ ν)
    (hj : 1 - ν < hY.isHermitian.eigenvalues j)
    (u : EuclideanSpace ℝ ι) (hu : ‖u‖ = 1) :
    ⟪u,Y.toEuclideanLin u⟫ ≤ ⟪hY.isHermitian.eigenvectorBasis j,u⟫ ^ 2 + ν := by
  let ev := hY.isHermitian.eigenvalues
  let b := hY.isHermitian.eigenvectorBasis
  have hsum : ∑ i, ev i = 1 := hY.isHermitian.trace_eq_sum_eigenvalues.symm.trans htrace
  have hjle : ev j ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun i _ => hY.eigenvalues_nonneg i) (Finset.mem_univ j)
  have hrest : ∑ i ∈ Finset.univ.erase j, ev i = 1 - ev j := by
    have h := Finset.sum_erase_add Finset.univ ev (Finset.mem_univ j)
    linarith
  have hevi (i : ι) (hi : i ≠ j) : ev i ≤ ν := by
    have hsingle := Finset.single_le_sum (s := Finset.univ.erase j) (f := ev)
      (fun k _ => hY.eigenvalues_nonneg k) (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ i⟩)
    rw [hrest] at hsingle
    dsimp [ev] at *
    linarith
  rw [SBM1694Spectral.rayleigh_eq_sum_eigenvalues hY.isHermitian]
  calc
    _ ≤ ∑ i, ((if i = j then 1 else 0) + ν) * ⟪b i,u⟫ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      by_cases hi : i = j
      · simp only [hi,ite_true]
        linarith
      · simpa [hi] using hevi i hi
    _ = _ := by
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq', ← Finset.mul_sum, b.sum_sq_inner_right, hu]
      simp [b]

/-- The deterministic `1-5ν` conclusion of the common-direction argument. -/
theorem common_direction_alignment (X Y : Matrix ι ι ℝ) (hX : X.PosSemidef)
    (hY : Y.PosSemidef) (htraceX : X.trace = 1) (htraceY : Y.trace = 1)
    (ν : ℝ) (hν0 : 0 ≤ ν) (hν1 : ν < 1)
    (j : ι) (hj : 1 - ν < hY.isHermitian.eigenvalues j)
    (hmid : ¬ ((1 - ν) • (1 : Matrix ι ι ℝ) - (1 / 2 : ℝ) • (X + Y)).PosSemidef) :
    1 - 5 * ν < ⟪hY.isHermitian.eigenvectorBasis j,
      X.toEuclideanLin (hY.isHermitian.eigenvectorBasis j)⟫ := by
  have hl := midpoint_pairing_gt X Y hX hY htraceX htraceY ν hν1 hmid
  have hsum : ∑ i, hX.isHermitian.eigenvalues i = 1 :=
    hX.isHermitian.trace_eq_sum_eigenvalues.symm.trans htraceX
  have hcomm : matrixPairing X Y = matrixPairing Y X := by
    unfold matrixPairing
    simp only [mul_comm]
  have hu : matrixPairing Y X ≤
      ⟪hY.isHermitian.eigenvectorBasis j,X.toEuclideanLin (hY.isHermitian.eigenvectorBasis j)⟫ + ν := by
    rw [pairing_spectral_expansion Y X hX.isHermitian,
      SBM1694Spectral.rayleigh_eq_sum_eigenvalues hX.isHermitian]
    calc
      _ ≤ ∑ i, hX.isHermitian.eigenvalues i *
          (⟪hY.isHermitian.eigenvectorBasis j,hX.isHermitian.eigenvectorBasis i⟫ ^ 2 + ν) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
          (near_rankOne_quadratic_upper Y hY htraceY j ν hν0 hj _
            (hX.isHermitian.eigenvectorBasis.orthonormal.1 i)) (hX.eigenvalues_nonneg i))
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [real_inner_comm]
  rw [hcomm] at hl
  linarith

section ScoreCertificate

open KS1694SDPGeometry

/-- Midpoint concavity of the exact penalized score, proved from its quadratic expansion. -/
theorem score_midpoint_concave {n : ℕ} (η : ℝ) (hη : 0 ≤ η)
    (Q X Y : Matrix (Fin n) (Fin n) ℝ) :
    (penalizedScore η Q X + penalizedScore η Q Y) / 2 ≤
      penalizedScore η Q ((1 / 2 : ℝ) • (X + Y)) := by
  let M := (1 / 2 : ℝ) • (X + Y)
  have hX := penalty_expansion η Q M X
  have hY := penalty_expansion η Q M Y
  rw [pairing_sub_right] at hX hY
  have hlinear : matrixPairing (gradient η Q M) M =
      (matrixPairing (gradient η Q M) X + matrixPairing (gradient η Q M) Y) / 2 := by
    rw [show M = (1 / 2 : ℝ) • (X + Y) by rfl, pairing_smul_right]
    change (1 / 2 : ℝ) * pairingLinear (gradient η Q M) (X + Y) = _
    rw [map_add]
    change (1 / 2 : ℝ) * (matrixPairing (gradient η Q M) X + matrixPairing (gradient η Q M) Y) =
      (matrixPairing (gradient η Q M) X + matrixPairing (gradient η Q M) Y) / 2
    ring
  have hpX : 0 ≤ (η * n / 4) * ∑ i, (X i i - M i i) ^ 2 := by positivity
  have hpY : 0 ≤ (η * n / 4) * ∑ i, (Y i i - M i i) ^ 2 := by positivity
  change _ ≤ penalizedScore η Q M
  linarith

theorem feasible_midpoint {n : ℕ} (Γ : ℝ) (X Y : Matrix (Fin n) (Fin n) ℝ)
    (hX : X ∈ feasibleSet Γ) (hY : Y ∈ feasibleSet Γ) :
    (1 / 2 : ℝ) • (X + Y) ∈ feasibleSet Γ := by
  refine ⟨(hX.1.add hY.1).smul (by norm_num), ?_, ?_⟩
  · norm_num [Matrix.trace_smul, Matrix.trace_add, hX.2.1, hY.2.1]
  · intro i
    change (1 / 2 : ℝ) * (X i i + Y i i) ≤ Γ / n
    linarith [hX.2.2 i,hY.2.2 i]

theorem not_cap_of_score_gt {n : ℕ} (Γ ν η W : ℝ)
    (Q X : Matrix (Fin n) (Fin n) ℝ) (hX : X ∈ feasibleSet Γ)
    (hW : IsGreatest (penalizedScore η Q '' cappedFeasibleSet Γ ν) W)
    (hscore : W < penalizedScore η Q X) :
    ¬ ((1 - ν) • (1 : Matrix (Fin n) (Fin n) ℝ) - X).PosSemidef := by
  intro hcap
  have hh := hW.2 (show penalizedScore η Q X ∈
    penalizedScore η Q '' cappedFeasibleSet Γ ν from ⟨X,⟨hX,hcap⟩,rfl⟩)
  linarith

/-- The `1-5ν` conclusion of Lemma 8.10 follows from the actual score-gap
certificate. The leading eigendirection depends only on `Y`, not on `X`. -/
theorem certified_common_direction {n : ℕ} (Γ ν η h W : ℝ)
    (hη : 0 ≤ η) (hh : 0 < h) (hν0 : 0 ≤ ν) (hν1 : ν < 1)
    (Q Y : Matrix (Fin n) (Fin n) ℝ) (hY : Y ∈ feasibleSet Γ)
    (hW : IsGreatest (penalizedScore η Q '' cappedFeasibleSet Γ ν) W)
    (hgap : h < penalizedScore η Q Y - W) (j : Fin n)
    (hmax : ∀ i, hY.1.isHermitian.eigenvalues i ≤ hY.1.isHermitian.eigenvalues j)
    (X : Matrix (Fin n) (Fin n) ℝ) (hX : X ∈ feasibleSet Γ)
    (hnear : penalizedScore η Q Y - h / 2 ≤ penalizedScore η Q X) :
    1 - 5 * ν < ⟪hY.1.isHermitian.eigenvectorBasis j,
      X.toEuclideanLin (hY.1.isHermitian.eigenvectorBasis j)⟫ := by
  have hYnot := not_cap_of_score_gt Γ ν η W Q Y hY hW (by linarith)
  obtain ⟨i,hi⟩ := exists_eigenvalue_gt_of_not_cap Y hY.1.isHermitian (1-ν) hYnot
  have hj := hi.trans_le (hmax i)
  have hM := feasible_midpoint Γ X Y hX hY
  have hconc := score_midpoint_concave η hη Q X Y
  have hMnot := not_cap_of_score_gt Γ ν η W Q ((1/2:ℝ) • (X+Y)) hM hW (by linarith)
  exact common_direction_alignment X Y hX.1 hY.1 hX.2.1 hY.2.1 ν hν0 hν1 j hj hMnot

/-- The common-direction certificate supplies the actual sketch localization
used in the next lemma, without assuming a high-rank RIP estimate. -/
theorem certified_sketch_localization {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : EuclideanSpace ℝ (Fin n × Fin n) →ₗ[ℝ] F)
    (δ : ℝ) (hδ : 0 ≤ δ) (hRIP : RankTwoRIP A δ)
    (Γ ν η h W : ℝ) (hη : 0 ≤ η) (hh : 0 < h) (hν0 : 0 ≤ ν) (hν1 : ν < 1)
    (Q Y : Matrix (Fin n) (Fin n) ℝ) (hY : Y ∈ feasibleSet Γ)
    (hW : IsGreatest (penalizedScore η Q '' cappedFeasibleSet Γ ν) W)
    (hgap : h < penalizedScore η Q Y - W) (j : Fin n)
    (hmax : ∀ i, hY.1.isHermitian.eigenvalues i ≤ hY.1.isHermitian.eigenvalues j)
    (X : Matrix (Fin n) (Fin n) ℝ) (hX : X ∈ feasibleSet Γ)
    (hnear : penalizedScore η Q Y - h / 2 ≤ penalizedScore η Q X) :
    ‖A (flat (X - projector (hY.1.isHermitian.eigenvectorBasis j)))‖ ^ 2 <
      10 * (1 + δ) * ν := by
  have halign := certified_common_direction Γ ν η h W hη hh hν0 hν1 Q Y hY hW hgap j hmax X hX hnear
  have hnorm := psd_sketch_localization_sq A δ hRIP X hX.1 hX.2.1
    (hY.1.isHermitian.eigenvectorBasis j) (hY.1.isHermitian.eigenvectorBasis.orthonormal.1 j)
  have hmul := mul_lt_mul_of_pos_left (show 1 -
      ⟪hY.1.isHermitian.eigenvectorBasis j,X.toEuclideanLin (hY.1.isHermitian.eigenvectorBasis j)⟫ < 5*ν by linarith)
    (show 0 < 2*(1+δ) by linarith)
  nlinarith

end ScoreCertificate

end KS1694Direction
