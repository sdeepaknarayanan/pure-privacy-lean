module

public import ListDecoding.SubsampleCertificates

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace ListDecoding

noncomputable section

private def subsampleIndicatorMatrix {N : ℕ} (J : Finset (Fin N)) (i : Fin N) :
    Matrix (Fin 1) (Fin 1) ℝ :=
  (if i ∈ J then (1 : ℝ) else 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ)

private theorem subsampleIndicatorMean {N : ℕ} (J G : Finset (Fin N)) :
    Cited.matrixMean (subsampleIndicatorMatrix J) G =
      (((G ∩ J).card : ℝ) / G.card) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  unfold Cited.matrixMean subsampleIndicatorMatrix
  rw [← Finset.sum_smul, smul_smul, Finset.sum_boole]
  have h : G.filter (· ∈ J) = G ∩ J := by ext i; simp
  rw [h, div_eq_inv_mul]

private theorem subsampleIndicatorNorm (a : ℝ) :
    ‖a • (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = |a| := by
  rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs]

/-- Bernstein on one-by-one indicator matrices gives the required lower tail
for the number of retained inliers in a block sampled without replacement. -/
theorem subsample_count_lowerTail (hMat : Cited.MatrixSamplingWithoutReplacement)
    {N s : ℕ} (hN : 0 < N) (hs : 0 < s)
    (hSpace : ((Finset.univ : Finset (Fin N)).powersetCard s).Nonempty)
    (J : Finset (Fin N)) {α : ℝ} (hα : 0 < α)
    (hJlo : (99 / 100 : ℝ) * α * (N : ℝ) ≤ J.card)
    (hJhi : (J.card : ℝ) ≤ α * (N : ℝ)) :
    (Cslib.Probability.PMF.uniformOfFinset _ hSpace).toOuterMeasure
        {G | ((G ∩ J).card : ℝ) < α * (G.card : ℝ) / 2} ≤
      ENNReal.ofReal (2 * Real.exp (-(s : ℝ) * α / 48)) := by
  let A := subsampleIndicatorMatrix J
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hA (i : Fin N) : (A i).PosSemidef ∧ ‖A i‖ ≤ 1 := by
    by_cases hi : i ∈ J
    · simp [A, subsampleIndicatorMatrix, hi, Matrix.PosSemidef.one]
    · simp [A, subsampleIndicatorMatrix, hi, Matrix.PosSemidef.zero]
  let a := (J.card : ℝ) / N
  have haLow : (99 / 100 : ℝ) * α ≤ a := (le_div_iff₀ hNR).2 hJlo
  have haUp : a ≤ α := (div_le_iff₀ hNR).2 hJhi
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hmean : Cited.matrixMean A (Finset.univ : Finset (Fin N)) =
      a • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [subsampleIndicatorMean, Finset.univ_inter, Finset.card_univ, Fintype.card_fin]
  have havg : ‖Cited.matrixMean A (Finset.univ : Finset (Fin N))‖ ≤ α := by
    rwa [hmean, subsampleIndicatorNorm, abs_of_nonneg ha0]
  have h := (hMat N 1 s hSpace hs A 1 (α / 4)
    (by norm_num) (by positivity) hA).2 α havg
  refine (measure_mono ?_).trans (h.trans ?_)
  · intro G hbad
    change ((G ∩ J).card : ℝ) < α * (G.card : ℝ) / 2 at hbad
    have hG : (0 : ℝ) < G.card := by
      by_contra! h
      have hn : (G.card : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
      rw [hn, mul_zero, zero_div] at hbad
      exact (not_lt_of_ge (Nat.cast_nonneg _)) hbad
    have hsmall : ((G ∩ J).card : ℝ) / G.card < α / 2 := by
      apply (div_lt_iff₀ hG).mpr
      linarith
    change α / 4 < ‖Cited.matrixMean A G - Cited.matrixMean A Finset.univ‖
    rw [subsampleIndicatorMean, hmean, ← sub_smul, subsampleIndicatorNorm]
    have hp : ((G ∩ J).card : ℝ) / G.card - a < -(α / 4) := by linarith
    simpa only [neg_neg] using (neg_lt_neg hp).trans_le (neg_le_abs _)
  · apply ENNReal.ofReal_le_ofReal
    norm_num only [Nat.cast_one, mul_one]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hh : -(s : ℝ) * (α / 4) ^ 2 / (2 * α + 2 * (α / 4) / 3) =
        -(s : ℝ) * α * (3 / 104) := by
      field_simp
      ring
    rw [hh]
    have hsa : 0 ≤ (s : ℝ) * α := by positivity
    nlinarith only [hsa]


private theorem reindex_opNorm_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (A : Matrix ι ι ℝ) :
    ‖Matrix.reindex e e A‖ ≤ ‖A‖ := by
  let L := LinearIsometryEquiv.piLpCongrLeft (2 : ENNReal) ℝ ℝ e
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  let w := L.symm v
  have hv : L w = v := L.apply_symm_apply v
  have hAct : Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.reindex e e A) v =
      L (Matrix.toEuclideanCLM (𝕜 := ℝ) A w) := by
    rw [← hv]
    apply PiLp.ext
    intro i
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.reindex e e A) (L w)).ofLp i =
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A w).ofLp (e.symm i)
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
    change (∑ j, A (e.symm i) (e.symm j) * w.ofLp (e.symm j)) =
      ∑ j, A (e.symm i) j * w.ofLp j
    exact e.symm.sum_comp (fun j : ι ↦ A (e.symm i) j * w.ofLp j)
  rw [hAct, L.norm_map, ← hv, L.norm_map]
  simpa only [Matrix.l2_opNorm_toEuclideanCLM] using
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm w

/-- A simultaneous relabeling of rows and columns preserves the Euclidean operator norm. -/
theorem subsample_reindex_opNorm {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (A : Matrix ι ι ℝ) :
    ‖Matrix.reindex e e A‖ = ‖A‖ := by
  refine le_antisymm (reindex_opNorm_le e A) ?_
  simpa using reindex_opNorm_le e.symm (Matrix.reindex e e A)

/-- The matrix concentration theorem works directly on the tensor indices. -/
theorem tensorMatrix_sampling_withoutReplacement (hMat : Cited.MatrixSamplingWithoutReplacement)
    {N d k s : ℕ} (hSpace : ((univ : Finset (Fin N)).powersetCard s).Nonempty) (hs : 0 < s)
    (X : Data N d) (μ : Vec d) {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hNorm : ∀ i, ‖subsampleTensorOuter k (X i - μ)‖ ≤ L) :
    let P := Cslib.Probability.PMF.uniformOfFinset _ hSpace
    let failure := P.toOuterMeasure {G |
      δ < ‖subsampleTensorMean k X G μ - subsampleTensorMean k X univ μ‖}
    failure ≤ ENNReal.ofReal (2 * (d : ℝ) ^ k * Real.exp (-(s : ℝ) * δ ^ 2 / (8 * L ^ 2))) ∧
      ∀ L' : ℝ, ‖subsampleTensorMean k X univ μ‖ ≤ L' →
      failure ≤ ENNReal.ofReal
        (2 * (d : ℝ) ^ k * Real.exp (-(s : ℝ) * δ ^ 2 / (2 * L * L' + 2 * L * δ / 3))) := by
  intro P failure
  let m := d ^ k
  let e : TensorIndex d k ≃ Fin m :=
    (Fintype.equivFin (TensorIndex d k)).trans (finCongr (by simp [TensorIndex, m]))
  let A (i : Fin N) := (Matrix.reindex e e) (subsampleTensorOuter k (X i - μ))
  have hAi (i : Fin N) : (A i).PosSemidef ∧ ‖A i‖ ≤ L := by
    refine ⟨(subsampleTensorOuter_posSemidef k (X i - μ)).submatrix _, ?_⟩
    dsimp only [A]
    rw [subsample_reindex_opNorm]
    exact hNorm i
  have hMean (G : Finset (Fin N)) : Cited.matrixMean A G =
      Matrix.reindex e e (subsampleTensorMean k X G μ) := by
    ext i j
    simp [Cited.matrixMean, A, subsampleTensorMean, Matrix.reindex_apply, Matrix.smul_apply,
      Matrix.sum_apply]
  have hD (G : Finset (Fin N)) :
      ‖Cited.matrixMean A G - Cited.matrixMean A univ‖ =
        ‖subsampleTensorMean k X G μ - subsampleTensorMean k X univ μ‖ := by
    rw [hMean, hMean]
    have heq : Matrix.reindex e e (subsampleTensorMean k X G μ) -
        Matrix.reindex e e (subsampleTensorMean k X univ μ) =
      Matrix.reindex e e (subsampleTensorMean k X G μ - subsampleTensorMean k X univ μ) := by
      ext i j
      rfl
    rw [heq, subsample_reindex_opNorm]
  have h := hMat N m s hSpace hs A L δ hL hδ hAi
  simp only [hD, m, Nat.cast_pow] at h
  refine ⟨h.1, ?_⟩
  intro L' hL'
  apply h.2 L'
  rwa [hMean, subsample_reindex_opNorm]


/-- Matrix tail for the Appendix A.7 version of Lemma 11.41, using the Hoeffding bound for `t ≥ 4`.
The constant 80000 simultaneously covers Hoeffding and Bernstein. -/
theorem trimmedTensor_sampling_tail (hMat : Cited.MatrixSamplingWithoutReplacement)
    {N d k s : ℕ} (hd : 0 < d) (hk : 0 < k)
    (hSpace : ((univ : Finset (Fin N)).powersetCard s).Nonempty) (hs : 0 < s)
    (X : Data N d) (μ : Vec d) {B : ℝ} (hB : 0 < B)
    (hNorm : ∀ i, ‖subsampleTensorOuter k (X i - μ)‖ ≤ 100 * (d : ℝ) ^ k * B)
    (hCert : MomentBound X univ μ (2 * k) ((100 / 99 : ℝ) * B)) :
    (Cslib.Probability.PMF.uniformOfFinset _ hSpace).toOuterMeasure
      {G | B < ‖subsampleTensorMean k X G μ - subsampleTensorMean k X univ μ‖} ≤
        ENNReal.ofReal (2 * (d : ℝ) ^ k *
          Real.exp (-(s : ℝ) / (80000 * (subsampleFactor (2 * k) d : ℝ)))) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  let L := 100 * (d : ℝ) ^ k * B
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨hHoeff, hBern⟩ :=
    tensorMatrix_sampling_withoutReplacement hMat hSpace hs X μ hL hB hNorm
  by_cases h1 : k = 1
  · subst k
    have hCert' : MomentBound X univ μ 2 ((100 / 99 : ℝ) * B) := hCert
    have hAvg := subsampleTensorMean_quadratic_opNorm_le (by positivity) hCert'
    refine (hBern _ hAvg).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hForm : L = 100 * (d : ℝ) * B := by simp [L]
    have hDen : 2 * L * ((100 / 99 : ℝ) * B) + 2 * L * B / 3 =
        ((20000 / 99 + 200 / 3 : ℝ) * (d : ℝ)) * B ^ 2 := by
      rw [hForm]
      ring
    have hCancel : -(s : ℝ) * B ^ 2 /
        (2 * L * ((100 / 99 : ℝ) * B) + 2 * L * B / 3) =
      -(s : ℝ) / ((20000 / 99 + 200 / 3 : ℝ) * (d : ℝ)) := by
      rw [hDen]
      field_simp
    rw [hCancel, show subsampleFactor (2 * 1) d = d by simp [subsampleFactor]]
    simp only [neg_div]
    apply neg_le_neg
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg s) (by positivity)
    exact mul_le_mul_of_nonneg_right (by norm_num) hdR.le
  · refine hHoeff.trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hne : 2 * k ≠ 2 := by omega
    rw [subsampleFactor, ite_eq_right hne, Nat.cast_pow]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    apply le_of_eq
    have hDen : 8 * L ^ 2 = (80000 * (d : ℝ) ^ (2 * k)) * B ^ 2 := by
      dsimp [L]
      rw [show 2 * k = k * 2 by omega, pow_mul, mul_pow, mul_pow]
      ring
    rw [hDen]
    field_simp

end

end ListDecoding
