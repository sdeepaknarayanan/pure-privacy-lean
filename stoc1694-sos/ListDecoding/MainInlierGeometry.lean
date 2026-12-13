module

public import ListDecoding.MainInlierPoint
public import ListDecoding.MainInlierMoments
public import MaxCut.Sketch

/-! Exact covariance, radius, and sketch estimates for the inlier point. -/

@[expose] public section

namespace ListDecoding

open MvPolynomial SoS SoS.Solver Matrix Finset RawCertificate
open scoped BigOperators

noncomputable section

private theorem mainSum_range {β : Type*} [AddCommMonoid β] (n : ℕ) (f : ℕ → β) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  rw [Coords.sum_map_getElem]
  exact Fintype.sum_equiv (finCongr List.length_range) _ _ fun i => by simp

private theorem eval_mainMean (a : Layout) (I : Finset (Fin a.records))
    (Y : Data a.records a.dimension) (μ : Vec a.dimension)
    (Q : Matrix (Fin a.directionBasis.length) (Fin a.directionBasis.length) ℝ)
    (U : Matrix (Fin a.dimension) (Fin a.dimension) ℝ) (j : Fin a.dimension) :
    eval (mainInlierPoint a I Y μ Q U) ((indeterminate a.size (a.mean j)).toPoly a.size) = μ j := by
  rw [toPoly_indeterminate (⟨a.mean j, a.mean_lt_size j.isLt⟩ : Fin a.size), eval_X]
  exact mainInlierPoint_mean a I Y μ Q U j

/-- The mean and moment factor satisfy their separate raw radius inequalities. -/
theorem eval_mainInlierPoint_radii (a : Layout) (I : Finset (Fin a.records))
    (Y : Data a.records a.dimension) (μ : Vec a.dimension)
    (Q : Matrix (Fin a.directionBasis.length) (Fin a.directionBasis.length) ℝ)
    (U : Matrix (Fin a.dimension) (Fin a.dimension) ℝ) (R : ℚ)
    (hμ : ‖μ‖ ≤ (R : ℝ)) (hQ : ∑ i, ∑ j, Q i j ^ 2 ≤ 1) :
    0 ≤ eval (mainInlierPoint a I Y μ Q U) ((meanRadius a R).toPoly a.size) ∧
    0 ≤ eval (mainInlierPoint a I Y μ Q U) ((gramRadius a).toPoly a.size) := by
  let z := mainInlierPoint a I Y μ Q U
  change 0 ≤ eval z _ ∧ 0 ≤ eval z _
  constructor
  · have hm (j : Fin a.dimension) :
        eval z ((RawCertificate.pow a.size (indeterminate a.size (a.mean j)) 2).toPoly a.size) = μ j ^ 2 := by
      rw [toPoly_pow, map_pow, eval_mainMean]
    unfold meanRadius
    rw [toPoly_sub, toPoly_constant, MaxCut.toPoly_flatMap, mainSum_range, map_sub, eval_C, map_sum, Rat.cast_pow]
    apply sub_nonneg.mpr
    simp only [hm, ← EuclideanSpace.real_norm_sq_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) hμ _
  · rw [blockGramRadius_toPoly, map_sub, map_one, map_sum]
    apply sub_nonneg.mpr
    simp only [map_pow, eval_X]
    rw [← Fintype.sum_equiv (blockGramPairIndex a) (fun x => z (blockGramEntrySite a x.1 x.2) ^ 2)
      (fun j => z (blockGramFlatSite a j) ^ 2) (fun x => by rw [blockGramFlatSite_pair])]
    simp only [z, mainInlierPoint_gram]
    rwa [← Finset.univ_product_univ, Finset.sum_product]

/-- The exact residual-covariance factor proves every raw covariance row. -/
theorem eval_mainInlierPoint_covariance_rows (a : Layout) (I : Finset (Fin a.records))
    (Y : Data a.records a.dimension) (μ : Vec a.dimension)
    (Q : Matrix (Fin a.directionBasis.length) (Fin a.directionBasis.length) ℝ)
    (U : Matrix (Fin a.dimension) (Fin a.dimension) ℝ) (m κ : ℚ)
    (hU : ∀ i j : Fin a.dimension, (U * Uᵀ) i j =
      (if i = j then (κ : ℝ) else 0) - (m : ℝ)⁻¹ * ∑ k : Fin a.records,
        (Y k i - μ i) * (Y k j - μ j)) :
    ∀ g ∈ covarianceEquations a m κ, eval (mainInlierPoint a I Y μ Q U) (g.toPoly a.size) = 0 := by
  intro g hg
  obtain ⟨i, hi, hgi⟩ := List.mem_flatMap.mp hg
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hgi
  let ii : Fin a.dimension := ⟨i, List.mem_range.mp hi⟩
  let jj : Fin a.dimension := ⟨j, List.mem_range.mp hj⟩
  change eval (mainInlierPoint a I Y μ Q U) ((scoreCovarianceRow a m κ ii jj).toPoly a.size) = 0
  rw [scoreCovarianceRow_poly]
  have hIte : eval (mainInlierPoint a I Y μ Q U) (if ii = jj then C (κ : ℝ) else 0) =
      if ii = jj then (κ : ℝ) else 0 := by split <;> simp
  have hDev (i : Fin a.records) (j : Fin a.dimension) :
      eval (mainInlierPoint a I Y μ Q U) (scoreDeviation a i j) = Y i j - μ j := by
    simp only [scoreDeviation, map_sub, eval_X, mainInlierPoint_latent]
    change Y i j - mainInlierPoint a I Y μ Q U (decoderBlockMeanSite a j) = _
    rw [mainInlierPoint_mean]
  simp only [map_sub, map_mul, map_sum, eval_C, hIte, hDev]
  have hF (i j : Fin a.dimension) : eval (mainInlierPoint a I Y μ Q U) (scoreCovarianceFactor a i j) = U i j := by
    simp only [scoreCovarianceFactor, eval_X, mainInlierPoint_covariance]
  simp only [hF]
  have h := hU ii jj
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
  exact sub_eq_zero.mpr h.symm

/-- The raw sketch evaluates to the linear sketch of the mean outer product. -/
theorem mainInlierPoint_sketch {q : ℕ} (p : CertificateProgramParams)
    (Z : Fin q → ℕ → ℕ → ℚ) (I : Finset (Fin p.layout.records))
    (Y : Data p.layout.records p.layout.dimension) (μ : Vec p.layout.dimension)
    (Q : Matrix (Fin p.layout.directionBasis.length) (Fin p.layout.directionBasis.length) ℝ)
    (U : Matrix (Fin p.layout.dimension) (Fin p.layout.dimension) ℝ) :
    (rawCertificateSystem p Z).sketch (mainPointEvaluation p.layout (mainInlierPoint p.layout I Y μ Q U)) =
      MaxCut.sketch (fun (l : Fin q) (i j : Fin p.layout.dimension) => (Z l i j : ℝ))
        (Matrix.vecMulVec (fun i => μ i) (fun i => μ i)) := by
  ext l
  rw [mainPointEvaluation_sketch]
  let a := p.layout
  change eval (mainInlierPoint a I Y μ Q U) ((rawSketch a Z l).toPoly a.size) =
    ∑ i : Fin a.dimension, ∑ j : Fin a.dimension, (Z l i j : ℝ) * (μ i * μ j)
  unfold rawSketch
  rw [MaxCut.toPoly_flatMap, mainSum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MaxCut.toPoly_flatMap, mainSum_range, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [toPoly_scale, toPoly_mul]
  simp only [map_mul, eval_C, eval_mainMean]

/-- Rank-one RIP places the true mean's sketch inside the numerical score ball. -/
theorem rankOneSketch_radius {d q r : ℕ}
    {Z : Fin q → Matrix (Fin d) (Fin d) ℝ} {μ : Vec d} {R η : ℝ}
    (hRIP : MaxCut.RIP Z r (1 / 10)) (hr : 1 ≤ r) (hμ : ‖μ‖ ≤ R)
    (hη : η ≤ R ^ 2) :
    ‖MaxCut.sketch Z (Matrix.vecMulVec (fun i => μ i) (fun i => μ i))‖ ≤ 2 * R ^ 2 - η / 4 := by
  let M := Matrix.vecMulVec (fun i => μ i) (fun i => μ i)
  have hM : M.IsSymm := by
    unfold Matrix.IsSymm
    ext i j
    simp only [M, Matrix.transpose_apply, Matrix.vecMulVec_apply]
    exact mul_comm _ _
  have hrM : M.rank ≤ r := (Matrix.rank_vecMulVec_le _ _).trans hr
  have hf : MaxCut.frob M M = ‖μ‖ ^ 4 := by
    unfold MaxCut.frob
    simp only [M, Matrix.vecMulVec_apply]
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, EuclideanSpace.real_norm_sq_eq, pow_two, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h := (hRIP M hM hrM).2
  rw [hf] at h
  have hh : ‖MaxCut.sketch Z M‖ ≤ (7 / 4 : ℝ) * R ^ 2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    have hμ₄ := pow_le_pow_left₀ (norm_nonneg μ) hμ 4
    calc
      _ ≤ (1 + (1 / 10 : ℝ)) * ‖μ‖ ^ 4 := h
      _ ≤ (1 + (1 / 10 : ℝ)) * R ^ 4 := by gcongr
      _ ≤ _ := by nlinarith only [pow_nonneg (sq_nonneg R) 2]
  exact hh.trans (by linarith only [hη])

end

end ListDecoding
