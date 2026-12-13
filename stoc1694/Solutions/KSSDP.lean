import Solutions.KSSDPGeometrySpectral
import Solutions.KSSDPExistence

/-!
# The full deterministic penalized SDP certificate (equation 8.5)

Submitted paper 1694, printed pp. 63–64. Optimizer existence, first-order
optimality, the gradient's inertia, rank one, the diagonal cap, planted
correlation, the objective gap, and uniqueness are all derived here from the
actual matrix certificate hypotheses. No optimizer or rank-one conclusion is
assumed. The random-graph theorem establishing the input certificate is separate.
-/

open scoped BigOperators Matrix RealInnerProductSpace
open PurePrivacy1694KSScoreSensitivity KS1694SDPGeometry KS1694SDPSpectral
open KS1694SDPExistence KS1694RIP

namespace KS1694SDP

theorem euclidean_quadratic_eq_dot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    ⟪v, M.toEuclideanLin v⟫ = (fun i => v i) ⬝ᵥ (M *ᵥ (fun i => v i)) := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
    star_trivial, dotProduct_comm]

theorem flat_vector_unit {n : ℕ} (hn : 0 < n) (v : EuclideanSpace ℝ (Fin n))
    (hflat : ∀ i, (v i) ^ 2 = 1 / (n : ℝ)) : ‖v‖ = 1 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [hflat, hnR]
  nlinarith [norm_nonneg v]

/-- Equation (8.5), including existence and uniqueness of the actual capped SDP
optimizer. The spectral hypothesis is literally the sorted `λ₂(Q) ≤ 0`; the
flat planted vector is the source's binary vector divided by `sqrt(n)`.

The maximum value is the score of the exhibited projector. Its squared planted
correlation is at least `η/(2K) = ρ²`, and every feasible objective loss is at
least `η/2` times the rank-one alignment deficit. -/
theorem penalized_sdp_geometry {n : ℕ} (hn : 2 ≤ n)
    (η K : ℝ) (hη : 0 < η) (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.IsHermitian)
    (hrow : ∀ i, ∑ j, |Q i j| ≤ K)
    (hsecond : hQ.eigenvalues₀ ⟨1, by simpa only [Fintype.card_fin] using (show 1 < n by omega)⟩ ≤ 0)
    (v : EuclideanSpace ℝ (Fin n)) (hflat : ∀ i, (v i) ^ 2 = 1 / (n : ℝ))
    (hplanted : η ≤ ⟪v, Q.toEuclideanLin v⟫) :
    ∃ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 ∧
      projector w ∈ feasibleSet (2 + 4 * K / η) ∧
      IsGreatest (penalizedScore η Q '' feasibleSet (2 + 4 * K / η))
        (penalizedScore η Q (projector w)) ∧
      η / (2 * K) ≤ ⟪w, v⟫ ^ 2 ∧
      (∀ Y ∈ feasibleSet (2 + 4 * K / η),
        η / 2 * (1 - ⟪w, Y.toEuclideanLin w⟫) ≤
          penalizedScore η Q (projector w) - penalizedScore η Q Y) ∧
      (∀ Y ∈ feasibleSet (2 + 4 * K / η),
        penalizedScore η Q Y = penalizedScore η Q (projector w) → Y = projector w) := by
  have hn0 : 0 < n := by omega
  have hv : ‖v‖ = 1 := flat_vector_unit hn0 v hflat
  obtain ⟨X, hX, hopt⟩ := exists_uncapped_optimizer hn0 η Q
  let M := gradient η Q X
  have hM : M.IsHermitian := gradient_isHermitian η Q X hQ
  have hdom : (Q - M).PosSemidef := gradient_below_certificate η hη.le Q X hX.1
  have hgrad : η / 2 ≤ ⟪v, M.toEuclideanLin v⟫ := by
    rw [euclidean_quadratic_eq_dot] at hplanted ⊢
    exact gradient_planted_lower hn0 η Q X hX.2 (fun i => v i) hflat hplanted
  obtain ⟨j, hj, hother⟩ := single_positive_of_psd_domination Q M hQ hM
    (by simpa using hn) hsecond hdom v (lt_of_lt_of_le (by linarith) hgrad)
  let w := hM.eigenvectorBasis j
  let μ := hM.eigenvalues j
  have hw : ‖w‖ = 1 := hM.eigenvectorBasis.orthonormal.1 j
  have hXeq : X = projector w := one_positive_linear_optimizer M hM j hj hother X hX
    (optimizer_maximizes_gradient η hη.le Q X hX hopt)
  have hunit : ∑ i, w i ^ 2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, hw, one_pow]
  have heig : gradient η Q (projector w) *ᵥ (fun i => w i) = μ • (fun i => w i) := by
    rw [← hXeq]
    exact hM.mulVec_eigenvectorBasis j
  have hμK := (rankOne_gradient_diagonal_cap hn0 η K μ hη hj Q
    (fun i => w i) hunit hrow heig).1
  have hK : 0 < K := hj.trans_le hμK
  have hfeas : projector w ∈ feasibleSet (2 + 4 * K / η) :=
    rankOne_gradient_feasible hn0 η K μ hη hj Q (fun i => w i) hunit hrow heig
  have hgradUpper : ⟪v, M.toEuclideanLin v⟫ ≤ μ * ⟪w, v⟫ ^ 2 :=
    quadratic_le_single_positive M hM j hother v
  have hμLower : η / 2 ≤ μ := by
    have h1 := mul_le_mul_of_nonneg_left (unit_inner_sq_le_one w v hw hv) hj.le
    linarith
  have hcorr : η / (2 * K) ≤ ⟪w, v⟫ ^ 2 := by
    apply (div_le_iff₀ (show 0 < 2 * K by positivity)).mpr
    have hk := mul_le_mul_of_nonneg_right hμK (sq_nonneg ⟪w, v⟫)
    nlinarith
  have hpairX : matrixPairing M X = μ := by
    rw [hXeq, pairing_projector]
    exact eigenvector_quadratic M hM j
  have hgap (Y : Matrix (Fin n) (Fin n) ℝ) (hY : Y ∈ feasibleSet (2 + 4 * K / η)) :
      η / 2 * (1 - ⟪w, Y.toEuclideanLin w⟫) ≤
        penalizedScore η Q (projector w) - penalizedScore η Q Y := by
    have hqle : ⟪w, Y.toEuclideanLin w⟫ ≤ 1 := by
      simpa [hY.2.1] using psd_unit_quadratic_le_trace Y hY.1 w hw
    have hpair := pairing_le_single_positive M hM j hother Y hY.1
    have hexp := penalty_expansion η Q X Y
    change penalizedScore η Q Y - penalizedScore η Q X =
      matrixPairing M (Y - X) - (η * n / 4) * ∑ i, (Y i i - X i i) ^ 2 at hexp
    rw [pairing_sub_right, hpairX] at hexp
    have hpen : 0 ≤ (η * n / 4) * ∑ i, (Y i i - X i i) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hμLower (sub_nonneg.mpr hqle)
    rw [← hXeq]
    dsimp [μ, w] at hmul ⊢
    nlinarith
  refine ⟨w, hw, hfeas, ?_, hcorr, hgap, ?_⟩
  · refine ⟨⟨projector w, hfeas, rfl⟩, ?_⟩
    rintro _ ⟨Y, hY, rfl⟩
    simpa [hXeq] using hopt Y ⟨hY.1, hY.2.1⟩
  · intro Y hY heq
    have hg := hgap Y hY
    rw [heq, sub_self] at hg
    have hqle : ⟪w, Y.toEuclideanLin w⟫ ≤ 1 := by
      simpa [hY.2.1] using psd_unit_quadratic_le_trace Y hY.1 w hw
    have hq : ⟪w, Y.toEuclideanLin w⟫ = 1 := by nlinarith
    exact psd_trace_one_saturation Y hY.1 hY.2.1 w hw hq

end KS1694SDP
