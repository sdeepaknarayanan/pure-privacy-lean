import Solutions.KSRIPOperator
import Solutions.KSWeakRecovery

set_option autoImplicit false

/-!
The actual sketch adjoint -> spectral decoder -> independent output law chain.
RIP is a property of the actual map, and the decoded operator error is derived
from it, the sketch residual, and the supplied SDP near-rank-one estimate.
The random RIP event and the SDP near-optimality argument remain upstream.
-/

open scoped RealInnerProductSpace

namespace KS1694RIP

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

theorem decoded_rankOne_error {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] F)
    (δ r τ : ℝ) (hδ : 0 ≤ δ) (hr : 0 ≤ r) (hRIP : RankTwoRIP A.toLinearMap δ)
    (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.PosSemidef) (htrace : X.trace = 1)
    (z : F) (hres : ‖z - A (flat X)‖ ≤ r) (w : EuclideanSpace ℝ (Fin n))
    (hnear : ‖X.toEuclideanLin.toContinuousLinearMap - InnerProductSpace.rankOne ℝ w w‖ ≤ τ) :
    ‖(symmetricAdjoint A z).toEuclideanLin.toContinuousLinearMap -
      InnerProductSpace.rankOne ℝ w w‖ ≤ δ + Real.sqrt (1 + δ) * r + τ := by
  have he := decoded_psd_error A δ r hδ hr hRIP X hX htrace z hres
  have hlin : (symmetricAdjoint A z - X).toEuclideanLin.toContinuousLinearMap =
      (symmetricAdjoint A z).toEuclideanLin.toContinuousLinearMap -
      X.toEuclideanLin.toContinuousLinearMap := by
    ext u
    simp
  rw [hlin] at he
  calc
    _ = ‖((symmetricAdjoint A z).toEuclideanLin.toContinuousLinearMap -
        X.toEuclideanLin.toContinuousLinearMap) +
        (X.toEuclideanLin.toContinuousLinearMap - InnerProductSpace.rankOne ℝ w w)‖ := by
      congr 1
      abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add he hnear)

/-- The source's `rho²/128` overlap and exact rounding failure probability,
now for the actual adjoint of a map satisfying rank-two RIP. -/
theorem sketch_rounding_weak_recovery {n : ℕ} (hn : 0 < n)
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] F)
    (δ r τ ρ : ℝ) (hδ : 0 ≤ δ) (hr : 0 ≤ r) (hρ : 0 < ρ)
    (hRIP : RankTwoRIP A.toLinearMap δ)
    (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.PosSemidef) (htrace : X.trace = 1)
    (z : F) (hres : ‖z - A (flat X)‖ ≤ r)
    (u w : EuclideanSpace ℝ (Fin n)) (labels : Fin n → ℝ) (μ : ℝ)
    (hlabels : ∀ i, labels i = 1 ∨ labels i = -1) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (heig : (symmetricAdjoint A z).toEuclideanLin u = μ • u)
    (hmax : ∀ i, (symmetricAdjoint_hermitian A z).eigenvalues i ≤ μ)
    (hnear : ‖X.toEuclideanLin.toContinuousLinearMap - InnerProductSpace.rankOne ℝ w w‖ ≤ τ)
    (hbudget : δ + Real.sqrt (1 + δ) * r + τ ≤ ρ ^ 2 / 1024)
    (hsignal : ρ / 3 < |⟪w, KS1694Rounding.normalizedPlanted labels⟫|) :
    1 - Real.exp (-(n : ℝ) * (ρ / 8) ^ 4 / 8) ≤
      (KS1694Rounding.sourceLaw (ρ / 8) u).real
        {ω | ρ ^ 2 / 128 ≤ |KS1694Rounding.overlap labels ω|} := by
  exact KS1694Recovery.decoded_rounding_weak_recovery hn (symmetricAdjoint A z)
    (symmetricAdjoint_hermitian A z) u w labels μ ρ hρ hlabels hu hw heig hmax
    ((decoded_rankOne_error A δ r τ hδ hr hRIP X hX htrace z hres w hnear).trans hbudget)
    hsignal

end KS1694RIP
