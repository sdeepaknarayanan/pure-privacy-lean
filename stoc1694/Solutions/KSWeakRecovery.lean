import Solutions.KSDecoder
import Solutions.KSRoundingProbability

set_option autoImplicit false

/-!
The complete deterministic-decoder -> independent-label-recovery connection
in Section 8.1, submitted printed p.65. The input operator approximation is
the conclusion of the paper's sketch/RIP analysis, which is not proved here.
This is a recovery theorem for the specified rounding law, not yet the full
random-graph theorem, localized-powering algorithm, or a bit-time theorem.
-/

open scoped RealInnerProductSpace BigOperators
open KS1694Rounding

namespace KS1694Recovery

theorem normalizedPlanted_norm {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ)
    (hz : ∀ i, z i = 1 ∨ z i = -1) : ‖normalizedPlanted z‖ = 1 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hzsq (i : Fin n) : z i ^ 2 = 1 := by rcases hz i with h | h <;> simp [h]
  have hsquare : ‖normalizedPlanted z‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ i, (z i / Real.sqrt n) ^ 2) = 1
    simp only [div_pow, hzsq, Real.sq_sqrt hnR.le, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  nlinarith [norm_nonneg (normalizedPlanted z)]

/-- Under the stated decoded-operator certificate, the actual rounding in (8.9)
has overlap at least `rho²/128` with the exact exponential confidence of p.65. -/
theorem decoded_rounding_weak_recovery {n : ℕ} (hn : 0 < n)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian)
    (u w : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℝ) (μ ρ : ℝ)
    (hρ : 0 < ρ) (hz : ∀ i, z i = 1 ∨ z i = -1)
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (heig : B.toEuclideanLin u = μ • u) (hmax : ∀ i, hB.eigenvalues i ≤ μ)
    (herror : ‖B.toEuclideanLin.toContinuousLinearMap -
      InnerProductSpace.rankOne ℝ w w‖ ≤ ρ ^ 2 / 1024)
    (hsignal : ρ / 3 < |⟪w, normalizedPlanted z⟫|) :
    1 - Real.exp (-(n : ℝ) * (ρ / 8) ^ 4 / 8) ≤
      (sourceLaw (ρ / 8) u).real {ω | ρ ^ 2 / 128 ≤ |overlap z ω|} := by
  have hcorr := KS1694Decoder.ks_decoder_correlation B hB u w
    (normalizedPlanted z) μ ρ hρ hu hw (normalizedPlanted_norm hn z hz)
    heig hmax herror hsignal
  have hprob := lemma8_3_half_signal hn (ρ / 8) u z
    (by positivity) hz hu.le (by linarith)
  have hthreshold : (ρ / 8) ^ 2 / 2 = ρ ^ 2 / 128 := by ring
  simpa only [hthreshold] using hprob

end KS1694Recovery
