module

public import ListDecoding.CertificateScore

/-!
# The local certificate is invariant under reindexing its variables
-/

@[expose] public section

open MvPolynomial SoS

namespace ListDecoding

theorem coeffNorm_rename_eq {σ τ : Type*} (e : σ → τ) (he : Function.Injective e)
    (p : MvPolynomial σ ℝ) : coeffNorm (rename e p) = coeffNorm p := by
  classical
  unfold coeffNorm
  rw [support_rename_of_injective he, Finset.sum_image (Finsupp.mapDomain_injective he).injOn]
  simp only [coeff_rename_mapDomain e he]

/-- Exact localizer agreement under the finite selection/auxiliary relabeling. -/
theorem LocalCertificate.relabel {σ τ : Type*} (e : σ ≃ τ)
    (L : MvPolynomial τ ℝ →ₗ[ℝ] ℝ) {D : ℕ} {g : MvPolynomial σ ℝ} {s : ℝ}
    (h : LocalCertificate L D (rename e g) s) :
    LocalCertificate (L.comp (rename e).toLinearMap) D g s := by
  intro p hp
  have hdeg : (rename e g).totalDegree + 2 * (rename e p).totalDegree ≤ D := by
    have hg := totalDegree_rename_le e g
    have hq := totalDegree_rename_le e p
    omega
  have hx := h (rename e p) hdeg
  rw [coeffNorm_rename_eq e e.injective] at hx
  change _ ≤ L (rename e (g * p ^ 2))
  rw [map_mul, map_pow]
  exact hx

end ListDecoding
