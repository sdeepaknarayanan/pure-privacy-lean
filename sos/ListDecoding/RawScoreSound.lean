module

public import ListDecoding.RawScoreLocal
public import ListDecoding.CertificateReadout

/-!
# Soundness of computed certificate thresholds for the private score
-/

@[expose] public section

open SoS SoS.Solver MvPolynomial Matrix Finset

namespace ListDecoding

set_option maxHeartbeats 1200000 in
theorem CertificateFeasibleAt.scoreCertificate {q : ℕ} {p : CertificateProgramParams}
    {X : ℕ → ℕ → ℚ} {Z : Fin q → ℕ → ℕ → ℚ} {k T : ℚ} {θ : QPoint q}
    {y : Fin p.moments → ℝ} (h : CertificateFeasibleAt p X Z k T (some θ) y)
    (hM : 0 < p.momentRadius + p.nu * T) (hS : 0 < 1 + p.nu * T)
    (hR : 0 < 2 * p.R ^ 2 - p.eta / 4 + p.nu * T) (hθ : 0 < p.eta + p.nu * T) :
    ScoreCertificate (rawCertificateSystem p Z) (fun i j => X i j) k T (ofRat θ)
      (rawCertificateEvaluation p y) := by
  have hcard := h.cardinalRows
  have hrows := h.auxiliaryRows
  have hsk : (rawCertificateSystem p Z).sketch (rawCertificateEvaluation p y) =
      certificateSketch p Z y := by
    ext i
    exact rawCertificateEvaluation_sketch p Z y i
  have hcast : ((p.nu * T : ℚ) : ℝ) = (p.nu : ℝ) * (T : ℝ) := by norm_cast
  have hcardcast : (((1 + p.inliers - k) * (p.nu * T) : ℚ) : ℝ) =
      (1 + (p.inliers : ℝ) - (k : ℝ)) * ((p.nu : ℝ) * (T : ℝ)) := by norm_cast
  refine ⟨rawCertificateEvaluation_one p y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rawCertificateEvaluation_momentBound]
    change 1 + ∑ r, y r ^ 2 ≤ ((p.momentRadius : ℝ) + (p.nu : ℝ) * (T : ℝ)) ^ 2
    exact_mod_cast h.moment_norm hM
  · rw [show (rawCertificateSystem p Z).ν * (T : ℝ) = ((p.nu * T : ℚ) : ℝ) from hcast.symm]
    exact h.positiveRow
  · intro i
    rw [show (rawCertificateSystem p Z).ν * (T : ℝ) = ((p.nu * T : ℚ) : ℝ) from hcast.symm]
    exact (h.weightRows i).1
  · intro i
    rw [show (rawCertificateSystem p Z).ν * (T : ℝ) = ((p.nu * T : ℚ) : ℝ) from hcast.symm]
    exact (h.weightRows i).2
  · intro i
    rw [show (rawCertificateSystem p Z).ν * (T : ℝ) = ((p.nu * T : ℚ) : ℝ) from hcast.symm]
    exact h.booleanRow i
  · intro i j
    rw [show (rawCertificateSystem p Z).ν * (T : ℝ) = ((p.nu * T : ℚ) : ℝ) from hcast.symm]
    exact h.agreementRow i j
  · intro f hf
    rw [show (rawCertificateSystem p Z).ν * (T : ℝ) = ((p.nu * T : ℚ) : ℝ) from hcast.symm]
    exact hrows.1 f hf
  · intro f hf
    rw [show (rawCertificateSystem p Z).ν * (T : ℝ) = ((p.nu * T : ℚ) : ℝ) from hcast.symm]
    exact hrows.2 f hf
  · change LocalCertificate _ _ _ ((1 + (p.inliers : ℝ) - (k : ℝ)) * ((p.nu : ℝ) * (T : ℝ)))
    rw [← hcardcast]
    exact hcard.1
  · change LocalCertificate _ _ _ ((1 + (p.inliers : ℝ) - (k : ℝ)) * ((p.nu : ℝ) * (T : ℝ)))
    rw [← hcardcast]
    exact hcard.2
  · have hspread := h.spread_bound hS
    push_cast at hspread
    refine le_trans (le_of_eq ?_) hspread
    apply Finset.sum_congr rfl
    intro i _
    have he := RawCertificate.toPoly_indeterminate
      (n := p.layout.size) ⟨i.val, p.layout.weight_lt_size i.isLt⟩
    simp only [rawCertificateEvaluation, LinearMap.comp_apply, AlgHom.toLinearMap_apply, rename_X,
      p.layout.selectionEquiv_weight, he]
  · rw [hsk]
    change ‖certificateSketch p Z y - ofRat θ‖ ≤ (p.eta : ℝ) + (p.nu : ℝ) * (T : ℝ)
    exact_mod_cast h.proximity_bound hθ
  · rw [hsk]
    change ‖certificateSketch p Z y‖ ≤ 2 * (p.R : ℝ) ^ 2 - (p.eta : ℝ) / 4 + (p.nu : ℝ) * (T : ℝ)
    exact_mod_cast h.sketch_norm hR

end ListDecoding
