module

public import ListDecoding.RawAuxSelection
public import ListDecoding.CertificateRelabel
public import ListDecoding.CertificateTestSound

/-!
# The certificate score system defined by the rational program
-/

@[expose] public section

open SoS SoS.Solver MvPolynomial Matrix Finset

namespace ListDecoding

noncomputable def certificateMomentIndex (p : CertificateProgramParams) (r : Fin p.moments) :
    (Fin p.layout.records ⊕ p.layout.Auxiliary) →₀ ℕ :=
  Finsupp.mapDomain p.layout.selectionEquiv.symm (momentIndex p.layout.size p.degree r)

theorem certificateMomentIndex_injective (p : CertificateProgramParams) :
    Function.Injective (certificateMomentIndex p) :=
  (Finsupp.mapDomain_injective p.layout.selectionEquiv.symm.injective).comp
    (momentIndex_injective p.layout.size p.degree)

theorem certificateMomentIndex_nonzero (p : CertificateProgramParams) (r : Fin p.moments) :
    certificateMomentIndex p r ≠ 0 := by
  intro h
  apply momentIndex_nonzero r
  apply Finsupp.mapDomain_injective p.layout.selectionEquiv.symm.injective
  simpa [certificateMomentIndex] using h

noncomputable def rawCertificateSystem {q : ℕ} (p : CertificateProgramParams)
    (Z : Fin q → ℕ → ℕ → ℚ) :
    CertificateSystem p.layout.records p.layout.dimension q p.layout.Auxiliary where
  degree := p.degree
  inliers := p.inliers
  R := p.R
  η := p.eta
  ν := p.nu
  momentRadius := p.momentRadius
  momentIndices := insert 0 (Finset.univ.image (certificateMomentIndex p))
  Y := p.layout.latentAux
  ineq := [RawCertificate.meanRadius p.layout p.R, RawCertificate.gramRadius p.layout].map
    (fun g => p.layout.forgetSelection (g.toPoly p.layout.size))
  eqs := (RawCertificate.momentEquations p.layout p.inliers p.momentUpper p.momentGramScale ++
      RawCertificate.covarianceEquations p.layout p.inliers p.covarianceUpper).map
    (fun g => p.layout.forgetSelection (g.toPoly p.layout.size))
  sketchCoordinates i := p.layout.forgetSelection ((rawSketch p.layout Z i).toPoly p.layout.size)

noncomputable def rawCertificateEvaluation (p : CertificateProgramParams) (y : Fin p.moments → ℝ) :
    SelectionPoly p.layout.records p.layout.Auxiliary →ₗ[ℝ] ℝ :=
  (normalizedMomentMap p.layout.size p.degree y).comp (rename p.layout.selectionEquiv).toLinearMap

theorem rawCertificateEvaluation_one (p : CertificateProgramParams) (y : Fin p.moments → ℝ) :
    rawCertificateEvaluation p y 1 = 1 := by
  simp only [rawCertificateEvaluation, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one]
  exact normalizedMomentMap_one p.layout.size p.degree y

theorem rawCertificateEvaluation_moment (p : CertificateProgramParams) (y : Fin p.moments → ℝ)
    (r : Fin p.moments) :
    rawCertificateEvaluation p y (monomial (certificateMomentIndex p r) 1) = y r := by
  have hm : Finsupp.mapDomain p.layout.selectionEquiv (certificateMomentIndex p r) =
      momentIndex p.layout.size p.degree r := by
    simp only [certificateMomentIndex, ← Finsupp.mapDomain_comp, Equiv.self_comp_symm,
      Finsupp.mapDomain_id]
  simp only [rawCertificateEvaluation, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    rename_monomial, hm]
  exact normalizedMomentMap_moment p.layout.size p.degree y r

theorem rawCertificateEvaluation_momentBound {q : ℕ} (p : CertificateProgramParams)
    (Z : Fin q → ℕ → ℕ → ℚ) (y : Fin p.moments → ℝ) :
    (∑ i ∈ (rawCertificateSystem p Z).momentIndices,
      rawCertificateEvaluation p y (monomial i 1) ^ 2) = 1 + ∑ r, y r ^ 2 := by
  classical
  change (∑ i ∈ insert 0 (Finset.univ.image (certificateMomentIndex p)), _) = _
  rw [Finset.sum_insert (by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact certificateMomentIndex_nonzero p)]
  rw [Finset.sum_image (certificateMomentIndex_injective p).injOn]
  rw [monomial_zero', map_one, rawCertificateEvaluation_one, one_pow]
  simp only [rawCertificateEvaluation_moment]

theorem rawCertificateEvaluation_sketch {q : ℕ} (p : CertificateProgramParams)
    (Z : Fin q → ℕ → ℕ → ℚ) (y : Fin p.moments → ℝ) (i : Fin q) :
    (rawCertificateSystem p Z).sketch (rawCertificateEvaluation p y) i =
      normalizedMomentMap p.layout.size p.degree y ((rawSketch p.layout Z i).toPoly p.layout.size) := by
  change normalizedMomentMap p.layout.size p.degree y (rename p.layout.selectionEquiv
    (rename Sum.inr (p.layout.forgetSelection ((rawSketch p.layout Z i).toPoly p.layout.size)))) = _
  rw [p.layout.rename_auxiliary (RawCertificate.avoidPrefix_rawSketch p.layout Z i)]

end ListDecoding
