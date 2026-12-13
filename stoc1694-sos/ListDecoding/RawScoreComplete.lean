module

public import ListDecoding.RawScoreLocal
public import ListDecoding.LocalCertificateExact

/-!
# Reading semantic score certificates in the finite moment basis
-/

@[expose] public section

open SoS SoS.Solver MvPolynomial Matrix Finset

namespace ListDecoding

noncomputable def readCertificateMoments (p : CertificateProgramParams)
    (L : SelectionPoly p.layout.records p.layout.Auxiliary →ₗ[ℝ] ℝ) (r : Fin p.moments) : ℝ :=
  L (monomial (certificateMomentIndex p r) 1)

theorem readCertificateMoments_eq (p : CertificateProgramParams)
    (L : SelectionPoly p.layout.records p.layout.Auxiliary →ₗ[ℝ] ℝ)
    (hL : L 1 = 1) (g : MvPolynomial (Fin p.layout.size) ℝ) (hg : g.totalDegree ≤ p.degree) :
    normalizedMomentMap p.layout.size p.degree (readCertificateMoments p L) g =
      L (rename p.layout.selectionEquiv.symm g) := by
  let e := p.layout.selectionEquiv.symm
  let L' : MvPolynomial (Fin p.layout.size) ℝ →ₗ[ℝ] ℝ := L.comp (rename e).toLinearMap
  have h1 : L' 1 = 1 := by simp [L', hL]
  have hread (r : Fin p.moments) :
      L' (monomial (momentIndex p.layout.size p.degree r) 1) = readCertificateMoments p L r := by
    simp only [L', LinearMap.comp_apply, AlgHom.toLinearMap_apply, rename_monomial,
      readCertificateMoments, certificateMomentIndex, e]
  calc
    _ = normalizedMomentMap p.layout.size p.degree (fun r => L'
        (monomial (momentIndex p.layout.size p.degree r) 1)) g :=
      congrArg (fun y : Fin (momentDimension p.layout.size p.degree) → ℝ =>
        normalizedMomentMap p.layout.size p.degree y g) (funext fun r => (hread r).symm)
    _ = L' g := normalizedMomentMap_read L' h1 g hg
    _ = _ := rfl

theorem readCertificateMoments_norm {q : ℕ} (p : CertificateProgramParams)
    (Z : Fin q → ℕ → ℕ → ℚ) (L : SelectionPoly p.layout.records p.layout.Auxiliary →ₗ[ℝ] ℝ)
    (hL : L 1 = 1) :
    (∑ i ∈ (rawCertificateSystem p Z).momentIndices, L (monomial i 1) ^ 2) =
      1 + ∑ r, readCertificateMoments p L r ^ 2 := by
  classical
  change (∑ i ∈ insert 0 (Finset.univ.image (certificateMomentIndex p)), _) = _
  rw [Finset.sum_insert (by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact certificateMomentIndex_nonzero p)]
  rw [Finset.sum_image (certificateMomentIndex_injective p).injOn]
  simp only [monomial_zero', map_one, hL, one_pow, readCertificateMoments]

theorem readCertificateMoments_local {p : CertificateProgramParams}
    {L : SelectionPoly p.layout.records p.layout.Auxiliary →ₗ[ℝ] ℝ}
    (hL : L 1 = 1) (g : RawPoly) (s : ℚ) (hdegree : (g.toPoly p.layout.size).totalDegree ≤ p.degree)
    {f : SelectionPoly p.layout.records p.layout.Auxiliary}
    (hf : g.toPoly p.layout.size = rename p.layout.selectionEquiv f)
    (h : LocalCertificate L p.degree f (s : ℝ)) :
    (evalAffineBlock (p.localBlock s g).2 (readCertificateMoments p L)).PosSemidef := by
  apply localizingProgram_of_localCertificate _ _ _ hdegree
  intro x hx
  have hd := totalDegree_mul (g.toPoly p.layout.size) (x ^ 2)
  have hd' := totalDegree_pow x 2
  rw [readCertificateMoments_eq p L hL _ (by omega)]
  have hinv : rename p.layout.selectionEquiv.symm (g.toPoly p.layout.size) = f := by
    rw [hf, rename_rename]
    simp
  rw [map_mul, map_pow, hinv]
  have hdeg_f : f.totalDegree ≤ (g.toPoly p.layout.size).totalDegree := by
    rw [← hinv]
    exact totalDegree_rename_le _ _
  have hdeg_x := totalDegree_rename_le p.layout.selectionEquiv.symm x
  have hs := h (rename p.layout.selectionEquiv.symm x) (by omega)
  rwa [coeffNorm_rename_eq _ p.layout.selectionEquiv.symm.injective] at hs

end ListDecoding
