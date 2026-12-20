module

public import ListDecoding.CertificateVariables
public import ListDecoding.CertificateAuxiliary

/-!
# Tail variables of the raw certificate
-/

@[expose] public section

open MvPolynomial SoS.Solver

namespace ListDecoding.RawCertificate

noncomputable def Layout.forgetSelection (a : Layout) :
    MvPolynomial (Fin a.size) ℝ →ₐ[ℝ] MvPolynomial a.Auxiliary ℝ :=
  aeval (fun i => if hi : a.records ≤ i.val then
    X ⟨i.val - a.records, Nat.sub_lt_sub_right hi i.isLt⟩ else 0)

theorem Layout.rename_forgetSelection (a : Layout) {g : RawPoly}
    (hg : AvoidPrefix a.records g) :
    rename (fun j : a.Auxiliary => a.selectionEquiv (Sum.inr j))
      (a.forgetSelection (g.toPoly a.size)) = g.toPoly a.size := by
  let e : a.Auxiliary → Fin a.size := fun j => a.selectionEquiv (Sum.inr j)
  have hc : (rename e).comp a.forgetSelection = aeval
      (fun i : Fin a.size => if i.val < a.records then (0 : MvPolynomial (Fin a.size) ℝ) else X i) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, Layout.forgetSelection, aeval_X]
    by_cases hi : i.val < a.records
    · rw [dite_eq_right (not_le_of_gt hi), map_zero, ite_eq_left hi]
    · have hle : a.records ≤ i.val := le_of_not_gt hi
      rw [dite_eq_left hle, ite_eq_right hi, rename_X]
      congr 1
      apply Fin.ext
      change (a.selectionEquiv (Sum.inr ⟨i.val - a.records, _⟩)).val = i.val
      rw [a.selectionEquiv_auxiliary]
      exact Nat.add_sub_of_le hle
  change ((rename e).comp a.forgetSelection) (g.toPoly a.size) = _
  rw [hc]
  exact hg.toPoly_aeval

theorem Layout.rename_auxiliary (a : Layout) {g : RawPoly}
    (hg : AvoidPrefix a.records g) :
    rename a.selectionEquiv
      (rename Sum.inr (a.forgetSelection (g.toPoly a.size))) = g.toPoly a.size := by
  rw [rename_rename]
  exact a.rename_forgetSelection hg

end ListDecoding.RawCertificate
