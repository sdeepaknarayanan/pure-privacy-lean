module

public import ListDecoding.DecoderRawMoment
public import ListDecoding.CertificateScore

/-!
# Raw indices of the selection certificate

The raw program puts the selection variables first and all latent data, mean,
and Gram variables in the tail. The renaming preserves the selection,
cardinality, and data-agreement rows used in the privacy proof.
-/

@[expose] public section

open SoS.Solver MvPolynomial

namespace ListDecoding.RawCertificate

theorem Layout.records_le_size (a : Layout) : a.records ≤ a.size := by
  unfold Layout.size Layout.covarianceStart Layout.gramStart Layout.mean
  omega

abbrev Layout.Auxiliary (a : Layout) := Fin (a.size - a.records)

def Layout.selectionEquiv (a : Layout) : Fin a.records ⊕ a.Auxiliary ≃ Fin a.size :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le a.records_le_size))

theorem Layout.selectionEquiv_weight (a : Layout) (i : Fin a.records) :
    a.selectionEquiv (Sum.inl i) = ⟨i.val, a.weight_lt_size i.isLt⟩ := by
  apply Fin.ext
  rfl

theorem Layout.selectionEquiv_auxiliary (a : Layout) (j : a.Auxiliary) :
    (a.selectionEquiv (Sum.inr j)).val = a.records + j.val := by
  rfl

theorem Layout.latent_lt_size (a : Layout) (i : Fin a.records) (j : Fin a.dimension) :
    a.y i j < a.size := by
  have hi := Nat.mul_le_mul_right a.dimension (show i.val + 1 ≤ a.records by omega)
  rw [Nat.succ_mul] at hi
  unfold Layout.y Layout.size Layout.covarianceStart Layout.gramStart Layout.mean
  omega

def Layout.latentAux (a : Layout) (i : Fin a.records) (j : Fin a.dimension) : a.Auxiliary :=
  ⟨a.y i j - a.records, Nat.sub_lt_sub_right
    (show a.records ≤ a.y i j by unfold Layout.y; omega) (a.latent_lt_size i j)⟩

def Layout.meanAux (a : Layout) (j : Fin a.dimension) : a.Auxiliary :=
  ⟨a.mean j - a.records, Nat.sub_lt_sub_right
    (show a.records ≤ a.mean j by unfold Layout.mean; omega) (a.mean_lt_size j.isLt)⟩

theorem Layout.selectionEquiv_latent (a : Layout) (i : Fin a.records) (j : Fin a.dimension) :
    a.selectionEquiv (Sum.inr (a.latentAux i j)) = ⟨a.y i j, a.latent_lt_size i j⟩ := by
  apply Fin.ext
  rw [a.selectionEquiv_auxiliary]
  change a.records + (a.y i j - a.records) = a.y i j
  exact Nat.add_sub_of_le (by unfold Layout.y; omega)

theorem Layout.selectionEquiv_mean (a : Layout) (j : Fin a.dimension) :
    a.selectionEquiv (Sum.inr (a.meanAux j)) = ⟨a.mean j, a.mean_lt_size j.isLt⟩ := by
  apply Fin.ext
  rw [a.selectionEquiv_auxiliary]
  change a.records + (a.mean j - a.records) = a.mean j
  exact Nat.add_sub_of_le (by unfold Layout.mean; omega)

theorem weightSum_toPoly (a : Layout) :
    (weightSum a).toPoly a.size = rename a.selectionEquiv (selectionSum a.records a.Auxiliary) := by
  unfold weightSum selectionSum
  have hr : List.range a.records = List.ofFn (fun i : Fin a.records => i.val) := by
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      rw [List.getElem_range, List.getElem_ofFn]
  rw [map_sum, MaxCut.toPoly_flatMap, hr]
  simp only [List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  rw [rename_X, a.selectionEquiv_weight]
  exact toPoly_indeterminate ⟨i.val, a.weight_lt_size i.isLt⟩

theorem agreement_toPoly (a : Layout) (data : ℕ → ℕ → ℚ)
    (i : Fin a.records) (j : Fin a.dimension) :
    (RawCertificate.mul a.size (indeterminate a.size i) (RawCertificate.sub
      (constant a.size (data i j)) (indeterminate a.size (a.y i j)))).toPoly a.size =
      rename a.selectionEquiv (agreementRow a.latentAux (fun i j => data i j) i j) := by
  have hwi := toPoly_indeterminate (n := a.size) ⟨i.val, a.weight_lt_size i.isLt⟩
  have hy := toPoly_indeterminate (n := a.size) ⟨a.y i j, a.latent_lt_size i j⟩
  rw [toPoly_mul, toPoly_sub, toPoly_constant, hwi, hy, agreementRow, map_mul, map_sub,
    rename_C, rename_X, rename_X, a.selectionEquiv_weight, a.selectionEquiv_latent]

end ListDecoding.RawCertificate
