module

public import ListDecoding.CertificateSubstitution
public import ListDecoding.Statement

/-!
# The selection and agreement rows of A.52

Selection variables have their own index type. This makes substituting zero in a
selection variable preserve the auxiliary equations and their monomials automatically.
-/

@[expose] public section

open MvPolynomial Finset SoS

namespace ListDecoding

abbrev SelectionPoly (n : ℕ) (ι : Type) := MvPolynomial (Fin n ⊕ ι) ℝ

/-- The sum of selection coordinates. -/
noncomputable def selectionSum (n : ℕ) (ι : Type) : SelectionPoly n ι :=
  ∑ i : Fin n, X (.inl i)

/-- The row requiring an observed point to agree when its indicator is selected. -/
noncomputable def agreementRow {n d : ℕ} {ι : Type} (Y : Fin n → Fin d → ι)
    (data : QData n d) (i : Fin n) (a : Fin d) : SelectionPoly n ι :=
  X (.inl i) * (C (data i a : ℝ) - X (.inr (Y i a)))

theorem zeroAt_selectionSum {n : ℕ} {ι : Type} [DecidableEq ι] (j : Fin n) :
    zeroAt (.inl j) (selectionSum n ι) = selectionSum n ι - X (.inl j) := by
  have hx (i : Fin n) : zeroAt (.inl j) (X (.inl i) : SelectionPoly n ι) =
      X (.inl i) - if i = j then X (.inl j) else 0 := by
    by_cases h : i = j
    · simp [h]
    · simp [h, zeroAt_X_other (by simp [h] : (Sum.inl i : Fin n ⊕ ι) ≠ .inl j)]
  simp [selectionSum, map_sum, hx, Finset.sum_sub_distrib]

theorem zeroAt_auxiliary {n : ℕ} {ι : Type} [DecidableEq ι] (j : Fin n) (f : MvPolynomial ι ℝ) :
    zeroAt (Sum.inl j) ((rename (Sum.inr : ι → Fin n ⊕ ι)) f) = rename Sum.inr f := by
  have he : (zeroAt (Sum.inl j)).comp (rename (Sum.inr : ι → Fin n ⊕ ι)) =
      rename Sum.inr := by
    apply algHom_ext
    intro i
    simp [zeroAt, aeval_X, AlgHom.comp_apply]
  exact AlgHom.congr_fun he f

theorem zeroAt_agreementRow_same {n d : ℕ} {ι : Type} [DecidableEq ι]
    (Y : Fin n → Fin d → ι) (data : QData n d) (j : Fin n) (a : Fin d) :
    zeroAt (.inl j) (agreementRow Y data j a) = 0 := by
  simp [agreementRow]

theorem zeroAt_agreementRow_other {n d : ℕ} {ι : Type} [DecidableEq ι]
    (Y : Fin n → Fin d → ι) (data : QData n d) {i j : Fin n} (h : i ≠ j) (a : Fin d) :
    zeroAt (.inl j) (agreementRow Y data i a) = agreementRow Y data i a := by
  simp [agreementRow, zeroAt, h]

private theorem zeroAt_C {n : ℕ} {ι : Type} [DecidableEq ι] (j : Fin n) (a : ℝ) :
    zeroAt (Sum.inl j : Fin n ⊕ ι) (C a) = C a := by
  exact (zeroAt (Sum.inl j : Fin n ⊕ ι)).commutes a

theorem zeroAt_lowerCardinality {n : ℕ} {ι : Type} [DecidableEq ι] (j : Fin n) (k : ℝ) :
    zeroAt (.inl j) (selectionSum n ι - C (k - 1)) =
      (selectionSum n ι - C k) + (1 - X (.inl j)) := by
  rw [map_sub, zeroAt_selectionSum, zeroAt_C, map_sub, C_1]
  ring

theorem zeroAt_upperCardinality {n : ℕ} {ι : Type} [DecidableEq ι] (j : Fin n) (m : ℝ) :
    zeroAt (.inl j) (C m - selectionSum n ι) =
      (C m - selectionSum n ι) + X (.inl j) := by
  rw [map_sub, zeroAt_selectionSum, zeroAt_C]
  ring

/-- Each certificate of a replacement-stable dataset uses the same agreement rows away
from the edited record. The row of that record can be erased with its indicator. -/
theorem agreement_localCertificate_replacement {n d : ℕ} {ι : Type} [DecidableEq ι]
    (Y : Fin n → Fin d → ι) {X₁ X₂ : QData n d} {j : Fin n}
    (hX : ∀ i ≠ j, X₁ i = X₂ i)
    (L : SelectionPoly n ι →ₗ[ℝ] ℝ) (D : ℕ) {slack : ℝ} (hs : 0 ≤ slack)
    (hL : ∀ i a, LocalCertificate L D (agreementRow Y X₁ i a) slack)
    (i : Fin n) (a : Fin d) :
    LocalCertificate (L.comp (zeroAt (.inl j)).toLinearMap) D (agreementRow Y X₂ i a) slack := by
  by_cases hi : i = j
  · subst i
    exact LocalCertificate.zeroAt_vanishes (zeroAt_agreementRow_same Y X₂ j a) hs
  · have he : agreementRow Y X₁ i a = agreementRow Y X₂ i a := by
      unfold agreementRow
      rw [hX i hi]
    rw [← he]
    exact (hL i a).zeroAt hs (zeroAt_agreementRow_other Y X₁ hi a) le_rfl

/-- Zeroing the edited coordinate contracts the spread statistic. -/
theorem selectionSpread_after_zeroAt {n : ℕ} {ι : Type} [DecidableEq ι]
    (L : SelectionPoly n ι →ₗ[ℝ] ℝ) (j : Fin n) :
    ∑ i : Fin n, L (zeroAt (.inl j) (X (.inl i))) ^ 2 ≤
      ∑ i : Fin n, L (X (.inl i)) ^ 2 := by
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i = j
  · subst i
    simpa only [zeroAt_X_same, map_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      sq_nonneg (L (X (.inl j)))
  · rw [zeroAt_X_other (by simp [hi] : (Sum.inl i : Fin n ⊕ ι) ≠ .inl j)]


private theorem selectionSum_degree_le (n : ℕ) (ι : Type) : (selectionSum n ι).totalDegree ≤ 1 := by
  unfold selectionSum
  apply totalDegree_finsetSum_le
  intro i _
  simp

private theorem selectionSum_coeff {n : ℕ} {ι : Type} (j : Fin n) :
    (selectionSum n ι).coeff (Finsupp.single (.inl j : Fin n ⊕ ι) 1) = 1 := by
  classical
  rw [selectionSum, coeff_sum, Finset.sum_eq_single j]
  · simp [coeff_X]
  · intro i _ h
    have hne : Finsupp.single (.inl i : Fin n ⊕ ι) 1 ≠ Finsupp.single (.inl j) 1 := by
      intro heq
      exact h (Sum.inl_injective (Finsupp.single_left_injective (by decide : (1 : ℕ) ≠ 0) heq))
    simp [coeff_X, hne]
  · simp

private theorem lowerCardDegree {n : ℕ} {ι : Type} (j : Fin n) (k : ℝ) :
    ((selectionSum n ι) - C k).totalDegree = 1 := by
  classical
  apply le_antisymm
  · exact (totalDegree_sub _ _).trans (max_le (selectionSum_degree_le n ι) (by simp))
  · let a : (Fin n ⊕ ι) →₀ ℕ := Finsupp.single (.inl j) 1
    have ha : a ≠ 0 := Finsupp.single_ne_zero.mpr (by decide)
    have hc : (((selectionSum n ι) - C k).coeff a) ≠ 0 := by
      change (selectionSum n ι).coeff a - (C k).coeff a ≠ 0
      rw [coeff_C, ite_eq_right (Ne.symm ha), sub_zero, selectionSum_coeff]
      exact one_ne_zero
    have hdeg := le_totalDegree (mem_support_iff.mpr hc)
    simpa [a] using hdeg

private theorem upperCardDegree {n : ℕ} {ι : Type} (j : Fin n) (k : ℝ) :
    ((C k) - selectionSum n ι).totalDegree = 1 := by
  rw [← neg_sub, totalDegree_neg, lowerCardDegree j k]

/-- The two spread cardinality rows gain one unit of local slack under replacement,
exactly accounting for (c_{k-1} = c_k + 1). -/
theorem cardinality_after_zeroAt {n : ℕ} {ι : Type} [DecidableEq ι] (j : Fin n)
    (L : SelectionPoly n ι →ₗ[ℝ] ℝ) (D : ℕ) (k m oldSlack rowSlack : ℝ)
    (hs : 0 ≤ oldSlack) (hr : 0 ≤ rowSlack)
    (hcountLo : LocalCertificate L D (selectionSum n ι - C k) oldSlack)
    (hcountHi : LocalCertificate L D (C m - selectionSum n ι) oldSlack)
    (hrowLo : LocalCertificate L D (X (.inl j)) rowSlack)
    (hrowHi : LocalCertificate L D (1 - X (.inl j)) rowSlack) :
    let L' := L.comp (zeroAt (.inl j)).toLinearMap
    LocalCertificate L' D (selectionSum n ι - C (k - 1)) (oldSlack + rowSlack) ∧
      LocalCertificate L' D (C m - selectionSum n ι) (oldSlack + rowSlack) := by
  constructor
  · apply hcountLo.zeroAt_add hrowHi hs hr (zeroAt_lowerCardinality j k)
    · rw [lowerCardDegree j k, lowerCardDegree j (k - 1)]
    · rw [lowerCardDegree j (k - 1)]
      exact (totalDegree_sub _ _).trans (by simp)
  · apply hcountHi.zeroAt_add hrowLo hs hr (zeroAt_upperCardinality j m) le_rfl
    rw [upperCardDegree j m]
    simp

end ListDecoding
