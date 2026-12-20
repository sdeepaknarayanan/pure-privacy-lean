import Solutions.SBMPartialSDPChart

/-! Entry formulas for the rational affine matrices in the high-accuracy SDP. -/

namespace PurePrivacy1694.SBMPartial.A18

open Matrix KSMain
open scoped Matrix BigOperators

def edgeEntry (e : ℕ × ℕ) (i j : ℕ) : ℚ :=
  if (i = e.1 ∧ j = e.2) ∨ (i = e.2 ∧ j = e.1) then 1 else 0

def schurEntry (p : ℕ) (t : ℚ) (v : ℕ → ℚ) (i j : ℕ) : ℚ :=
  if i = 0 then (if j = 0 then (p : ℚ) * t else v (j - 1))
  else if j = 0 then v (i - 1) else if i = j then t else 0

private theorem schurIndex_zero (p : ℕ) :
    ((Equiv.sumCongr finOneEquiv.symm (Equiv.refl (Fin p))).trans
      ((finSumFinEquiv : Fin 1 ⊕ Fin p ≃ Fin (1 + p)))).symm 0 = Sum.inl () := by
  apply ((Equiv.sumCongr finOneEquiv.symm (Equiv.refl (Fin p))).trans
    (finSumFinEquiv : Fin 1 ⊕ Fin p ≃ Fin (1 + p))).injective
  simp only [Equiv.apply_symm_apply, Equiv.trans_apply, Equiv.sumCongr_apply,
    Sum.map_inl, finSumFinEquiv_apply_left]
  apply Fin.ext
  change 0 = (finOneEquiv.symm ()).val
  have h := (finOneEquiv.symm ()).isLt
  omega

private theorem schurIndex_positive {p : ℕ} (i : Fin p) :
    ((Equiv.sumCongr finOneEquiv.symm (Equiv.refl (Fin p))).trans
      ((finSumFinEquiv : Fin 1 ⊕ Fin p ≃ Fin (1 + p)))).symm (Fin.natAdd 1 i) = Sum.inr i := by
  apply ((Equiv.sumCongr finOneEquiv.symm (Equiv.refl (Fin p))).trans
    (finSumFinEquiv : Fin 1 ⊕ Fin p ≃ Fin (1 + p))).injective
  simp

theorem normalizedSchurFin_entry {p : ℕ} (t : ℚ) (v : Fin p → ℚ) (vv : ℕ → ℚ)
    (h : ∀ i : Fin p, vv i.val = v i) (i j : Fin (1 + p)) :
    normalizedSchurFin t v i j = schurEntry p t vv i.val j.val := by
  let idx : Unit ⊕ Fin p ≃ Fin (1 + p) :=
    (Equiv.sumCongr finOneEquiv.symm (Equiv.refl (Fin p))).trans finSumFinEquiv
  change normalizedSchur t v (idx.symm i) (idx.symm j) = _
  have hi (k : Fin (1 + p)) : k = 0 ∨ ∃ l : Fin p, k = Fin.natAdd 1 l := by
    by_cases hk : k.val = 0
    · exact Or.inl (Fin.ext hk)
    · refine Or.inr ⟨⟨k.val - 1, by omega⟩, Fin.ext ?_⟩
      simp only [Fin.val_natAdd]
      omega
  have hz : idx.symm 0 = Sum.inl () := schurIndex_zero p
  have hs (l : Fin p) : idx.symm (Fin.natAdd 1 l) = Sum.inr l := schurIndex_positive l
  rcases hi i with rfl | ⟨i, rfl⟩ <;> rcases hi j with rfl | ⟨j, rfl⟩ <;> simp only [hz, hs]
  · simp [normalizedSchur, Matrix.fromBlocks, schurEntry]
  · simp [normalizedSchur, Matrix.fromBlocks, schurEntry, h, Fin.val_natAdd]
  · simp [normalizedSchur, Matrix.fromBlocks, schurEntry, h, Fin.val_natAdd]
  · simp [normalizedSchur, Matrix.fromBlocks, schurEntry, Matrix.diagonal_apply,
      Fin.val_natAdd, Fin.ext_iff]

private theorem psdPencil_single {D m : ℕ} (B : Matrix (Fin m) (Fin m) ℚ)
    (L : Fin D → Matrix (Fin m) (Fin m) ℚ) (k : Fin D) :
    psdPencil B L (Pi.single k 1) = B + L k := by
  simp only [psdPencil, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

private theorem corrCoeff_at {N n : ℕ} (index : Fin N ≃ Edge n) (k : Fin (N + 1)) :
    corrCoefficients (R := ℚ) index k = corrMatrix index (Pi.single k 1) - 1 := by
  rw [← corrPencil_eq, psdPencil_single]
  abel

theorem corrCoefficients_edge_entry {N n : ℕ} (index : Fin N ≃ Edge n)
    (k : Fin N) (i j : Fin n) :
    corrCoefficients index k.castSucc i j =
      edgeEntry ((index k).val.1.val, (index k).val.2.val) i.val j.val := by
  let a := (index k).val.1
  let b := (index k).val.2
  have hab : a < b := (index k).property
  rw [corrCoeff_at, Matrix.sub_apply]
  change corrMatrix index (Pi.single k.castSucc 1) i j - (1 : Matrix (Fin n) (Fin n) ℚ) i j =
    edgeEntry (a.val, b.val) i.val j.val
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [corrMatrix_off index _ hij, Matrix.one_apply, if_neg hij.ne, sub_zero, Pi.single_apply]
    have he : (index.symm ⟨(i,j),hij⟩).castSucc = k.castSucc ↔ i = a ∧ j = b := by
      rw [Fin.castSucc_inj, index.symm_apply_eq, Subtype.ext_iff, Prod.mk.injEq]
    have hrev : ¬ (i = b ∧ j = a) := by rintro ⟨rfl,rfl⟩; exact (not_lt_of_ge hab.le) hij
    simp [edgeEntry, he, ← Fin.ext_iff, hrev]
  · rw [corrMatrix_diag, Matrix.one_apply_eq, sub_self]
    have hdiag : ¬ (i = a ∧ i = b ∨ i = b ∧ i = a) := by
      rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact hab.ne h
      · exact hab.ne h.symm
    simp [edgeEntry, ← Fin.ext_iff, hdiag]
  · have hs := (corrMatrix_isSymm index (Pi.single k.castSucc (1 : ℚ))).apply j i
    rw [hs, corrMatrix_off index _ hji, Matrix.one_apply, if_neg hji.ne.symm, sub_zero,
      Pi.single_apply]
    have he : (index.symm ⟨(j,i),hji⟩).castSucc = k.castSucc ↔ j = a ∧ i = b := by
      rw [Fin.castSucc_inj, index.symm_apply_eq, Subtype.ext_iff, Prod.mk.injEq]
    have hrev : ¬ (i = a ∧ j = b) := by rintro ⟨rfl,rfl⟩; exact (not_lt_of_ge hab.le) hji
    simp [edgeEntry, he, ← Fin.ext_iff, hrev, and_comm]

theorem corrCoefficients_height_zero {N n : ℕ} (index : Fin N ≃ Edge n) :
    corrCoefficients (R := ℚ) index (Fin.last N) = 0 := by
  rw [corrCoeff_at]
  apply sub_eq_zero.mpr
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [corrMatrix_off index _ h, h.ne, Fin.castSucc_ne_last]
  · simp [corrMatrix_diag]
  · rw [(corrMatrix_isSymm index (Pi.single (Fin.last N) (1 : ℚ))).apply j i]
    simp [corrMatrix_off index _ h, h.ne.symm, Fin.castSucc_ne_last]

private theorem sketch_identity {p n : ℕ} (T : Fin p → Fin n → Fin n → ℚ) (l : Fin p) :
    sketch T 1 l = ∑ i, T l i i := by
  simp [sketch, Matrix.one_apply, mul_ite]

theorem coneConstant_eq {p n : ℕ} (T : Fin p → Fin n → Fin n → ℚ)
    (w : Fin p → ℚ) (shift : ℚ) :
    coneConstant T w shift = normalizedSchurFin shift (fun l => (∑ i, T l i i) - w l) := by
  change normalizedSchurFin shift (sketch T 1 - w) = _
  congr 1
  funext l
  rw [Pi.sub_apply, sketch_identity]

private theorem sketch_edge {N n p : ℕ} (index : Fin N ≃ Edge n)
    (T : Fin p → Fin n → Fin n → ℚ) (k : Fin N) (l : Fin p) :
    sketch T (corrCoefficients index k.castSucc) l =
      T l (index k).val.1 (index k).val.2 + T l (index k).val.2 (index k).val.1 := by
  let a := (index k).val.1
  let b := (index k).val.2
  have hab : a ≠ b := (index k).property.ne
  change ∑ i, ∑ j, T l i j * corrCoefficients index k.castSucc i j = T l a b + T l b a
  simp only [corrCoefficients_edge_entry, edgeEntry]
  have hrow (i : Fin n) :
      (∑ j, T l i j * (if (i.val = a.val ∧ j.val = b.val) ∨
        (i.val = b.val ∧ j.val = a.val) then (1 : ℚ) else 0)) =
        (if i = a then T l a b else 0) + (if i = b then T l b a else 0) := by
    by_cases ha : i = a
    · subst i
      simp [← Fin.ext_iff, hab, mul_ite]
    · by_cases hb : i = b
      · subst i
        simp [← Fin.ext_iff, hab.symm, mul_ite]
      · simp [← Fin.ext_iff, ha, hb]
  change ∑ i, ∑ j, T l i j * (if (i.val = a.val ∧ j.val = b.val) ∨
    (i.val = b.val ∧ j.val = a.val) then (1 : ℚ) else 0) = _
  simp only [hrow, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem coneCoefficients_edge_eq {N n p : ℕ} (index : Fin N ≃ Edge n)
    (T : Fin p → Fin n → Fin n → ℚ) (k : Fin N) :
    coneCoefficients index T k.castSucc = normalizedSchurFin 0
      (fun l => T l (index k).val.1 (index k).val.2 + T l (index k).val.2 (index k).val.1) := by
  change normalizedSchurFin ((Pi.single k.castSucc (1 : ℚ) : Fin (N + 1) → ℚ) (Fin.last N))
    (sketch T (corrCoefficients index k.castSucc)) = _
  rw [Pi.single_apply, if_neg (Fin.castSucc_ne_last k).symm]
  exact congrArg (normalizedSchurFin 0) (funext (sketch_edge index T k))

theorem coneCoefficients_height_eq {N n p : ℕ} (index : Fin N ≃ Edge n)
    (T : Fin p → Fin n → Fin n → ℚ) :
    coneCoefficients index T (Fin.last N) = normalizedSchurFin 1 (0 : Fin p → ℚ) := by
  change normalizedSchurFin ((Pi.single (Fin.last N) (1 : ℚ) : Fin (N + 1) → ℚ) (Fin.last N))
    (sketch T (corrCoefficients index (Fin.last N))) = _
  rw [Pi.single_eq_same, corrCoefficients_height_zero, map_zero]

end PurePrivacy1694.SBMPartial.A18
