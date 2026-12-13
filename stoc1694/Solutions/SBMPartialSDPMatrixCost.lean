import Solutions.SBMPartialSDPChart
import Solutions.KSA27VectorCost

/-! Recover the full rational decoder matrix from its exact off-diagonal chart. -/

namespace PurePrivacy1694.SBMPartial.A18

open KSMain KST81 KST81.A24 KST81.A27 PolyComputable

private abbrev slotCodec := Codec.bool.prod Codec.nat
private abbrev layoutCodec := Codec.list (Codec.list slotCodec)
private abbrev MatrixLayout := List (List (Bool × ℕ))

private def slot {N n : ℕ} (index : Fin N ≃ Edge n) (i j : Fin n) : Bool × ℕ :=
  if h : i < j then (true, (index.symm ⟨(i, j), h⟩).val)
  else if h : j < i then (true, (index.symm ⟨(j, i), h⟩).val)
  else (false, 0)

private def layout {N n : ℕ} (index : Fin N ≃ Edge n) : MatrixLayout :=
  List.ofFn fun i => List.ofFn (slot index i)

/-- Public chart layout followed by the encoded lifted rational coordinates. -/
def matrixInput {N n : ℕ} (index : Fin N ≃ Edge n) (z : Fin (N + 1) → ℚ) : List Bool :=
  (layoutCodec.prod vec).encode (layout index, List.ofFn z)

private def entry (z : List ℚ) (s : Bool × ℕ) : ℚ :=
  if s.1 then getRat z s.2 else 1

private theorem pc_entry :
    PolyComputable (vec.prod slotCodec) ratCodec (fun x => entry x.1 x.2) := by
  have hb : PolyComputable (vec.prod slotCodec) Codec.bool (fun x => x.2.1) := fst.comp snd
  have hq : PolyComputable (vec.prod slotCodec) ratCodec (fun x => getRat x.1 x.2.2) :=
    (pc_getRat.comp (fst.pair (snd.comp snd))).congr (fun _ => rfl)
  exact (cond hb hq (const 1)).congr (fun _ => by simp [entry, Bool.cond_eq_ite])

private def matrixOfLayout (l : MatrixLayout) (z : List ℚ) : List (List ℚ) :=
  l.map (fun row => row.map (entry z))

private theorem pc_matrixOfLayout :
    PolyComputable (layoutCodec.prod vec) grid (fun x => matrixOfLayout x.1 x.2) := by
  have hrow := pc_map (g := entry) pc_entry
  have hgrid := pc_map (g := fun (z : List ℚ) (row : List (Bool × ℕ)) => row.map (entry z)) hrow
  exact (hgrid.comp (snd.pair fst)).congr (fun _ => rfl)

private theorem entry_eq {N n : ℕ} (index : Fin N ≃ Edge n)
    (z : Fin (N + 1) → ℚ) (i j : Fin n) :
    entry (List.ofFn z) (slot index i j) = corrMatrix index z i j := by
  rcases lt_trichotomy i j with h | h | h
  · simp only [entry, slot, dif_pos h, if_true]
    rw [corrMatrix_off index z h]
    exact getRat_ofFn z (index.symm ⟨(i, j), h⟩).castSucc
  · subst j
    simp [entry, slot, corrMatrix_diag]
  · have hs := (corrMatrix_isSymm index z).apply j i
    rw [hs, corrMatrix_off index z h]
    simp only [entry, slot, dif_neg (not_lt_of_ge h.le), dif_pos h, if_true]
    exact getRat_ofFn z (index.symm ⟨(j, i), h⟩).castSucc

private theorem matrixOfLayout_eq {N n : ℕ} (index : Fin N ≃ Edge n) (z : Fin (N + 1) → ℚ) :
    matrixOfLayout (layout index) (List.ofFn z) = List.ofFn (fun i => List.ofFn (corrMatrix index z i)) := by
  simp only [matrixOfLayout, layout, List.map_ofFn, Function.comp_def]
  exact congrArg List.ofFn (funext fun i => congrArg List.ofFn (funext fun j => entry_eq index z i j))

/-- Polynomial-time reconstruction of the exact rational matrix, including the
unit diagonal, from its quoted layout and coordinates. -/
theorem poly_corrMatrix :
    ∃ f : List Bool → List Bool, PolyBit f ∧
      ∀ {N n : ℕ} (index : Fin N ≃ Edge n) (z : Fin (N + 1) → ℚ),
        f (matrixInput index z) = encQMat (corrMatrix index z) := by
  obtain ⟨f, hf, he⟩ := pc_matrixOfLayout
  refine ⟨f, hf, fun index z => ?_⟩
  have e := he (layout index, List.ofFn z)
  change f (matrixInput index z) = grid.encode (matrixOfLayout (layout index) (List.ofFn z)) at e
  rw [e, matrixOfLayout_eq]
  exact runGridCodec_ofFn _

end PurePrivacy1694.SBMPartial.A18
