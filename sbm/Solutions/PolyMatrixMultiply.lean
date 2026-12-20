import Solutions.PolyEliminationBackSub

set_option autoImplicit false

/-!
# Uniform bit complexity of rectangular rational matrix multiplication

Rows and columns are encoded with the existing right-associated list codec.
A list of column markers supplies the output width, including when the shared
dimension is zero and the right matrix has no rows.
-/

namespace PurePrivacy1694.PolyMatrix

open scoped BigOperators
open PolyComputable
open PolyRational (citedCodec)
open PolyElimination (Grid gridCodec vecCodec poly_list_sumRat)

/-- Encode a rectangular matrix by listing each row in increasing index order. -/
def encodeRect {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) : Grid :=
  List.ofFn (fun i => List.ofFn (M i))

private abbrev colCodec := Codec.list Codec.bool

private def atCoord (b : Grid) (i j : ℕ) : ℚ :=
  ((b[i]?.getD [])[j]?).getD 0

private def dotAt (b : Grid) (j : ℕ) (row : List ℚ) : ℚ :=
  (row.mapIdx (fun i q => q * atCoord b i j)).sum

/-- Compute all row-by-column dot products with width supplied by the column markers. -/
def runtimeMul (a b : Grid) (cols : List Bool) : Grid :=
  a.mapIdx (fun _ row => cols.mapIdx (fun j _ => dotAt b j row))

private theorem getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) (d : α) :
    ((List.ofFn f)[i.val]?).getD d = f i := by
  have hi : i.val < (List.ofFn f).length := by
    rw [List.length_ofFn]
    exact i.isLt
  rw [List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_ofFn]

private theorem atCoord_encode {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℚ) (i : Fin n) (j : Fin k) :
    atCoord (encodeRect B) i.val j.val = B i j := by
  unfold atCoord encodeRect
  rw [getD_ofFn, getD_ofFn]

private theorem mapIdx_ofFn_eq {α β : Type*} {n : ℕ} (l : Fin n → α) (f : ℕ → α → β) :
    (List.ofFn l).mapIdx f = List.ofFn (fun i => f i.val (l i)) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

private theorem dotAt_encode {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℚ) (j : Fin k)
    (row : Fin n → ℚ) :
    dotAt (encodeRect B) j.val (List.ofFn row) = ∑ i, row i * B i j := by
  simp only [dotAt, mapIdx_ofFn_eq, atCoord_encode, List.sum_ofFn]

/-- The rectangular dot-product implementation agrees with the exact matrix product. -/
theorem runtimeMul_encode {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (B : Matrix (Fin n) (Fin k) ℚ) :
    runtimeMul (encodeRect A) (encodeRect B) (List.replicate k true) =
      encodeRect (A * B) := by
  unfold runtimeMul
  rw [← List.ofFn_const]
  simp only [encodeRect, mapIdx_ofFn_eq]
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  exact (dotAt_encode B j (A i)).trans Matrix.mul_apply.symm

private abbrev entryArgs := (gridCodec.prod Codec.nat).prod (Codec.nat.prod citedCodec)

private theorem poly_productTerm : PolyComputable entryArgs citedCodec
    (fun s : (Grid × ℕ) × ℕ × ℚ => s.2.2 * atCoord s.1.1 s.2.1 s.1.2) := by
  have b : PolyComputable entryArgs gridCodec (fun s => s.1.1) := fst.comp fst
  have i : PolyComputable entryArgs Codec.nat (fun s => s.2.1) := fst.comp snd
  have j : PolyComputable entryArgs Codec.nat (fun s => s.1.2) := snd.comp fst
  have q : PolyComputable entryArgs citedCodec (fun s => s.2.2) := snd.comp snd
  have row := (list_getD ([] : List ℚ)).comp (b.pair i)
  have entry := (list_getD (0 : ℚ)).comp (row.pair j)
  exact PolyRational.poly_rat_mul.comp (q.pair entry)

private theorem poly_dotAt :
    PolyComputable ((gridCodec.prod Codec.nat).prod vecCodec) citedCodec
      (fun s : (Grid × ℕ) × List ℚ => dotAt s.1.1 s.1.2 s.2) :=
  poly_list_sumRat.comp (list_mapWithIndex poly_productTerm)

private abbrev rowCodec := (vecCodec.prod gridCodec).prod colCodec
private abbrev columnArgs := (vecCodec.prod gridCodec).prod (Codec.nat.prod Codec.bool)

private def columnPack (w : List Bool) : List Bool :=
  bitPair (bitPair (bitSnd (bitFst w)) (bitFst (bitSnd w))) (bitFst (bitFst w))

private theorem poly_columnPrep :
    PolyComputable columnArgs ((gridCodec.prod Codec.nat).prod vecCodec)
      (fun s : (List ℚ × Grid) × ℕ × Bool => ((s.1.2, s.2.1), s.1.1)) := by
  refine ⟨columnPack, ?_, ?_⟩
  · exact PolyBit.pair
      (PolyBit.pair (PolyBit.comp PolyBit.snd PolyBit.fst) (PolyBit.comp PolyBit.fst PolyBit.snd))
      (PolyBit.comp PolyBit.fst PolyBit.fst)
  · intro s
    simp [columnPack, columnArgs]

private theorem poly_column : PolyComputable columnArgs citedCodec
    (fun s : (List ℚ × Grid) × ℕ × Bool => dotAt s.1.2 s.2.1 s.1.1) :=
  PolyComputable.comp
    (f := fun t : (Grid × ℕ) × List ℚ => dotAt t.1.1 t.1.2 t.2)
    (g := fun s : (List ℚ × Grid) × ℕ × Bool => ((s.1.2, s.2.1), s.1.1))
    poly_dotAt poly_columnPrep

private theorem poly_row : PolyComputable rowCodec vecCodec
    (fun s : (List ℚ × Grid) × List Bool => s.2.mapIdx (fun j _ => dotAt s.1.2 j s.1.1)) :=
  list_mapWithIndex poly_column

private abbrev rowArgs := (gridCodec.prod colCodec).prod (Codec.nat.prod vecCodec)

private theorem poly_rowOnLeft : PolyComputable rowArgs vecCodec
    (fun s : (Grid × List Bool) × ℕ × List ℚ =>
      s.1.2.mapIdx (fun j _ => dotAt s.1.1 j s.2.2)) := by
  have row : PolyComputable rowArgs vecCodec (fun s => s.2.2) := snd.comp snd
  have b : PolyComputable rowArgs gridCodec (fun s => s.1.1) := fst.comp fst
  have cols : PolyComputable rowArgs colCodec (fun s => s.1.2) := snd.comp fst
  exact poly_row.comp ((row.pair b).pair cols)

/-- One uniform PolyBit map performs rectangular rational matrix multiplication. -/
theorem poly_runtimeMul :
    PolyComputable (gridCodec.prod (gridCodec.prod (Codec.list Codec.bool))) gridCodec
      (fun s : Grid × Grid × List Bool => runtimeMul s.1 s.2.1 s.2.2) := by
  have prepared : PolyComputable (gridCodec.prod (gridCodec.prod colCodec))
      ((gridCodec.prod colCodec).prod gridCodec) (fun s => (s.2, s.1)) :=
    snd.pair fst
  have run : PolyComputable ((gridCodec.prod colCodec).prod gridCodec) gridCodec
      (fun s => runtimeMul s.2 s.1.1 s.1.2) :=
    list_mapWithIndex poly_rowOnLeft
  exact run.comp prepared

end PurePrivacy1694.PolyMatrix
