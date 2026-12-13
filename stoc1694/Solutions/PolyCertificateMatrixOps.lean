import Solutions.PolyCertificateGridOps

set_option autoImplicit false

/-!
# Matrix operations for the exact rational graph certificate

The pivot exponent is a fixed parameter of the certificate computation.
All lists retain their canonical row and column order.
-/

namespace PurePrivacy1694.PolyCertificate

open PolyComputable
open PolyElimination (Grid gridCodec vecCodec poly_list_sumRat)
open PolyMatrix (encodeRect runtimeMul poly_runtimeMul runtimeMul_encode
  powerStart powerStep powerStateCodec poly_powerStart poly_powerStep powerStep_encode)
open PolyRational (citedCodec)
open scoped BigOperators

private abbrev flagsCodec := Codec.list Codec.bool
private abbrev index := Codec.nat

/-- One column marker for each row of a square grid. -/
def runtimeFlags (g : Grid) : List Bool := g.mapIdx fun _ _ => true

theorem poly_runtimeFlags : PolyComputable gridCodec flagsCodec runtimeFlags := by
  have h : PolyComputable (Codec.bool.prod (index.prod vecCodec)) Codec.bool
      (fun _ : Bool × ℕ × List ℚ => true) := const true
  exact (list_mapWithIndex h).comp ((const false).pair id)

theorem runtimeFlags_encode {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    runtimeFlags (encodeRect A) = List.replicate n true := by
  rw [runtimeFlags, encodeRect, mapIdx_ofFn, List.ofFn_const]

/-- Square rational matrix product in row-major order. -/
def runtimeMatMulSq (a b : Grid) : Grid := runtimeMul a b (runtimeFlags a)

theorem poly_runtimeMatMulSq : PolyComputable (gridCodec.prod gridCodec) gridCodec
    (fun s : Grid × Grid => runtimeMatMulSq s.1 s.2) :=
  poly_runtimeMul.comp (fst.pair (snd.pair (poly_runtimeFlags.comp fst)))

theorem runtimeMatMulSq_encode {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) :
    runtimeMatMulSq (encodeRect A) (encodeRect B) = encodeRect (A * B) := by
  rw [runtimeMatMulSq, runtimeFlags_encode, runtimeMul_encode]

/-- Raise a square grid to the indicated fixed power. -/
def runtimePowerConst (k : ℕ) (g : Grid) : Grid :=
  (powerStep^[k] (powerStart (g, List.replicate k true))).2.2

private theorem poly_powerIter (k : ℕ) :
    PolyComputable powerStateCodec powerStateCodec (fun s => powerStep^[k] s) := by
  induction k with
  | zero => exact id
  | succ k ih =>
    exact (poly_powerStep.comp ih).congr (fun _ => (Function.iterate_succ_apply' _ _ _).symm)

theorem poly_runtimePowerConst (k : ℕ) :
    PolyComputable gridCodec gridCodec (runtimePowerConst k) := by
  have start := poly_powerStart.comp (id.pair (const (List.replicate k true)))
  exact (snd.comp snd).comp ((poly_powerIter k).comp start)

theorem runtimePowerConst_encode {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) :
    runtimePowerConst k (encodeRect A) = encodeRect (A ^ k) := by
  rw [runtimePowerConst, powerStep_encode, min_self]

private def transposeEntry (s : Grid × ℕ × ℕ × ℚ) : ℚ :=
  (s.1[s.2.2.1]?.getD [])[s.2.1]?.getD 0

/-- Transpose a square grid. -/
def runtimeTranspose (g : Grid) : Grid := gridMap transposeEntry g g

private theorem poly_transposeEntry :
    PolyComputable (gridCodec.prod (index.prod (index.prod citedCodec))) citedCodec transposeEntry := by
  let input := gridCodec.prod (index.prod (index.prod citedCodec))
  have g : PolyComputable input gridCodec (fun t => t.1) := fst
  have i : PolyComputable input index (fun t => t.2.1) := fst.comp snd
  have j : PolyComputable input index (fun t => t.2.2.1) := fst.comp (snd.comp snd)
  have row := (list_getD []).comp (g.pair j)
  exact (list_getD 0).comp (row.pair i)

theorem poly_runtimeTranspose : PolyComputable gridCodec gridCodec runtimeTranspose :=
  (poly_gridMap poly_transposeEntry).comp (id.pair id)

private theorem readOfFn {α : Type} {n : ℕ} (f : Fin n → α) (a : α) (i : Fin n) :
    ((List.ofFn f)[i.val]?.getD a) = f i := by
  have hi : i.val < (List.ofFn f).length := by simp
  simp only [List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_ofFn]

theorem runtimeTranspose_encode {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    runtimeTranspose (encodeRect A) = encodeRect A.transpose := by
  unfold runtimeTranspose
  have hm := gridMap_ofFn transposeEntry (encodeRect A) (fun (i j : Fin n) => A i j)
  change gridMap transposeEntry (encodeRect A) (encodeRect A) = _ at hm
  rw [hm]
  unfold encodeRect
  congr 1
  funext i
  congr 1
  funext j
  simp only [transposeEntry, readOfFn, Matrix.transpose_apply]

/-- Sum each row of a rational grid. -/
def runtimeRowSums (g : Grid) : List ℚ := g.mapIdx fun _ row => row.sum

theorem poly_runtimeRowSums : PolyComputable gridCodec vecCodec runtimeRowSums := by
  have h : PolyComputable (Codec.bool.prod (index.prod vecCodec)) citedCodec
      (fun z : Bool × ℕ × List ℚ => z.2.2.sum) :=
    poly_list_sumRat.comp (snd.comp snd)
  exact (list_mapWithIndex h).comp ((const false).pair id)

theorem runtimeRowSums_encode {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    runtimeRowSums (encodeRect A) = List.ofFn (fun i => ∑ j, A i j) := by
  simp [runtimeRowSums, encodeRect, mapIdx_ofFn, List.sum_ofFn]

/-- Sum all entries of a rational grid. -/
def runtimeGridTotal (g : Grid) : ℚ := (runtimeRowSums g).sum

theorem poly_runtimeGridTotal : PolyComputable gridCodec citedCodec runtimeGridTotal :=
  poly_list_sumRat.comp poly_runtimeRowSums

theorem runtimeGridTotal_encode {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    runtimeGridTotal (encodeRect A) = ∑ i, ∑ j, A i j := by
  rw [runtimeGridTotal, runtimeRowSums_encode, List.sum_ofFn]

end PurePrivacy1694.PolyCertificate
