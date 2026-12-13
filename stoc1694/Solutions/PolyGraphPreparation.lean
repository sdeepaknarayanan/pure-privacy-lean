import Solutions.PolyCertificateGridOps
import Solutions.PolyCertificateFormula
import Solutions.PolyGraphDecode

set_option autoImplicit false

/-!
# Degrees, truncation, and the rational Bethe–Hessian

The input is the symmetric Boolean adjacency grid. A row count is computed
by summing its indicators. The original degrees are used both for truncation
and for the diagonal of the Hessian.
-/

namespace PurePrivacy1694.PolyCertificate

open PolyComputable
open PolyElimination (Grid gridCodec vecCodec poly_list_sumRat)
open PolyRational (citedCodec poly_rat_add poly_rat_sub poly_rat_mul poly_rat_le)
open PolyMatrix (encodeRect)
open scoped BigOperators

private abbrev flagsCodec := Codec.list Codec.bool
private abbrev index := Codec.nat

private def indicator (a : Bool) : ℚ := bif a then 1 else 0

private def degreeOfRow (r : List Bool) : ℚ :=
  (r.mapIdx (fun _ a => indicator a)).sum

/-- The original degree of each row in the Boolean adjacency grid. -/
def runtimeDegrees (g : BoolGrid) : List ℚ :=
  g.mapIdx (fun _ row => degreeOfRow row)

private theorem poly_degreeOfRow : PolyComputable flagsCodec citedCodec degreeOfRow := by
  have indicatorPC : PolyComputable (Codec.bool.prod (index.prod Codec.bool)) citedCodec
      (fun s : Bool × ℕ × Bool => indicator s.2.2) :=
    (bool_fun indicator).comp (snd.comp snd)
  have h : PolyComputable flagsCodec vecCodec (fun r : List Bool =>
      r.mapIdx (fun _ a => indicator a)) :=
    (list_mapWithIndex indicatorPC).comp ((const false).pair id)
  exact poly_list_sumRat.comp h

theorem poly_runtimeDegrees : PolyComputable boolGridCodec vecCodec runtimeDegrees := by
  have h : PolyComputable (Codec.bool.prod (index.prod flagsCodec)) citedCodec
      (fun s : Bool × ℕ × List Bool => degreeOfRow s.2.2) :=
    poly_degreeOfRow.comp (snd.comp snd)
  exact (list_mapWithIndex h).comp ((const false).pair id)

private theorem degreeOfRow_ofFn {n : ℕ} (G : KSMain.Graph n) (i : Fin n) :
    degreeOfRow (List.ofFn (KSMain.adj G i)) = (KSMain.degree G i : ℚ) := by
  unfold degreeOfRow
  rw [mapIdx_ofFn, List.sum_ofFn]
  unfold KSMain.degree
  simp only [indicator, Bool.cond_eq_ite]
  rw [← Finset.sum_filter]
  simp

theorem runtimeDegrees_encode {n : ℕ} (G : KSMain.Graph n) :
    runtimeDegrees (encodeBoolGrid (KSMain.adj G)) =
      List.ofFn (fun i => (KSMain.degree G i : ℚ)) := by
  unfold runtimeDegrees encodeBoolGrid
  rw [mapIdx_ofFn]
  congr 1
  funext i
  exact degreeOfRow_ofFn G i

private def keeps (B : ℕ) (d : List ℚ) (i : ℕ) : Bool :=
  decide ((d[i]?.getD 0) ≤ (B : ℚ))

private def truncateEntry (B : ℕ) (s : List ℚ × ℕ × ℕ × Bool) : Bool :=
  s.2.2.2 && keeps B s.1 s.2.1 && keeps B s.1 s.2.2.1

/-- Delete edges incident to either endpoint whose original degree exceeds B. -/
def runtimeTrunc (B : ℕ) (g : BoolGrid) : BoolGrid :=
  gridMap (truncateEntry B) (runtimeDegrees g) g

private abbrev truncElemCodec := vecCodec.prod (index.prod (index.prod Codec.bool))

private theorem poly_truncateEntry (B : ℕ) :
    PolyComputable truncElemCodec Codec.bool (truncateEntry B) := by
  have d : PolyComputable truncElemCodec vecCodec (fun s => s.1) := fst
  have i : PolyComputable truncElemCodec index (fun s => s.2.1) := fst.comp snd
  have j : PolyComputable truncElemCodec index (fun s => s.2.2.1) := fst.comp (snd.comp snd)
  have a : PolyComputable truncElemCodec Codec.bool (fun s => s.2.2.2) := snd.comp (snd.comp snd)
  have di := (list_getD 0).comp (d.pair i)
  have dj := (list_getD 0).comp (d.pair j)
  have hi : PolyComputable truncElemCodec Codec.bool (fun s => keeps B s.1 s.2.1) :=
    poly_rat_le.comp (di.pair (const (B : ℚ)))
  have hj : PolyComputable truncElemCodec Codec.bool (fun s => keeps B s.1 s.2.2.1) :=
    poly_rat_le.comp (dj.pair (const (B : ℚ)))
  exact (bool_fun₃ fun a b c => a && b && c).comp (a.pair (hi.pair hj))

set_option maxHeartbeats 1500000 in
theorem poly_runtimeTrunc (B : ℕ) : PolyComputable boolGridCodec boolGridCodec (runtimeTrunc B) := by
  have h : PolyComputable (vecCodec.prod boolGridCodec) boolGridCodec
      (fun s : List ℚ × BoolGrid => gridMap (truncateEntry B) s.1 s.2) :=
    poly_gridMap (poly_truncateEntry B)
  obtain ⟨run, hr, er⟩ := h
  obtain ⟨deg, hd, ed⟩ := poly_runtimeDegrees
  refine ⟨fun w => run (bitPair (deg w) w),
    PolyBit.comp hr (PolyBit.pair hd PolyBit.id), ?_⟩
  intro g
  change run (bitPair (deg (boolGridCodec.encode g)) (boolGridCodec.encode g)) = _
  rw [ed]
  exact er (runtimeDegrees g, g)

private theorem degree_read {n : ℕ} (G : KSMain.Graph n) (i : Fin n) :
    ((List.ofFn fun j => (KSMain.degree G j : ℚ))[i.val]?.getD 0) = (KSMain.degree G i : ℚ) := by
  have hi : i.val < (List.ofFn fun j => (KSMain.degree G j : ℚ)).length := by simp
  simp only [List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_ofFn]

theorem runtimeTrunc_encode {n : ℕ} (B : ℕ) (G : KSMain.Graph n) :
    runtimeTrunc B (encodeBoolGrid (KSMain.adj G)) = encodeBoolGrid (KSMain.truncAdj B G) := by
  rw [runtimeTrunc, runtimeDegrees_encode]
  unfold encodeBoolGrid
  rw [gridMap_ofFn]
  congr 1
  funext i
  congr 1
  funext j
  simp only [truncateEntry, keeps, degree_read, KSMain.truncAdj]
  norm_cast

private def hessianEntry (B : ℕ) (t : ℚ) (s : List ℚ × ℕ × ℕ × Bool) : ℚ :=
  let diag := decide (s.2.1 = s.2.2.1)
  let delta := indicator diag
  let degree := bif diag && keeps B s.1 s.2.1 then s.1[s.2.1]?.getD 0 else 0
  t * indicator s.2.2.2 - delta - t ^ 2 * (degree - delta)

/-- The exact rational Hessian on an adjacency grid. -/
def runtimeHessian (B : ℕ) (t : ℚ) (g : BoolGrid) : Grid :=
  gridMap (hessianEntry B t) (runtimeDegrees g) (runtimeTrunc B g)

set_option maxHeartbeats 1500000 in
private theorem poly_hessianEntry (B : ℕ) (t : ℚ) :
    PolyComputable truncElemCodec citedCodec (hessianEntry B t) := by
  have d : PolyComputable truncElemCodec vecCodec (fun s => s.1) := fst
  have i : PolyComputable truncElemCodec index (fun s => s.2.1) := fst.comp snd
  have j : PolyComputable truncElemCodec index (fun s => s.2.2.1) := fst.comp (snd.comp snd)
  have a : PolyComputable truncElemCodec Codec.bool (fun s => s.2.2.2) := snd.comp (snd.comp snd)
  have r := (list_getD 0).comp (d.pair i)
  have diag := nat_eq_pc.comp (i.pair j)
  have delta := (bool_fun (cβ := citedCodec) indicator).comp diag
  have keep : PolyComputable truncElemCodec Codec.bool (fun s => keeps B s.1 s.2.1) :=
    poly_rat_le.comp (r.pair (const (B : ℚ)))
  have degree := cond ((bool_fun₂ Bool.and).comp (diag.pair keep)) r (const 0)
  have edge := (bool_fun (cβ := citedCodec) indicator).comp a
  have ta := poly_rat_mul.comp ((const t).pair edge)
  have left := poly_rat_sub.comp (ta.pair delta)
  have tmp := poly_rat_sub.comp (degree.pair delta)
  have right := poly_rat_mul.comp ((const (t ^ 2)).pair tmp)
  exact poly_rat_sub.comp (left.pair right)

set_option maxHeartbeats 1500000 in
theorem poly_runtimeHessian (B : ℕ) (t : ℚ) :
    PolyComputable boolGridCodec gridCodec (runtimeHessian B t) := by
  have h : PolyComputable (vecCodec.prod boolGridCodec) gridCodec
      (fun s : List ℚ × BoolGrid => gridMap (hessianEntry B t) s.1 s.2) :=
    poly_gridMap (poly_hessianEntry B t)
  obtain ⟨run, hr, er⟩ := h
  obtain ⟨deg, hd, ed⟩ := poly_runtimeDegrees
  obtain ⟨trunc, ht, et⟩ := poly_runtimeTrunc B
  refine ⟨fun w => run (bitPair (deg w) (trunc w)),
    PolyBit.comp hr (PolyBit.pair hd ht), ?_⟩
  intro g
  change run (bitPair (deg (boolGridCodec.encode g)) (trunc (boolGridCodec.encode g))) = _
  rw [ed, et]
  exact er (runtimeDegrees g, runtimeTrunc B g)

theorem runtimeHessian_encode {n : ℕ} (B : ℕ) (t : ℚ) (G : KSMain.Graph n) :
    runtimeHessian B t (encodeBoolGrid (KSMain.adj G)) =
      encodeRect (certH t (truncAdjRat B G) (retainedDegreesRat B G)) := by
  rw [runtimeHessian, runtimeTrunc_encode, runtimeDegrees_encode]
  unfold encodeBoolGrid encodeRect
  rw [gridMap_ofFn]
  congr 1
  funext i
  congr 1
  funext j
  have hEq : i.val = j.val ↔ i = j := Fin.ext_iff.symm
  have hle : (KSMain.degree G i : ℚ) ≤ (B : ℚ) ↔ KSMain.degree G i ≤ B := by norm_cast
  by_cases hi : i = j <;> by_cases hd : KSMain.degree G i ≤ B <;>
    simp [hessianEntry, keeps, hEq, hle, hi, hd, indicator, certH,
      truncAdjRat, retainedDegreesRat, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Bool.cond_eq_ite]

end PurePrivacy1694.PolyCertificate
