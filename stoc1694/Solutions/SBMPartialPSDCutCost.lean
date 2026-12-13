import Solutions.SBMPartialPSDCut
import Solutions.KSA27VectorCost
import Solutions.PolyContractCertQ
import Solutions.PolyMatrixMultiply
import Solutions.PolyElimination

/-! Uniform PolyBit implementation of exact separation for an affine rational PSD pencil. -/

namespace PurePrivacy1694.SBMPartial

open scoped BigOperators Matrix
open KST81 KST81.A24 KST81.A27 PolyComputable

private abbrev Grid := List (List ℚ)
private abbrev Pencil := Grid × List Grid × List ℚ
private abbrev pencilCodec := grid.prod ((Codec.list grid).prod vec)
private abbrev coordsCodec := Codec.nat.prod Codec.nat
private abbrev pencilInputCodec := unaryCodec.prod pencilCodec
private abbrev pencilTermCodec := (vec.prod coordsCodec).prod (Codec.nat.prod grid)

private def pencilTerm (y : List ℚ) (i j k : ℕ) (M : Grid) : ℚ :=
  getRat y k * getGrid M i j

private theorem pc_pencilTerm :
    PolyComputable pencilTermCodec ratCodec
      (fun x => pencilTerm x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) := by
  have hy : PolyComputable pencilTermCodec (vec.prod Codec.nat) (fun x => (x.1.1, x.2.1)) :=
    (fst.comp fst).pair (fst.comp snd)
  have hM : PolyComputable pencilTermCodec (grid.prod coordsCodec) (fun x => (x.2.2, x.1.2)) :=
    (snd.comp snd).pair (snd.comp fst)
  exact (ratArithContract.mul.comp ((pc_getRat.comp hy).pair (pc_getGrid.comp hM))).congr
    (fun _ => rfl)

private def pencilEntry (e : Pencil) (i j : ℕ) : ℚ :=
  getGrid e.1 i j + (e.2.1.mapIdx (fun k M => pencilTerm e.2.2 i j k M)).sum

private theorem pc_pencilEntry :
    PolyComputable (pencilCodec.prod coordsCodec) ratCodec
      (fun x => pencilEntry x.1 x.2.1 x.2.2) := by
  let c := pencilCodec.prod coordsCodec
  have hB : PolyComputable c (grid.prod coordsCodec) (fun x => (x.1.1, x.2)) :=
    (fst.comp fst).pair snd
  have henv : PolyComputable c ((vec.prod coordsCodec).prod (Codec.list grid))
      (fun x => ((x.1.2.2, x.2), x.1.2.1)) :=
    ((snd.comp (snd.comp fst)).pair snd).pair (fst.comp (snd.comp fst))
  have hmap : PolyComputable ((vec.prod coordsCodec).prod (Codec.list grid)) vec
      (fun x => x.2.mapIdx (fun k M => pencilTerm x.1.1 x.1.2.1 x.1.2.2 k M)) :=
    list_mapWithIndex pc_pencilTerm
  have hsum := pc_a24SumRat.comp (hmap.comp henv)
  exact (ratArithContract.add.comp ((pc_getGrid.comp hB).pair hsum)).congr (fun _ => rfl)

private def runtimePencil (m : ℕ) (e : Pencil) : Grid :=
  rectTabulate m m (pencilEntry e)

private theorem pc_runtimePencil :
    PolyComputable pencilInputCodec grid (fun x => runtimePencil x.1 x.2) := by
  have harg : PolyComputable pencilInputCodec (pencilCodec.prod (unaryCodec.prod unaryCodec))
      (fun x => (x.2, x.1, x.1)) := snd.pair (fst.pair fst)
  exact ((pc_rectTabulate (f := pencilEntry) pc_pencilEntry).comp harg).congr (fun _ => rfl)

private theorem getGrid_encodeRect {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (i j : Fin m) :
    getGrid (PolyMatrix.encodeRect M) i.val j.val = M i j :=
  getGrid_ofFn (fun i j => M i j) i j

private theorem pencilEntry_eq {n m : ℕ} (B : Matrix (Fin m) (Fin m) ℚ)
    (L : Fin n → Matrix (Fin m) (Fin m) ℚ) (y : Fin n → ℚ) (i j : Fin m) :
    pencilEntry (PolyMatrix.encodeRect B, List.ofFn (fun k => PolyMatrix.encodeRect (L k)),
      List.ofFn y) i.val j.val = psdPencil B L y i j := by
  have he : (List.ofFn fun k => PolyMatrix.encodeRect (L k)).mapIdx
      (fun k M => pencilTerm (List.ofFn y) i.val j.val k M) =
      List.ofFn (fun k => y k * L k i j) := by
    apply List.ext_getElem (by simp)
    intro k hl hr
    have hk : k < n := by simpa using hr
    simp only [List.getElem_mapIdx, List.getElem_ofFn, pencilTerm]
    rw [show getRat (List.ofFn y) k = y ⟨k, hk⟩ from getRat_ofFn y ⟨k, hk⟩]
    exact congrArg (y ⟨k, hk⟩ * ·) (getGrid_encodeRect (L ⟨k, hk⟩) i j)
  change getGrid (PolyMatrix.encodeRect B) i.val j.val +
    ((List.ofFn fun k => PolyMatrix.encodeRect (L k)).mapIdx
      (fun k M => pencilTerm (List.ofFn y) i.val j.val k M)).sum = _
  rw [getGrid_encodeRect, he, List.sum_ofFn]
  simp only [psdPencil, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

private theorem runtimePencil_eq {n m : ℕ} (B : Matrix (Fin m) (Fin m) ℚ)
    (L : Fin n → Matrix (Fin m) (Fin m) ℚ) (y : Fin n → ℚ) :
    runtimePencil m (PolyMatrix.encodeRect B, List.ofFn (fun k => PolyMatrix.encodeRect (L k)),
      List.ofFn y) = PolyMatrix.encodeRect (psdPencil B L y) := by
  rw [runtimePencil, rectTabulate_ofFn]
  exact congrArg List.ofFn (funext fun i => congrArg List.ofFn (funext fun j =>
    pencilEntry_eq B L y i j))

private abbrev witnessCodec := Codec.bool.prod vec
private abbrev elimCodec := Codec.bool.prod witnessCodec

private def runWitness (f : List Bool → List Bool) (M : Grid) : Bool × List ℚ :=
  (elimCodec.decode (f (grid.encode M))).2

private theorem pc_runWitness (f : List Bool → List Bool) (hf : PolyBit f) :
    PolyComputable grid witnessCodec (runWitness f) := by
  have hb : PolyComputable Codec.bits Codec.bool Codec.bool.decode := bits_headD false
  have hd : PolyComputable Codec.bits elimCodec elimCodec.decode :=
    pc_runDecodePair hb (pc_runDecodePair hb pc_runVecDecode)
  exact (snd.comp (hd.comp ((pc_runBits hf).comp (pc_runEncode grid)))).congr (fun _ => rfl)

private theorem runWitness_eq (f : List Bool → List Bool)
    (ef : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ),
      f (PolyElimination.gridCodec.encode (PolyElimination.encodeMatrix M)) =
        PolyElimination.resultCodec.encode (PolyElimination.encodeResult (Elim.eliminate M)))
    {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) :
    runWitness f (PolyMatrix.encodeRect M) =
      ((A24.witnessOf (Elim.eliminate M)).isSome,
        ((A24.witnessOf (Elim.eliminate M)).map List.ofFn).getD []) := by
  have he : grid.encode (PolyMatrix.encodeRect M) =
      PolyElimination.gridCodec.encode (PolyElimination.encodeMatrix M) :=
    (runGridCodec_ofFn M).trans (gridCodec_encodeRect_eq_encQMat M).symm
  have hcodec (r : Bool × Bool × List ℚ) : elimCodec.encode r = PolyElimination.resultCodec.encode r := by
    simp only [elimCodec, witnessCodec, PolyElimination.resultCodec, Codec.prod_encode,
      vec, runVecCodec, PolyElimination.vecCodec, listEncode_eq_encList]
    rfl
  unfold runWitness
  rw [he, ef, ← hcodec, Codec.decode_encode]
  cases Elim.eliminate M <;> rfl

private def gridQF (B : Grid) (v : List ℚ) : ℚ := dot v (matVec B v)

private theorem pc_gridQF :
    PolyComputable (grid.prod vec) ratCodec (fun x => gridQF x.1 x.2) :=
  (pc_dot.comp (snd.pair pc_matVec)).congr (fun _ => rfl)

private theorem gridQF_eq {m : ℕ} (B : Matrix (Fin m) (Fin m) ℚ) (v : Fin m → ℚ) :
    gridQF (PolyMatrix.encodeRect B) (List.ofFn v) = A24.qf B v := by
  unfold gridQF
  rw [show matVec (PolyMatrix.encodeRect B) (List.ofFn v) =
      List.ofFn (fun i => ∑ j, B i j * v j) from matVec_ofFn (fun i j => B i j) v,
    dot_ofFn]
  simp only [A24.qf, Finset.mul_sum, mul_assoc]

/-- The PSD answer has a false cut tag. The other answer contains the exact
rational coefficients of the cut and its constant term. -/
def encodePencilCut {n : ℕ} : Option ((Fin n → ℚ) × ℚ) → Bool × List ℚ × ℚ
  | none => (false, [], 0)
  | some (a, b) => (true, List.ofFn a, b)

abbrev pencilCutCodec : Codec (Bool × List ℚ × ℚ) := Codec.bool.prod (vec.prod ratCodec)

/-- Encoded input contains the size of the matrix, the constant matrix, the
list of coefficient matrices, and the affine query. -/
def encodePencilQuery {n m : ℕ} (B : Matrix (Fin m) (Fin m) ℚ)
    (L : Fin n → Matrix (Fin m) (Fin m) ℚ) (y : Fin n → ℚ) : List Bool :=
  pencilInputCodec.encode (m, PolyMatrix.encodeRect B, List.ofFn (fun k => PolyMatrix.encodeRect (L k)),
    List.ofFn y)

private abbrev cutCtxCodec := (grid.prod (Codec.list grid)).prod witnessCodec

private def assembleCut (c : Grid × List Grid) (w : Bool × List ℚ) : Bool × List ℚ × ℚ :=
  if w.1 then (true, c.2.map (fun M => gridQF M w.2), gridQF c.1 w.2) else (false, [], 0)

private theorem pc_assembleCoeff :
    PolyComputable cutCtxCodec vec (fun x => x.1.2.map (fun M => gridQF M x.2.2)) := by
  have hv : PolyComputable cutCtxCodec vec (fun x => x.2.2) := snd.comp snd
  have hL : PolyComputable cutCtxCodec (Codec.list grid) (fun x => x.1.2) := snd.comp fst
  have hc : PolyComputable (vec.prod grid) ratCodec (fun x => gridQF x.2 x.1) :=
    (pc_gridQF.comp (snd.pair fst)).congr (fun _ => rfl)
  have hmap : PolyComputable (vec.prod (Codec.list grid)) vec
      (fun x => x.2.map (fun M => gridQF M x.1)) :=
    pc_map (g := fun v M => gridQF M v) hc
  exact (hmap.comp (hv.pair hL)).congr (fun _ => rfl)

private theorem pc_assembleConst :
    PolyComputable cutCtxCodec ratCodec (fun x => gridQF x.1.1 x.2.2) := by
  have hg : PolyComputable cutCtxCodec (grid.prod vec) (fun x => (x.1.1, x.2.2)) :=
    (fst.comp fst).pair (snd.comp snd)
  exact (pc_gridQF.comp hg).congr (fun _ => rfl)

private theorem pc_assembleCut :
    PolyComputable cutCtxCodec pencilCutCodec (fun x => assembleCut x.1 x.2) := by
  have hstat : PolyComputable cutCtxCodec Codec.bool (fun x => x.2.1) := fst.comp snd
  have hcut : PolyComputable cutCtxCodec pencilCutCodec
      (fun x => (true, x.1.2.map (fun M => gridQF M x.2.2), gridQF x.1.1 x.2.2)) :=
    (const true).pair (pc_assembleCoeff.pair pc_assembleConst)
  exact (cond hstat hcut (const (false, [], 0))).congr (fun x => by
    simp only [assembleCut, Bool.cond_eq_ite])

/-- The actual strong affine cut can be computed in polynomial bit time by
rational evaluation of the pencil, exact elimination and quadratic forms. -/
theorem poly_psdPencilSeparate :
    ∃ f : List Bool → List Bool, PolyBit f ∧
      ∀ {n m : ℕ} (B : Matrix (Fin m) (Fin m) ℚ)
        (L : Fin n → Matrix (Fin m) (Fin m) ℚ) (y : Fin n → ℚ),
        f (encodePencilQuery B L y) = pencilCutCodec.encode (encodePencilCut (psdPencilSeparate B L y)) := by
  obtain ⟨eliminate, hel, eel⟩ := PolyElimination.poly_eliminate
  have hw := (pc_runWitness eliminate hel).comp pc_runtimePencil
  have hctx : PolyComputable pencilInputCodec (grid.prod (Codec.list grid))
      (fun x => (x.2.1, x.2.2.1)) := (fst.comp snd).pair (fst.comp (snd.comp snd))
  obtain ⟨f, hf, he⟩ := pc_assembleCut.comp (hctx.pair hw)
  refine ⟨f, hf, fun {n m} B L y => ?_⟩
  have e := he (m, PolyMatrix.encodeRect B, List.ofFn (fun k => PolyMatrix.encodeRect (L k)),
    List.ofFn y)
  change f (encodePencilQuery B L y) =
    pencilCutCodec.encode (assembleCut (PolyMatrix.encodeRect B,
      List.ofFn (fun k => PolyMatrix.encodeRect (L k))) (runWitness eliminate (runtimePencil m
        (PolyMatrix.encodeRect B, List.ofFn (fun k => PolyMatrix.encodeRect (L k)), List.ofFn y)))) at e
  rw [runtimePencil_eq, runWitness_eq eliminate eel] at e
  rw [e]
  congr 1
  unfold psdPencilSeparate
  cases h : Elim.eliminate (psdPencil B L y) <;>
    simp only [assembleCut, A24.witnessOf, Option.isSome, Option.map_none, Option.map_some,
      Option.getD_none, Option.getD_some, Bool.false_eq_true, if_false, if_true,
      encodePencilCut, psdPencilCut, List.map_ofFn, Function.comp_def, gridQF_eq]

end PurePrivacy1694.SBMPartial
