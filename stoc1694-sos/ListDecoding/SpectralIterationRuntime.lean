module

public import ListDecoding.SpectralMatrixRuntime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort

/-! Native exact diagonalization and column selection, including the intermediate tape bounds. -/

@[expose] public section

namespace ListDecoding.SpectralDecode

open Matrix Turing.MultiTapeTM MaxCut.TM

set_option maxHeartbeats 1600000

def matrixOfRows (d : ℕ) (R : Rows) : Matrix (Fin d) (Fin d) ℚ :=
  fun i j => atEntry R i.val j.val

@[simp] theorem matrixOfRows_rowsOf {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) :
    matrixOfRows d (rowsOf A) = A := by
  ext i j
  exact atEntry_rowsOf A i j

def normalizedRows (d : ℕ) (R : Rows) : Rows :=
  (List.range d).map fun i => (List.range d).map fun j => atEntry R i j

theorem normalizedRows_eq (d : ℕ) (R : Rows) : normalizedRows d R = rowsOf (matrixOfRows d R) := by
  unfold normalizedRows
  rw [← ofFn_val]
  change List.ofFn _ = List.ofFn _
  congr 1
  funext i
  exact (ofFn_val d (atEntry R i.val)).symm

@[fun_prop] private theorem normalizedRows_polyTime {A : Type} {encA : A ↪ List Bool}
    {d : A → ℕ} {R : A → Rows} (hd : ComputableInPolyTime d encA encUnary)
    (hR : ComputableInPolyTime R encA encRows) :
    ComputableInPolyTime (fun x => normalizedRows (d x) (R x)) encA encRows := by
  unfold normalizedRows encRows
  apply ComputableInPolyTime.mapWithInput (encA := encUnary) (by fun_prop)
  apply ComputableInPolyTime.mapWithInput (encA := encUnary) (by fun_prop)
  exact ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) []) (by fun_prop) 0

abbrev JacobiInput := ℕ × (Rows × (ℚ × (ℕ × ℕ)))
abbrev encJacobiInput : JacobiInput ↪ List Bool :=
  encPair encUnary (encPair encRows (encPair encRat (encPair encUnary encUnary)))

abbrev JacobiParams := ℕ × (ℚ × ℕ)
abbrev encJacobiParams : JacobiParams ↪ List Bool := encPair encUnary (encPair encRat encUnary)

abbrev JacobiRows := Rows × Rows
abbrev encJacobiRows : JacobiRows ↪ List Bool := encPair encRows encRows

private def jacobiParams (a : JacobiInput) : JacobiParams := (a.1, a.2.2.1, a.2.2.2.1)

private def jacobiInit (a : JacobiInput) : JacobiRows := (normalizedRows a.1 a.2.1, oneRows a.1)

def jacobiStepRows (p : JacobiParams) (S : JacobiRows) : JacobiRows :=
  let d := p.1
  let G := selectedRotationRows d S.1 p.2.1 p.2.2
  (mulRows d (mulRows d (transposeRows d G) S.1) G, mulRows d S.2 G)

def jacobiRows (d : ℕ) (R : Rows) (τ : ℚ) (p N : ℕ) : JacobiRows :=
  (jacobiStepRows (d, τ, p))^[N] (normalizedRows d R, oneRows d)

theorem jacobiRows_eq (d : ℕ) (R : Rows) (τ : ℚ) (p N : ℕ) :
    jacobiRows d R τ p N = (rowsOf (jacobiState (matrixOfRows d R) τ p N).1,
      rowsOf (jacobiState (matrixOfRows d R) τ p N).2) := by
  induction N with
  | zero =>
    show (normalizedRows d R, oneRows d) = _
    rw [normalizedRows_eq, oneRows_eq]
    rfl
  | succ N ih =>
    unfold jacobiRows at *
    rw [Function.iterate_succ_apply', ih]
    simp only [jacobiStepRows, jacobiState, selectedRotationRows_eq, transposeRows_eq, mulRows_eq]

theorem jacobiStepRows_polyTime :
    ComputableInPolyTime (fun x : JacobiParams × JacobiRows => jacobiStepRows x.1 x.2)
      (encPair encJacobiParams encJacobiRows) encJacobiRows := by
  let enc := encPair encJacobiParams encJacobiRows
  let packed (x : JacobiParams × JacobiRows) : RotationRowsInput := (x.1.1, x.2.1, x.1.2.1, x.1.2.2)
  have hpack : ComputableInPolyTime packed enc encRotationRowsInput := by
    unfold packed enc encJacobiParams encJacobiRows encRotationRowsInput
    fun_prop
  have hG := selectedRotationRows_polyTime.comp hpack
  have hd : ComputableInPolyTime (fun x : JacobiParams × JacobiRows => x.1.1) enc encUnary := by
    unfold enc encJacobiParams encJacobiRows
    fun_prop
  have hX : ComputableInPolyTime (fun x : JacobiParams × JacobiRows => x.2.1) enc encRows := by
    unfold enc encJacobiParams encJacobiRows
    fun_prop
  have hU : ComputableInPolyTime (fun x : JacobiParams × JacobiRows => x.2.2) enc encRows := by
    unfold enc encJacobiParams encJacobiRows
    fun_prop
  exact (mulRows_polyTime hd (mulRows_polyTime hd (transposeRows_polyTime hd hG) hX) hG).prod
    (mulRows_polyTime hd hU hG)

private theorem getD_rat_bits_le (R : List ℚ) (i : ℕ) :
    (encRat (R.getD i 0)).length ≤ (encList encRat R).length + (encRat 0).length := by
  by_cases hi : i < R.length
  · rw [List.getD_eq_getElem R _ hi]
    exact (SoS.Solver.Correctness.length_encList_le_of_mem encRat (List.getElem_mem hi)).trans
      (Nat.le_add_right _ _)
  · rw [List.getD_eq_default R _ (Nat.le_of_not_gt hi)]
    exact Nat.le_add_left _ _

private theorem inputMatrixBits_le (R : Rows) (d : ℕ) (i j : Fin d) :
    (encRat (matrixOfRows d R i j)).length ≤ (encRows R).length + (encRat 0).length := by
  refine (getD_rat_bits_le (R.getD i []) j).trans (Nat.add_le_add_right ?_ _)
  by_cases hi : i.val < R.length
  · rw [List.getD_eq_getElem R _ hi]
    exact SoS.Solver.Correctness.length_encList_le_of_mem (encList encRat) (List.getElem_mem hi)
  · rw [List.getD_eq_default R _ (Nat.le_of_not_gt hi)]
    exact Nat.zero_le _

private def coordinateCap (d p N b : ℕ) : ℕ :=
  3 * (d ^ 2 * b + 2 * ((2 * p + 1) * N)) + 2 * (2 * d + b) + 6

private def matrixCap (d b : ℕ) : ℕ := d * (2 * (d * (2 * b + 1)) + 1)

private def loopCap (a : JacobiInput) : ℕ :=
  let b := (encRows a.2.1).length + (encRat 0).length
  3 * matrixCap a.1 (coordinateCap a.1 a.2.2.2.1 a.2.2.2.2 b) + 1

private theorem length_rowsOf_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) {b : ℕ}
    (hA : ∀ i j, (encRat (A i j)).length ≤ b) : (encRows (rowsOf A)).length ≤ matrixCap d b := by
  unfold rowsOf matrixCap
  have hRow (i : Fin d) : (encList encRat (List.ofFn (A i))).length ≤ d * (2 * b + 1) := by
    have hh := length_encList_uniform_le encRat (List.ofFn (A i)) b (fun a ha => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact hA i j)
    rw [List.length_ofFn] at hh
    exact hh
  have hh := length_encList_uniform_le (encList encRat) (List.ofFn fun i => List.ofFn (A i))
    (d * (2 * b + 1)) (fun l hl => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
      exact hRow i)
  rw [List.length_ofFn] at hh
  exact hh

private theorem coordinateCap_mul {d p N b v : ℕ} (hv : v ≤ N) :
    coordinateCap d p v b ≤ coordinateCap d p N b := by
  unfold coordinateCap
  gcongr

private theorem frameBits_le_cap (d p N b v : ℕ) (hv : v ≤ N) :
    3 * ((2 * p + 1) * v) + 6 ≤ coordinateCap d p N b := by
  unfold coordinateCap
  have h := Nat.mul_le_mul_left (2 * p + 1) hv
  omega

private theorem loopCap_polyBounded : PolyBounded (fun a => (encJacobiInput a).length) loopCap := by
  let size := fun a => (encJacobiInput a).length
  have hd : PolyBounded size (fun a : JacobiInput => a.1) := PolyBounded.self.mono fun a => by
    simp only [size, encJacobiInput, length_encPair, encUnary_apply, List.length_replicate]
    omega
  have hp : PolyBounded size (fun a : JacobiInput => a.2.2.2.1) := PolyBounded.self.mono fun a => by
    simp only [size, encJacobiInput, length_encPair, encUnary_apply, List.length_replicate]
    omega
  have hN : PolyBounded size (fun a : JacobiInput => a.2.2.2.2) := PolyBounded.self.mono fun a => by
    simp only [size, encJacobiInput, length_encPair, encUnary_apply, List.length_replicate]
    omega
  have hb : PolyBounded size (fun a : JacobiInput => (encRows a.2.1).length + (encRat 0).length) :=
    (show PolyBounded size (fun a => (encRows a.2.1).length) from PolyBounded.self.mono fun a => by
      simp only [size, encJacobiInput, length_encPair]
      omega).add (PolyBounded.const _)
  let H := ((PolyBounded.const 2 : PolyBounded size (fun _ => 2)).mul hp).add (PolyBounded.const 1)
  let hFirst := ((hd.pow 2).mul hb).add ((PolyBounded.const 2).mul (H.mul hN))
  let hSecond := ((PolyBounded.const 2 : PolyBounded size (fun _ => 2)).mul hd).add hb
  let hCoord := (((PolyBounded.const 3).mul hFirst).add ((PolyBounded.const 2).mul hSecond)).add (PolyBounded.const 6)
  let hRow := hd.mul (((PolyBounded.const 2).mul hCoord).add (PolyBounded.const 1))
  let hMatrix := hd.mul (((PolyBounded.const 2).mul hRow).add (PolyBounded.const 1))
  exact (((PolyBounded.const 3).mul hMatrix).add (PolyBounded.const 1))

theorem jacobiRows_polyTime :
    ComputableInPolyTime (fun a : JacobiInput => jacobiRows a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)
      encJacobiInput encJacobiRows := by
  refine ComputableInPolyTime.iterateWith (par := jacobiParams) (count := fun a => a.2.2.2.2)
    (init := jacobiInit) (step := jacobiStepRows) (encPar := encJacobiParams)
    ?_ ?_ ?_ jacobiStepRows_polyTime loopCap_polyBounded ?_
  · unfold jacobiParams encJacobiInput encJacobiParams
    fun_prop
  · unfold encJacobiInput
    fun_prop
  · unfold jacobiInit encJacobiInput encJacobiRows
    fun_prop
  · intro a v hv
    let A := matrixOfRows a.1 a.2.1
    let b := (encRows a.2.1).length + (encRat 0).length
    let p := a.2.2.2.1
    let N := a.2.2.2.2
    let τ := a.2.2.1
    change (encJacobiRows (jacobiRows a.1 a.2.1 τ p v)).length ≤ _
    rw [jacobiRows_eq]
    have h1 := length_rowsOf_le (jacobiState A τ p v).1 (fun i j =>
      (jacobiState_matrix_coordinateBits A τ p v b (inputMatrixBits_le a.2.1 a.1) i j).trans
        (coordinateCap_mul hv))
    have h2 := length_rowsOf_le (jacobiState A τ p v).2 (fun i j =>
      (jacobiState_frame_coordinateBits A τ p v i j).trans (frameBits_le_cap a.1 p N b v hv))
    have h1' : (encRows (rowsOf (jacobiState A τ p v).1)).length ≤ matrixCap a.1 (coordinateCap a.1 p N b) := h1
    have h2' : (encRows (rowsOf (jacobiState A τ p v).2)).length ≤ matrixCap a.1 (coordinateCap a.1 p N b) := h2
    change (encPair encRows encRows _).length ≤ _
    rw [length_encPair]
    change 2 * (encRows (rowsOf (jacobiState A τ p v).1)).length + 1 +
      (encRows (rowsOf (jacobiState A τ p v).2)).length ≤ 3 * matrixCap a.1 (coordinateCap a.1 p N b) + 1
    omega

@[fun_prop] private theorem dyadicBudget_polyTime' {A : Type} {encA : A ↪ List Bool}
    {q : A → ℚ} (hq : ComputableInPolyTime q encA encRat) :
    ComputableInPolyTime (fun a => dyadicBudget (q a)) encA encUnary := by
  have h := ComputableInPolyTime.unary_sub'
    ((ComputableInPolyTime.encoding_length encIntBin).comp (ComputableInPolyTime.rat_num.comp hq))
    (ComputableInPolyTime.const 1)
  refine h.of_enc_eq fun a => congrArg encUnary ?_
  change dyadicBudget (q a) = (encIntBin (q a).num).length - 1
  rw [length_encIntBin]
  simp [dyadicBudget]

abbrev SpectralInput := ℕ × (Rows × (ℚ × ℕ))
abbrev encSpectralInput : SpectralInput ↪ List Bool := encPair encUnary (encPair encRows (encPair encRat encUnary))

def packJacobiInput (a : SpectralInput) : JacobiInput :=
  let (d, A, error, _) := a
  let B := 1 + squareEnergyRows d A
  let τ := error / (d : ℚ)
  let precision := dyadicBudget (64 * B / τ)
  let rounds := dyadicBudget (B ^ 2 / error ^ 2)
  (d, A, τ, precision, d ^ 2 * rounds)

private theorem packJacobiInput_polyTime : ComputableInPolyTime packJacobiInput encSpectralInput encJacobiInput := by
  have hd : ComputableInPolyTime (fun a : SpectralInput => a.1) encSpectralInput encUnary := by
    unfold encSpectralInput
    fun_prop
  have hcast : ComputableInPolyTime (fun a : SpectralInput => (a.1 : ℚ)) encSpectralInput encRat :=
    ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hd)
  have hR : ComputableInPolyTime (fun a : SpectralInput => a.2.1) encSpectralInput encRows := by
    unfold encSpectralInput
    fun_prop
  have he : ComputableInPolyTime (fun a : SpectralInput => a.2.2.1) encSpectralInput encRat := by
    unfold encSpectralInput
    fun_prop
  have hB := (ComputableInPolyTime.const 1).rat_add' (squareEnergyRows_polyTime hd hR)
  have hτ := he.rat_div' hcast
  have hp : ComputableInPolyTime (fun a : SpectralInput =>
      dyadicBudget (64 * (1 + squareEnergyRows a.1 a.2.1) / (a.2.2.1 / (a.1 : ℚ)))) encSpectralInput
      encUnary := by
    apply dyadicBudget_polyTime'
    exact ((ComputableInPolyTime.const 64).rat_mul' hB).rat_div' hτ
  have hn : ComputableInPolyTime (fun a : SpectralInput =>
      a.1 ^ 2 * dyadicBudget ((1 + squareEnergyRows a.1 a.2.1) ^ 2 / a.2.2.1 ^ 2))
      encSpectralInput encUnary := by
    apply ComputableInPolyTime.unary_mul' ((ComputableInPolyTime.unary_pow 2).comp hd)
    apply dyadicBudget_polyTime'
    exact (hB.rat_pow' (ComputableInPolyTime.const 2)).rat_div' (he.rat_pow' (ComputableInPolyTime.const 2))
  exact hd.prod (hR.prod (hτ.prod (hp.prod hn)))

def diagonalizeRows (d : ℕ) (R : Rows) (error : ℚ) : JacobiRows :=
  let a := packJacobiInput (d, R, error, 0)
  jacobiRows a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2

theorem diagonalizeRows_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (error : ℚ) :
    diagonalizeRows d (rowsOf A) error =
      (rowsOf (rationalDiagonalize A error).1, rowsOf (rationalDiagonalize A error).2) := by
  simp only [diagonalizeRows, packJacobiInput, jacobiRows_eq, matrixOfRows_rowsOf, squareEnergyRows_eq,
    rationalDiagonalize]

private theorem diagonalizeRows_polyTime :
    ComputableInPolyTime (fun a : SpectralInput => diagonalizeRows a.1 a.2.1 a.2.2.1)
      encSpectralInput encJacobiRows :=
  jacobiRows_polyTime.comp packJacobiInput_polyTime

def diagonalRowsIndices (d : ℕ) (X : Rows) (r : ℕ) : List ℕ :=
  ((List.range d).mergeSort fun i j => decide (atEntry X j j ≤ atEntry X i i)).take r

private theorem diagonalRowsIndices_eq {d : ℕ} (X : Matrix (Fin d) (Fin d) ℚ) (r : ℕ) :
    diagonalRowsIndices d (rowsOf X) r = (topDiagonalIndices X r).map Fin.val := by
  unfold diagonalRowsIndices topDiagonalIndices
  rw [List.map_take]
  congr 1
  rw [List.map_mergeSort (s := fun i j => decide (atEntry (rowsOf X) j j ≤ atEntry (rowsOf X) i i))
    (by intros; simp only [atEntry_rowsOf])]
  simp only [show (List.finRange d).map Fin.val = List.range d by simp]

abbrev SelectColumnsInput := ℕ × (Rows × (Rows × ℕ))
abbrev encSelectColumnsInput : SelectColumnsInput ↪ List Bool :=
  encPair encUnary (encPair encRows (encPair encRows encUnary))

private theorem diagonalRowsIndices_polyTime :
    ComputableInPolyTime (fun a : SelectColumnsInput => diagonalRowsIndices a.1 a.2.1 a.2.2.2)
      encSelectColumnsInput (encList encUnary) := by
  unfold diagonalRowsIndices
  apply ComputableInPolyTime.listTakeWithInput ?_ (by unfold encSelectColumnsInput; fun_prop)
  let r (a : SelectColumnsInput) (i j : ℕ) := atEntry a.2.1 j j ≤ atEntry a.2.1 i i
  apply ComputableInPolyTime.mergeSortWithInput (r := r) (by unfold encSelectColumnsInput; fun_prop)
    ?_ (fun _ _ _ _ hab hbc => le_trans hbc hab) (fun _ _ _ => le_total _ _)
  unfold encCapturedComparison encSelectColumnsInput r
  polytime

def columnsRows (d : ℕ) (X U : Rows) (r : ℕ) : Rows :=
  (diagonalRowsIndices d X r).map fun j => (List.range d).map fun i => atEntry U i j

theorem columnsRows_eq {d : ℕ} (X U : Matrix (Fin d) (Fin d) ℚ) (r : ℕ) :
    columnsRows d (rowsOf X) (rowsOf U) r = projectionColumns (U.submatrix id (topDiagonalIndex X r)) := by
  unfold columnsRows projectionColumns
  rw [diagonalRowsIndices_eq, List.map_map]
  apply List.ext_getElem
  · simp [topDiagonalIndices_length]
  · intro i hi hi'
    simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply, Matrix.submatrix_apply, id_eq]
    rw [← ofFn_val]
    congr 1
    funext a
    simp only [atEntry_rowsOf]
    rfl

private theorem columnsRows_polyTime :
    ComputableInPolyTime (fun a : SelectColumnsInput => columnsRows a.1 a.2.1 a.2.2.1 a.2.2.2)
      encSelectColumnsInput encRows := by
  unfold columnsRows encRows
  apply ComputableInPolyTime.mapWithInput (encA := encUnary) diagonalRowsIndices_polyTime
  apply ComputableInPolyTime.mapWithInput (encA := encUnary) (by unfold encSelectColumnsInput; fun_prop)
  unfold encSelectColumnsInput
  polytime

def spectralColumnsRows (d : ℕ) (A : Rows) (error : ℚ) (r : ℕ) : Rows :=
  let (X, U) := diagonalizeRows d A error
  columnsRows d X U r

theorem spectralColumnsRows_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (error : ℚ) (r : ℕ) :
    spectralColumnsRows d (rowsOf A) error r = projectionColumns (rationalSpectralColumns A error r) := by
  simp only [spectralColumnsRows, diagonalizeRows_eq, rationalSpectralColumns, columnsRows_eq]

theorem spectralColumnsRows_polyTime :
    ComputableInPolyTime (fun a : SpectralInput => spectralColumnsRows a.1 a.2.1 a.2.2.1 a.2.2.2)
      encSpectralInput encRows := by
  have hpack : ComputableInPolyTime (fun a : SpectralInput => (a.1, (diagonalizeRows a.1 a.2.1 a.2.2.1).1,
      (diagonalizeRows a.1 a.2.1 a.2.2.1).2, a.2.2.2)) encSpectralInput encSelectColumnsInput := by
    refine ComputableInPolyTime.prod (by unfold encSpectralInput; fun_prop) (ComputableInPolyTime.prod
      diagonalizeRows_polyTime.fst' (ComputableInPolyTime.prod diagonalizeRows_polyTime.snd' ?_))
    unfold encSpectralInput
    fun_prop
  exact columnsRows_polyTime.comp hpack

end ListDecoding.SpectralDecode
