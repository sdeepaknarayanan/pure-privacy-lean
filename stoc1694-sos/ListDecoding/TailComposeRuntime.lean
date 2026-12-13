module

public import ListDecoding.FiniteStagesRuntime
public import ListDecoding.PartitionRuntime
public import ListDecoding.BlockReadoutRuntime
public import ListDecoding.AggregationRoundsRuntime
public import MaxCut.TM.Prim

/-! The block indexing, public tape splitting and final column lift of A.80. -/

@[expose] public section

open Turing.MultiTapeTM
open scoped Matrix

namespace ListDecoding

theorem coinBlocks_polyTime {A : Type} {encA : A ↪ List Bool}
    {width slots : A → ℕ} {tape : A → List Bool}
    (hwidth : ComputableInPolyTime width encA encUnary)
    (hslots : ComputableInPolyTime slots encA encUnary)
    (htape : ComputableInPolyTime tape encA encBits) :
    ComputableInPolyTime (fun a => coinBlocks (width a) (slots a) (tape a))
      encA (encList encBits) := by
  let fst := ComputableInPolyTime.fst encA encUnary
  let snd := ComputableInPolyTime.snd encA encUnary
  have hi : ComputableInPolyTime (fun a => List.range (slots a)) encA (encList encUnary) := by polytime
  have hw := hwidth.comp fst
  have h := ComputableInPolyTime.mapWithInput (f := fun a i => ((tape a).drop (i * width a)).take (width a))
    hi (ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput (htape.comp fst) (ComputableInPolyTime.unary_mul' snd hw)) hw)
  refine h.of_enc_eq fun a => ?_
  rw [coinBlocks_eq_ofFn]
  exact congrArg (encList encBits) (MaxCut.TM.ofFn_val (slots a)
    (fun i => ((tape a).drop (i * width a)).take (width a)))

theorem decodeSlices_eq_map (decode : ℕ → Output → Output) (read : ℕ → List ℚ)
    (start : ℕ) (slices : List (List ℕ)) :
    decodeSlices decode read start slices =
      ((List.range slices.length).map fun i => decode (start + i) ((slices.getD i []).map read)).flatten := by
  induction slices generalizing start with
  | nil => rfl
  | cons block rest ih =>
    rw [decodeSlices, ih (start + 1), List.length_cons]
    rw [List.range_succ_eq_map, List.map_cons, List.flatten_cons]
    simp only [List.getD_cons_zero, Nat.add_zero]
    congr 1
    rw [List.map_map]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, List.getD_cons_succ]
    congr 1
    omega

theorem decodeSlices_polyTime {A : Type} {encA : A ↪ List Bool}
    {decode : A → ℕ → Output → Output} {read : A → ℕ → List ℚ}
    {start : A → ℕ} {slices : A → List (List ℕ)}
    (hdecode : ComputableInPolyTime (fun p : (A × ℕ) × Output => decode p.1.1 p.1.2 p.2)
      (encPair (encPair encA encUnary) encOutput) encOutput)
    (hread : ComputableInPolyTime (fun p : A × ℕ => read p.1 p.2)
      (encPair encA encUnary) (encList encRat))
    (hstart : ComputableInPolyTime start encA encUnary)
    (hslices : ComputableInPolyTime slices encA (encList (encList encUnary))) :
    ComputableInPolyTime (fun a => decodeSlices (decode a) (read a) (start a) (slices a)) encA encOutput := by
  let code := encPair encA encUnary
  let fst := ComputableInPolyTime.fst encA encUnary
  let snd := ComputableInPolyTime.snd encA encUnary
  let e := encList encUnary
  have hi : ComputableInPolyTime (fun a => List.range (slices a).length) encA (encList encUnary) := by polytime
  have hs : ComputableInPolyTime (fun a : A × ℕ => (slices a.1).getD a.2 []) code e := by
    exact ComputableInPolyTime.listGetDWithInput (hslices.comp fst) snd []
  have hRows : ComputableInPolyTime (fun a : A × ℕ => ((slices a.1).getD a.2 []).map (read a.1))
      code encOutput := by
    apply ComputableInPolyTime.mapWithInput hs
    exact hread.comp ((fst.comp (ComputableInPolyTime.fst code encUnary)).prod (ComputableInPolyTime.snd code encUnary))
  have hIndex := ComputableInPolyTime.unary_add' (hstart.comp fst) snd
  have hOne := hdecode.comp ((fst.prod hIndex).prod hRows)
  have h := (ComputableInPolyTime.flatten (encList encRat)).comp
    (ComputableInPolyTime.mapWithInput (f := fun a i =>
      decode a (start a + i) (((slices a).getD i []).map (read a))) hi hOne)
  exact h.of_enc_eq fun a => congrArg encOutput (decodeSlices_eq_map (decode a) (read a) (start a) (slices a))

/-- One matrix-vector lift using the exact column encoding. -/
def liftColumnsRow (d q : ℕ) (columns : Output) (center : List ℚ) : List ℚ :=
  (List.range d).map fun i =>
    ((List.range q).map fun j => ((columns.getD j []).getD i 0) * center.getD j 0).sum

theorem liftColumnsRow_eq {d q : ℕ} (columns : Output) (center : List ℚ) :
    liftColumnsRow d q columns center = liftStageCenter (projectionOfColumns d q columns) center := by
  unfold liftColumnsRow liftStageCenter
  rw [show (List.range d).map (fun i =>
      ((List.range q).map fun j => ((columns.getD j []).getD i 0) * center.getD j 0).sum) =
    List.ofFn (fun i : Fin d =>
      ((List.range q).map fun j => ((columns.getD j []).getD i.val 0) * center.getD j 0).sum) from
      (MaxCut.TM.ofFn_val _ _).symm]
  apply congrArg List.ofFn
  funext i
  change _ = ∑ j : Fin q, ((columns.getD j.val []).getD i.val 0) * center.getD j.val 0
  rw [← MaxCut.TM.ofFn_val, List.sum_ofFn]

theorem liftColumnsRow_polyTime {A : Type} {encA : A ↪ List Bool}
    {d q : A → ℕ} {columns : A → Output} {center : A → List ℚ}
    (hd : ComputableInPolyTime d encA encUnary)
    (hq : ComputableInPolyTime q encA encUnary)
    (hColumns : ComputableInPolyTime columns encA encOutput)
    (hCenter : ComputableInPolyTime center encA (encList encRat)) :
    ComputableInPolyTime (fun a => liftColumnsRow (d a) (q a) (columns a) (center a))
      encA (encList encRat) := by
  let e := encPair encA encUnary
  let f := encPair e encUnary
  let fst := ComputableInPolyTime.fst encA encUnary
  let snd := ComputableInPolyTime.snd encA encUnary
  have hRowIndices : ComputableInPolyTime (fun a => List.range (d a)) encA (encList encUnary) := by polytime
  have hColIndices : ComputableInPolyTime (fun a : A × ℕ => List.range (q a.1)) e (encList encUnary) := by
    have h := hq.comp fst
    polytime
  have hPair := ComputableInPolyTime.fst e encUnary
  have hj := ComputableInPolyTime.snd e encUnary
  have ha := fst.comp hPair
  have hi := snd.comp hPair
  have hCols := hColumns.comp ha
  have hCl : ComputableInPolyTime (fun p : (A × ℕ) × ℕ => (columns p.1.1).getD p.2 [])
      f (encList encRat) :=
    ComputableInPolyTime.listGetDWithInput hCols hj []
  have hX := ComputableInPolyTime.listGetDWithInput hCl hi 0
  have hC := ComputableInPolyTime.listGetDWithInput (hCenter.comp ha) hj 0
  have hProd : ComputableInPolyTime (fun p : (A × ℕ) × ℕ =>
      ((columns p.1.1).getD p.2 []).getD p.1.2 0 * (center p.1.1).getD p.2 0) f encRat :=
    ComputableInPolyTime.rat_mul' hX hC
  exact ComputableInPolyTime.mapWithInput hRowIndices (MaxCut.TM.ratSum_polyTime'
    (ComputableInPolyTime.mapWithInput hColIndices hProd))

end ListDecoding
