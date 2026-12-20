module

public import ListDecoding.BlockReadout
public import ListDecoding.RadialProjectionRuntime
public import MaxCut.TM.Prim
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives

/-! Polynomial bit time for the exact rational table and categorical block readout. -/

@[expose] public section

open Turing.MultiTapeTM
open SBM1694FiniteWalk PurePrivacy1694.SBM

namespace ListDecoding

abbrev MomentRows := List (ℚ × List ℚ)
abbrev encWeightedRow : (ℚ × List ℚ) ↪ List Bool := encPair encRat (encList encRat)
abbrev encMomentRows : MomentRows ↪ List Bool := encList encWeightedRow

def packMomentRows {n d : ℕ} (M : BlockMoments n d) : MomentRows :=
  List.ofFn fun i => (M.weight i, List.ofFn (M.numerator i))

def rationalCandidateRows (threshold R τ : ℚ) (M : MomentRows) : MomentRows :=
  (M.filter fun r => decide (threshold ≤ r.1)).map fun r =>
    (r.1, rationalRadialProjectionList R τ (r.2.map (· / r.1)))

theorem rationalCandidateRows_eq {n d : ℕ} (M : BlockMoments n d) (threshold R τ : ℚ) :
    rationalCandidateRows threshold R τ (packMomentRows M) =
      (blockCandidateTable M threshold R τ).map fun r => (r.1, List.ofFn r.2) := by
  unfold rationalCandidateRows packMomentRows blockCandidateTable
  have hFn : List.ofFn (fun i : Fin n => (M.weight i, List.ofFn (M.numerator i))) =
      (List.finRange n).map fun i => (M.weight i, List.ofFn (M.numerator i)) := by
    rw [List.finRange, List.map_ofFn]
    rfl
  rw [hFn, List.filter_map, List.map_map, List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, List.map_ofFn, rationalRadialProjectionList_eq]
  rfl

/-- The distinguished atom takes the unused categorical probability of the block readout. -/
def drawRationalRows (d width : ℕ) (table : MomentRows) (bits : List Bool) : List ℚ :=
  let rest := table.drop 1
  let total := (table.map Prod.fst).sum
  let lower := rest.map fun r => r.1 / total
  let idx := MaxCut.TM.drawL table.length (MaxCut.TM.pickIdx width lower bits)
  (table.getD idx (0, List.replicate d 0)).2

theorem drawRationalRows_eq {d : ℕ} (width : ℕ) (table : List (ℚ × QPoint d)) (bits : List Bool) :
    drawRationalRows d width (table.map fun r => (r.1, List.ofFn r.2)) bits =
      List.ofFn (drawFromCandidateTable width table bits) := by
  cases table with
  | nil =>
    change List.replicate d 0 = List.ofFn (fun _ : Fin d => (0 : ℚ))
    exact (List.ofFn_const _ _).symm
  | cons r other =>
    let w (i : Fin other.length) := other[i.val].1
    let pack (v : ℚ × QPoint d) := (v.1, List.ofFn v.2)
    let p := categoricalLower r.1 w
    have hLower : List.ofFn p =
        (other.map pack).map (fun z => z.1 / (r.1 + (other.map Prod.fst).sum)) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        have hSum : List.ofFn w = other.map Prod.fst := by
          apply List.ext_getElem
          · simp
          · intro j hj1 hj2
            simp only [List.getElem_ofFn, List.getElem_map, w]
        simp only [List.getElem_ofFn, List.getElem_map, pack, p, categoricalLower, categoricalTotal, w]
        rw [hSum]
    unfold drawRationalRows drawFromCandidateTable finiteCategorical
    simp only [List.map_cons, List.drop_succ_cons, List.drop_zero, List.length_cons, List.length_map, List.sum_cons]
    change ((_ :: other.map pack).getD (MaxCut.TM.drawL (other.length + 1)
      (MaxCut.TM.pickIdx width ((other.map pack).map
        (fun z => z.1 / (r.1 + ((other.map pack).map Prod.fst).sum))) bits)) (0, List.replicate d 0)).2 =
      List.ofFn (match MaxCut.pick width p (MaxCut.blockOf width bits) with
        | none => r.2
        | some i => other[i.val].2)
    have hMap : (other.map pack).map Prod.fst = other.map Prod.fst := by rw [List.map_map]; rfl
    rw [hMap, ← hLower, MaxCut.TM.pick_eq]
    unfold MaxCut.TM.drawL optionIndex
    simp only [Nat.add_sub_cancel]
    split_ifs with h
    · rw [List.getD_cons_succ]
      have hi : MaxCut.TM.pickIdx width (List.ofFn p) bits < (other.map pack).length := by simpa using h
      rw [List.getD_eq_getElem _ _ hi, List.getElem_map]
    · rfl

/-- Identical candidate table, exact bit slices and exact fallback for any solver result. -/
def blockReadoutRows (d : ℕ) (M : Option MomentRows) (threshold R τ : ℚ)
    (slots width : ℕ) (coins : List Bool) : Output :=
  let table := rationalCandidateRows threshold R τ (M.getD [])
  (List.range slots).map fun i =>
    drawRationalRows d width table ((coins.drop (i * width)).take width)

theorem blockReadoutRows_eq {n d : ℕ} (M : Option (BlockMoments n d))
    (threshold R τ : ℚ) (slots width : ℕ) (coins : List Bool) :
    blockReadoutRows d (M.map packMomentRows) threshold R τ slots width coins =
      blockReadout M threshold R τ slots width coins := by
  have h : rationalCandidateRows threshold R τ ((M.map packMomentRows).getD []) =
      ((M.map fun moments => blockCandidateTable moments threshold R τ).getD []).map
        (fun r => (r.1, List.ofFn r.2)) := by
    cases M with
    | none => rfl
    | some m => exact rationalCandidateRows_eq m _ _ _
  unfold blockReadoutRows blockReadout
  rw [h]
  dsimp only
  let table := (M.map (fun moments => blockCandidateTable moments threshold R τ)).getD []
  let get (i : ℕ) := List.ofFn (drawFromCandidateTable width table ((coins.drop (i * width)).take width))
  change _ = List.ofFn (fun i : Fin slots => get i.val)
  rw [MaxCut.TM.ofFn_val slots get]
  apply List.map_congr_left
  intro i _
  exact drawRationalRows_eq _ _ _

theorem rationalCandidateRows_polyTime {A : Type} {encA : A ↪ List Bool}
    {threshold R τ : A → ℚ} {M : A → MomentRows}
    (ht : ComputableInPolyTime threshold encA encRat) (hR : ComputableInPolyTime R encA encRat)
    (hτ : ComputableInPolyTime τ encA encRat) (hM : ComputableInPolyTime M encA encMomentRows) :
    ComputableInPolyTime (fun a => rationalCandidateRows (threshold a) (R a) (τ a) (M a))
      encA encMomentRows := by
  let e := encPair encA encWeightedRow
  let input := ComputableInPolyTime.fst encA encWeightedRow
  let row := ComputableInPolyTime.snd encA encWeightedRow
  have hw := (ComputableInPolyTime.fst encRat (encList encRat)).comp row
  have hz := (ComputableInPolyTime.snd encRat (encList encRat)).comp row
  have hFilter : ComputableInPolyTime
      (fun a => (M a).filter fun r => decide (threshold a ≤ r.1)) encA encMomentRows :=
    ComputableInPolyTime.filterWithInput hM (ComputableInPolyTime.rat_le' (ht.comp input) hw)
  have hDiv : ComputableInPolyTime (fun z : A × (ℚ × List ℚ) => z.2.2.map (· / z.2.1))
      e (encList encRat) :=
    ComputableInPolyTime.mapWithInput hz (ComputableInPolyTime.rat_div'
      (ComputableInPolyTime.snd e encRat) (hw.comp (ComputableInPolyTime.fst e encRat)))
  have hProj := rationalRadialProjectionList_polyTime.comp ((hR.comp input).prod ((hτ.comp input).prod hDiv))
  exact ComputableInPolyTime.mapWithInput hFilter (hw.prod hProj)

theorem drawRationalRows_polyTime {A : Type} {encA : A ↪ List Bool}
    {d width : A → ℕ} {table : A → MomentRows} {bits : A → List Bool}
    (hd : ComputableInPolyTime d encA encUnary) (hw : ComputableInPolyTime width encA encUnary)
    (hTable : ComputableInPolyTime table encA encMomentRows) (hBits : ComputableInPolyTime bits encA encBits) :
    ComputableInPolyTime (fun a => drawRationalRows (d a) (width a) (table a) (bits a))
      encA (encList encRat) := by
  have hWeights := (ComputableInPolyTime.map (ComputableInPolyTime.fst encRat (encList encRat))).comp hTable
  have hTotal := MaxCut.TM.ratSum_polyTime' hWeights
  have hRest : ComputableInPolyTime (fun a => (table a).drop 1) encA encMomentRows := by
    unfold encMomentRows
    polytime
  have hLower : ComputableInPolyTime
      (fun a => ((table a).drop 1).map fun r => r.1 / ((table a).map Prod.fst).sum) encA (encList encRat) :=
    ComputableInPolyTime.mapWithInput hRest (ComputableInPolyTime.rat_div'
      ((ComputableInPolyTime.fst encRat (encList encRat)).comp (ComputableInPolyTime.snd encA encWeightedRow))
      (hTotal.comp (ComputableInPolyTime.fst encA encWeightedRow)))
  have hLen : ComputableInPolyTime (fun a => (table a).length) encA encUnary := by
    unfold encMomentRows at hTable
    polytime
  have hIdx := MaxCut.TM.drawL_polyTime' hLen (MaxCut.TM.pickIdx_polyTime' hw hLower hBits)
  have hZero := ComputableInPolyTime.replicate hd (ComputableInPolyTime.const (encOut := encRat) 0)
  have hDefault := (ComputableInPolyTime.const (encOut := encRat) 0).prod hZero
  have hSelected := (ComputableInPolyTime.getElem? hTable hIdx).optionElimWithInput (body := fun _ row => row) hDefault
    (ComputableInPolyTime.snd encA encWeightedRow)
  refine ((ComputableInPolyTime.snd encRat (encList encRat)).comp hSelected).of_enc_eq fun a => ?_
  unfold drawRationalRows List.getD
  dsimp only [Function.comp_apply]
  let j := MaxCut.TM.drawL (table a).length (MaxCut.TM.pickIdx (width a)
    (((table a).drop 1).map fun r => r.1 / ((table a).map Prod.fst).sum) (bits a))
  change (encList encRat) ((table a)[j]?.getD (0, List.replicate (d a) 0)).2 =
    (encList encRat) ((table a)[j]?.elim (0, List.replicate (d a) 0) id).2
  cases (table a)[j]? <;> rfl

theorem blockReadoutRows_polyTime {A : Type} {encA : A ↪ List Bool}
    {d slots width : A → ℕ} {M : A → Option MomentRows} {threshold R τ : A → ℚ} {coins : A → List Bool}
    (hd : ComputableInPolyTime d encA encUnary)
    (hslots : ComputableInPolyTime slots encA encUnary) (hw : ComputableInPolyTime width encA encUnary)
    (hM : ComputableInPolyTime M encA (encOption encMomentRows))
    (ht : ComputableInPolyTime threshold encA encRat)
    (hR : ComputableInPolyTime R encA encRat) (hτ : ComputableInPolyTime τ encA encRat)
    (hcoins : ComputableInPolyTime coins encA encBits) :
    ComputableInPolyTime (fun a => blockReadoutRows (d a) (M a) (threshold a) (R a) (τ a)
      (slots a) (width a) (coins a)) encA (encList (encList encRat)) := by
  have hRead := hM.optionElimWithInput (body := fun _ row => row) (ComputableInPolyTime.const (encOut := encMomentRows) [])
    (ComputableInPolyTime.snd encA encMomentRows)
  have hRead' : ComputableInPolyTime (fun a => (M a).getD []) encA encMomentRows :=
    hRead.of_enc_eq fun a => by cases M a <;> rfl
  have hTable := rationalCandidateRows_polyTime ht hR hτ hRead'
  have hRange : ComputableInPolyTime (fun a => List.range (slots a)) encA (encList encUnary) := by polytime
  let hA := ComputableInPolyTime.fst encA encUnary
  let hi := ComputableInPolyTime.snd encA encUnary
  have hWidth := hw.comp hA
  have hBits : ComputableInPolyTime
      (fun a : A × ℕ => ((coins a.1).drop (a.2 * width a.1)).take (width a.1))
      (encPair encA encUnary) encBits :=
    ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.bitsDropWithInput
      (hcoins.comp hA) (ComputableInPolyTime.unary_mul' hi hWidth)) hWidth
  exact ComputableInPolyTime.mapWithInput hRange
    (drawRationalRows_polyTime (hd.comp hA) hWidth (hTable.comp hA) hBits)

end ListDecoding
