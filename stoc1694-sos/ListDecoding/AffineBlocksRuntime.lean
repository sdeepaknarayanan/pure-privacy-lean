module

public import ListDecoding.CertificateProgram
public import ListDecoding.AffineSolverRuntime

/-!
# Bit complexity of the affine block interface

The constant matrix and every coefficient matrix are supplied as rational rows. Matrix
widths and the number of moment coordinates use unary encodings.
-/

@[expose] public section

open Turing.MultiTapeTM MaxCut.TM

namespace ListDecoding

abbrev AffineBlockRows := ℕ × (Output × List Output)

abbrev encAffineBlockRows : AffineBlockRows ↪ List Bool :=
  encPair encUnary (encPair (encList (encList encRat)) (encList (encList (encList encRat))))

def affineBlockRows {n : ℕ} (B : SizedBlock n) : AffineBlockRows :=
  (B.1, List.ofFn (fun i => List.ofFn (B.2.constant i)),
    List.ofFn (fun r => List.ofFn (fun i => List.ofFn (B.2.linear r i))))

def affineConstantAt (B : AffineBlockRows) (i j : ℕ) : ℚ :=
  ((B.2.1.getD i []).getD j 0)

def affineLinearAt (B : AffineBlockRows) (r i j : ℕ) : ℚ :=
  (((B.2.2.getD r []).getD i []).getD j 0)

@[simp] theorem affineConstantAt_affineBlockRows {n : ℕ} (B : SizedBlock n) (i j : Fin B.1) :
    affineConstantAt (affineBlockRows B) i j = B.2.constant i j := by
  unfold affineConstantAt affineBlockRows
  rw [getD_ofFn_val, getD_ofFn_val]

@[simp] theorem affineLinearAt_affineBlockRows {n : ℕ} (B : SizedBlock n)
    (r : Fin n) (i j : Fin B.1) :
    affineLinearAt (affineBlockRows B) r i j = B.2.linear r i j := by
  unfold affineLinearAt affineBlockRows
  rw [getD_ofFn_val, getD_ofFn_val, getD_ofFn_val]

def affineRowsWidth (B : List AffineBlockRows) : ℕ :=
  (B.map Prod.fst).foldl max 1

@[simp] theorem affineRowsWidth_map {n : ℕ} (B : List (SizedBlock n)) :
    affineRowsWidth (B.map affineBlockRows) = affineBlockWidth B := by
  unfold affineRowsWidth affineBlockWidth
  simp only [List.foldl_map, affineBlockRows]

theorem affineRowsWidth_polyTime :
    ComputableInPolyTime affineRowsWidth (encList encAffineBlockRows) encUnary :=
  (ComputableInPolyTime.unary_foldl_max 1).comp
    (ComputableInPolyTime.map
      (ComputableInPolyTime.fst encUnary (encPair encOutput (encList encOutput))))

def affineRowsRadius (n : ℕ) (R : ℚ) (blocks : List AffineBlockRows) : ℚ :=
  1 + R ^ 2 + (blocks.map fun A => ((List.range A.1).map fun i =>
    |affineConstantAt A i i| + R * ((List.range n).map fun r => |affineLinearAt A r i i|).sum).sum).sum

@[simp] theorem affineRowsRadius_map {n : ℕ} (R : ℚ) (B : List (SizedBlock n)) :
    affineRowsRadius n R (B.map affineBlockRows) = liftBallBound R B := by
  unfold affineRowsRadius liftBallBound
  simp only [List.map_map, Function.comp_def]
  congr 2
  apply List.map_congr_left
  intro A _
  obtain ⟨k, A⟩ := A
  change (((List.range k).map fun i => _).sum : ℚ) = _
  rw [← map_finRange]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [← map_finRange]
  simp only [affineConstantAt_affineBlockRows, affineLinearAt_affineBlockRows]

def affineRowsEntry (n count width : ℕ) (A : AffineBlockRows) (b i j : ℕ) :
    SoS.Solver.RawPoly :=
  let m := liftSize n count width
  let const := if i < A.1 ∧ j < A.1 then affineConstantAt A i j else 0
  let linear := fun r => if r < n ∧ i < A.1 ∧ j < A.1 then affineLinearAt A r i j else 0
  let factor := fun u k => n + (k + width * u + width * width * b)
  (zerosL m, const) ::
    ((List.range m).map (fun r => (expPairL m r m, linear r)) ++
      (List.range width).map fun k => (expPairL m (factor i k) (factor j k), (-1 : ℚ)))

def affineRowsResiduals (n width : ℕ) (B : List AffineBlockRows) :
    List SoS.Solver.RawPoly :=
  let count := B.length
  (List.range count).flatMap fun b => (List.range width).flatMap fun i =>
    (List.range width).map fun j => affineRowsEntry n count width (B.getD b (0, [], [])) b i j

private theorem unaryExp_asPair {m : ℕ} (r : Fin m) :
    List.ofFn (fun j : Fin m => if j = r then 1 else 0) = expPairL m r m := by
  unfold expPairL
  rw [← map_finRange, ← List.ofFn_eq_map]
  apply congrArg List.ofFn
  funext j
  have h : ¬ (j.val = m) := by omega
  simp [Fin.ext_iff, h]

private theorem liftCoefficient_asNat {n blocks width : ℕ} (A : Fin blocks → AffineBlock n width)
    (b : Fin blocks) (i j : Fin width) (r : Fin (liftSize n blocks width)) :
    liftCoefficient A b i j r = if h : r.val < n then (A b).linear ⟨r.val, h⟩ i j else 0 := by
  by_cases hr : r.val < n
  · let v : Fin n := ⟨r.val, hr⟩
    have hh : r = liftMoment (blocks := blocks) (size := width) v := Fin.ext rfl
    rw [show liftCoefficient A b i j r = liftCoefficient A b i j
      (liftIndex (Sum.inl v)) by rw [liftIndex_left, ← hh]]
    rw [liftCoefficient, Equiv.symm_apply_apply, dite_eq_left hr]
  · rw [dite_eq_right hr]
    unfold liftCoefficient
    cases hh : liftIndex.symm r with
    | inl v =>
      have hrv := congrArg (liftIndex (n := n) (blocks := blocks) (size := width)) hh
      rw [Equiv.apply_symm_apply, liftIndex_left] at hrv
      apply False.elim
      apply hr
      rw [hrv]
      exact v.isLt
    | inr => rfl

private theorem affineRowsEntry_eq {n blocks width : ℕ} (A : Fin blocks → SizedBlock n)
    (b : Fin blocks) (i j : Fin width) :
    affineRowsEntry n blocks width (affineBlockRows (A b)) b i j =
      liftEntry (fun b => padAffineBlock width (A b)) b i j := by
  let m := liftSize n blocks width
  let P := fun b => padAffineBlock width (A b)
  have hconst : (if i.val < (A b).1 ∧ j.val < (A b).1 then
      affineConstantAt (affineBlockRows (A b)) i j else 0) = (P b).constant i j := by
    change _ = if hi : i.val < (A b).1 then
      if hj : j.val < (A b).1 then (A b).2.constant ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0
    by_cases hi : i.val < (A b).1 <;> by_cases hj : j.val < (A b).1
    · rw [ite_eq_left ⟨hi, hj⟩, dite_eq_left hi, dite_eq_left hj]
      exact affineConstantAt_affineBlockRows (A b) ⟨i.val, hi⟩ ⟨j.val, hj⟩
    · simp [hi, hj]
    · simp [hi]
    · simp [hi]
  have hlin (r : Fin m) : (if r.val < n ∧ i.val < (A b).1 ∧ j.val < (A b).1 then
      affineLinearAt (affineBlockRows (A b)) r i j else 0) = liftCoefficient P b i j r := by
    rw [liftCoefficient_asNat]
    change _ = if hr : r.val < n then
      if hi : i.val < (A b).1 then
        if hj : j.val < (A b).1 then (A b).2.linear ⟨r.val, hr⟩ ⟨i.val, hi⟩ ⟨j.val, hj⟩
        else 0 else 0 else 0
    by_cases hr : r.val < n <;> by_cases hi : i.val < (A b).1 <;> by_cases hj : j.val < (A b).1
    · rw [ite_eq_left ⟨hr, hi, hj⟩, dite_eq_left hr, dite_eq_left hi, dite_eq_left hj]
      exact affineLinearAt_affineBlockRows (A b) ⟨r.val, hr⟩ ⟨i.val, hi⟩ ⟨j.val, hj⟩
    all_goals simp [hr, hi, hj]
  unfold affineRowsEntry liftEntry SolverLift.rawGramResidual MaxCut.rawTerm
  dsimp only
  simp only [ofFn_zeros, List.map_map, Function.comp_def]
  refine congrArg₂ List.cons (Prod.ext rfl hconst) ?_
  apply congrArg₂ List.append
  · rw [← map_finRange]
    apply List.map_congr_left
    intro r _
    exact Prod.ext (unaryExp_asPair r).symm (hlin r)
  · rw [← map_finRange]
    apply List.map_congr_left
    intro v _
    rw [ofFn_expPair]
    rfl

@[simp] theorem affineRowsResiduals_map {n : ℕ} (width : ℕ) (B : List (SizedBlock n)) :
    affineRowsResiduals n width (B.map affineBlockRows) =
      liftResiduals (fun b : Fin B.length => padAffineBlock width B[b.val]) := by
  unfold affineRowsResiduals liftResiduals
  simp only [List.length_map]
  rw [← flatMap_finRange]
  apply List.flatMap_congr
  intro b _
  rw [← flatMap_finRange]
  apply List.flatMap_congr
  intro i _
  rw [← map_finRange]
  apply List.map_congr_left
  intro j _
  have hb : b.val < (B.map affineBlockRows).length := by simp
  rw [List.getD_eq_getElem _ _ hb, List.getElem_map]
  exact affineRowsEntry_eq (fun b : Fin B.length => B[b.val]) b i j

private theorem absRat_polyTime :
    ComputableInPolyTime (fun q : ℚ => |q|) encRat encRat := by
  have h := ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.rat_le' (ComputableInPolyTime.const 0) ComputableInPolyTime.id')
    ComputableInPolyTime.id' ComputableInPolyTime.rat_neg
  refine h.of_enc_eq fun q => congrArg encRat ?_
  by_cases hq : 0 ≤ q
  · rw [abs_of_nonneg hq, ite_eq_left hq]
  · rw [abs_of_neg (lt_of_not_ge hq), ite_eq_right hq]

private theorem absRat_polyTime' {A : Type} {encA : A ↪ List Bool} {f : A → ℚ}
    (hf : ComputableInPolyTime f encA encRat) :
    ComputableInPolyTime (fun a => |f a|) encA encRat := absRat_polyTime.comp hf

attribute [local fun_prop] absRat_polyTime'

private theorem affineConstantAt_polyTime' {A : Type} {encA : A ↪ List Bool}
    {B : A → AffineBlockRows} {i j : A → ℕ}
    (hB : ComputableInPolyTime B encA encAffineBlockRows)
    (hi : ComputableInPolyTime i encA encUnary) (hj : ComputableInPolyTime j encA encUnary) :
    ComputableInPolyTime (fun a => affineConstantAt (B a) (i a) (j a)) encA encRat := by
  unfold affineConstantAt
  have hrows : ComputableInPolyTime (fun a => (B a).2.1) encA (encList (encList encRat)) :=
    hB.snd'.fst'
  exact ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.listGetDWithInput hrows hi []) hj 0

private theorem affineLinearAt_polyTime' {A : Type} {encA : A ↪ List Bool}
    {B : A → AffineBlockRows} {r i j : A → ℕ}
    (hB : ComputableInPolyTime B encA encAffineBlockRows) (hr : ComputableInPolyTime r encA encUnary)
    (hi : ComputableInPolyTime i encA encUnary) (hj : ComputableInPolyTime j encA encUnary) :
    ComputableInPolyTime (fun a => affineLinearAt (B a) (r a) (i a) (j a)) encA encRat := by
  unfold affineLinearAt
  have hrows : ComputableInPolyTime (fun a => (B a).2.2) encA (encList (encList (encList encRat))) :=
    hB.snd'.snd'
  exact ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.listGetDWithInput hrows hr []) hi []) hj 0

attribute [local fun_prop] affineConstantAt_polyTime' affineLinearAt_polyTime'

/-- The solver radius is computed from the padded dimension and the unpadded diagonal terms. -/
theorem affineRowsRadius_polyTime :
    ComputableInPolyTime (fun p : ℕ × (ℚ × List AffineBlockRows) => affineRowsRadius p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encRat (encList encAffineBlockRows))) encRat := by
  unfold affineRowsRadius
  apply ComputableInPolyTime.rat_add'
  · polytime
  · apply ratSum_polyTime'
    apply ComputableInPolyTime.mapWithInput
    · fun_prop
    · apply ratSum_polyTime'
      apply ComputableInPolyTime.mapWithInput
      · exact ComputableInPolyTime.range.comp
          ((ComputableInPolyTime.fst encUnary (encPair encOutput (encList encOutput))).comp
            (ComputableInPolyTime.snd (encPair encUnary (encPair encRat (encList encAffineBlockRows)))
              encAffineBlockRows))
      · apply ComputableInPolyTime.rat_add'
        · apply absRat_polyTime'
          exact affineConstantAt_polyTime' (by fun_prop) (by fun_prop) (by fun_prop)
        · apply ComputableInPolyTime.rat_mul' (by fun_prop)
          apply ratSum_polyTime'
          apply ComputableInPolyTime.mapWithInput
          · fun_prop
          · apply absRat_polyTime'
            exact affineLinearAt_polyTime' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

attribute [local fun_prop] MaxCut.TM.expPairL_polyTime' MaxCut.TM.zerosL_polyTime'

private theorem affineRowsEntry_polyTime :
    ComputableInPolyTime (fun p : ℕ × (ℕ × (ℕ × (AffineBlockRows × (ℕ × (ℕ × ℕ))))) =>
      affineRowsEntry p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
      (encPair encUnary (encPair encUnary (encPair encUnary
        (encPair encAffineBlockRows (encPair encUnary (encPair encUnary encUnary)))))) encRP := by
  unfold affineRowsEntry liftSize
  dsimp only
  apply ComputableInPolyTime.cons'
  · apply ComputableInPolyTime.prod
    · polytime
    · apply ComputableInPolyTime.ite_decide
      · exact ComputableInPolyTime.decide_and
          (ComputableInPolyTime.unary_lt' (by fun_prop) (by unfold encAffineBlockRows; fun_prop))
          (ComputableInPolyTime.unary_lt' (by fun_prop) (by unfold encAffineBlockRows; fun_prop))
      · exact affineConstantAt_polyTime' (by fun_prop) (by fun_prop) (by fun_prop)
      · exact ComputableInPolyTime.const 0
  · apply ComputableInPolyTime.listAppend'
    · apply ComputableInPolyTime.mapWithInput
      · polytime
      · apply ComputableInPolyTime.prod
        · polytime
        · apply ComputableInPolyTime.ite_decide
          · exact ComputableInPolyTime.decide_and
              (ComputableInPolyTime.unary_lt' (by fun_prop) (by fun_prop))
              (ComputableInPolyTime.decide_and
                (ComputableInPolyTime.unary_lt' (by fun_prop) (by unfold encAffineBlockRows; fun_prop))
                (ComputableInPolyTime.unary_lt' (by fun_prop) (by unfold encAffineBlockRows; fun_prop)))
          · exact affineLinearAt_polyTime' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
          · exact ComputableInPolyTime.const 0
    · polytime

private theorem affineRowsEntry_polyTime' {A : Type} {encA : A ↪ List Bool}
    {n count width b i j : A → ℕ} {blk : A → AffineBlockRows}
    (hn : ComputableInPolyTime n encA encUnary)
    (hcnt : ComputableInPolyTime count encA encUnary)
    (hw : ComputableInPolyTime width encA encUnary)
    (hblk : ComputableInPolyTime blk encA encAffineBlockRows)
    (hb : ComputableInPolyTime b encA encUnary)
    (hi : ComputableInPolyTime i encA encUnary)
    (hj : ComputableInPolyTime j encA encUnary) :
    ComputableInPolyTime (fun a => affineRowsEntry (n a) (count a) (width a) (blk a)
      (b a) (i a) (j a)) encA encRP :=
  affineRowsEntry_polyTime.comp (hn.prod (hcnt.prod (hw.prod (hblk.prod (hb.prod (hi.prod hj))))))

attribute [local fun_prop] affineRowsEntry_polyTime'

/-- Build the list of affine Gram residuals of the original program. -/
theorem affineRowsResiduals_polyTime :
    ComputableInPolyTime (fun p : ℕ × (ℕ × List AffineBlockRows) =>
      affineRowsResiduals p.1 p.2.1 p.2.2) (encPair encUnary (encPair encUnary
        (encList encAffineBlockRows))) (encList encRP) := by
  unfold affineRowsResiduals
  dsimp only
  apply ComputableInPolyTime.flatMapWithInput
  · polytime
  · apply ComputableInPolyTime.flatMapWithInput
    · polytime
    · apply ComputableInPolyTime.mapWithInput
      · polytime
      · apply affineRowsEntry_polyTime'
        · fun_prop
        · polytime
        · fun_prop
        · exact ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) (0, [], [])
        · fun_prop
        · fun_prop
        · fun_prop

/-- Solve the exact affine program from explicit rational rows and read its first moments. -/
def solveAffineBlocksRows (solve : SoS.Solver.Input → SoS.Solver.Output)
    (n : ℕ) (radius tolerance : ℚ) (B : List AffineBlockRows) : Option (List ℚ) := do
  let width := affineRowsWidth B
  let m := liftSize n B.length width
  let out ← SolverLift.testLifted solve m (affineRowsRadius n radius B)
    (affineRowsResiduals n width B) (tolerance / width)
  return (List.range n).map fun i => SolverLift.evalRawMoments m out
    (RawCertificate.indeterminate m i)

theorem solveAffineBlocksRows_eq (solve : SoS.Solver.Input → SoS.Solver.Output)
    {n : ℕ} (radius tolerance : ℚ) (B : List (SizedBlock n)) :
    solveAffineBlocksRows solve n radius tolerance (B.map affineBlockRows) =
      (solveAffineBlocks solve radius tolerance B).map List.ofFn := by
  unfold solveAffineBlocksRows solveAffineBlocks
  simp only [affineRowsWidth_map, List.length_map, affineRowsRadius_map, affineRowsResiduals_map,
    testAffine]
  cases SolverLift.testLifted solve (liftSize n B.length (affineBlockWidth B))
    (liftBallBound radius B) (liftResiduals (fun b : Fin B.length =>
      padAffineBlock (affineBlockWidth B) B[b.val])) (tolerance / affineBlockWidth B) with
  | none => rfl
  | some out =>
    change some ((List.range n).map fun i => SolverLift.evalRawMoments _ out
      (RawCertificate.indeterminate _ i)) = some (List.ofFn fun i =>
        SolverLift.evalRawMoments _ out (RawCertificate.indeterminate _ i.val))
    rw [← map_finRange, ← List.ofFn_eq_map]

private abbrev affineRowsInput : (ℕ × (ℚ × (ℚ × List AffineBlockRows))) ↪ List Bool :=
  encPair encUnary (encPair encRat (encPair encRat (encList encAffineBlockRows)))

/-- The lifted solve and first-moment readout have a joint polynomial-time certificate. -/
theorem solveAffineBlocksRows_polyTime {C : ℕ} (hC : 1 ≤ C)
    {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolver : ComputableInTimeAndSpace solve SoS.Solver.encInput SoS.Solver.encOutput
      (SoS.Solver.timeBound C) (fun x => SoS.Solver.timeBound C x + (SoS.Solver.encInput x).length)) :
    ComputableInPolyTime (fun p : ℕ × (ℚ × (ℚ × List AffineBlockRows)) =>
      solveAffineBlocksRows solve p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary (encPair encRat (encPair encRat (encList encAffineBlockRows))))
      (encOption (encList encRat)) := by
  let B (p : ℕ × (ℚ × (ℚ × List AffineBlockRows))) := p.2.2.2
  let width p := affineRowsWidth (B p)
  let m (p : ℕ × (ℚ × (ℚ × List AffineBlockRows))) := liftSize p.1 (B p).length (width p)
  have hw : ComputableInPolyTime width affineRowsInput encUnary :=
    affineRowsWidth_polyTime.comp (by unfold B affineRowsInput; fun_prop)
  have hm : ComputableInPolyTime m affineRowsInput encUnary := by
    unfold m liftSize B
    polytime
  have ht : ComputableInPolyTime
      (fun p : ℕ × (ℚ × (ℚ × List AffineBlockRows)) =>
        SolverLift.testLifted solve (m p) (affineRowsRadius p.1 p.2.1 (B p))
          (affineRowsResiduals p.1 (width p) (B p)) (p.2.2.1 / (width p : ℚ)))
      affineRowsInput (encOption encRP) := by
    refine (testLifted_polyTime hC hsolver).comp
      (g := fun (p : ℕ × (ℚ × (ℚ × List AffineBlockRows))) =>
        (m p, affineRowsRadius p.1 p.2.1 (B p), affineRowsResiduals p.1 (width p) (B p),
          p.2.2.1 / (width p : ℚ))) ?_
    have hB : ComputableInPolyTime B affineRowsInput (encList encAffineBlockRows) := by
      unfold B affineRowsInput
      fun_prop
    exact hm.prod
      ((affineRowsRadius_polyTime.comp ((by fun_prop : ComputableInPolyTime Prod.fst
        affineRowsInput encUnary).prod ((by fun_prop : ComputableInPolyTime
          (fun p : ℕ × (ℚ × (ℚ × List AffineBlockRows)) => p.2.1) affineRowsInput encRat).prod hB))).prod
        ((affineRowsResiduals_polyTime.comp ((by fun_prop : ComputableInPolyTime Prod.fst
          affineRowsInput encUnary).prod (hw.prod hB))).prod (by polytime)))
  have hindeterminate {A : Type} {encA : A ↪ List Bool} {d i : A → ℕ}
      (hd : ComputableInPolyTime d encA encUnary) (hi : ComputableInPolyTime i encA encUnary) :
      ComputableInPolyTime (fun a => RawCertificate.indeterminate (d a) (i a)) encA encRP := by
    unfold RawCertificate.indeterminate
    polytime
  have heval {A : Type} {encA : A ↪ List Bool} {d : A → ℕ} {o g : A → SoS.Solver.RawPoly}
      (hd : ComputableInPolyTime d encA encUnary) (ho : ComputableInPolyTime o encA encRP)
      (hg : ComputableInPolyTime g encA encRP) :
      ComputableInPolyTime (fun a => SolverLift.evalRawMoments (d a) (o a) (g a)) encA encRat :=
    evalRawMoments_polyTime.comp (hd.prod (ho.prod hg))
  refine (ht.optionElimWithInput (encC := encOption (encList encRat))
    (body := fun p out => some ((List.range p.1).map fun i =>
      SolverLift.evalRawMoments (m p) out (RawCertificate.indeterminate (m p) i)))
    (ComputableInPolyTime.const none) ?_).of_enc_eq ?_
  · apply (ComputableInPolyTime.optionSome (encList encRat)).comp
    apply ComputableInPolyTime.mapWithInput
    · unfold affineRowsInput
      fun_prop
    · apply heval
      · exact hm.comp
          ((ComputableInPolyTime.fst affineRowsInput encRP).comp
            (ComputableInPolyTime.fst (encPair affineRowsInput encRP) encUnary))
      · fun_prop
      · exact hindeterminate
          (hm.comp ((ComputableInPolyTime.fst affineRowsInput encRP).comp
            (ComputableInPolyTime.fst (encPair affineRowsInput encRP) encUnary))) (by fun_prop)
  · intro p
    unfold solveAffineBlocksRows
    dsimp only [m, width, B]
    cases SolverLift.testLifted solve (liftSize p.1 p.2.2.2.length (affineRowsWidth p.2.2.2))
      (affineRowsRadius p.1 p.2.1 p.2.2.2) (affineRowsResiduals p.1 (affineRowsWidth p.2.2.2) p.2.2.2)
      (p.2.2.1 / affineRowsWidth p.2.2.2) <;> rfl

end ListDecoding
