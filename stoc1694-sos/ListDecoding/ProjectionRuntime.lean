module

public import ListDecoding.FiniteStages
public import MaxCut.TM.Prim

/-!
# Bit complexity of recordwise projection

The column matrix is represented as a list of rational columns. The ambient dimension is
unary, while all coordinates use the frozen binary rational encoding.
-/

@[expose] public section

open Turing.MultiTapeTM
open scoped Matrix

namespace ListDecoding

/-- Read two rational rows up to a public dimension, filling missing coordinates with zero. -/
def recordDot (d : ℕ) (u x : List ℚ) : ℚ :=
  ((List.range d).map fun i => u.getD i 0 * x.getD i 0).sum

/-- Project a record into the supplied columns and replace it by zero if it is out of range. -/
def projectedRecord (d : ℕ) (Rbar : ℚ) (columns : Output) (x : List ℚ) : List ℚ :=
  let y := columns.map fun col => recordDot d col x
  if (y.map fun a => a ^ 2).sum ≤ Rbar ^ 2 then y else List.replicate y.length 0

/-- The raw-column implementation agrees with the record step used in `finiteAfterProjection`. -/
theorem projectedRecord_eq {d q : ℕ} (U : Matrix (Fin d) (Fin q) ℚ)
    (Rbar : ℚ) (x : List ℚ) :
    projectedRecord d Rbar (List.ofFn fun j => List.ofFn fun i => U i j) x =
      List.ofFn (clipPoint Rbar (Uᵀ *ᵥ listPoint d x)) := by
  have hdot (j : Fin q) :
      recordDot d (List.ofFn fun i => U i j) x = (Uᵀ *ᵥ listPoint d x) j := by
    let col : Fin d → ℚ := fun i => U i j
    let product : ℕ → ℚ := fun i => (List.ofFn col).getD i 0 * x.getD i 0
    change ((List.range d).map product).sum = ∑ i : Fin d, col i * x.getD i 0
    have hlist : (List.range d).map product =
        List.ofFn (fun i : Fin d => col i * x.getD i 0) := by
      apply List.ext_getElem (by simp)
      intro i hi hi'
      have hcol : i < (List.ofFn col).length := by simpa using hi'
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, product,
        List.getD_eq_getElem _ _ hcol]
    rw [hlist, List.sum_ofFn]
  let y := Uᵀ *ᵥ listPoint d x
  have hy : (List.ofFn fun j => List.ofFn fun i => U i j).map
      (fun col => recordDot d col x) = List.ofFn y := by
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    exact funext hdot
  have hySq : ((List.ofFn y).map fun a => a ^ 2).sum = rationalNormSq y := by
    rw [List.map_ofFn]
    rfl
  change projectedRecord d Rbar (List.ofFn fun j => List.ofFn fun i => U i j) x =
    List.ofFn (clipPoint Rbar y)
  unfold projectedRecord clipPoint
  rw [hy]
  dsimp only
  rw [hySq]
  by_cases h : rationalNormSq y ≤ Rbar ^ 2
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    change List.replicate (List.ofFn y).length 0 = List.ofFn (fun _ : Fin q => (0 : ℚ))
    rw [List.length_ofFn, List.ofFn_const]

/-- The rational dot product has polynomial bit complexity, including intermediate sums. -/
theorem recordDot_polyTime :
    ComputableInPolyTime (fun p : ℕ × (List ℚ × List ℚ) => recordDot p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair (encList encRat) (encList encRat))) encRat := by
  unfold recordDot
  polytime

abbrev encRecordProjectionInput :
    (ℕ × (ℚ × (Output × List ℚ))) ↪ List Bool :=
  encPair encUnary (encPair encRat (encPair encOutput (encList encRat)))

/-- Record projection and clipping are polynomial in the padded input and column list. -/
theorem projectedRecord_polyTime :
    ComputableInPolyTime
      (fun p : ℕ × (ℚ × (Output × List ℚ)) => projectedRecord p.1 p.2.1 p.2.2.1 p.2.2.2)
      encRecordProjectionInput (encList encRat) := by
  let y (p : ℕ × (ℚ × (Output × List ℚ))) :=
    p.2.2.1.map fun col => recordDot p.1 col p.2.2.2
  have hy : ComputableInPolyTime y encRecordProjectionInput (encList encRat) := by
    unfold y
    apply ComputableInPolyTime.mapWithInput
    · exact (ComputableInPolyTime.fst encOutput (encList encRat)).comp (by fun_prop)
    · refine recordDot_polyTime.comp
        (g := fun (p : (ℕ × (ℚ × (Output × List ℚ))) × List ℚ) => (p.1.1, p.2, p.1.2.2.2)) ?_
      unfold encRecordProjectionInput encOutput
      fun_prop
  change ComputableInPolyTime
    (fun p => if ((y p).map fun a => a ^ 2).sum ≤ p.2.1 ^ 2 then y p
      else List.replicate (y p).length 0) _ _
  polytime

/-- Project every record independently with the same public column matrix. -/
theorem projectRecords_polyTime :
    ComputableInPolyTime
      (fun p : ℕ × (ℚ × (Output × Output)) =>
        p.2.2.2.map fun x => projectedRecord p.1 p.2.1 p.2.2.1 x)
      (encPair encUnary (encPair encRat (encPair encOutput encOutput))) encOutput := by
  change ComputableInPolyTime
    (fun p : ℕ × (ℚ × (Output × Output)) =>
      p.2.2.2.map fun x => projectedRecord p.1 p.2.1 p.2.2.1 x)
    (encPair encUnary (encPair encRat (encPair encOutput (encList (encList encRat)))))
    (encList (encList encRat))
  apply ComputableInPolyTime.mapWithInput
  · unfold encOutput
    fun_prop
  · refine projectedRecord_polyTime.comp
      (g := fun (p : (ℕ × (ℚ × (Output × Output))) × List ℚ) =>
        (p.1.1, p.1.2.1, p.1.2.2.1, p.2)) ?_
    unfold encOutput encRecordProjectionInput
    fun_prop

end ListDecoding
