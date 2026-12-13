import Solutions.PolyEliminationStep
import Solutions.PolyEliminationBounds
import Solutions.PolyListOps

set_option autoImplicit false

/-!
# Back-substitution of the symmetric elimination

The runtime vector is an ordered list of rational coordinates. The dot product
uses a left sum whose state length is bounded by the remaining input bits and
the height of the current partial sum.
-/

namespace PurePrivacy1694.PolyElimination

open Polynomial
open PolyComputable
open PolyRational (citedCodec)

private abbrev dotCodec := vecCodec.prod vecCodec
abbrev backCodec := (Codec.list pivotCodec).prod vecCodec

private abbrev sumCodec := vecCodec.prod citedCodec

private def sumStep (s : List ℚ × ℚ) : List ℚ × ℚ :=
  bif s.1.isEmpty then s else (s.1.tail, s.2 + s.1.headD 0)

private theorem poly_sumStep : PolyComputable sumCodec sumCodec sumStep :=
  cond (list_isEmpty.comp fst) id
    ((list_tail.comp fst).pair (PolyRational.poly_rat_add.comp (snd.pair ((list_headD 0).comp fst))))

private theorem sumStep_iterate (l : List ℚ) (a : ℚ) :
    sumStep^[l.length] (l, a) = ([], a + l.sum) := by
  induction l generalizing a with
  | nil => simp
  | cons q l ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    simp only [sumStep, List.isEmpty_cons, cond_false, List.tail_cons, List.headD_cons]
    rw [ih]
    simp [add_assoc]

private def sumPotential (s : List ℚ × ℚ) : ℕ :=
  (vecCodec.encode s.1).length + Elim.ratHeight s.2

private theorem sumPotential_step (s : List ℚ × ℚ) :
    sumPotential (sumStep s) ≤ sumPotential s := by
  rcases s with ⟨_ | ⟨q, l⟩, a⟩
  · exact le_rfl
  · have h := Elim.ratHeight_add a q
    have hq := Elim.ratHeight_le_ratSize q
    simp only [vecCodec, sumPotential, sumStep, List.isEmpty_cons, cond_false, List.tail_cons,
      List.headD_cons, Codec.list_encode_cons, List.length_cons, bitPair_length,
      PolyRational.citedCodec_length]
    unfold Elim.ratSize at hq
    omega

private theorem sumCodec_length_le (s : List ℚ × ℚ) :
    (sumCodec.encode s).length ≤ (4 * X + 4 : Polynomial ℕ).eval (sumPotential s) := by
  have h := Elim.ratSize_le_two_ratHeight s.2
  simp only [sumCodec, Codec.prod_encode_length, PolyRational.citedCodec_length,
    sumPotential, eval_add, eval_mul, eval_X, eval_ofNat, Elim.ratSize] at h ⊢
  omega

private theorem sumPotential_le (s : List ℚ × ℚ) :
    sumPotential s ≤ (sumCodec.encode s).length := by
  have h := Elim.ratHeight_le_ratSize s.2
  simp only [sumCodec, Codec.prod_encode_length, PolyRational.citedCodec_length,
    sumPotential, Elim.ratSize] at h ⊢
  omega

/-- Exact sum of an encoded rational list in polynomial bit time. -/
theorem poly_list_sumRat : PolyComputable vecCodec citedCodec List.sum := by
  have h : PolyComputable sumCodec sumCodec (fun s => ([], s.2 + s.1.sum)) :=
    poly_sumStep.iterate_fixed_of_potential X (4 * X + 4) sumPotential
      sumPotential_step sumCodec_length_le sumPotential_le (fun s => by
        have h := Codec.list_encode_length citedCodec s.1
        refine ⟨s.1.length, ?_, sumStep_iterate s.1 s.2, rfl⟩
        simp only [eval_X, sumCodec, Codec.prod_encode_length, vecCodec]
        omega)
  exact (snd.comp (h.comp (id.pair (const 0)))).congr (fun l => zero_add l.sum)

/-- Read each coordinate by index, using zero beyond the end of a short vector. -/
def runtimeDot (row y : List ℚ) : ℚ :=
  (row.mapIdx (fun i a => a * (y[i]?.getD 0))).sum

private theorem runtimeDot_ofFn {n : ℕ} (row y : Fin n → ℚ) :
    runtimeDot (List.ofFn row) (List.ofFn y) = ∑ j, row j * y j := by
  have h : (List.ofFn row).mapIdx (fun i a => a * ((List.ofFn y)[i]?.getD 0)) =
      List.ofFn (fun j => row j * y j) := by
    apply List.ext_getElem (by simp)
    intro i hl hr
    have hy : i < (List.ofFn y).length := by simpa using hr
    simp only [List.getElem_mapIdx, List.getElem_ofFn, List.getElem?_eq_getElem hy, Option.getD_some]
  rw [runtimeDot, h, List.sum_ofFn]

private theorem ofFn_update {n : ℕ} (y : Fin n → ℚ) (i : Fin n) (a : ℚ) :
    (List.ofFn y).set i.val a = List.ofFn (Function.update y i a) := by
  apply List.ext_getElem (by simp)
  intro j hj hk
  by_cases h : j = i.val
  · subst j
    simp [List.getElem_ofFn]
  · have hn : (⟨j, by simpa using hk⟩ : Fin n) ≠ i := fun he => h (congrArg Fin.val he)
    simp [Ne.symm h, List.getElem_ofFn, Function.update_of_ne hn]

private theorem poly_runtimeDot : PolyComputable dotCodec citedCodec
    (fun s : List ℚ × List ℚ => runtimeDot s.1 s.2) := by
  let elementCodec := vecCodec.prod (Codec.nat.prod citedCodec)
  have readCoord : PolyComputable elementCodec citedCodec
      (fun s : List ℚ × ℕ × ℚ => s.1[s.2.1]?.getD 0) :=
    (list_getD 0).comp (fst.pair (fst.comp snd))
  have mult : PolyComputable elementCodec citedCodec
      (fun s : List ℚ × ℕ × ℚ => s.2.2 * (s.1[s.2.1]?.getD 0)) :=
    PolyRational.poly_rat_mul.comp ((snd.comp snd).pair readCoord)
  exact poly_list_sumRat.comp ((list_mapWithIndex mult).comp (snd.pair fst))

/-- Apply one stored pivot record to a runtime witness vector. -/
def runtimeExtend (p : RuntimePivot) (y : List ℚ) : List ℚ :=
  y.set p.1 (-(runtimeDot p.2.2 y) / p.2.1)

theorem runtimeExtend_encode {n : ℕ} (p : Elim.Pivot n) (y : Fin n → ℚ) :
    runtimeExtend (encodePivot p) (encodeVec y) = encodeVec (Elim.extend p y) := by
  change (List.ofFn y).set p.idx.val (-(runtimeDot (List.ofFn p.row) (List.ofFn y)) / p.val) =
    List.ofFn (Function.update y p.idx (-(∑ j, p.row j * y j) / p.val))
  rw [runtimeDot_ofFn, ofFn_update]

private theorem poly_runtimeExtend :
    PolyComputable (pivotCodec.prod vecCodec) vecCodec
      (fun s : RuntimePivot × List ℚ => runtimeExtend s.1 s.2) := by
  let input := pivotCodec.prod vecCodec
  have index : PolyComputable input Codec.nat (fun s => s.1.1) := fst.comp fst
  have value : PolyComputable input citedCodec (fun s => s.1.2.1) := fst.comp (snd.comp fst)
  have row : PolyComputable input vecCodec (fun s => s.1.2.2) := snd.comp (snd.comp fst)
  have dot := poly_runtimeDot.comp (row.pair snd)
  have negative : PolyComputable input citedCodec
      (fun s => -(runtimeDot s.1.2.2 s.2)) :=
    (PolyRational.poly_rat_sub.comp ((const 0).pair dot)).congr (fun _ => zero_sub _)
  exact list_set.comp (snd.pair (index.pair (PolyRational.poly_rat_div.comp (negative.pair value))))

/-- A back-substitution step processes one pivot record, or holds the result. -/
def backStep (s : List RuntimePivot × List ℚ) : List RuntimePivot × List ℚ :=
  bif s.1.isEmpty then s else (s.1.tail, runtimeExtend (s.1.headD (0, 0, [])) s.2)

theorem poly_backStep : PolyComputable backCodec backCodec backStep :=
  cond (list_isEmpty.comp fst) id
    ((list_tail.comp fst).pair
      (poly_runtimeExtend.comp (((list_headD (0, 0, [])).comp fst).pair snd)))

/-- At each iteration the runtime vector agrees with canonical back-substitution
through the corresponding prefix of pivot records. -/
theorem backStep_prefix {n : ℕ} (p : List (Elim.Pivot n)) (y : Fin n → ℚ) (k : ℕ) :
    backStep^[k] (p.map encodePivot, encodeVec y) =
      ((p.drop k).map encodePivot, encodeVec (Elim.backSub (p.take k) y)) := by
  induction k generalizing p y with
  | zero => rfl
  | succ k ih =>
    cases p with
    | nil =>
      rw [Function.iterate_fixed (f := backStep) rfl]
      rfl
    | cons a p =>
      rw [Function.iterate_succ_apply]
      simp only [backStep, List.map_cons, List.isEmpty_cons, cond_false, List.tail_cons,
        List.headD_cons, runtimeExtend_encode, List.drop_succ_cons, List.take_succ_cons,
        Elim.backSub]
      exact ih p (Elim.extend a y)

/-- The list runner agrees with canonical back-substitution after all pivots. -/
theorem backStep_finish {n : ℕ} (p : List (Elim.Pivot n)) (y : Fin n → ℚ) :
    backStep^[p.length] (p.map encodePivot, encodeVec y) =
      ([], encodeVec (Elim.backSub p y)) := by
  simpa using backStep_prefix p y p.length

end PurePrivacy1694.PolyElimination
