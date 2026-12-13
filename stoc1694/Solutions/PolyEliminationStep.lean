import Solutions.KSEliminationBound
import Solutions.PolyRationalEncoding
import Solutions.PolyListOps

set_option autoImplicit false

/-!
# The forward step of rational symmetric elimination on lists

The finite indices of the original state are stored in increasing order.
The Boolean list records exactly which indices are still active.
-/

namespace PurePrivacy1694.PolyElimination

abbrev Grid := List (List ℚ)
abbrev RuntimePivot := ℕ × ℚ × List ℚ
abbrev RuntimeState := Grid × List Bool × List RuntimePivot
abbrev RuntimePhase := Bool × Bool × RuntimeState × List ℚ

abbrev vecCodec := Codec.list PolyRational.citedCodec
abbrev gridCodec := Codec.list vecCodec
abbrev pivotCodec :=
  Codec.nat.prod (PolyRational.citedCodec.prod vecCodec)
abbrev stateCodec :=
  gridCodec.prod ((Codec.list Codec.bool).prod (Codec.list pivotCodec))

/-- The list-based phase codec. The first two bits distinguish running,
positive semidefinite, and stopped phases. -/
def phaseCodec : Codec RuntimePhase :=
  Codec.bool.prod (Codec.bool.prod (stateCodec.prod vecCodec))

variable {N : ℕ}

def encodeVec (v : Fin N → ℚ) : List ℚ :=
  List.ofFn v

private theorem encodeVec_eq_map (v : Fin N → ℚ) :
    encodeVec v = (List.finRange N).map v := List.ofFn_eq_map

def encodeMatrix (A : Matrix (Fin N) (Fin N) ℚ) : Grid :=
  List.ofFn (fun i => encodeVec (A i))

private theorem encodeMatrix_eq_map (A : Matrix (Fin N) (Fin N) ℚ) :
    encodeMatrix A = (List.finRange N).map (fun i => encodeVec (A i)) := List.ofFn_eq_map

def encodePivot (p : Elim.Pivot N) : RuntimePivot :=
  (p.idx.val, p.val, encodeVec p.row)

def encodeState (s : Elim.State N) : RuntimeState :=
  (encodeMatrix s.A, List.ofFn (fun i => decide (i ∈ s.R)),
    s.pivots.map encodePivot)

def encodePhase : Elim.Phase N → RuntimePhase
  | .running s => (false, false, encodeState s, [])
  | .psd s => (true, false, encodeState s, [])
  | .stopped s y => (true, true, encodeState s, encodeVec y)

private def indices (s : RuntimeState) : List ℕ := List.range s.2.1.length

private def entry (s : RuntimeState) (i j : ℕ) : ℚ :=
  (s.1.getD i []).getD j 0

private def active (s : RuntimeState) (i : ℕ) : Bool :=
  s.2.1.getD i false

private def activeAfter (s : RuntimeState) (p i : ℕ) : Bool :=
  decide (i ≠ p ∧ active s i = true)

private def findNeg (s : RuntimeState) : Option ℕ :=
  (indices s).find? (fun i => decide (active s i = true ∧ entry s i i < 0))

private def findPos (s : RuntimeState) : Option ℕ :=
  (indices s).find? (fun i => decide (active s i = true ∧ 0 < entry s i i))

private def findOff (s : RuntimeState) : Option (ℕ × ℕ) :=
  (indices s ×ˢ indices s).find? (fun ij =>
    decide (active s ij.1 = true ∧ active s ij.2 = true ∧ ij.1 ≠ ij.2 ∧
      entry s ij.1 ij.2 ≠ 0))

private def pivot (s : RuntimeState) (p : ℕ) : RuntimeState :=
  ((indices s).map (fun i => (indices s).map (fun j =>
      if activeAfter s p i && activeAfter s p j then
        entry s i j - entry s i p * entry s p j / entry s p p
      else entry s i j)),
    (indices s).map (activeAfter s p),
    (p, entry s p p,
      (indices s).map (fun j => if activeAfter s p j then entry s p j else 0)) :: s.2.2)

private def unitVec (s : RuntimeState) (p : ℕ) : List ℚ :=
  (indices s).map (fun j => if j = p then 1 else 0)

private def twoWitness (s : RuntimeState) (i j : ℕ) : List ℚ :=
  (indices s).map (fun r =>
    if r = i then 1 else if r = j then (if 0 < entry s i j then -1 else 1) else 0)

/-- One exact forward elimination step on the list representation. -/
def runtimeStep (p : RuntimePhase) : RuntimePhase :=
  if p.1 then p else
    let s := p.2.2.1
    match findNeg s with
    | some i => (true, true, s, unitVec s i)
    | none =>
      match findPos s with
      | some i => (false, false, pivot s i, [])
      | none =>
        match findOff s with
        | some (i, j) => (true, true, s, twoWitness s i j)
        | none => (true, false, s, [])

private theorem getD_map_finRange {α : Type*} (f : Fin N → α) (i : Fin N) (d : α) :
    ((List.finRange N).map f).getD i.val d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

private theorem indices_encode (s : Elim.State N) :
    indices (encodeState s) = (List.finRange N).map Fin.val := by
  simp [indices, encodeState]

private theorem entry_encode (s : Elim.State N) (i j : Fin N) :
    entry (encodeState s) i.val j.val = s.A i j := by
  change ((encodeMatrix s.A).getD i.val []).getD j.val 0 = _
  rw [encodeMatrix_eq_map, getD_map_finRange, encodeVec_eq_map, getD_map_finRange]

private theorem active_encode (s : Elim.State N) (i : Fin N) :
    active (encodeState s) i.val = decide (i ∈ s.R) := by
  change (List.ofFn (fun j : Fin N => decide (j ∈ s.R))).getD i.val false = _
  rw [List.ofFn_eq_map, getD_map_finRange]

private theorem activeAfter_encode (s : Elim.State N) (p i : Fin N) :
    activeAfter (encodeState s) p.val i.val = decide (i ∈ s.R.erase p) := by
  simp [activeAfter, active_encode, Finset.mem_erase, Fin.val_inj]

private theorem findNeg_encode (s : Elim.State N) :
    findNeg (encodeState s) = (Elim.findNeg s).map Fin.val := by
  rw [findNeg, indices_encode, List.find?_map, Elim.findNeg]
  congr 1
  apply List.find?_congr
  intro i _
  simp [Function.comp_apply, active_encode, entry_encode]

private theorem findPos_encode (s : Elim.State N) :
    findPos (encodeState s) = (Elim.findPos s).map Fin.val := by
  rw [findPos, indices_encode, List.find?_map, Elim.findPos]
  congr 1
  apply List.find?_congr
  intro i _
  simp [Function.comp_apply, active_encode, entry_encode]

private def vals (ij : Fin N × Fin N) : ℕ × ℕ := (ij.1.val, ij.2.val)

private theorem product_map {α β γ δ : Type*} (f : α → β) (g : γ → δ)
    (xs : List α) (ys : List γ) :
    xs.map f ×ˢ ys.map g = (xs ×ˢ ys).map (fun ij => (f ij.1, g ij.2)) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, List.map_map, Function.comp_def]

private theorem findOff_encode (s : Elim.State N) :
    findOff (encodeState s) = (Elim.findOff s).map vals := by
  rw [findOff, indices_encode, product_map, List.find?_map, Elim.findOff]
  congr 1
  apply List.find?_congr
  intro ij _
  simp [Function.comp_apply, active_encode, entry_encode, Fin.val_inj]

private theorem pivot_encode (s : Elim.State N) (p : Fin N) :
    pivot (encodeState s) p.val = encodeState (Elim.pivotStep s p) := by
  have hGrid :
      (indices (encodeState s)).map (fun i => (indices (encodeState s)).map (fun j =>
        if activeAfter (encodeState s) p.val i && activeAfter (encodeState s) p.val j then
          entry (encodeState s) i j - entry (encodeState s) i p.val *
            entry (encodeState s) p.val j / entry (encodeState s) p.val p.val
        else entry (encodeState s) i j)) = encodeMatrix (Elim.pivotStep s p).A := by
    rw [indices_encode, List.map_map, encodeMatrix_eq_map]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, List.map_map, encodeVec_eq_map]
    apply List.map_congr_left
    intro j _
    simp [Function.comp_apply, activeAfter_encode, entry_encode, Elim.pivotStep, Matrix.of_apply]
  have hFlags : (indices (encodeState s)).map (activeAfter (encodeState s) p.val) =
      List.ofFn (fun i => decide (i ∈ (Elim.pivotStep s p).R)) := by
    rw [indices_encode, List.map_map, List.ofFn_eq_map]
    apply List.map_congr_left
    intro i _
    exact activeAfter_encode s p i
  have hRow :
      (indices (encodeState s)).map (fun j =>
        if activeAfter (encodeState s) p.val j then entry (encodeState s) p.val j else 0) =
      encodeVec (fun j => if j ∈ s.R.erase p then s.A p j else 0) := by
    rw [indices_encode, List.map_map, encodeVec_eq_map]
    apply List.map_congr_left
    intro j _
    simp [Function.comp_apply, activeAfter_encode, entry_encode]
  unfold pivot
  rw [hGrid, hFlags, hRow, entry_encode]
  rfl

private theorem unitVec_encode (s : Elim.State N) (i : Fin N) :
    unitVec (encodeState s) i.val = encodeVec (Elim.unitVec i) := by
  rw [unitVec, indices_encode, List.map_map, encodeVec_eq_map]
  apply List.map_congr_left
  intro j _
  simp [Function.comp_apply, Elim.unitVec, Fin.val_inj]

private theorem twoWitness_encode (s : Elim.State N) (i j : Fin N) :
    twoWitness (encodeState s) i.val j.val = encodeVec (Elim.twoWitness (s.A i j) i j) := by
  rw [twoWitness, indices_encode, List.map_map, encodeVec_eq_map]
  apply List.map_congr_left
  intro r _
  simp [Function.comp_apply, Elim.twoWitness, entry_encode, Fin.val_inj]

/-- The list-based step agrees with the canonical step on every phase. -/
theorem runtimeStep_encode (p : Elim.Phase N) :
    runtimeStep (encodePhase p) = encodePhase (Elim.step p) := by
  cases p with
  | psd s => rfl
  | stopped s y => rfl
  | running s =>
    simp only [encodePhase, runtimeStep, Bool.false_eq_true, if_false, Elim.step]
    rw [findNeg_encode]
    cases Elim.findNeg s with
    | some i => simpa [encodePhase] using unitVec_encode s i
    | none =>
      simp only [Option.map_none]
      rw [findPos_encode]
      cases Elim.findPos s with
      | some i => simpa [encodePhase] using pivot_encode s i
      | none =>
        simp only [Option.map_none]
        rw [findOff_encode]
        cases Elim.findOff s with
        | none => rfl
        | some ij =>
          rcases ij with ⟨i, j⟩
          simpa [vals, encodePhase] using twoWitness_encode s i j

/-! ### Cost of the forward step -/

open PolyComputable PolyRational Polynomial

private abbrev stateIndexCodec := stateCodec.prod Codec.nat
private abbrev indexPairCodec := Codec.nat.prod Codec.nat
private abbrev statePairCodec := stateCodec.prod indexPairCodec

private theorem boolIf {α β : Type*} {c : Codec α} {d : Codec β}
    {t : α → Bool} {f g : α → β}
    (ht : PolyComputable c Codec.bool t)
    (hf : PolyComputable c d f) (hg : PolyComputable c d g) :
    PolyComputable c d (fun a => if t a then f a else g a) :=
  (cond ht hf hg).congr (fun _ => Bool.cond_eq_ite ..)

private theorem and_pc {α : Type*} {c : Codec α} {f g : α → Bool}
    (hf : PolyComputable c Codec.bool f) (hg : PolyComputable c Codec.bool g) :
    PolyComputable c Codec.bool (fun a => f a && g a) :=
  (bool_fun₂ Bool.and).comp (hf.pair hg)

private theorem not_pc {α : Type*} {c : Codec α} {f : α → Bool}
    (hf : PolyComputable c Codec.bool f) :
    PolyComputable c Codec.bool (fun a => !f a) :=
  (bool_fun Bool.not).comp hf

private theorem natEq_pc : PolyComputable indexPairCodec Codec.bool
    (fun q : ℕ × ℕ => decide (q.1 = q.2)) :=
  (and_pc nat_le (nat_le.comp (snd.pair fst))).congr
    (fun q => by simp [le_antisymm_iff])

private theorem ratEq_pc : PolyComputable (citedCodec.prod citedCodec) Codec.bool
    (fun q : ℚ × ℚ => decide (q.1 = q.2)) :=
  (and_pc poly_rat_le (poly_rat_le.comp (snd.pair fst))).congr
    (fun q => by simp [le_antisymm_iff])

private theorem ratLt_pc : PolyComputable (citedCodec.prod citedCodec) Codec.bool
    (fun q : ℚ × ℚ => decide (q.1 < q.2)) :=
  (not_pc (poly_rat_le.comp (snd.pair fst))).congr (fun q => by
    by_cases h : q.1 < q.2
    · simp [h, not_le.mpr h]
    · simp [h, le_of_not_gt h])

private theorem getD_pc {α : Type*} {c : Codec α} (d : α) :
    PolyComputable ((Codec.list c).prod Codec.nat) c
      (fun x : List α × ℕ => x.1.getD x.2 d) :=
  (list_getD d).congr (fun _ => List.getD_eq_getElem?_getD.symm)

private theorem entry_pc : PolyComputable statePairCodec citedCodec
    (fun x : RuntimeState × (ℕ × ℕ) => entry x.1 x.2.1 x.2.2) :=
  (getD_pc 0).comp (((getD_pc []).comp ((fst.comp fst).pair (fst.comp snd))).pair
    (snd.comp snd))

private theorem active_pc : PolyComputable stateIndexCodec Codec.bool
    (fun x : RuntimeState × ℕ => active x.1 x.2) :=
  (getD_pc false).comp ((fst.comp (snd.comp fst)).pair snd)

private theorem activeAfter_pc : PolyComputable statePairCodec Codec.bool
    (fun x : RuntimeState × (ℕ × ℕ) => activeAfter x.1 x.2.1 x.2.2) := by
  have hne : PolyComputable statePairCodec Codec.bool
      (fun t => !decide (t.2.2 = t.2.1)) :=
    not_pc (natEq_pc.comp ((snd.comp snd).pair (fst.comp snd)))
  have hactive : PolyComputable statePairCodec Codec.bool
      (fun t => active t.1 t.2.2) :=
    active_pc.comp (fst.pair (snd.comp snd))
  exact (and_pc hne hactive).congr (fun _ => by simp [activeAfter])

private theorem indices_pc : PolyComputable stateCodec (Codec.list Codec.nat) indices :=
  list_range_length.comp (fst.comp snd)

private theorem mapCtx_pc {σ α β : Type*} {cσ : Codec σ} {cα : Codec α} {cβ : Codec β}
    {f : σ × α → β} (hf : PolyComputable (cσ.prod cα) cβ f) :
    PolyComputable (cσ.prod (Codec.list cα)) (Codec.list cβ)
      (fun s : σ × List α => s.2.map (fun a => f (s.1, a))) :=
  (list_mapWithIndex (hf.comp (fst.pair (snd.comp snd)))).congr
    (fun s => by apply List.ext_getElem <;> simp)

private theorem indexedMap_pc {σ β : Type*} {cσ : Codec σ} {cβ : Codec β}
    {f : σ × ℕ → β} {l : σ → List ℕ}
    (hf : PolyComputable (cσ.prod Codec.nat) cβ f)
    (hl : PolyComputable cσ (Codec.list Codec.nat) l) :
    PolyComputable cσ (Codec.list cβ) (fun s => (l s).map (fun i => f (s, i))) :=
  (mapCtx_pc hf).comp (id.pair hl)

private theorem entryUpdate_pc :
    PolyComputable (stateIndexCodec.prod indexPairCodec) citedCodec
      (fun t : (RuntimeState × ℕ) × (ℕ × ℕ) =>
        let s := t.1.1
        let p := t.1.2
        let i := t.2.1
        let j := t.2.2
        if activeAfter s p i && activeAfter s p j then
          entry s i j - entry s i p * entry s p j / entry s p p
        else entry s i j) := by
  let c := stateIndexCodec.prod indexPairCodec
  have s : PolyComputable c stateCodec (fun t => t.1.1) := fst.comp fst
  have p : PolyComputable c Codec.nat (fun t => t.1.2) := snd.comp fst
  have i : PolyComputable c Codec.nat (fun t => t.2.1) := fst.comp snd
  have j : PolyComputable c Codec.nat (fun t => t.2.2) := snd.comp snd
  have e {f g : (RuntimeState × ℕ) × (ℕ × ℕ) → ℕ}
      (hf : PolyComputable c Codec.nat f) (hg : PolyComputable c Codec.nat g) :=
    entry_pc.comp (s.pair (hf.pair hg))
  have hij := and_pc (activeAfter_pc.comp (s.pair (p.pair i)))
    (activeAfter_pc.comp (s.pair (p.pair j)))
  have updated := poly_rat_sub.comp ((e i j).pair
    (poly_rat_div.comp ((poly_rat_mul.comp ((e i p).pair (e p j))).pair (e p p))))
  exact boolIf hij updated (e i j)

set_option maxHeartbeats 1500000 in
private theorem pivot_pc : PolyComputable stateIndexCodec stateCodec
    (fun t : RuntimeState × ℕ => pivot t.1 t.2) := by
  have ixs : PolyComputable stateIndexCodec (Codec.list Codec.nat)
      (fun t => indices t.1) := indices_pc.comp fst
  have row := indexedMap_pc
      (entryUpdate_pc.comp ((fst.comp fst).pair ((snd.comp fst).pair snd)))
      (ixs.comp fst)
  have grid := indexedMap_pc row ixs
  have flagAt := activeAfter_pc.comp ((fst.comp fst).pair ((snd.comp fst).pair snd))
  have flags := indexedMap_pc flagAt ixs
  have pivotEntry : PolyComputable stateIndexCodec citedCodec (fun t => entry t.1 t.2 t.2) :=
    entry_pc.comp (fst.pair (snd.pair snd))
  have rowEntry := entry_pc.comp ((fst.comp fst).pair ((snd.comp fst).pair snd))
  have masked := indexedMap_pc (boolIf flagAt rowEntry (const 0)) ixs
  have record := snd.pair (pivotEntry.pair masked)
  have records := list_cons.comp (record.pair ((snd.comp snd).comp fst))
  exact grid.pair (flags.pair records)

private theorem unitVec_pc : PolyComputable stateIndexCodec vecCodec
    (fun t : RuntimeState × ℕ => unitVec t.1 t.2) := by
  have heq : PolyComputable (stateIndexCodec.prod Codec.nat) Codec.bool
      (fun t => decide (t.2 = t.1.2)) := natEq_pc.comp (snd.pair (snd.comp fst))
  refine (indexedMap_pc (boolIf heq (const (cβ := citedCodec) (1 : ℚ)) (const 0)) (indices_pc.comp fst)).congr ?_
  intro t
  simp only [unitVec]
  apply List.map_congr_left
  intro j _
  by_cases h : j = t.2 <;> simp [h]

private theorem twoWitness_pc : PolyComputable statePairCodec vecCodec
    (fun t : RuntimeState × (ℕ × ℕ) => twoWitness t.1 t.2.1 t.2.2) := by
  let c := statePairCodec.prod Codec.nat
  have s : PolyComputable c stateCodec (fun t => t.1.1) := fst.comp fst
  have ij : PolyComputable c indexPairCodec (fun t => t.1.2) := snd.comp fst
  have hi := natEq_pc.comp (snd.pair (fst.comp ij))
  have hj := natEq_pc.comp (snd.pair (snd.comp ij))
  have hpos := ratLt_pc.comp ((const 0).pair (entry_pc.comp (s.pair ij)))
  have val := boolIf hi (const (cβ := citedCodec) (1 : ℚ))
    (boolIf hj (boolIf hpos (const (-1 : ℚ)) (const 1)) (const 0))
  refine (indexedMap_pc val (indices_pc.comp fst)).congr ?_
  intro t
  simp only [twoWitness]
  apply List.map_congr_left
  intro r _
  by_cases hi : r = t.2.1 <;> by_cases hj : r = t.2.2 <;>
    by_cases hp : 0 < entry t.1 t.2.1 t.2.2 <;> simp [hi, hj, hp]

private def tagOption {α : Type*} (d : α) : Option α → Bool × α
  | none => (false, d)
  | some a => (true, a)

private theorem chooseTrue_map_tag {α β : Type*} (d : β) (f : α → Option β) (l : List α) :
    ((l.map fun a => tagOption d (f a)).find? Prod.fst).getD (false, d) =
      tagOption d (l.findSome? f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : f a with
    | none => simpa [tagOption, h, List.find?_cons, List.findSome?_cons] using ih
    | some b => simp [tagOption, h]

private theorem tagGuard {α : Type*} (d a : α) (test : Bool) :
    tagOption d (Option.guard (fun _ => test) a) = if test then (true, a) else (false, d) := by
  cases test <;> rfl

private theorem taggedFind_pc {σ α : Type*} {cσ : Codec σ} {cα : Codec α}
    (d : α) {test : σ × α → Bool} {l : σ → List α}
    (hp : PolyComputable (cσ.prod cα) Codec.bool test)
    (hl : PolyComputable cσ (Codec.list cα) l) :
    PolyComputable cσ (Codec.bool.prod cα)
      (fun s => tagOption d ((l s).find? (fun a => test (s, a)))) := by
  have tag := boolIf hp ((const (cβ := Codec.bool) true).pair snd)
    (const (cβ := Codec.bool.prod cα) (false, d))
  refine ((list_chooseTrue d).comp ((mapCtx_pc tag).comp (id.pair hl))).congr ?_
  intro s
  simp_rw [← tagGuard]
  rw [chooseTrue_map_tag]
  change tagOption d ((l s).findSome? (Option.guard (fun a => test (s, a)))) = _
  rw [List.findSome?_guard]

set_option maxHeartbeats 1500000 in
private theorem findNeg_pc :
    PolyComputable stateCodec (Codec.bool.prod Codec.nat) (fun s => tagOption 0 (findNeg s)) := by
  have d : PolyComputable stateIndexCodec citedCodec (fun t => entry t.1 t.2 t.2) :=
    entry_pc.comp (fst.pair (snd.pair snd))
  have pred := (and_pc active_pc (ratLt_pc.comp (d.pair (const 0)))).congr
    (g := fun x => decide (active x.1 x.2 = true ∧ entry x.1 x.2 x.2 < 0))
    (fun _ => by simp)
  exact taggedFind_pc 0 pred indices_pc

set_option maxHeartbeats 1500000 in
private theorem findPos_pc :
    PolyComputable stateCodec (Codec.bool.prod Codec.nat) (fun s => tagOption 0 (findPos s)) := by
  have d : PolyComputable stateIndexCodec citedCodec (fun t => entry t.1 t.2 t.2) :=
    entry_pc.comp (fst.pair (snd.pair snd))
  have pred := (and_pc active_pc (ratLt_pc.comp ((const 0).pair d))).congr
    (g := fun x => decide (active x.1 x.2 = true ∧ 0 < entry x.1 x.2 x.2))
    (fun _ => by simp)
  exact taggedFind_pc 0 pred indices_pc

private def offPredicate (s : RuntimeState) (i j : ℕ) : Bool :=
  decide (active s i = true ∧ active s j = true ∧ i ≠ j ∧ entry s i j ≠ 0)

private theorem offPredicate_pc :
    PolyComputable (stateIndexCodec.prod Codec.nat) Codec.bool
      (fun t : (RuntimeState × ℕ) × ℕ => offPredicate t.1.1 t.1.2 t.2) := by
  let c := stateIndexCodec.prod Codec.nat
  have s : PolyComputable c stateCodec (fun t => t.1.1) := fst.comp fst
  have i : PolyComputable c Codec.nat (fun t => t.1.2) := snd.comp fst
  have j : PolyComputable c Codec.nat (fun t => t.2) := snd
  have hi := active_pc.comp (s.pair i)
  have hj := active_pc.comp (s.pair j)
  have hne := not_pc (natEq_pc.comp (i.pair j))
  have hnz := not_pc (ratEq_pc.comp ((entry_pc.comp (s.pair (i.pair j))).pair (const 0)))
  exact (and_pc hi (and_pc hj (and_pc hne hnz))).congr
    (fun _ => by simp [offPredicate])

private theorem findOff_nested (s : RuntimeState) :
    findOff s =
      (indices s).findSome? (fun i =>
        ((indices s).find? (offPredicate s i)).map (fun j => (i, j))) := by
  unfold findOff
  change ((indices s).flatMap (fun i => (indices s).map fun j => (i, j))).find? _ = _
  rw [List.find?_flatMap]
  simp only [List.find?_map, Function.comp_apply]
  rfl

set_option maxHeartbeats 1500000 in
private theorem findOff_pc :
    PolyComputable stateCodec (Codec.bool.prod indexPairCodec)
      (fun s => tagOption (0, 0) (findOff s)) := by
  have rowPick := taggedFind_pc 0 offPredicate_pc (indices_pc.comp fst)
  have rowTag := boolIf (fst.comp rowPick)
    ((const (cβ := Codec.bool) true).pair (snd.pair (snd.comp rowPick)))
    (const (cβ := Codec.bool.prod indexPairCodec) (false, (0, 0)))
  have allRows := (list_chooseTrue (0, 0)).comp (indexedMap_pc rowTag indices_pc)
  refine allRows.congr ?_
  intro s
  have hrow (i : ℕ) :
      let found := (indices s).find? (offPredicate s i)
      (if (tagOption 0 found).1 then (true, (i, (tagOption 0 found).2))
       else (false, (0, 0))) =
        tagOption (0, 0) (found.map (fun j => (i, j))) := by
    cases (indices s).find? (offPredicate s i) <;> rfl
  simp_rw [hrow]
  rw [chooseTrue_map_tag, findOff_nested]

private def stepTagged (p : RuntimePhase) : RuntimePhase :=
  if p.1 then p else
    let s := p.2.2.1
    let a := tagOption 0 (findNeg s)
    let b := tagOption 0 (findPos s)
    let c := tagOption (0, 0) (findOff s)
    if a.1 then (true, true, s, unitVec s a.2) else
    if b.1 then (false, false, pivot s b.2, []) else
    if c.1 then (true, true, s, twoWitness s c.2.1 c.2.2) else
    (true, false, s, [])

private theorem stepTagged_eq (p : RuntimePhase) : stepTagged p = runtimeStep p := by
  by_cases h : p.1 = true
  · simp [stepTagged, runtimeStep, h]
  · simp only [stepTagged, runtimeStep, h]
    cases findNeg p.2.2.1 with
    | some i => rfl
    | none =>
      cases findPos p.2.2.1 with
      | some i => rfl
      | none =>
        cases findOff p.2.2.1 with
        | none => rfl
        | some ij => rcases ij with ⟨i, j⟩; rfl

set_option maxHeartbeats 1500000 in
/-- The exact forward step on dynamic lists has a PolyBit implementation. -/
theorem poly_runtimeStep : PolyComputable phaseCodec phaseCodec runtimeStep := by
  have s : PolyComputable phaseCodec stateCodec (fun p => p.2.2.1) :=
    fst.comp (snd.comp snd)
  have a := findNeg_pc.comp s
  have b := findPos_pc.comp s
  have c := findOff_pc.comp s
  have stopped {f : RuntimePhase → List ℚ} (hf : PolyComputable phaseCodec vecCodec f) :
      PolyComputable phaseCodec phaseCodec (fun p => (true, true, p.2.2.1, f p)) :=
    (const true).pair ((const true).pair (s.pair hf))
  have psd : PolyComputable phaseCodec phaseCodec (fun p => (true, false, p.2.2.1, [])) :=
    (const true).pair ((const false).pair (s.pair (const [])))
  have run := (const (cβ := Codec.bool) false).pair ((const (cβ := Codec.bool) false).pair
    ((pivot_pc.comp (s.pair (snd.comp b))).pair (const (cβ := vecCodec) [])))
  have stopA := stopped (unitVec_pc.comp (s.pair (snd.comp a)))
  have stopC := stopped (twoWitness_pc.comp (s.pair (snd.comp c)))
  have hStep : PolyComputable phaseCodec phaseCodec stepTagged :=
    boolIf fst id (boolIf (fst.comp a) stopA
      (boolIf (fst.comp b) run (boolIf (fst.comp c) stopC psd)))
  exact hStep.congr stepTagged_eq

end PurePrivacy1694.PolyElimination
