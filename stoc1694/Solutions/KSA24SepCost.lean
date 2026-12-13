import Solutions.KSA24CoeffCost
import Solutions.KSA24MatCost
import Solutions.PolyElimination

set_option autoImplicit false

/-! Exact separation cost for the frozen lifted A.24 bodies. -/

namespace PurePrivacy1694.KST81.A24

open PolyComputable Polynomial PurePrivacy1694.KSA37
open scoped BigOperators

private abbrev TaggedDirection := Bool × List ℚ
private abbrev directionCodec := Codec.bool.prod runVecCodec
private abbrev pointCodec := unaryCodec.prod runVecCodec
private abbrev gridArgsCodec := unaryCodec.prod runGridCodec
private abbrev coordsCodec := Codec.nat.prod Codec.nat

private def directionOf {N : ℕ} (cut : Option ((Fin N → ℚ) × ℚ)) : TaggedDirection :=
  (cut.isSome, (cut.map fun c => List.ofFn c.1).getD [])

private def firstTag {α : Type} (d : α) (l : List (Bool × α)) : Bool × α :=
  (l.find? Prod.fst).getD (false, d)

private theorem firstTag_cons {α : Type} (d : α) (a : Bool × α) (l : List (Bool × α)) :
    firstTag d (a :: l) = bif a.1 then a else firstTag d l := by
  rcases a with ⟨b, x⟩
  cases b <;> rfl

private theorem firstTag_append {α : Type} (d : α) (l r : List (Bool × α)) :
    firstTag d (l ++ r) = bif (firstTag d l).1 then firstTag d l else firstTag d r := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : a.1 <;> simp only [List.cons_append, firstTag_cons, h, Bool.cond_true,
      Bool.cond_false, ih]

private theorem firstTag_flatten {α : Type} (d : α) (l : List (List (Bool × α))) :
    firstTag d (l.map (firstTag d)) = firstTag d l.flatten := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.flatten_cons, firstTag_cons, firstTag_append, ih]

private theorem firstTag_mapPred {α β : Type} (d : β) (l : List α) (p : α → Bool) (f : α → β) :
    firstTag d (l.map fun a => (p a, f a)) =
      ((l.find? p).map fun a => (true, f a)).getD (false, d) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp only [List.map_cons, firstTag_cons, List.find?_cons, h,
      Bool.cond_true, Bool.cond_false, Option.map_some, Option.getD_some, ih]

private theorem flatten_product {α β τ : Type} (l : List α) (r : List β) (f : α → β → τ) :
    (l.map fun i => r.map (f i)).flatten = (l ×ˢ r).map (fun p => f p.1 p.2) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih, List.map_map, Function.comp_def]

private theorem flatten_ofFn_product {n : ℕ} {α : Type} (f : Fin n → Fin n → α) :
    (List.ofFn fun i => List.ofFn (f i)).flatten =
      ((List.finRange n) ×ˢ (List.finRange n)).map (fun p => f p.1 p.2) := by
  simp only [List.ofFn_eq_map, flatten_product]

private theorem pc_ratLt :
    PolyComputable (ratCodec.prod ratCodec) Codec.bool (fun x => decide (x.1 < x.2)) :=
  (pc_not (ratArithContract.le.comp (snd.pair fst))).congr
    (fun x => by simp only [← decide_not, not_le])

private theorem pc_a24Dim : PolyComputable unaryCodec unaryCodec dimA :=
  pc_unaryMul.comp (pc_unarySucc.pair pc_unarySucc)

private def unitList (n k : ℕ) : List ℚ :=
  (List.range n).map fun j => bif decide (j = k) then 1 else 0

private theorem pc_unitList :
    PolyComputable (unaryCodec.prod Codec.nat) runVecCodec (fun x => unitList x.1 x.2) := by
  have hp : PolyComputable coordsCodec ratCodec
      (fun x => bif decide (x.2 = x.1) then 1 else (0 : ℚ)) :=
    cond ((pc_eq Codec.nat).comp (snd.pair fst)) (const 1) (const 0)
  exact (pc_map (g := fun k j => bif decide (j = k) then 1 else (0 : ℚ)) hp).comp
    (snd.pair (pc_a24Indices.comp fst))

private theorem unitList_ofFn {n : ℕ} (k : Fin n) :
    unitList n k.val = List.ofFn (unitQ k) := by
  simp [unitList, a24Range_ofFn, List.map_ofFn, Function.comp_def, Fin.val_inj,
    Bool.cond_eq_ite]
  rfl

private def runtimeSlot (m i j : ℕ) : ℕ := j + (m + 1) * i

private theorem pc_runtimeSlot :
    PolyComputable (unaryCodec.prod coordsCodec) Codec.nat
      (fun x => runtimeSlot x.1 x.2.1 x.2.2) :=
  nat_add.comp ((snd.comp snd).pair
    (nat_mul.comp (((pc_unaryToNat.comp pc_unarySucc).comp fst).pair (fst.comp snd))))

private theorem pc_unitAt :
    PolyComputable (unaryCodec.prod coordsCodec) runVecCodec
      (fun x => unitList (dimA x.1) (runtimeSlot x.1 x.2.1 x.2.2)) :=
  pc_unitList.comp ((pc_a24Dim.comp fst).pair pc_runtimeSlot)

private theorem runtimeSlot_ofFn {m : ℕ} (i j : Fin (m + 1)) :
    runtimeSlot m i.val j.val = (slot m i j).val :=
  rfl

private def boxCandidate (x : ℕ × List ℚ) (i j : ℕ) : TaggedDirection :=
  let m := x.1
  let z := x.2
  (decide (1 < runtimeEnt (m + 1) z i j - runtimeEnt (m + 1) z j i),
    runVecAdd (unitList (dimA m) (runtimeSlot m j i))
      (runVecScale (-1) (unitList (dimA m) (runtimeSlot m i j))))

private theorem pc_boxCandidate :
    PolyComputable (pointCodec.prod coordsCodec) directionCodec (fun x => boxCandidate x.1 x.2.1 x.2.2) := by
  let src := pointCodec.prod coordsCodec
  have hm : PolyComputable src unaryCodec (fun x => x.1.1) := fst.comp fst
  have hz : PolyComputable src runVecCodec (fun x => x.1.2) := snd.comp fst
  have hi : PolyComputable src Codec.nat (fun x => x.2.1) := fst.comp snd
  have hj : PolyComputable src Codec.nat (fun x => x.2.2) := snd.comp snd
  have hnz := (pc_unarySucc.comp hm).pair hz
  have h₁ := pc_runtimeEnt.comp (hnz.pair (hi.pair hj))
  have h₂ := pc_runtimeEnt.comp (hnz.pair (hj.pair hi))
  have htest := pc_ratLt.comp ((const 1).pair (ratArithContract.sub.comp (h₁.pair h₂)))
  have hu := pc_unitAt.comp (hm.pair (hj.pair hi))
  have hv := pc_unitAt.comp (hm.pair (hi.pair hj))
  exact htest.pair (pc_runVecAdd.comp (hu.pair (pc_runVecScale.comp ((const (-1)).pair hv))))

private def runtimeBoxCut (x : ℕ × List ℚ) : TaggedDirection :=
  firstTag [] ((rectTabulate (x.1 + 1) (x.1 + 1) (boxCandidate x)).map (firstTag []))

private theorem pc_runtimeBoxCut : PolyComputable pointCodec directionCodec runtimeBoxCut := by
  let hn : PolyComputable pointCodec unaryCodec (fun x => x.1 + 1) := pc_unarySucc.comp fst
  have ht := (pc_rectTabulate pc_boxCandidate).comp (id.pair (hn.pair hn))
  have hfirst : PolyComputable (Codec.list directionCodec) directionCodec (firstTag []) :=
    list_chooseTrue []
  have hr : PolyComputable (Codec.bool.prod (Codec.list directionCodec)) directionCodec
      (fun x => firstTag [] x.2) := hfirst.comp snd
  exact hfirst.comp ((pc_map (g := fun (_ : Bool) a => firstTag [] a) hr).comp
    ((const false).pair ht))

private theorem runtimeBoxCut_ofFn {m : ℕ} (z : Fin (dimA m) → ℚ) :
    runtimeBoxCut (m, List.ofFn z) = directionOf (boxCut z) := by
  rw [runtimeBoxCut, firstTag_flatten, rectTabulate_ofFn, flatten_ofFn_product]
  have hc (p : Fin (m + 1) × Fin (m + 1)) :
      boxCandidate (m, List.ofFn z) p.1.val p.2.val =
        (decide (1 < ent z p.1 p.2 - ent z p.2 p.1),
          List.ofFn (unitQ (slot m p.2 p.1) - unitQ (slot m p.1 p.2))) := by
    simp only [boxCandidate, runtimeEnt_ofFn, runtimeSlot_ofFn, unitList_ofFn,
      runVecScale_ofFn, runVecAdd_ofFn]
    apply congrArg (Prod.mk _)
    apply congrArg List.ofFn
    funext i
    simp [Pi.sub_apply, sub_eq_add_neg]
  simp only [hc, firstTag_mapPred, boxCut]
  unfold directionOf
  cases (List.finRange (m + 1) ×ˢ List.finRange (m + 1)).find?
      (fun p => decide (1 < ent z p.1 p.2 - ent z p.2 p.1)) <;> simp

private def runtimeUCut (x : ℕ × List ℚ) : TaggedDirection :=
  bif decide (2 < runtimeEnt (x.1 + 1) x.2 x.1 x.1) then
    (true, runVecScale (-1) (unitList (dimA x.1) (runtimeSlot x.1 x.1 x.1))) else (false, [])

private theorem pc_runtimeUCut : PolyComputable pointCodec directionCodec runtimeUCut := by
  have hm : PolyComputable pointCodec Codec.nat Prod.fst := pc_unaryToNat.comp fst
  have hentry := pc_runtimeEnt.comp (((pc_unarySucc.comp fst).pair snd).pair (hm.pair hm))
  have htest := pc_ratLt.comp ((const 2).pair hentry)
  have hu := pc_unitAt.comp (fst.pair (hm.pair hm))
  have hv := pc_runVecScale.comp ((const (-1)).pair hu)
  exact cond htest ((const true).pair hv) (const (false, []))

private theorem runtimeUCut_ofFn {m : ℕ} (z : Fin (dimA m) → ℚ) :
    runtimeUCut (m, List.ofFn z) = directionOf (uCut z) := by
  have hz : runtimeEnt (m + 1) (List.ofFn z) m m = uOf z :=
    runtimeEnt_ofFn z (Fin.last m) (Fin.last m)
  have hslot : runtimeSlot m m m = (slot m (Fin.last m) (Fin.last m)).val := rfl
  simp only [runtimeUCut, hz, hslot, unitList_ofFn, runVecScale_ofFn, uCut]
  split_ifs with h
  · simp [directionOf, h, Pi.neg_apply]
  · simp [directionOf, h]

private def runtimeDiag (n : ℕ) (X : List (List ℚ)) : List ℚ :=
  (List.range n).map fun i => runtimeQuadEntry X i i

private theorem pc_runtimeDiag :
    PolyComputable gridArgsCodec runVecCodec (fun x => runtimeDiag x.1 x.2) := by
  have h : PolyComputable (runGridCodec.prod Codec.nat) ratCodec
      (fun x => runtimeQuadEntry x.1 x.2 x.2) :=
    pc_runtimeQuadEntry.comp (fst.pair (snd.pair snd))
  exact (pc_map (g := fun X i => runtimeQuadEntry X i i) h).comp
    (snd.pair (pc_a24Indices.comp fst))

private theorem runtimeDiag_ofFn {n : ℕ} (X : Matrix (Fin n) (Fin n) ℚ) :
    runtimeDiag n (List.ofFn fun i => List.ofFn (X i)) = List.ofFn (fun i => X i i) := by
  simp [runtimeDiag, a24Range_ofFn, List.map_ofFn, Function.comp_def, runtimeQuadEntry_ofFn]

private def diagEntry (v : List ℚ) (i j : ℕ) : ℚ :=
  bif decide (i = j) then v[i]?.getD 0 else 0

private def runtimeDiagMat (n : ℕ) (v : List ℚ) : List (List ℚ) :=
  rectTabulate n n (diagEntry v)

private theorem pc_runtimeDiagMat :
    PolyComputable (unaryCodec.prod runVecCodec) runGridCodec
      (fun x => runtimeDiagMat x.1 x.2) := by
  have ht : PolyComputable (runVecCodec.prod coordsCodec) Codec.bool
      (fun x => decide (x.2.1 = x.2.2)) := (pc_eq Codec.nat).comp snd
  have hd : PolyComputable (runVecCodec.prod coordsCodec) ratCodec
      (fun x => x.1[x.2.1]?.getD 0) := (list_getD (0 : ℚ)).comp (fst.pair (fst.comp snd))
  have h := (cond ht hd (const 0)).congr (g := fun x => diagEntry x.1 x.2.1 x.2.2)
    (fun _ => rfl)
  exact (pc_rectTabulate h).comp (snd.pair (fst.pair fst))

private theorem runtimeDiagMat_ofFn {n : ℕ} (v : Fin n → ℚ) :
    runtimeDiagMat n (List.ofFn v) = List.ofFn fun i => List.ofFn (diagMat v i) := by
  rw [runtimeDiagMat, rectTabulate_ofFn]
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  simp [diagEntry, diagMat, Matrix.of_apply, Fin.val_inj, Bool.cond_eq_ite]

private theorem diagMat_unitQ {n : ℕ} (i : Fin n) : diagMat (unitQ i) = unitMat i := by
  ext a b
  simp only [diagMat, unitQ, unitMat, Matrix.of_apply]
  by_cases h : a = b
  · subst b
    simp
  · have h' : ¬ (a = i ∧ b = i) := fun e => h (e.1.trans e.2.symm)
    simp [h, h']

private def diagCandidate (Γ : ℚ) (x : ℕ × List (List ℚ)) (i : ℕ) : TaggedDirection :=
  (decide (Γ / ((x.1 : ℚ) + 1) < runtimeQuadEntry x.2 i i),
    runVecScale (-1) (runtimeCoef x.1 (runtimeDiagMat (x.1 + 1) (unitList (x.1 + 1) i))))

private theorem pc_diagCandidate (Γ : ℚ) :
    PolyComputable (gridArgsCodec.prod Codec.nat) directionCodec
      (fun x => diagCandidate Γ x.1 x.2) := by
  let src := gridArgsCodec.prod Codec.nat
  have hm : PolyComputable src unaryCodec (fun x => x.1.1) := fst.comp fst
  have hi : PolyComputable src Codec.nat Prod.snd := snd
  have hX : PolyComputable src runGridCodec (fun x => x.1.2) := snd.comp fst
  have hq := ratArithContract.add.comp
    ((pc_runNatRat.comp (pc_unaryToNat.comp hm)).pair (const 1))
  have ht := pc_ratLt.comp ((ratArithContract.div.comp ((const Γ).pair hq)).pair
    (pc_runtimeQuadEntry.comp (hX.pair (hi.pair hi))))
  have hn := pc_unarySucc.comp hm
  have hu := pc_diagMatUnit.comp (hn.pair hi)
  exact ht.pair (pc_runVecScale.comp ((const (-1)).pair (pc_runtimeCoef.comp (hm.pair hu))))
where
  pc_diagMatUnit : PolyComputable (unaryCodec.prod Codec.nat) runGridCodec
      (fun x => runtimeDiagMat x.1 (unitList x.1 x.2)) :=
    pc_runtimeDiagMat.comp (fst.pair pc_unitList)

private def runtimeDiagCut (Γ : ℚ) (x : ℕ × List (List ℚ)) : TaggedDirection :=
  firstTag [] ((List.range (x.1 + 1)).map (diagCandidate Γ x))

set_option maxHeartbeats 2000000 in
private theorem pc_runtimeDiagCut (Γ : ℚ) :
    PolyComputable gridArgsCodec directionCodec (runtimeDiagCut Γ) := by
  have hindices : PolyComputable gridArgsCodec (Codec.list Codec.nat)
      (fun x => List.range (x.1 + 1)) :=
    pc_a24Indices.comp (pc_unarySucc.comp fst)
  have htag : PolyComputable (gridArgsCodec.prod (Codec.list Codec.nat)) (Codec.list directionCodec)
      (fun x => x.2.map (diagCandidate Γ x.1)) :=
    pc_map (g := diagCandidate Γ) (pc_diagCandidate Γ)
  have hchoose : PolyComputable (Codec.list directionCodec) directionCodec (firstTag []) :=
    list_chooseTrue []
  obtain ⟨indices, pi, ei⟩ := hindices
  obtain ⟨tag, pt, et⟩ := htag
  obtain ⟨choose, pc, ec⟩ := hchoose
  refine ⟨fun w => choose (tag (bitPair w (indices w))),
    pc.comp (pt.comp (PolyBit.id.pair pi)), ?_⟩
  intro x
  change choose (tag (bitPair (gridArgsCodec.encode x) (indices (gridArgsCodec.encode x)))) = _
  rw [ei]
  change choose (tag ((gridArgsCodec.prod (Codec.list Codec.nat)).encode
    (x, List.range (x.1 + 1)))) = _
  rw [et, ec]
  rfl

private theorem runtimeDiagCut_ofFn (Γ : ℚ) {m : ℕ} (z : Fin (dimA m) → ℚ) :
    runtimeDiagCut Γ (m, List.ofFn fun i => List.ofFn (matOf z i)) =
      directionOf (diagCut Γ z) := by
  rw [runtimeDiagCut]
  have hc (i : Fin (m + 1)) :
      diagCandidate Γ (m, List.ofFn fun j => List.ofFn (matOf z j)) i.val =
        (decide (Γ / ((m : ℚ) + 1) < matOf z i i),
          List.ofFn (-coef (unitMat i : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ))) := by
    simp only [diagCandidate, runtimeQuadEntry_ofFn, unitList_ofFn, runtimeDiagMat_ofFn,
      diagMat_unitQ, runtimeCoef_ofFn, runVecScale_ofFn]
    simp [Pi.neg_apply]
  have htags :
      (List.range (m + 1)).map (diagCandidate Γ (m, List.ofFn fun j => List.ofFn (matOf z j))) =
      (List.finRange (m + 1)).map (fun i =>
        (decide (Γ / ((m : ℚ) + 1) < matOf z i i), List.ofFn (-coef (unitMat i)))) := by
    rw [a24Range_ofFn, List.map_ofFn, List.ofFn_eq_map]
    exact List.map_congr_left (fun i _ => hc i)
  rw [htags, firstTag_mapPred, diagCut]
  unfold directionOf
  cases (List.finRange (m + 1)).find? (fun i => decide (Γ / ((m : ℚ) + 1) < matOf z i i)) <;> rfl

private def squareSum (l : List ℚ) : ℚ := (l.map fun q => q * q).sum

private theorem pc_squareSum : PolyComputable runVecCodec ratCodec squareSum := by
  have h : PolyComputable (Codec.bool.prod ratCodec) ratCodec (fun x => x.2 * x.2) :=
    ratArithContract.mul.comp (snd.pair snd)
  exact pc_a24SumRat.comp ((pc_map (g := fun (_ : Bool) q => q * q) h).comp
    ((const false).pair id))

private def runtimeSchurCut (x : ℕ × List ℚ) : TaggedDirection :=
  let m := x.1
  let D := runtimeDiag (m + 1) (runtimeMatOf (m + 1) x.2)
  bif decide (runtimeEnt (m + 1) x.2 m m < squareSum D) then
    (true, runVecAdd (unitList (dimA m) (runtimeSlot m m m))
      (runVecScale (-2) (runtimeCoef m (runtimeDiagMat (m + 1) D))))
  else (false, [])

private theorem pc_runtimeSchurCut : PolyComputable pointCodec directionCodec runtimeSchurCut := by
  have hm : PolyComputable pointCodec Codec.nat Prod.fst := pc_unaryToNat.comp fst
  have hn : PolyComputable pointCodec unaryCodec (fun x => x.1 + 1) := pc_unarySucc.comp fst
  have hnz := hn.pair (snd (cα := unaryCodec) (cβ := runVecCodec))
  have hD := pc_runtimeDiag.comp (hn.pair (pc_matOf.comp hnz))
  have htest := pc_ratLt.comp ((pc_runtimeEnt.comp (hnz.pair (hm.pair hm))).pair
    (pc_squareSum.comp hD))
  have hu := pc_unitAt.comp (fst.pair (hm.pair hm))
  have hd := pc_runtimeCoef.comp (fst.pair (pc_runtimeDiagMat.comp (hn.pair hD)))
  have hv := pc_runVecAdd.comp (hu.pair (pc_runVecScale.comp ((const (-2)).pair hd)))
  exact cond htest ((const true).pair hv) (const (false, []))

private theorem runtimeSchurCut_ofFn {m : ℕ} (z : Fin (dimA m) → ℚ) :
    runtimeSchurCut (m, List.ofFn z) = directionOf (schurCut z) := by
  have hz : runtimeEnt (m + 1) (List.ofFn z) m m = uOf z :=
    runtimeEnt_ofFn z (Fin.last m) (Fin.last m)
  have hslot : runtimeSlot m m m = (slot m (Fin.last m) (Fin.last m)).val := rfl
  have hsum : squareSum (List.ofFn (diagOf z)) = ∑ i, diagOf z i ^ 2 := by
    simp only [squareSum, List.map_ofFn, Function.comp_apply, List.sum_ofFn, pow_two]
  simp only [runtimeSchurCut, runtimeMatOf_ofFn, runtimeDiag_ofFn, show
    (fun i => matOf z i i) = diagOf z from rfl, hz, hsum, hslot]
  by_cases h : uOf z < ∑ i, diagOf z i ^ 2
  · simp only [h, decide_true, Bool.cond_true, schurCut, if_pos, directionOf, Option.isSome_some,
      Option.map_some, Option.getD_some, unitList_ofFn, runtimeDiagMat_ofFn, runtimeCoef_ofFn,
      runVecScale_ofFn, runVecAdd_ofFn]
    apply congrArg (Prod.mk true)
    apply congrArg List.ofFn
    funext i
    ring
  · simp [schurCut, directionOf, h]

private def outerEntry (v : List ℚ) (i j : ℕ) : ℚ :=
  v[i]?.getD 0 * v[j]?.getD 0

private def runtimeOuter (n : ℕ) (v : List ℚ) : List (List ℚ) :=
  rectTabulate n n (outerEntry v)

private theorem pc_runtimeOuter :
    PolyComputable (unaryCodec.prod runVecCodec) runGridCodec
      (fun x => runtimeOuter x.1 x.2) := by
  let src := runVecCodec.prod coordsCodec
  have h₁ : PolyComputable src ratCodec (fun x => x.1[x.2.1]?.getD 0) :=
    (list_getD (0 : ℚ)).comp (fst.pair (fst.comp snd))
  have h₂ : PolyComputable src ratCodec (fun x => x.1[x.2.2]?.getD 0) :=
    (list_getD (0 : ℚ)).comp (fst.pair (snd.comp snd))
  have h : PolyComputable src ratCodec (fun x => outerEntry x.1 x.2.1 x.2.2) :=
    ratArithContract.mul.comp (h₁.pair h₂)
  exact (pc_rectTabulate h).comp (snd.pair (fst.pair fst))

private theorem runtimeOuter_ofFn {n : ℕ} (v : Fin n → ℚ) :
    runtimeOuter n (List.ofFn v) = List.ofFn fun i => List.ofFn (outerQ v i) := by
  rw [runtimeOuter, rectTabulate_ofFn]
  simp [outerEntry, outerQ]
  rfl

private def capEntry (ν : ℚ) (X : List (List ℚ)) (i j : ℕ) : ℚ :=
  (bif decide (i = j) then 1 - ν else 0) - runtimeQuadEntry X i j

private def runtimeCap (ν : ℚ) (n : ℕ) (X : List (List ℚ)) : List (List ℚ) :=
  rectTabulate n n (capEntry ν X)

private theorem pc_runtimeCap (ν : ℚ) :
    PolyComputable gridArgsCodec runGridCodec (fun x => runtimeCap ν x.1 x.2) := by
  have ht : PolyComputable (runGridCodec.prod coordsCodec) ratCodec
      (fun x => bif decide (x.2.1 = x.2.2) then 1 - ν else 0) :=
    cond ((pc_eq Codec.nat).comp snd) (const (1 - ν)) (const 0)
  have h : PolyComputable (runGridCodec.prod coordsCodec) ratCodec
      (fun x => capEntry ν x.1 x.2.1 x.2.2) := ratArithContract.sub.comp (ht.pair pc_runtimeQuadEntry)
  exact (pc_rectTabulate h).comp (snd.pair (fst.pair fst))

private theorem runtimeCap_ofFn (ν : ℚ) {n : ℕ} (X : Matrix (Fin n) (Fin n) ℚ) :
    runtimeCap ν n (List.ofFn fun i => List.ofFn (X i)) =
      List.ofFn fun i => List.ofFn (capMat ν X i) := by
  rw [runtimeCap, rectTabulate_ofFn]
  simp [capMat, capEntry, runtimeQuadEntry_ofFn, Fin.val_inj, Bool.cond_eq_ite]
  rfl

private abbrev witnessCodec := Codec.bool.prod (Codec.bool.prod runVecCodec)

private theorem witnessCodec_encode (r : Bool × Bool × List ℚ) :
    witnessCodec.encode r = PolyElimination.resultCodec.encode r := by
  simp only [witnessCodec, PolyElimination.resultCodec, Codec.prod_encode,
    runVecCodec, PolyElimination.vecCodec, listEncode_eq_encList]
  rfl

private theorem gridCodec_enc_eq (M : List (List ℚ)) :
    runGridCodec.encode M = PolyElimination.gridCodec.encode M := by
  have h (row : List ℚ) : runVecCodec.encode row = PolyElimination.vecCodec.encode row := by
    simp only [runVecCodec, PolyElimination.vecCodec, listEncode_eq_encList]
    rfl
  simp only [runGridCodec, PolyElimination.gridCodec, listEncode_eq_encList, funext h]

private def runtimeWitness (f : List Bool → List Bool) (M : List (List ℚ)) : TaggedDirection :=
  (witnessCodec.decode (f (runGridCodec.encode M))).2

private theorem pc_runtimeWitness {f : List Bool → List Bool} (hf : PolyBit f) :
    PolyComputable runGridCodec directionCodec (runtimeWitness f) := by
  have hb : PolyComputable Codec.bits Codec.bool Codec.bool.decode := bits_headD false
  have hd : PolyComputable Codec.bits witnessCodec witnessCodec.decode :=
    pc_runDecodePair hb (pc_runDecodePair hb pc_runVecDecode)
  exact snd.comp (hd.comp ((pc_runBits hf).comp (pc_runEncode runGridCodec)))

private theorem runtimeWitness_ofFn (f : List Bool → List Bool)
    (ef : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ),
      f (PolyElimination.gridCodec.encode (PolyElimination.encodeMatrix M)) =
        PolyElimination.resultCodec.encode (PolyElimination.encodeResult (Elim.eliminate M)))
    {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) :
    runtimeWitness f (List.ofFn fun i => List.ofFn (M i)) =
      ((witnessOf (Elim.eliminate M)).isSome, ((witnessOf (Elim.eliminate M)).map List.ofFn).getD []) := by
  unfold runtimeWitness
  rw [gridCodec_enc_eq]
  change (witnessCodec.decode
      (f (PolyElimination.gridCodec.encode (PolyElimination.encodeMatrix M)))).2 = _
  rw [ef, ← witnessCodec_encode, Codec.decode_encode]
  cases Elim.eliminate M <;> rfl

private def runtimeElimCut (f : List Bool → List Bool) (s : ℚ)
    (x : ℕ × List (List ℚ)) : TaggedDirection :=
  let v := runtimeWitness f x.2
  bif v.1 then (true, runVecScale s (runtimeCoef x.1 (runtimeOuter (x.1 + 1) v.2)))
  else (false, [])

private theorem pc_runtimeElimCut {f : List Bool → List Bool} (hf : PolyBit f) (s : ℚ) :
    PolyComputable gridArgsCodec directionCodec (runtimeElimCut f s) := by
  have hm : PolyComputable gridArgsCodec unaryCodec Prod.fst := fst
  have hv := (pc_runtimeWitness hf).comp (snd (cα := unaryCodec) (cβ := runGridCodec))
  have hO := pc_runtimeOuter.comp ((pc_unarySucc.comp hm).pair (snd.comp hv))
  have hc := pc_runtimeCoef.comp (hm.pair hO)
  exact cond (fst.comp hv) ((const true).pair (pc_runVecScale.comp ((const s).pair hc))) (const (false, []))

private theorem runtimeElimCut_ofFn (f : List Bool → List Bool)
    (ef : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ),
      f (PolyElimination.gridCodec.encode (PolyElimination.encodeMatrix M)) =
        PolyElimination.resultCodec.encode (PolyElimination.encodeResult (Elim.eliminate M)))
    (s : ℚ) {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ) :
    runtimeElimCut f s (m, List.ofFn fun i => List.ofFn (M i)) =
      ((witnessOf (Elim.eliminate M)).isSome,
        ((witnessOf (Elim.eliminate M)).map
          (fun v => List.ofFn fun k => s * coef (outerQ v) k)).getD []) := by
  unfold runtimeElimCut
  rw [runtimeWitness_ofFn f ef M]
  cases Elim.eliminate M with
  | unfinished => rfl
  | psd => rfl
  | witness v =>
    change (true, runVecScale s (runtimeCoef m (runtimeOuter (m + 1) (List.ofFn v)))) =
      (true, List.ofFn fun k => s * coef (outerQ v) k)
    rw [runtimeOuter_ofFn, runtimeCoef_ofFn, runVecScale_ofFn]

private def maxList (a : ℚ) (l : List ℚ) : ℚ := l.foldl max a

private theorem maxList_choice (a : ℚ) (l : List ℚ) :
    maxList a l = a ∨ maxList a l ∈ l := by
  induction l generalizing a with
  | nil => exact Or.inl rfl
  | cons x l ih =>
    change maxList (max a x) l = a ∨ maxList (max a x) l ∈ x :: l
    rcases ih (max a x) with e | e
    · rcases le_total a x with h | h
      · exact Or.inr (List.mem_cons.mpr (Or.inl (e.trans (max_eq_right h))))
      · exact Or.inl (e.trans (max_eq_left h))
    · exact Or.inr (List.mem_cons_of_mem _ e)

private theorem pc_maxList :
    PolyComputable (ratCodec.prod runVecCodec) ratCodec (fun x => maxList x.1 x.2) := by
  let src := Codec.bool.prod (ratCodec.prod runVecCodec)
  have h : PolyComputable (ratCodec.prod ratCodec) ratCodec
      (fun x => max x.1 x.2) :=
    (cond ratArithContract.le snd fst).congr (fun x => by
      by_cases hl : x.1 ≤ x.2
      · simp [hl]
      · simp [hl, max_eq_left (le_of_not_ge hl)])
  have hs : PolyComputable (Codec.bool.prod (ratCodec.prod ratCodec)) ratCodec
      (fun x => max x.2.1 x.2.2) := h.comp snd
  have hf : PolyComputable src ratCodec (fun x => maxList x.2.1 x.2.2) :=
    pc_foldl (f := fun (_ : Bool) a b => max a b) hs X (fun e a l k _ => by
      change (ratCodec.encode (maxList a (l.take k))).length ≤
        X.eval ((src.encode (e, a, l)).length)
      simp only [eval_X, src, Codec.prod_encode, bitPair_length, Codec.bool_encode,
        List.length_singleton]
      rcases maxList_choice a (l.take k) with h | h
      · rw [h]; omega
      · have hlen := list_encode_mem_le ratCodec (List.mem_of_mem_take h)
        change _ ≤ (runVecCodec.encode l).length at hlen
        omega)
  exact hf.comp ((const false).pair id)

private theorem maxList_le {M : ℚ} (a : ℚ) (l : List ℚ) (ha : a ≤ M)
    (hl : ∀ x ∈ l, x ≤ M) : maxList a l ≤ M := by
  rcases maxList_choice a l with h | h
  · simpa [h] using ha
  · exact hl _ h

private theorem le_maxList {q : ℚ} (a : ℚ) (l : List ℚ) (h : q ≤ a ∨ q ∈ l) :
    q ≤ maxList a l := by
  induction l generalizing a with
  | nil => simpa [maxList] using h
  | cons x l ih =>
    apply ih (max a x)
    rcases h with h | h
    · exact Or.inl (h.trans (le_max_left _ _))
    · rcases List.mem_cons.mp h with e | e
      · exact Or.inl (e.le.trans (le_max_right _ _))
      · exact Or.inr e

private def runtimeSupNorm (v : List ℚ) : ℚ := maxList 0 (v.map abs)

private theorem pc_runtimeSupNorm : PolyComputable runVecCodec ratCodec runtimeSupNorm := by
  have ha : PolyComputable ratCodec ratCodec abs :=
    (cond (ratArithContract.le.comp (id.pair (const 0))) pc_runNeg id).congr (fun q => by
      by_cases h : q ≤ 0
      · simp [h, abs_of_nonpos h]
      · simp [h, abs_of_pos (lt_of_not_ge h)])
  have habs : PolyComputable (Codec.bool.prod ratCodec) ratCodec (fun x => |x.2|) :=
    ha.comp snd
  have hm : PolyComputable runVecCodec runVecCodec (fun l => l.map abs) :=
    (pc_map (g := fun (_ : Bool) q => |q|) habs).comp ((const false).pair id)
  exact pc_maxList.comp ((const 0).pair hm)

private theorem runtimeSupNorm_ofFn {N : ℕ} (hN : 0 < N) (v : Fin N → ℚ) :
    runtimeSupNorm (List.ofFn v) = supNormQ v := by
  let k₀ : Fin N := ⟨0, hN⟩
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨k₀, Finset.mem_univ _⟩
  unfold runtimeSupNorm supNormQ
  rw [dif_pos hne]
  apply le_antisymm
  · apply maxList_le
    · exact (abs_nonneg (v k₀)).trans (Finset.le_sup' (fun k => |v k|) (Finset.mem_univ k₀))
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hy
      exact Finset.le_sup' (fun k => |v k|) (Finset.mem_univ k)
  · apply Finset.sup'_le
    intro k _
    apply le_maxList
    exact Or.inr (List.mem_map.mpr ⟨v k, List.mem_ofFn.mpr ⟨k, rfl⟩, rfl⟩)

/-- Negate an affine cut direction and divide by its rational sup norm. -/
def normalizeCutVector (v : List ℚ) : List ℚ :=
  runVecScale (-1 / runtimeSupNorm v) v

theorem pc_normalizeCutVector :
    PolyComputable runVecCodec runVecCodec normalizeCutVector :=
  pc_runVecScale.comp ((ratArithContract.div.comp ((const (-1)).pair pc_runtimeSupNorm)).pair id)

theorem normalizeCutVector_ofFn {N : ℕ} (v : Fin N → ℚ) :
    normalizeCutVector (List.ofFn v) = List.ofFn (normalizeQ (-v)) := by
  cases N with
  | zero =>
    have hz : List.ofFn v = [] := List.eq_nil_of_length_eq_zero (by simp)
    have he : List.ofFn (normalizeQ (-v)) = [] := List.eq_nil_of_length_eq_zero (by simp)
    rw [hz, he]
    rfl
  | succ n =>
    rw [normalizeCutVector, runtimeSupNorm_ofFn (Nat.succ_pos n), runVecScale_ofFn]
    apply congrArg List.ofFn
    funext k
    have hnorm : supNormQ (-v) = supNormQ v := by
      unfold supNormQ
      simp [Pi.neg_apply]
    rw [normalizeQ, hnorm, Pi.neg_apply]
    ring

private def normalizeDirection (d : TaggedDirection) : TaggedDirection :=
  (d.1, normalizeCutVector d.2)

private theorem pc_normalizeDirection :
    PolyComputable directionCodec directionCodec normalizeDirection :=
  fst.pair (pc_normalizeCutVector.comp snd)

private theorem normalizeDirection_directionOf {m : ℕ} (c : Option ((Fin (dimA m) → ℚ) × ℚ)) :
    normalizeDirection (directionOf c) =
      ((c.map fun p => normalizeQ (-p.1)).isSome,
        ((c.map fun p => normalizeQ (-p.1)).map List.ofFn).getD []) := by
  cases c with
  | none => rfl
  | some p => exact congrArg (Prod.mk true) (normalizeCutVector_ofFn p.1)

private def firstDirection (a b : TaggedDirection) : TaggedDirection :=
  bif a.1 then a else b

private theorem pc_firstDirection {α : Type} {c : Codec α} {f g : α → TaggedDirection}
    (hf : PolyComputable c directionCodec f) (hg : PolyComputable c directionCodec g) :
    PolyComputable c directionCodec (fun x => firstDirection (f x) (g x)) :=
  cond (fst.comp hf) hf hg

private theorem directionOf_or {N : ℕ} (a b : Option ((Fin N → ℚ) × ℚ)) :
    directionOf (a.or b) = firstDirection (directionOf a) (directionOf b) := by
  cases a <;> rfl

private abbrev sepInput := ℕ × Bool × List ℚ
private abbrev sepInputCodec := unaryCodec.prod (Codec.bool.prod runVecCodec)

private def runtimeFirstCut (f : List Bool → List Bool) (Γ ν : ℚ)
    (x : sepInput) : TaggedDirection :=
  let p := (x.1, x.2.2)
  let X := runtimeMatOf (x.1 + 1) x.2.2
  firstDirection (runtimeBoxCut p) (firstDirection (runtimeUCut p) (firstDirection
    (runtimeDiagCut Γ (x.1, X)) (firstDirection (runtimeSchurCut p) (firstDirection
    (runtimeElimCut f 1 (x.1, X))
    (bif x.2.1 then runtimeElimCut f (-1) (x.1, runtimeCap ν (x.1 + 1) X)
      else (false, []))))))

private theorem pc_runtimeFirstCut {f : List Bool → List Bool} (hf : PolyBit f) (Γ ν : ℚ) :
    PolyComputable sepInputCodec directionCodec (runtimeFirstCut f Γ ν) := by
  have hm : PolyComputable sepInputCodec unaryCodec Prod.fst := fst
  have hb : PolyComputable sepInputCodec Codec.bool (fun x => x.2.1) := fst.comp snd
  have hz : PolyComputable sepInputCodec runVecCodec (fun x => x.2.2) := snd.comp snd
  have hp := hm.pair hz
  have hn := pc_unarySucc.comp hm
  have hX := pc_matOf.comp (hn.pair hz)
  have hG := hm.pair hX
  have hc := pc_runtimeElimCut hf (-1) |>.comp (hm.pair ((pc_runtimeCap ν).comp (hn.pair hX)))
  have he := pc_firstDirection ((pc_runtimeElimCut hf 1).comp hG) (cond hb hc (const (false, [])))
  have hs := pc_firstDirection (pc_runtimeSchurCut.comp hp) he
  have hd := pc_firstDirection ((pc_runtimeDiagCut Γ).comp hG) hs
  exact pc_firstDirection (pc_runtimeBoxCut.comp hp) (pc_firstDirection (pc_runtimeUCut.comp hp) hd)

private theorem runtimeFirstCut_ofFn (f : List Bool → List Bool)
    (ef : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ),
      f (PolyElimination.gridCodec.encode (PolyElimination.encodeMatrix M)) =
        PolyElimination.resultCodec.encode (PolyElimination.encodeResult (Elim.eliminate M)))
    (Γ ν : ℚ) (m : ℕ) (b : Bool) (z : Fin (dimA m) → ℚ) :
    runtimeFirstCut f Γ ν (m, b, List.ofFn z) = directionOf (cutQ Γ ν m b z) := by
  have ep : runtimeElimCut f 1 (m, List.ofFn fun i => List.ofFn (matOf z i)) =
      directionOf (psdCut z) := by
    rw [runtimeElimCut_ofFn f ef]
    cases h : Elim.eliminate (matOf z) <;> simp [psdCut, directionOf, h, witnessOf]
  have ec : runtimeElimCut f (-1) (m, List.ofFn fun i => List.ofFn (capMat ν (matOf z) i)) =
      directionOf (capCut ν z) := by
    rw [runtimeElimCut_ofFn f ef]
    cases h : Elim.eliminate (capMat ν (matOf z)) <;>
      simp [capCut, directionOf, h, witnessOf, Pi.neg_apply]
  simp only [runtimeFirstCut, runtimeBoxCut_ofFn, runtimeUCut_ofFn, runtimeMatOf_ofFn,
    runtimeDiagCut_ofFn, runtimeSchurCut_ofFn, runtimeCap_ofFn, ep, ec, cutQ, directionOf_or]
  cases b <;> rfl

private def readSep (w : List Bool) : sepInput :=
  let name := bitSnd (bitSnd (bitFst w))
  (name.tail.length, name.headD false, readCitedVec (bitFst (bitSnd w)))

private theorem pc_readSep : PolyComputable Codec.bits sepInputCodec readSep := by
  have hs : PolyComputable Codec.bits Codec.bits bitSnd := pc_runBits PolyBit.snd
  have hf : PolyComputable Codec.bits Codec.bits bitFst := pc_runBits PolyBit.fst
  have hn := hs.comp (hs.comp hf)
  have hm := pc_runBitsToUnary.comp ((pc_runBits PolyBit.tail).comp hn)
  have hb := (bits_headD false).comp hn
  have hy := pc_readCitedVec.comp (hf.comp hs)
  exact hm.pair (hb.pair hy)

private theorem readSep_pointQuery (m : ℕ) (b : Bool) (y : Fin (dimA m) → ℚ) (δ : ℚ) :
    readSep (Cited.pointQuery (dimA m) (outerR m) (nameCode m b) y δ) =
      (m, b, List.ofFn y) := by
  simp [readSep, Cited.pointQuery, Cited.instanceCode, nameCode]

/-- The exact frozen separation oracle is uniformly polynomial bit-time. -/
theorem poly_sepOracle {d γ ε : ℝ} : ∀ pub : A37Public d γ ε,
    ∃ s : List Bool → List Bool, PolyBit s ∧
      ∀ (m : ℕ) (b : Bool) (y : Fin (dimA m) → ℚ) (δ : ℚ),
        s (Cited.pointQuery (dimA m) (outerR m) (nameCode m b) y δ) =
          Cited.encOptVec (sepOracle (gamA pub) pub.prm.ν m b y) := by
  intro pub
  obtain ⟨f, hf, ef⟩ := PolyElimination.poly_eliminate
  obtain ⟨s, hs, es⟩ := pc_encCitedOptVec.comp (pc_normalizeDirection.comp
    ((pc_runtimeFirstCut hf (gamA pub) pub.prm.ν).comp pc_readSep))
  refine ⟨s, hs, fun m b y δ => ?_⟩
  simp only [Codec.bits_encode] at es
  rw [es, readSep_pointQuery, runtimeFirstCut_ofFn f ef, normalizeDirection_directionOf]
  exact encCitedOptVec_eq _

end PurePrivacy1694.KST81.A24
