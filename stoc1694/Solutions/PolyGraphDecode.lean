import Solutions.KSMainStatement
import Solutions.PolyListOps

set_option autoImplicit false

/-!
# Decoding the canonical graph encoding in polynomial bit time

The unary prefix supplies the dimension. Each read uses the row-major
position of the ordered pair with its smaller endpoint first.
-/

namespace PurePrivacy1694.PolyCertificate

open Polynomial PolyComputable

abbrev BoolGrid := List (List Bool)

private abbrev boolVecCodec := Codec.list Codec.bool

abbrev boolGridCodec := Codec.list boolVecCodec

/-- Enumerate the Boolean rows in increasing vertex order. -/
def encodeBoolGrid {n : ℕ} (a : Fin n → Fin n → Bool) : BoolGrid :=
  List.ofFn (fun i => List.ofFn (a i))

private abbrev MoveState := List Bool × List Bool
private abbrev moveCodec := Codec.bits.prod boolVecCodec

private def moveStep (p : Bool → Bool) (s : MoveState) : MoveState :=
  match s.1 with
  | [] => s
  | b :: tail => bif p b then (tail, b :: s.2) else s

private theorem poly_moveStep (p : Bool → Bool) : PolyComputable moveCodec moveCodec (moveStep p) := by
  have head : PolyComputable moveCodec Codec.bool (fun s => s.1.headD false) :=
    (bits_headD false).comp fst
  have empty : PolyComputable moveCodec Codec.bool (fun s => s.1.isEmpty) :=
    bits_isEmpty.comp fst
  have move : PolyComputable moveCodec moveCodec (fun s => (s.1.tail, s.1.headD false :: s.2)) :=
    (bits_tail.comp fst).pair (list_cons.comp (head.pair snd))
  exact (cond empty id (cond ((bool_fun p).comp head) move id)).congr
    (fun s => by rcases s with ⟨_ | ⟨b, l⟩, acc⟩ <;> rfl)

private def moveDone (p : Bool → Bool) (s : MoveState) : MoveState :=
  (s.1.dropWhile p, (s.1.takeWhile p).reverse ++ s.2)

private theorem moveStep_finish (p : Bool → Bool) (w acc : List Bool) :
    (moveStep p)^[w.length] (w, acc) = moveDone p (w, acc) := by
  induction w generalizing acc with
  | nil => rfl
  | cons b w ih =>
    cases h : p b with
    | false =>
      have fixed : moveStep p (b :: w, acc) = (b :: w, acc) := by simp [moveStep, h]
      rw [Function.iterate_fixed fixed]
      simp [moveDone, h]
    | true =>
      rw [List.length_cons, Function.iterate_succ_apply]
      have hm : moveStep p (b :: w, acc) = (w, b :: acc) := by simp [moveStep, h]
      rw [hm, ih]
      simp [moveDone, h]

private theorem moveDone_fixed (p : Bool → Bool) (s : MoveState) :
    moveStep p (moveDone p s) = moveDone p s := by
  rcases s with ⟨w, acc⟩
  induction w generalizing acc with
  | nil => rfl
  | cons b w ih =>
    cases h : p b with
    | false => simp [moveDone, moveStep, h]
    | true =>
      have hdone : moveDone p (b :: w, acc) = moveDone p (w, b :: acc) := by
        simp [moveDone, h]
      rw [hdone]
      exact ih _

private def movePotential (s : MoveState) : ℕ :=
  4 * s.1.length + (boolVecCodec.encode s.2).length

private theorem movePotential_le_step (p : Bool → Bool) (s : MoveState) :
    movePotential (moveStep p s) ≤ movePotential s := by
  rcases s with ⟨_ | ⟨b, l⟩, acc⟩
  · exact le_rfl
  · cases h : p b
    · simp [moveStep, h]
    · simp only [moveStep, h, cond_true, movePotential, boolVecCodec,
        Codec.list_encode_cons, Codec.bool_encode, List.length_cons, List.length_nil, bitPair_length]
      omega

private theorem poly_moveDone (p : Bool → Bool) : PolyComputable moveCodec moveCodec (moveDone p) := by
  refine (poly_moveStep p).iterate_fixed X (2 * X + 1) (fun s => ?_)
  have hbase : movePotential s ≤ 2 * (moveCodec.encode s).length := by
    simp only [moveCodec, movePotential, Codec.prod_encode_length, Codec.bits_encode]
    omega
  refine ⟨s.1.length, ?_, moveStep_finish p s.1 s.2, moveDone_fixed p s, ?_⟩
  · simp only [moveCodec, Codec.prod_encode_length, Codec.bits_encode, eval_X]
    omega
  · intro k _
    have hbudget := (iterate_potential_le movePotential (movePotential_le_step p) k s).trans hbase
    simp only [moveCodec, movePotential, Codec.prod_encode_length, Codec.bits_encode,
      eval_add, eval_mul, eval_X, eval_ofNat, eval_one] at hbudget ⊢
    omega

private theorem poly_packBits : PolyComputable Codec.bits boolVecCodec (fun w : List Bool => w) := by
  have move : PolyComputable Codec.bits moveCodec (fun w => moveDone (fun _ => true) (w, [])) :=
    (poly_moveDone (fun _ => true)).comp (id.pair (const []))
  exact (list_reverse.comp (snd.comp move)).congr (fun w => by simp [moveDone])

private abbrev framedCodec := boolVecCodec.prod boolVecCodec

private def frame (w : List Bool) : List Bool × List Bool :=
  ((w.dropWhile (fun b => b)).tail, (w.takeWhile (fun b => b)).reverse)

private theorem poly_frame : PolyComputable Codec.bits framedCodec frame := by
  have header : PolyComputable Codec.bits moveCodec (fun w => moveDone (fun b => b) (w, [])) :=
    (poly_moveDone (fun b => b)).comp (id.pair (const []))
  exact ((poly_packBits.comp (bits_tail.comp (fst.comp header))).pair (snd.comp header)).congr
    (fun w => by simp [moveDone, frame])

private def payload {n : ℕ} (G : KSMain.Graph n) : List Bool :=
  (List.finRange n).flatMap fun i => (List.finRange n).map
    fun j => if h : i < j then G ⟨(i, j), h⟩ else false

private theorem frame_encodeGraph {n : ℕ} (G : KSMain.Graph n) :
    frame (KSMain.encodeGraph G) = (payload G, List.replicate n true) := by
  have hp : ∀ b ∈ List.replicate n true, (fun c : Bool => c) b := by
    intro b hb
    exact (List.eq_of_mem_replicate hb) ▸ rfl
  change frame (List.replicate n true ++ false :: payload G) = _
  rw [frame, List.dropWhile_append_of_pos hp, List.takeWhile_append_of_pos hp]
  simp

private theorem mapIdx_ofFn_eq {α β : Type*} {n : ℕ} (l : Fin n → α) (f : ℕ → α → β) :
    (List.ofFn l).mapIdx f = List.ofFn (fun i => f i.val (l i)) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

private theorem flatten_finRange {α : Type*} {m n : ℕ} (f : Fin m → Fin n → α) :
    (List.finRange m).flatMap (fun i => (List.finRange n).map (f i)) =
      List.ofFn (fun t : Fin (m * n) => f (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) := by
  rw [List.ofFn_mul]
  unfold List.flatMap
  simp only [← List.ofFn_eq_map]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have hp : (⟨i.val * n + j.val, by
      calc
        i.val * n + j.val < (i.val + 1) * n := by
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.add_lt_add_left j.isLt _
        _ ≤ m * n := Nat.mul_le_mul_right _ i.isLt⟩ : Fin (m * n)) =
      finProdFinEquiv (i, j) := by
    apply Fin.ext
    change i.val * n + j.val = j.val + n * i.val
    ac_rfl
  rw [hp, Equiv.symm_apply_apply]

private theorem flatEntry {α : Type*} {m n : ℕ} (f : Fin m → Fin n → α)
    (i : Fin m) (j : Fin n) :
    ((List.finRange m).flatMap (fun a => (List.finRange n).map (f a)))[i.val * n + j.val]? =
      some (f i j) := by
  have hidx : i.val * n + j.val = (finProdFinEquiv (i, j)).val := by
    change i.val * n + j.val = j.val + n * i.val
    ac_rfl
  rw [hidx, flatten_finRange]
  have hlt : (finProdFinEquiv (i, j)).val <
      (List.ofFn (fun t : Fin (m * n) => f (finProdFinEquiv.symm t).1
        (finProdFinEquiv.symm t).2)).length := by
    rw [List.length_ofFn]
    exact (finProdFinEquiv (i, j)).isLt
  rw [List.getElem?_eq_getElem hlt, List.getElem_ofFn]
  change some (f (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2) = _
  rw [Equiv.symm_apply_apply]

private def linearIndex (n i j : ℕ) : ℕ :=
  bif i ≤ j then i * n + j else j * n + i

private def readCell (s : List Bool × List Bool) (i j : ℕ) : Bool :=
  s.1[linearIndex s.2.length i j]?.getD false

private def decodeBody (s : List Bool × List Bool) : BoolGrid :=
  s.2.mapIdx (fun i _ => s.2.mapIdx (fun j _ => readCell s i j))

private theorem readCell_encode {n : ℕ} (G : KSMain.Graph n) (i j : Fin n) :
    readCell (payload G, List.replicate n true) i.val j.val = KSMain.adj G i j := by
  have hij := flatEntry (fun a b : Fin n => if h : a < b then G ⟨(a, b), h⟩ else false) i j
  have hji := flatEntry (fun a b : Fin n => if h : a < b then G ⟨(a, b), h⟩ else false) j i
  change (payload G)[i.val * n + j.val]? = _ at hij
  change (payload G)[j.val * n + i.val]? = _ at hji
  by_cases h : i ≤ j
  · have hv : i.val ≤ j.val := h
    simp only [readCell, linearIndex, List.length_replicate, hv, decide_true, cond_true]
    rw [hij]
    have h' : ¬ j < i := not_lt_of_ge h
    by_cases hh : i < j <;> simp [KSMain.adj, hh, h']
  · have hv : ¬ i.val ≤ j.val := h
    have hh : j < i := lt_of_not_ge h
    simp only [readCell, linearIndex, List.length_replicate, hv, decide_false, cond_false]
    rw [hji]
    simp [KSMain.adj, hh, not_lt_of_ge hh.le]

private theorem decodeBody_encode {n : ℕ} (G : KSMain.Graph n) :
    decodeBody (payload G, List.replicate n true) = encodeBoolGrid (KSMain.adj G) := by
  change (List.replicate n true).mapIdx
    (fun i _ => (List.replicate n true).mapIdx
      (fun j _ => readCell (payload G, List.replicate n true) i j)) = _
  rw [← List.ofFn_const n true]
  simp only [mapIdx_ofFn_eq]
  simp only [List.ofFn_const, readCell_encode, encodeBoolGrid]

private abbrev indicesCodec := Codec.nat.prod Codec.nat
private abbrev cellCodec := framedCodec.prod indicesCodec

private theorem poly_readCell : PolyComputable cellCodec Codec.bool
    (fun s : (List Bool × List Bool) × ℕ × ℕ => readCell s.1 s.2.1 s.2.2) := by
  have bits : PolyComputable cellCodec boolVecCodec (fun s => s.1.1) := fst.comp fst
  have width : PolyComputable cellCodec Codec.nat (fun s => s.1.2.length) :=
    list_length.comp (snd.comp fst)
  have i : PolyComputable cellCodec Codec.nat (fun s => s.2.1) := fst.comp snd
  have j : PolyComputable cellCodec Codec.nat (fun s => s.2.2) := snd.comp snd
  have upper := nat_add.comp ((nat_mul.comp (i.pair width)).pair j)
  have lower := nat_add.comp ((nat_mul.comp (j.pair width)).pair i)
  have index := cond (nat_le.comp (i.pair j)) upper lower
  exact (list_getD false).comp (bits.pair index)

private abbrev cellContext := framedCodec.prod Codec.nat
private abbrev indexArg := Codec.nat.prod Codec.bool

private theorem poly_cellWithContext : PolyComputable (cellContext.prod indexArg) Codec.bool
    (fun s : ((List Bool × List Bool) × ℕ) × ℕ × Bool => readCell s.1.1 s.1.2 s.2.1) := by
  have data : PolyComputable (cellContext.prod indexArg) framedCodec (fun s => s.1.1) :=
    fst.comp fst
  have i : PolyComputable (cellContext.prod indexArg) Codec.nat (fun s => s.1.2) :=
    snd.comp fst
  have j : PolyComputable (cellContext.prod indexArg) Codec.nat (fun s => s.2.1) :=
    fst.comp snd
  have inp : PolyComputable (cellContext.prod indexArg) cellCodec
      (fun s => (s.1.1, s.1.2, s.2.1)) := data.pair (i.pair j)
  exact PolyComputable.comp
    (f := fun s : (List Bool × List Bool) × ℕ × ℕ => readCell s.1 s.2.1 s.2.2)
    (g := fun s : ((List Bool × List Bool) × ℕ) × ℕ × Bool => (s.1.1, s.1.2, s.2.1))
    poly_readCell inp

private theorem poly_rowWithContext :
    PolyComputable (framedCodec.prod indexArg) boolVecCodec
      (fun s : (List Bool × List Bool) × ℕ × Bool =>
        s.1.2.mapIdx (fun j _ => readCell s.1 s.2.1 j)) := by
  have inp : PolyComputable (framedCodec.prod indexArg) (cellContext.prod boolVecCodec)
      (fun s => ((s.1, s.2.1), s.1.2)) :=
    (fst.pair (fst.comp snd)).pair (snd.comp fst)
  have run : PolyComputable (cellContext.prod boolVecCodec) boolVecCodec
      (fun s : ((List Bool × List Bool) × ℕ) × List Bool =>
        s.2.mapIdx (fun j _ => readCell s.1.1 s.1.2 j)) :=
    list_mapWithIndex poly_cellWithContext
  exact run.comp inp

private theorem poly_decodeBody : PolyComputable framedCodec boolGridCodec decodeBody := by
  have inp : PolyComputable framedCodec (framedCodec.prod boolVecCodec) (fun s => (s, s.2)) :=
    id.pair snd
  exact (list_mapWithIndex poly_rowWithContext).comp inp

/-- One uniform polynomial bit map converts the canonical graph word to the
encoded symmetric Boolean adjacency matrix. -/
theorem poly_decodeGraph :
    ∃ F : List Bool → List Bool, PolyBit F ∧ ∀ {n : ℕ} (G : KSMain.Graph n),
      F (KSMain.encodeGraph G) = boolGridCodec.encode (encodeBoolGrid (KSMain.adj G)) := by
  obtain ⟨F, hF, eF⟩ := poly_decodeBody.comp poly_frame
  refine ⟨F, hF, ?_⟩
  intro n G
  change F (Codec.bits.encode (KSMain.encodeGraph G)) = _
  rw [eF]
  change boolGridCodec.encode (decodeBody (frame (KSMain.encodeGraph G))) = _
  rw [frame_encodeGraph, decodeBody_encode]

end PurePrivacy1694.PolyCertificate
