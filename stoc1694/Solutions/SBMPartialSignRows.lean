import Solutions.KSRunTape
import Solutions.PolyListOps
import Solutions.KSA27VectorCost

set_option autoImplicit false

namespace PurePrivacy1694.SBMPartial

open Polynomial PolyComputable KST81 KSA37

abbrev bitListCodec := Codec.list Codec.bool
abbrev signRowsCodec := Codec.list (Codec.list bitListCodec)
abbrev signInputCodec := unaryCodec.prod (unaryCodec.prod Codec.bits)

private abbrev convertCodec := Codec.bits.prod bitListCodec

private def toListStep (p : List Bool × List Bool) : List Bool × List Bool :=
  if p.1.isEmpty then p else (p.1.tail, p.1.headD false :: p.2)

private theorem poly_toListStep : PolyComputable convertCodec convertCodec toListStep := by
  have old : PolyComputable convertCodec Codec.bits Prod.fst := fst
  have tail := bits_tail.comp old
  have new := list_cons.comp (((bits_headD false).comp old).pair snd)
  exact (cond (bits_isEmpty.comp old) id (tail.pair new)).congr fun s => by
    cases h : s.1.isEmpty <;> simp [toListStep, h]

private theorem toListStep_iterate (w v : List Bool) (j : ℕ) :
    toListStep^[j] (w, v) = (w.drop j, (w.take j).reverse ++ v) := by
  induction j generalizing w v with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    cases w <;> simp [toListStep, ih, List.take_succ_cons, List.drop_succ_cons, List.append_assoc]

private theorem poly_bitsAsList : PolyComputable Codec.bits bitListCodec (fun w => w) := by
  have h := poly_toListStep.iterate_fixed (r := fun s => ([], s.1.reverse ++ s.2)) X (4 * X) (by
    rintro ⟨w, v⟩
    refine ⟨w.length, ?_, by simp [toListStep_iterate], ?_, ?_⟩
    · simp only [eval_X, convertCodec, Codec.prod_encode_length, Codec.bits_encode]
      omega
    · simp [toListStep_iterate, toListStep]
    · intro j hj
      rw [toListStep_iterate]
      have hlen (l : List Bool) : (bitListCodec.encode l).length = 4 * l.length + 1 := by
        induction l with
        | nil => rfl
        | cons b t ih =>
          simp only [bitListCodec, Codec.list_encode_cons, List.length_cons, bitPair_length,
            Codec.bool_encode, List.length_singleton, List.length_nil] at ih ⊢
          omega
      simp only [convertCodec, Codec.prod_encode_length, Codec.bits_encode, List.length_drop,
        List.length_append, List.length_reverse, List.length_take, eval_X, eval_mul, eval_ofNat,
        hlen] at hj ⊢
      omega)
  exact (list_reverse.comp (snd.comp (h.comp (id.pair (const []))))).congr fun w => by
    simp [toListStep_iterate]

/-- Decode row-major sign bits to the list representation used by the SDP
quoting program. Each row has exactly `n` bits, padding only on malformed input. -/
def signRows (n p : ℕ) (s : List Bool) : List (List (List Bool)) :=
  (chunks (n * n) p s).map (chunks n n)

theorem poly_signRows : PolyComputable signInputCodec signRowsCodec
    (fun x : ℕ × ℕ × List Bool => signRows x.1 x.2.1 x.2.2) := by
  have hN : PolyComputable signInputCodec unaryCodec (fun x => x.1) := fst
  have hP : PolyComputable signInputCodec unaryCodec (fun x => x.2.1) := fst.comp snd
  have hS : PolyComputable signInputCodec Codec.bits (fun x => x.2.2) := snd.comp snd
  have outer := pc_chunks.comp ((A27.pc_natSquare.comp hN).pair (hP.pair hS))
  let C := unaryCodec.prod (Codec.nat.prod Codec.bits)
  have n : PolyComputable C unaryCodec (fun x => x.1) := fst
  have code : PolyComputable C Codec.bits (fun x => x.2.2) := snd.comp snd
  have inner := pc_chunks.comp (n.pair (n.pair code))
  have entry : PolyComputable (Codec.bool.prod (Codec.nat.prod Codec.bits)) bitListCodec
      (fun x : Bool × ℕ × List Bool => x.2.2) := poly_bitsAsList.comp (snd.comp snd)
  have castRows : PolyComputable (Codec.list Codec.bits) (Codec.list bitListCodec)
      (fun l : List (List Bool) => l) := by
    refine ((list_mapWithIndex entry).comp ((const false).pair id)).congr ?_
    intro l
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp only [List.getElem_mapIdx]
  have row := castRows.comp inner
  refine ((list_mapWithIndex row).comp (hN.pair outer)).congr ?_
  intro x
  apply List.ext_getElem (by simp [signRows])
  intro i hi hj
  simp only [signRows, List.getElem_map, List.getElem_mapIdx]

private theorem rowBits_at (w : List Bool) (n p : ℕ) (l : Fin p) (i j : Fin n) :
    takeBlock n ((takeList (n * n) (w.drop (l.val * (n * n)))).drop (i.val * n)) j =
      takeBlock (p * (n * n)) w (finProdFinEquiv (l, finProdFinEquiv (i, j))) := by
  have h' : j.val + n * i.val < n * n := by
    simpa only [finProdFinEquiv_apply_val] using (finProdFinEquiv (i, j)).isLt
  have hij : i.val * n + j.val < (takeList (n * n) (w.drop (l.val * (n * n)))).length := by
    rw [takeList_length, show i.val * n + j.val = j.val + n * i.val by ring]
    exact h'
  simp only [takeBlock, List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [List.getElem?_eq_getElem hij]
  simp only [Option.getD_some, takeList, List.getElem_ofFn, takeBlock,
    List.getD_eq_getElem?_getD, List.getElem?_drop, finProdFinEquiv_apply_val]
  congr 2
  ring

/-- A raw tape and the canonical sketch equivalence decode the same signs. -/
theorem signRows_eq (n p : ℕ) (w : List Bool) :
    signRows n p w = List.ofFn (fun l : Fin p => List.ofFn fun i : Fin n =>
      List.ofFn ((sketchEquiv p n).symm (takeBlock (p * (n * n)) w) l i)) := by
  apply List.ext_getElem (by simp [signRows])
  intro l hl hr
  simp only [signRows, List.getElem_map, List.getElem_ofFn]
  rw [chunks_getElem]
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp only [List.getElem_ofFn]
  rw [chunks_getElem]
  unfold takeList
  apply congrArg List.ofFn
  funext j
  exact rowBits_at w n p ⟨l, by simpa using hr⟩ ⟨i, by simpa using hi'⟩ j

end PurePrivacy1694.SBMPartial
