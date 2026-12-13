import Solutions.KSA24Oracle
import Solutions.KSA24Codecs

set_option autoImplicit false

namespace PurePrivacy1694.KST81.A24

open PolyComputable

/-- Enumerate the coordinates of a rectangle in row-major order. -/
def rectTabulate {α : Type} (m n : ℕ) (f : ℕ → ℕ → α) : List (List α) :=
  (List.range m).map fun i => (List.range n).map (f i)

theorem a24Range_ofFn (n : ℕ) : List.range n = List.ofFn (fun i : Fin n => i.val) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

theorem rectTabulate_ofFn {α : Type} (m n : ℕ) (f : ℕ → ℕ → α) :
    rectTabulate m n f = List.ofFn (fun i : Fin m => List.ofFn (fun j : Fin n => f i.val j.val)) := by
  simp only [rectTabulate, a24Range_ofFn, List.map_ofFn]
  rfl

/-- Tabulation of a computable entry function over two unary dimensions. -/
theorem pc_rectTabulate {α β : Type} {c : Codec α} {cb : Codec β} {f : α → ℕ → ℕ → β}
    (hf : PolyComputable (c.prod (Codec.nat.prod Codec.nat)) cb (fun x => f x.1 x.2.1 x.2.2)) :
    PolyComputable (c.prod (unaryCodec.prod unaryCodec)) (Codec.list (Codec.list cb))
      (fun x => rectTabulate x.2.1 x.2.2 (f x.1)) := by
  let cr := (c.prod unaryCodec).prod Codec.nat
  have he : PolyComputable cr (c.prod Codec.nat) (fun x => (x.1.1, x.2)) :=
    (fst.comp fst).pair snd
  have hj : PolyComputable cr (Codec.list Codec.nat) (fun x => List.range x.1.2) :=
    pc_a24Indices.comp (snd.comp fst)
  have hf' : PolyComputable ((c.prod Codec.nat).prod Codec.nat) cb (fun x => f x.1.1 x.1.2 x.2) :=
    hf.comp ((fst.comp fst).pair ((snd.comp fst).pair snd))
  have hrow : PolyComputable cr (Codec.list cb) (fun x => (List.range x.1.2).map (f x.1.1 x.2)) :=
    (pc_map (g := fun e j => f e.1 e.2 j) hf').comp (he.pair hj)
  let src := c.prod (unaryCodec.prod unaryCodec)
  have hctx : PolyComputable src (c.prod unaryCodec) (fun x => (x.1, x.2.2)) :=
    fst.pair (snd.comp snd)
  have hi : PolyComputable src (Codec.list Codec.nat) (fun x => List.range x.2.1) :=
    pc_a24Indices.comp (fst.comp snd)
  exact (pc_map (g := fun e i => (List.range e.2).map (f e.1 i)) hrow).comp (hctx.pair hi)

theorem a24GetD_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (i : Fin n) (d : α) :
    ((List.ofFn f)[i.val]?).getD d = f i := by
  have hi : i.val < (List.ofFn f).length := by simp
  rw [List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_ofFn]

theorem pc_a24SumRat : PolyComputable runVecCodec ratCodec (List.sum : List ℚ → ℚ) :=
  PolyElimination.poly_list_sumRat.encode_congr (fun xs => xs)
    (fun xs => (listEncode_eq_encList PolyRational.citedCodec xs).trans
      (listEncode_eq_encList ratCodec xs).symm) (fun _ => rfl)

/-- Read one coordinate from a row-major lifted point. -/
def runtimeEnt (n : ℕ) (z : List ℚ) (i j : ℕ) : ℚ :=
  z[j + n * i]?.getD 0

theorem pc_runtimeEnt :
    PolyComputable ((unaryCodec.prod runVecCodec).prod (Codec.nat.prod Codec.nat)) ratCodec
      (fun x => runtimeEnt x.1.1 x.1.2 x.2.1 x.2.2) := by
  let src := (unaryCodec.prod runVecCodec).prod (Codec.nat.prod Codec.nat)
  have hn : PolyComputable src Codec.nat (fun x => x.1.1) :=
    pc_unaryToNat.comp (fst.comp fst)
  have hz : PolyComputable src runVecCodec (fun x => x.1.2) := snd.comp fst
  have hi : PolyComputable src Codec.nat (fun x => x.2.1) := fst.comp snd
  have hj : PolyComputable src Codec.nat (fun x => x.2.2) := snd.comp snd
  have hcoord := nat_add.comp (hj.pair (nat_mul.comp (hn.pair hi)))
  exact (list_getD (c := ratCodec) 0).comp (hz.pair hcoord)

theorem runtimeEnt_ofFn {m : ℕ} (z : Fin (dimA m) → ℚ) (i j : Fin (m + 1)) :
    runtimeEnt (m + 1) (List.ofFn z) i.val j.val = ent z i j :=
  a24GetD_ofFn z (slot m i j) 0

private def runtimeDiagSum (n : ℕ) (z : List ℚ) : ℚ :=
  ((List.range (n - 1)).map fun i => runtimeEnt n z i i).sum

private theorem pc_runtimeDiagSum :
    PolyComputable (unaryCodec.prod runVecCodec) ratCodec (fun x => runtimeDiagSum x.1 x.2) := by
  let base := unaryCodec.prod runVecCodec
  have hentry : PolyComputable (base.prod Codec.nat) ratCodec
      (fun x => runtimeEnt x.1.1 x.1.2 x.2 x.2) :=
    pc_runtimeEnt.comp (fst.pair (snd.pair snd))
  have hi : PolyComputable base (Codec.list Codec.nat) (fun x => List.range (x.1 - 1)) :=
    pc_a24Indices.comp (pc_unaryPred.comp fst)
  exact pc_a24SumRat.comp ((pc_map (g := fun e i => runtimeEnt e.1 e.2 i i) hentry).comp (id.pair hi))

private theorem runtimeDiagSum_ofFn {m : ℕ} (z : Fin (dimA m) → ℚ) :
    runtimeDiagSum (m + 1) (List.ofFn z) = ∑ i : Fin m, ent z i.castSucc i.castSucc := by
  rw [runtimeDiagSum, Nat.add_sub_cancel, a24Range_ofFn, List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_congr rfl (fun i _ => runtimeEnt_ofFn z i.castSucc i.castSucc)

private def matrixEntry (n : ℕ) (z : List ℚ) (diag : ℚ) (i j : ℕ) : ℚ :=
  if i = n - 1 ∧ j = n - 1 then 1 - diag else (runtimeEnt n z i j + runtimeEnt n z j i) / 2

private theorem pc_matrixEntry :
    PolyComputable (((unaryCodec.prod runVecCodec).prod ratCodec).prod (Codec.nat.prod Codec.nat))
      ratCodec (fun x => matrixEntry x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2) := by
  let base := unaryCodec.prod runVecCodec
  let src := (base.prod ratCodec).prod (Codec.nat.prod Codec.nat)
  have hb : PolyComputable src base (fun x => x.1.1) := fst.comp fst
  have hd : PolyComputable src ratCodec (fun x => x.1.2) := snd.comp fst
  have hi : PolyComputable src Codec.nat (fun x => x.2.1) := fst.comp snd
  have hj : PolyComputable src Codec.nat (fun x => x.2.2) := snd.comp snd
  have hlast : PolyComputable src Codec.nat (fun x => x.1.1.1 - 1) :=
    pc_unaryToNat.comp (pc_unaryPred.comp (fst.comp hb))
  have hilast := (pc_eq Codec.nat).comp (hi.pair hlast)
  have hjlast := (pc_eq Codec.nat).comp (hj.pair hlast)
  have hlastDiag := pc_and hilast hjlast
  have hLastVal := ratArithContract.sub.comp ((const 1).pair hd)
  have hij := pc_runtimeEnt.comp (hb.pair (hi.pair hj))
  have hji := pc_runtimeEnt.comp (hb.pair (hj.pair hi))
  have hAvg := ratArithContract.div.comp ((ratArithContract.add.comp (hij.pair hji)).pair (const 2))
  refine (cond hlastDiag hLastVal hAvg).congr ?_
  intro x
  simp [matrixEntry, Bool.cond_eq_ite]

/-- Recover the trace-one rational matrix of a lifted point. -/
def runtimeMatOf (n : ℕ) (z : List ℚ) : List (List ℚ) :=
  rectTabulate n n (matrixEntry n z (runtimeDiagSum n z))

theorem pc_matOf :
    PolyComputable (unaryCodec.prod runVecCodec) runGridCodec
      (fun x => runtimeMatOf x.1 x.2) := by
  let base := unaryCodec.prod runVecCodec
  have hc : PolyComputable base (base.prod ratCodec) (fun x => (x, runtimeDiagSum x.1 x.2)) :=
    id.pair pc_runtimeDiagSum
  have hn : PolyComputable base unaryCodec Prod.fst := fst
  exact (pc_rectTabulate
    (f := fun e i j => matrixEntry e.1.1 e.1.2 e.2 i j) pc_matrixEntry).comp
      (hc.pair (hn.pair hn))

theorem runtimeMatOf_ofFn {m : ℕ} (z : Fin (dimA m) → ℚ) :
    runtimeMatOf (m + 1) (List.ofFn z) = List.ofFn (fun i => List.ofFn (matOf z i)) := by
  rw [runtimeMatOf, rectTabulate_ofFn]
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have hlast (k : Fin (m + 1)) : k.val = m + 1 - 1 ↔ k = Fin.last m := by
    simp only [Nat.add_sub_cancel, Fin.ext_iff, Fin.val_last]
  simp only [matrixEntry, matOf_apply, runtimeDiagSum_ofFn, runtimeEnt_ofFn, hlast]

end PurePrivacy1694.KST81.A24
