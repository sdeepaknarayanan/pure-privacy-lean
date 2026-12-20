import Solutions.KSA27MatrixLayout
import Solutions.KSA27Lift

set_option autoImplicit false

namespace PurePrivacy1694.KST81.A27

open PolyComputable

abbrev scoreNameCodec := unaryCodec.prod (Codec.bits.prod vec)

def scoreName (m : ℕ) (T : List Bool) (z : List ℚ) : List Bool :=
  scoreNameCodec.encode (m, T, z)

abbrev scoreArgs := scoreNameCodec.prod (grid.prod ratCodec)

theorem pc_readScoreName :
    PolyComputable Codec.bits scoreNameCodec scoreNameCodec.decode :=
  pc_runDecodePair pc_runBitsToUnary (pc_runDecodePair id pc_runVecDecode)

def vectorPrefix (n : ℕ) (v : List ℚ) : List ℚ := (List.range n).map (getRat v)

theorem pc_vectorPrefix :
    PolyComputable (unaryCodec.prod vec) vec (fun x => vectorPrefix x.1 x.2) :=
  (pc_tabulate pc_getRat).comp (snd.pair fst)

theorem vectorPrefix_basePoint {N : ℕ} (q : Fin (N + 1) → ℚ) :
    vectorPrefix N (List.ofFn q) = List.ofFn (basePoint q) := by
  rw [vectorPrefix, tabulate_ofFn]
  exact congrArg List.ofFn (funext fun i => getRat_ofFn q i.castSucc)

theorem ofFn_snoc_rat {N : ℕ} (q : Fin N → ℚ) (a : ℚ) :
    List.ofFn (Fin.snoc q a) = List.ofFn q ++ [a] := by
  simpa only [Fin.snoc_castSucc, Fin.snoc_last] using
    (List.ofFn_succ_last (f := Fin.snoc q a))

theorem pc_appendRat :
    PolyComputable (vec.prod ratCodec) vec (fun x => x.1 ++ [x.2]) :=
  list_append.comp (fst.pair (list_cons.comp (snd.pair (const []))))

def pointWord (N : ℕ) (R : ℚ) (name : List Bool) (y : List ℚ) (δ : ℚ) : List Bool :=
  bitPair (Cited.instanceCode N R name) (bitPair (Cited.encRatList y) (Cited.encRat δ))

theorem pc_pointWord :
    PolyComputable (unaryCodec.prod (ratCodec.prod (Codec.bits.prod (vec.prod ratCodec))))
      Codec.bits (fun x => pointWord x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  let c := unaryCodec.prod (ratCodec.prod (Codec.bits.prod (vec.prod ratCodec)))
  have hn : PolyComputable c unaryCodec Prod.fst := fst
  have hr : PolyComputable c ratCodec (fun x => x.2.1) := fst.comp snd
  have hw : PolyComputable c Codec.bits (fun x => x.2.2.1) := fst.comp (snd.comp snd)
  have hv : PolyComputable c vec (fun x => x.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have he : PolyComputable c ratCodec (fun x => x.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  exact (pc_runEncode (Codec.bits.prod (Codec.bits.prod Codec.bits))).comp
    ((A24.pc_a24InstanceCode.comp (hn.pair (hr.pair hw))).pair
      ((A24.pc_encCitedVec.comp hv).pair ((pc_runEncode ratCodec).comp he)))

end PurePrivacy1694.KST81.A27
