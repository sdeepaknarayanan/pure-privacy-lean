import Solutions.SBMPartialSDPEdgeLayout
import Solutions.SBMPartialSDPEvaluators
import Solutions.PolyGraphDecode

/-! The centered empirical coefficients are computed from the encoded graph. -/

namespace PurePrivacy1694.SBMPartial.A18

open KSMain KST81 KST81.A24 KST81.A27 PolyComputable PolyCertificate
open scoped BigOperators

private def edgeValueRaw (A : List (List Bool)) (e : ℕ × ℕ) : ℚ :=
  if ((A[e.1]?.getD [])[e.2]?).getD false then 1 else 0

private theorem pc_edgeValueRaw : PolyComputable (boolGridCodec.prod pairCodec) ratCodec
    (fun x => edgeValueRaw x.1 x.2) := by
  let c := boolGridCodec.prod pairCodec
  have hr : PolyComputable c (Codec.list Codec.bool) (fun x => x.1[x.2.1]?.getD []) :=
    (list_getD (c := (Codec.list Codec.bool)) []).comp (fst.pair (fst.comp snd))
  have hb : PolyComputable c Codec.bool (fun x => (x.1[x.2.1]?.getD [])[x.2.2]?.getD false) :=
    (list_getD (c := Codec.bool) false).comp (hr.pair (snd.comp snd))
  exact (cond hb (const 1) (const 0)).congr (fun _ => by simp [edgeValueRaw, Bool.cond_eq_ite])

private theorem pc_chooseTwo : PolyComputable unaryCodec Codec.nat (fun n => n.choose 2) := by
  exact (nat_div2.comp (nat_mul.comp (pc_unaryToNat.pair
    (pc_unaryToNat.comp pc_unaryPred)))).congr (fun _ => by rw [Nat.choose_two_right])

private def rawEmpirical (n : ℕ) (A : List (List Bool)) : List ℚ :=
  let v := (edgePairs n).map (edgeValueRaw A)
  let μ := v.sum / (n.choose 2 : ℚ)
  v.map (fun a => a - μ)

private theorem pc_rawEmpirical :
    PolyComputable (unaryCodec.prod boolGridCodec) vec (fun x => rawEmpirical x.1 x.2) := by
  let c := unaryCodec.prod boolGridCodec
  have hv := (pc_map (g := edgeValueRaw) pc_edgeValueRaw).comp (snd.pair (pc_edgePairs.comp fst))
  have ht : PolyComputable c ratCodec (fun x => (x.1.choose 2 : ℚ)) :=
    pc_runNatRat.comp (pc_chooseTwo.comp fst)
  have hμ := ratArithContract.div.comp ((pc_a24SumRat.comp hv).pair ht)
  have hm := pc_map (g := fun (μ a : ℚ) => a - μ) (ratArithContract.sub.comp (snd.pair fst))
  exact (hm.comp (hμ.pair hv)).congr (fun _ => rfl)

private theorem edgeValueRaw_eq {n : ℕ} (G : Graph n) (e : Edge n) :
    edgeValueRaw (encodeBoolGrid (KSMain.adj G)) (edgeVals e) = if G e then 1 else 0 := by
  unfold edgeValueRaw encodeBoolGrid edgeVals
  rw [a24GetD_ofFn, a24GetD_ofFn]
  simp [KSMain.adj, e.property]

private theorem rawEmpirical_eq {n : ℕ} (G : Graph n) :
    rawEmpirical n (encodeBoolGrid (KSMain.adj G)) =
      List.ofFn (empiricalCoefficients (orderedEdgeIndex n) G) := by
  have hv : List.map (edgeValueRaw (encodeBoolGrid (KSMain.adj G))) (edgePairs n) =
      List.ofFn (fun k => if G (orderedEdgeIndex n k) then (1 : ℚ) else 0) := by
    rw [edgePairs_eq_ofFn, List.map_ofFn]
    exact congrArg List.ofFn (funext fun k => edgeValueRaw_eq G (orderedEdgeIndex n k))
  have ht : (∑ k, if G (orderedEdgeIndex n k) then (1 : ℚ) else 0) =
      ∑ e : Edge n, if G e then (1 : ℚ) else 0 :=
    Fintype.sum_equiv (orderedEdgeIndex n) _ _ (fun _ => rfl)
  unfold rawEmpirical
  rw [hv]
  dsimp only
  rw [List.sum_ofFn, ht, List.map_ofFn]
  rfl

abbrev empiricalInputCodec := unaryCodec.prod Codec.bits

/-- One bit machine produces the sorted edge-coordinate coefficients of
the empirical objective from unary dimension and the standard graph encoding. -/
theorem poly_empiricalCoefficients :
    ∃ f : List Bool → List Bool, PolyBit f ∧
      ∀ {n : ℕ} (G : Graph n),
        f (empiricalInputCodec.encode (n, encodeGraph G)) =
          vec.encode (List.ofFn (empiricalCoefficients (orderedEdgeIndex n) G)) := by
  obtain ⟨decode, he, dec⟩ := poly_decodeGraph
  obtain ⟨eval, hp, ev⟩ := pc_rawEmpirical
  let f := fun xs => eval (bitPair (bitFst xs) (decode (bitSnd xs)))
  refine ⟨f, .comp hp (.pair .fst (.comp he .snd)), fun {n} G => ?_⟩
  change eval (bitPair (bitFst (bitPair (unaryCodec.encode n) (encodeGraph G)))
    (decode (bitSnd (bitPair (unaryCodec.encode n) (encodeGraph G))))) = _
  rw [bitFst_bitPair, bitSnd_bitPair, dec]
  change eval ((unaryCodec.prod boolGridCodec).encode (n, encodeBoolGrid (KSMain.adj G))) = _
  rw [ev]
  dsimp only
  rw [rawEmpirical_eq]

end PurePrivacy1694.SBMPartial.A18
