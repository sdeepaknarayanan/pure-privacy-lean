import Solutions.KSA24MatCost
import Solutions.KSA24QueryCost

set_option autoImplicit false

namespace PurePrivacy1694.KST81.A24

open PolyComputable PurePrivacy1694.KSA37

private def centerCoord (n k : ℕ) : ℚ :=
  if k / n = k % n then
    if k / n = n - 1 then 1 else 1 / (n : ℚ)
  else 0

private def runtimeCenter (n : ℕ) : List ℚ :=
  (List.range (n * n)).map (centerCoord n)

private theorem pc_centerCoord :
    PolyComputable (unaryCodec.prod Codec.nat) ratCodec (fun x => centerCoord x.1 x.2) := by
  let src := unaryCodec.prod Codec.nat
  have hn : PolyComputable src Codec.nat Prod.fst := pc_unaryToNat.comp fst
  have hk : PolyComputable src Codec.nat Prod.snd := snd
  have hi := nat_div.comp (hk.pair hn)
  have hj := nat_mod.comp (hk.pair hn)
  have hdiag := (pc_eq Codec.nat).comp (hi.pair hj)
  have hl := nat_sub.comp (hn.pair (const 1))
  have hlast := (pc_eq Codec.nat).comp (hi.pair hl)
  have hinv := ratArithContract.div.comp ((const 1).pair (pc_runNatRat.comp hn))
  exact (cond hdiag (cond hlast (const 1) hinv) (const 0)).congr fun x => by
    simp [centerCoord, Bool.cond_eq_ite]

private theorem pc_runtimeCenter : PolyComputable unaryCodec runVecCodec runtimeCenter := by
  have hcount : PolyComputable unaryCodec unaryCodec (fun n => n * n) :=
    pc_unaryMul.comp (id.pair id)
  exact (pc_map (g := centerCoord) pc_centerCoord).comp (id.pair (pc_a24Indices.comp hcount))

private theorem runtimeCenter_ofFn (m : ℕ) :
    runtimeCenter (m + 1) = List.ofFn (center m) := by
  rw [runtimeCenter, a24Range_ofFn, List.map_ofFn]
  apply congrArg List.ofFn
  funext k
  simp [centerCoord, center, finProdFinEquiv, Fin.ext_iff, Fin.divNat, Fin.modNat]

private def theta (m : ℕ) (eps : ℚ) : ℚ :=
  eps / (rBall m + eps)

private theorem pc_theta :
    PolyComputable (unaryCodec.prod ratCodec) ratCodec (fun x => theta x.1 x.2) :=
  ratArithContract.div.comp (snd.pair (ratArithContract.add.comp ((pc_rBall.comp fst).pair snd)))

private abbrev answerCodec := Codec.bool.prod runVecCodec

private def runtimeSolPoint (m : ℕ) (eps : ℚ) (a : Bool × List ℚ) : List ℚ :=
  let c := runtimeCenter (m + 1)
  if a.1 then
    runVecAdd (runVecScale (1 - theta m eps) a.2) (runVecScale (theta m eps) c)
  else c

private theorem pc_runtimeSolPoint :
    PolyComputable (unaryCodec.prod (ratCodec.prod answerCodec)) runVecCodec
      (fun x => runtimeSolPoint x.1 x.2.1 x.2.2) := by
  let src := unaryCodec.prod (ratCodec.prod answerCodec)
  have hm : PolyComputable src unaryCodec Prod.fst := fst
  have hE : PolyComputable src ratCodec (fun x => x.2.1) := fst.comp snd
  have hA : PolyComputable src answerCodec (fun x => x.2.2) := snd.comp snd
  have hc := pc_runtimeCenter.comp (pc_unarySucc.comp hm)
  have hθ := pc_theta.comp (hm.pair hE)
  have hθ' := ratArithContract.sub.comp ((const 1).pair hθ)
  have hy := pc_runVecScale.comp (hθ'.pair (snd.comp hA))
  have hcenter := pc_runVecScale.comp (hθ.pair hc)
  exact (cond (fst.comp hA) (pc_runVecAdd.comp (hy.pair hcenter)) hc).congr fun x => by
    simp [runtimeSolPoint, Bool.cond_eq_ite]

private theorem runtimeSolPoint_ofFn (m : ℕ) (eps : ℚ)
    (a : Option (Fin (dimA m) → ℚ)) :
    runtimeSolPoint m eps (a.isSome, (a.map List.ofFn).getD []) = List.ofFn (solPoint m eps a) := by
  cases a with
  | none => exact runtimeCenter_ofFn m
  | some y =>
    change runVecAdd (runVecScale (1 - theta m eps) (List.ofFn y))
      (runVecScale (theta m eps) (runtimeCenter (m + 1))) = List.ofFn (contract m eps y)
    rw [runtimeCenter_ofFn, runVecScale_ofFn, runVecScale_ofFn, runVecAdd_ofFn]
    rfl

private theorem pc_postDot :
    PolyComputable (runVecCodec.prod runVecCodec) ratCodec (fun x => PolyElimination.runtimeDot x.1 x.2) := by
  let src := runVecCodec.prod (Codec.nat.prod ratCodec)
  have hy : PolyComputable src ratCodec (fun x => x.1[x.2.1]?.getD 0) :=
    (list_getD (c := ratCodec) 0).comp (fst.pair (fst.comp snd))
  have ha : PolyComputable src ratCodec (fun x => x.2.2) := snd.comp snd
  have hterm : PolyComputable src ratCodec (fun x => x.2.2 * x.1[x.2.1]?.getD 0) :=
    ratArithContract.mul.comp (ha.pair hy)
  have hmap := list_mapWithIndex hterm
  exact pc_a24SumRat.comp (hmap.comp (snd.pair fst))

private theorem postDot_ofFn {n : ℕ} (a p : Fin n → ℚ) :
    PolyElimination.runtimeDot (List.ofFn a) (List.ofFn p) = ∑ i, a i * p i := by
  rw [PolyElimination.runtimeDot, PolyCertificate.mapIdx_ofFn, List.sum_ofFn]
  simp only [a24GetD_ofFn]

private abbrev resultCodec := ratCodec.prod (ratCodec.prod runGridCodec)
private abbrev valsCodec :=
  unaryCodec.prod (runGridCodec.prod (answerCodec.prod answerCodec))

private def runtimeVals {d γ ε : ℝ} (pub : A37Public d γ ε) (m : ℕ) (Q : List (List ℚ))
    (aV aW : Bool × List ℚ) : ℚ × ℚ × List (List ℚ) :=
  let eps := queryPrecision pub m Q
  let v := runtimeSolPoint m eps aV
  let w := runtimeSolPoint m eps aW
  let a := objectiveList pub.η m Q
  let base := runtimeQuadEntry Q m m
  (base + PolyElimination.runtimeDot a v, base + PolyElimination.runtimeDot a w,
    runtimeMatOf (m + 1) v)

private theorem pc_runtimeVals {d γ ε : ℝ} (pub : A37Public d γ ε) :
    PolyComputable valsCodec resultCodec (fun x => runtimeVals pub x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have hm : PolyComputable valsCodec unaryCodec Prod.fst := fst
  have hQ : PolyComputable valsCodec runGridCodec (fun x => x.2.1) := fst.comp snd
  have hV : PolyComputable valsCodec answerCodec (fun x => x.2.2.1) := fst.comp (snd.comp snd)
  have hW : PolyComputable valsCodec answerCodec (fun x => x.2.2.2) := snd.comp (snd.comp snd)
  have he := (pc_queryPrecision pub).comp (hm.pair hQ)
  have hv := pc_runtimeSolPoint.comp (hm.pair (he.pair hV))
  have hw := pc_runtimeSolPoint.comp (hm.pair (he.pair hW))
  have ha := (pc_objectiveList pub.η).comp (hm.pair hQ)
  have hm' := pc_unaryToNat.comp hm
  have hb := pc_runtimeQuadEntry.comp (hQ.pair (hm'.pair hm'))
  have hl := ratArithContract.add.comp (hb.pair (pc_postDot.comp (ha.pair hv)))
  have hr := ratArithContract.add.comp (hb.pair (pc_postDot.comp (ha.pair hw)))
  have hX := pc_matOf.comp ((pc_unarySucc.comp hm).pair hv)
  exact hl.pair (hr.pair hX)

private theorem runtimeVals_ofFn {d γ ε : ℝ} (pub : A37Public d γ ε) (m : ℕ)
    (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ) (aV aW : Option (Fin (dimA m) → ℚ)) :
    runtimeVals pub m (List.ofFn fun i => List.ofFn (Q i))
      (aV.isSome, (aV.map List.ofFn).getD []) (aW.isSome, (aW.map List.ofFn).getD []) =
      ((a24Vals pub m Q aV aW).1, (a24Vals pub m Q aV aW).2.1,
        List.ofFn fun i => List.ofFn ((a24Vals pub m Q aV aW).2.2 i)) := by
  have hbase : runtimeQuadEntry (List.ofFn fun i => List.ofFn (Q i)) m m =
      Q (Fin.last m) (Fin.last m) := runtimeQuadEntry_ofFn Q (Fin.last m) (Fin.last m)
  simp only [runtimeVals, queryPrecision_ofFn, runtimeSolPoint_ofFn, objectiveList_ofFn,
    hbase, postDot_ofFn, runtimeMatOf_ofFn, a24Vals, objQ]

private def zeroGrid (Q : List (List ℚ)) : List (List ℚ) :=
  Q.map fun row => row.map fun _ => 0

private theorem pc_zeroGrid : PolyComputable runGridCodec runGridCodec zeroGrid := by
  have hentry : PolyComputable (Codec.bool.prod ratCodec) ratCodec (fun _ => 0) := const 0
  have hrow := pc_map (g := fun (_ : Bool) (_ : ℚ) => (0 : ℚ)) hentry
  exact (pc_map (g := fun (_ : Bool) (row : List ℚ) => row.map fun _ => (0 : ℚ)) hrow).comp ((const false).pair id)

private theorem zeroGrid_ofFn {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ) :
    zeroGrid (List.ofFn fun i => List.ofFn (Q i)) =
      List.ofFn (fun i => List.ofFn ((0 : Matrix (Fin n) (Fin n) ℚ) i)) := by
  unfold zeroGrid
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  change (List.ofFn (Q i)).map (fun _ => (0 : ℚ)) = List.ofFn ((0 : Matrix (Fin n) (Fin n) ℚ) i)
  rw [List.map_ofFn]
  rfl

private def runtimePost {d γ ε : ℝ} (pub : A37Public d γ ε) (Q : List (List ℚ))
    (w : List Bool) : ℚ × ℚ × List (List ℚ) :=
  if Q.length < 4 then (0, 0, zeroGrid Q)
  else runtimeVals pub (Q.length - 1) Q (readCitedOptVec (bitFst w)) (readCitedOptVec (bitSnd w))

private theorem pc_runtimePost {d γ ε : ℝ} (pub : A37Public d γ ε) :
    PolyComputable (runGridCodec.prod Codec.bits) resultCodec (fun x => runtimePost pub x.1 x.2) := by
  let src := runGridCodec.prod Codec.bits
  have hQ : PolyComputable src runGridCodec Prod.fst := fst
  have hw : PolyComputable src Codec.bits Prod.snd := snd
  have hn := (pc_a24ListLength runVecCodec).comp hQ
  have hs := pc_runNatLt.comp ((pc_unaryToNat.comp hn).pair (const 4))
  have hzero : PolyComputable src resultCodec (fun x => (0, 0, zeroGrid x.1)) :=
    (const 0).pair ((const 0).pair (pc_zeroGrid.comp hQ))
  have hm := pc_unaryPred.comp hn
  have hv := pc_readCitedOptVec.comp ((pc_runBits PolyBit.fst).comp hw)
  have hw' := pc_readCitedOptVec.comp ((pc_runBits PolyBit.snd).comp hw)
  have hlarge := (pc_runtimeVals pub).comp (hm.pair (hQ.pair (hv.pair hw')))
  exact (cond hs hzero hlarge).congr (fun x => by simp [runtimePost, Bool.cond_eq_ite])

/-- Polynomial post-processing for both weak optimization answers in their frozen format. -/
theorem poly_post {d γ ε : ℝ} (pub : A37Public d γ ε) :
    ∃ p : List Bool → List Bool, PolyBit p ∧
      (∀ (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℚ) (w : List Bool), n < 4 →
        p (bitPair (encQMat Q) w) = encA24 ((0, 0, 0) : ℚ × ℚ × Matrix (Fin n) (Fin n) ℚ)) ∧
      ∀ (m : ℕ), 3 ≤ m → ∀ (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ)
        (aV aW : Option (Fin (dimA m) → ℚ)),
        p (bitPair (encQMat Q) (bitPair (Cited.encOptVec aV) (Cited.encOptVec aW))) =
          encA24 (a24Vals pub m Q aV aW) := by
  have hp := (pc_runtimePost pub).comp
    ((pc_readGrid.comp (pc_runBits PolyBit.fst)).pair (pc_runBits PolyBit.snd))
  obtain ⟨p, hp, ep⟩ := hp
  refine ⟨p, hp, ?_, ?_⟩
  · intro n Q w hn
    rw [← Codec.bits_encode (bitPair (encQMat Q) w), ep]
    simp only [bitFst_bitPair, bitSnd_bitPair, readGrid_encQMat, runtimePost, List.length_ofFn,
      if_pos hn, zeroGrid_ofFn, resultCodec, Codec.prod_encode, ratCodec_encode,
      runGridCodec_ofFn, encA24]
  · intro m hm Q aV aW
    rw [← Codec.bits_encode (bitPair (encQMat Q) (bitPair (Cited.encOptVec aV) (Cited.encOptVec aW))), ep]
    have hn : ¬ m + 1 < 4 := by omega
    simp only [bitFst_bitPair, bitSnd_bitPair, readGrid_encQMat, runtimePost, List.length_ofFn,
      if_neg hn, Nat.add_sub_cancel, readCitedOptVec_encOptVec, runtimeVals_ofFn,
      resultCodec, Codec.prod_encode, ratCodec_encode, runGridCodec_ofFn, encA24]

end PurePrivacy1694.KST81.A24
