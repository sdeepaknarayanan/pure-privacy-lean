import Solutions.KSA28Instance
import Solutions.KSA27ScoreFormats
import Solutions.KSA27ChartCost
import Solutions.PolyEvalRootCost

set_option autoImplicit false

namespace PurePrivacy1694.KST81.A28

open KSA37 A27 PolyComputable

variable {d γ ε : ℝ} (pub : A37Public d γ ε)

def precisionFor (t : ℚ) : ℕ := (Cited.encRat t).length

theorem pc_precisionFor : PolyComputable ratCodec unaryCodec precisionFor :=
  pc_runBitsToUnary.comp (pc_runEncode ratCodec)

def memScoreTolerance (n : ℕ) (δ : ℚ) : ℚ :=
  δ / (8 * (1 + (n : ℚ) * pub.prm.β))

def memChartTolerance (n : ℕ) (δ : ℚ) : ℚ :=
  δ / (8 * (1 + (n : ℚ) * ((pub.prm.R : ℚ) + 2) / pub.prm.σ ^ 2))

theorem pc_memScoreTolerance :
    PolyComputable (unaryCodec.prod ratCodec) ratCodec (fun x => memScoreTolerance pub x.1 x.2) := by
  have hn : PolyComputable (unaryCodec.prod ratCodec) ratCodec (fun x => (x.1 : ℚ)) :=
    pc_runNatRat.comp (pc_unaryToNat.comp fst)
  have hβ := ratArithContract.mul.comp (hn.pair (const pub.prm.β))
  have hD := ratArithContract.mul.comp ((const 8).pair
    (ratArithContract.add.comp ((const 1).pair hβ)))
  exact ratArithContract.div.comp (snd.pair hD)

theorem pc_memChartTolerance :
    PolyComputable (unaryCodec.prod ratCodec) ratCodec (fun x => memChartTolerance pub x.1 x.2) := by
  have hn : PolyComputable (unaryCodec.prod ratCodec) ratCodec (fun x => (x.1 : ℚ)) :=
    pc_runNatRat.comp (pc_unaryToNat.comp fst)
  have hA := ratArithContract.mul.comp (hn.pair (const ((pub.prm.R : ℚ) + 2)))
  have hβ := ratArithContract.div.comp (hA.pair (const (pub.prm.σ ^ (2 : ℕ) : ℚ)))
  have hD := ratArithContract.mul.comp ((const 8).pair
    (ratArithContract.add.comp ((const 1).pair hβ)))
  exact ratArithContract.div.comp (snd.pair hD)

def sqrtUpper (k : ℕ) (x : ℚ) : ℚ := (PolyEvalRoot.sqrtRat k x).2

theorem pc_sqrtUpper :
    PolyComputable (unaryCodec.prod ratCodec) ratCodec (fun x => sqrtUpper x.1 x.2) := by
  have hs := PolyEvalRoot.poly_sqrtRat.comp (((pc_runEncode unaryCodec).comp fst).pair snd)
  exact (snd.comp hs).congr (fun x => by simp [sqrtUpper])

def vectorSlice (start count : ℕ) (x : List ℚ) : List ℚ :=
  (List.range count).map (fun i => getRat x (start + i))

theorem pc_vectorSlice :
    PolyComputable (unaryCodec.prod (unaryCodec.prod vec)) vec
      (fun x => vectorSlice x.1 x.2.1 x.2.2) := by
  let c := (unaryCodec.prod vec).prod Codec.nat
  let src := unaryCodec.prod (unaryCodec.prod vec)
  have hs : PolyComputable c Codec.nat (fun x => x.1.1) :=
    pc_unaryToNat.comp (fst.comp fst)
  have hv : PolyComputable c vec (fun x => x.1.2) := snd.comp fst
  have hi := nat_add.comp (hs.pair snd)
  have he : PolyComputable c ratCodec (fun x => getRat x.1.2 (x.1.1 + x.2)) :=
    pc_getRat.comp (hv.pair hi)
  have hr : PolyComputable src ((unaryCodec.prod vec).prod unaryCodec)
      (fun x => ((x.1, x.2.2), x.2.1)) :=
    (fst.pair (snd.comp snd)).pair (fst.comp snd)
  exact (pc_tabulate (f := fun x i => getRat x.2 (x.1 + i)) he).comp hr

theorem vectorSlice_ofFn {m j : ℕ} (x : Fin (m + j) → ℚ) :
    vectorSlice m j (List.ofFn x) = List.ofFn (fun i : Fin j => x (Fin.natAdd m i)) := by
  rw [vectorSlice, tabulate_ofFn]
  exact congrArg List.ofFn (funext fun i => getRat_ofFn x (Fin.natAdd m i))

def liftZList (m : ℕ) (zbar x : List ℚ) : List ℚ :=
  runVecAdd zbar (runVecScale (liftScale pub) (vectorPrefix m x))

theorem pc_liftZList :
    PolyComputable (unaryCodec.prod (vec.prod vec)) vec
      (fun x => liftZList pub x.1 x.2.1 x.2.2) :=
  pc_runVecAdd.comp ((fst.comp snd).pair (pc_runVecScale.comp
    ((const (liftScale pub)).pair (pc_vectorPrefix.comp (fst.pair (snd.comp snd))))))

def liftVList (m j : ℕ) (x : List ℚ) : List ℚ :=
  runVecScale (liftScale pub) (vectorSlice m j x)

theorem pc_liftVList :
    PolyComputable (unaryCodec.prod (unaryCodec.prod vec)) vec
      (fun x => liftVList pub x.1 x.2.1 x.2.2) :=
  pc_runVecScale.comp ((const (liftScale pub)).pair pc_vectorSlice)

theorem vectorPrefix_castAdd {m j : ℕ} (x : Fin (m + j) → ℚ) :
    vectorPrefix m (List.ofFn x) = List.ofFn (fun i : Fin m => x (Fin.castAdd j i)) := by
  rw [vectorPrefix, tabulate_ofFn]
  exact congrArg List.ofFn (funext fun i => getRat_ofFn x (Fin.castAdd j i))

theorem liftZList_ofFn {m j : ℕ} (zbar : Fin m → ℚ) (x : Fin (m + j) → ℚ) :
    liftZList pub m (List.ofFn zbar) (List.ofFn x) =
      List.ofFn (fun i : Fin m => (liftCenterQ (j := j) zbar + liftScale pub • x : Fin (m + j) → ℚ) (Fin.castAdd j i)) := by
  simp [liftZList, vectorPrefix_castAdd, liftCenterQ, smul_eq_mul]

theorem liftVList_ofFn {m j : ℕ} (zbar : Fin m → ℚ) (x : Fin (m + j) → ℚ) :
    liftVList pub m j (List.ofFn x) =
      List.ofFn (fun i : Fin j => (liftCenterQ (j := j) zbar + liftScale pub • x : Fin (m + j) → ℚ) (Fin.natAdd m i)) := by
  simp [liftVList, vectorSlice_ofFn, liftCenterQ, smul_eq_mul]

def computeHeight (B n : ℕ) (Fhat distSq vhat : ℚ) : ℚ :=
  vhat + (liftConstant pub B n - (n : ℚ) * pub.prm.β * Fhat +
    (n : ℚ) * distSq / (2 * pub.prm.σ ^ 2)) / (liftDim pub B n : ℚ)

theorem pc_computeHeight (B : ℕ) :
    PolyComputable (unaryCodec.prod (ratCodec.prod (ratCodec.prod ratCodec))) ratCodec
      (fun x => computeHeight pub B x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let c := unaryCodec.prod (ratCodec.prod (ratCodec.prod ratCodec))
  have hn : PolyComputable c unaryCodec Prod.fst := fst
  have hnr : PolyComputable c ratCodec (fun x => (x.1 : ℚ)) :=
    pc_runNatRat.comp (pc_unaryToNat.comp hn)
  have hf : PolyComputable c ratCodec (fun x => x.2.1) := fst.comp snd
  have hd : PolyComputable c ratCodec (fun x => x.2.2.1) := fst.comp (snd.comp snd)
  have hv : PolyComputable c ratCodec (fun x => x.2.2.2) := snd.comp (snd.comp snd)
  have hc : PolyComputable c ratCodec (fun x => liftConstant pub B x.1) :=
    (pc_liftConstant pub B).comp hn
  have hβn : PolyComputable c ratCodec (fun x => (x.1 : ℚ) * pub.prm.β) :=
    ratArithContract.mul.comp (hnr.pair (const pub.prm.β))
  have hβ : PolyComputable c ratCodec (fun x => (x.1 : ℚ) * pub.prm.β * x.2.1) :=
    ratArithContract.mul.comp (hβn.pair hf)
  have hdist : PolyComputable c ratCodec (fun x => (x.1 : ℚ) * x.2.2.1) :=
    ratArithContract.mul.comp (hnr.pair hd)
  have hpen : PolyComputable c ratCodec (fun x => (x.1 : ℚ) * x.2.2.1 / (2 * pub.prm.σ ^ 2)) :=
    ratArithContract.div.comp (hdist.pair (const (2 * pub.prm.σ ^ 2 : ℚ)))
  have hnum : PolyComputable c ratCodec (fun x => liftConstant pub B x.1 -
      (x.1 : ℚ) * pub.prm.β * x.2.1 + (x.1 : ℚ) * x.2.2.1 / (2 * pub.prm.σ ^ 2)) :=
    ratArithContract.add.comp ((ratArithContract.sub.comp (hc.pair hβ)).pair hpen)
  have hj : PolyComputable c ratCodec (fun x => (liftDim pub B x.1 : ℚ)) :=
    pc_runNatRat.comp (pc_unaryToNat.comp ((pc_liftDim pub B).comp hn))
  exact ratArithContract.add.comp (hv.pair (ratArithContract.div.comp (hnum.pair hj)))


abbrev memberCodec := Codec.bits.prod (vec.prod ratCodec)
abbrev AnchorFn := ℕ × List (List ℚ) → List ℚ
abbrev ScoreFn := (ℕ × List Bool × List ℚ) × List (List ℚ) × ℚ → ℚ
abbrev ChartFn := (ℕ × ℕ) × List Bool × List ℚ × List ℚ → List ℚ

def readMemberQuery (w : List Bool) : List Bool × List ℚ × ℚ :=
  (bitSnd (bitSnd (bitFst w)), A24.readCitedVec (bitFst (bitSnd w)),
    ratDecode (bitSnd (bitSnd w)))

theorem pc_readMemberQuery : PolyComputable Codec.bits memberCodec readMemberQuery := by
  have h₁ := pc_runBits PolyBit.fst
  have h₂ := pc_runBits PolyBit.snd
  exact (h₂.comp (h₂.comp h₁)).pair ((A24.pc_readCitedVec.comp (h₁.comp h₂)).pair
    (pc_runRatDecode.comp (h₂.comp h₂)))

theorem readMemberQuery_eq {N : ℕ} (R : ℚ) (name : List Bool)
    (y : Fin N → ℚ) (δ : ℚ) :
    readMemberQuery (Cited.pointQuery N R name y δ) = (name, List.ofFn y, δ) := by
  simp [readMemberQuery, Cited.pointQuery, Cited.instanceCode, ratDecode_encRat]

def runtimeMember (B : ℕ) (cert a24 : List Bool → List Bool)
    (anchor : AnchorFn) (F : ScoreFn) (u : ChartFn) (x : List Bool × List ℚ × ℚ) : Bool :=
  let name := x.1
  let n := cacheOrder name
  let T := cacheSketch name
  let m := KSParams.sketchDim pub.prm.CT n
  let j := liftDim pub B n
  let δ := liftScale pub * x.2.2
  let q := anchor (n, cacheXbar a24 name)
  let zbar := runtimeCenter pub n T q
  let z := liftZList pub m zbar x.2.1
  if runBallTest (pub.prm.r / 2) (vecSub z zbar) then
    let v := liftVList pub m j x.2.1
    let vhat := sqrtUpper (precisionFor (δ / 8)) (dot v v)
    let Fhat := F ((n - 1, T, z), cacheCertificate cert name, memScoreTolerance pub n δ)
    let uhat := u ((n, precisionFor (memChartTolerance pub n δ)), T, q, z)
    let diff := vecSub (cacheY pub name) uhat
    decide (computeHeight pub B n Fhat (dot diff diff) vhat ≤ 1 + δ / 2)
  else false

set_option maxHeartbeats 2000000 in
theorem pc_runtimeMember (B : ℕ) {cert a24 : List Bool → List Bool}
    (hc : PolyBit cert) (ha : PolyBit a24) {anchor : AnchorFn} {F : ScoreFn} {u : ChartFn}
    (hq : PolyComputable (unaryCodec.prod grid) vec anchor) (hF : PolyComputable scoreArgs ratCodec F)
    (hu : PolyComputable chartCodec vec u) :
    PolyComputable memberCodec Codec.bool (runtimeMember pub B cert a24 anchor F u) := by
  have hw : PolyComputable memberCodec Codec.bits Prod.fst := fst
  have hx : PolyComputable memberCodec vec (fun x => x.2.1) := fst.comp snd
  have hδ : PolyComputable memberCodec ratCodec (fun x => x.2.2) := snd.comp snd
  have hd := ratArithContract.mul.comp ((const (liftScale pub)).pair hδ)
  have hn := pc_cacheOrder.comp hw
  have hT := pc_cacheSketch.comp hw
  have hm := (pc_sketchDim pub.prm.CT).comp hn
  have hj := (pc_liftDim pub B).comp hn
  have hbar := (pc_cacheXbar ha).comp hw
  have hQ := (pc_cacheCertificate hc).comp hw
  have hq' := hq.comp (hn.pair hbar)
  have hc' := (pc_runtimeCenter pub).comp (hn.pair (hT.pair hq'))
  have hz := (pc_liftZList pub).comp (hm.pair (hc'.pair hx))
  have ht := pc_runBallTest.comp ((const (pub.prm.r / 2)).pair (pc_vecSub.comp (hz.pair hc')))
  have hv := (pc_liftVList pub).comp (hm.pair (hj.pair hx))
  have hVδ := ratArithContract.div.comp (hd.pair (const 8))
  have hvhat := pc_sqrtUpper.comp ((pc_precisionFor.comp hVδ).pair (pc_dot.comp (hv.pair hv)))
  have hFδ := (pc_memScoreTolerance pub).comp (hn.pair hd)
  have hFhat := hF.comp (((pc_unaryPred.comp hn).pair (hT.pair hz)).pair (hQ.pair hFδ))
  have huδ := (pc_memChartTolerance pub).comp (hn.pair hd)
  have huhat := hu.comp ((hn.pair (pc_precisionFor.comp huδ)).pair (hT.pair (hq'.pair hz)))
  have hdiff := pc_vecSub.comp (((pc_cacheY pub).comp hw).pair huhat)
  have hheight := (pc_computeHeight pub B).comp
    (hn.pair (hFhat.pair ((pc_dot.comp (hdiff.pair hdiff)).pair hvhat)))
  have hcut := ratArithContract.add.comp ((const 1).pair (ratArithContract.div.comp (hd.pair (const 2))))
  refine (cond ht (ratArithContract.le.comp (hheight.pair hcut)) (const false)).congr ?_
  intro x
  simp [runtimeMember, Bool.cond_eq_ite]

end PurePrivacy1694.KST81.A28
