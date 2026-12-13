import Solutions.KSA24CoeffCost
import Solutions.PolyCertificateGridOps

set_option autoImplicit false

/-! Polynomial bit cost of the weak optimization query in Lemma A.24. -/

namespace PurePrivacy1694.KST81.A24

open KSA37 PolyComputable PurePrivacy1694KSCertifiedDepth

/-- Read a list's length in unary while keeping the length represented by its entries. -/
theorem pc_a24ListLength {α : Type} (c : Codec α) :
    PolyComputable (Codec.list c) unaryCodec (List.length : List α → ℕ) := by
  have hm : PolyComputable (Codec.list c) (Codec.list Codec.bool)
      (fun l : List α => l.map (fun _ => true)) :=
    (pc_map (g := fun (_ : Bool) (_ : α) => true)
      (const (cα := Codec.bool.prod c) true)).comp ((const false).pair id)
  exact (pc_runBitsToUnary.comp (pc_runBoolWord.comp hm)).congr (fun l => by simp)

theorem pc_a24Dim : PolyComputable unaryCodec unaryCodec dimA :=
  pc_unaryMul.comp (pc_unarySucc.pair pc_unarySucc)

private theorem pc_nRat : PolyComputable unaryCodec ratCodec (fun m => (m : ℚ) + 1) := by
  refine ((pc_runNatRat.comp pc_unaryToNat).comp pc_unarySucc).congr ?_
  intro m
  simp

private theorem lastSlot_val (m : ℕ) :
    (slot m (Fin.last m) (Fin.last m)).val = dimA m - 1 := by
  simp only [slot, finProdFinEquiv_apply_val, Fin.val_last, dimA, Nat.add_mul, Nat.mul_add, one_mul, mul_one]
  omega

private def penalize (p : (ℕ × ℚ) × ℕ × ℚ) : ℚ :=
  p.2.2 - (if p.2.1 = p.1.1 then p.1.2 else 0)

private theorem pc_penalize :
    PolyComputable ((Codec.nat.prod ratCodec).prod (Codec.nat.prod ratCodec)) ratCodec
      penalize := by
  let c := (Codec.nat.prod ratCodec).prod (Codec.nat.prod ratCodec)
  have hi : PolyComputable c Codec.nat (fun x => x.2.1) := fst.comp snd
  have hk : PolyComputable c Codec.nat (fun x => x.1.1) := fst.comp fst
  have hv : PolyComputable c ratCodec (fun x => x.2.2) := snd.comp snd
  have hp : PolyComputable c ratCodec (fun x => x.1.2) := snd.comp fst
  have h := cond ((pc_eq Codec.nat).comp (hi.pair hk)) hp (const 0)
  exact (ratArithContract.sub.comp (hv.pair h)).congr (fun x => by
    by_cases he : x.2.1 = x.1.1 <;> simp [penalize, he])

/-- The coefficients of the affine objective, written as a rational list. -/
def objectiveList (η : ℚ) (m : ℕ) (Q : List (List ℚ)) : List ℚ :=
  (runtimeCoef m Q).mapIdx (fun k a => penalize ((dimA m - 1, η * ((m : ℚ) + 1) / 4), k, a))

theorem pc_objectiveList (η : ℚ) :
    PolyComputable (unaryCodec.prod runGridCodec) runVecCodec
      (fun x => objectiveList η x.1 x.2) := by
  have hdim := pc_unaryToNat.comp pc_a24Dim
  have hlast := nat_sub.comp (hdim.pair (const 1))
  have hc := ratArithContract.mul.comp ((const η).pair pc_nRat)
  have hpen := ratArithContract.div.comp (hc.pair (const 4))
  have henv := (hlast.pair hpen).comp (fst (cβ := runGridCodec))
  exact (list_mapWithIndex pc_penalize).comp (henv.pair pc_runtimeCoef)

theorem objectiveList_ofFn (η : ℚ) (m : ℕ) (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ) :
    objectiveList η m (List.ofFn fun i => List.ofFn (Q i)) = List.ofFn (objCoef η m Q) := by
  rw [objectiveList, runtimeCoef_ofFn, PolyCertificate.mapIdx_ofFn]
  congr 1
  funext i
  have ei : i.val = dimA m - 1 ↔ i = slot m (Fin.last m) (Fin.last m) := by
    rw [← lastSlot_val]
    exact Fin.ext_iff.symm
  simp [penalize, ei, objCoef]

private theorem pc_abs :
    PolyComputable ratCodec ratCodec (fun q : ℚ => |q|) := by
  refine (cond (ratArithContract.le.comp ((const 0).pair id)) id pc_runNeg).congr ?_
  intro q
  by_cases h : 0 ≤ q <;> simp [h, abs_of_nonneg, abs_of_neg, lt_of_not_ge]

private theorem pc_sum :
    PolyComputable runVecCodec ratCodec (List.sum : List ℚ → ℚ) :=
  PolyElimination.poly_list_sumRat.encode_congr (fun l => l)
    (fun l => by rw [listEncode_eq_encList, listEncode_eq_encList]; rfl) (fun _ => rfl)

private theorem pc_absSum :
    PolyComputable runVecCodec ratCodec (fun l : List ℚ => (l.map abs).sum) := by
  have h : PolyComputable (Codec.bool.prod ratCodec) ratCodec (fun p => |p.2|) :=
    pc_abs.comp snd
  exact pc_sum.comp ((pc_map (g := fun (_ : Bool) q => |q|) h).comp
    ((const false).pair id))

private theorem pc_min :
    PolyComputable (ratCodec.prod ratCodec) ratCodec (fun x => min x.1 x.2) := by
  refine (cond ratArithContract.le fst snd).congr ?_
  intro x
  by_cases h : x.1 ≤ x.2
  · simp [h]
  · simp [h, min_eq_right (le_of_not_ge h)]

private theorem pc_tolerance (Δ h : ℚ) :
    PolyComputable unaryCodec ratCodec (fun m => certificateTolerance (m + 1) Δ h) := by
  have hg := ratArithContract.div.comp ((const Δ).pair pc_nRat)
  refine (pc_min.comp (hg.pair (const (h / 4)))).congr ?_
  intro m
  simp [certificateTolerance, PurePrivacy1694KSCertifiedDepth.guard]

theorem pc_rBall : PolyComputable unaryCodec ratCodec rBall := by
  have hs := ratArithContract.mul.comp (pc_nRat.pair pc_nRat)
  have ht := ratArithContract.mul.comp ((const 100).pair hs)
  refine (ratArithContract.div.comp ((const 1).pair ht)).congr (fun m => ?_)
  simp [rBall, pow_two]

variable {d γ ε : ℝ}

/-- The exact weak optimization precision computed from the row-major matrix. -/
def queryPrecision (pub : A37Public d γ ε) (m : ℕ) (Q : List (List ℚ)) : ℚ :=
  rBall m * min (tauA pub (m + 1)) 1 / (20 * (((objectiveList pub.η m Q).map abs).sum + 1))

theorem pc_queryPrecision (pub : A37Public d γ ε) :
    PolyComputable (unaryCodec.prod runGridCodec) ratCodec
      (fun x => queryPrecision pub x.1 x.2) := by
  let c := unaryCodec.prod runGridCodec
  have hm : PolyComputable c unaryCodec Prod.fst := fst
  have hτ := (pc_tolerance pub.prm.Δ pub.prm.h).comp hm
  have hmin := pc_min.comp (hτ.pair (const 1))
  have hnum := ratArithContract.mul.comp ((pc_rBall.comp hm).pair hmin)
  have hb := pc_absSum.comp (pc_objectiveList pub.η)
  have hsum := ratArithContract.add.comp (hb.pair (const 1))
  have hden := ratArithContract.mul.comp ((const 20).pair hsum)
  exact ratArithContract.div.comp (hnum.pair hden)

theorem queryPrecision_ofFn (pub : A37Public d γ ε) (m : ℕ)
    (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ) :
    queryPrecision pub m (List.ofFn fun i => List.ofFn (Q i)) = epsAt pub m Q := by
  rw [queryPrecision, objectiveList_ofFn]
  simp only [epsA24, bOne, List.map_ofFn, List.sum_ofFn, Function.comp_def]

theorem pc_outerR : PolyComputable unaryCodec ratCodec outerR :=
  ratArithContract.mul.comp ((const 2).pair (pc_runNatRat.comp (pc_unaryToNat.comp pc_a24Dim)))

/-- Encode a cited body instance from unary dimension, rational radius and name. -/
theorem pc_a24InstanceCode :
    PolyComputable (unaryCodec.prod (ratCodec.prod Codec.bits)) Codec.bits
      (fun x => Cited.instanceCode x.1 x.2.1 x.2.2) := by
  let c := unaryCodec.prod (ratCodec.prod Codec.bits)
  have hn : PolyComputable c Codec.bits (fun x => unary x.1) :=
    (pc_runEncode unaryCodec).comp fst
  have hR : PolyComputable c Codec.bits (fun x => Cited.encRat x.2.1) :=
    (pc_runEncode ratCodec).comp (fst.comp snd)
  have hw : PolyComputable c Codec.bits (fun x => x.2.2) := snd.comp snd
  exact (pc_runEncode (Codec.bits.prod (Codec.bits.prod Codec.bits))).comp
    (hn.pair (hR.pair hw))

private abbrev queryInputCodec := unaryCodec.prod (Codec.bool.prod runGridCodec)

private def queryWord (pub : A37Public d γ ε) (x : ℕ × Bool × List (List ℚ)) : List Bool :=
  bitPair (Cited.instanceCode (dimA x.1) (outerR x.1) (nameCode x.1 x.2.1))
    (bitPair (Cited.encRatList (objectiveList pub.η x.1 x.2.2))
      (Cited.encRat (queryPrecision pub x.1 x.2.2)))

set_option maxHeartbeats 1200000 in
private theorem pc_queryWord (pub : A37Public d γ ε) :
    PolyComputable queryInputCodec Codec.bits (queryWord pub) := by
  have hm : PolyComputable queryInputCodec unaryCodec Prod.fst := fst
  have hb : PolyComputable queryInputCodec Codec.bool (fun x => x.2.1) := fst.comp snd
  have hQ : PolyComputable queryInputCodec runGridCodec (fun x => x.2.2) := snd.comp snd
  have hn : PolyComputable queryInputCodec Codec.bits (fun x => nameCode x.1 x.2.1) :=
    bits_cons hb ((pc_runEncode unaryCodec).comp hm)
  have hInst := pc_a24InstanceCode.comp ((pc_a24Dim.comp hm).pair ((pc_outerR.comp hm).pair hn))
  have hobj := pc_encCitedVec.comp ((pc_objectiveList pub.η).comp (hm.pair hQ))
  have heps := (pc_runEncode ratCodec).comp ((pc_queryPrecision pub).comp (hm.pair hQ))
  exact (pc_runEncode (Codec.bits.prod (Codec.bits.prod Codec.bits))).comp (hInst.pair (hobj.pair heps))

/-- Build the exact GLS query from the cap flag and the encoded certificate matrix. -/
theorem poly_query (pub : A37Public d γ ε) :
    ∃ q : List Bool → List Bool, PolyBit q ∧
      ∀ (m : ℕ) (b : Bool) (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ),
        q (b :: encQMat Q) =
          Cited.optQuery (dimA m) (outerR m) (nameCode m b) (objCoef pub.η m Q) (epsAt pub m Q) := by
  have hQ := pc_readGrid.comp (pc_runBits PolyBit.tail)
  have hm := pc_unaryPred.comp ((pc_a24ListLength runVecCodec).comp hQ)
  obtain ⟨q, hq, eq⟩ := (pc_queryWord pub).comp
    (hm.pair ((bits_headD false).pair hQ))
  refine ⟨q, hq, fun m b Q => ?_⟩
  rw [show q (b :: encQMat Q) =
    queryWord pub ((readGrid (encQMat Q)).length - 1, b, readGrid (encQMat Q)) from eq _]
  simp only [readGrid_encQMat, List.length_ofFn, Nat.add_sub_cancel, queryWord,
    Cited.optQuery, Cited.encVec, objectiveList_ofFn, queryPrecision_ofFn]

end PurePrivacy1694.KST81.A24
