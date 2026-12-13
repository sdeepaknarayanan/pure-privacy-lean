import Solutions.SBMPartialSDPQuoted
import Solutions.KSA24QueryCost
import Solutions.KSA27VectorCost

/-! Bit-cost arithmetic for packing a named A.18 optimization and repair query. -/

namespace PurePrivacy1694.SBMPartial.A18

open KST81 KST81.A24 KST81.A27 PolyComputable

private abbrev sizeCodec := unaryCodec.prod unaryCodec
private abbrev ratPair := ratCodec.prod ratCodec

private theorem pc_heightCap : PolyComputable sizeCodec ratCodec (fun x => heightCap x.1 x.2) := by
  have hn : PolyComputable sizeCodec ratCodec (fun x => (x.1 : ℚ)) :=
    pc_runNatRat.comp (pc_unaryToNat.comp fst)
  have hp : PolyComputable sizeCodec ratCodec (fun x => (x.2 : ℚ)) :=
    pc_runNatRat.comp (pc_unaryToNat.comp snd)
  have hn2 := ratArithContract.mul.comp (hn.pair hn)
  have hn3 := ratArithContract.mul.comp (hn2.pair hn)
  have h8p := ratArithContract.mul.comp ((const 8).pair hp)
  have h := ratArithContract.mul.comp (h8p.pair hn3)
  exact (ratArithContract.add.comp (h.pair (const 8))).congr
    (fun _ => by simp [heightCap, pow_succ, mul_comm])

private theorem pc_innerRadius : PolyComputable sizeCodec ratCodec (fun x => innerRadius x.1 x.2) := by
  have hn : PolyComputable sizeCodec ratCodec (fun x => (x.1 : ℚ)) :=
    pc_runNatRat.comp (pc_unaryToNat.comp fst)
  have hp : PolyComputable sizeCodec ratCodec (fun x => (x.2 : ℚ)) :=
    pc_runNatRat.comp (pc_unaryToNat.comp snd)
  have hn2 := ratArithContract.mul.comp (hn.pair hn)
  have h16p := ratArithContract.mul.comp ((const 16).pair hp)
  have h := ratArithContract.mul.comp (h16p.pair hn2)
  exact (ratArithContract.div.comp ((const 1).pair h)).congr
    (fun _ => by simp [innerRadius, pow_two])

private abbrev toleranceCodec := ratPair.prod ratPair

private theorem pc_sdpTolerance : PolyComputable toleranceCodec ratCodec
    (fun x => sdpTolerance x.1.1 x.1.2 x.2.1 x.2.2) := by
  have hr : PolyComputable toleranceCodec ratCodec (fun x => x.1.1) := fst.comp fst
  have hU : PolyComputable toleranceCodec ratCodec (fun x => x.1.2) := snd.comp fst
  have hB : PolyComputable toleranceCodec ratCodec (fun x => x.2.1) := fst.comp snd
  have hε : PolyComputable toleranceCodec ratCodec (fun x => x.2.2) := snd.comp snd
  have hhalf := ratArithContract.div.comp (hr.pair (const 2))
  have hU1 := ratArithContract.add.comp (hU.pair (const 1))
  have h8B := ratArithContract.mul.comp ((const 8).pair hB)
  have hden := ratArithContract.mul.comp (h8B.pair hU1)
  have hnum := ratArithContract.mul.comp (hε.pair hr)
  have hfrac := ratArithContract.div.comp (hnum.pair hden)
  have hmin := pc_ratMin.comp ((const 1).pair hfrac)
  exact (pc_ratMin.comp (hhalf.pair hmin)).congr (fun _ => rfl)

private theorem pc_snocRat :
    PolyComputable (vec.prod ratCodec) vec (fun x => x.1 ++ [x.2]) := by
  have h : PolyComputable (vec.prod ratCodec) vec (fun x => x.2 :: x.1.reverse) :=
    pc_listCons.comp (snd.pair (list_reverse.comp fst))
  exact (list_reverse.comp h).congr (fun _ => by simp)

private abbrev Args := (ℕ × ℕ) × List Bool × List ℚ × ℚ × ℚ
abbrev quoteOperandsCodec :=
  (unaryCodec.prod unaryCodec).prod (Codec.bits.prod (vec.prod (ratCodec.prod ratCodec)))
private abbrev finalCodec := Codec.bits.prod (ratPair.prod (vec.prod (vec.prod ratCodec)))

private def emittedObjective (a : List ℚ) (weight : ℚ) : List ℚ := a ++ [-weight]

private def emittedCenter (N : ℕ) (H : ℚ) : List ℚ := List.replicate N 0 ++ [H / 2]

private def queryArithmetic (x : Args) : List Bool :=
  let H := heightCap x.1.1 x.1.2
  let r := innerRadius x.1.1 x.1.2
  let a := emittedObjective x.2.2.1 x.2.2.2.1
  let δ := sdpTolerance r (2 * H) (1 + (a.map abs).sum) x.2.2.2.2
  let word := bitPair (Cited.instanceCode a.length (2 * H) x.2.1)
    (bitPair (Cited.encRatList a) (Cited.encRat δ))
  finalCodec.encode (word, (r, δ), emittedCenter x.2.2.1.length H, a, x.2.2.2.2)

private theorem pc_queryArithmetic : PolyComputable quoteOperandsCodec Codec.bits queryArithmetic := by
  have hH : PolyComputable quoteOperandsCodec ratCodec (fun x => heightCap x.1.1 x.1.2) :=
    pc_heightCap.comp fst
  have hr : PolyComputable quoteOperandsCodec ratCodec (fun x => innerRadius x.1.1 x.1.2) :=
    pc_innerRadius.comp fst
  have hname : PolyComputable quoteOperandsCodec Codec.bits (fun x => x.2.1) := fst.comp snd
  have hbase : PolyComputable quoteOperandsCodec vec (fun x => x.2.2.1) := fst.comp (snd.comp snd)
  have hweight : PolyComputable quoteOperandsCodec ratCodec (fun x => x.2.2.2.1) :=
    fst.comp (snd.comp (snd.comp snd))
  have hε : PolyComputable quoteOperandsCodec ratCodec (fun x => x.2.2.2.2) :=
    snd.comp (snd.comp (snd.comp snd))
  have aPC : PolyComputable quoteOperandsCodec vec (fun x => emittedObjective x.2.2.1 x.2.2.2.1) :=
    (pc_snocRat.comp (hbase.pair (pc_runNeg.comp hweight))).congr (fun _ => rfl)
  have hU := ratArithContract.mul.comp ((const 2).pair hH)
  have hB := ratArithContract.add.comp ((const 1).pair (pc_absSum.comp aPC))
  have hδ := pc_sdpTolerance.comp ((hr.pair hU).pair (hB.pair hε))
  have hN := (pc_a24ListLength ratCodec).comp hbase
  have hb0 := (pc_a24Replicate ratCodec 0).comp hN
  have hH2 := ratArithContract.div.comp (hH.pair (const 2))
  have hb : PolyComputable quoteOperandsCodec vec (fun x => emittedCenter x.2.2.1.length
      (heightCap x.1.1 x.1.2)) := (pc_snocRat.comp (hb0.pair hH2)).congr (fun _ => rfl)
  have hD := (pc_a24ListLength ratCodec).comp aPC
  have hDword := (pc_runEncode unaryCodec).comp hD
  have hUword := (pc_runEncode ratCodec).comp hU
  have hiword := (pc_runEncode (Codec.bits.prod (Codec.bits.prod Codec.bits))).comp
    (hDword.pair (hUword.pair hname))
  have haword := pc_encCitedVec.comp aPC
  have hdword := (pc_runEncode ratCodec).comp hδ
  let opCodec := Codec.bits.prod (Codec.bits.prod Codec.bits)
  have hw := (pc_runEncode opCodec).comp (hiword.pair (haword.pair hdword))
  exact ((pc_runEncode finalCodec).comp (hw.pair ((hr.pair hδ).pair
    (hb.pair (aPC.pair hε))))).congr (fun _ => rfl)

private theorem emittedObjective_eq {N : ℕ} (a : Fin N → ℚ) (weight : ℚ) :
    emittedObjective (List.ofFn a) weight = List.ofFn (liftedObjective a weight) := by
  rw [List.ofFn_succ_last]
  simp [emittedObjective, liftedObjective]

private theorem emittedCenter_eq (n p N : ℕ) :
    emittedCenter N (heightCap n p) = List.ofFn (center n p N) := by
  rw [List.ofFn_succ_last]
  simp [emittedCenter, center, Fin.castSucc_ne_last, List.ofFn_const]

private theorem objectiveScale_eq {N : ℕ} (a : Fin N → ℚ) (weight : ℚ) :
    1 + ((List.ofFn (liftedObjective a weight)).map abs).sum = objectiveScale a weight := by
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def, objectiveScale]

/-- Once the exact coefficient arrays are named, all remaining tolerance,
objective and repair-query preprocessing is PolyBit. -/
theorem poly_certifiedRepairQuote :
    ∃ f : List Bool → List Bool, PolyBit f ∧
      ∀ {N n p : ℕ} (index : Fin N ≃ KSMain.Edge n) (T : Fin p → Fin n → Fin n → ℚ)
        (w : Fin p → ℚ) (shift : ℚ) (a : Fin N → ℚ) (weight ε : ℚ),
        f (quoteOperandsCodec.encode ((n, p), bodyName index T w shift (heightCap n p),
          List.ofFn a, weight, ε)) = certifiedRepairQuote index T w shift a weight ε := by
  obtain ⟨f, hf, he⟩ := pc_queryArithmetic
  refine ⟨f, hf, fun {N n p} index T w shift a weight ε => ?_⟩
  have e := he ((n, p), bodyName index T w shift (heightCap n p), List.ofFn a, weight, ε)
  change _ = queryArithmetic ((n, p), bodyName index T w shift (heightCap n p),
    List.ofFn a, weight, ε) at e
  rw [e]
  simp only [queryArithmetic, emittedObjective_eq, emittedCenter_eq, objectiveScale_eq, List.length_ofFn]
  rfl

end PurePrivacy1694.SBMPartial.A18
