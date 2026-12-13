import Solutions.SBMPartialSDPNameCost
import Solutions.SBMPartialSDPEmpiricalCost
import Solutions.SBMPartialSDPQuoteCost
import Solutions.SBMPartialSignRows
import Solutions.SBMPartialSketchLaw
import Solutions.KSRunAssembly

/-! Construct the A.18 GLS questions directly from the sampler's bit inputs. -/

namespace PurePrivacy1694.SBMPartial.A18

open KSMain KST81 KSA37 KST81.A24 KST81.A27 PolyComputable

set_option maxHeartbeats 2000000

abbrev QuoteContext := ℕ × List Bool × List Bool
abbrev quoteContextCodec := unaryCodec.prod (Codec.bits.prod Codec.bits)
abbrev ScoreQuoteInput := QuoteContext × ℚ × List ℚ
abbrev scoreQuoteCodec := quoteContextCodec.prod (ratCodec.prod runVecCodec)
abbrev EmpiricalQuoteInput := List Bool × ℚ
abbrev empiricalQuoteCodec := Codec.bits.prod ratCodec
abbrev decoderQuoteCodec := quoteContextCodec.prod runVecCodec

private abbrev sizesCodec := unaryCodec.prod unaryCodec

private theorem pc_word {f : List Bool → List Bool} (h : PolyBit f) :
    PolyComputable Codec.bits Codec.bits f := ⟨f,h,fun _ => rfl⟩

private theorem pc_height : PolyComputable sizesCodec ratCodec
    (fun x => heightCap x.1 x.2) := by
  have hn : PolyComputable sizesCodec ratCodec (fun x => (x.1 : ℚ)) :=
    pc_runNatRat.comp (pc_unaryToNat.comp fst)
  have hp : PolyComputable sizesCodec ratCodec (fun x => (x.2 : ℚ)) :=
    pc_runNatRat.comp (pc_unaryToNat.comp snd)
  have hn2 := ratArithContract.mul.comp (hn.pair hn)
  have hn3 := ratArithContract.mul.comp (hn2.pair hn)
  have h8p := ratArithContract.mul.comp ((const 8).pair hp)
  exact (ratArithContract.add.comp ((ratArithContract.mul.comp (h8p.pair hn3)).pair (const 8))).congr
    (fun _ => by simp [heightCap, pow_succ, mul_comm])

private theorem pc_signRat :
    PolyComputable signRowsCodec ratRowsCodec
      (fun T : List (List (List Bool)) => T.map (fun Z => Z.map (fun row => row.map fun b =>
        if b then (1 : ℚ) else -1))) := by
  have h : PolyComputable Codec.bool ratCodec (fun b => if b then 1 else -1) :=
    bool_fun (fun b : Bool => if b then (1 : ℚ) else -1)
  have h₁ := pc_map (g := fun (_ : Bool) (b : Bool) => if b then (1 : ℚ) else -1) (h.comp (snd (cα := Codec.bool)))
  have hrow : PolyComputable bitListCodec vec (fun row => row.map fun b => if b then 1 else -1) :=
    h₁.comp ((const false).pair id)
  have h₂ := pc_map (g := fun (_ : Bool) (row : List Bool) => row.map fun b => if b then (1 : ℚ) else -1)
    (hrow.comp (snd (cα := Codec.bool)))
  have hgrid : PolyComputable (Codec.list bitListCodec) grid
      (fun Z => Z.map fun row => row.map fun b => if b then 1 else -1) :=
    h₂.comp ((const false).pair id)
  have h₃ := pc_map (g := fun (_ : Bool) (Z : List (List Bool)) => Z.map fun row => row.map fun b => if b then (1 : ℚ) else -1)
    (hgrid.comp (snd (cα := Codec.bool)))
  exact h₃.comp ((const false).pair id)

private def rawSignRat (n p : ℕ) (w : List Bool) : List (List (List ℚ)) :=
  (signRows n p w).map (fun Z => Z.map (fun row => row.map fun b => if b then 1 else -1))

private theorem pc_rawSignRat :
    PolyComputable signInputCodec ratRowsCodec (fun x => rawSignRat x.1 x.2.1 x.2.2) :=
  pc_signRat.comp poly_signRows

private theorem rawSignRat_eq {n C₀ : ℕ} (ξ : SketchSignMap n C₀) :
    rawSignRat n (C₀ * n) (encSketch ξ) = List.ofFn (fun l => List.ofFn fun i =>
      List.ofFn (signCoefficients ξ l i)) := by
  rw [rawSignRat, signRows_eq]
  have he : (sketchEquiv (C₀*n) n).symm (takeBlock ((C₀ * n) * (n*n)) (encSketch ξ)) = ξ := by
    simp [encSketch, takeBlock_ofFn]
  simp only [he, List.map_ofFn, Function.comp_def]
  rfl

private def zeroRows (n : ℕ) : List (List (List ℚ)) :=
  [List.replicate n (List.replicate n 0)]

private theorem pc_zeroRows : PolyComputable unaryCodec ratRowsCodec zeroRows := by
  let c := unaryCodec.prod Codec.nat
  have hRow : PolyComputable c vec (fun x => List.replicate x.1 0) :=
    (pc_a24Replicate ratCodec 0).comp fst
  have hm := pc_map (g := fun n (_ : ℕ) => List.replicate n 0) hRow
  have hg : PolyComputable unaryCodec grid (fun n => List.replicate n (List.replicate n 0)) :=
    (hm.comp (id.pair pc_a24Indices)).congr (fun _ => by simp)
  exact ((pc_listCons (cβ := grid)).comp (hg.pair (const []))).congr (fun _ => rfl)

private theorem zeroRows_eq (n : ℕ) :
    zeroRows n = List.ofFn (fun _ : Fin 1 => List.ofFn fun _ : Fin n =>
      List.ofFn (fun _ : Fin n => (0 : ℚ))) := by
  simp [zeroRows, List.ofFn_const]

private theorem pc_sketchPenalty (C₀ : ℕ) (ε₀ : ℚ) :
    PolyComputable unaryCodec ratCodec (fun n => sketchPenaltyQ n C₀ ε₀) :=
  (ratArithContract.div.comp ((ratArithContract.mul.comp
    ((const (128 * ((C₀ : ℚ) + 1))).pair (pc_runNatRat.comp pc_unaryToNat))).pair (const ε₀))).congr
    (fun _ => rfl)

private theorem pc_prepare {α : Type} {c : Codec α}
    {sz : α → ℕ × ℕ} {T : α → List (List (List ℚ))} {w : α → List ℚ}
    {s : α → ℚ} {a : α → List ℚ} {weight ε : α → ℚ}
    (hnp : PolyComputable c sizesCodec sz) (ht : PolyComputable c ratRowsCodec T)
    (hw : PolyComputable c vec w) (hs : PolyComputable c ratCodec s)
    (ha : PolyComputable c vec a) (hweight : PolyComputable c ratCodec weight)
    (he : PolyComputable c ratCodec ε) :
    PolyComputable c Codec.bits (fun x => quoteOperandsCodec.encode
      (sz x, rawBodyName (sz x,T x,w x,s x,heightCap (sz x).1 (sz x).2), a x,weight x,ε x)) := by
  have hH : PolyComputable c ratCodec (fun x => heightCap (sz x).1 (sz x).2) := pc_height.comp hnp
  have hi : PolyComputable c nameInputCodec
      (fun x => (sz x,T x,w x,s x,heightCap (sz x).1 (sz x).2)) :=
    hnp.pair (ht.pair (hw.pair (hs.pair hH)))
  have hN : PolyComputable c Codec.bits
      (fun x => rawBodyName (sz x,T x,w x,s x,heightCap (sz x).1 (sz x).2)) :=
    pc_rawBodyName.comp hi
  have hq : PolyComputable c quoteOperandsCodec
      (fun x => (sz x,rawBodyName (sz x,T x,w x,s x,heightCap (sz x).1 (sz x).2),a x,weight x,ε x)) :=
    hnp.pair (hN.pair (ha.pair (hweight.pair he)))
  exact (pc_runEncode quoteOperandsCodec).comp hq

theorem empiricalRawQuote :
    ∃ f : EmpiricalQuoteInput → List Bool, PolyComputable empiricalQuoteCodec Codec.bits f ∧
      ∀ {n : ℕ} (G : Graph n) (η : ℚ),
        f (encodeGraph G,η) =
          certifiedRepairQuote (orderedEdgeIndex n) (0 : Fin 1 → Fin n → Fin n → ℚ) 0 0
            (empiricalCoefficients (orderedEdgeIndex n) G) 0 η := by
  obtain ⟨a,ha,ea⟩ := poly_empiricalCoefficients
  obtain ⟨q,hq,eq⟩ := poly_certifiedRepairQuote
  let c := empiricalQuoteCodec
  have hn : PolyComputable c unaryCodec (fun x => leadingOnes x.1) := pc_runGraphN.comp fst
  have ag := (pc_runVecDecode.comp (pc_word ha)).comp ((pc_runEncode empiricalInputCodec).comp (hn.pair fst))
  have A {m : ℕ} (G : Graph m) :
      runVecCodec.decode (a (empiricalInputCodec.encode (leadingOnes (encodeGraph G),encodeGraph G))) =
        List.ofFn (empiricalCoefficients (orderedEdgeIndex m) G) := by
    rw [runGraphN_encode, ea, Codec.decode_encode]
  refine ⟨_, (pc_word hq).comp (pc_prepare (hn.pair (const 1)) (pc_zeroRows.comp hn)
    (const [0]) (const 0) ag (const 0) snd), ?_⟩
  intro n G η
  let m := leadingOnes (encodeGraph G)
  change q (quoteOperandsCodec.encode ((m,1),
    rawBodyName ((m,1),zeroRows m,[0],0,heightCap m 1),
    runVecCodec.decode (a (empiricalInputCodec.encode (m,encodeGraph G))),0,η)) = _
  dsimp only [m]
  rw [A, runGraphN_encode, zeroRows_eq]
  change q (quoteOperandsCodec.encode ((n,1),rawBodyName ((n,1),
    List.ofFn (fun l => List.ofFn fun i => List.ofFn ((0 : Fin 1 → Fin n → Fin n → ℚ) l i)),
    List.ofFn (0 : Fin 1 → ℚ),0,heightCap n 1),_,0,η)) = _
  rw [rawBodyName_eq, eq]

theorem scoreRawQuote (C₀ : ℕ) (ε₀ : ℚ) :
    ∃ f : ScoreQuoteInput → List Bool, PolyComputable scoreQuoteCodec Codec.bits f ∧
      ∀ {n : ℕ} (G : Graph n) (ξ : SketchSignMap n C₀) (w : Fin (C₀*n) → ℚ) (η : ℚ),
        f ((n,encodeGraph G,encSketch ξ),η,List.ofFn w) =
          certifiedRepairQuote (orderedEdgeIndex n) (signCoefficients ξ) w (1/2)
            (empiricalCoefficients (orderedEdgeIndex n) G) (sketchPenaltyQ n C₀ ε₀) η := by
  obtain ⟨a,ha,ea⟩ := poly_empiricalCoefficients
  obtain ⟨q,hq,eq⟩ := poly_certifiedRepairQuote
  let c := scoreQuoteCodec
  have hn : PolyComputable c unaryCodec (fun x => x.1.1) := fst.comp fst
  have hp := pc_unaryMul.comp ((const C₀).pair hn)
  have hg : PolyComputable c Codec.bits (fun x => x.1.2.1) := fst.comp (snd.comp fst)
  have hs : PolyComputable c Codec.bits (fun x => x.1.2.2) := snd.comp (snd.comp fst)
  have hT := pc_rawSignRat.comp (hn.pair (hp.pair hs))
  have ag := (pc_runVecDecode.comp (pc_word ha)).comp
    ((pc_runEncode empiricalInputCodec).comp (hn.pair hg))
  refine ⟨_, (pc_word hq).comp (pc_prepare (hn.pair hp) hT (snd.comp snd) (const (1/2)) ag
    ((pc_sketchPenalty C₀ ε₀).comp hn) (fst.comp snd)), ?_⟩
  intro n G ξ w η
  change q (quoteOperandsCodec.encode ((n,C₀*n),
    rawBodyName ((n,C₀*n),rawSignRat n (C₀*n) (encSketch ξ),List.ofFn w,1/2,heightCap n (C₀*n)),
    runVecCodec.decode (a (empiricalInputCodec.encode (n,encodeGraph G))),
    sketchPenaltyQ n C₀ ε₀,η)) = _
  rw [rawSignRat_eq, ea, Codec.decode_encode, rawBodyName_eq, eq]

theorem decoderRawQuote (C₀ : ℕ) :
    ∃ f : QuoteContext × List ℚ → List Bool, PolyComputable decoderQuoteCodec Codec.bits f ∧
      ∀ {n : ℕ} (G : Graph n) (ξ : SketchSignMap n C₀) (w : Fin (C₀*n) → ℚ),
        f ((n,encodeGraph G,encSketch ξ),List.ofFn w) =
          certifiedRepairQuote (orderedEdgeIndex n) (signCoefficients ξ) w 0
            (0 : Fin (edgeList n).length → ℚ) 1 (1/8) := by
  obtain ⟨q,hq,eq⟩ := poly_certifiedRepairQuote
  let c := decoderQuoteCodec
  have hn : PolyComputable c unaryCodec (fun x => x.1.1) := fst.comp fst
  have hp := pc_unaryMul.comp ((const C₀).pair hn)
  have hs : PolyComputable c Codec.bits (fun x => x.1.2.2) := snd.comp (snd.comp fst)
  have hT := pc_rawSignRat.comp (hn.pair (hp.pair hs))
  have hN := (pc_a24ListLength pairCodec).comp (pc_edgePairs.comp hn)
  have ha := (pc_a24Replicate ratCodec 0).comp hN
  refine ⟨_, (pc_word hq).comp (pc_prepare (hn.pair hp) hT snd (const 0) ha
    (const 1) (const (1/8))), ?_⟩
  intro n G ξ w
  dsimp
  rw [rawSignRat_eq, rawBodyName_eq]
  have hsize : (edgePairs n).length = (edgeList n).length := by rw [edgePairs_eq_ofFn, List.length_ofFn]
  have hz : List.replicate (edgeList n).length (0 : ℚ) =
      List.ofFn (0 : Fin (edgeList n).length → ℚ) := by simp [Pi.zero_def, List.ofFn_const]
  rw [hsize, hz]
  exact eq _ _ _ _ _ _ _

end PurePrivacy1694.SBMPartial.A18
