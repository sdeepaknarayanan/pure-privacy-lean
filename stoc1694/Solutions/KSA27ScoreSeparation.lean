import Solutions.KSA27ResidualCost
import Solutions.KSA24SepCost
import Solutions.KSA27ScoreRadius

set_option autoImplicit false

/-! A uniform weak separation oracle for the A.27 score lift. -/

namespace PurePrivacy1694.KST81.A27

open KSA37 Set PolyComputable

private abbrev sepArgs := scoreNameCodec.prod (vec.prod ratCodec)

private def readScoreSep (w : List Bool) : (ℕ × List Bool × List ℚ) × List ℚ × ℚ :=
  (scoreNameCodec.decode (bitSnd (bitSnd (bitFst w))),
    A24.readCitedVec (bitFst (bitSnd w)), ratDecode (bitSnd (bitSnd w)))

private theorem pc_readScoreSep : PolyComputable Codec.bits sepArgs readScoreSep := by
  have hl := pc_runBits PolyBit.fst
  have hr := pc_runBits PolyBit.snd
  exact (pc_readScoreName.comp (hr.comp (hr.comp hl))).pair
    ((A24.pc_readCitedVec.comp (hl.comp hr)).pair (pc_runRatDecode.comp (hr.comp hr)))

private theorem readScoreSep_eq {N : ℕ} (R : ℚ) (m : ℕ) (T : List Bool) (z : List ℚ)
    (y : Fin N → ℚ) (δ : ℚ) :
    readScoreSep (Cited.pointQuery N R (scoreName m T z) y δ) = ((m, T, z), List.ofFn y, δ) := by
  simp only [readScoreSep, Cited.pointQuery, Cited.instanceCode, bitFst_bitPair, bitSnd_bitPair,
    A24.readCitedVec_encVec, scoreName, Codec.decode_encode, ratDecode_encRat]

private def liftedSep (CT : ℕ) (sep : List Bool → List Bool)
    (x : (ℕ × List Bool × List ℚ) × List ℚ × ℚ) : Bool × List ℚ :=
  let m := x.1.1
  let N := A24.dimA m
  let q := vectorPrefix N x.2.1
  let t := getRat x.2.1 N
  let a := A24.readCitedOptVec (sep (pointWord N (A24.outerR m) (A24.nameCode m false) q x.2.2))
  bif a.1 then (true, a.2 ++ [0])
  else bif decide (residualBound m + 2 < t) then (true, List.replicate N 0 ++ [1])
  else
    let S := runtimeSketchRat CT (m + 1) x.1.2.1
    let r := runtimeResidual (m + 1) S x.1.2.2 q
    bif decide (t < dot r r) then
      let ST := runtimeSketchRatTranspose CT (m + 1) x.1.2.1
      let g := runtimeTangent m ST r
      (true, A24.normalizeCutVector (runVecScale (-1) g ++ [1]))
    else (false, [])

set_option maxHeartbeats 1500000 in
private theorem pc_liftedSep (CT : ℕ) {sep : List Bool → List Bool} (hs : PolyBit sep) :
    PolyComputable sepArgs (Codec.bool.prod vec) (liftedSep CT sep) := by
  have hm : PolyComputable sepArgs unaryCodec (fun x => x.1.1) := fst.comp fst
  have hN := A24.pc_a24Dim.comp hm
  have htape : PolyComputable sepArgs Codec.bits (fun x => x.1.2.1) :=
    fst.comp (snd.comp fst)
  have hz : PolyComputable sepArgs vec (fun x => x.1.2.2) := snd.comp (snd.comp fst)
  have hy : PolyComputable sepArgs vec (fun x => x.2.1) := fst.comp snd
  have hd : PolyComputable sepArgs ratCodec (fun x => x.2.2) := snd.comp snd
  have hq := pc_vectorPrefix.comp (hN.pair hy)
  have ht := pc_getRat.comp (hy.pair (pc_unaryToNat.comp hN))
  have hR := A24.pc_outerR.comp hm
  have hname := (bits_consConst false).comp ((pc_runEncode unaryCodec).comp hm)
  have hword := pc_pointWord.comp (hN.pair (hR.pair (hname.pair (hq.pair hd))))
  have ha := A24.pc_readCitedOptVec.comp ((pc_runBits hs).comp hword)
  have hbase := (const (cβ := Codec.bool) true).pair (pc_appendRat.comp ((snd.comp ha).pair (const 0)))
  have hU := ratArithContract.add.comp ((pc_residualBound.comp hm).pair (const 2))
  have hcap := pc_ratLt.comp (hU.pair ht)
  have hunit := (const (cβ := Codec.bool) true).pair (pc_appendRat.comp
    (((A24.pc_a24Replicate ratCodec 0).comp hN).pair (const 1)))
  have hn := pc_unarySucc.comp hm
  have hS := (pc_runtimeSketchRat CT).comp (hn.pair htape)
  have hST := (pc_runtimeSketchRatTranspose CT).comp (hn.pair htape)
  have hr := pc_runtimeResidual.comp (hn.pair (hS.pair (hz.pair hq)))
  have hbad := pc_ratLt.comp (ht.pair (pc_dot.comp (hr.pair hr)))
  have hg := pc_runtimeTangent.comp (hm.pair (hST.pair hr))
  have hcut := A24.pc_normalizeCutVector.comp (pc_appendRat.comp
    ((pc_runVecScale.comp ((const (-1)).pair hg)).pair (const 1)))
  exact cond (fst.comp ha) hbase
    (cond hcap hunit (cond hbad ((const (cβ := Codec.bool) true).pair hcut) (const (false, []))))

/-- The lift is separated using the frozen A.24 oracle and exact rational tangents. -/
theorem exists_scoreSep {d γ ε : ℝ} (pub : KSA37.A37Public d γ ε) :
    ∃ sep : List Bool → List Bool, PolyBit sep ∧
      ScoreSepValid pub sep := by
  obtain ⟨s, hs, es⟩ := A24.poly_sepOracle pub
  obtain ⟨sep, hsep, esep⟩ := A24.pc_encCitedOptVec.comp
    ((pc_liftedSep pub.prm.CT hs).comp pc_readScoreSep)
  refine ⟨sep, hsep, ?_⟩
  intro m hm T z hz y δ hδ
  have hΓ : 2 ≤ A24.gamA pub := by
    have e : A24.gamA pub = pub.prm.Γ := by rw [pub.prm.Γ_eq]; rfl
    rw [e]
    exact pub.prm.Γ_ge_two
  have hν : pub.prm.ν ≤ 1 / 4 := pub.prm.ν_lt_quarter.le
  have qbase : pointWord (A24.dimA m) (A24.outerR m) (A24.nameCode m false)
      (List.ofFn (basePoint y)) δ =
      Cited.pointQuery (A24.dimA m) (A24.outerR m) (A24.nameCode m false) (basePoint y) δ := rfl
  rw [show sep (Cited.pointQuery (A24.dimA m + 1) (scoreRadius m)
      (scoreName m (encSketch T) (List.ofFn z)) y δ) =
      A24.encCitedOptVec (liftedSep pub.prm.CT s ((m, encSketch T, List.ofFn z), List.ofFn y, δ)) by
    have h := esep (Cited.pointQuery (A24.dimA m + 1) (scoreRadius m)
      (scoreName m (encSketch T) (List.ofFn z)) y δ)
    simp only [Codec.bits_encode] at h
    rw [readScoreSep_eq] at h
    exact h]
  let K := A24.body (A24.gamA pub) pub.prm.ν m false
  let f := residual (KSGlue.signSketchCLM T) (ratPoint z)
  let a0 := A24.sepOracle (A24.gamA pub) pub.prm.ν m false (basePoint y)
  have hsep0 (e : ℚ) (he : 0 < e) : Cited.WSEPValid K (basePoint y) e a0 :=
    A24.sepOracle_valid hm hΓ hν false (basePoint y) e he
  have hword : A24.readCitedOptVec (s (Cited.pointQuery (A24.dimA m) (A24.outerR m)
      (A24.nameCode m false) (basePoint y) δ)) =
      (a0.isSome, (a0.map List.ofFn).getD []) := by
    rw [es, A24.readCitedOptVec_encOptVec]
  simp only [liftedSep, vectorPrefix_basePoint, qbase, hword]
  cases ha : a0 with
  | some b =>
    refine ⟨some (Fin.snoc b 0), ?_, ?_⟩
    · change A24.encCitedOptVec (true, List.ofFn b ++ [0]) = Cited.encOptVec (some (Fin.snoc b 0))
      rw [← ofFn_snoc_rat, A24.encCitedOptVec_some]
    · have hb : Cited.WSEPValid K (basePoint y) δ (some b) := ha ▸ hsep0 δ hδ
      exact wsep_lift_base hδ.le hb
  | none =>
    have hk := (A24.body_circumscribed hm hΓ hν false).2.1.isClosed
    have hbase : Cited.toReal (basePoint y) ∈ K :=
      mem_of_all_outerNbhd hk _ (fun e he => by
        have hh := hsep0 e he
        rw [ha] at hh
        exact hh)
    have ht := getRat_ofFn y (Fin.last (A24.dimA m))
    change getRat (List.ofFn y) (A24.dimA m) = height y at ht
    simp only [Option.isSome_none, Bool.cond_false, ht]
    by_cases hcap : residualBound m + 2 < height y
    · refine ⟨some (capDirection (A24.dimA m)), ?_, ?_⟩
      · simp only [hcap, decide_true, Bool.cond_true]
        change A24.encCitedOptVec (true, List.replicate (A24.dimA m) 0 ++ [1]) =
          Cited.encOptVec (some (Fin.snoc 0 1))
        rw [← List.ofFn_const (A24.dimA m) (0 : ℚ), ← ofFn_snoc_rat, A24.encCitedOptVec_some]
        rfl
      · apply wsep_lift_cap (f := f) hδ.le
        change (residualBound m : ℝ) + 2 < ((height y : ℚ) : ℝ)
        have h : ((residualBound m + 2 : ℚ) : ℝ) < ((height y : ℚ) : ℝ) :=
          Rat.cast_lt.mpr hcap
        push_cast at h
        exact h
    · let S := sketchFlatRat pub.prm.CT (m + 1) T
      let r := residualVector S z (basePoint y)
      have er : runtimeResidual (m + 1)
            (runtimeSketchRat pub.prm.CT (m + 1) (encSketch T))
            (List.ofFn z) (List.ofFn (basePoint y)) = List.ofFn r := by
        rw [runtimeSketchRat_ofFn, runtimeResidual_ofFn]
      have ev : dot (List.ofFn r) (List.ofFn r) = residualQ S z (basePoint y) := by
        rw [dot_ofFn, residualQ]
        simp [pow_two, r]
      have evalue : (residualQ S z (basePoint y) : ℝ) = f (basePoint (Cited.toReal y)) :=
        residualQ_correct S (KSGlue.signSketchCLM T)
          (sketchFlatRat_applySketchMatrix pub.prm.CT T) z (basePoint y)
      simp only [hcap, decide_false, Bool.cond_false, er, ev]
      by_cases hbad : height y < residualQ S z (basePoint y)
      · let g := residualTangent S z (basePoint y)
        have et : runtimeTangent m (runtimeSketchRatTranspose pub.prm.CT (m + 1) (encSketch T))
            (List.ofFn r) = List.ofFn g := by
          rw [runtimeSketchRatTranspose_ofFn]
          exact runtimeTangent_ofFn S z (basePoint y)
        refine ⟨some (A24.normalizeQ (-Fin.snoc (-g) 1)), ?_, ?_⟩
        · simp only [hbad, decide_true, Bool.cond_true, et, runVecScale_ofFn]
          have hneg : (fun i => (-1 : ℚ) * g i) = -g := by funext i; simp
          rw [hneg, ← ofFn_snoc_rat, A24.normalizeCutVector_ofFn, A24.encCitedOptVec_some]
        · apply wsep_lift_tangent (f := f)
            ((scoreBody_circumscribed hm hΓ hν T (ratPoint z) hz).2.2.1.mono interior_subset)
            hδ.le g evalue
          · change ((height y : ℚ) : ℝ) < (residualQ S z (basePoint y) : ℝ)
            exact Rat.cast_lt.mpr hbad
          · intro x hx
            exact residualTangent_valid S (KSGlue.signSketchCLM T)
              (sketchFlatRat_applySketchMatrix pub.prm.CT T) z (basePoint y) x
      · refine ⟨none, by simp [hbad, Cited.encOptVec], ?_⟩
        apply wsep_lift_none (f := f) hδ.le
        change basePoint (Cited.toReal y) ∈ K ∧
          f (basePoint (Cited.toReal y)) ≤ ((height y : ℚ) : ℝ) ∧
          ((height y : ℚ) : ℝ) ≤ (residualBound m : ℝ) + 2
        refine ⟨hbase, ?_, ?_⟩
        · rw [← evalue]
          exact Rat.cast_le.mpr (le_of_not_gt hbad)
        · have h : ((height y : ℚ) : ℝ) ≤ ((residualBound m + 2 : ℚ) : ℝ) :=
            Rat.cast_le.mpr (le_of_not_gt hcap)
          push_cast at h
          exact h

end PurePrivacy1694.KST81.A27
