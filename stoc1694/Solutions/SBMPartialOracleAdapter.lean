import Solutions.SBMPartialMechanism
import Solutions.SBMPartialSDPEdgeLayout
import Solutions.SBMPartialSDPQuoted
import Solutions.SBMPartialSDPMatrixCost

set_option autoImplicit false

namespace PurePrivacy1694.SBMPartial.A18

open KSMain KST81 PolyComputable

set_option maxHeartbeats 3000000

private theorem pc_readInterval : PolyComputable Codec.bits Grid.intervalCodec Grid.intervalCodec.decode :=
  pc_runDecodePair pc_runRatDecode pc_runRatDecode

private def readMatrix (n : ℕ) (l : List Bool) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => (((A24.readGrid l)[i.val]?.getD [])[j.val]?.getD 0)

private theorem readMatrix_encode {n : ℕ} (X : Matrix (Fin n) (Fin n) ℚ) : readMatrix n (encQMat X) = X := by
  ext i j
  simp [readMatrix, List.getElem?_ofFn, i.isLt, j.isLt]

private theorem interval_payload (v η : ℚ) {t : ℝ} (hlo : (v : ℝ) ≤ t) (hhi : t ≤ ((v + η : ℚ) : ℝ)) :
    ValueInterval t η (Grid.intervalCodec.decode (bitPair (Cited.encRat v) (Cited.encRat (v + η)))) := by
  change ValueInterval t η (Grid.intervalCodec.decode (Grid.intervalCodec.encode (v, v + η)))
  rw [Codec.decode_encode]
  refine ⟨hlo, hhi, ?_⟩
  push_cast
  linarith

/-- Compose the certified GLS outputs with the three exact input quoters.
The decoder erases the graph field from its semantic input. Equality of
quotes proves that its output is independent of that field. -/
theorem numerics_of_quotes (hGLS : Cited.GLSWeakOptimization) (C₀ : ℕ) (ε₀ : ℚ)
    (hC : 0 < C₀) (hε : 0 < ε₀)
    (eq : RawEmpiricalInput → List Bool) (sq : RawScoreInput → List Bool)
    (dq : RawContext × List ℚ → List Bool) (mq : ℕ × List Bool → List Bool)
    (heq : PolyComputable rawEmpiricalCodec Codec.bits eq)
    (hsq : PolyComputable rawScoreCodec Codec.bits sq)
    (hdq : PolyComputable rawDecoderCodec Codec.bits dq)
    (hmq : PolyComputable (unaryCodec.prod Codec.bits) Codec.bits mq)
    (he : ∀ {n : ℕ} (G : Graph n) (η : ℚ), 2 ≤ n → 0 < η →
      eq (encodeGraph G, η) = certifiedRepairQuote (orderedEdgeIndex n)
        (0 : Fin 1 → Fin n → Fin n → ℚ) 0 0 (empiricalCoefficients (orderedEdgeIndex n) G) 0 η)
    (hs : ∀ {n : ℕ} (G : Graph n) (ξ : SketchSignMap n C₀) (v : SketchVertex n C₀) (η : ℚ),
      2 ≤ n → 0 < η →
      sq ((n, encodeGraph G, encSketch ξ), η, List.ofFn (meshPointQ v)) =
        certifiedRepairQuote (orderedEdgeIndex n) (signCoefficients ξ) (meshPointQ v) (1 / 2)
          (empiricalCoefficients (orderedEdgeIndex n) G) (sketchPenaltyQ n C₀ ε₀) η)
    (hd : ∀ {n : ℕ} (G : Graph n) (ξ : SketchSignMap n C₀) (v : SketchVertex n C₀), 2 ≤ n →
      dq ((n, encodeGraph G, encSketch ξ), List.ofFn (meshPointQ v)) =
        certifiedRepairQuote (orderedEdgeIndex n) (signCoefficients ξ) (meshPointQ v) 0 0 1 (1 / 8))
    (hm : ∀ (n : ℕ) (z : Fin ((edgeList n).length + 1) → ℚ),
      mq (n, encQVec z) = matrixInput (orderedEdgeIndex n) z) :
    ∃ N : Numerics C₀ ε₀, N.Computable := by
  obtain ⟨emp, hemp, eemp⟩ := poly_quotedEmpiricalInterval hGLS
  obtain ⟨score, hscore, escore⟩ := poly_quotedPenalizedInterval hGLS
  obtain ⟨dec, hdec, edec⟩ := poly_quotedDecoder hGLS
  obtain ⟨matrix, hmatrix, ematrix⟩ := poly_corrMatrix
  let E (p : RawEmpiricalInput) := Grid.intervalCodec.decode (emp (eq p))
  let S (p : RawScoreInput) := Grid.intervalCodec.decode (score (sq p))
  let D (p : RawContext × List ℚ) := matrix (mq (p.1.1, dec (dq p)))
  let ep {n : ℕ} (G : Graph n) (η : ℚ) := E (encodeGraph G, η)
  let sp {n : ℕ} (G : Graph n) (ξ : SketchSignMap n C₀) (w : Fin (C₀ * n) → ℚ) (η : ℚ) :=
    S ((n, encodeGraph G, encSketch ξ), η, List.ofFn w)
  let zeroGraph (n : ℕ) : Graph n := fun _ => false
  let dp {n : ℕ} (ξ : SketchSignMap n C₀) (w : Fin (C₀ * n) → ℚ) :=
    readMatrix n (D ((n, encodeGraph (zeroGraph n), encSketch ξ), List.ofFn w))
  have ep_ok {n : ℕ} (G : Graph n) (η : ℚ) (hn : 2 ≤ n) (hη : 0 < η) :
      ValueInterval (empiricalOpt G) η (ep G η) := by
    obtain ⟨v, hv, hlo, hhi⟩ := eemp (by omega) (orderedEdgeIndex n) G η hη
    unfold ep E
    rw [he G η hn hη, hv]
    exact interval_payload v η hlo hhi
  have sp_ok {n : ℕ} (G : Graph n) (ξ : SketchSignMap n C₀) (v : SketchVertex n C₀)
      (η : ℚ) (hn : 2 ≤ n) (hη : 0 < η) :
      ValueInterval (sketchScore G ξ ε₀ (sketchPoint v)) η (sp G ξ (meshPointQ v) η) := by
    have hp : 0 < C₀ * n := Nat.mul_pos hC (by omega)
    have hbox := meshPointQ_bound (by omega) hC v
    have hΛ : 0 ≤ sketchPenaltyQ n C₀ ε₀ := by unfold sketchPenaltyQ; positivity
    obtain ⟨val, hv, hlo, hhi⟩ := escore (by omega) hp (orderedEdgeIndex n) G ξ
      (meshPointQ v) hbox (sketchPenaltyQ n C₀ ε₀) η hΛ hη
    unfold sp S
    rw [hs G ξ v η hn hη, hv]
    change ValueInterval (penalizedScore G ξ (sketchPenaltyQ n C₀ ε₀ : ℝ) (sketchPoint v)) η _
    rw [← meshPointQ_cast]
    exact interval_payload val η hlo hhi
  have dp_exact {n : ℕ} (G : Graph n) (ξ : SketchSignMap n C₀) (v : SketchVertex n C₀) (hn : 2 ≤ n) :
      D ((n, encodeGraph G, encSketch ξ), List.ofFn (meshPointQ v)) = encQMat (dp ξ (meshPointQ v)) ∧
      spectralRealMatrix (dp ξ (meshPointQ v)) ∈ elliptope n ∧
      ∀ X ∈ elliptope n, residual ξ (spectralRealMatrix (dp ξ (meshPointQ v))) (sketchPoint v) ≤
        residual ξ X (sketchPoint v) + 1 / 8 := by
    have hp : 0 < C₀ * n := Nat.mul_pos hC (by omega)
    obtain ⟨z, hz, hX, hres⟩ := edec (by omega) hp (orderedEdgeIndex n) ξ (meshPointQ v)
      (meshPointQ_bound (by omega) hC v) (1 / 8) (by norm_num)
    have hword (H : Graph n) :
        D ((n, encodeGraph H, encSketch ξ), List.ofFn (meshPointQ v)) = encQMat (corrMatrix (orderedEdgeIndex n) z) := by
      unfold D
      rw [hd H ξ v hn, hz, hm n z, ematrix]
    have hdp : dp ξ (meshPointQ v) = corrMatrix (orderedEdgeIndex n) z := by
      unfold dp
      rw [hword, readMatrix_encode]
    refine ⟨by rw [hdp, hword], ?_⟩
    rw [hdp, ← meshPointQ_cast]
    refine ⟨hX, fun X h => ?_⟩
    have hr := hres X h
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hr
    exact hr
  let N : Numerics C₀ ε₀ :=
    ⟨@ep, @sp, @dp, @ep_ok, @sp_ok, fun ξ v hn => (dp_exact (zeroGraph _) ξ v hn).2⟩
  have ePC : PolyComputable rawEmpiricalCodec Grid.intervalCodec E :=
    (pc_readInterval.comp ((pc_runBits hemp).comp heq)).congr fun _ => rfl
  have sPC : PolyComputable rawScoreCodec Grid.intervalCodec S :=
    (pc_readInterval.comp ((pc_runBits hscore).comp hsq)).congr fun _ => rfl
  have dim : PolyComputable rawDecoderCodec unaryCodec (fun p => p.1.1) := fst.comp fst
  have dPC : PolyComputable rawDecoderCodec Codec.bits D :=
    ((pc_runBits hmatrix).comp (hmq.comp (dim.pair ((pc_runBits hdec).comp hdq)))).congr fun _ => rfl
  exact ⟨N, ⟨⟨E, ePC, fun _ _ _ _ => rfl⟩, ⟨S, sPC, fun _ _ _ _ _ _ => rfl⟩,
    ⟨D, dPC, fun G ξ v hn => (dp_exact G ξ v hn).1⟩⟩⟩

end PurePrivacy1694.SBMPartial.A18
