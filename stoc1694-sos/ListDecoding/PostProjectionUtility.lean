module

public import ListDecoding.AggregationBudget
public import ListDecoding.FiniteBlockSuccess
public import ListDecoding.FinitePrivacy
public import ListDecoding.ProjectionClipCertificate
public import CslibFrontier.Probability.PMF.EventBind

/-! Utility of the exact post-projection tape of the finite Section 11 program. -/

@[expose] public section

open SoS.Solver Matrix MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace ListDecoding

private theorem listPoint_ofFn_eq {d : ℕ} (x : QPoint d) : listPoint d (List.ofFn x) = x := by
  funext j
  unfold listPoint
  rw [List.getD_eq_getElem (List.ofFn x) 0 (by simpa only [List.length_ofFn] using j.isLt),
    List.getElem_ofFn]

private theorem hits_liftStageCenter {d q : ℕ} (U : Matrix (Fin d) (Fin q) ℚ) (hU : Uᵀ * U = 1)
    (μ : Vec d) (F : ℝ) (hF : 0 ≤ F)
    (hProjection : ‖frameMul (U.map (Rat.castHom ℝ)) (frameMul (U.map (Rat.castHom ℝ))ᵀ μ) - μ‖ ≤ 8 * F)
    (L : Output)
    (h : Hits L (frameMul (U.map (Rat.castHom ℝ))ᵀ μ) ((2 + 1 / 1000 : ℝ) * (41 * F))) :
    Hits (L.map (liftStageCenter U)) μ (91 * F) := by
  obtain ⟨y, hy, v, hv, hc⟩ := h
  refine ⟨liftStageCenter U y, List.mem_map_of_mem hy, liftRationalCenter U v, ?_, ?_⟩
  · rw [← hv, liftStageCenter, listPoint_ofFn_eq]
  · rw [ofRat_liftRationalCenter]
    exact liftedError_le (U.map (Rat.castHom ℝ)) (frameOrthonormal_cast U hU) hF hProjection hc

private theorem candidates_length_eq (solve : SoS.Solver.Input → SoS.Solver.Output)
    (f : FiniteStageParameters) (tape : List Bool) (read : ℕ → List ℚ) (slices : List (List ℕ)) (start : ℕ) :
    (decodeSlices (finiteBlockDecoder solve f tape) read start slices).length =
      slices.length * f.aggregation.candidatesPerBlock := by
  induction slices generalizing start with
  | nil => simp [decodeSlices]
  | cons x xs ih =>
    simp only [decodeSlices, List.length_append, finiteBlockDecoder_length, ih, List.length_cons, Nat.succ_mul]
    exact Nat.add_comm _ _

set_option maxHeartbeats 1200000 in
/-- From a frame satisfying the E1 residual bound, the remaining implemented tape
has failure mass at most three quarters of the public failure budget. -/
theorem finiteProjectionTailLaw_failure_of_good_frame
    {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolve : ∀ P : Problem, P.Valid → ∀ η γ : ℚ, 0 < η → 0 < γ → Correct P η γ (solve (P, η, γ)))
    (hMatrix : Cited.MatrixSamplingWithoutReplacement)
    (choose : Cited.DensestBallInput × List Bool → List ℚ) (coins : Cited.DensestBallInput → ℕ)
    (hlen : ∀ a : Cited.DensestBallInput, a.Valid → ∀ r : List Bool, r.length = coins a →
      (choose (a, r)).length = a.dimension)
    {Cball : ℝ} (hCball : 0 ≤ Cball) (hCount : DensestBallCountGuarantee choose coins Cball)
    (c : FiniteConstants) (p : Parameters) (n d T ell : ℕ)
    (hcDegree : 5 ≤ c.degreeMultiplier) (hcPrecision : 62 ≤ c.precisionMultiplier)
    (hp : p.Valid n d 1) (hShape : BlockShape p n T) {C_RIP c_RIP C : ℝ}
    (hCE2 : 1920000 ≤ C) (hCAgg : 4 * 8 * 81 ^ 2 * 6 * Cball ≤ C)
    (hSamples : PreciseSamples C_RIP c_RIP C p n d T)
    (U : Matrix (Fin d) (Fin (chooseFiniteParameters c p n d T ell).block.layout.dimension) ℚ)
    (hU : Uᵀ * U = 1) (X : QData n d) (μ : Vec d) (hμ : ‖μ‖ ≤ (p.R : ℝ))
    (hMoment : InputMoments p.model (inlierCount p.α n) p.t (fun i => ofRat (X i)) μ)
    (hProjection : ‖frameMul (U.map (Rat.castHom ℝ)) (frameMul (U.map (Rat.castHom ℝ))ᵀ μ) - μ‖ ≤
      8 * errorFactor p.model p.t p.α)
    (hPadding : ∀ decoderTape partitionTape Z,
      let f := chooseFiniteParameters c p n d T ell
      let data := List.ofFn (fun i => List.ofFn (X i))
      let read := fun i => List.ofFn (clipPoint f.Rbar (Uᵀ *ᵥ listPoint d (data.getD i [])))
      let slices := partitionSlices T (n / T) (randomKeyOrder n (partitionKeyWidth n p.β) partitionTape)
      Z.Sublist (decodeSlices (finiteBlockDecoder solve f decoderTape) read 0 slices) →
        coins (f.aggregation.densestInput Z) ≤ f.aggregationWidth) :
    let f := chooseFiniteParameters c p n d T ell
    (finiteProjectionTailLaw solve choose coins f U n T p.β (List.ofFn (fun i => List.ofFn (X i)))).toOuterMeasure
      {L | ¬ Hits L μ (91 * errorFactor p.model p.t p.α)} ≤ ENNReal.ofReal (3 * (p.β : ℝ) / 4) := by
  intro f
  let A := U.map (Rat.castHom ℝ)
  let q := f.block.layout.dimension
  let θ := frameMul Aᵀ μ
  let F := errorFactor p.model p.t p.α
  let Δ := 41 * F
  let data := List.ofFn (fun i => List.ofFn (X i))
  let read := fun i => List.ofFn (clipPoint f.Rbar (Uᵀ *ᵥ listPoint d (data.getD i [])))
  let u : QData n q := fun i => clipPoint (finiteFarBound p n) (Uᵀ *ᵥ X i)
  let width := partitionKeyWidth n p.β
  let pp := Cslib.Probability.PMF.uniformOfFintype (Fin (n * width) → Bool)
  let pd := MaxCut.coins (T * blockDrawBudget f)
  let pa := aggregationTapes f.aggregationWidth f.aggregation.rounds
  let π (keys : Fin (n * width) → Bool) := keyPermutation (tapeKeys keys)
  let slices (keys : Fin (n * width) → Bool) := partitionSlices T (n / T) (randomKeyOrder n width (List.ofFn keys))
  let cand keys decoder := decodeSlices (finiteBlockDecoder solve f decoder) read 0 (slices keys)
  let release keys decoder tapes := f.aggregation.aggregate choose coins (cand keys decoder) tapes
  let bad : Set Output := {L | ¬ Hits L μ (91 * F)}
  let step keys decoder := pa.map (fun tapes => (release keys decoder tapes).map (liftStageCenter U))
  let budget := ENNReal.ofReal ((p.β : ℝ) / 4)
  have hv := hp
  obtain ⟨hn, hd, ht, htEven, hα, hα₁, hε, hε₁, hβ, hβ₁, hR, _⟩ := hv
  have hβR : (0 : ℝ) < p.β := by exact_mod_cast hβ
  have hC14 : 14 ≤ C := (by norm_num : (14 : ℝ) ≤ 1920000).trans hCE2
  have htp : 0 < p.t := by omega
  obtain ⟨k, hk⟩ := htEven
  have htEq : p.t = 2 * k := by omega
  have hθ : ‖θ‖ ≤ (p.R : ℝ) := (frameMul_transpose_norm_le A (frameOrthonormal_cast U hU) μ).trans hμ
  have hF₁ : 1 ≤ F := errorFactor_one_le p ht hα hα₁
  have hF : 0 ≤ F := (by norm_num : (0 : ℝ) ≤ 1).trans hF₁
  have hΔ : 0 ≤ Δ := by dsimp only [Δ]; positivity
  have hρ := finiteAggregationRadius_bounds p ht ⟨k, hk⟩ hα hα₁
  have hρ₁ : 1 ≤ f.aggregation.radius := by
    have h1 : (1 : ℝ) ≤ f.aggregation.radius := by
      have h2 : 1 ≤ Δ := by dsimp [Δ]; linarith only [hF₁]
      exact h2.trans hρ.1
    exact_mod_cast h1
  have hRbar : 0 ≤ finiteFarBound p n := by
    unfold finiteFarBound
    have hR₀ : 0 ≤ p.R := (by norm_num : (0 : ℚ) ≤ 1).trans hR
    positivity
  have hUbound (i : Fin n) : ‖ofRat (u i)‖ ≤ (f.block.Rbar : ℝ) := clipPoint_norm_le _ hRbar _
  have hRead (i : Fin n) : read i.val = List.ofFn (u i) := by
    have hi : i.val < data.length := by simpa only [data, List.length_ofFn] using i.isLt
    dsimp only [read]
    rw [List.getD_eq_getElem data [] hi]
    change List.ofFn (clipPoint f.Rbar (Uᵀ *ᵥ listPoint d ((List.ofFn (fun i => List.ofFn (X i)))[i.val]))) = _
    rw [List.getElem_ofFn, listPoint_ofFn_eq]
    rfl
  obtain ⟨I, hI, hIcert⟩ := projectedClip_inlierCertificate p hp U hU X μ hμ hMoment
  have hRank : q ≤ rank p.model p.α p.t := by
    change min (finiteSketchRank p) d ≤ _
    rw [← finiteSketchRank_eq p htp hα]
    exact min_le_left _ _
  have hq : 0 < q := by
    change 0 < min (finiteSketchRank p) d
    exact lt_min (by have := finiteBlockRank_two_le p ht hα hα₁; omega) hd
  let goodPartition : Set (Fin (n * width) → Bool) :=
    {keys | SubsampleE2 (fun i => ofRat (u i)) θ k (modelMomentScale p) (subsampleGoodCount p n T) T (π keys)}
  have hE2 : pp.toOuterMeasure goodPartitionᶜ ≤ budget :=
    subsampleE2_sorted_keys hMatrix hCE2 hp hShape hSamples hq htEq hRank (fun i => ofRat (u i)) θ I hI
      (lt_of_lt_of_le (by norm_num) (modelMomentScale_one_le p ht hα hα₁)) (by simpa only [htEq] using hIcert)
  have hRadius : (Δ ≤ (f.aggregation.radius : ℝ)) ∧
      ((f.aggregation.radius : ℝ) ≤ (1 + 1 / 4000 : ℝ) * Δ) := hρ
  have hBnd : 0 < f.aggregation.bound := (by norm_num : (0 : ℚ) < 1).trans_le hR
  have hS : 0 < f.aggregation.candidatesPerBlock := aggregationSlots_pos hα
  have hτ : 0 < f.radialAccuracy := by change (0 : ℚ) < (2 : ℚ) ^ (-((n + 20 : ℕ) : ℤ)); positivity
  have hEb (_ : f.aggregation.radius < f.aggregation.bound) : f.aggregation.densestCountLoss Cball ≤ (T : ℝ) / 4 := by
    exact finiteAggregation_budget p hn hd (show q ≤ d from min_le_right _ _) hRank hα hα₁ hε hβ hβ₁
      hR hρ₁ hCball hCAgg hSamples.2.1
  have hErrBudget : ENNReal.ofReal (f.aggregation.β : ℝ) = budget := by
    change ENNReal.ofReal (((p.β / 4 : ℚ) : ℝ)) = ENNReal.ofReal ((p.β : ℝ) / 4)
    push_cast
    rfl
  let goodDecode keys : Set (List Bool) := {decoder | (9 / 10 : ℝ) * T ≤ candidateBallCount q (cand keys decoder) θ Δ}
  have hAgg keys decoder (hNear : decoder ∈ goodDecode keys) : (step keys decoder).toOuterMeasure bad ≤ budget := by
    have hY (hr : f.aggregation.radius < f.aggregation.bound) :
        (f.aggregation.densestInput (cand keys decoder)).Valid := by
      refine finiteCandidates_valid solve f decoder read (slices keys) rfl hq hS (by linarith only [hρ₁]) hr ?_ ?_ ?_ ?_ hτ
        (fun _ h => h)
      · change 0 < p.ε / 2; positivity
      · change p.ε / 2 ≤ 1; linarith only [hε₁]
      · change 0 < p.β / 4; positivity
      · change p.β / 4 ≤ 1; linarith only [hβ₁]
    have hsize : (cand keys decoder).length ≤ T * f.aggregation.candidatesPerBlock := by
      change (decodeSlices (finiteBlockDecoder solve f decoder) read 0 (slices keys)).length ≤ _
      rw [candidates_length_eq, partitionSlices_length]
    have hWidth (_ : f.aggregation.radius < f.aggregation.bound) (Z : Output) (hZ : Z.Sublist (cand keys decoder)) :
        coins (f.aggregation.densestInput Z) ≤ f.aggregationWidth := hPadding decoder (List.ofFn keys) Z hZ
    have h := f.aggregation.aggregate_tapes_failure_le choose coins hlen Cball hCount hShape.1 hS
      hΔ hBnd hθ hRadius.1 hRadius.2 hEb hY hsize hNear f.aggregationWidth hWidth
    rw [hErrBudget] at h
    change (pa.map ((List.map (liftStageCenter U)) ∘ release keys decoder)).toOuterMeasure bad ≤ budget
    rw [← PMF.map_comp, PMF.toOuterMeasure_map_apply]
    refine (measure_mono ?_).trans h
    intro L hBad hGood
    exact hBad (hits_liftStageCenter U hU μ F hF hProjection L hGood)
  have hDecoder keys (hGood : keys ∈ goodPartition) : pd.toOuterMeasure (goodDecode keys)ᶜ ≤ budget := by
    have h := finiteBlockDecoder_E3_of_subsampleE2 hsolve c p n d T ell hcDegree hcPrecision hp hShape
      hC14 hSamples k htEq (π keys) u θ hθ hUbound hGood
    refine (measure_mono ?_).trans h
    intro decoder hBad hGood'
    exact hBad (decoderE3_randomKeySlices_near keys u read hRead (finiteBlockDecoder solve f decoder) θ Δ hGood')
  have hTail : finiteProjectionTailLaw solve choose coins f U n T p.β data =
      pp.bind (fun keys => pd.bind (step keys)) := by
    rw [finiteProjectionTailLaw_eq solve choose coins f U n T p.β data (by simp [data]), MaxCut.coins, PMF.bind_map]
    rfl
  change (finiteProjectionTailLaw solve choose coins f U n T p.β data).toOuterMeasure bad ≤ _
  rw [hTail]
  have hdStep keys (_ : keys ∈ pp.support) (hGood : keys ∈ goodPartition) :
      (pd.bind (step keys)).toOuterMeasure bad ≤ budget + budget := by
    refine (Cslib.Probability.PMF.toOuterMeasure_bind_failure_le pd (step keys) (goodDecode keys) bad budget
      (fun decoder _ h => hAgg keys decoder h)).trans ?_
    exact add_le_add (hDecoder keys hGood) le_rfl
  calc
    _ ≤ pp.toOuterMeasure goodPartitionᶜ + (budget + budget) :=
      Cslib.Probability.PMF.toOuterMeasure_bind_failure_le pp _ goodPartition bad _ hdStep
    _ ≤ budget + (budget + budget) := add_le_add hE2 le_rfl
    _ = _ := by
      dsimp [budget]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end ListDecoding
