module

public import ListDecoding.PostProjectionUtility
public import ListDecoding.FiniteProgramLaw
public import ListDecoding.ScoreDrawWidth

/-! The exact program law from its private, accurate first stage and public tape bounds. -/

@[expose] public section

open SoS.Solver Cslib.Privacy Matrix
open scoped ENNReal Matrix

namespace ListDecoding

/-- A returned frame has the E1 residual and is exactly orthonormal. -/
def FiniteE1FrameGood {d q : ℕ} (p : Parameters) (μ : Vec d) :
    Option (Matrix (Fin d) (Fin q) ℚ) → Prop
  | none => False
  | some U => Uᵀ * U = 1 ∧
      ‖frameMul (U.map (Rat.castHom ℝ)) (frameMul (U.map (Rat.castHom ℝ))ᵀ μ) - μ‖ ≤
        8 * errorFactor p.model p.t p.α

/-- Width sufficient for DensestBall on the unpruned candidate list and its sublists. -/
def FiniteTailPadding {d q : ℕ} (solve : SoS.Solver.Input → SoS.Solver.Output)
    (coins : Cited.DensestBallInput → ℕ) (f : FiniteStageParameters)
    (U : Matrix (Fin d) (Fin q) ℚ) (n T : ℕ) (β : ℚ) (data : Output) : Prop :=
  ∀ decoderTape partitionTape Z,
    let read := fun i => List.ofFn (clipPoint f.Rbar (Uᵀ *ᵥ listPoint d (data.getD i [])))
    let slices := partitionSlices T (n / T) (randomKeyOrder n (partitionKeyWidth n β) partitionTape)
    Z.Sublist (decodeSlices (finiteBlockDecoder solve f decoderTape) read 0 slices) →
      coins (f.aggregation.densestInput Z) ≤ f.aggregationWidth

/-- The law of the implemented first-stage frame, with the actual encoded input length. -/
noncomputable def finitePreciseFirstLaw {ks kc : ℕ} {S C : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    (solve : SoS.Solver.Input → SoS.Solver.Output) (c : FiniteConstants) (p : Parameters)
    {n d : ℕ} (T : ℕ) (X : QData n d) : PMF (Option (Matrix (Fin d) (Fin (min (finiteSketchRank p) d)) ℚ)) :=
  let f := chooseFiniteParameters c p n d T (encInput (mkInput p T X)).length
  let data := List.ofFn (fun i => List.ofFn (X i))
  (MaxCut.coins (projectionDrawBudget f d)).map (fun tape => finiteProjection sample count solve f d data tape rfl)

theorem finitePreciseProgram_law_eq {ks kc : ℕ} {S C : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    (solve : SoS.Solver.Input → SoS.Solver.Output)
    (choose : Cited.DensestBallInput × List Bool → List ℚ) (coins : Cited.DensestBallInput → ℕ)
    (c : FiniteConstants) (p : Parameters) {n d : ℕ} (T : ℕ) (X : QData n d) :
    let f := chooseFiniteParameters c p n d T (encInput (mkInput p T X)).length
    let data := List.ofFn (fun i => List.ofFn (X i))
    lawOf (finitePreciseProgram sample count solve choose coins c) (mkInput p T X) =
      (MaxCut.coins (finiteStageBudget f n d T p.β)).map
        (finiteStages sample count solve choose coins f d T p.β data) := by
  intro f data
  have hf : finiteInputParameters c (mkInput p T X) = f := by
    rw [finiteInputParameters, inputParameters_mkInput, inputRecords_mkInput]
    rfl
  have hcount : (finitePreciseProgram sample count solve choose coins c).coinCount (mkInput p T X) =
      finiteStageBudget f n d T p.β := by
    change finiteStageBudget (finiteInputParameters c (mkInput p T X)) (inputRecords (mkInput p T X)).length
      d T (inputParameters (mkInput p T X)).β = _
    rw [hf, inputParameters_mkInput, inputRecords_mkInput]
  have hraw (A : Program) (x : Input) : lawOf A x =
      (MaxCut.coins (A.coinCount x)).map (A.run (encInput x)) := by
    rw [lawOf, MaxCut.coins, PMF.map_comp]
    rfl
  rw [hraw, hcount]
  congr 1
  funext tape
  simp only [finitePreciseProgram, decodeInput_encInput, hf, inputParameters_mkInput]
  rfl

theorem finiteStages_failure_of_E1_good_frame {ks kc : ℕ} {S CS : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool CS Unit)
    (solve : SoS.Solver.Input → SoS.Solver.Output)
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
    (X : QData n d) (μ : Vec d) (hμ : ‖μ‖ ≤ (p.R : ℝ))
    (hMoment : InputMoments p.model (inlierCount p.α n) p.t (fun i => ofRat (X i)) μ)
    (hE1 : let f := chooseFiniteParameters c p n d T ell
      let data := List.ofFn (fun i => List.ofFn (X i))
      ((MaxCut.coins (projectionDrawBudget f d)).map
        (fun tape => finiteProjection sample count solve f d data tape rfl)).toOuterMeasure
          {U | ¬ FiniteE1FrameGood p μ U} ≤ ENNReal.ofReal ((p.β : ℝ) / 4))
    (hPadding : let f := chooseFiniteParameters c p n d T ell
      let data := List.ofFn (fun i => List.ofFn (X i))
      ∀ U, some U ∈ ((MaxCut.coins (projectionDrawBudget f d)).map
        (fun tape => finiteProjection sample count solve f d data tape rfl)).support →
          FiniteTailPadding solve coins f U n T p.β data) :
    let f := chooseFiniteParameters c p n d T ell
    let data := List.ofFn (fun i => List.ofFn (X i))
    ((MaxCut.coins (finiteStageBudget f n d T p.β)).map
      (finiteStages sample count solve choose coins f d T p.β data)).toOuterMeasure
        {L | ¬ Hits L μ (91 * errorFactor p.model p.t p.α)} ≤ ENNReal.ofReal p.β := by
  intro f data
  let P := (MaxCut.coins (projectionDrawBudget f d)).map
    (fun tape => finiteProjection sample count solve f d data tape rfl)
  let K := fun choice : Option (Matrix (Fin d) (Fin (min f.rank d)) ℚ) =>
    choice.elim (PMF.pure [zeroPoint d]) (fun U => finiteProjectionTailLaw solve choose coins f U n T p.β data)
  let good : Set (Option (Matrix (Fin d) (Fin (min f.rank d)) ℚ)) := {U | FiniteE1FrameGood p μ U}
  let bad : Set Output := {L | ¬ Hits L μ (91 * errorFactor p.model p.t p.α)}
  have he : data.length = n := by simp [data]
  have hβ0 : (0 : ℝ) ≤ p.β := by exact_mod_cast hp.2.2.2.2.2.2.2.2.1.le
  rw [← he, finiteStages_law sample count solve choose coins f d T p.β data rfl, he]
  change (P.bind K).toOuterMeasure bad ≤ _
  have hK choice (hSupport : choice ∈ P.support) (hGood : choice ∈ good) :
      (K choice).toOuterMeasure bad ≤ ENNReal.ofReal (3 * (p.β : ℝ) / 4) := by
    cases choice with
    | none => exact False.elim hGood
    | some U =>
      obtain ⟨hOrth, hResidual⟩ := hGood
      exact finiteProjectionTailLaw_failure_of_good_frame hsolve hMatrix choose coins hlen hCball hCount
        c p n d T ell hcDegree hcPrecision hp hShape hCE2 hCAgg hSamples U hOrth X μ hμ hMoment hResidual
        (hPadding U hSupport)
  calc
    _ ≤ P.toOuterMeasure goodᶜ + ENNReal.ofReal (3 * (p.β : ℝ) / 4) :=
      Cslib.Probability.PMF.toOuterMeasure_bind_failure_le P K good bad _ hK
    _ ≤ ENNReal.ofReal ((p.β : ℝ) / 4) + ENNReal.ofReal (3 * (p.β : ℝ) / 4) := add_le_add hE1 le_rfl
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

private theorem pure_output_private {D : Type} (Adj : D → D → Prop) (Y : Output) {ε : ℝ}
    (hε : 0 ≤ ε) : DifferentiallyPrivate Adj (fun _ => PMF.pure Y) ε 0 := by
  apply DifferentiallyPrivate.of_apply_le
  intro x y hxy out
  exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε))

private theorem finitePreciseTail_private {n d : ℕ}
    (solve : SoS.Solver.Input → SoS.Solver.Output)
    (choose : Cited.DensestBallInput × List Bool → List ℚ) (coins : Cited.DensestBallInput → ℕ)
    (hPrivate : ∀ ε : ℚ, DifferentiallyPrivate
      (fun a b => Cited.DensestBallNeighbor a b ∧ a.epsilon = ε) (Cited.densestBallLaw choose coins) (ε : ℝ) 0)
    (hlen : ∀ a : Cited.DensestBallInput, a.Valid → ∀ r : List Bool, r.length = coins a →
      (choose (a, r)).length = a.dimension)
    (c : FiniteConstants) (p : Parameters) (T : ℕ) (hp : p.Valid n d 1)
    (U : Matrix (Fin d) (Fin (min (finiteSketchRank p) d)) ℚ)
    (hPadding : ∀ X : QData n d, FiniteTailPadding solve coins
      (chooseFiniteParameters c p n d T (encInput (mkInput p T X)).length) U n T p.β
      (List.ofFn (fun i => List.ofFn (X i)))) :
    DifferentiallyPrivate (Replacement (n := n))
      (fun X : QData n d => finiteProjectionTailLaw solve choose coins
        (chooseFiniteParameters c p n d T (encInput (mkInput p T X)).length) U n T p.β
        (List.ofFn (fun i => List.ofFn (X i)))) ((p.ε : ℝ) / 2) 0 := by
  let f := chooseFiniteParameters c p n d T 0
  let cfg (X : QData n d) := chooseFiniteParameters c p n d T (encInput (mkInput p T X)).length
  let data (X : QData n d) := List.ofFn (fun i => List.ofFn (X i))
  let padding := fun X => (cfg X).aggregationWidth
  have hLen (X : QData n d) : (data X).length = n := by simp [data]
  have hRead : ∀ ⦃X Y : QData n d⦄, Replacement X Y →
      ∃ j : ℕ, ∀ i ≠ j, (data X).getD i [] = (data Y).getD i [] := by
    intro X Y hXY
    obtain ⟨j, _, hEq⟩ := hXY
    refine ⟨j.val, fun i hi => ?_⟩
    by_cases hin : i < n
    · have he : X ⟨i, hin⟩ = Y ⟨i, hin⟩ := hEq ⟨i, hin⟩ (fun he => hi (congrArg Fin.val he))
      rw [List.getD_eq_getElem (data X) [] (hLen X ▸ hin), List.getD_eq_getElem (data Y) [] (hLen Y ▸ hin)]
      change (List.ofFn (fun j => List.ofFn (X j)))[i]'(by simpa only [List.length_ofFn] using hin) =
        (List.ofFn (fun j => List.ofFn (Y j)))[i]'(by simpa only [List.length_ofFn] using hin)
      rw [List.getElem_ofFn, List.getElem_ofFn, he]
    · simp only [List.getD, List.getElem?_eq_none (show (data X).length ≤ i by rw [hLen]; omega),
        List.getElem?_eq_none (show (data Y).length ≤ i by rw [hLen]; omega), Option.getD_none]
  obtain ⟨_, hd, ht, heven, hα, hα₁, he, he₁, hb, hb₁, _, _⟩ := hp
  have hq : 0 < f.aggregation.dimension := lt_min (by have := finiteBlockRank_two_le p ht hα hα₁; omega) hd
  have hS : 0 < f.aggregation.candidatesPerBlock := aggregationSlots_pos hα
  have hF : 1 ≤ errorFactor p.model p.t p.α := errorFactor_one_le p ht hα hα₁
  have hρ : 0 < f.aggregation.radius := by
    have h : (0 : ℝ) < f.aggregation.radius := (by linarith only [hF] : 0 < 41 * errorFactor p.model p.t p.α).trans_le
      (finiteAggregationRadius_bounds p ht heven hα hα₁).1
    change (0 : ℝ) < (finiteAggregationRadius p : ℝ) at h
    exact_mod_cast h
  have he' : 0 < f.aggregation.ε := by change 0 < p.ε / 2; positivity
  have he₁' : f.aggregation.ε ≤ 1 := by change p.ε / 2 ≤ 1; linarith only [he₁]
  have hb' : 0 < f.aggregation.β := by change 0 < p.β / 4; positivity
  have hb₁' : f.aggregation.β ≤ 1 := by change p.β / 4 ≤ 1; linarith only [hb₁]
  have hτ : 0 < f.radialAccuracy := by change (0 : ℚ) < (2 : ℚ) ^ (-((n + 20 : ℕ) : ℤ)); positivity
  have h := finiteProjectionTailLaw_private solve choose coins hPrivate hlen f padding U n T p.β data
    hLen hRead rfl hq hS hρ he' he₁' hb' hb₁' hτ
    (fun X decoderTape partitionTape Z hZ => hPadding X decoderTape partitionTape Z hZ)
  have hEq (X : QData n d) : finiteProjectionTailLaw solve choose coins {f with aggregationWidth := padding X}
      U n T p.β (data X) = finiteProjectionTailLaw solve choose coins (cfg X) U n T p.β (data X) := rfl
  have hEpsilon : (f.aggregation.ε : ℝ) = (p.ε : ℝ) / 2 := by
    change (((p.ε / 2 : ℚ)) : ℝ) = _
    push_cast
    rfl
  simpa only [hEq, hEpsilon] using h

/-- The public score-draw width required by the finite categorical approximation. -/
def FinitePreciseScoreWidth (c : FiniteConstants) (p : Parameters) {n d : ℕ} (T : ℕ) (X : QData n d) : Prop :=
  let f := chooseFiniteParameters c p n d T (encInput (mkInput p T X)).length
  scoreSufficientDrawWidth f.score ≤ f.scoreDrawWidth

set_option maxHeartbeats 1200000 in
/-- Privacy and list size on every valid input shape, and the precise utility on
the frozen sample domain, from the E1 contracts and the two public padding bounds. -/
theorem finitePreciseProgram_guarantees {ks kc : ℕ} {S CS : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool CS Unit)
    (solve : SoS.Solver.Input → SoS.Solver.Output)
    (hsolve : ∀ P : Problem, P.Valid → ∀ η γ : ℚ, 0 < η → 0 < γ → Correct P η γ (solve (P, η, γ)))
    (hMatrix : Cited.MatrixSamplingWithoutReplacement)
    (choose : Cited.DensestBallInput × List Bool → List ℚ) (coins : Cited.DensestBallInput → ℕ)
    (hDensestPrivate : ∀ ε : ℚ, DifferentiallyPrivate
      (fun a b => Cited.DensestBallNeighbor a b ∧ a.epsilon = ε) (Cited.densestBallLaw choose coins) (ε : ℝ) 0)
    (hlen : ∀ a : Cited.DensestBallInput, a.Valid → ∀ r : List Bool, r.length = coins a →
      (choose (a, r)).length = a.dimension)
    {Cball : ℝ} (hCball : 0 ≤ Cball) (hCount : DensestBallCountGuarantee choose coins Cball)
    (c : FiniteConstants) (p : Parameters) (n d T : ℕ)
    (hcDegree : 5 ≤ c.degreeMultiplier) (hcPrecision : 62 ≤ c.precisionMultiplier)
    (hp : p.Valid n d 1) (hShape : BlockShape p n T) {C_RIP c_RIP C : ℝ}
    (hCE2 : 1920000 ≤ C) (hCAgg : 4 * 8 * 81 ^ 2 * 6 * Cball ≤ C)
    (admissible : Matrix (Fin d) (Fin (min (finiteSketchRank p) d)) ℚ → Prop)
    (hSupport : ∀ (X : QData n d) U, some U ∈ (finitePreciseFirstLaw sample count solve c p T X).support → admissible U)
    (hScoreWidth : ∀ X : QData n d, FinitePreciseScoreWidth c p T X)
    (hDensestWidth : ∀ (X : QData n d) U, admissible U → FiniteTailPadding solve coins
      (chooseFiniteParameters c p n d T (encInput (mkInput p T X)).length) U n T p.β
      (List.ofFn (fun i => List.ofFn (X i))))
    (hE1Privacy : (∀ X : QData n d, FinitePreciseScoreWidth c p T X) → DifferentiallyPrivate Replacement
      (fun X : QData n d => finitePreciseFirstLaw sample count solve c p T X) ((p.ε : ℝ) / 2) 0)
    (hE1Utility : ∀ (X : QData n d) (μ : Vec d), ‖μ‖ ≤ (p.R : ℝ) → PreciseSamples C_RIP c_RIP C p n d T →
      InputMoments p.model (inlierCount p.α n) p.t (fun i => ofRat (X i)) μ → FinitePreciseScoreWidth c p T X →
      (finitePreciseFirstLaw sample count solve c p T X).toOuterMeasure
        {U | ¬ FiniteE1FrameGood p μ U} ≤ ENNReal.ofReal ((p.β : ℝ) / 4)) :
    let A := finitePreciseProgram sample count solve choose coins c
    PrivateLists (fun X : QData n d => lawOf A (mkInput p T X)) d p.ε (162 / (p.α : ℝ)) ∧
      ∀ (X : QData n d) (μ : Vec d), ‖μ‖ ≤ (p.R : ℝ) → PreciseSamples C_RIP c_RIP C p n d T →
      InputMoments p.model (inlierCount p.α n) p.t (fun i => ofRat (X i)) μ →
      (lawOf A (mkInput p T X)).toOuterMeasure
        {L | ¬ Hits L μ (91 * errorFactor p.model p.t p.α)} ≤ ENNReal.ofReal p.β := by
  classical
  intro A
  let first := fun X : QData n d => finitePreciseFirstLaw sample count solve c p T X
  let cfg (X : QData n d) := chooseFiniteParameters c p n d T (encInput (mkInput p T X)).length
  let data (X : QData n d) := List.ofFn (fun i => List.ofFn (X i))
  let tail := fun (U : Matrix (Fin d) (Fin (min (finiteSketchRank p) d)) ℚ) (X : QData n d) =>
    finiteProjectionTailLaw solve choose coins (cfg X) U n T p.β (data X)
  let last := fun (choice : Option (Matrix (Fin d) (Fin (min (finiteSketchRank p) d)) ℚ)) (X : QData n d) =>
    choice.elim (PMF.pure [zeroPoint d]) (fun U => if admissible U then tail U X else PMF.pure [zeroPoint d])
  have he : (0 : ℝ) ≤ (p.ε : ℝ) / 2 := by
    have h : (0 : ℝ) < p.ε := by exact_mod_cast hp.2.2.2.2.2.2.1
    positivity
  have hlast choice : DifferentiallyPrivate Replacement (last choice) ((p.ε : ℝ) / 2) 0 := by
    cases choice with
    | none => exact pure_output_private Replacement _ he
    | some U =>
      by_cases hU : admissible U
      · simpa only [last, Option.elim_some, ite_eq_left hU] using
          finitePreciseTail_private solve choose coins hDensestPrivate hlen c p T hp U (fun X => hDensestWidth X U hU)
      · simpa only [last, Option.elim_some, ite_eq_right hU] using
          (pure_output_private (Replacement (E := QPoint d) (n := n)) [zeroPoint d] he)
  have hLaw (X : QData n d) : lawOf A (mkInput p T X) = (first X).bind (fun U => last U X) := by
    rw [finitePreciseProgram_law_eq sample count solve choose coins c p T X]
    have hLen : (data X).length = n := by simp [data]
    change (MaxCut.coins (finiteStageBudget (cfg X) n d T p.β)).map
      (finiteStages sample count solve choose coins (cfg X) d T p.β (data X)) = _
    rw [← hLen, finiteStages_law sample count solve choose coins (cfg X) d T p.β (data X) rfl, hLen]
    change (first X).bind (fun choice => choice.elim (PMF.pure [zeroPoint d]) (fun U => tail U X)) = _
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro choice hchoice
    cases choice with
    | none => rfl
    | some U => simp only [last, Option.elim_some, ite_eq_left (hSupport X U hchoice)]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa only [hLaw] using (finiteAdaptive_private (hE1Privacy hScoreWidth) hlast)
  · intro X L hL
    exact finitePreciseProgram_support_size sample count solve choose coins c p T X hp.2.2.2.2.1 hp.2.2.2.2.2.1 hL
  · intro X μ hμ hSamples hMoment
    rw [finitePreciseProgram_law_eq sample count solve choose coins c p T X]
    exact finiteStages_failure_of_E1_good_frame sample count solve hsolve hMatrix choose coins hlen hCball hCount
      c p n d T (encInput (mkInput p T X)).length hcDegree hcPrecision hp hShape hCE2 hCAgg hSamples X μ hμ hMoment
      (hE1Utility X μ hμ hSamples hMoment (hScoreWidth X))
      (fun U hU => hDensestWidth X U (hSupport X U hU))

end ListDecoding
