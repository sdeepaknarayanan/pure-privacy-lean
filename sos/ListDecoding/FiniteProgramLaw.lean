module

public import ListDecoding.FiniteParameters
public import ListDecoding.FinitePrivacy

/-!
# Output shape and independence for the precise program
-/

@[expose] public section

namespace ListDecoding

theorem finitePreciseProgram_outputSize {ks kc : ℕ} {S C : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    (solve : SoS.Solver.Input → SoS.Solver.Output)
    (choose : Cited.DensestBallInput × List Bool → List ℚ)
    (coins : Cited.DensestBallInput → ℕ) (constants : FiniteConstants)
    {n d : ℕ} (p : Parameters) (T : ℕ) (X : QData n d)
    (hα : 0 < p.α) (hα₁ : p.α ≤ 1) (tape : List Bool) :
    OutputSize d (162 / (p.α : ℝ))
      ((finitePreciseProgram sample count solve choose coins constants).run (encInput (mkInput p T X)) tape) := by
  let c := finiteInputParameters constants (mkInput p T X)
  have hslots : c.aggregation.candidatesPerBlock = aggregationSlots p.α := by
    simp only [c, finiteInputParameters, inputParameters_mkInput]
    rfl
  have hS : 0 < c.aggregation.candidatesPerBlock := hslots ▸ aggregationSlots_pos hα
  have hcap : (c.aggregation.rounds : ℝ) ≤ 162 / (p.α : ℝ) := by
    rw [AggregationParameters.rounds, hslots]
    exact_mod_cast twice_aggregationSlots_le hα hα₁
  have hs := finiteStages_outputSize sample count solve choose coins c d
    (preciseInputBlockCount (mkInput p T X)) (inputParameters (mkInput p T X)).β
    (inputRecords (mkInput p T X)) tape hS
  simp only [finitePreciseProgram, decodeInput_encInput]
  exact ⟨hs.1.trans hcap, hs.2⟩

theorem finitePreciseProgram_support_size {ks kc : ℕ} {S C : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    (solve : SoS.Solver.Input → SoS.Solver.Output)
    (choose : Cited.DensestBallInput × List Bool → List ℚ)
    (coins : Cited.DensestBallInput → ℕ) (constants : FiniteConstants)
    {n d : ℕ} (p : Parameters) (T : ℕ) (X : QData n d)
    (hα : 0 < p.α) (hα₁ : p.α ≤ 1) {L : Output}
    (h : L ∈ (lawOf (finitePreciseProgram sample count solve choose coins constants) (mkInput p T X)).support) :
    OutputSize d (162 / (p.α : ℝ)) L := by
  obtain ⟨r, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact finitePreciseProgram_outputSize sample count solve choose coins constants p T X hα hα₁ _

/-- Exact split into the projection kernel and independent post-projection tapes,
including the fixed zero branch. -/
theorem finiteStages_law {ks kc : ℕ} {S C : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    (solve : SoS.Solver.Input → SoS.Solver.Output)
    (choose : Cited.DensestBallInput × List Bool → List ℚ)
    (coins : Cited.DensestBallInput → ℕ) (c : FiniteStageParameters)
    (d T : ℕ) (beta : ℚ) (X : Output) (hscore : c.score.dimension = c.signsSide ^ 2) :
    (MaxCut.coins (finiteStageBudget c X.length d T beta)).map
      (finiteStages sample count solve choose coins c d T beta X) =
        ((MaxCut.coins (projectionDrawBudget c d)).map
          (fun tape => finiteProjection sample count solve c d X tape hscore)).bind
        (fun choice => choice.elim (PMF.pure [zeroPoint d])
          (fun U => finiteProjectionTailLaw solve choose coins c U X.length T beta X)) := by
  let a := projectionDrawBudget c d
  let b := X.length * partitionKeyWidth X.length beta + T * blockDrawBudget c +
    c.aggregation.rounds * c.aggregationWidth
  have hbudget : finiteStageBudget c X.length d T beta = a + b := by
    simp only [a, b, finiteStageBudget]
    omega
  rw [hbudget, PMF.bind_map]
  let f := fun (first last : List Bool) =>
    (finiteProjection sample count solve c d X first hscore).elim [zeroPoint d]
      (fun U => finiteAfterProjection solve choose coins c U T beta X last)
  have hr : finiteStages sample count solve choose coins c d T beta X =
      fun tape => f (tape.take a) (tape.drop a) := by
    funext bits
    simp only [finiteStages, dite_eq_left hscore, f, a]
    cases finiteProjection sample count solve c d X (bits.take (projectionDrawBudget c d)) hscore <;> rfl
  rw [hr, mapCoins_split a b f]
  congr 1
  funext first
  unfold f
  cases hp : finiteProjection sample count solve c d X first hscore
  · simp only [Function.comp_apply, hp, Option.elim_none]
    exact PMF.map_const (MaxCut.coins b) [zeroPoint d]
  · simp only [Function.comp_apply, hp, Option.elim_some]
    rfl

/-- The public signs and the private sampler use separate fair tape segments.
Numerical recovery post-processes the sketch for each fixed set of signs. -/
theorem finiteProjection_law {ks kc : ℕ} {S C : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    (solve : SoS.Solver.Input → SoS.Solver.Output) (c : FiniteStageParameters) (d : ℕ)
    (X : Output) (hscore : c.score.dimension = c.signsSide ^ 2) :
    let a := c.signsSide ^ 2 * (d * d)
    let b := c.score.levels * c.offsetWidth + c.countCalls * c.countWidth +
      c.scoreDrawWidth + c.sampleWidth
    (MaxCut.coins (projectionDrawBudget c d)).map (fun tape => finiteProjection sample count solve c d X tape hscore) =
      (MaxCut.coins a).bind fun signTape =>
        let Z := MaxCut.signZ c.signsSide (MaxCut.signsOf (c.signsSide ^ 2) d signTape)
        ((MaxCut.coins b).map (fun tape =>
          finiteSketchWithMap sample count solve c d X tape hscore Z)).map
          (finiteRecoverWithMap solve c d hscore Z) := by
  intro a b
  have hcount : projectionDrawBudget c d = a + b := by
    simp only [projectionDrawBudget, a, b]
    omega
  rw [hcount]
  let f := fun first last =>
    let Z := MaxCut.signZ c.signsSide (MaxCut.signsOf (c.signsSide ^ 2) d first)
    finiteRecoverWithMap solve c d hscore Z
      (finiteSketchWithMap sample count solve c d X last hscore Z)
  change (MaxCut.coins (a + b)).map (fun tape => f (tape.take a) (tape.drop a)) = _
  rw [mapCoins_split a b f]
  simp only [PMF.map_comp, Function.comp_def, f]

end ListDecoding
