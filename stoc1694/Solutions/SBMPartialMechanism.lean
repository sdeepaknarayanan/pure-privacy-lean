import Solutions.SBMPartialBasicCost
import Solutions.SBMPartialGridRowCost
import Solutions.SBMPartialPublicCost
import Solutions.SBMPartialProgram
import Solutions.SBMPartialRandAlg
import Solutions.SBMPartialRecoveryLaw

set_option autoImplicit false

namespace PurePrivacy1694.SBMPartial

open KST81 KSA37 KSMain SBM1694FiniteWalk

abbrev RawContext := ℕ × List Bool × List Bool
abbrev rawContextCodec := unaryCodec.prod (Codec.bits.prod Codec.bits)
abbrev RawScoreInput := RawContext × ℚ × List ℚ
abbrev rawScoreCodec := rawContextCodec.prod (ratCodec.prod runVecCodec)
abbrev RawEmpiricalInput := List Bool × ℚ
abbrev rawEmpiricalCodec := Codec.bits.prod ratCodec
abbrev rawDecoderCodec := rawContextCodec.prod runVecCodec


def meshPointQ {n C₀ : ℕ} (v : SketchVertex n C₀) (i : Fin (C₀ * n)) : ℚ :=
  -sketchRadius n + ((v i).val : ℚ) * (2 * sketchRadius n / (sketchMesh n C₀ : ℚ))

theorem meshPointQ_cast {n C₀ : ℕ} (v : SketchVertex n C₀) :
    ratPoint (meshPointQ v) = sketchPoint v := by
  ext i
  change (meshPointQ v i : ℝ) = -(sketchRadius n : ℝ) +
    ((v i).val : ℝ) * (2 * (sketchRadius n : ℝ) / (sketchMesh n C₀ : ℝ))
  unfold meshPointQ
  push_cast
  rfl

/-- Every evaluated rational grid point lies in A.18's oracle domain. -/
theorem meshPointQ_bound {n C₀ : ℕ} (hn : 0 < n) (hC₀ : 0 < C₀) (v : SketchVertex n C₀) :
    ∀ i, |(meshPointQ v i : ℝ)| ≤ (n : ℝ) ^ 3 := by
  have hR : (0 : ℝ) < sketchRadius n := by
    unfold sketchRadius
    push_cast
    positivity
  have hbox := Grid.point_mem_scoringBox (sketchMesh_pos hn hC₀) hR v
  change sketchPoint v ∈ Grid.scoringBox (C₀ * n) (sketchRadius n : ℝ) at hbox
  rw [← meshPointQ_cast] at hbox
  intro i
  have h : |(meshPointQ v i : ℝ)| ≤ (sketchRadius n : ℝ) := hbox i
  simpa only [sketchRadius, Rat.cast_pow, Rat.cast_natCast] using h

def ValueInterval (v : ℝ) (η : ℚ) (r : ℚ × ℚ) : Prop :=
  (r.1 : ℝ) ≤ v ∧ v ≤ (r.2 : ℝ) ∧ (r.2 : ℝ) - r.1 ≤ (η : ℝ)

/-- The three A.18 calls needed by the single-tape program of A.21. -/
structure Numerics (C₀ : ℕ) (ε₀ : ℚ) where
  empirical : {n : ℕ} → Graph n → ℚ → ℚ × ℚ
  score : {n : ℕ} → Graph n → SketchSignMap n C₀ → (Fin (C₀ * n) → ℚ) → ℚ → ℚ × ℚ
  decoder : {n : ℕ} → SketchSignMap n C₀ → (Fin (C₀ * n) → ℚ) → Matrix (Fin n) (Fin n) ℚ
  empirical_ok : ∀ {n : ℕ} (G : Graph n) (η : ℚ), 2 ≤ n → 0 < η →
    ValueInterval (empiricalOpt G) η (empirical G η)
  score_ok : ∀ {n : ℕ} (G : Graph n) (ξ : SketchSignMap n C₀) (v : SketchVertex n C₀) (η : ℚ),
    2 ≤ n → 0 < η → ValueInterval (sketchScore G ξ ε₀ (sketchPoint v)) η
      (score G ξ (meshPointQ v) η)
  decoder_ok : ∀ {n : ℕ} (ξ : SketchSignMap n C₀) (v : SketchVertex n C₀), 2 ≤ n →
    spectralRealMatrix (decoder ξ (meshPointQ v)) ∈ elliptope n ∧
      ∀ X ∈ elliptope n, residual ξ (spectralRealMatrix (decoder ξ (meshPointQ v))) (sketchPoint v) ≤
        residual ξ X (sketchPoint v) + 1 / 8

namespace Numerics

variable {n C₀ : ℕ} {ε₀ : ℚ}

/-- The exact bit interfaces between A.18 and the scalar and grid samplers. -/
structure Computable (N : Numerics C₀ ε₀) : Prop where
  empirical : ∃ f : RawEmpiricalInput → ℚ × ℚ,
    PolyComputable rawEmpiricalCodec Grid.intervalCodec f ∧
    ∀ {n : ℕ} (G : Graph n) (η : ℚ), 2 ≤ n → 0 < η →
      f (encodeGraph G, η) = N.empirical G η
  score : ∃ f : RawScoreInput → ℚ × ℚ,
    PolyComputable rawScoreCodec Grid.intervalCodec f ∧
    ∀ {n : ℕ} (G : Graph n) (ξ : SketchSignMap n C₀) (v : SketchVertex n C₀) (η : ℚ),
      2 ≤ n → 0 < η →
      f ((n, encodeGraph G, encSketch ξ), η, List.ofFn (meshPointQ v)) = N.score G ξ (meshPointQ v) η
  decoder : ∃ f : RawContext × List ℚ → List Bool,
    PolyComputable rawDecoderCodec Codec.bits f ∧
    ∀ {n : ℕ} (G : Graph n) (ξ : SketchSignMap n C₀) (v : SketchVertex n C₀), 2 ≤ n →
      f ((n, encodeGraph G, encSketch ξ), List.ofFn (meshPointQ v)) = encQMat (N.decoder ξ (meshPointQ v))

abbrev scalarCenterScore (N : Numerics C₀ ε₀) (G : Graph n) : ℚ :=
  clipCenter (n.choose 2) (N.empirical G (Scalar.requestedWidth n ε₀ 2))

abbrev scalarCenterEdges (G : Graph n) : ℚ := edgeCountWord (encodeGraph G)

def start (n C₀ : ℕ) : SketchVertex n C₀ := fun _ => 0

def sketchStepCount (n C₀ : ℕ) (ε₀ : ℚ) : ℕ :=
  Grid.steps (C₀ * n) (sketchMesh n C₀) (sketchLambda ε₀) (sketchWidth n C₀ ε₀)

def sketchBlockSize (n C₀ : ℕ) (ε₀ : ℚ) : ℕ :=
  Grid.rowBits (C₀ * n) (sketchMesh n C₀) (sketchLambda ε₀) (sketchWidth n C₀ ε₀)

def sketchRowTolerance (n C₀ : ℕ) (ε₀ : ℚ) : ℚ :=
  Grid.rowWidth (C₀ * n) (sketchMesh n C₀) (sketchLambda ε₀) (sketchWidth n C₀ ε₀)

noncomputable def lower (N : Numerics C₀ ε₀) (G : Graph n) (ξ : SketchSignMap n C₀) :
    SketchVertex n C₀ → Fin (2 * (C₀ * n)) → ℚ :=
  Grid.directionLower (sketchLambda ε₀) (sketchRowTolerance n C₀ ε₀)
    (fun v => N.score G ξ (meshPointQ v)
      (Grid.scoreWidth (sketchLambda ε₀) (sketchRowTolerance n C₀ ε₀)))

private theorem lower_certified (N : Numerics C₀ ε₀) (hn : 2 ≤ n) (hC : 0 < C₀) (hε : 0 < ε₀)
    (G : Graph n) (ξ : SketchSignMap n C₀) (v : SketchVertex n C₀) (i : Fin (2 * (C₀ * n))) :
    (N.lower G ξ v i : ℝ) ≤ Grid.directionProbability (sketchLambda ε₀ : ℝ)
        (sketchScore G ξ ε₀ ∘ sketchPoint) v i ∧
      Grid.directionProbability (sketchLambda ε₀ : ℝ) (sketchScore G ξ ε₀ ∘ sketchPoint) v i -
        N.lower G ξ v i ≤ (sketchRowTolerance n C₀ ε₀ : ℝ) := by
  let lam := sketchLambda ε₀
  let W := sketchWidth n C₀ ε₀
  let k := C₀ * n
  let M := sketchMesh n C₀
  let ζ := sketchRowTolerance n C₀ ε₀
  have hn' : 0 < n := by omega
  have hk : 0 < k := Nat.mul_pos hC hn'
  have hM : 0 < M := sketchMesh_pos hn' hC
  have hlam : 0 < lam := by unfold lam sketchLambda; positivity
  have hl : 0 < Grid.logError lam := by
    unfold Grid.logError
    exact lt_min (by positivity) (by norm_num)
  have hδ : 0 < Grid.walkError k M lam W := by unfold Grid.walkError; positivity
  have hsteps : 0 < Grid.steps k M lam W := by unfold Grid.steps walkSteps; positivity
  have hζ : 0 < ζ := by unfold ζ sketchRowTolerance Grid.rowWidth; positivity
  have hζ1 : ζ ≤ 1 := by
    change Grid.walkError k M lam W / (8 * (k : ℚ) * (Grid.steps k M lam W : ℚ)) ≤ 1
    have hk1 : (1 : ℚ) ≤ k := by exact_mod_cast (Nat.one_le_of_lt hk)
    have hstep1 : (1 : ℚ) ≤ Grid.steps k M lam W := by exact_mod_cast (Nat.one_le_of_lt hsteps)
    have hden := mul_le_mul hk1 hstep1 (by norm_num : (0 : ℚ) ≤ 1) (by positivity : (0 : ℚ) ≤ k)
    have hδ1 : Grid.walkError k M lam W ≤ 1 := by
      unfold Grid.walkError
      have hpow : 1 / (2 : ℚ) ^ atomExponent k M (lam * W) ≤ 1 := by
        apply (div_le_one (by positivity)).2
        exact one_le_pow₀ (by norm_num)
      have hl1 : Grid.logError lam ≤ 1 :=
        (min_le_right _ _).trans (by norm_num)
      have hprod := mul_le_mul hl1 hpow (by positivity : (0 : ℚ) ≤ 1 / (2 : ℚ) ^ atomExponent k M (lam * W))
        zero_le_one
      linarith only [hprod]
    apply (div_le_one (by positivity)).2
    linarith only [hδ1, hden]
  apply Grid.directionLower_certified hk lam ζ hlam hζ hζ1
  · intro w j
    exact sketch_direction_absExponent_le hn' hC hε G ξ w j
  · intro w
    apply N.score_ok G ξ w _ hn
    unfold Grid.scoreWidth
    positivity

noncomputable def sketchProgram (N : Numerics C₀ ε₀) (G : Graph n) (ξ : SketchSignMap n C₀) :
    BitProg (SketchVertex n C₀) :=
  walkProgram (SBM.roundedNeighborStep (q := sketchBlockSize n C₀ ε₀) (N.lower G ξ) Grid.directionNext)
    (sketchStepCount n C₀ ε₀) (start n C₀)

noncomputable def program (N : Numerics C₀ ε₀) (m : ℕ) (G : Graph n) : BitProg (Label n) :=
  partialProgram (Scalar.drawRelease n ε₀ 1 (scalarCenterEdges G))
    (Scalar.drawRelease n ε₀ 2 (N.scalarCenterScore G))
    (fun r => SBM.Gated.a21Accept n C₀ (1 / (m : ℚ)) ε₀
      (Scalar.numericValue r.1, Scalar.numericValue r.2))
    (fun _ => true) (signCodec n C₀)
    (fun _ ξ => N.sketchProgram G ξ)
    (fun _ ξ v => spectralRound (N.decoder ξ (meshPointQ v)) (1 / (m : ℚ)))

theorem program_fits (N : Numerics C₀ ε₀) (m : ℕ) (G : Graph n) :
    (N.program m G).Fits (publicBits n C₀ ε₀) :=
  partialProgram_fits _ _ _ _ _ _ _ (walkBudget n C₀ ε₀) fun _ ξ =>
    walkProgram_fits _ _ _

noncomputable def implementation (N : Numerics C₀ ε₀) : TapeImplementation where
  bits n _ := publicBits n C₀ ε₀
  run _ m G tape := (N.program m G).run (List.ofFn tape)

theorem labelLaw_implementation (N : Numerics C₀ ε₀) (m : ℕ) (G : Graph n) :
    N.implementation.labelLaw m G =
      recoveryLaw C₀ m ε₀
        (fun G => Scalar.releaseLaw n ε₀ 1 (scalarCenterEdges G))
        (fun G => Scalar.releaseLaw n ε₀ 2 (N.scalarCenterScore G))
        Scalar.numericValue Scalar.numericValue
        (fun G ξ => sketchLaw ε₀ (N.lower G ξ) (start n C₀))
        (fun ξ v => N.decoder ξ (meshPointQ v)) G := by
  change (bitsLaw (publicBits n C₀ ε₀)).map (fun tape => (N.program m G).run (List.ofFn tape)) = _
  rw [BitProg.run_law _ (N.program_fits m G)]
  unfold program
  rw [partialProgram_law (fun G => Scalar.drawRelease n ε₀ 1 (scalarCenterEdges G))
    (fun G => Scalar.drawRelease n ε₀ 2 (N.scalarCenterScore G)) _ _ _ (fun G _ ξ => N.sketchProgram G ξ)]
  simp only [sketchProgram, walkProgram_law, recoveryLaw, scalarPairLaw, Scalar.releaseLaw]
  rfl

theorem scalar_laws (N : Numerics C₀ ε₀) (hn : 2 ≤ n) (hε : 0 < ε₀) :
    let e := fun G : Graph n => Scalar.releaseLaw n ε₀ 1 (scalarCenterEdges G)
    let s := fun G : Graph n => Scalar.releaseLaw n ε₀ 2 (N.scalarCenterScore G)
    (SBM.Gated.PureDP EdgeAdjacent e ((ε₀ : ℝ) / 4 + 2 * (sketchOmega ε₀ : ℝ)) ∧
      ∀ G, eventProb (e G) {r | 4 * (n : ℝ) / (ε₀ : ℝ) <
        |(Scalar.numericValue r : ℝ) - edgeCount G|} ≤ 2 * Real.exp (-(n : ℝ))) ∧
    (SBM.Gated.PureDP EdgeAdjacent s ((ε₀ : ℝ) / 4 + 2 * (sketchOmega ε₀ : ℝ)) ∧
      ∀ G, eventProb (s G) {r | 8 * (n : ℝ) / (ε₀ : ℝ) <
        |(Scalar.numericValue r : ℝ) - empiricalOpt G|} ≤ 2 * Real.exp (-(n : ℝ))) := by
  have hwidth (Δ : ℕ) (hΔ : 0 < Δ) : 0 < Scalar.requestedWidth n ε₀ Δ :=
    Scalar.requestedWidth_pos n ε₀ Δ hε hΔ
  have e := Scalar.scheduledRelease_spec n hn ε₀ hε 1 (by decide) EdgeAdjacent edgeCount
    scalarCenterEdges Scalar.edgeCount_range
    (fun G H h => by simpa using edgeCount_sensitivity G H h) (by
      intro G
      rw [edgeCountWord_eq]
      exact ⟨Scalar.edgeCount_range G, by simp; exact_mod_cast (hwidth 1 (by decide)).le⟩)
  have s := Scalar.scheduledRelease_spec n hn ε₀ hε 2 (by decide) EdgeAdjacent empiricalOpt
    N.scalarCenterScore (fun G => by simpa only [Set.mem_Icc, ← pairMass_eq_choose] using empiricalOpt_range G)
    (fun G H h => by simpa using empiricalOpt_sensitivity G H h) (by
      intro G
      obtain ⟨hlo, hhi, hw⟩ := N.empirical_ok G _ hn (hwidth 2 (by decide))
      apply clipCenter_correct _ _ (by exact_mod_cast (hwidth 2 (by decide)).le) _ hlo hhi hw
      simpa only [Set.mem_Icc, ← pairMass_eq_choose] using empiricalOpt_range G)
  dsimp only at e s ⊢
  push_cast at e s
  exact ⟨by simpa only [mul_one, Scalar.omega, sketchOmega] using e, by norm_num at s; exact s⟩

theorem sketch_laws (N : Numerics C₀ ε₀) (hn : 2 ≤ n) (hC : 0 < C₀) (hε : 0 < ε₀)
    (hP : Cited.WeightedPoincare) (ξ : SketchSignMap n C₀) :
    SBM.Gated.PureDP EdgeAdjacent (fun G => sketchLaw ε₀ (N.lower G ξ) (start n C₀))
      ((ε₀ : ℝ) / 2 + 2 * (sketchOmega ε₀ : ℝ)) ∧
    ∀ G : Graph n, eventProb (sketchLaw ε₀ (N.lower G ξ) (start n C₀))
      {v | (16 / (ε₀ : ℝ)) * (((C₀ * n : ℕ) : ℝ) * Real.log 2 + n + 1) <
        empiricalOpt G - sketchScore G ξ ε₀ (sketchPoint v)} ≤ Real.exp (-(n : ℝ)) :=
  finiteSketch_law hn hC hε hP ξ (fun G => N.lower G ξ) (start n C₀)
    (fun G v i => (N.lower_certified hn hC hε G ξ v i).1)
    (fun G v i => (N.lower_certified hn hC hε G ξ v i).2)

end Numerics
end PurePrivacy1694.SBMPartial
