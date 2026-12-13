module

public import ListDecoding.PaddedPreciseMachine
public import ListDecoding.PaddedBlockRuntime
public import ListDecoding.FiniteTailCallRuntime

/-! Specialize the exact post-projection compiler to the admitted machine tails. -/

@[expose] public section

open Turing.MultiTapeTM

namespace ListDecoding.PaddedPreciseInput

variable {B : PreciseBackend} {K a b : ℕ}

private theorem tailPadding_from_cap (hB : B.Guarantees) (x : PaddedPreciseInput B K a b) (y : Output)
    (h : ∃ U : Matrix (Fin x.d) (Fin (min x.cfg.rank x.d)) ℚ,
      y = projectionColumns U ∧ recoveryConfiguredFrameCap x.parameters x.n x.d
        B.frameConstant B.frameExponent U) :
    FiniteTailPadding B.solve B.coins x.cfg (projectionOfColumns x.d (min x.cfg.rank x.d) y)
      x.n x.blocks x.parameters.β x.records := by
  rcases x with ⟨⟨pad, word, coins⟩, hp⟩
  obtain ⟨p, n, d, T, X, hv, hShape, _, hw⟩ := hp.1
  change word = mkInput p T X at hw
  subst word
  let c := chooseFiniteParameters B.constants p n d T (encInput (mkInput p T X)).length
  have hCfg : finiteInputParameters B.constants (mkInput p T X) = c := by
    unfold finiteInputParameters c
    rw [inputParameters_mkInput, inputRecords_mkInput]
    rfl
  change (∃ U : Matrix (Fin d) (Fin (min (finiteSketchRank (inputParameters (mkInput p T X))) d)) ℚ,
    y = projectionColumns U ∧ recoveryConfiguredFrameCap (inputParameters (mkInput p T X))
      (inputRecords (mkInput p T X)).length d B.frameConstant B.frameExponent U) at h
  rw [inputParameters_mkInput, inputRecords_mkInput] at h
  obtain ⟨U, rfl, hU⟩ := h
  change FiniteTailPadding B.solve B.coins (finiteInputParameters B.constants (mkInput p T X))
    (projectionOfColumns d (min (finiteInputParameters B.constants (mkInput p T X)).rank d)
      (projectionColumns U)) (inputRecords (mkInput p T X)).length T (inputParameters (mkInput p T X)).β
      (List.ofFn fun i => List.ofFn (X i))
  rw [hCfg, inputRecords_mkInput, inputParameters_mkInput]
  have hCols := projectionOfColumns_projectionColumns U
  change FiniteTailPadding B.solve B.coins c
    (projectionOfColumns d (min (finiteSketchRank p) d) (projectionColumns U)) n T p.β _
  rw [hCols]
  exact hB.tailWidth p n d T X hv hShape U hU

theorem tail_polyTime (hB : B.Guarantees) (hK : 1 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ComputableInPolyTime (fun z : PreciseTailDomain B K a b => runTail z.val)
      encTailDomain encOutput := by
  let P := PaddedPreciseInput B K a b
  let A := PreciseTailDomain B K a b
  let e := enc B K a b
  let en : A ↪ List Bool := encTailDomain
  let main (z : A) := z.val.1.1
  let cols (z : A) := z.val.1.2
  let coins (z : A) := z.val.2
  have hz : ComputableInPolyTime Subtype.val en (encTailArgs (B := B) (K := K) (a := a) (b := b)) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hleft := (ComputableInPolyTime.fst (encPair e encOutput) encBits).comp hz
  have hA : ComputableInPolyTime main en e := (ComputableInPolyTime.fst e encOutput).comp hleft
  have hCols : ComputableInPolyTime cols en encOutput :=
    (ComputableInPolyTime.snd e encOutput).comp hleft
  have hTape : ComputableInPolyTime coins en encBits :=
    (ComputableInPolyTime.snd (encPair e encOutput) encBits).comp hz
  have f := chosenTailFields (B := B) hK ha hb
  have fields : FiniteTailRuntimeFields en (fun z : A => (main z).cfg) :=
    ⟨f.radiusBar.comp hA, f.dimension.comp hA, f.slots.comp hA, f.radius.comp hA,
      f.bound.comp hA, f.epsilon.comp hA, f.beta.comp hA, f.densestBetaInv.comp hA,
      f.candidateWidth.comp hA, f.aggregationWidth.comp hA⟩
  let readBlock : A × List Bool ↪ List Bool := encPair en encBits
  let writeBlock : P × List Bool ↪ List Bool := encPair e encBits
  let indexRecords := encPair encUnary encOutput
  have liftBlock :
      ComputableInPolyTime (fun p : (A × List Bool) × (ℕ × Output) => ((main p.1.1, p.1.2), p.2))
        (encPair readBlock indexRecords) (encPair writeBlock indexRecords) := by
    have hOuter := ComputableInPolyTime.fst readBlock indexRecords
    exact (((hA.comp (ComputableInPolyTime.fst en encBits)).prod
      (ComputableInPolyTime.snd en encBits)).comp hOuter).prod
        (ComputableInPolyTime.snd readBlock indexRecords)
  have hBlock := (finiteBlockDecoder_polyTime (B := B) hK ha hb).comp liftBlock
  apply finiteAfterProjectionColumns_polyTime B.ballMachine fields
    ((d_polyTime hK ha hb).comp hA) ((blocks_polyTime hK ha hb).comp hA)
    (beta_polyTime.comp hA) (records_polyTime.comp hA) hCols hTape hBlock
  · intro z
    exact chooseFiniteParameters_tailValid B.constants (main z).blocks (main z).bits (main z).valid
  · intro _
    rfl
  · intro z
    obtain ⟨U, hu, _⟩ := z.property.2
    change FiniteTailColumns (main z).cfg (main z).d (cols z)
    rw [show cols z = projectionColumns U from hu]
    exact finiteTailColumns_of_projectionColumns (main z).cfg (main z).d U
  · intro z
    exact z.property.1.ge
  · intro z
    exact tailPadding_from_cap hB (main z) (cols z) z.property.2

end ListDecoding.PaddedPreciseInput
