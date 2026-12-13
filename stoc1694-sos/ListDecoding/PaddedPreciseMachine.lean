module

public import ListDecoding.PaddedPreciseHeaders
public import ListDecoding.RuntimeExtension

/-! Assemble the checked native stages on the actual padded input and tails. -/

@[expose] public section

open Turing.MultiTapeTM

namespace ListDecoding.PaddedPreciseInput

variable {B : PreciseBackend} {K a b : ℕ}

def tailTapeSize (x : PaddedPreciseInput B K a b) : ℕ :=
  x.n * partitionKeyWidth x.n x.parameters.β + x.blocks * blockDrawBudget x.cfg +
    x.cfg.aggregation.rounds * x.cfg.aggregationWidth

abbrev PreciseTailArgs (B : PreciseBackend) (K a b : ℕ) :=
  (PaddedPreciseInput B K a b × Output) × List Bool

abbrev encTailArgs : PreciseTailArgs B K a b ↪ List Bool :=
  encPair (encPair (enc B K a b) encOutput) encBits

def TailAdmitted (z : PreciseTailArgs B K a b) : Prop :=
  let x := z.1.1
  z.2.length = x.tailTapeSize ∧
    ∃ U : Matrix (Fin x.d) (Fin (min x.cfg.rank x.d)) ℚ,
      z.1.2 = projectionColumns U ∧
      recoveryConfiguredFrameCap x.parameters x.n x.d B.frameConstant B.frameExponent U

abbrev PreciseTailDomain (B : PreciseBackend) (K a b : ℕ) := {z : PreciseTailArgs B K a b // TailAdmitted z}

abbrev encTailDomain : PreciseTailDomain B K a b ↪ List Bool :=
  (Function.Embedding.subtype TailAdmitted).trans encTailArgs

def runTail (z : PreciseTailArgs B K a b) : Output :=
  let x := z.1.1
  finiteAfterProjectionColumns B.solve B.choose B.coins x.cfg x.d x.blocks x.parameters.β
    x.records z.1.2 z.2

theorem tailTape_length (x : PaddedPreciseInput B K a b) :
    (x.tape.drop (projectionDrawBudget x.cfg x.d)).length = x.tailTapeSize := by
  rw [List.length_drop, x.property.2.1]
  change finiteStageBudget x.cfg x.n x.d x.blocks x.parameters.β -
    projectionDrawBudget x.cfg x.d = _
  unfold finiteStageBudget tailTapeSize
  omega

theorem tailAdmitted_of_projection (hB : B.Guarantees) (x : PaddedPreciseInput B K a b)
    (tape : List Bool) (columns : Output)
    (h : finiteProjectionColumns B.sample B.count B.solve x.cfg x.d x.records tape = some columns) :
    TailAdmitted ((x, columns), x.tape.drop (projectionDrawBudget x.cfg x.d)) := by
  refine ⟨x.tailTape_length, ?_⟩
  rcases x with ⟨⟨pad, word, coins⟩, hp⟩
  obtain ⟨p, n, d, T, X, hv, hShape, _, hw⟩ := hp.1
  change word = mkInput p T X at hw
  subst word
  let c := chooseFiniteParameters B.constants p n d T (encInput (mkInput p T X)).length
  have hCfg : finiteInputParameters B.constants (mkInput p T X) = c := by
    unfold finiteInputParameters c
    rw [inputParameters_mkInput, inputRecords_mkInput]
    rfl
  let Xs : Output := List.ofFn fun i => List.ofFn (X i)
  change finiteProjectionColumns B.sample B.count B.solve
    (finiteInputParameters B.constants (mkInput p T X)) d Xs tape = some columns at h
  rw [hCfg] at h
  unfold finiteProjectionColumns at h
  rw [dite_eq_left (show c.score.dimension = c.signsSide ^ 2 by rfl)] at h
  obtain ⟨U, hU, rfl⟩ := Option.map_eq_some_iff.mp h
  change ∃ W : Matrix (Fin d) (Fin (min (finiteSketchRank (inputParameters (mkInput p T X))) d)) ℚ,
    projectionColumns U = projectionColumns W ∧
    recoveryConfiguredFrameCap (inputParameters (mkInput p T X))
      (inputRecords (mkInput p T X)).length d B.frameConstant B.frameExponent W
  rw [inputParameters_mkInput, inputRecords_mkInput]
  exact ⟨U, rfl, hB.frameSize p n d T X hv hShape tape U hU⟩

/-- Assemble the exact program. The tail's decoder is called only on an
actual first-stage frame and the exact post-projection tape. -/
theorem program_polyTime_of_stages (hB : B.Guarantees)
    (hd : ComputableInPolyTime (d (B := B) (K := K) (a := a) (b := b)) (enc B K a b) encUnary)
    (hBudget : ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => projectionDrawBudget x.cfg x.d)
      (enc B K a b) encNat)
    (hProj : ComputableInPolyTime (fun p : PaddedPreciseInput B K a b × List Bool =>
      finiteProjectionColumns B.sample B.count B.solve p.1.cfg p.1.d p.1.records p.2)
      (encPair (enc B K a b) encBits) (encOption encOutput))
    (hTail : ComputableInPolyTime (fun z : PreciseTailDomain B K a b => runTail z.val)
      encTailDomain encOutput) :
    ComputableInPolyTime
      (fun x : PaddedPreciseInput B K a b => B.program.run (encInput x.word) x.tape)
      (enc B K a b) encOutput := by
  let A := PaddedPreciseInput B K a b
  let e := enc B K a b
  let used (x : A) := projectionDrawBudget x.cfg x.d
  have hw : ComputableInPolyTime used e encUnary :=
    ComputableInPolyTime.binary_to_unary_bounded hBudget
      (ComputableInPolyTime.length_bits.comp tape_polyTime) (fun x => by
        change used x ≤ x.val.2.2.length
        rw [x.property.2.1]
        change used x ≤ finiteStageBudget x.cfg x.n x.d x.blocks x.parameters.β
        unfold finiteStageBudget used
        omega)
  have hTake := ComputableInPolyTime.bitsTakeWithInput tape_polyTime hw
  have hDrop := ComputableInPolyTime.bitsDropWithInput tape_polyTime hw
  have hProject := hProj.comp (ComputableInPolyTime.id'.prod hTake)
  have hzero : ComputableInPolyTime (fun x : A => [zeroPoint x.d]) e encOutput :=
    ComputableInPolyTime.cons'
      (ComputableInPolyTime.replicate hd (ComputableInPolyTime.const (encOut := encRat) 0))
      (ComputableInPolyTime.const [])
  obtain ⟨g, hg, hgEq⟩ := exists_polyTime_word_extension [] hTail decodeOutput_polyTime decodeOutput_encOutput
  have hArg : ComputableInPolyTime
      (fun p : A × Output => encTailArgs (B := B) (K := K) (a := a) (b := b)
        (p, p.1.tape.drop (used p.1))) (encPair e encOutput) encBits :=
    (ComputableInPolyTime.of_eq (f := encTailArgs (B := B) (K := K) (a := a) (b := b))
      (encIn := encTailArgs) (encOut := encBits) fun _ => rfl).comp
      (ComputableInPolyTime.id'.prod (hDrop.comp (ComputableInPolyTime.fst e encOutput)))
  have hApply : ComputableInPolyTime
      (fun p : A × Output => g (encTailArgs (p, p.1.tape.drop (used p.1))))
      (encPair e encOutput) encOutput := hg.comp hArg
  refine (hProject.optionElimWithInput
    (body := fun x cols => g (encTailArgs ((x,cols), x.tape.drop (used x)))) hzero hApply).of_enc_eq fun x => ?_
  apply congrArg encOutput
  rw [PreciseBackend.program, finitePreciseProgram_run_encInput, finiteStages_eq_columns]
  change ((finiteProjectionColumns B.sample B.count B.solve x.cfg x.d x.records
      (x.tape.take (used x))).elim [zeroPoint x.d] (fun columns => runTail ((x, columns), x.tape.drop (used x)))) =
    ((finiteProjectionColumns B.sample B.count B.solve x.cfg x.d x.records
      (x.tape.take (used x))).elim [zeroPoint x.d]
      (fun columns => g (encTailArgs ((x,columns), x.tape.drop (used x)))))
  generalize h : finiteProjectionColumns B.sample B.count B.solve x.cfg x.d x.records
    (x.tape.take (used x)) = result
  cases result with
  | none => rfl
  | some cols =>
    exact (hgEq ⟨((x,cols), x.tape.drop (used x)), x.tailAdmitted_of_projection hB _ cols h⟩).symm

end ListDecoding.PaddedPreciseInput
