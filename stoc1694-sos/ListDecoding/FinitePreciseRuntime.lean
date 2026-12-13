module

public import ListDecoding.FiniteParameters
public import ListDecoding.FiniteStagesRuntime
public import ListDecoding.PaddedMainRuntime

/-!
# Composition with the precise program entry point

On encoded inputs the original precise program uses exactly the finite stages. A
compiled typed implementation can also expose the original canonical-word check
to a caller such as the padded main wrapper.
-/

@[expose] public section

open Turing.MultiTapeTM

set_option maxHeartbeats 1000000

namespace ListDecoding

@[simp] theorem finitePreciseProgram_run_encInput {ks kc : ℕ} {S C : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    (solve : SoS.Solver.Input → SoS.Solver.Output)
    (choose : Cited.DensestBallInput × List Bool → List ℚ)
    (densestCoins : Cited.DensestBallInput → ℕ) (constants : FiniteConstants)
    (x : Input) (tape : List Bool) :
    (finitePreciseProgram sample count solve choose densestCoins constants).run (encInput x) tape =
      finiteStages sample count solve choose densestCoins (finiteInputParameters constants x)
        x.1 (preciseInputBlockCount x) (inputParameters x).β (inputRecords x) tape := by
  simp [finitePreciseProgram]

/-- Compose the precise program on canonical words. The input family may be restricted by
validity or size bounds and carries its own encoding. -/
theorem finitePreciseProgram_run_polyTime {ks kc : ℕ} {S C A : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    (solve : SoS.Solver.Input → SoS.Solver.Output)
    (choose : Cited.DensestBallInput × List Bool → List ℚ)
    (densestCoins : Cited.DensestBallInput → ℕ) (constants : FiniteConstants)
    {encA : A ↪ List Bool} {x : A → Input} {tape : A → List Bool}
    (hd : ComputableInPolyTime (fun a => (x a).1) encA encUnary)
    (htape : ComputableInPolyTime tape encA encBits)
    (hbudget : ComputableInPolyTime (fun a =>
      projectionDrawBudget (finiteInputParameters constants (x a)) (x a).1) encA encNat)
    (hproject : ComputableInPolyTime (fun p : A × List Bool =>
      finiteProjectionColumns sample count solve (finiteInputParameters constants (x p.1))
        (x p.1).1 (inputRecords (x p.1)) p.2)
      (encPair encA encBits) (encOption encOutput))
    (hfinish : ComputableInPolyTime (fun p : (A × Output) × List Bool =>
      finiteAfterProjectionColumns solve choose densestCoins (finiteInputParameters constants (x p.1.1))
        (x p.1.1).1 (preciseInputBlockCount (x p.1.1)) (inputParameters (x p.1.1)).β
        (inputRecords (x p.1.1)) p.1.2 p.2)
      (encPair (encPair encA encOutput) encBits) encOutput) :
    ComputableInPolyTime (fun a =>
      (finitePreciseProgram sample count solve choose densestCoins constants).run
        (encInput (x a)) (tape a)) encA encOutput := by
  simp only [finitePreciseProgram_run_encInput]
  exact finiteStages_polyTime sample count solve choose densestCoins hd htape hbudget hproject hfinish

/-- Read a canonical word before a padded typed implementation. The original program supplies
the public coin schedule. -/
def decodePaddedProgram (typed : ℕ → Input → List Bool → Output) (base : Program)
    (pad : ℕ) : Program where
  run word tape := (decodeInput word).elim [] fun x => typed pad x tape
  coinCount := base.coinCount

/-- A typed implementation that agrees on an input also agrees after reading its canonical word. -/
theorem decodePaddedProgram_run_eq (typed : ℕ → Input → List Bool → Output)
    (base : Program) (pad : ℕ) (x : Input) (coins : List Bool)
    (h : typed pad x coins = base.run (encInput x) coins) :
    (decodePaddedProgram typed base pad).run (encInput x) coins =
      base.run (encInput x) coins := by
  simpa only [decodePaddedProgram, decodeInput_encInput, Option.elim_some] using h

/-- Input decoding and the main padded entry point compose with the compiled typed routine. -/
theorem decodePaddedProgram_run_polyTime (typed : ℕ → Input → List Bool → Output)
    (base : Program)
    (h : ComputableInPolyTime (fun p : ℕ × (Input × List Bool) => typed p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encInput encBits)) encOutput) :
    ComputableInPolyTime (fun p : ℕ × (List Bool × List Bool) =>
      (decodePaddedProgram typed base p.1).run p.2.1 p.2.2) encPaddedMainRun encOutput := by
  have hin : ComputableInPolyTime (fun p : ℕ × (List Bool × List Bool) => decodeInput p.2.1)
      encPaddedMainRun (encOption encInput) :=
    decodeInput_polyTime.comp (g := fun p : ℕ × (List Bool × List Bool) => p.2.1)
      (by unfold encPaddedMainRun; fun_prop)
  have htyped : ComputableInPolyTime
      (fun p : (ℕ × (List Bool × List Bool)) × Input => typed p.1.1 p.2 p.1.2.2)
      (encPair encPaddedMainRun encInput) encOutput :=
    h.comp (g := fun p : (ℕ × (List Bool × List Bool)) × Input => (p.1.1, p.2, p.1.2.2))
      (by unfold encPaddedMainRun; fun_prop)
  exact hin.optionElimWithInput (ComputableInPolyTime.const []) htyped

end ListDecoding
