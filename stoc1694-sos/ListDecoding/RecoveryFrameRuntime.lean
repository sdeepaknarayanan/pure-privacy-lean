module

public import ListDecoding.SpectralIterationRuntime
public import ListDecoding.PublicFrameBound
public import ListDecoding.RecoveryPacketRuntime

/-! The complete native recovery and rational spectral readout. -/

@[expose] public section

namespace ListDecoding

open Matrix Turing.MultiTapeTM Recovery SpectralDecode NumericalDecode

set_option maxHeartbeats 1600000

abbrev RecoveryFrameInput := RecoveryListInput × ℕ
abbrev encRecoveryFrameInput : RecoveryFrameInput ↪ List Bool :=
  encPair encRecoveryListInput encUnary

/-- The native list implementation of the exact solver and spectral readout. -/
def runRecoveryFrameL (solve : SoS.Solver.Input → SoS.Solver.Output) (x : RecoveryFrameInput) :
    Option Output :=
  (runRecoveryMatrixL solve x.1).map fun A =>
    spectralColumnsRows x.1.1 A (x.1.2.2.2.2.2 / (x.1.1 : ℚ)) x.2

theorem runRecoveryFrameL_eq {d k : ℕ} (solve : SoS.Solver.Input → SoS.Solver.Output)
    (Z : Fin k → Matrix (Fin d) (Fin d) ℚ) (v : Fin k → ℚ) (B η : ℚ) (r : ℕ) :
    runRecoveryFrameL solve (packRecoveryInput Z v B (3 * η / 2) (η / 16), r) =
      (approximateColumnsWith solve Z v η B r).map projectionColumns := by
  unfold runRecoveryFrameL approximateColumnsWith
  rw [runRecoveryMatrixL_eq]
  cases h : runRecoveryWith solve Z v (3 * η / 2) B (η / 16) with
  | none => rfl
  | some raw =>
    change some (spectralColumnsRows d (rowsOf (readRecovery d raw)) (η / 16 / (d : ℚ)) r) = _
    rw [spectralColumnsRows_eq]
    rfl

theorem runRecoveryFrameL_finite (solve : SoS.Solver.Input → SoS.Solver.Output)
    (c : FiniteStageParameters) (d : ℕ) (hscore : c.score.dimension = c.signsSide ^ 2)
    (Z : Fin (c.signsSide ^ 2) → Matrix (Fin d) (Fin d) ℚ) (v : QPoint c.score.dimension) :
    runRecoveryFrameL solve (packRecoveryInput Z (fun i => v (Fin.cast hscore.symm i)) c.recoveryBound
      (3 * c.eta / 2) (c.eta / 16), c.rank) =
      (finiteRecoverWithMap solve c d hscore Z v).map projectionColumns :=
  runRecoveryFrameL_eq solve Z _ c.recoveryBound c.eta c.rank

theorem runRecoveryFrameL_polyTime {C : ℕ} (hC : 1 ≤ C)
    {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolve : ComputableInTimeAndSpace solve SoS.Solver.encInput SoS.Solver.encOutput
      (SoS.Solver.timeBound C) (fun x => SoS.Solver.timeBound C x + (SoS.Solver.encInput x).length)) :
    ComputableInPolyTime (runRecoveryFrameL solve) encRecoveryFrameInput (encOption encOutput) := by
  let enc := encPair encRecoveryFrameInput encRows
  let pack (a : RecoveryFrameInput × Rows) : SpectralInput :=
    (a.1.1.1, a.2, a.1.1.2.2.2.2.2 / (a.1.1.1 : ℚ), a.1.2)
  have hp : ComputableInPolyTime pack enc encSpectralInput := by
    have hd : ComputableInPolyTime (fun a : RecoveryFrameInput × Rows => a.1.1.1) enc encUnary := by
      unfold enc encRecoveryFrameInput encRecoveryListInput
      fun_prop
    have hD := ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hd)
    have hδ : ComputableInPolyTime (fun a : RecoveryFrameInput × Rows => a.1.1.2.2.2.2.2) enc encRat := by
      unfold enc encRecoveryFrameInput encRecoveryListInput
      fun_prop
    exact hd.prod ((ComputableInPolyTime.snd _ _).prod ((hδ.rat_div' hD).prod (by
      unfold enc encRecoveryFrameInput
      fun_prop)))
  have hrun := (runRecoveryMatrixL_polyTime hC hsolve).comp
    (ComputableInPolyTime.fst encRecoveryListInput encUnary)
  let body (x : RecoveryFrameInput) (A : Rows) := some (spectralColumnsRows x.1.1 A
    (x.1.2.2.2.2.2 / (x.1.1 : ℚ)) x.2)
  have hb : ComputableInPolyTime (fun p : RecoveryFrameInput × Rows => body p.1 p.2) enc
      (encOption encRows) := by
    change ComputableInPolyTime (some ∘ ((fun a : SpectralInput =>
      spectralColumnsRows a.1 a.2.1 a.2.2.1 a.2.2.2) ∘ pack)) enc (encOption encRows)
    exact (ComputableInPolyTime.optionSome encRows).comp (spectralColumnsRows_polyTime.comp hp)
  have hf : ComputableInPolyTime (fun _ : RecoveryFrameInput => (none : Option Rows))
      encRecoveryFrameInput (encOption encRows) := ComputableInPolyTime.const none
  have h := hrun.optionElimWithInput (body := body) hf hb
  refine h.of_enc_eq fun a => ?_
  unfold runRecoveryFrameL
  dsimp only [Function.comp_apply]
  cases runRecoveryMatrixL solve a.1 <;> rfl

abbrev RecoveryFromTapeInput := RecoveryPacketFields × ℕ
abbrev encRecoveryFromTapeInput : RecoveryFromTapeInput ↪ List Bool :=
  encPair encRecoveryPacketFields encUnary

/-- Recovery directly from the public sketch seed and released rational coordinates. -/
def runRecoveryFromTape (solve : SoS.Solver.Input → SoS.Solver.Output) (x : RecoveryFromTapeInput) :
    Option Output := runRecoveryFrameL solve (recoveryPacket x.1, x.2)

theorem runRecoveryFromTape_eq (solve : SoS.Solver.Input → SoS.Solver.Output)
    (c : FiniteStageParameters) (d : ℕ) (hscore : c.score.dimension = c.signsSide ^ 2)
    (tape : List Bool) (v : QPoint c.score.dimension) :
    runRecoveryFromTape solve
      ((d, c.signsSide, tape, List.ofFn (fun i => v (Fin.cast hscore.symm i)), c.recoveryBound, c.eta), c.rank) =
      (finiteRecoverWithMap solve c d hscore
        (MaxCut.signZ c.signsSide (MaxCut.signsOf (c.signsSide ^ 2) d tape)) v).map projectionColumns := by
  unfold runRecoveryFromTape
  rw [recoveryPacket_eq]
  exact runRecoveryFrameL_finite solve c d hscore _ v

theorem runRecoveryFromTape_polyTime {C : ℕ} (hC : 1 ≤ C)
    {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolve : ComputableInTimeAndSpace solve SoS.Solver.encInput SoS.Solver.encOutput
      (SoS.Solver.timeBound C) (fun x => SoS.Solver.timeBound C x + (SoS.Solver.encInput x).length)) :
    ComputableInPolyTime (runRecoveryFromTape solve) encRecoveryFromTapeInput (encOption encOutput) :=
  (runRecoveryFrameL_polyTime hC hsolve).comp
    ((recoveryPacket_polyTime.comp (ComputableInPolyTime.fst encRecoveryPacketFields encUnary)).prod
      (ComputableInPolyTime.snd encRecoveryPacketFields encUnary))

end ListDecoding
