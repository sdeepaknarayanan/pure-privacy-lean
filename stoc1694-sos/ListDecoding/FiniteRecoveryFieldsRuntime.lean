module

public import ListDecoding.RecoveryFrameRuntime
public import ListDecoding.FiniteScoreFieldsRuntime

/-! The exact public fields and finite wire input for native spectral recovery. -/

@[expose] public section

namespace ListDecoding

open Turing.MultiTapeTM SpectralDecode

set_option maxHeartbeats 1200000

private theorem diagonalRowsIndices_min (d : ℕ) (X : Rows) (r : ℕ) :
    diagonalRowsIndices d X (min r d) = diagonalRowsIndices d X r := by
  unfold diagonalRowsIndices
  rw [← List.take_take (i := r) (j := d), List.take_of_length_le (i := d) (by simp)]

theorem runRecoveryFromTape_min (solve : SoS.Solver.Input → SoS.Solver.Output) (p : RecoveryPacketFields)
    (r : ℕ) : runRecoveryFromTape solve (p, min r p.1) = runRecoveryFromTape solve (p, r) := by
  unfold runRecoveryFromTape runRecoveryFrameL
  dsimp only [recoveryPacket]
  congr 1
  funext A
  unfold spectralColumnsRows columnsRows
  cases diagonalizeRows p.1 A (p.2.2.2.2.2 / 16 / (p.1 : ℚ))
  simp only [diagonalRowsIndices_min]

/-- The actual finite recovery only reads these fields. The rank's unary representation
is limited by the ambient dimension, which preserves the column list. -/
def chosenRecoveryTapeInput (c : FiniteConstants) (p : Parameters) (n d T ell : ℕ)
    (signTape : List Bool) (v : List ℚ) : RecoveryFromTapeInput :=
  let f := chooseFiniteParameters c p n d T ell
  ((d, f.signsSide, signTape, v, f.recoveryBound, f.eta), min f.rank d)

theorem chosenRecoveryTapeInput_eq (solve : SoS.Solver.Input → SoS.Solver.Output)
    (c : FiniteConstants) (p : Parameters) (n d T ell : ℕ)
    (signTape : List Bool) (v : QPoint (chooseFiniteParameters c p n d T ell).score.dimension) :
    let f := chooseFiniteParameters c p n d T ell
    runRecoveryFromTape solve (chosenRecoveryTapeInput c p n d T ell signTape (List.ofFn v)) =
      (finiteRecoverWithMap solve f d rfl
        (MaxCut.signZ f.signsSide (MaxCut.signsOf (f.signsSide ^ 2) d signTape)) v).map projectionColumns := by
  intro f
  unfold chosenRecoveryTapeInput
  rw [runRecoveryFromTape_min]
  exact runRecoveryFromTape_eq solve f d rfl signTape v

theorem chosenRecoveryTapeInput_polyTime {A : Type} {encA : A ↪ List Bool}
    {p : A → Parameters} {n d T ell : A → ℕ} {signTape : A → List Bool} {v : A → List ℚ}
    (c : FiniteConstants) (hc : 0 < c.C_RIP) (hc' : 0 < c.c_RIP)
    (hValid : ∀ a, (p a).Valid (n a) (d a) 1)
    (hAdd : ComputableInPolyTime (fun a => decide ((p a).model = .additive)) encA encBool)
    (ht : ComputableInPolyTime (fun a => (p a).t) encA encUnary)
    (hα : ComputableInPolyTime (fun a => (p a).α) encA encRat)
    (hβ : ComputableInPolyTime (fun a => (p a).β) encA encRat)
    (hR : ComputableInPolyTime (fun a => (p a).R) encA encRat)
    (hβInv : ComputableInPolyTime (fun a => ⌈1 / (p a).β⌉₊) encA encUnary)
    (hn : ComputableInPolyTime n encA encUnary) (hd : ComputableInPolyTime d encA encUnary)
    (hTape : ComputableInPolyTime signTape encA encBits) (hQuery : ComputableInPolyTime v encA (encList encRat)) :
    ComputableInPolyTime (fun a => chosenRecoveryTapeInput c (p a) (n a) (d a) (T a) (ell a) (signTape a) (v a))
      encA encRecoveryFromTapeInput := by
  have hS := finiteSketchSide_polyTime c hc hc' hValid hAdd ht hα hβ hβInv hn hd
  have hη := finiteSketchTolerance_polyTime hAdd ht hα hR
  have hB : ComputableInPolyTime (fun a => 4 * (p a).R ^ 2) encA encRat :=
    (ComputableInPolyTime.const 4).rat_mul' (hR.rat_pow' (ComputableInPolyTime.const 2))
  have hr : ComputableInPolyTime (fun a => min (finiteSketchRank (p a)) (d a)) encA encUnary :=
    (ComputableInPolyTime.binary_min_unary' hd (finiteSketchRank_binary_polyTime hAdd ht hα)).of_enc_eq
      (fun _ => congrArg encUnary (Nat.min_comm _ _))
  exact (hd.prod (hS.prod (hTape.prod (hQuery.prod (hB.prod hη))))).prod hr

end ListDecoding
