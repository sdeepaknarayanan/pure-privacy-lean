module

public import ListDecoding.RecoveryCodecRuntime
public import ListDecoding.FiniteScoreResources

/-! The first-stage recovery packet constructed from the public sketch tape. -/

@[expose] public section

namespace ListDecoding

open Matrix Turing.MultiTapeTM MaxCut.TM Recovery

set_option maxHeartbeats 1600000

/-- The dense matrix list for the sign sketch, in the paper's coordinate order. -/
def recoverySignRows (d side : ℕ) (tape : List Bool) : List (List (List ℚ)) :=
  (List.range (side ^ 2)).map fun l =>
    (List.range d).map fun i => (List.range d).map fun j =>
      (if tape.getD (j + d * i + (d * d) * l) false then 1 else -1) / (side : ℚ)

theorem recoverySignRows_eq (d side : ℕ) (tape : List Bool) :
    recoverySignRows d side tape =
      List.ofFn fun l : Fin (side ^ 2) => List.ofFn fun i : Fin d =>
        List.ofFn (MaxCut.signZ side (MaxCut.signsOf (side ^ 2) d tape) l i) := by
  unfold recoverySignRows
  rw [← ofFn_val]
  congr 1
  funext l
  rw [← ofFn_val]
  congr 1
  funext i
  rw [← ofFn_val]
  congr 1

abbrev SignRowsInput := ℕ × (ℕ × List Bool)
abbrev encSignRowsInput : SignRowsInput ↪ List Bool := encPair encUnary (encPair encUnary encBits)

theorem recoverySignRows_polyTime :
    ComputableInPolyTime (fun a : SignRowsInput => recoverySignRows a.1 a.2.1 a.2.2)
      encSignRowsInput (encList (encList (encList encRat))) := by
  unfold recoverySignRows encSignRowsInput
  apply ComputableInPolyTime.mapWithInput (encA := encUnary) (by fun_prop)
  apply ComputableInPolyTime.mapWithInput (encA := encUnary) (by fun_prop)
  apply ComputableInPolyTime.mapWithInput (encA := encUnary) (by fun_prop)
  have hn : ComputableInPolyTime (fun a : ((SignRowsInput × ℕ) × ℕ) × ℕ => a.1.1.1.2.1)
      (encPair (encPair (encPair encSignRowsInput encUnary) encUnary) encUnary) encUnary := by
    unfold encSignRowsInput
    fun_prop
  have hD := ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hn)
  apply ComputableInPolyTime.rat_div' ?_ hD
  have hbit : ComputableInPolyTime (fun a : ((SignRowsInput × ℕ) × ℕ) × ℕ =>
      a.1.1.1.2.2.getD (a.2 + a.1.1.1.1 * a.1.2 + (a.1.1.1.1 * a.1.1.1.1) * a.1.1.2) false)
      (encPair (encPair (encPair encSignRowsInput encUnary) encUnary) encUnary) encBool := by
    apply ComputableInPolyTime.bitsGetDWithInput (by unfold encSignRowsInput; fun_prop) ?_ false
    unfold encSignRowsInput
    fun_prop
  exact hbit.ite (ComputableInPolyTime.const 1) (ComputableInPolyTime.const (-1))

/-- Ambient dimension, sketch side and signs, the sampled point, and the two recovery scales. -/
abbrev RecoveryPacketFields := ℕ × (ℕ × (List Bool × (List ℚ × (ℚ × ℚ))))
abbrev encRecoveryPacketFields : RecoveryPacketFields ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encBits (encPair (encList encRat) (encPair encRat encRat))))

def recoveryPacket (a : RecoveryPacketFields) : RecoveryListInput :=
  let (d, side, tape, v, B, η) := a
  (d, recoverySignRows d side tape, v, B, 3 * η / 2, η / 16)

theorem recoveryPacket_eq {d side : ℕ} (tape : List Bool) (v : QPoint (side ^ 2)) (B η : ℚ) :
    recoveryPacket (d, side, tape, List.ofFn v, B, η) =
      packRecoveryInput (MaxCut.signZ side (MaxCut.signsOf (side ^ 2) d tape)) v B (3 * η / 2) (η / 16) := by
  simp only [recoveryPacket, recoverySignRows_eq, packRecoveryInput]

theorem recoveryPacket_polyTime :
    ComputableInPolyTime recoveryPacket encRecoveryPacketFields encRecoveryListInput := by
  have hpack : ComputableInPolyTime (fun x : RecoveryPacketFields => (x.1, x.2.1, x.2.2.1))
      encRecoveryPacketFields encSignRowsInput := by
    unfold encRecoveryPacketFields encSignRowsInput
    fun_prop
  have hs := recoverySignRows_polyTime.comp hpack
  unfold recoveryPacket encRecoveryListInput encRecoveryPacketFields
  refine ComputableInPolyTime.prod (by fun_prop) (ComputableInPolyTime.prod hs ?_)
  polytime

end ListDecoding
