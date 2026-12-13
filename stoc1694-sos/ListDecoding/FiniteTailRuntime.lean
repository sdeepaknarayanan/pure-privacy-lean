module

public import ListDecoding.TailComposeRuntime
public import ListDecoding.FiniteTailFieldsRuntime

/-! Compile the post-projection routine on its actual frame and tail-tape domain. -/

@[expose] public section

namespace ListDecoding

open Turing.MultiTapeTM
open scoped Matrix

set_option maxHeartbeats 2500000

/-- The tail uses a native block decoder and a native call that is exact on the
DensestBall promise. Every reached request satisfies that promise. -/
theorem finiteAfterProjectionColumns_polyTime_of_call {A : Type} {encA : A ↪ List Bool}
    {solve : SoS.Solver.Input → SoS.Solver.Output}
    {choose : Cited.DensestBallInput × List Bool → List ℚ} {coins : Cited.DensestBallInput → ℕ}
    {c : A → FiniteStageParameters} {d T : A → ℕ} {beta : A → ℚ}
    {X columns : A → Output} {tape : A → List Bool}
    (fields : FiniteTailRuntimeFields encA c)
    (hd : ComputableInPolyTime d encA encUnary)
    (hT : ComputableInPolyTime T encA encUnary)
    (hBeta : ComputableInPolyTime beta encA encRat)
    (hData : ComputableInPolyTime X encA encOutput)
    (hColumns : ComputableInPolyTime columns encA encOutput)
    (hTape : ComputableInPolyTime tape encA encBits)
    (hBlock : ComputableInPolyTime
      (fun p : (A × List Bool) × (ℕ × Output) => finiteBlockDecoder solve (c p.1.1) p.1.2 p.2.1 p.2.2)
      (encPair (encPair encA encBits) (encPair encUnary encOutput)) encOutput)
    {call : (A × Output) × List Bool → List ℚ}
    (hCall : ComputableInPolyTime call (encPair (encPair encA encOutput) encBits) (encList encRat))
    (hCall_eq : ∀ a Z r, ((c a).aggregation.densestInput Z).Valid →
      coins ((c a).aggregation.densestInput Z) ≤ r.length →
      call ((a, Z), r) = (c a).aggregation.call choose coins Z r)
    (hValid : ∀ a, FiniteTailValid (c a))
    (hShape : ∀ a, (c a).aggregation.dimension = min (c a).rank (d a))
    (hCanonical : ∀ a, FiniteTailColumns (c a) (d a) (columns a))
    (hBudget : ∀ a, finiteTailBudget (c a) (X a).length (T a) (beta a) ≤ (tape a).length)
    (hPadding : ∀ a, FiniteTailPadding solve coins (c a)
      (projectionOfColumns (d a) (min (c a).rank (d a)) (columns a)) (X a).length (T a) (beta a) (X a)) :
    ComputableInPolyTime (fun a => finiteAfterProjectionColumns solve choose coins (c a) (d a) (T a)
      (beta a) (X a) (columns a) (tape a)) encA encOutput := by
  let n (a : A) := (X a).length
  let width (a : A) := partitionKeyWidth (n a) (beta a)
  let pEnd (a : A) := n a * width a
  let bLen (a : A) := T a * blockDrawBudget (c a)
  let pTape (a : A) := (tape a).take (pEnd a)
  let last (a : A) := (tape a).drop (pEnd a)
  let bTape (a : A) := (last a).take (bLen a)
  let agg (a : A) := (c a).aggregation
  let aTape (a : A) := (last a).drop (bLen a)
  let aTapes (a : A) := coinBlocks (c a).aggregationWidth (agg a).rounds (aTape a)
  let slices (a : A) := partitionSlices (T a) (n a / T a) (randomKeyOrder (n a) (width a) (pTape a))
  let U (a : A) := projectionOfColumns (d a) (min (c a).rank (d a)) (columns a)
  let read (a : A) (i : ℕ) := List.ofFn (clipPoint (c a).Rbar ((U a)ᵀ *ᵥ listPoint (d a) ((X a).getD i [])))
  let Y (a : A) := decodeSlices (finiteBlockDecoder solve (c a) (bTape a)) (read a) 0 (slices a)
  have hn : ComputableInPolyTime n encA encUnary := (ComputableInPolyTime.length_list (encList encRat)).comp hData
  have hPair : ComputableInPolyTime (fun a => (n a, beta a)) encA (encPair encNat encRat) :=
    (ComputableInPolyTime.unary_to_binary.comp hn).prod hBeta
  have hW := partitionKeyWidth_polyTime.comp hPair
  have hw : ComputableInPolyTime width encA encUnary := hW.of_enc_eq fun _ => rfl
  have hPEnd : ComputableInPolyTime pEnd encA encUnary := ComputableInPolyTime.unary_mul' hn hw
  have hBLen : ComputableInPolyTime bLen encA encUnary := ComputableInPolyTime.unary_mul' hT
    (ComputableInPolyTime.unary_mul' fields.slots fields.candidateWidth)
  have hpTape : ComputableInPolyTime pTape encA encBits := ComputableInPolyTime.bitsTakeWithInput hTape hPEnd
  have hLast : ComputableInPolyTime last encA encBits := ComputableInPolyTime.bitsDropWithInput hTape hPEnd
  have hbTape : ComputableInPolyTime bTape encA encBits := ComputableInPolyTime.bitsTakeWithInput hLast hBLen
  have haTape : ComputableInPolyTime aTape encA encBits := ComputableInPolyTime.bitsDropWithInput hLast hBLen
  have hRounds : ComputableInPolyTime (fun a => (agg a).rounds) encA encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) fields.slots
  have haTapes : ComputableInPolyTime aTapes encA (encList encBits) :=
    coinBlocks_polyTime fields.aggregationWidth hRounds haTape
  have hOrder : ComputableInPolyTime (fun a => randomKeyOrder (n a) (width a) (pTape a))
      encA (encList encUnary) := randomKeyOrder_polyTime.comp (hn.prod (hw.prod hpTape))
  have hSlices : ComputableInPolyTime slices encA (encList (encList encUnary)) :=
    (partitionSlices_polyTime encUnary).comp
      (hT.prod ((ComputableInPolyTime.unary_div' hn hT).prod hOrder))
  have hRead : ComputableInPolyTime (fun p : A × ℕ => read p.1 p.2)
      (encPair encA encUnary) (encList encRat) := by
    let fst := ComputableInPolyTime.fst encA encUnary
    let snd := ComputableInPolyTime.snd encA encUnary
    have hRow := ComputableInPolyTime.listGetDWithInput (hData.comp fst) snd []
    have hCompute := projectedRecord_polyTime.comp
      ((hd.comp fst).prod ((fields.radiusBar.comp fst).prod ((hColumns.comp fst).prod hRow)))
    refine hCompute.of_enc_eq fun a => congrArg (encList encRat) ?_
    change read a.1 a.2 = projectedRecord (d a.1) (c a.1).Rbar (columns a.1) ((X a.1).getD a.2 [])
    rw [← hCanonical a.1]
    exact (projectedRecord_eq (U a.1) (c a.1).Rbar ((X a.1).getD a.2 [])).symm
  have hBlockAt : ComputableInPolyTime
      (fun p : (A × ℕ) × Output => finiteBlockDecoder solve (c p.1.1) (bTape p.1.1) p.1.2 p.2)
      (encPair (encPair encA encUnary) encOutput) encOutput := by
    let head := ComputableInPolyTime.fst (encPair encA encUnary) encOutput
    let idx := (ComputableInPolyTime.snd encA encUnary).comp head
    let param := (ComputableInPolyTime.fst encA encUnary).comp head
    let body := ComputableInPolyTime.snd (encPair encA encUnary) encOutput
    exact hBlock.comp ((param.prod (hbTape.comp param)).prod (idx.prod body))
  have hY : ComputableInPolyTime Y encA encOutput :=
    decodeSlices_polyTime hBlockAt hRead (ComputableInPolyTime.const 0) hSlices
  have hPromise (a : A) (hr : ¬ (agg a).bound ≤ (agg a).radius) (Z : Output)
      (hZ : Z.Sublist (Y a)) (r : List Bool) (hMem : r ∈ (aTapes a).take (agg a).rounds) :
      call ((a, Z), r) = (agg a).call choose coins Z r := by
    have hp := hValid a
    have hValidZ : ((agg a).densestInput Z).Valid :=
      finiteCandidates_valid solve (c a) (bTape a) (read a) (slices a)
        hp.decoderDimension hp.positiveDimension hp.positiveSlots hp.positiveRadius (lt_of_not_ge hr)
        hp.positiveEpsilon hp.epsilon_le_one hp.positiveBeta hp.beta_le_one hp.positiveAccuracy
        (fun _ hy => hZ.subset hy)
    have hEnough : (agg a).rounds * (c a).aggregationWidth ≤ (aTape a).length := by
      have h := hBudget a
      change pEnd a + bLen a + (agg a).rounds * (c a).aggregationWidth ≤ (tape a).length at h
      simp only [aTape, last, List.length_drop]
      omega
    have hrLen := coinBlocks_mem_length_of_budget hEnough (List.mem_of_mem_take hMem)
    have hPad := hPadding a (bTape a) (pTape a) Z hZ
    apply hCall_eq a Z r hValidZ
    rw [hrLen]
    exact hPad
  have hCenters : ComputableInPolyTime (fun a => (agg a).aggregate choose coins (Y a) (aTapes a))
      encA encOutput :=
    aggregate_polyTime_of_call hY haTapes fields.radius fields.bound fields.dimension hRounds hCall hPromise
  let fst := ComputableInPolyTime.fst encA (encList encRat)
  let snd := ComputableInPolyTime.snd encA (encList encRat)
  have hLift : ComputableInPolyTime (fun p : A × List ℚ =>
      liftColumnsRow (d p.1) (agg p.1).dimension (columns p.1) p.2)
      (encPair encA (encList encRat)) (encList encRat) :=
    liftColumnsRow_polyTime (hd.comp fst) (fields.dimension.comp fst) (hColumns.comp fst) snd
  have hLifted := ComputableInPolyTime.mapWithInput
    (f := fun a y => liftColumnsRow (d a) (agg a).dimension (columns a) y) hCenters hLift
  refine hLifted.of_enc_eq fun a => congrArg encOutput ?_
  change finiteAfterProjectionColumns solve choose coins (c a) (d a) (T a) (beta a) (X a) (columns a) (tape a) =
    ((agg a).aggregate choose coins (Y a) (aTapes a)).map (liftColumnsRow (d a) (agg a).dimension (columns a))
  change ((agg a).aggregate choose coins (Y a) (aTapes a)).map (liftStageCenter (U a)) = _
  apply List.map_congr_left
  intro center _
  rw [show (agg a).dimension = min (c a).rank (d a) from hShape a]
  exact (liftColumnsRow_eq (columns a) center).symm

end ListDecoding
