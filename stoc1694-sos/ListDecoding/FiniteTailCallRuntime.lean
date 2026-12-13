module

public import ListDecoding.FiniteTailRuntime
public import ListDecoding.AggregationCallRuntime

/-! Native aggregation with the approved DensestBall machine. -/

@[expose] public section

namespace ListDecoding

open Turing.MultiTapeTM

/-- Compile the complete finite tail with the native DensestBall and block machines. -/
theorem finiteAfterProjectionColumns_polyTime {A : Type} {encA : A ↪ List Bool}
    {solve : SoS.Solver.Input → SoS.Solver.Output}
    {choose : Cited.DensestBallInput × List Bool → List ℚ} {K D Kcoin Dcoin : ℕ}
    (hchoose : ComputableInTimeAndSpace
      (fun p : Cited.DensestBallCoinInput (Cited.densestBallBudget Kcoin Dcoin) => choose p.val)
      (encDensestCoinInput (Cited.densestBallBudget Kcoin Dcoin)) (encList encRat)
      (fun p => Cited.densestBallBudget K D p.val.1)
      (fun p => Cited.densestBallBudget K D p.val.1))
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
    (hValid : ∀ a, FiniteTailValid (c a))
    (hShape : ∀ a, (c a).aggregation.dimension = min (c a).rank (d a))
    (hCanonical : ∀ a, FiniteTailColumns (c a) (d a) (columns a))
    (hBudget : ∀ a, finiteTailBudget (c a) (X a).length (T a) (beta a) ≤ (tape a).length)
    (hPadding : ∀ a, FiniteTailPadding solve (Cited.densestBallBudget Kcoin Dcoin) (c a)
      (projectionOfColumns (d a) (min (c a).rank (d a)) (columns a)) (X a).length (T a) (beta a) (X a)) :
    ComputableInPolyTime (fun a => finiteAfterProjectionColumns solve choose
      (Cited.densestBallBudget Kcoin Dcoin) (c a) (d a) (T a)
      (beta a) (X a) (columns a) (tape a)) encA encOutput := by
  obtain ⟨call, hCall, hEq⟩ := exists_aggregationCallExtension hchoose fields.dimension
    fields.slots fields.radius fields.bound fields.epsilon fields.beta fields.densestBetaInv
  exact finiteAfterProjectionColumns_polyTime_of_call fields hd hT hBeta hData hColumns hTape
    hBlock hCall hEq hValid hShape hCanonical hBudget hPadding

end ListDecoding
