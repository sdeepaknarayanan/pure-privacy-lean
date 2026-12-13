module

public import ListDecoding.BlockSolver
public import ListDecoding.BlockReplacement
public import ListDecoding.CoinBlocks
public import ListDecoding.MainWrapper
public import ListDecoding.NumericalDecode
public import ListDecoding.ProjectionLift
public import MaxCut.Signs

/-!
# Finite stages of the precise list-decoding program

All stage data and tapes are rational or binary. A failed recovery returns the
public zero list. A successful recovery feeds its column matrix into recordwise
projection, block decoding, aggregation, and the final lift.
-/

@[expose] public section

open scoped Matrix

namespace ListDecoding

structure FiniteStageParameters where
  signsSide : ℕ
  rank : ℕ
  eta : ℚ
  Rbar : ℚ
  recoveryBound : ℚ
  certificate : CertificateProgramParams
  block : BlockSolverParams
  score : ScoreSamplerParameters
  aggregation : AggregationParameters
  threshold : ℚ
  radialAccuracy : ℚ
  offsetWidth : ℕ
  countCalls : ℕ
  countWidth : ℕ
  scoreDrawWidth : ℕ
  sampleWidth : ℕ
  candidateDrawWidth : ℕ
  aggregationWidth : ℕ

/-- Tape offsets after the public partition, with disjoint portions for each block. -/
def blockDrawBudget (c : FiniteStageParameters) : ℕ :=
  c.aggregation.candidatesPerBlock * c.candidateDrawWidth

def projectionDrawBudget (c : FiniteStageParameters) (d : ℕ) : ℕ :=
  c.signsSide ^ 2 * (d * d) + c.score.levels * c.offsetWidth +
    c.countCalls * c.countWidth + c.scoreDrawWidth + c.sampleWidth

def finiteStageBudget (c : FiniteStageParameters) (n d T : ℕ) (beta : ℚ) : ℕ :=
  projectionDrawBudget c d + n * partitionKeyWidth n beta + T * blockDrawBudget c +
    c.aggregation.rounds * c.aggregationWidth

def listPoint (d : ℕ) (x : List ℚ) : QPoint d :=
  fun i => x.getD i.val 0

def clipPoint {d : ℕ} (Rbar : ℚ) (x : QPoint d) : QPoint d :=
  if rationalNormSq x ≤ Rbar ^ 2 then x else 0

def liftStageCenter {d q : ℕ} (U : Matrix (Fin d) (Fin q) ℚ) (c : List ℚ) : List ℚ :=
  List.ofFn (liftRationalCenter U (listPoint q c))

/-- One decoder call reads only its own block, whose records have already been projected. -/
def finiteBlockDecoder (solve : SoS.Solver.Input → SoS.Solver.Output)
    (c : FiniteStageParameters) (blockTape : List Bool) (i : ℕ) (X : Output) : Output :=
  runBlockDecoder solve c.block (fun j k => (X.getD j []).getD k 0)
    c.threshold c.aggregation.bound c.radialAccuracy c.aggregation.candidatesPerBlock
    c.candidateDrawWidth ((blockTape.drop (i * blockDrawBudget c)).take (blockDrawBudget c))

theorem finiteBlockDecoder_length (solve : SoS.Solver.Input → SoS.Solver.Output)
    (c : FiniteStageParameters) (blockTape : List Bool) (i : ℕ) (X : Output) :
    (finiteBlockDecoder solve c blockTape i X).length = c.aggregation.candidatesPerBlock :=
  runBlockDecoder_length _ _ _ _ _ _ _ _ _

/-- The post-projection routine uses only the fresh stage tapes and the supplied column matrix. -/
def finiteAfterProjection {d q : ℕ} (solve : SoS.Solver.Input → SoS.Solver.Output)
    (choose : Cited.DensestBallInput × List Bool → List ℚ)
    (densestCoins : Cited.DensestBallInput → ℕ) (c : FiniteStageParameters)
    (U : Matrix (Fin d) (Fin q) ℚ) (T : ℕ) (beta : ℚ) (X : Output) (tape : List Bool) : Output :=
  let n := X.length
  let width := partitionKeyWidth n beta
  let partitionTape := tape.take (n * width)
  let slices := partitionSlices T (n / T) (randomKeyOrder n width partitionTape)
  let tapes := tape.drop (n * width)
  let read := fun i => List.ofFn (clipPoint c.Rbar (Uᵀ *ᵥ listPoint d (X.getD i [])))
  let candidates := decodeSlices (finiteBlockDecoder solve c (tapes.take (T * blockDrawBudget c)))
    read 0 slices
  let aggregationTapes := coinBlocks c.aggregationWidth c.aggregation.rounds
    (tapes.drop (T * blockDrawBudget c))
  (c.aggregation.aggregate choose densestCoins candidates aggregationTapes).map (liftStageCenter U)

/-- The translated bounded sampler for one fixed public sketching map. -/
def finiteSketchWithMap {ks kc : ℕ} {S C : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    (solve : SoS.Solver.Input → SoS.Solver.Output) (c : FiniteStageParameters) (d : ℕ)
    (X : Output) (tape : List Bool) (hscore : c.score.dimension = c.signsSide ^ 2)
    (Z : Fin (c.signsSide ^ 2) → Fin d → Fin d → ℚ) : QPoint c.score.dimension :=
  let scoreZ : Fin c.score.dimension → ℕ → ℕ → ℚ := fun a i j =>
    if hi : i < d then
      if hj : j < d then Z (Fin.cast hscore a) ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else 0
  let offsetBudget := c.score.levels * c.offsetWidth
  let offsetTape := tape.take offsetBudget
  let countTape := tape.drop offsetBudget
  let drawTape := countTape.drop (c.countCalls * c.countWidth)
  let clipped := fun i j => if hj : j < d then
    (clipPoint c.Rbar (listPoint d (X.getD i []))) ⟨j, hj⟩ else 0
  runCertificateSketch sample count solve c.score c.certificate clipped scoreZ
    c.offsetWidth c.scoreDrawWidth
    (fun i => (offsetTape.drop (i * c.offsetWidth)).take c.offsetWidth)
    (fun i => ((countTape.take (c.countCalls * c.countWidth)).drop (i * c.countWidth)).take c.countWidth)
    drawTape

/-- The approximate recovery and rational frame depend only on the released point and map. -/
def finiteRecoverWithMap (solve : SoS.Solver.Input → SoS.Solver.Output)
    (c : FiniteStageParameters) (d : ℕ) (hscore : c.score.dimension = c.signsSide ^ 2)
    (Z : Fin (c.signsSide ^ 2) → Fin d → Fin d → ℚ) (θ : QPoint c.score.dimension) :
    Option (Matrix (Fin d) (Fin (min c.rank d)) ℚ) :=
  NumericalDecode.approximateColumnsWith solve Z (fun i => θ (Fin.cast hscore.symm i))
    c.eta c.recoveryBound c.rank

/-- The translated bounded sampler and numerical sketch recovery of the projection stage. -/
def finiteProjection {ks kc : ℕ} {S C : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    (solve : SoS.Solver.Input → SoS.Solver.Output) (c : FiniteStageParameters) (d : ℕ)
    (X : Output) (tape : List Bool) (hscore : c.score.dimension = c.signsSide ^ 2) :
    Option (Matrix (Fin d) (Fin (min c.rank d)) ℚ) :=
  let signBudget := c.signsSide ^ 2 * (d * d)
  let Z := MaxCut.signZ c.signsSide (MaxCut.signsOf (c.signsSide ^ 2) d (tape.take signBudget))
  finiteRecoverWithMap solve c d hscore Z
    (finiteSketchWithMap sample count solve c d X (tape.drop signBudget) hscore Z)

/-- Execute the whole precise list-decoding program on already decoded input. -/
def finiteStages {ks kc : ℕ} {S C : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    (solve : SoS.Solver.Input → SoS.Solver.Output)
    (choose : Cited.DensestBallInput × List Bool → List ℚ)
    (densestCoins : Cited.DensestBallInput → ℕ)
    (c : FiniteStageParameters) (d T : ℕ) (beta : ℚ) (X : Output) (tape : List Bool) : Output :=
  if hscore : c.score.dimension = c.signsSide ^ 2 then
    let firstWidth := projectionDrawBudget c d
    match finiteProjection sample count solve c d X (tape.take firstWidth) hscore with
    | none => [zeroPoint d]
    | some U => finiteAfterProjection solve choose densestCoins c U T beta X (tape.drop firstWidth)
  else [zeroPoint d]

theorem finiteAfterProjection_outputSize {d q : ℕ} (solve : SoS.Solver.Input → SoS.Solver.Output)
    (choose : Cited.DensestBallInput × List Bool → List ℚ)
    (densestCoins : Cited.DensestBallInput → ℕ) (c : FiniteStageParameters)
    (U : Matrix (Fin d) (Fin q) ℚ) (T : ℕ) (beta : ℚ) (X : Output) (tape : List Bool)
    (hS : 0 < c.aggregation.candidatesPerBlock) :
    OutputSize d c.aggregation.rounds
      (finiteAfterProjection solve choose densestCoins c U T beta X tape) := by
  unfold finiteAfterProjection
  refine ⟨?_, ?_⟩
  · simpa only [List.length_map] using
      (c.aggregation.aggregate_outputSize choose densestCoins _ _ hS).1
  · intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact List.length_ofFn

theorem finiteStages_outputSize {ks kc : ℕ} {S C : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    (solve : SoS.Solver.Input → SoS.Solver.Output)
    (choose : Cited.DensestBallInput × List Bool → List ℚ)
    (densestCoins : Cited.DensestBallInput → ℕ)
    (c : FiniteStageParameters) (d T : ℕ) (beta : ℚ) (X : Output) (tape : List Bool)
    (hS : 0 < c.aggregation.candidatesPerBlock) :
    OutputSize d c.aggregation.rounds
      (finiteStages sample count solve choose densestCoins c d T beta X tape) := by
  have hz : OutputSize d c.aggregation.rounds [zeroPoint d] := by
    refine ⟨?_, ?_⟩
    · have h : 1 ≤ c.aggregation.rounds := by
        unfold AggregationParameters.rounds
        omega
      exact_mod_cast h
    · simp [zeroPoint]
  unfold finiteStages
  split
  · dsimp only
    split
    · exact hz
    · exact finiteAfterProjection_outputSize _ _ _ _ _ _ _ _ _ hS
  · exact hz

end ListDecoding
