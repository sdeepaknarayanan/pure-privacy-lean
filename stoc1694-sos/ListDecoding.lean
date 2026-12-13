module

public import ListDecoding.Statement
public import ListDecoding.Cited
public import ListDecoding.Aggregation
public import ListDecoding.ScoreMixture
public import ListDecoding.Rounding
public import ListDecoding.Gaussian
public import ListDecoding.Covariance
public import ListDecoding.SamplingTransfer
public import ListDecoding.Categorical
public import ListDecoding.Partition
public import ListDecoding.OracleReplay
public import ListDecoding.SpectralDecode
public import ListDecoding.SolverLift
public import ListDecoding.SubgaussianTransfer
public import ListDecoding.LatticeVolume
public import ListDecoding.ScoreSearch
public import ListDecoding.CovarianceCorollary
public import ListDecoding.LevelMixture
public import ListDecoding.LevelOracle
public import ListDecoding.OffsetShell
public import ListDecoding.PartitionLaw
public import ListDecoding.CertificateSubstitution
public import ListDecoding.MainPreprocessing
public import ListDecoding.MixtureWeights
public import ListDecoding.Recovery
public import ListDecoding.AffineTest
public import ListDecoding.LocalizingMatrix
public import ListDecoding.OracleClock
public import ListDecoding.RadialProjection
public import ListDecoding.SelectionCertificate
public import ListDecoding.StableRecovery
public import ListDecoding.AggregationUtility
public import ListDecoding.InputCodec
public import ListDecoding.LocalizingProgram
public import ListDecoding.MainLaw
public import ListDecoding.NumericalDecode
public import ListDecoding.BlockDecoderUtility
public import ListDecoding.BlockReadout
public import ListDecoding.BlockReplacement
public import ListDecoding.CertificateOverlap
public import ListDecoding.MainWrapper
public import ListDecoding.ProjectionLift
public import ListDecoding.ScoreSampler
public import ListDecoding.SubsampleCertificates
public import ListDecoding.CertificateProgram
public import ListDecoding.CoinBlocks
public import ListDecoding.ScoreOptimizers
public import ListDecoding.BlockSolver
public import ListDecoding.PSDRepair
public import ListDecoding.DecoderOverlap
public import ListDecoding.DecoderJensen
public import ListDecoding.SubsampleConcentration
public import ListDecoding.SubsampleSelection
public import ListDecoding.FiniteStages
public import ListDecoding.RepairedSpectral
public import ListDecoding.DecoderMomentTransfer
public import ListDecoding.DecoderMomentAverage
public import ListDecoding.SubsampleE2
public import ListDecoding.CertificateScore
public import ListDecoding.FiniteParameters
public import ListDecoding.FinitePrivacy
public import ListDecoding.CertificateUtility
public import ListDecoding.DecoderTriangle
public import ListDecoding.SubsampleE3
public import ListDecoding.FiniteProgramLaw
public import ListDecoding.AggregationBudget
public import ListDecoding.CertificateMomentFacts
public import ListDecoding.DecoderRawMoment
public import ListDecoding.InputCodecRuntime
public import ListDecoding.AffineFeasibility
public import ListDecoding.CertificateHolder
public import ListDecoding.PartitionRuntime
public import ListDecoding.SchurArrow
public import ListDecoding.ScoreSchedule
public import ListDecoding.ScoreGeometry
public import ListDecoding.PublicRoots
public import ListDecoding.ProjectionRuntime
public import ListDecoding.OracleReplayRuntime
public import ListDecoding.CertificateBias
public import ListDecoding.CertificateBiasMoment
public import ListDecoding.DecoderNormPower
public import ListDecoding.FarPoints
public import ListDecoding.ProjectedMoments
public import ListDecoding.PublicDyadic
public import ListDecoding.LocalCertificateSolver
public import ListDecoding.CertificateTestSound
public import ListDecoding.DecoderTape
public import ListDecoding.OracleCodecRuntime
public import ListDecoding.AffineSolverRuntime
public import ListDecoding.AffineBlocksRuntime
public import ListDecoding.DecoderBlockMoment
public import ListDecoding.CertificateTraceBudget
public import ListDecoding.MainGateRuntime
public import ListDecoding.MainWrapperRuntime
public import ListDecoding.CertificateVariables
public import ListDecoding.CertificateAuxiliary
public import ListDecoding.RawAuxSelection
public import ListDecoding.CertificateRelabel
public import ListDecoding.RawScoreSystem
public import ListDecoding.ModelScale
public import ListDecoding.CategoricalDistance
public import ListDecoding.ScoreThreshold
public import ListDecoding.LevelSampling
public import ListDecoding.GridSize
public import ListDecoding.GridCountBudget
public import ListDecoding.OracleRequestsRuntime
public import ListDecoding.FiniteStagesRuntime
public import ListDecoding.FinitePreciseRuntime
public import ListDecoding.OracleClockRuntime
public import ListDecoding.PaddedMainRuntime
public import ListDecoding.DensestBallRuntime
public import ListDecoding.DensestBallCodecRuntime
public import ListDecoding.DecoderBallNorm
public import ListDecoding.DecoderBiasBounds
public import ListDecoding.CertificateRawMoment
public import ListDecoding.CertificateRawTrace
public import ListDecoding.CertificateDecoder
public import ListDecoding.CertificateMomentMatrices
public import ListDecoding.CertificateCovarianceRows
public import ListDecoding.CertificateLocalRows
public import ListDecoding.CertificateWeightVariance
public import ListDecoding.CertificateRawDecoder
public import ListDecoding.CertificateReadout
public import ListDecoding.LocalCertificateExact
public import ListDecoding.RawScoreLocal
public import ListDecoding.RawScoreSound
public import ListDecoding.RawScoreComplete
public import ListDecoding.RawScoreDegrees
public import ListDecoding.RawScoreFeasible
public import ListDecoding.ScoreBisection
public import ListDecoding.ThresholdSearch
public import ListDecoding.ScoreSearchSound
public import ListDecoding.ScoreOraclePromises
public import ListDecoding.CertificateVarianceRows
public import ListDecoding.CertificateBiasBudgets
public import ListDecoding.CertificateBiasMomentBudget
public import ListDecoding.CertificateMainUtility
public import ListDecoding.BlockSolverIntegration
public import ListDecoding.BlockGramFit
public import ListDecoding.BlockPointWitness
public import ListDecoding.BlockInlierPoint
public import ListDecoding.CertificateLowBall
public import ListDecoding.ScoreOffsetLaw
public import ListDecoding.ScoreFirstStage
public import ListDecoding.CertificateScoreOracles
public import ListDecoding.BadScoreMass
public import ListDecoding.BadScoreBudget
public import ListDecoding.ScoreDensity
public import ListDecoding.ScoreLaw
public import ListDecoding.ScoreLawComplete
public import ListDecoding.FiniteParameterBounds
public import ListDecoding.FiniteUtilityPrecision
public import ListDecoding.FiniteBlockBounds
public import ListDecoding.CandidateTableLaw
public import ListDecoding.MainInlierWitness
public import ListDecoding.MainInlierPoint
public import ListDecoding.MainInlierMoments
public import ListDecoding.MainInlierGeometry
public import ListDecoding.MainInlierBounds
public import ListDecoding.MainInlierScore
public import ListDecoding.FiniteBlockSuccess
public import ListDecoding.ProjectionClipCertificate
public import ListDecoding.PostProjectionUtility
public import ListDecoding.ScoreDrawWidth
public import ListDecoding.FiniteScoreBounds
public import ListDecoding.PreciseBackend
public import ListDecoding.Theorems

/-!
# Section 11 of Pure privacy for structured problems in polynomial time

Theorem 11.58 (`thm:mainprecise`) uses the rational machine interface of
Theorem A.80 (`thm:completeimplementation`) with the sample bound from A.73
(`thm:efficientsubspace`). The common rational wrapper calls this machine for Theorems 11.6 and 11.7
(`thm:mainadditive`, `thm:mainstrong`) and all four distributional corollaries.

The explicit inputs are Candès–Plan's random sign restricted isometry (Theorem
2.3), the matrix concentration bounds of Tropp (Theorems 1.3 and 1.4) with
Gross–Nesme (Section D), and Ghazi–Kumar–Manurangsi's DensestBall guarantee
(Theorem 62). Sampling and counting use Hopkins–Kamath–Majid–Narayanan
(Definition 4.3 and Lemmas 4.4 and 4.5, manuscript Definition A.8 and Lemmas A.9
and A.10). The finite-bit fair-coin versions of the three machine contracts are
assumed. The distributional results additionally use Hopkins–Li (Lemma 4.1),
Diakonikolas–Kane–Pensia (Definition 1.2 and Theorem 1.4, for bounded covariance)
and Diakonikolas–Hopkins–Pensia–Tiegel (Theorem 1.6, for sub-Gaussian inliers).
The SoS solver is the verified solver from the pinned dependency.

The two searches of Algorithm 11.57 (`alg:complete`) use a rational affine
matrix lift and verified degree-two solver calls. The block spread is
searched by feasibility bisection. The spectral step uses signed degree-four
Gram recovery and an exactly orthonormal rational Jacobi frame. Independent
finite random keys replace the ideal permutation, and bounded categorical
tapes implement the score and per-block draws. Radial clipping uses
conservative rational bisection.

The score oracle estimates the deficit at a nearby dyadic query and tests
geometric membership at the original rational point. The bounded A.9 sample
is translated by its call's center, including local zero on timeout.
DensestBall sees a canonically encoded multiset under the approved contract.
A fixed cap field is unnecessary in that interface. The length-dependent
allocation dominates the exact coin prefix for every adaptive call. The
main wrapper uses a rational sample gate and a binary logarithm bound for its
block count. The distributional corollaries apply the proved public
recordwise dyadic rounding map. `STATEMENT_NOTES.md` gives the source
locations, finite arithmetic, and proof of the approved timeout deviation.
-/
