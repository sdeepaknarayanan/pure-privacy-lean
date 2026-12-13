module

public import ListDecoding.Statement
public import Solutions.SBMPartialCited
public import CslibFrontier.Languages.Probabilistic.QueriesWith
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Multiset.Sort

/-!
# Cited results for Section 11

The propositions in this file specify external results that can be passed as hypotheses.
They concern the sampler's Poincaré bound, random-sign restricted isometries, private
DensestBall, convex-body sampling and counting, matrix concentration, and the distributional
applications.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators Matrix.Norms.L2Operator

namespace ListDecoding.Cited

/-- Ferone–Nitsch–Trombetti, Theorem 1.1 at `p = 2`, shared with the grid sampler in Appendix A.3.
See <https://arxiv.org/abs/1207.0680>. -/
abbrev WeightedPoincare : Prop := PurePrivacy1694.SBMPartial.Cited.WeightedPoincare

/-- Candès–Plan, Theorem 2.3 for independent sign measurements, as used in Fact 6.22
(`fact:rademacherrip`). See <https://arxiv.org/abs/1001.0339>. -/
abbrev RandomSignRIP : Prop := PurePrivacy1694.SBMPartial.Cited.RandomSignRIP

/-- Rational input to DensestBall. Coordinates of each point are in order and the data form a
multiset, so repeated points count separately. -/
structure DensestBallInput where
  dimension : ℕ
  radius : ℚ
  epsilon : ℚ
  beta : ℚ
  points : Multiset (List ℚ)

/-- The domain of Fact 11.43. Each list has exactly the declared dimension and represents
a point in the closed Euclidean unit ball. -/
def DensestBallInput.Valid (a : DensestBallInput) : Prop :=
  0 < a.dimension ∧ 0 < a.radius ∧ a.radius < 1 ∧ 0 < a.epsilon ∧ a.epsilon ≤ 1 ∧
    0 < a.beta ∧ a.beta < 1 ∧
    ∀ p ∈ a.points, p.length = a.dimension ∧
      (p.map fun x : ℚ ↦ (x : ℝ) ^ 2).sum ≤ 1

/-- The bit encoding of a DensestBall input uses the lexicographically sorted multiset. -/
def encDensestBallInput : DensestBallInput ↪ List Bool :=
  let encData := Encoding.encList (Encoding.encList Encoding.encRat)
  let enc := Encoding.encPair Encoding.encNat
    (Encoding.encPair Encoding.encRat
      (Encoding.encPair Encoding.encRat (Encoding.encPair Encoding.encRat encData)))
  ⟨fun a ↦ enc (a.dimension, a.radius, a.epsilon, a.beta, a.points.sort),
    fun a b h ↦ by
      have hfields := enc.injective h
      simp only [Prod.mk.injEq] at hfields
      have hpoints : a.points = b.points := by
        simpa only [Multiset.sort_eq] using
          congrArg (fun xs : List (List ℚ) ↦ (xs : Multiset (List ℚ))) hfields.2.2.2.2
      cases a
      cases b
      simp_all⟩

/-- Add/delete adjacency for the multiset. All four public input parameters are fixed. -/
def DensestBallNeighbor (a b : DensestBallInput) : Prop :=
  a.Valid ∧ b.Valid ∧ a.dimension = b.dimension ∧ a.radius = b.radius ∧
    a.epsilon = b.epsilon ∧ a.beta = b.beta ∧
    ∃ p, a.points = p ::ₘ b.points ∨ b.points = p ::ₘ a.points

/-- A coordinate list interpreted in Euclidean space. The input and output length requirements
ensure that each read is in bounds in the contract. -/
def densestPoint (d : ℕ) (p : List ℚ) : Vec d :=
  ofRat fun i ↦ p[i.val]!

open Classical in
/-- Number of points in the closed ball about `v` of real radius `ρ`. -/
def ballCount (a : DensestBallInput) (v : Vec a.dimension) (ρ : ℝ) : ℕ :=
  (a.points.filter fun p ↦ ‖densestPoint a.dimension p - v‖ ≤ ρ).card

/-- Exactly the coin inputs used by the DensestBall output law. -/
abbrev DensestBallCoinInput (coins : DensestBallInput → ℕ) :=
  {ar : DensestBallInput × List Bool // ar.1.Valid ∧ ar.2.length = coins ar.1}

/-- Output law of DensestBall with the prescribed number of independent fair coins. -/
def densestBallLaw (A : DensestBallInput × List Bool → List ℚ)
    (coins : DensestBallInput → ℕ) (a : DensestBallInput) : PMF (List ℚ) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin (coins a) → Bool)).map
    fun r ↦ A (a, List.ofFn r)

/-- Polynomial in the encoded input length, the dimension, and the inverse failure probability. -/
def densestBallBudget (K D : ℕ) (a : DensestBallInput) : ℕ :=
  K * ((encDensestBallInput a).length + a.dimension + 1) ^ D *
    ((Rat.ceil (1 / a.beta)).toNat + 1) ^ D

/-- Fact 11.43 (`fact:densestball`), attributed to Ghazi–Kumar–Manurangsi,
*Differentially private clustering: tight approximation ratios*, Theorem 62,
<https://arxiv.org/pdf/2008.08007#page=49>. The source is in real arithmetic.
The finite-bit, fair-coin form below is assumed, not derived. Constants and the machine may
depend on the fixed approximation parameter `γ`. The coin count is a specified polynomial
budget, allowing a subroutine caller to allocate the fair bits. Time is required on valid
inputs with exactly that many coins. -/
def PrivateDensestBall : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 →
    ∃ (Cγ : ℝ) (A : DensestBallInput × List Bool → List ℚ)
      (Kcoins Dcoins Ktime Dtime : ℕ),
      0 < Cγ ∧ 0 < Kcoins ∧ 0 < Ktime ∧
      let coins := densestBallBudget Kcoins Dcoins
      Turing.MultiTapeTM.ComputableInTimeAndSpace
        (fun a : DensestBallCoinInput coins ↦ A a.val)
        ((Function.Embedding.subtype _).trans
          (Encoding.encPair encDensestBallInput Encoding.encBits))
        (Encoding.encList Encoding.encRat)
        (fun a ↦ densestBallBudget Ktime Dtime a.val.1)
        (fun a ↦ densestBallBudget Ktime Dtime a.val.1) ∧
      (∀ ε : ℚ, Cslib.Privacy.DifferentiallyPrivate
        (fun a b ↦ DensestBallNeighbor a b ∧ a.epsilon = ε)
        (densestBallLaw A coins) (ε : ℝ) 0) ∧
      (∀ a : DensestBallInput, a.Valid → ∀ r : List Bool, r.length = coins a →
        (A (a, r)).length = a.dimension) ∧
      ∀ a : DensestBallInput, a.Valid →
        (densestBallLaw A coins a).toOuterMeasure
          {c | ∃ v : Vec a.dimension,
            (ballCount a v a.radius : ℝ) -
                Cγ * a.dimension / a.epsilon *
                  Real.log (2 + a.dimension / ((a.beta : ℝ) * a.radius)) >
              (ballCount a (densestPoint a.dimension c) ((1 + γ) * a.radius) : ℝ)} ≤
          ENNReal.ofReal a.beta

section HKMN

open Cslib

/-- Public rational inputs for the accepted-grid oracle routines. -/
structure HKMNGridParams where
  dimension : ℕ
  innerRadius : ℚ
  outerRadius : ℚ
  meshAccuracy : ℚ

/-- The common parameter range for A9 and A10. -/
def HKMNGridParams.Valid (p : HKMNGridParams) : Prop :=
  0 < p.dimension ∧ 0 < p.innerRadius ∧ p.innerRadius < 1 ∧ 1 < p.outerRadius ∧
    0 < p.meshAccuracy ∧ (p.meshAccuracy : ℝ) ≤ ((p.dimension : ℝ) ^ 100)⁻¹

/-- The mesh `γ₅ = r γ₆ / D³`. -/
def HKMNGridParams.mesh (p : HKMNGridParams) : ℚ :=
  p.innerRadius * p.meshAccuracy / (p.dimension : ℚ) ^ 3

/-- Definition A8 (`LevelOracle`) on rational queries. On the shell the
oracle can answer either way. Words that encode no query are unrestricted. -/
def HKMNMembershipOracle {d : ℕ} (K₁ K₂ : Set (Vec d)) (O : Set (List Bool)) : Prop :=
  ∀ x : QPoint d, (ofRat x ∈ K₁ → Encoding.encList Encoding.encRat (List.ofFn x) ∈ O) ∧
    (Encoding.encList Encoding.encRat (List.ofFn x) ∈ O → ofRat x ∈ K₂)

/-- The nested convex bodies and volume condition in Lemmas A9 and A10. -/
def HKMNBodyPromise (p : HKMNGridParams) (γ₁ : ℝ) (K₁ K₂ : Set (Vec p.dimension)) : Prop :=
  IsCompact K₁ ∧ IsCompact K₂ ∧ Convex ℝ K₁ ∧ Convex ℝ K₂ ∧
    Metric.closedBall 0 (p.innerRadius : ℝ) ⊆ K₁ ∧ K₁ ⊆ K₂ ∧
    K₂ ⊆ Metric.closedBall 0 (p.outerRadius : ℝ) ∧
    volume K₂ - volume K₁ ≤
      ENNReal.ofReal ((γ₁ * (p.innerRadius : ℝ) / (6 * p.dimension)) ^ p.dimension)

/-- Accepted points on `γ₅ ℤᴰ`, represented by their integer lattice coordinates. -/
def hkmnAcceptedGrid (p : HKMNGridParams) (O : Set (List Bool)) :
    Set (Fin p.dimension → ℤ) :=
  {z | Encoding.encList Encoding.encRat
    (List.ofFn fun j => p.mesh * (z j : ℚ)) ∈ O}

/-- Encode the public grid parameters as the sampler input word. -/
def hkmnGridBits (p : HKMNGridParams) : List Bool :=
  Encoding.encPair Encoding.encNat (Encoding.encList Encoding.encRat)
    (p.dimension, [p.innerRadius, p.outerRadius, p.meshAccuracy])

/-- Encode the public grid parameters and the two counting tolerances. -/
def hkmnCountBits (p : HKMNGridParams) (ζ β₀ : ℚ) : List Bool :=
  Encoding.encPair Encoding.encBits (Encoding.encList Encoding.encRat) (hkmnGridBits p, [ζ, β₀])

/-- The nonnegative integer ceiling of the binary logarithm. -/
def hkmnCeilLog (x : ℝ) : ℕ := ⌈Real.log x / Real.log 2⌉₊

/-- The three arguments of the polynomial oracle resource bound in A9. -/
def hkmnSize (p : HKMNGridParams) : ℕ :=
  1 + p.dimension + hkmnCeilLog ((p.outerRadius : ℝ) / p.innerRadius) +
    hkmnCeilLog (1 / (p.meshAccuracy : ℝ))

/-- The polynomial counting budget also charges inverse accuracy and failure precision. -/
def hkmnCountSize (p : HKMNGridParams) (ζ β₀ : ℚ) : ℕ :=
  hkmnSize p + ⌈1 / ζ⌉₊ + hkmnCeilLog (1 / (β₀ : ℝ))

/-- A uniformly specified dyadic shell tolerance with polynomially bounded logarithm.
A smaller shell tolerance still satisfies the membership-oracle promise. -/
def hkmnShellTolerance (C c : ℕ) (p : HKMNGridParams) : ℝ :=
  ((2 : ℝ) ^ (C * hkmnSize p ^ c))⁻¹

open Classical in
/-- Answer a membership query with one bit from the fixed oracle. -/
noncomputable def hkmnReply (O : Set (List Bool)) (q : Unit × List Bool) : List Bool :=
  [decide (q.2 ∈ O)]

/-- The typed replay program for a supplied coin string and a single oracle channel. -/
def hkmnReplay {k : ℕ} {State : Type}
    (M : Turing.MultiTapePTM k Bool State Unit) (input coins : List Bool) :
    OracleComp (fun _ : Unit × List Bool => List Bool)
      (Turing.MultiTapeMachine.Config k Bool State Unit input) :=
  M.runConfigFromCoins (fun op word => OracleComp.query (op, word)) coins
    (M.initialConfig input)

/-- Uniform query cap, including calls outside the geometric promise. -/
def hkmnQueryBound {k : ℕ} {State : Type}
    (M : Turing.MultiTapePTM k Bool State Unit) (input : List Bool)
    (clock queries : ℕ) : Prop :=
  ∀ (O : Set (List Bool)) (coins : List Bool), coins.length = clock →
    (OracleComp.queriesWith (hkmnReply O)
      (hkmnReplay M input coins)).length ≤ queries

/-- Replay one fair coin per step of a cslib-frontier oracle machine. A query submits a word
and receives a single reply bit. The caller handles the cost of evaluating its oracle. The
specified fallback is returned on every run that reaches the clock without halting. -/
def hkmnLaw {k : ℕ} {State : Type}
    (M : Turing.MultiTapePTM k Bool State Unit) (input : List Bool)
    (O : Set (List Bool)) (clock : ℕ) (fallback : List Bool) : PMF (List Bool) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin clock → Bool)).map fun coins =>
    let cfg := OracleComp.interpret (m := Id) (hkmnReply O)
      (hkmnReplay M input (List.ofFn coins))
    if cfg.tapes.state.isNone then cfg.tapes.output else fallback

/-- Lemma A9 (`OracleReplay)), Hopkins–Kamath–Majid–Narayanan, Lemma 4.4.
The source is in real arithmetic with unit-cost oracle calls. The finite-bit, fair-coin form
below is assumed, not derived. The machine uses a supplied polynomial-length fair coin tape.
The query bound uses the source parameters. The bit clock also charges the rational input
encoding. Integer output coordinates represent points on `γ₅ ℤᴰ`.
On timeout the routine returns the accepted grid point zero, and the pointwise estimate is
for the unconditional law, including timeouts. See <https://arxiv.org/pdf/2212.05015#page=21>.
-/
def HKMNConvexBodySampling : Prop :=
  ∃ (C c k : ℕ) (State : Type) (_ : Finite State) (M : Turing.MultiTapePTM k Bool State Unit),
    0 < C ∧ 0 < c ∧
    ∀ p : HKMNGridParams, p.Valid →
      let input := hkmnGridBits p
      let queries := C * hkmnSize p ^ c
      let clock := C * (hkmnSize p + input.length) ^ c
      hkmnQueryBound M input clock queries ∧
      ∀ (K₁ K₂ : Set (Vec p.dimension)) (O : Set (List Bool)),
        HKMNBodyPromise p (hkmnShellTolerance C c p) K₁ K₂ →
        HKMNMembershipOracle K₁ K₂ O →
        let grid := hkmnAcceptedGrid p O
        let enc := fun z : Fin p.dimension → ℤ => Encoding.encList Encoding.encInt (List.ofFn z)
        let law := hkmnLaw M input O clock (enc 0)
        (∀ w ∈ law.support, ∃ z ∈ grid, w = enc z) ∧
        ∀ z ∈ grid,
          ENNReal.ofReal ((1 - (p.meshAccuracy : ℝ)) / (grid.ncard : ℝ)) ≤ law (enc z) ∧
          law (enc z) ≤ ENNReal.ofReal ((1 + (p.meshAccuracy : ℝ)) / (grid.ncard : ℝ))

/-- Lemma A10 (`OracleReplay`), Hopkins–Kamath–Majid–Narayanan, Lemma 4.5.
The source is in real arithmetic with unit-cost oracle calls. The finite-bit, fair-coin form
below is assumed, not derived. The smaller-mesh inequality permits the rational dyadic choice
of the paper's implementation and follows the formulation in HKMN Appendix Lemma A.13.
The budget charges the mesh precision explicitly when using a smaller mesh. Outside the
accuracy event, a timeout can return zero. See <https://arxiv.org/pdf/2212.05015#page=63>.
-/
def HKMNConvexBodyCounting : Prop :=
  ∃ (C c k : ℕ) (State : Type) (_ : Finite State) (M : Turing.MultiTapePTM k Bool State Unit),
    0 < C ∧ 0 < c ∧
    ∀ (p : HKMNGridParams) (ζ β₀ : ℚ), p.Valid → 0 < ζ → ζ < 1 / 2 → 0 < β₀ → β₀ < 1 →
      (p.meshAccuracy : ℝ) ≤ (ζ : ℝ) /
        ((p.dimension : ℝ) ^ 100 * Real.log ((p.outerRadius : ℝ) / p.innerRadius)) →
      let input := hkmnCountBits p ζ β₀
      let queries := C * hkmnCountSize p ζ β₀ ^ c
      let clock := C * (hkmnCountSize p ζ β₀ + input.length) ^ c
      hkmnQueryBound M input clock queries ∧
      ∀ (K₁ K₂ : Set (Vec p.dimension)) (O : Set (List Bool)),
        HKMNBodyPromise p (hkmnShellTolerance C c p) K₁ K₂ →
        HKMNMembershipOracle K₁ K₂ O →
        let N : ℝ := (hkmnAcceptedGrid p O).ncard
        (hkmnLaw M input O clock (Encoding.encRat 0)).toOuterMeasure
          {w | ¬ ∃ estimate : ℚ, w = Encoding.encRat estimate ∧
            (1 - (ζ : ℝ)) * N ≤ (estimate : ℝ) ∧ (estimate : ℝ) ≤ (1 + (ζ : ℝ)) * N} ≤
          ENNReal.ofReal β₀

end HKMN

section Matrices

/-- Mean of the matrices selected by `G`, viewed as a matrix with the Euclidean operator norm. -/
def matrixMean {N m : ℕ} (A : Fin N → Matrix (Fin m) (Fin m) ℝ)
    (G : Finset (Fin N)) : Matrix (Fin m) (Fin m) ℝ :=
  ((G.card : ℝ)⁻¹) • ∑ i ∈ G, A i

/-- Fact 11.50 (`fact:matrixconcentration`). The constants are those in the paper's
operator-norm statement of the Hoeffding and Bernstein inequalities. Tropp's
with-replacement estimates are combined with Gross–Nesme's comparison of the matrix
Laplace transforms. See <https://arxiv.org/abs/1004.4389> and
<https://arxiv.org/abs/1001.2738>. -/
def MatrixSamplingWithoutReplacement : Prop :=
  ∀ (N m s : ℕ) (hs : ((Finset.univ : Finset (Fin N)).powersetCard s).Nonempty),
    0 < s →
    ∀ (A : Fin N → Matrix (Fin m) (Fin m) ℝ) (L δ : ℝ),
      0 < L → 0 < δ → (∀ i, (A i).PosSemidef ∧ ‖A i‖ ≤ L) →
      let average := matrixMean A Finset.univ
      let failure := (Cslib.Probability.PMF.uniformOfFinset _ hs).toOuterMeasure
        {G | δ < ‖matrixMean A G - average‖}
      failure ≤ ENNReal.ofReal (2 * m * Real.exp (-(s : ℝ) * δ ^ 2 / (8 * L ^ 2))) ∧
        ∀ L' : ℝ, ‖average‖ ≤ L' →
          failure ≤ ENNReal.ofReal
            (2 * m * Real.exp (-(s : ℝ) * δ ^ 2 / (2 * L * L' + 2 * L * δ / 3)))

end Matrices

/-- Hopkins–Li, *Mixture models, robustness, and sum of squares proofs*, Lemma 4.1.
This is the degree-`t` empirical moment certificate established in the satisfiability
proof in Section 7.3, with the sample threshold used in the paragraph
“Samples from a distribution” following Assumption 11.5 (`assump:strong`).
See <https://arxiv.org/pdf/1711.07454#page=35>. -/
def HopkinsLiEmpiricalMoments : Prop :=
  ∀ t : ℕ, 4 ≤ t → (∃ k : ℕ, t = 2 ^ k) →
    ∃ d₀ : ℕ, ∀ (d m : ℕ), d₀ ≤ d → 2 * d ^ (100 * t) ≤ m →
      ∀ (ν : Measure (Vec d)) [IsProbabilityMeasure ν] (μ : Vec d),
        (∫ x, x ∂ν) = μ → CertifiablyBoundedMoments ν μ (10 * t) →
        sampleLaw ν m
          {X | ¬ HasSoSCertificate t
            (MvPolynomial.C (2 * (t : ℝ) ^ (t / 2)) * normPower d t -
              empiricalMoment X Finset.univ (meanOf X) t)} ≤
          ENNReal.ofReal (((d : ℝ) ^ 8)⁻¹)

/-- The population covariance matrix of a law of mean `μ`. -/
def populationCovariance {d : ℕ} (ν : Measure (Vec d)) (μ : Vec d) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦ ∫ x, (x i - μ i) * (x j - μ j) ∂ν

/-- The average of the sample vectors with indices in `I`. -/
def subsetMean {m d : ℕ} (X : Data m d) (I : Finset (Fin m)) : Vec d :=
  ((I.card : ℝ)⁻¹) • ∑ i ∈ I, X i

/-- The empirical second moment matrix on `I` about the population mean `μ`. -/
def empiricalCovariance {m d : ℕ} (X : Data m d) (I : Finset (Fin m)) (μ : Vec d) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦ (∑ k ∈ I, (X k i - μ i) * (X k j - μ j)) / (I.card : ℝ)

/-- Definition 1.2 of Diakonikolas–Kane–Pensia, using the population-centered sample
second moment matrix specified in their notation. -/
def CovarianceStable {m d : ℕ} (X : Data m d) (I : Finset (Fin m))
    (μ : Vec d) (σSq ε δ : ℝ) : Prop :=
  ∀ J : Finset (Fin m), J ⊆ I → (1 - ε) * I.card ≤ J.card →
    ‖subsetMean X J - μ‖ ≤ Real.sqrt σSq * δ ∧
    ‖empiricalCovariance X J μ - σSq • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤
      σSq * δ ^ 2 / ε

/-- Diakonikolas–Kane–Pensia, *Outlier robust mean estimation with subgaussian rates via
stability*, Theorem 1.4, as cited after Corollary 11.8 (`cor:ldme-boundedcov`).
The absolute constants quantify the theorem's `Θ` and `O` bounds. The zero covariance
case is deterministic, so the effective rank is only needed for positive covariance norm.
The confidence parameter is restricted to `τ ≤ 1/2`. This suffices for Corollary 11.8
and excludes the effective-rank-one failure of the unrestricted literal logarithmic bound.
See <https://arxiv.org/pdf/2007.15618#page=5>. -/
def DiakonikolasKanePensiaStability : Prop :=
  ∃ c A B C : ℝ, 0 < c ∧ c < 1 / 4 ∧ 0 < A ∧ A ≤ B ∧ 0 < C ∧
    ∀ (d m : ℕ) (ν : Measure (Vec d)) [IsProbabilityMeasure ν] (μ : Vec d)
      (ε τ : ℝ), 0 < m → 0 < ε → 0 < τ → τ ≤ 1 / 2 →
      Integrable (fun x ↦ ‖x - μ‖ ^ 2) ν → (∫ x, x ∂ν) = μ →
      let cov := populationCovariance ν μ
      let r := cov.trace / ‖cov‖
      let a := Real.log (1 / τ) / m + ε
      0 < ‖cov‖ → B * a ≤ c →
      ∃ ε' δ : ℝ, A * a ≤ ε' ∧ ε' ≤ B * a ∧ 2 * ε' ≤ δ ∧
        δ ≤ C * (Real.sqrt (r * Real.log r / m) + Real.sqrt ε +
          Real.sqrt (Real.log (1 / τ) / m)) ∧
        sampleLaw ν m {X | ¬ ∃ I : Finset (Fin m),
          (1 - ε') * m ≤ I.card ∧ CovarianceStable X I μ ‖cov‖ (2 * ε') δ} ≤
          ENNReal.ofReal τ

/-- Diakonikolas–Hopkins–Pensia–Tiegel, *SoS certifiability of subgaussian distributions*,
Theorem 1.6, cited after Corollary 11.9 (`cor:ldme-gaussian`). For each even order `m`,
an `s`-subgaussian distribution is `(Cs√m, m)`-certifiably bounded.
See <https://arxiv.org/pdf/2410.21194#page=5>. -/
def DiakonikolasHopkinsPensiaTiegelCertifiability : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (ν : Measure (Vec d)) [IsProbabilityMeasure ν]
    (μ : Vec d) (s : ℝ), (∫ x, x ∂ν) = μ → IsSubGaussian ν μ s →
    ∀ m : ℕ, 2 ≤ m → Even m →
      HasSoSCertificate m
        (MvPolynomial.C ((C * s * Real.sqrt m) ^ m) * normPower d m -
          populationMoment ν μ m)

end ListDecoding.Cited
