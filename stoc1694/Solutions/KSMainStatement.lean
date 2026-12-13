import Solutions.PolyBit

set_option autoImplicit false

/-!
# Theorem 8.1: statement, and the two cited inputs that are pure mathematics

Source: STOC 2027 submission 1694, `stoc27-paper1694-2.pdf`,
SHA-256 6b3f99d55885bba401a72bfd6df1d1d133e9c2ebf227ea4c41b84604bd9ddab8.
Theorem 8.1 is on printed p.60, its finite-bit form Proposition A.23 on p.222.

THIS FILE CONTAINS DEFINITIONS ONLY. NOTHING IN IT IS PROVED OR ASSUMED.

* `WeakRecoveryAboveKS d γ ε` is the claim of Theorem 8.1 in the bit-time model
  of `Solutions/PolyBit.lean`.
* `WalkWitnessAndInertia d γ` is Lemma 8.6 (p.67), the paper's packaging of
  [MRW24, Algorithm 4.1 and Lemmas 5.4, 5.14] and [BLM18, Section 3.2,
  Theorem 4]. It is meant as a hypothesis of the final theorem.
* `RandomSignRIP` is the consequence of [CP11, Theorem 2.3] that the paper
  invokes on pp.62, 73 and 227. It is meant as a hypothesis of the final theorem.

The remaining cited inputs ([GLS93], [LV06], [LV07]) are not stated here yet.
Two of them speak about algorithms, so their form depends on the cost model.

The two input statements below record how THE PAPER uses the cited results.
They have not been compared with the cited papers themselves.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace PurePrivacy1694.KSMain

/-! ## Graphs, labels, privacy -/

/-- An unordered pair of distinct vertices, stored with its smaller endpoint first. -/
abbrev Edge (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

/-- A graph on `n` labelled vertices: one bit per unordered pair. -/
abbrev Graph (n : ℕ) := Edge n → Bool

/-- A labelling of the vertices by two communities. -/
abbrev Label (n : ℕ) := Fin n → Bool

/-- `true` is the sign `+1` and `false` is the sign `-1`. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- Edge adjacency: the two graphs differ in exactly one pair. -/
def EdgeAdjacent {n : ℕ} (G H : Graph n) : Prop :=
  ∃ e : Edge n, G e ≠ H e ∧ ∀ e', e' ≠ e → G e' = H e'

/-- The two communities have the same size. -/
def Balanced {n : ℕ} (x : Label n) : Prop := ∑ i, sign (x i) = 0

/-- Absolute overlap `|⟨x, y⟩| / n` of two labellings. -/
noncomputable def absOverlap {n : ℕ} (x y : Label n) : ℝ :=
  |∑ i, sign (x i) * sign (y i)| / n

/-- Probability of an event under a discrete law. -/
noncomputable def eventProb {Y : Type*} (P : PMF Y) (E : Set Y) : ℝ :=
  (P.toOuterMeasure E).toReal

/-- Pure differential privacy: for all adjacent inputs and ALL events. -/
def PureDP {X Y : Type*} (adj : X → X → Prop) (ε : ℝ) (law : X → PMF Y) : Prop :=
  ∀ x x', adj x x' → ∀ E : Set Y,
    eventProb (law x) E ≤ Real.exp ε * eventProb (law x') E

/-! ## The stochastic block model -/

/-- Edge probability `d (1 + γ x_i x_j) / n`. The clipping to `[0, 1]` only makes
the definition total. It is inactive when `d (1 + γ) ≤ n`, which the statement
of the theorem requires. -/
noncomputable def edgeProb {n : ℕ} (d γ : ℝ) (x : Label n) (e : Edge n) : unitInterval :=
  ⟨max 0 (min 1 (d / n * (1 + γ * sign (x e.val.1) * sign (x e.val.2)))),
    le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- `SBM(d, γ, x)`: independent edges, as a product measure. -/
noncomputable def sbmMeasure {n : ℕ} (d γ : ℝ) (x : Label n) : Measure (Graph n) :=
  Measure.pi fun e => bernoulliMeasure true false (edgeProb d γ x e)

instance sbmMeasure_isProbability {n : ℕ} (d γ : ℝ) (x : Label n) :
    IsProbabilityMeasure (sbmMeasure d γ x) := by
  unfold sbmMeasure
  infer_instance

/-- `SBM(d, γ, x)` as a discrete law on graphs. -/
noncomputable def sbmLaw {n : ℕ} (d γ : ℝ) (x : Label n) : PMF (Graph n) :=
  (sbmMeasure d γ x).toPMF

/-! ## Input and output encodings -/

/-- Input encoding of a graph: `n` in unary, a separator, then the `n × n`
table in row-major order holding the edge bit at `(i, j)` for `i < j` and
`false` elsewhere. Its length is `n + 1 + n²`. -/
def encodeGraph {n : ℕ} (G : Graph n) : List Bool :=
  List.replicate n true ++ false ::
    ((List.finRange n).flatMap fun i =>
      (List.finRange n).map fun j => if h : i < j then G ⟨(i, j), h⟩ else false)

theorem encodeGraph_length {n : ℕ} (G : Graph n) :
    (encodeGraph G).length = n + 1 + n * n := by
  simp [encodeGraph, List.length_flatMap]
  omega

/-- Output decoding: the first `n` output bits are the labels. -/
def decodeLabel (n : ℕ) (word : List Bool) : Label n :=
  fun i => word[i.val]?.getD false

/-- The law of the labelling that the algorithm outputs on a graph. -/
noncomputable def labelLaw (A : RandAlg) {n : ℕ} (G : Graph n) : PMF (Label n) :=
  (A.law (encodeGraph G)).map (decodeLabel n)

/-! ## Theorem 8.1 -/

/-- **Theorem 8.1 / Proposition A.23.** For the fixed parameters `d, γ, ε` there
are one algorithm `A`, constants `c₀, c₁ > 0` and a size `n₀` such that

1. `A` has polynomial bit-time and uses polynomially many fair random bits, on
   every input and every tape (this is the content of `A : RandAlg`);
2. on a graph with `n` vertices, `A` outputs exactly `n` label bits;
3. `A` is pure `ε`-edge-private on all graphs of every size `n`;
4. for every even `n ≥ n₀` and every balanced `x`, on `G ∼ SBM(d, γ, x)` the
   output has absolute overlap at least `c₀` with `x`, except with probability
   at most `exp (-c₁ n)` over the graph and the random bits.

The algorithm, the constants and the polynomials may depend on `d, γ, ε`.
Nothing is claimed uniformly as `d γ² ↓ 1` or `ε ↓ 0`. -/
def WeakRecoveryAboveKS (d γ ε : ℝ) : Prop :=
  ∃ (A : RandAlg) (c₀ c₁ : ℝ) (n₀ : ℕ),
    0 < c₀ ∧ 0 < c₁ ∧ d * (1 + γ) ≤ n₀ ∧
    (∀ (n : ℕ) (G : Graph n)
        (tape : Fin (A.bits.eval (encodeGraph G).length) → Bool),
      (A.run (encodeGraph G) (List.ofFn tape)).length = n) ∧
    (∀ n : ℕ, PureDP EdgeAdjacent ε (fun G : Graph n => labelLaw A G)) ∧
    (∀ n : ℕ, n₀ ≤ n → Even n → ∀ x : Label n, Balanced x →
      1 - Real.exp (-c₁ * n) ≤
        eventProb ((sbmLaw d γ x).bind fun G => labelLaw A G)
          {y | c₀ ≤ absOverlap y x})

/-! ## Cited input 1: Lemma 8.6, from [MRW24] and [BLM18] -/

/-- Adjacency as a symmetric Boolean relation without loops. -/
def adj {n : ℕ} (G : Graph n) (i j : Fin n) : Bool :=
  if h : i < j then G ⟨(i, j), h⟩ else if h : j < i then G ⟨(j, i), h⟩ else false

/-- Degree of a vertex in `G`. -/
def degree {n : ℕ} (G : Graph n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j => adj G i j = true).card

/-- Adjacency in the truncated graph `G_B`: every edge incident to a vertex
whose degree in `G` exceeds `B` is deleted. -/
def truncAdj {n : ℕ} (B : ℕ) (G : Graph n) (i j : Fin n) : Bool :=
  adj G i j && decide (degree G i ≤ B) && decide (degree G j ≤ B)

/-- Number of nonbacktracking walks with `ℓ` steps from `i` to `j` in `G_B`:
vertex sequences `w 0, …, w ℓ` whose consecutive vertices are adjacent in `G_B`
and in which no vertex equals the one two steps earlier. -/
def nbWalks {n : ℕ} (B ℓ : ℕ) (G : Graph n) (i j : Fin n) : ℕ :=
  (Finset.univ.filter fun w : Fin (ℓ + 1) → Fin n =>
    w 0 = i ∧ w (Fin.last ℓ) = j ∧
    (∀ a b : Fin (ℓ + 1), a.val + 1 = b.val → truncAdj B G (w a) (w b) = true) ∧
    (∀ a c : Fin (ℓ + 1), a.val + 2 = c.val → w a ≠ w c)).card

/-- The walk matrix `W_G`. -/
def walkMatrix {n : ℕ} (B ℓ : ℕ) (G : Graph n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (nbWalks B ℓ G i j : ℝ)

/-- The adjacency matrix of `G_B`. -/
def truncAdjMatrix {n : ℕ} (B : ℕ) (G : Graph n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if truncAdj B G i j then 1 else 0

/-- `D°_G`: the diagonal matrix of the ORIGINAL degrees of the retained
vertices, and zero at the vertices of degree above `B`. -/
def retainedDegrees {n : ℕ} (B : ℕ) (G : Graph n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i => if degree G i ≤ B then (degree G i : ℝ) else 0

/-- Equation (8.14): `H_G = t · Adj(G_B) − I − t² (D°_G − I)`. -/
noncomputable def filteredBetheHessian {n : ℕ} (B : ℕ) (t : ℝ) (G : Graph n) :
    Matrix (Fin n) (Fin n) ℝ :=
  t • truncAdjMatrix B G - 1 - t ^ 2 • (retainedDegrees B G - 1)

/-- The quadratic form `σᵀ M σ` at the sign vector of a labelling. -/
noncomputable def signQuadForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (σ : Label n) : ℝ :=
  ∑ i, ∑ j, sign (σ i) * M i j * sign (σ j)

/-- Number of positive eigenvalues, counted with multiplicity as roots of the
characteristic polynomial. For a real symmetric matrix these are all its
positive eigenvalues. -/
noncomputable def positiveEigenvalues {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  (M.charpoly.roots.filter fun r => 0 < r).card

/-- Uniformly random labels `σ`, then `G ∼ SBM(d, γ, σ)`. -/
noncomputable def randomLabelSBM (d γ : ℝ) (n : ℕ) : PMF (Label n × Graph n) :=
  (PMF.uniformOfFintype (Label n)).bind fun σ => (sbmLaw d γ σ).map fun G => (σ, G)

/-- **Lemma 8.6 (Walk witness and inertia).** There are a degree cutoff `B`,
a walk length `ℓ ≥ 1`, a parameter `1/(dγ) < t < 1/√d` and `α_w > 0` with:

* under uniformly random labels `σ` and `G ∼ SBM(d, γ, σ)`, the event
  `σᵀ W_G H_G W_G σ / n ≥ α_w` has probability tending to one as `n → ∞`;
* for balanced labels, `H_G` has at most two positive eigenvalues with
  probability tending to one as even `n → ∞`, uniformly over balanced labels.

"For every fixed balanced planted vector, with probability tending to one" is
read as the uniform statement over balanced labellings. The two readings are
equivalent, since a failure of uniformity yields a sequence of balanced
labellings along which the probability does not tend to one. -/
def WalkWitnessAndInertia (d γ : ℝ) : Prop :=
  ∃ (B ℓ : ℕ) (t αw : ℝ),
    1 ≤ ℓ ∧ 1 / (d * γ) < t ∧ t < 1 / Real.sqrt d ∧ 0 < αw ∧
    Filter.Tendsto
      (fun n : ℕ => eventProb (randomLabelSBM d γ n)
        {p : Label n × Graph n |
          αw ≤ (1 / (n : ℝ)) *
            signQuadForm
              (walkMatrix B ℓ p.2 * filteredBetheHessian B t p.2 * walkMatrix B ℓ p.2)
              p.1})
      Filter.atTop (nhds 1) ∧
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ∀ x : Label n, Balanced x →
        1 - δ ≤ eventProb (sbmLaw d γ x)
          {G | positiveEigenvalues (filteredBetheHessian B t G) ≤ 2}

/-! ## Cited input 2: rank-two RIP of the random sign map, from [CP11] -/

/-- The random sign map (8.6): coordinate `k` of the sketch of `X` is
`m^{-1/2} ∑_{i,j} ξ_{k,i,j} X_{ij}`, with one sign per ordered pair `(i, j)`. -/
noncomputable def signSketch {n m : ℕ} (ξ : Fin m → Fin n → Fin n → Bool)
    (X : Matrix (Fin n) (Fin n) ℝ) (k : Fin m) : ℝ :=
  (Real.sqrt m)⁻¹ * ∑ i, ∑ j, sign (ξ k i j) * X i j

/-- RIP at rank two with constant `δ`, on symmetric matrices, as in (8.6):
`(1 − δ) ‖X‖_F² ≤ ‖A(X)‖² ≤ (1 + δ) ‖X‖_F²`. -/
def RankTwoRIP {n m : ℕ} (δ : ℝ) (ξ : Fin m → Fin n → Fin n → Bool) : Prop :=
  ∀ X : Matrix (Fin n) (Fin n) ℝ, X.IsSymm → X.rank ≤ 2 →
    (1 - δ) * (∑ i, ∑ j, X i j ^ 2) ≤ ∑ k, signSketch ξ X k ^ 2 ∧
    ∑ k, signSketch ξ X k ^ 2 ≤ (1 + δ) * (∑ i, ∑ j, X i j ^ 2)

/-- **The use of [CP11, Theorem 2.3] in the paper.** For every distortion
`δ ∈ (0, 1)` and every rate `c > 0` there is a constant `C` such that, whenever
`m ≥ C n`, independent uniform signs give a map with rank-two RIP constant `δ`
except with probability at most `exp (-c n)`. The paper uses `c = 1` on p.62
and `c = 12` on pp.73 and 227. -/
def RandomSignRIP : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
    ∀ n m : ℕ, 1 ≤ n → C * n ≤ m →
      1 - Real.exp (-c * n) ≤
        eventProb (PMF.uniformOfFintype (Fin m → Fin n → Fin n → Bool))
          {ξ | RankTwoRIP δ ξ}

end PurePrivacy1694.KSMain
