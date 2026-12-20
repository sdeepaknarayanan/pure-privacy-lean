module

public import MaxCut.Encoding
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import CslibFrontier.Privacy.DifferentialPrivacy.Basic
public import Cslib.Probability.PMF

/-!
# Theorem 9.1: statement

This file states Theorem 9.1 of *Pure privacy for structured problems in polynomial time*
(private MaxCut on graphs of low threshold rank). It is the only file a reader has to check,
together with what it imports: Mathlib, CSLib's multitape Turing machines, cslib-frontier's
definition of differential privacy, and the encodings in `MaxCut/Encoding.lean`.

## Conventions

* **Graphs.** A graph `⟨n, G⟩` is a simple graph on `Fin n`, encoded by `n` in binary and its
  `n²` adjacency bits (`MaxCut.encGraph`, as in papers-lean's `BGHKLMM26.encGraph`).
* **Edge adjacency.** Two graphs on the same vertex set are adjacent when their edge sets differ
  in exactly one edge.
* **Cuts.** The algorithm outputs a bit string `y`; vertex `i` is on side `y.getD i false`. The
  value of a cut is the number of edges it crosses, and `OPT` is the largest value.
* **Threshold rank.** `N = D^{-1/2} A D^{-1/2}`, with `N_ij = 0` at isolated vertices, and
  `r_τ(G)` counts the eigenvalues of `N` of absolute value greater than `τ`.
* **Algorithms.** A randomized algorithm is a function `A` of the encoded graph and a string of
  coins, together with a coin count `coins m` for inputs of length `m`. The output law on a graph
  `x` applies `A` to `coins |x|` independent fair coins. One deterministic multitape Turing
  machine with a binary alphabet and finitely many states computes `A` within `K (|x| + 1)^D`
  steps and cells on every graph `x` and every coin string of length exactly `coins |x|`, where
  `|x|` is the length of the encoded graph. These are the inputs that the output law uses; the
  machine is not constrained on coin strings of another length.
* **Running time.** The paper's bound `n^{O(r/η²)}`, "with an absolute constant in the exponent
  and a multiplicative constant that depends only on the fixed parameters", is stated with an
  absolute `c` fixed before all parameters and the exponent `D = ⌈c r / η²⌉`. Since
  `|x| ≥ n²`, this is the same class of bounds.
-/

@[expose] public section

open scoped ENNReal

namespace MaxCut

open Encoding

/-! ### Graphs and their encoding -/

/-- A **graph** `⟨n, G⟩`: a simple graph on the vertices `0, …, n - 1`. -/
abbrev Graph := (n : ℕ) × SimpleGraph (Fin n)

open Classical in
/-- The adjacency table of a graph: the `n²` bits `[u ~ v]`, row by row. -/
noncomputable def adjTable (H : Graph) : List Bool :=
  List.ofFn fun k : Fin (H.1 * H.1) ↦
    decide (H.2.Adj (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)

theorem adjTable_injective {n : ℕ} {G G' : SimpleGraph (Fin n)}
    (h : adjTable ⟨n, G⟩ = adjTable ⟨n, G'⟩) : G = G' := by
  classical
  have h' := List.ofFn_injective h
  ext u v
  simpa using congrFun h' (finProdFinEquiv (u, v))

/-- A graph is encoded by its number of vertices and its adjacency table. -/
noncomputable def encGraph : Graph ↪ List Bool :=
  ⟨fun H ↦ encPair encNat encBits (H.1, adjTable H), by
    rintro ⟨n, G⟩ ⟨n', G'⟩ h
    obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 ((encPair encNat encBits).injective h)
    rw [adjTable_injective h2]⟩

/-- Edge adjacency: the edge sets differ in exactly one edge. -/
def EdgeAdjacent {n : ℕ} (G G' : SimpleGraph (Fin n)) : Prop :=
  ∃ e : Sym2 (Fin n), symmDiff G.edgeSet G'.edgeSet = {e}

/-! ### Cuts -/

open Classical in
/-- The number of edges of `G` crossing the cut `x`. -/
noncomputable def cutSize {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → Bool) : ℕ :=
  (G.edgeFinset.filter fun e ↦ ∀ u ∈ e, ∀ v ∈ e, u ≠ v → x u ≠ x v).card

/-- The cut given by an output string: vertex `i` is on side `y.getD i false`. -/
def cutOf {n : ℕ} (y : List Bool) : Fin n → Bool := fun i ↦ y.getD i false

/-- The maximum cut value `OPT(G)`. -/
noncomputable def opt {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  (Finset.univ : Finset (Fin n → Bool)).sup (cutSize G)

open Classical in
/-- The number of edges `m`. -/
noncomputable def numEdges {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := G.edgeFinset.card

/-! ### Threshold rank -/

open Classical in
/-- The normalized adjacency matrix `N = D^{-1/2} A D^{-1/2}`: its entry at an edge `{i, j}` is
`1 / √(d_i d_j)`, and all other entries vanish. -/
noncomputable def normAdj {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ if G.Adj i j then 1 / Real.sqrt ((G.degree i : ℝ) * G.degree j) else 0

theorem normAdj_isHermitian {n : ℕ} (G : SimpleGraph (Fin n)) : (normAdj G).IsHermitian := by
  classical
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, normAdj, G.adj_comm]
  split_ifs <;> simp [mul_comm]

/-- The threshold rank `r_τ(G)`: the number of eigenvalues of `N` of absolute value greater than
`τ`, counted with multiplicity. -/
noncomputable def thresholdRank {n : ℕ} (τ : ℝ) (G : SimpleGraph (Fin n)) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ τ < |(normAdj_isHermitian G).eigenvalues i|).card

/-! ### Randomized algorithms on Turing machines -/

/-- The inputs that the output law uses: a graph `x` together with exactly `coins |x|` coins. -/
abbrev CoinInput (coins : ℕ → ℕ) : Type :=
  {xr : Graph × List Bool // xr.2.length = coins (encGraph xr.1).length}

/-- `A`, reading the encoded graph and a coin string, is computed by one multitape Turing machine
within `K (|x| + 1)^D` steps and cells on every graph `x` with exactly `coins |x|` coins, and the
coin count is at most `K (m + 1)^D` on inputs of length `m`. -/
def RunsWithin (A : Graph × List Bool → List Bool) (coins : ℕ → ℕ) (K D : ℕ) : Prop :=
  (∀ m, coins m ≤ K * (m + 1) ^ D) ∧
  Turing.MultiTapeTM.ComputableInTimeAndSpace (fun a : CoinInput coins ↦ A a.1)
    ((Function.Embedding.subtype _).trans (encPair encGraph encBits)) encBits
    (fun a ↦ K * ((encGraph a.1.1).length + 1) ^ D)
    (fun a ↦ K * ((encGraph a.1.1).length + 1) ^ D)

/-- The output law of `A` on the graph `x`: `A` applied to `coins |x|` independent fair coins. -/
noncomputable def lawOf (A : Graph × List Bool → List Bool) (coins : ℕ → ℕ) (x : Graph) :
    PMF (List Bool) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin (coins (encGraph x).length) → Bool)).map
    fun r ↦ A (x, List.ofFn r)

/-! ### Theorem 9.1 -/

/-- **Theorem 9.1** (private MaxCut on graphs of low threshold rank). There are absolute
constants `C, c > 0` such that the following holds. Fix `d₀ > 0`, `0 < η < 1/10`,
`0 < τ ≤ η/16`, an integer `r ≥ 2` and `ε ≥ C r / (η³ d₀)`. Then there is an algorithm that

1. runs within `K (|x| + 1)^{⌈c r / η²⌉}` steps on every input, for some `K`;
2. is pure `ε`-edge-private on the graphs on `[n]` for every `n ≥ 2`;
3. outputs a string of length `n` on every graph on `[n]`, `n ≥ 2`;
4. on every graph on `[n]`, `n ≥ 2`, with `m` edges, `2m/n ≥ d₀` and `r_τ(G) ≤ r`, outputs a cut
   of value at least `OPT(G) - η m` with probability at least `0.99`. -/
def Theorem9_1 : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (d₀ η τ ε : ℝ) (r : ℕ), 0 < d₀ → 0 < η → η < 1 / 10 → 0 < τ → τ ≤ η / 16 → 2 ≤ r →
      C * r / (η ^ 3 * d₀) ≤ ε →
      ∃ (A : Graph × List Bool → List Bool) (coins : ℕ → ℕ) (K : ℕ),
        RunsWithin A coins K ⌈c * r / η ^ 2⌉₊ ∧
        (∀ n : ℕ, 2 ≤ n →
          Cslib.Privacy.DifferentiallyPrivate (EdgeAdjacent (n := n))
            (fun G ↦ lawOf A coins ⟨n, G⟩) ε 0) ∧
        (∀ n : ℕ, 2 ≤ n → ∀ G : SimpleGraph (Fin n),
          ∀ y ∈ (lawOf A coins ⟨n, G⟩).support, y.length = n) ∧
        (∀ n : ℕ, 2 ≤ n → ∀ G : SimpleGraph (Fin n),
          d₀ ≤ 2 * (numEdges G : ℝ) / n → thresholdRank τ G ≤ r →
          ENNReal.ofReal (99 / 100) ≤ (lawOf A coins ⟨n, G⟩).toOuterMeasure
            {y | (opt G : ℝ) - η * numEdges G ≤ cutSize G (cutOf y)})

end MaxCut
