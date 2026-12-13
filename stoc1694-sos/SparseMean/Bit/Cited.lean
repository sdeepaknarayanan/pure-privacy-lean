import SparseMean.Bit.Statement
import SparseMean.GaussianCore

/-!
# Cited results for the bit model (M4.0, proposals for review)

Every result that the bit-model proof of Theorem 10.1 is proposed to take as a hypothesis.

* `HKMNPure`: [HKMN23, Theorem 4.1] / Lemma 4.7, efficiency and privacy part, as the paper restates
  it (`thm:hkmn-pure`, `sections/sampling/main.tex` lines 174–183), for Turing machines, with the
  paper's patch to [HKMN23, Lemma A.11] (below). Checked against arXiv v3
  (`formalization/2212.05015v3-3.pdf`) on 2026-12-02.
* `SparseMean.GaussianCore` (in `SparseMean/GaussianCore.lean`): the probabilistic part of
  Lemma 10.21 (`lem:sparse-regular`), up to the minimax step. It replaces the earlier proposal
  `GaussianResilientSized`, which put a certificate size bound inside a cited probability
  statement. The certificate and its size bound are now proved from the matrix `Z`
  (`SparseMean.exists_coreSqCert`), and `GaussianResilient` follows
  (`SparseMean.gaussianResilient_of_core`).

`SparseRIP` (`fact:sparse-rip`) is reused from `SparseMean/Statement.lean` unchanged.

## What `HKMNPure` takes from the source, and what is our reading

Source (arXiv v3):
* Theorem 4.1 states "pure ε-DP"; its proof (p. 20) gives `O(ε)`-DP, from the pointwise law of
  Lemma 4.7: "sample from each θ ∈ Θ̃ with probability proportional to `e^{-ε𝒮(θ,𝒴)} · e^{±O(ε)}`",
  in time `poly(n, d, 1/ε, log(R/r))`. Here `Θ̃` is the set of points of `Θ` with coordinates in
  `γ₅ℤ`, and `γ₅ = r γ₆/d³` with `γ₆ = ε/(d^{100} log(R/r)) ≤ d^{-100}` (Lemmas 4.4, 4.5, A.11). The
  conclusion here is that pointwise law, with an absolute constant `Cp` for the `O(ε)`. The
  `O(ε)`-privacy follows from it and sensitivity `1` (`sampling/main.tex` line 186), so it is not
  stated separately.
* The bound `2 D³ γ₅ ≤ r` in the conclusion is within the source (`γ₅ = r γ₆/d³`, `γ₆ ≤ d^{-100}`).
  It is needed to compare grid counts with volumes (Fact 4.6) in the accuracy argument.
* Lemma 4.5 assumes `ε < 0.5`, and Lemma 4.7 uses the same `ε` for privacy and for counting. So the
  hypothesis here requires `ε < 1/2`.

Patch (not in the source): Lemma A.11 stops rejection sampling after `O(log(1/γ₃))` rounds and does
not say what is output then. The paper's appendix (`sampling/main.tex`, paragraph after
`lem:hkmn-sample`) returns the center of the inner ball, a grid point of `Θ`, whose extra mass `γ₃`
is absorbed like the proof's other additive errors. With this patch every output is a grid point of
`Θ` on every coin string, as the conclusion states.

Our reading (not in the source): the source never mentions bit lengths of the data or of query
points. It states running times `poly(B, D, log(ρ/r), log(1/γ))` for the evaluator and
`poly(B, D, 1/ε, log(ρ/r))` for the sampler. A Turing machine must read its input and the query
point, so here every time bound also charges the length of the encoded input, and the evaluator's
bound charges the length of the query point. The paper argues this reading in
`numerical_implementation.tex` lines 338–354: the sampler of Lemma 4.7 runs the algorithms of
Lemmas 4.4 and 4.5, which bound the number of evaluations and the time outside them whatever an
evaluation costs, so every query point is no longer than that time. This reading must not be
strengthened later without saying so.

Our reading, coin strings (not in the source; approved by the author 2026-12-02): `Concl` also
states that the coin count `coins (p, Y)` is computed by a Turing machine within the same bound
`K' (|(p, Y)| + size + ⌈1/ε⌉ + 1)^F` as the sampler. HKMN do not discuss coin-string conventions.
Their sampler (with the paper's timeout patch above) uses a polynomially bounded number of fair
bits, fixed by public quantities, so the count is a polynomial-time function of the public input.
The algorithm of Theorem 10.1 needs it to cut its own coin string at the sampler's block.

For the record: in the proof of Lemma 4.7, `T'` is an estimate in `[T, T + 1]` and
`T̂ ∈ [T' + 1, T' + 2]`. The body `K₁⁽⁰⁾ = {𝒮 ≤ T̂ - γ₇}` need not contain the low-scoring ball, on
which only `𝒮 ≤ T + 1` is known (it can fail by `γ₇` when `T' = T` and `T̂ = T' + 1`). Shifting `T̂`
by one unit fixes this; the statement of Lemma 4.7 is unaffected.

Restrictions that make the cited statement weaker than the source (special cases of it):
* `Θ` is the closed ball `B(0, ρ)` itself (the source allows a convex `Θ` inside a ball of radius
  `R`).
* The low-scoring ball `B(θ°, r)` is required to lie in `Θ`. The paper checks this in its use, and
  the proof of Lemma 4.7 needs the inner ball inside `K₁⁽ᵗ⁾ ⊆ Θ`.
* `ε < 1/2` (Lemma 4.5).
* The public parameters `D, B, ε, r, ρ` are computable from the public input in polynomial time.
* Data sets are lists of records under replace-one adjacency, the adjacency of the source.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace SparseMean.Bit

open Encoding

/-! ### HKMN23, Theorem 4.1 -/

/-- Replace-one adjacency of lists of records: same length, equal outside one position. -/
def ReplaceOne {ρ : Type} (Y Y' : List ρ) : Prop :=
  Y.length = Y'.length ∧ ∃ j : ℕ, ∀ i : ℕ, i ≠ j → Y[i]? = Y'[i]?

/-- The point of `ℝ^D` with coordinates `θ.getD j 0`. -/
def vecOfList (D : ℕ) (θ : List ℚ) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 fun j => (θ.getD j 0 : ℝ)

/-- `θ` is a point of the grid `γ ℤ^D`, written as a list of length `D`. -/
def OnGrid (D : ℕ) (γ : ℚ) (θ : List ℚ) : Prop :=
  θ.length = D ∧ ∀ q ∈ θ, ∃ z : ℤ, q = z * γ

/-- A score in the sense of `thm:hkmn-pure`, with its public parameters as functions of the
public input `p : P`: the dimension `D`, the bound `B` on the score, the privacy parameter `ε`,
the inner radius `r` and the outer radius `ρ`, with `Θ = B(0, ρ)`. -/
structure HKMNScore (P Rec : Type) where
  dim : P → ℕ
  bound : P → ℕ
  eps : P → ℚ
  rIn : P → ℚ
  rOut : P → ℚ
  score : (p : P) → List Rec → EuclideanSpace ℝ (Fin (dim p)) → ℝ

/-- The encoded input `(p, Y)` of a score's machines: the public input, framed, then the list of
records. -/
def encSIn {P Rec : Type} (encP : P ↪ List Bool) (encR : Rec ↪ List Bool) :
    P × List Rec ↪ List Bool :=
  encPair encP (encList encR)

namespace HKMNScore

variable {P Rec : Type} (I : HKMNScore P Rec) (encP : P ↪ List Bool) (encR : Rec ↪ List Bool)

/-- `Θ = B(0, ρ)`. -/
def Theta (p : P) : Set (EuclideanSpace ℝ (Fin (I.dim p))) := Metric.closedBall 0 (I.rOut p)

/-- The size `B + D + ⌈log₂(ρ / r)⌉` of the public parameters. -/
def size (p : P) : ℕ := I.bound p + I.dim p + Nat.clog 2 ⌈(I.rOut p / I.rIn p : ℚ)⌉₊

/-- The hypotheses of `thm:hkmn-pure` with the polynomial bounds `K (· + 1)^E`. -/
structure Hyp (K E : ℕ) : Prop where
  /-- `ε ∈ (0, 1/2)` (Lemma 4.5), `r ∈ (0, 1)` and `ρ > 1`. -/
  params : ∀ p, 0 < I.eps p ∧ I.eps p < 1 / 2 ∧ 0 < I.rIn p ∧ I.rIn p < 1 ∧ 1 < I.rOut p
  /-- The parameters are computable from the public input. -/
  comp_dim : Turing.MultiTapeTM.ComputableInTimeAndSpace I.dim encP encNat
    (fun p => K * ((encP p).length + 1) ^ E) (fun p => K * ((encP p).length + 1) ^ E)
  comp_bound : Turing.MultiTapeTM.ComputableInTimeAndSpace I.bound encP encNat
    (fun p => K * ((encP p).length + 1) ^ E) (fun p => K * ((encP p).length + 1) ^ E)
  comp_eps : Turing.MultiTapeTM.ComputableInTimeAndSpace I.eps encP encRat
    (fun p => K * ((encP p).length + 1) ^ E) (fun p => K * ((encP p).length + 1) ^ E)
  comp_rIn : Turing.MultiTapeTM.ComputableInTimeAndSpace I.rIn encP encRat
    (fun p => K * ((encP p).length + 1) ^ E) (fun p => K * ((encP p).length + 1) ^ E)
  comp_rOut : Turing.MultiTapeTM.ComputableInTimeAndSpace I.rOut encP encRat
    (fun p => K * ((encP p).length + 1) ^ E) (fun p => K * ((encP p).length + 1) ^ E)
  /-- `σ ∈ [0, B]` on `Θ`. -/
  range : ∀ p Y, ∀ θ ∈ I.Theta p, 0 ≤ I.score p Y θ ∧ I.score p Y θ ≤ I.bound p
  /-- (1) Sensitivity `1` in the data set. -/
  sens : ∀ p Y Y', ReplaceOne Y Y' → ∀ θ ∈ I.Theta p, |I.score p Y θ - I.score p Y' θ| ≤ 1
  /-- (2) Quasi-convexity in `θ`. -/
  qconv : ∀ p Y, ∀ θ₁ ∈ I.Theta p, ∀ θ₂ ∈ I.Theta p, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    I.score p Y (t • θ₁ + (1 - t) • θ₂) ≤ max (I.score p Y θ₁) (I.score p Y θ₂)
  /-- (3) An evaluator: on `((p, Y), (θ, γ))` with `θ ∈ Θ ∩ ℚ^D` and `γ > 0`, a rational within
  `γ` of `σ(θ, Y)`, within `K (|(p, Y, θ, γ)| + size + 1)^E` steps on every input. -/
  eval : ∃ Ev : (P × List Rec) × (List ℚ × ℚ) → ℚ,
    Turing.MultiTapeTM.ComputableInTimeAndSpace Ev
      (encPair (encSIn encP encR) (encPair (encList encRat) encRat)) encRat
      (fun a => K * ((encPair (encSIn encP encR) (encPair (encList encRat) encRat) a).length +
        I.size a.1.1 + 1) ^ E)
      (fun a => K * ((encPair (encSIn encP encR) (encPair (encList encRat) encRat) a).length +
        I.size a.1.1 + 1) ^ E) ∧
    ∀ p Y (θ : List ℚ) (γ : ℚ), θ.length = I.dim p → vecOfList (I.dim p) θ ∈ I.Theta p →
      0 < γ → |(Ev ((p, Y), (θ, γ)) : ℝ) - I.score p Y (vecOfList (I.dim p) θ)| ≤ γ
  /-- (4) A low-scoring ball: a center `θ°` with `B(θ°, r) ⊆ Θ` on which
  `σ ≤ inf_Θ σ + 1`, within `K (|(p, Y)| + size + 1)^E` steps. -/
  lowBall : ∃ Lo : P × List Rec → List ℚ,
    Turing.MultiTapeTM.ComputableInTimeAndSpace Lo (encSIn encP encR) (encList encRat)
      (fun a => K * ((encSIn encP encR a).length + I.size a.1 + 1) ^ E)
      (fun a => K * ((encSIn encP encR a).length + I.size a.1 + 1) ^ E) ∧
    ∀ p Y, (Lo (p, Y)).length = I.dim p ∧
      Metric.closedBall (vecOfList (I.dim p) (Lo (p, Y))) (I.rIn p) ⊆ I.Theta p ∧
      ∀ θ ∈ Metric.closedBall (vecOfList (I.dim p) (Lo (p, Y))) (I.rIn p),
        I.score p Y θ ≤ sInf (I.score p Y '' I.Theta p) + 1

/-- The inputs of the sampler with exactly `coins x` coins. -/
abbrev CoinIn (coins : P × List Rec → ℕ) : Type :=
  {xr : (P × List Rec) × List Bool // xr.2.length = coins xr.1}

/-- The output law of the sampler on `x`: `S` applied to `coins x` fair coins. -/
def lawOf (S : (P × List Rec) × List Bool → List ℚ) (coins : P × List Rec → ℕ)
    (x : P × List Rec) : PMF (List ℚ) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin (coins x) → Bool)).map
    fun r => S (x, List.ofFn r)

/-- The weight `e^{-ε σ(θ, Y)}` of a grid point. -/
def weight (p : P) (Y : List Rec) (θ : List ℚ) : ℝ :=
  Real.exp (-(I.eps p : ℝ) * I.score p Y (vecOfList (I.dim p) θ))

/-- The normalizer `Z = ∑_{θ ∈ γ ℤ^D ∩ Θ} e^{-ε σ(θ, Y)}`. -/
def normalizer (p : P) (Y : List Rec) (γ : ℚ) : ℝ :=
  ∑' θ : {θ : List ℚ // OnGrid (I.dim p) γ θ ∧ vecOfList (I.dim p) θ ∈ I.Theta p},
    I.weight p Y θ.1

/-- The conclusion of `thm:hkmn-pure` with privacy constant `Cp` and exponent `F`: a sampler
`S` with coin count `coins`, within `K' (|(p, Y)| + size + ⌈1/ε⌉ + 1)^F` steps, the coin count
itself computed within the same bound (our reading, see the header), and a grid spacing
`γ₅ > 0` with `2 D³ γ₅ ≤ r`, depending on the public input only, such that every output is a point of `γ₅ ℤ^D ∩ Θ`,
and every such point has probability within `e^{±Cp ε}` of `e^{-ε σ(θ, Y)} / Z`. -/
def Concl (Cp : ℝ) (F : ℕ) : Prop :=
  ∃ (S : (P × List Rec) × List Bool → List ℚ) (coins : P × List Rec → ℕ) (K' : ℕ)
    (γ₅ : P → ℚ),
    (∀ x, coins x ≤ K' * ((encSIn encP encR x).length + I.size x.1 +
      ⌈(1 / I.eps x.1 : ℚ)⌉₊ + 1) ^ F) ∧
    Turing.MultiTapeTM.ComputableInTimeAndSpace (fun a : CoinIn coins => S a.1)
      ((Function.Embedding.subtype _).trans (encPair (encSIn encP encR) encBits))
      (encList encRat)
      (fun a => K' * ((encSIn encP encR a.1.1).length + I.size a.1.1.1 +
        ⌈(1 / I.eps a.1.1.1 : ℚ)⌉₊ + 1) ^ F)
      (fun a => K' * ((encSIn encP encR a.1.1).length + I.size a.1.1.1 +
        ⌈(1 / I.eps a.1.1.1 : ℚ)⌉₊ + 1) ^ F) ∧
    Turing.MultiTapeTM.ComputableInTimeAndSpace coins (encSIn encP encR) encNat
      (fun x => K' * ((encSIn encP encR x).length + I.size x.1 + ⌈(1 / I.eps x.1 : ℚ)⌉₊ + 1) ^ F)
      (fun x => K' * ((encSIn encP encR x).length + I.size x.1 + ⌈(1 / I.eps x.1 : ℚ)⌉₊ + 1) ^ F) ∧
    (∀ p, 0 < γ₅ p ∧ 2 * (I.dim p : ℚ) ^ 3 * γ₅ p ≤ I.rIn p) ∧
    ∀ p Y,
      (∀ θ ∈ (lawOf S coins (p, Y)).support,
        OnGrid (I.dim p) (γ₅ p) θ ∧ vecOfList (I.dim p) θ ∈ I.Theta p) ∧
      ∀ θ : List ℚ, OnGrid (I.dim p) (γ₅ p) θ → vecOfList (I.dim p) θ ∈ I.Theta p →
        ENNReal.ofReal (Real.exp (-(Cp * I.eps p)) * I.weight p Y θ /
            I.normalizer p Y (γ₅ p)) ≤ lawOf S coins (p, Y) θ ∧
          lawOf S coins (p, Y) θ ≤ ENNReal.ofReal (Real.exp (Cp * I.eps p) * I.weight p Y θ /
            I.normalizer p Y (γ₅ p))

end HKMNScore

/-- **[HKMN23, Theorem 4.1]**, efficiency and privacy part (`thm:hkmn-pure`,
`sections/sampling/main.tex` line 174), for Turing machines. There are an absolute constant
`Cp` and a function `F` of the exponent such that every score satisfying the hypotheses with
bounds `K (· + 1)^E` has a sampler satisfying the conclusion with exponent `F E`. A cited result;
an explicit hypothesis here. -/
def HKMNPure : Prop :=
  ∃ (Cp : ℝ) (F : ℕ → ℕ), 0 < Cp ∧
    ∀ (P Rec : Type) (encP : P ↪ List Bool) (encR : Rec ↪ List Bool) (I : HKMNScore P Rec)
      (K E : ℕ), I.Hyp encP encR K E → I.Concl encP encR Cp (F E)

end SparseMean.Bit
