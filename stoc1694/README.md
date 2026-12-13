# Lean formalization of Theorem 8.1

This folder contains a Lean 4 proof of Theorem 8.1 of *Pure privacy for structured problems in
polynomial time* (private weak recovery above the Kesten–Stigum threshold), conditional on seven
published results that are stated as explicit hypotheses.

At commit `2e542b4`, the `Solutions/` directory contained 239 Lean modules totaling about
75,000 lines. The review starts with the theorem statement and the seven hypothesis definitions.
Lean checks the derivation from those hypotheses.

## What is proved

`PurePrivacy1694.theorem8_1_seven` in `Solutions/KSTheorem81Seven.lean`:

> Let ε > 0, 0 < γ < 1 and dγ² > 1, and assume the seven cited results below. Then there exist a
> randomized algorithm `A` with polynomial bit-time and polynomially many fair random bits,
> constants c₀, c₁ > 0 and an integer n₀ ≥ d(1+γ) such that
>
> 1. on every n-vertex graph and for every outcome of its random bits, `A` outputs exactly n labels;
> 2. `A` is pure ε-edge-private on all graphs of every size n;
> 3. for every even n ≥ n₀ and every balanced labelling x, on G ~ SBM(d, γ, x) the output has
>    absolute overlap at least c₀ with x, except with probability at most exp(−c₁ n) over the graph
>    and the random bits.

The algorithm, the constants and its polynomial bounds may depend on d, γ, ε.

## What is assumed

| Hypothesis in Lean | Source | Form |
|---|---|---|
| `KSMain.WalkWitness` | [MRW24, Algorithm 4.1, Lemmas 5.11 and 5.14] | compared with the source; the proof of Lemma 5.14 needs the repair in the footnote to Lemma 8.6, and its conclusion is unchanged |
| `KSMain.BetheHessianInertia` | [BLM18, Theorem 4] with [MRW24, Lemma 5.4] | compared with the source |
| `KSMain.RandomSignRIP` | [CP11, Theorem 2.3] | compared with the 2009 preprint |
| `Cited.PrekopaMarginal` | [LV07, Theorem 5.1] | printed statement with added regularity |
| `Cited.LV07Isoperimetry` | [LV07, Theorem 2.5] | restricted to bounded support |
| `Cited.GLSWeakOptimization` | [GLS93, Corollary (4.2.7)] | restated in the cost model below |
| `Cited.LVVolume` | [LV06, Theorem 1.1]; see also [DFK91] | restated in the cost model below |

These seven propositions are explicit parameters of the final theorem. The library also proves
the mixing input [LV07, Lemma 9.1] in `Solutions/LV07MixingProof.lean`. The earlier
`theorem8_1` in `Solutions/KSTheorem81Final.lean` has that input as an eighth parameter.

## What "polynomial time" means here

`PolyBit` (in `Solutions/PolyBit.lean`) is an inductively defined
class of functions on bit strings: a few linear-time base functions, closed under pairing,
composition, case distinction and iteration for polynomially many rounds with polynomially bounded
intermediate strings. A randomized algorithm (`RandAlg`) is one such function applied to the input
and a tape of polynomially many fair bits. The manuscript gives a separate mathematical proof of the
Turing-machine characterization in `sections/sampling/lean_formalization.tex`. The Lean
result uses `PolyBit` directly.

## How to read it

References in the Lean sources to the submitted paper’s Appendix A and printed pages use the numbering at commit `eb5d2dfe336fb1b231abd0763ef75e45835031fc`.

These files contain the cost model, the theorem statement and the hypothesis definitions.

| File | What to check |
|---|---|
| `Solutions/PolyBit.lean` | the cost model and `RandAlg` |
| `Solutions/KSMainStatement.lean` | graphs, edge adjacency, `PureDP`, the SBM, the encoding, overlap, and the statement `WeakRecoveryAboveKS` |
| `Solutions/KSLemma8_6Forms.lean` | the two spectral hypotheses |
| `Solutions/CitedAnalysis.lean` | Prékopa, isoperimetry, and the mixing statement |
| `Solutions/CitedAlgorithms.lean` | the two algorithmic hypotheses and their encodings |
| `Solutions/KSTheorem81Seven.lean` | the final theorem: its hypotheses are exactly the seven above |

The proof is organized in three layers.

| Layer | Content | Main files |
|---|---|---|
| Law level | privacy and utility of the output law, in real arithmetic | `KSCertificate*`, `KSLemma8_13`, `KSLemma8_14`, `KSLocalization`, `KSPrivacyComparisons`, `KSUtility`, `BallWalkMixing`, `KSCachedField`, `KSWeakRecoveryLawGen` |
| Finite randomness | Algorithm A.37 as a function of a tape of fair bits, and the proof that its law is the law-level object | `KSDyadicCoins`, `KSFiniteSources`, `KSWalkSimulation`, `KSReferenceSimulation`, `KSA35`, `KSAlgorithmLaw`, `KSA37Run` |
| Cost | one `RandAlg` equal to that function on every graph and tape | `Poly*` (arithmetic, elimination, evaluators), `KSRunTape`, `KSRunWalk`, `KSRunAssembly`, `KSA24*`, `KSA27*`, `KSA28*` |

`Solutions/KSTheorem81.lean` joins the layers: it proves the theorem from five named contracts
(computing the certificate matrix, Lemma A.24, Lemma A.28, the rational evaluators, the full run),
and the files `PolyContract*`, `KSContractA24`, `KSContractA28`, `KSRunAssembly` discharge them.

`THEOREM_8_1_MAP.md` maps the statements on the proof path to Theorem 8.1 to their Lean counterparts.
`README.txt` is the working log. `A28_FIT.md` explains how the volume result is used.

## How to check it yourself

The project pins Lean 4.33.1 in `lean-toolchain` and Mathlib in `lakefile.lean`. Run the
commands below from `formalization/stoc1694`.

```sh
lake exe cache get
lake build Solutions.KSTheorem81Seven
```

Inspect the theorem type and its logical axioms with:

```sh
lake env lean --stdin <<'EOF'
import Solutions.KSTheorem81Seven
open PurePrivacy1694
#check @theorem8_1_seven
#print axioms theorem8_1_seven
EOF
```

The audit reports only `propext`, `Classical.choice` and `Quot.sound`.
`lake build` builds the full library imported by `Solutions.lean`.

## Lemma 4.1 and Theorem 7.1

`Solutions/Lemma41.lean` proves privacy amplification and the utility bound
for the explicit smoothing-and-flattening map on probability measures.
It also proves the exponential-flattening corollary. There are no cited hypotheses.

`Solutions/SBMPartialFinal.lean` proves partial recovery for every planted
labeling in the Bernoulli SBM domain. It gives pure edge privacy on every graph
and one polynomial-bit algorithm per privacy budget, with the reciprocal
working accuracy in unary. The four cited hypotheses and the differences from
the manuscript are recorded in `THEOREM_7_1_STATEMENT.md`. In particular,
the Bernoulli domain bound `d(1+γ) ≤ n` appears in the submitted version.

Run `./accept_lemma4_1_theorem7_1.sh --all` to build the full library and
check both exact statements and their logical axioms.

## Where the Lean text departs from the paper

- The hypothesis d > 0 follows from dγ² > 1 and is derived in the proof.
- Lemma 8.6 is split into its two published inputs so that the parameter t can be rational.
- Choices the paper leaves open are fixed: the bit layout of the sketch, the cache value 0 outside
  the key cube, a concrete walk length, a graph-independent output below n₀.
- Where Appendix A.4.2 and A.4.5–A.4.7 give different constants, the Lean text follows A.4.5–A.4.7.

## Who wrote it

The Lean code was written by OpenAI Codex and Anthropic Claude under the authors' direction.
Commit messages record which files each wrote.
