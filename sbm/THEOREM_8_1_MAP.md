# Weak recovery above the Kesten–Stigum threshold

Theorem 1.1 is the general guarantee proved in Section 8.2. Theorem 8.2 is the constant-privacy result in Section 8.1. Appendix A.4 describes the finite algorithm. The names `theorem8_1_seven` and `theorem8_2` retain the earlier numbering.

## What is proved

`PurePrivacy1694.theorem8_1_seven` in [`KSTheorem81Seven.lean`](Solutions/KSTheorem81Seven.lean):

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
| `KSMain.WalkWitness` | [MRW24, Algorithm 4.1, Lemmas 5.11 and 5.14] | uses the conclusion of Lemma 5.14 with the proof correction discussed in Lemma 8.22 |
| `KSMain.BetheHessianInertia` | [BLM18, Theorem 4] with [MRW24, Lemma 5.4] | compared with the source |
| `KSMain.RandomSignRIP` | [CP11, Theorem 2.3] | compared with the 2009 preprint |
| `Cited.PrekopaMarginal` | [LV07, Theorem 5.1] | printed statement with added regularity |
| `Cited.LV07Isoperimetry` | [LV07, Theorem 2.5] | restricted to bounded support |
| `Cited.GLSWeakOptimization` | [GLS93, Corollary (4.2.7)] | restated in the cost model below |
| `Cited.LVVolume` | [LV06, Theorem 1.1] and [DFK91] | restated in the cost model below |

These seven propositions are explicit parameters of the final theorem. The library also proves
the mixing input [LV07, Lemma 9.1] in [`LV07MixingProof.lean`](Solutions/LV07MixingProof.lean). The earlier
`theorem8_1` in [`KSTheorem81Final.lean`](Solutions/KSTheorem81Final.lean) has that input as an eighth parameter.

[`KSTheorem82`](Solutions/KSTheorem82.lean) applies the general result at $\varepsilon=1$ to get `PurePrivacy1694.theorem8_2`. This checks the guarantee via the general construction. The alternative proof in Section 8.1 is separate.

## Reading the proof

Start with [`KSMainStatement`](Solutions/KSMainStatement.lean) for `WeakRecoveryAboveKS`, adjacency, the SBM and overlap. See [`KSLemma8_6Forms`](Solutions/KSLemma8_6Forms.lean) for the two spectral inputs, [`CitedAnalysis`](Solutions/CitedAnalysis.lean) for the log-concavity inputs, and [`CitedAlgorithms`](Solutions/CitedAlgorithms.lean) for the bit-level oracle contracts. The proof of mixing is in [`LV07MixingProof`](Solutions/LV07MixingProof.lean).

The five contracts in [`KSTheorem81`](Solutions/KSTheorem81.lean) separate the law from the implementation. [`PolyContractCertQ`](Solutions/PolyContractCertQ.lean) computes the graph certificate. [`KSContractA24`](Solutions/KSContractA24.lean) and [`KSContractA28`](Solutions/KSContractA28.lean) implement the optimization and integration oracles. [`PolyContractEvaluators`](Solutions/PolyContractEvaluators.lean) supplies rational evaluations and coins. [`KSRunAssembly`](Solutions/KSRunAssembly.lean) identifies the resulting `RandAlg` with the tape function. [`KSTheorem81Final`](Solutions/KSTheorem81Final.lean) assembles these proofs and [`KSTheorem81Seven`](Solutions/KSTheorem81Seven.lean) discharges the mixing input.

### From a graph to a private labeling

| Paper | Proof in Lean |
|---|---|
| Lemmas 6.29 and 8.4 | [`KSRoundingProbability`](Solutions/KSRoundingProbability.lean) proves the clipped rounding tail. [`KSSparseConcentration`](Solutions/KSSparseConcentration.lean) controls a function of independent edges using its sensitivity. |
| Proposition 8.3 and Lemmas 8.22–8.25 | [`KSLemma8_6Rational`](Solutions/KSLemma8_6Rational.lean), [`KSLocalBounds`](Solutions/KSLocalBounds.lean), [`KSBalancedWitness`](Solutions/KSBalancedWitness.lean), [`KSCrossTerm`](Solutions/KSCrossTerm.lean) and [`KSPivot`](Solutions/KSPivot.lean) turn the spectral inputs into the certificate. [`KSCertificate`](Solutions/KSCertificate.lean) treats all graphs and [`KSCertificateProbability`](Solutions/KSCertificateProbability.lean) treats the planted graph. |
| Lemmas 8.5–8.7 | [`KSCertifiedDirection`](Solutions/KSCertifiedDirection.lean), [`KSUsefulGraph`](Solutions/KSUsefulGraph.lean), [`KSLatentScore`](Solutions/KSLatentScore.lean) and [`KSLocalization`](Solutions/KSLocalization.lean) connect the SDP gap, planted signal and latent score. |
| Lemmas 8.8 and 8.9 | [`KSLemma8_13`](Solutions/KSLemma8_13.lean) and [`KSLemma8_14`](Solutions/KSLemma8_14.lean) establish the smooth eigenvector and the localized log-concave components. |
| Lemmas 8.10–8.13 | [`KSPrivacyComparisons`](Solutions/KSPrivacyComparisons.lean) compares the powered laws. [`KSUtility`](Solutions/KSUtility.lean) derives the overlap guarantee from Lemma 4.2. |
| Sampling, extension and Algorithm 8.20 | [`KSCachedField`](Solutions/KSCachedField.lean) analyzes the cached sampler. [`KSEnvelopeClose`](Solutions/KSEnvelopeClose.lean) and [`KSAlgorithmLaw`](Solutions/KSAlgorithmLaw.lean) establish the comparison and extension bounds. [`KSPrivacyRepair`](Solutions/KSPrivacyRepair.lean) proves the finite-output repair. |

## Implementation index

In the Lean comments, `A23` through `A37` name intermediate results in the development. Parenthesized tags such as `(E39)` identify formulas within those steps. Current paper references use dotted numbers, such as Appendix A.4.

| Step | Formula tags | Where to look |
|---|---|---|
| A23 | E15–E22 | [`KSCertificateMatrix`](Solutions/KSCertificateMatrix.lean) and [`KSPublicParams`](Solutions/KSPublicParams.lean) give the certificate and public choices for the finite theorem. |
| A24–A25 | E23–E29 | [`KSA24Oracle`](Solutions/KSA24Oracle.lean) constructs rational lower bounds and a near optimizer. [`KSCertifiedDepth`](Solutions/KSCertifiedDepth.lean) bounds the resulting depth estimate. |
| A26–A27 | E30–E33 | [`KSLocalization`](Solutions/KSLocalization.lean) localizes the sketch. [`KSA27Score`](Solutions/KSA27Score.lean) evaluates the score used in the oriented chart. |
| A28 | E34–E38 | [`KSLogIntegral`](Solutions/KSLogIntegral.lean) and [`KSContractA28`](Solutions/KSContractA28.lean) produce a bounded log estimate. See the [volume reduction](A28_FIT.md). |
| A29 | E39–E43 | [`KSCachedField`](Solutions/KSCachedField.lean) analyzes the grid, walk and pointwise comparison for a fixed cache. |
| A30–A32 | E44–E49 | [`KSDyadicCoins`](Solutions/KSDyadicCoins.lean), [`KSFiniteSources`](Solutions/KSFiniteSources.lean) and [`KSBoundaryVolume`](Solutions/KSBoundaryVolume.lean) control coin error, proposals and the boundary layer. |
| A33–A34 | E44–E58 | [`KSWalkSimulation`](Solutions/KSWalkSimulation.lean) and [`KSReferenceSimulation`](Solutions/KSReferenceSimulation.lean) couple the lazy cache and simulated walk to the reference law. |
| A35–A36 | E50–E61 | [`KSA35`](Solutions/KSA35.lean) bounds total variation by $2^{-30n}$. [`KSAlgorithmLaw`](Solutions/KSAlgorithmLaw.lean) implements the repair on canonical labels. |
| A37 | E59–E62 | [`KSA37Run`](Solutions/KSA37Run.lean) and [`KSA37Utility`](Solutions/KSA37Utility.lean) prove the finite algorithm's guarantees. [`KSWeakRecoveryLawGen`](Solutions/KSWeakRecoveryLawGen.lean) supplies the law used by the cost proof. |

The additive simulation error is absorbed by mixing in a uniform canonical labeling. Appendix A.4 gives the repair probability and explains why the privacy guarantee holds on **all** graphs. Only the recovery claim uses the planted distribution.
