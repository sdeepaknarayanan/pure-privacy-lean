# Privacy tools and stochastic block models

This package covers Appendix A.2–A.4 of *Pure privacy for structured problems in polynomial time*. Run `./verify.sh --stoc1694` from the [repository root](../README.md) to build these targets and inspect the axioms of all six declarations. Run individual Lake commands from this directory with the toolchain in [lean-toolchain](lean-toolchain).

All names below are in `PurePrivacy1694`.

| Result | Statement | Proof | Guide |
|---|---|---|---|
| Lemma 4.1, amplification | [Lemma41Statement](Solutions/Lemma41Statement.lean) | [`lemma4_1` and `lemma4_1_exponential`](Solutions/Lemma41.lean) | [Law and constants](LEMMA_4_1_STATEMENT.md) |
| Lemma 5.1, privacy extension | [PrivacyExtension](Solutions/PrivacyExtension.lean) | [`lemma_5_1`](Solutions/PrivacyExtension.lean) | [Type check](Solutions/PrivacyExtensionAudit.lean) |
| Theorem 7.1, partial recovery | [SBMPartialStatement](Solutions/SBMPartialStatement.lean) | [`theorem7_1`](Solutions/SBMPartialFinal.lean) | [Algorithm and assumptions](THEOREM_7_1_STATEMENT.md) |
| Theorem 1.1, weak recovery | [KSMainStatement](Solutions/KSMainStatement.lean) | [`theorem8_1_seven`](Solutions/KSTheorem81Seven.lean) | [Proof and assumptions](THEOREM_8_1_MAP.md) |
| Theorem 8.1, constant privacy | [KSTheorem82](Solutions/KSTheorem82.lean) | [`theorem8_2`](Solutions/KSTheorem82.lean) | [Specialization](THEOREM_8_1_MAP.md) |

The [bit model](Solutions/PolyBit.lean) starts with six operations on strings and closes them under pairing, composition, case analysis and bounded iteration. A `RandAlg` applies a `PolyBit` function to the input and a polynomial-length tape of fair bits. Appendix A.8 proves the Turing-machine characterization on paper.

The module and declaration names are stable. For instance, `KSLemma8_6Forms` contains the two spectral hypotheses used in Lemma 8.22. The proof guides index internal construction steps (`A16`, `A37`, etc.) and formulas separately from the current manuscript numbers.
