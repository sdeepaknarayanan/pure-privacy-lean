# Pure privacy for structured problems in polynomial time

Lean 4 proofs accompanying Appendix A of the arXiv version of the paper (for the STOC 2027 submission numbering, see [README_STOC.md](README_STOC.md)). The two Lake packages contain **828 Lean files** (211,859 lines). The results below concern probability laws, randomized bit algorithms, and multitape Turing machines with fair coins. The last column lists mathematical inputs and assumed algorithmic guarantees. Lean checks the implications from those hypotheses.

## Reproducing the verification

Install [elan](https://github.com/leanprover/elan), Git, Bash, and Python 3. From this directory run

```sh
./verify.sh --all
```

The first build needs network access for the pinned toolchains, dependencies, and available build caches. The script runs `lake exe cache get` for the SBM project. The second project configures Lake artifact caches in its [lakefile](sos/lakefile.toml). The two projects use different versions of Lean. Run individual Lake commands from the appropriate package directory.

| Command | Checks |
|---|---|
| `./verify.sh --audit-only` | Scan Lean sources in both packages for placeholders, axiom declarations and selected unsafe constructs |
| `./verify.sh --sbm` | Scan both packages, build the privacy and SBM targets, inspect 6 declarations |
| `./verify.sh --sos` | Scan both packages, build MaxCut, SparseMean and ListDecoding, inspect 11 declarations |
| `./verify.sh --all` | Run the scan and both sets of builds and axiom checks |

[verify.sh](verify.sh) prints the dependencies of each of the 17 declarations with `#print axioms` and checks them against `propext`, `Classical.choice` and `Quot.sound`. Explicit assumptions appear in the **type** of a theorem. To inspect both the type and the axioms, for example, run this after the build.

```sh
cd sbm
lake env lean --stdin <<'EOF'
import Solutions.KSTheorem81Seven
#check @PurePrivacy1694.theorem8_1_seven
#print axioms PurePrivacy1694.theorem8_1_seven
EOF
```

## Results and proof files

The first column gives the current arXiv manuscript numbers, with the corresponding STOC 2027 submission numbers in parentheses (see also [README_STOC.md](README_STOC.md)). Declaration names and filenames follow the STOC 2027 numbering for compatibility (in particular, `theorem8_1_seven` corresponds to Theorem 1.1 / STOC Theorem 8.1, `theorem8_2` to Theorem 8.2 / STOC Theorem 8.2, and `theorem11_58` to Theorem 11.46 / STOC Theorem 11.58).

### [sbm](sbm/) · Lean v4.33.1 · 336 files

All declarations in this table have namespace `PurePrivacy1694`.

| Paper | Declaration and proof | Hypotheses |
|---|---|---|
| Lemma 4.1 · A.2 (STOC: Lemma 4.1) | [`lemma4_1` and `lemma4_1_exponential`](sbm/Solutions/Lemma41.lean) | None |
| Lemma 5.1 · A.2 (STOC: Lemma 5.1) | [`lemma_5_1`](sbm/Solutions/PrivacyExtension.lean) | None |
| Theorem 7.1 · A.3 (STOC: Theorem 7.1) | [`theorem7_1`](sbm/Solutions/SBMPartialFinal.lean) | GLS93, CP11, FNT12, Pis11 |
| Theorem 1.1 · Section 8, A.4 (STOC: Theorem 8.1) | [`theorem8_1_seven`](sbm/Solutions/KSTheorem81Seven.lean) | MRW24, BLM18, CP11, two LV07 inputs, GLS93, LV06 |
| Theorem 8.2 · A.4 (STOC: Theorem 8.2) | [`theorem8_2`](sbm/Solutions/KSTheorem82.lean) | Same seven inputs, specializing Theorem 1.1 to ε = 1 |

The two general tools concern probability laws. The SBM algorithms use [`PolyBit` and `RandAlg`](sbm/Solutions/PolyBit.lean). Appendix A.8 proves their equivalence with polynomial-time Turing machines on paper. [Theorem 7.1](sbm/THEOREM_7_1_STATEMENT.md) has a machine for each fixed ε in Lean. Appendix A.3 gives the separate uniform running-time argument with a dyadic privacy input. The constant-privacy corollary establishes the guarantee of Section 8.1 using the general construction of Section 8.2.

See the [package guide](sbm/README.md), [amplification statement](sbm/LEMMA_4_1_STATEMENT.md), [partial recovery proof](sbm/THEOREM_7_1_STATEMENT.md), [weak recovery proof](sbm/THEOREM_8_1_MAP.md), and [volume oracle](sbm/A28_FIT.md).

### [sos](sos/) · Lean v4.37.0-rc1 · 492 files

This package uses CSLib multitape machines and the verified [sum-of-squares solver](https://github.com/raresbuhai/sos-lean). Resource bounds apply to the encoded inputs and prescribed coin lengths in each statement.

| Paper | Declaration and proof | Hypotheses |
|---|---|---|
| Theorem 9.1 · A.5 (STOC: Theorem 9.1) | [`MaxCut.theorem9_1`](sos/MaxCut/Theorem91.lean) | Weighted Poincaré and random-sign RIP |
| Theorem 10.1 · A.6, ideal law (STOC: Theorem 10.1) | [`SparseMean.theorem10_1`](sos/SparseMean/Robust/Sound.lean) | Gaussian resilience and sparse RIP |
| Theorem 10.1 · A.6, bit model (STOC: Theorem 10.1) | [`SparseMean.theorem10_1_bit` and `theorem10_1_bit_publicSketch`](sos/SparseMean/Theorem10_1_bit.lean) | HKMN score sampler, `GaussianCore`, sparse RIP |
| Theorems 11.6, 11.7, 11.46 · A.7 (STOC: Theorems 11.6, 11.7, 11.58) | [`ListDecoding.theorem11_6`, `theorem11_7` and `theorem11_58`](sos/ListDecoding/MainTheorems.lean) | Random-sign RIP, matrix concentration, private DensestBall, convex-body sampling and counting |
| Distributional consequences · A.7 (STOC: Corollaries 11.8, 11.9 & §11.1) | [`ListDecoding.corollaryA` through `corollaryD`](sos/ListDecoding/Theorems.lean) | As above, plus empirical moments, stability or certifiability as specified in the [statement map](sos/STATEMENT_NOTES.md) |

- **MaxCut.** Read the [specification](sos/MaxCut/Statement.lean) and the comparison with Algorithm 9.6 in the [final proof](sos/MaxCut/Theorem91.lean).
- **Sparse mean.** The [bit theorems](sos/SparseMean/README.md) assume the probabilistic part of Lemma 10.21 through the minimax step ([`GaussianCore`](sos/SparseMean/GaussianCore.lean)). Lean constructs the degree-four certificate. Appendix A.6 bounds the length of the records of real observations on paper.
- **List decoding.** For even $t\ge4$, the [formal sample condition](sos/ListDecoding/Statement.lean) uses $r^t$ in the block size. Section 11.9.1 proves the sharper $r^{t/2}$ bound. For $t=2$ both use $r$. The finite program reads rational inputs and charges for their encoded length. Section 11.9.4 proves attainment of the ideal score on paper.
- **Oracle algorithms.** The finite-bit formulations of the cited algorithms are explicit hypotheses. See [SBM](sbm/Solutions/CitedAlgorithms.lean), [sparse mean](sos/SparseMean/Bit/Cited.lean), and [list decoding](sos/ListDecoding/Cited.lean). The two packages have separate copies of the grid sampler and finite privacy tools under `Solutions/`.

## Authorship

OpenAI Codex and Anthropic Claude Code produced the Lean developments under the authors' direction, as described in the paper's AI methodology section.

## External Hypotheses Reference List

- **[BDDW08]** R. Baraniuk, M. Davenport, R. DeVore, M. Wakin, *A simple proof of the restricted isometry property for random matrices*, Constructive Approximation 28(3), 2008 (Theorem 5.2).
- **[BLM18]** C. Bordenave, M. Lelarge, L. Massoulié, *Nonbacktracking spectrum of random graphs: community detection and nonregular Ramanujan graphs*, Annals of Probability 46(1), 2018 (Theorem 4).
- **[CP11]** E. J. Candès, Y. Plan, *Tight oracle inequalities for low-rank matrix recovery from a minimal number of noisy random measurements*, IEEE Trans. Information Theory 57(4), 2011 (Theorem 2.3).
- **[DHPT24]** I. Diakonikolas, S. B. Hopkins, A. Pensia, S. Tiegel, *SoS certifiability of subgaussian distributions and its algorithmic applications*, 2024 (Theorem 1.6 and used only in `ListDecoding.corollaryD`).
- **[DKP20]** I. Diakonikolas, D. M. Kane, A. Pensia, *Outlier robust mean estimation with subgaussian rates via stability*, NeurIPS 2020 (Definition 1.2, Theorem 1.4 and used only in `ListDecoding.corollaryB`).
- **[FNT12]** V. Ferone, C. Nitsch, C. Trombetti, *A remark on optimal weighted Poincaré inequalities for convex domains*, Atti Accad. Naz. Lincei Rend. Lincei Mat. Appl. 23(4), 2012 (Theorem 1.1).
- **[GKM20]** B. Ghazi, R. Kumar, P. Manurangsi, *Differentially private clustering: tight approximation ratios*, NeurIPS 2020 (Theorem 62, finite-bit fair-coin contract for private densest ball).
- **[GLS93]** M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*, Springer, 1993 (Corollary 4.2.7, weak optimization from weak separation).
- **[GN10]** D. Gross, V. Nesme, *Note on sampling without replacing from a finite collection of matrices*, 2010 (Section D).
- **[HKMN23]** S. B. Hopkins, G. Kamath, M. Majid, S. Narayanan, *Robustness implies privacy in statistical estimation*, STOC 2023 (Theorem 4.1, Definition 4.3 and Lemmas 4.4–4.5, 4.7, used in the finite-bit sampling and counting hypotheses).
- **[HL18]** S. B. Hopkins, J. Li, *Mixture models, robustness, and sum of squares proofs*, STOC 2018 (Lemma 4.1 and used in `ListDecoding.corollaryA`, `corollaryC`, `corollaryD`).
- **[LV06]** L. Lovász, S. Vempala, *Simulated annealing in convex bodies and an $O^*(n^4)$ volume algorithm*, JCSS 72(2), 2006 (Theorem 1.1).
- **[LV07]** L. Lovász, S. Vempala, *The geometry of logconcave functions and sampling algorithms*, Random Structures & Algorithms 30(3), 2007 (Theorem 2.5 isoperimetry on bounded support; Theorem 5.1 Prékopa marginal). [LV07MixingProof.lean](sbm/Solutions/LV07MixingProof.lean) proves the mixing input used in `theorem8_1_seven`.
- **[MRW24]** S. Mohanty, P. Raghavendra, J. Wu, *Robust recovery for stochastic block models, simplified and generalized*, STOC 2024 (Algorithm 4.1, Lemmas 5.4, 5.11, 5.14).
- **[Pis11]** G. Pisier, *Grothendieck's theorem, past and present*, Bull. AMS 49(2), 2012.
- **[Tro12]** J. A. Tropp, *User-friendly tail bounds for sums of random matrices*, Found. Comput. Math. 12(4), 2012 (Theorems 1.3–1.4).
