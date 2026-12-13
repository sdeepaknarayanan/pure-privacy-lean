# Lean 4 Formalization: *Pure Privacy for Structured Problems in Polynomial Time*

This repository contains the complete Lean 4 formalization accompanying *Pure privacy for structured problems in polynomial time*. Every main theorem of the paper has a formal counterpart verified in Lean 4 with zero `sorry`, `admit`, or custom `axiom` declarations. Every external result cited from the literature enters as an explicit hypothesis parameter in the corresponding theorem signature, and every headline declaration depends only on Lean's three standard axioms (`propext`, `Classical.choice`, and `Quot.sound`).

The development consists of two self-contained Lean 4 packages totaling **828 `.lean` files** and **211,859 lines** of Lean 4 code:

- [`stoc1694/`](stoc1694/) (Lean `v4.33.1`, Mathlib; 336 `.lean` files, 92,372 lines): formalizes the two general privacy tools (Lemmas 4.1 and 5.1) and both stochastic block model recovery theorems (Theorems 7.1 and 8.1) in a self-contained randomized bit model (`PolyBit`/`RandAlg`).
- [`stoc1694-sos/`](stoc1694-sos/) (Lean `v4.37.0-rc1`, `raresbuhai/sos-lean`, `cslib-frontier`, Mathlib; 492 `.lean` files, 119,487 lines): formalizes private MaxCut (Theorem 9.1), private sparse mean estimation (Theorem 10.1), and private list-decodable mean estimation (Theorems 11.6, 11.7, 11.58, and Corollaries A–D) on multitape Turing machines using a verified sum-of-squares solver.

---

## Summary of Verified Results

Every listed declaration compiles cleanly and reports only `propext`, `Classical.choice`, and `Quot.sound` under `#print axioms`. Theorem numbers follow the manuscript's numbering.

| Paper Result | Package | Lean Declaration(s) | Computational Model | External Hypotheses |
|---|---|---|---|---|
| Privacy amplification (Lemma 4.1) | `stoc1694` | `PurePrivacy1694.lemma4_1`, `PurePrivacy1694.lemma4_1_exponential` | Probability laws | None |
| Privacy extension (Lemma 5.1) | `stoc1694` | `PurePrivacy1694.lemma_5_1` | Probability laws | None |
| SBM partial recovery (Theorem 7.1) | `stoc1694` | `PurePrivacy1694.theorem7_1` | Randomized bit model (`PolyBit`/`RandAlg`) | 4 ([GLS93], [CP11], [FNT12], [Pis11]) |
| SBM weak recovery above KS (Theorem 8.1) | `stoc1694` | `PurePrivacy1694.theorem8_1_seven` | Randomized bit model (`PolyBit`/`RandAlg`) | 7 ([MRW24], [BLM18], [CP11], [LV07] ×2, [GLS93], [LV06]) |
| Private MaxCut (Theorem 9.1) | `stoc1694-sos` | `MaxCut.theorem9_1` | Multitape Turing machines (CSLib) | 2 ([FNT12], [CP11]) |
| Private sparse mean estimation (Theorem 10.1) | `stoc1694-sos` | `SparseMean.theorem10_1`, `SparseMean.theorem10_1_bit`, `SparseMean.theorem10_1_bit_publicSketch` | Multitape Turing machines (CSLib) | 2 ([BDDW08], [HKMN23]) + `GaussianCore` (probabilistic part of the regularity lemma) |
| Private list-decodable mean estimation (Theorems 11.6, 11.7, 11.58 & Corollaries A–D) | `stoc1694-sos` | `ListDecoding.theorem11_58`, `ListDecoding.theorem11_6`, `ListDecoding.theorem11_7`, `ListDecoding.corollaryA`–`corollaryD` | Multitape Turing machines (CSLib) | 5 for main theorems ([CP11], [Tro12]/[GN10], [GKM20], [HKMN23] ×2), plus [HL18], [DKP20], [DHPT24] for distributional corollaries A–D |

---

## Repository Layout

```text
.
├── README.md                           # This overview and verification guide
├── verify.sh                           # Standalone static audit, build, and axiom-check script
├── stoc1694/                           # Lean v4.33.1 + Mathlib (336 .lean files, 92,372 lines)
│   ├── lean-toolchain                  # leanprover/lean4:v4.33.1
│   ├── lakefile.lean                   # Pinned Mathlib commit
│   ├── lake-manifest.json
│   ├── Solutions.lean                  # Root library import
│   ├── Solutions/                      # 334 modules (92,360 lines with Solutions.lean)
│   ├── README.md                       # Detailed guide to Theorem 8.1, Lemma 4.1, Theorem 7.1
│   ├── LEMMA_4_1_STATEMENT.md          # Statement audit notes for Lemma 4.1
│   ├── THEOREM_7_1_STATEMENT.md        # Statement and proof map for Theorem 7.1
│   ├── THEOREM_8_1_MAP.md              # Paper-to-Lean map for Theorem 8.1
│   └── A28_FIT.md                      # Volume-oracle fit note for Theorem 8.1
└── stoc1694-sos/                       # Lean v4.37.0-rc1 + sos-lean + CSLib (492 .lean files, 119,487 lines)
    ├── lean-toolchain                  # leanprover/lean4:v4.37.0-rc1
    ├── lakefile.toml                   # Pinned raresbuhai/sos-lean + remote caches
    ├── lake-manifest.json
    ├── MaxCut.lean & MaxCut/           # Theorem 9.1 (71 .lean files, 15,751 lines)
    ├── SparseMean.lean & SparseMean/   # Theorem 10.1 (116 .lean files, 37,765 lines)
    │   ├── README.md                   # Paper-to-Lean map for sparse mean estimation
    │   └── Bit/DEFICIT.md              # Notes on the finite-bit score program
    ├── ListDecoding.lean & ListDecoding/ # Section 11 (270 .lean files, 59,594 lines)
    ├── Solutions.lean & Solutions/     # Shared grid sampler & finite privacy tools (35 .lean files, 6,377 lines)
    └── STATEMENT_NOTES.md              # Frozen statements, rounding wrappers, and boundary checks for Section 11
```

### Why Two Lean Packages?

1. `stoc1694/` was developed on Lean `v4.33.1` with Mathlib and formalizes the randomized bit model `PolyBit`/`RandAlg` from scratch (equivalent to polynomial-time fair-coin multitape Turing machines, as proved in Appendix A of the manuscript).
2. `stoc1694-sos/` targets Lean `v4.37.0-rc1` in order to import [`raresbuhai/sos-lean`](https://github.com/raresbuhai/sos-lean) (a formally verified sum-of-squares solver) and `cslib-frontier` (CSLib's multitape Turing machines and polynomial-time framework). It also carries a self-contained port of the generic grid sampler and finite privacy tools in `stoc1694-sos/Solutions/`.

Both packages pin all external dependencies to exact Git commits in their `lake-manifest.json` files and have no local path dependencies outside their own directories.

---

## Auditing Statements, Computational Models, and External Hypotheses

Because Lean verifies the derivation from definitions and explicit hypotheses, a reviewer only needs to audit (i) the computational model definitions, (ii) the theorem statements, (iii) the external hypothesis definitions, and (iv) the axiom audit output.

### Package 1: `stoc1694/`

| Role | File | Contents |
|---|---|---|
| Cost model | `stoc1694/Solutions/PolyBit.lean` | `PolyBit` polynomial bit-time functions and `RandAlg` fair-coin randomized algorithms |
| Statement (Lemma 4.1) | `stoc1694/Solutions/Lemma41Statement.lean` | Flattened-and-smoothed amplification map, `Lemma41`, `ExponentialUtility` |
| Proof (Lemma 4.1) | `stoc1694/Solutions/Lemma41.lean` | `PurePrivacy1694.lemma4_1` and `PurePrivacy1694.lemma4_1_exponential` (0 hypotheses) |
| Statement & proof (Lemma 5.1) | `stoc1694/Solutions/PrivacyExtension.lean` | `PurePrivacy1694.lemma_5_1` (0 hypotheses) |
| Statement (Theorem 7.1) | `stoc1694/Solutions/SBMPartialStatement.lean` | SBM partial recovery specification |
| Proof (Theorem 7.1) | `stoc1694/Solutions/SBMPartialFinal.lean` | `PurePrivacy1694.theorem7_1` |
| Statement (Theorem 8.1) | `stoc1694/Solutions/KSMainStatement.lean` | Graphs, `EdgeAdjacent`, `PureDP`, SBM distribution, overlap, `WeakRecoveryAboveKS` |
| Proof (Theorem 8.1) | `stoc1694/Solutions/KSTheorem81Seven.lean` | `PurePrivacy1694.theorem8_1_seven` |
| External hypotheses | `stoc1694/Solutions/SBMPartialCited.lean` | Mathematical inputs for Theorem 7.1 ([CP11], [FNT12], [Pis11]) |
| External hypotheses | `stoc1694/Solutions/KSLemma8_6Forms.lean` | Bethe–Hessian & non-backtracking walk inputs ([MRW24], [BLM18]) and [CP11] |
| External hypotheses | `stoc1694/Solutions/CitedAnalysis.lean` | Log-concave Prékopa marginal & isoperimetry ([LV07]) |
| External hypotheses | `stoc1694/Solutions/CitedAlgorithms.lean` | Bit-model weak optimization ([GLS93]) and convex-body volume ([LV06]) oracles |

For additional notes on statement-to-manuscript details, see [`stoc1694/README.md`](stoc1694/README.md), [`stoc1694/LEMMA_4_1_STATEMENT.md`](stoc1694/LEMMA_4_1_STATEMENT.md), [`stoc1694/THEOREM_7_1_STATEMENT.md`](stoc1694/THEOREM_7_1_STATEMENT.md), [`stoc1694/THEOREM_8_1_MAP.md`](stoc1694/THEOREM_8_1_MAP.md), and [`stoc1694/A28_FIT.md`](stoc1694/A28_FIT.md).

### Package 2: `stoc1694-sos/`

| Role | File | Contents |
|---|---|---|
| Statement (Theorem 9.1) | `stoc1694-sos/MaxCut/Statement.lean` | Private MaxCut specification on multitape Turing machines |
| Proof (Theorem 9.1) | `stoc1694-sos/MaxCut/Theorem91.lean` | `MaxCut.theorem9_1` (docstring records exact parameter choices vs. the idealized algorithm) |
| Statements (Theorem 10.1) | `stoc1694-sos/SparseMean/Statement.lean`, `SparseMean/Bit/Statement.lean`, `SparseMean/Bit/PublicSketch.lean` | Law-level, bit-model, and public-sketch bit-model statements |
| Proofs (Theorem 10.1) | `stoc1694-sos/SparseMean/Robust/Sound.lean`, `SparseMean/Theorem10_1_bit.lean` | `SparseMean.theorem10_1`, `SparseMean.theorem10_1_bit`, `SparseMean.theorem10_1_bit_publicSketch` |
| External hypotheses (Theorem 10.1) | `stoc1694-sos/SparseMean/Statement.lean`, `SparseMean/Bit/Cited.lean`, `SparseMean/GaussianCore.lean` | Sparse RIP ([BDDW08]), HKMN sampling/counting ([HKMN23]), and `GaussianCore` |
| Statements (Section 11) | `stoc1694-sos/ListDecoding/Statement.lean` | Additive/strong contamination models, SoS moment certifiability, Theorems 11.6, 11.7, 11.58, Corollaries A–D |
| Proofs (Section 11) | `stoc1694-sos/ListDecoding/MainTheorems.lean`, `ListDecoding/Theorems.lean` | `ListDecoding.theorem11_58`, `theorem11_6`, `theorem11_7`, `corollaryA`–`corollaryD` |
| External hypotheses (Section 11) | `stoc1694-sos/ListDecoding/Cited.lean` | [CP11], [Tro12]/[GN10], [GKM20], [HKMN23], [HL18], [DKP20], [DHPT24] |
| Detailed notes | `stoc1694-sos/SparseMean/README.md`, `SparseMean/Bit/DEFICIT.md`, `STATEMENT_NOTES.md` | Paper-to-Lean maps, rounding wrappers, and boundary-case checks for all cited contracts |

---

## External Hypotheses Reference List

- **[BDDW08]** R. Baraniuk, M. Davenport, R. DeVore, M. Wakin, *A simple proof of the restricted isometry property for random matrices*, Constructive Approximation 28(3), 2008 (Theorem 5.2).
- **[BLM18]** C. Bordenave, M. Lelarge, L. Massoulié, *Nonbacktracking spectrum of random graphs: community detection and nonregular Ramanujan graphs*, Annals of Probability 46(1), 2018 (Theorem 4).
- **[CP11]** E. J. Candès, Y. Plan, *Tight oracle inequalities for low-rank matrix recovery from a minimal number of noisy random measurements*, IEEE Trans. Information Theory 57(4), 2011 (Theorem 2.3).
- **[DHPT24]** I. Diakonikolas, S. B. Hopkins, A. Pensia, S. Tiegel, *SoS certifiability of subgaussian distributions and its algorithmic applications*, 2024 (Theorem 1.6; used only in `ListDecoding.corollaryD`).
- **[DKP20]** I. Diakonikolas, D. M. Kane, A. Pensia, *Outlier robust mean estimation with subgaussian rates via stability*, NeurIPS 2020 (Definition 1.2, Theorem 1.4; used only in `ListDecoding.corollaryB`).
- **[FNT12]** V. Ferone, C. Nitsch, C. Trombetti, *A remark on optimal weighted Poincaré inequalities for convex domains*, Atti Accad. Naz. Lincei Rend. Lincei Mat. Appl. 23(4), 2012 (Theorem 1.1).
- **[GKM20]** B. Ghazi, R. Kumar, P. Manurangsi, *Differentially private clustering: tight approximation ratios*, NeurIPS 2020 (Theorem 62, finite-bit fair-coin contract for private densest ball).
- **[GLS93]** M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*, Springer, 1993 (Corollary 4.2.7, weak optimization from weak separation).
- **[GN10]** D. Gross, V. Nesme, *Note on sampling without replacing from a finite collection of matrices*, 2010 (Section D).
- **[HKMN23]** S. B. Hopkins, G. Kamath, M. Majid, S. Narayanan, *Robustness implies privacy in statistical estimation*, STOC 2023 (Definition 4.3, Lemmas 4.4–4.5, finite-bit fair-coin sampling and counting contracts).
- **[HL18]** S. B. Hopkins, J. Li, *Mixture models, robustness, and sum of squares proofs*, STOC 2018 (Lemma 4.1; used in `ListDecoding.corollaryA`, `corollaryC`, `corollaryD`).
- **[LV06]** L. Lovász, S. Vempala, *Simulated annealing in convex bodies and an $O^*(n^4)$ volume algorithm*, JCSS 72(2), 2006 (Theorem 1.1).
- **[LV07]** L. Lovász, S. Vempala, *The geometry of logconcave functions and sampling algorithms*, Random Structures & Algorithms 30(3), 2007 (Theorem 2.5 isoperimetry on bounded support; Theorem 5.1 Prékopa marginal). Note: Lemma 9.1 (ball-walk mixing) is proved formally in `stoc1694/Solutions/LV07MixingProof.lean` and is *not* an assumption of `theorem8_1_seven`.
- **[MRW24]** S. Mohanty, P. Raghavendra, J. Wu, *Robust recovery for stochastic block models, simplified and generalized*, STOC 2024 (Algorithm 4.1, Lemmas 5.4, 5.11, 5.14).
- **[Pis11]** G. Pisier, *Grothendieck's theorem, past and present*, Bull. AMS 49(2), 2012.
- **[Tro12]** J. A. Tropp, *User-friendly tail bounds for sums of random matrices*, Found. Comput. Math. 12(4), 2012 (Theorems 1.3–1.4).

---

## Reproducing the Verification

### Prerequisites

Install [elan](https://github.com/leanprover/elan) (the Lean version manager). Each package's `lean-toolchain` file automatically selects the exact pinned Lean 4 version (`v4.33.1` for `stoc1694/` and `v4.37.0-rc1` for `stoc1694-sos/`).

### Automated Verification Script

The top-level script [`verify.sh`](verify.sh) performs a static check (confirming no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `ofReduceBool`, or `skipKernelTC` appears in Lean code) and builds + axiom-audits either or both packages:

```sh
# Fast static source hygiene audit (no Lean build required)
./verify.sh --audit-only

# Build and axiom-audit stoc1694 only
./verify.sh --stoc1694

# Build and axiom-audit stoc1694-sos only
./verify.sh --stoc1694-sos

# Run static audit + full build and axiom check for both packages
./verify.sh --all
```

*(Note: `stoc1694/README.md` refers to an earlier script `accept_lemma4_1_theorem7_1.sh` that checked frozen hashes against the parent manuscript repository's git history; in this standalone repository, `verify.sh` replaces it.)*

### Manual Commands

#### 1. Verify `stoc1694` (Lemmas 4.1 & 5.1, Theorems 7.1 & 8.1)

```sh
cd stoc1694
lake exe cache get
lake build Solutions.KSTheorem81Seven Solutions.SBMPartialFinal \
           Solutions.Lemma41 Solutions.PrivacyExtension

lake env lean --stdin <<'EOF'
import Solutions.KSTheorem81Seven
import Solutions.SBMPartialFinal
import Solutions.Lemma41
import Solutions.PrivacyExtension
#print axioms PurePrivacy1694.theorem8_1_seven
#print axioms PurePrivacy1694.theorem7_1
#print axioms PurePrivacy1694.lemma4_1
#print axioms PurePrivacy1694.lemma4_1_exponential
#print axioms PurePrivacy1694.lemma_5_1
EOF
```

Expected output for all five declarations:
`depends on axioms: [propext, Classical.choice, Quot.sound]`

#### 2. Verify `stoc1694-sos` (Theorems 9.1, 10.1, 11.6, 11.7, 11.58 & Corollaries A–D)

`stoc1694-sos/lakefile.toml` configures the `complexitylib` and `tauceti` remote artifact caches used by `sos-lean` so prebuilt dependencies download automatically during `lake build`.

```sh
cd stoc1694-sos
lake build MaxCut SparseMean ListDecoding

lake env lean --stdin <<'EOF'
import MaxCut.Theorem91
import SparseMean
import ListDecoding.Theorems
#print axioms MaxCut.theorem9_1
#print axioms SparseMean.theorem10_1
#print axioms SparseMean.theorem10_1_bit
#print axioms SparseMean.theorem10_1_bit_publicSketch
#print axioms ListDecoding.theorem11_58
#print axioms ListDecoding.theorem11_6
#print axioms ListDecoding.theorem11_7
#print axioms ListDecoding.corollaryA
#print axioms ListDecoding.corollaryB
#print axioms ListDecoding.corollaryC
#print axioms ListDecoding.corollaryD
EOF
```

Expected output for all eleven declarations:
`depends on axioms: [propext, Classical.choice, Quot.sound]`
