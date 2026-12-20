# Pure privacy for structured problems in polynomial time — STOC 2027 index

This index maps the Lean 4 formalization in this repository to the theorem and lemma numbering of the **STOC 2027 submission** (for the arXiv version numbering, full reproduction instructions, and reference list, see [README.md](README.md)).

Lean declaration names (`theorem8_1_seven`, `theorem8_2`, `theorem11_58`, etc.) follow this STOC 2027 numbering directly.

## Reproducing the verification

```sh
./verify.sh --all
```

Use `--audit-only`, `--sbm`, or `--sos` to run subsets; see [README.md](README.md) for details.

## Results and proof files (STOC 2027 numbering)

### [sbm](sbm/) · Lean v4.33.1 · 336 files

All declarations in this table live in namespace `PurePrivacy1694`.

| STOC 2027 statement | arXiv statement | Declaration and proof | Hypotheses |
|---|---|---|---|
| Lemma 4.1 | Lemma 4.1 · A.2 | [`lemma4_1` and `lemma4_1_exponential`](sbm/Solutions/Lemma41.lean) | None |
| Lemma 5.1 | Lemma 5.1 · A.2 | [`lemma_5_1`](sbm/Solutions/PrivacyExtension.lean) | None |
| Theorem 7.1 | Theorem 7.1 · A.3 | [`theorem7_1`](sbm/Solutions/SBMPartialFinal.lean) | GLS93, CP11, FNT12, Pis11 |
| Theorem 8.1 (informal: Theorem 1.1) | Theorem 1.1 · Section 8, A.4 | [`theorem8_1_seven`](sbm/Solutions/KSTheorem81Seven.lean) | MRW24, BLM18, CP11, two LV07 inputs, GLS93, LV06 |
| Theorem 8.2 | Theorem 8.2 · A.4 | [`theorem8_2`](sbm/Solutions/KSTheorem82.lean) | Same seven inputs, specializing Theorem 8.1 to ε = 1 |

### [sos](sos/) · Lean v4.37.0-rc1 · 492 files

| STOC 2027 statement | arXiv statement | Declaration and proof | Hypotheses |
|---|---|---|---|
| Theorem 9.1 | Theorem 9.1 · A.5 | [`MaxCut.theorem9_1`](sos/MaxCut/Theorem91.lean) | Weighted Poincaré and random-sign RIP |
| Theorem 10.1 (ideal law) | Theorem 10.1 · A.6, ideal law | [`SparseMean.theorem10_1`](sos/SparseMean/Robust/Sound.lean) | Gaussian resilience and sparse RIP |
| Theorem 10.1 (bit model) | Theorem 10.1 · A.6, bit model | [`SparseMean.theorem10_1_bit` and `theorem10_1_bit_publicSketch`](sos/SparseMean/Theorem10_1_bit.lean) | HKMN score sampler, `GaussianCore`, sparse RIP |
| Theorems 11.6, 11.7, 11.58 | Theorems 11.6, 11.7, 11.46 · A.7 | [`ListDecoding.theorem11_6`, `theorem11_7` and `theorem11_58`](sos/ListDecoding/MainTheorems.lean) | Random-sign RIP, matrix concentration, private DensestBall, convex-body sampling and counting |
| Corollaries 11.8, 11.9 & §11.1 | Corollaries 11.8, 11.9 & §11.1 · A.7 | [`ListDecoding.corollaryA` through `corollaryD`](sos/ListDecoding/Theorems.lean) | As above, plus empirical moments, stability or certifiability ([statement map](sos/STATEMENT_NOTES.md)) |

Note on Section 11 sample complexity: for even $t \ge 4$, the Lean formalization uses the matrix Hoeffding block bound ($D_t(r) = r^t$, giving $\alpha^{-(2t+3-2/t)}$), which matches the STOC 2027 submission directly (the arXiv version sharpens the second term on paper to $\alpha^{-(t+4-2/t)}$ via matrix Bernstein).
