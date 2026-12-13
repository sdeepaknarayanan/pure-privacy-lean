# Theorem 10.1 · Private sparse mean estimation

Section 10 analyzes the ideal law. Appendix A.6 describes the algorithm on encoded records. Run `./verify.sh --stoc1694-sos` from the [repository root](../../README.md) to check both versions and the public-sketch variant.

## What the theorems assume

| Result | Statement and proof | Hypotheses |
|---|---|---|
| Ideal law | [`Theorem10_1_Law paperFamily`](Statement.lean), [`theorem10_1`](Robust/Sound.lean) | `GaussianResilient` and `SparseRIP` |
| Bit algorithm | [`Bit.Theorem10_1`](Bit/Statement.lean), [`theorem10_1_bit`](Theorem10_1_bit.lean) | `Bit.HKMNPure`, `GaussianCore` and `SparseRIP` |
| Joint release of sketch and estimate | [Public-sketch statement](Bit/PublicSketch.lean), [`theorem10_1_bit_publicSketch`](Theorem10_1_bit.lean) | Same three hypotheses |

[`theorem10_1_law`](Main.lean) proves a generic implication for every certifiable family satisfying `SparseSound`. [`Robust/Sound.lean`](Robust/Sound.lean) instantiates it with the paper's family. [`GaussianCore`](GaussianCore.lean) assumes the probabilistic input of Lemma 10.21 through the minimax step. Lean derives the degree-four certificate and the resulting resilience statement. The other inputs are the [HKMN sampler contract](Bit/Cited.lean) and [sparse RIP](Statement.lean) of Fact 6.26.

The finite proof uses the [record map](Bit/Records.lean) of Definition A.1. The machine's polynomial bound is in the encoded input length, including the rational public parameters. The record-length argument for real observations appears in Appendix A.6. The same preprocessing acts on each record separately, preserving replacement adjacency.

## Paper result → Lean name

| Paper | Lean | File |
|---|---|---|
| Theorem 10.1 (`thm:sparse-main`), statement | `Theorem10_1_Law` | Statement |
| Theorem 10.1, generic implication | `theorem10_1_law`, `utility_main`, `inner_bound`, `sample_conditions` | Main |
| Algorithm 10.18 (`alg:sparse`), steps 3–4 | `algLaw` (with `coarseMass`, `fineMass`, `radiusOf`, `thetaLaw`, `score`) | Statement |
| Def. 6.25 (`def:sparse-rip`) | `IsRIP` | Statement |
| Fact 6.26 (`fact:sparse-rip`) | `SparseRIP` (hypothesis) | Statement |
| Fact 6.27 (`fact:sparse-bp`) part 2 / part 1 | `bp_stable` (`C_BP = 6`) / `bp_minimizer_bound`; existence `exists_bpMin` | BasisPursuit |
| restricted orthogonality | `restricted_orthogonality` | BasisPursuit |
| Def. 10.3 (`def:sparse-estimates`) | abstract `CertFamily.M` | Statement |
| Lemma 10.4 (`lem:sparse-basic`) | fields `convex`, `mono`, `zero_mem` | Statement |
| Def. 10.5 (`def:sparse-corruption`) | `IsCorruption` | Statement |
| Lemma 10.6 (`lem:sparse-sound`) | `SparseSound`, `SoundConclusions` (proved for `paperFamily`) | Statement |
| Lemma 10.7 (`lem:sparse-sketch`) | `sketch_lemma` (core: `sketch_bound`, `cone_bound`, `shelling`) | Profile, BasisPursuit, Shelling |
| Def. 10.8 (`def:sparse-profile`) | `profile` | Statement |
| Lemma 10.9 (`lem:sparse-profile`) | `profile_neighbor_le`, `profile_abs_sub_le`, `profile_le_eta` | Profile |
| Lemma 10.10 (`lem:sparse-crossing`) | `expMass_le_exp_mul`, `expMass_tail`, `crossScore_lip`, `crossScore_exists_zero`, `crossScore_le_imp` | Crossing |
| Lemma 10.11 (`lem:sparse-radius`) | privacy `coarseMass_le`, `fineMass_le`; utility `radius_select` (slack form), `lemma10_13` (with (10.6)) | Radius, RadiusPaper |
| Lemma 10.13 (`lem:sparse-score`) | `score_abs_sub_le`, `score_sublevel_convex`, `score_ball` | Score |
| Fact 10.15 (`fact:sparse-em`) | `gibbs_tail` (`C = 8`) | Gibbs |
| Lemma 10.16 (`lem:sparse-volume`) | `volume_lemma` | Score |
| Cor. 6.8 (exp. mechanism), Fact 6.3 (post-processing), Fact 6.4 (composition) | `gibbs_le_of_le`, `PureDP.map`, inline in `algLaw_pureDP` | Gibbs, Privacy |
| ψ monotone, ψ(x)/x decreasing (Sec. 10.2) | `psi_mono`, `psi_le_ratio` | Psi |


## Finite implementation

The bit statement is `SparseMean.Bit.Theorem10_1` in `Bit/Statement.lean`. The SoS solver
comes from `SoS.Solver.exists_solver_quadratic`. `TM/HKMNHyp.lean` proves the
deficit-score hypothesis with that same solver. `Assembly/Concrete.lean`
proves privacy and `Assembly/UtilFinal.lean` proves the utility clause.
The proof uses the exact output-law formulas in
`Assembly/AlgPrivacy.lean` to transport privacy to any sufficient length-only
coin schedule.

### Constants and budgets

`tuneOf` sets $M=\lceil30+20C_{\mathrm{res}}\rceil$,
$C_{\mathrm{rob}}=8(2+M)$, $C_0=2+M$, $c=(3600C_{\mathrm{rob}})^{-1}$,
and rounds the cited constants $C_A$ and $C_p$ up to integers. Its slack
parameters use $\kappa=128$, $K_\nu=10^{10}$, $E_\nu=12$,
$\nu_\rho=\nu_0$ and $\nu_c=\nu_0 2^{-(\kappa n+1)}$, where
$$
\nu_0 =
\frac{1}{(K_\nu+1)(n+d+\lceil\bar R'\rceil+\lceil1/\bar\delta_0\rceil+1)^{E_\nu}}
$$
and the actual zeroing radius $\bar R'$ is `RbarQ`. The sample multiplier is
`Cut`, twice `Cfinal` with $C_G,\lceil C_A\rceil,\lceil C_p\rceil,C_{\mathrm{rob}},1+2C_0,c$.
The choice of $c$ gives $72\bar\delta_0\le\alpha$, the bound used by decoding.

Each radius selection uses $a=\varepsilon/18$, $\tau=\varepsilon/32$ and
$\zeta=\varepsilon/64$, for a certified privacy loss at most $9\varepsilon/32$.
The deficit sampler uses $\varepsilon''=\varepsilon/(8(\lceil C_p\rceil+1))$. Its
loss is at most $\varepsilon/4$. The total bound is $13\varepsilon/16\le\varepsilon$.
For utility, the data event spends at most $\beta/4+\beta/8$. Given that event,
the sketch, radius selection, and sampler each spend at most $\beta/8$.
The radius and sampler analyses internally use $\beta/10$ and $\beta/16$.
`Cut` accounts for these changes in the logarithmic sample conditions.

### Machine and correspondence with the paper

The implementation reads the coordinate encoding as framed words and
performs the public parameter and record-shape tests before any private stage.
The record count is read in unary from the payload. The compiler caps the
unary representations of sparsity, dimension, and fractional mesh exponent
at the payload length. Each cap agrees with the corresponding original value
on inputs that pass the guards, as proved by `recordBits_header_bounds`
and `wOf_toRaw`.
It performs the two radius selections by a finite level draw and a near-uniform
index draw on the interval found by binary search. The radius profile and the
degree-two basis-pursuit decoder call the same verified solver. Unary solver
pads are computed per call. Each certified program has fixed degree, so each
of those pads is polynomial in its encoded input length.

The private sampler runs on the encoded constants, sketch, chosen radius, and
normalized records. The executable guard suppresses calls for which the
deficit's public test fails. Its count is supplied by the HKMN contract.
The machine allocates the full tape using a fixed polynomial in the original
input length and slices off the exact lengths for the sketch, radii and
sampler. The output law is invariant under replacing one sufficient tape
length by another. See [implementation choices](Bit/DEFICIT.md#6-implementation-choices)
for the numerical and algorithmic choices.

The three inputs are HKMN’s pure sampler contract (`HKMNPure`),
the Gaussian core of Lemma 10.21 (`lem:sparse-regular`), and the sparse
restricted isometry bound of Fact 6.26 (`fact:sparse-rip`).

The sampler adapter fills a short local tape with false bits to present the
cited machine with an exact-length tape on every call. `CoinsEnough` proves
that this fill is inactive on every reached path with the prescribed outer
tape. The parameter gate on the original record word returns `[]` on a rejected
input. `runsWithin_concrete` bounds time, space, and fair coins by a single
absolute polynomial in the original input length.


### SHA-256 of the statement and sampler files

| File | SHA-256 |
|---|---|
| [`Bit/Statement.lean`](Bit/Statement.lean) | `d75291457b1949a241a8451499d62eb9a33f673fbc6049fac498abb203dabdc5` |
| [`Statement.lean`](Statement.lean) | `f8512414f57f42e14391d7e3e305b129764952fb7848b448f02a46baf2e7322e` |
| [`Bit/Cited.lean`](Bit/Cited.lean) | `176973d4ec9a3d7076ea3f58289d9a8ebb0b076e6086b7b651420383fea84946` |
