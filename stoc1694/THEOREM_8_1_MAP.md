# Theorem 8.1: dependency map for the remaining Lean work

Submission 1694, "Pure privacy for structured problems in polynomial time".
Map written 2026-11-25 against:

* the submitted PDF text `formalization/prove2me-proposal-20261115/source/submitted.txt`
  (page numbers below are PRINTED page numbers);
* the submitted TeX at commit `eb5d2df` (`sections/sbm_ks/**`, `sections/privacy_amp/proof.tex`,
  `sections/sbm_high_accuracy/numerical_tools.tex`);
* the Lean files in `formalization/stoc1694/Solutions/` as they are on disk today
  (every status below was checked by reading the Lean statement and its hypotheses,
  not the README). Six untracked files appeared from a concurrent session while this map
  was written (01:30–01:48): `CitedAnalysis.lean`, `CitedAlgorithms.lean`, `KSBallWalk.lean`,
  `BallWalkKernel.lean`, `KSEliminationBound.lean`, `PolyComputable.lean`. Their statements are
  included below; they contain no `sorry`, but their build status was NOT checked here
  (no `lake` run);
* local copies of cited sources in `formalization/`: LV06 (`1-s2.0-S0022000005000966-main.pdf`),
  LV07 (`logcon.pdf`), LS93 (`LovSimRV.pdf`), GLS93 (`978-3-642-78240-4.pdf`).
  CP11, MRW24, BLM18, BV19 are NOT available locally and were not checked.

Status legend.

* PROVED: a Lean theorem whose conclusion gives the paper's statement as it is used
  downstream, with no hypothesis beyond the paper's own (or a cited input stated as a Prop).
* PARTIAL: a Lean theorem proves part of the statement or proves it from explicit
  hypotheses that are themselves paper content; the missing part is named.
* OPEN: nothing usable in Lean.
* CITED: an external result; stated (or to be stated) as a Lean `Prop` hypothesis.
* SUPERSEDED: a Section 8.2 statement whose role in the proof of Theorem 8.1 is taken
  over by an Appendix A.4 statement; it need not be formalized separately.

Lean name prefixes used below: `KSMain` = `PurePrivacy1694.KSMain`,
`KSCert` = `PurePrivacy1694.KSCert`, `Score` = `PurePrivacy1694KSScoreSensitivity`,
`CDepth` = `PurePrivacy1694KSCertifiedDepth`, `Powered` = `PurePrivacy1694.KS.Powered`,
`GEnv` = `PurePrivacy1694.KS.GaussianEnvelope`, `PComp` = `PurePrivacy1694.KS.PoweredComparison`,
`FRep` = `PurePrivacy1694.KS.FiniteRepair`, `KS` = `PurePrivacy1694.KS`.

---

## 0. Proof layers, the one algorithm, and current status (added 2026-11-25, evening)

This section supersedes the per-entry `Lean:` status lines in Section 2, which were
written before most of the proofs below existed. Section 2 still gives the content,
dependencies and risks of each entry.

**Verified endpoint.** `PurePrivacy1694.theorem8_1_seven` in `Solutions/KSTheorem81Seven.lean`
proves `KSMain.WeakRecoveryAboveKS d γ ε` from the four parameter inequalities and seven
external hypotheses. The inputs are `WalkWitness`, `BetheHessianInertia`,
`RandomSignRIP`, `PrekopaMarginal`, `LV07Isoperimetry`, `GLSWeakOptimization`, and
`LVVolume`. The wrapper supplies `lv07Mixing` to the original `theorem8_1`, which in
turn supplies the five proved contracts in §0.6 to `KST81.theorem8_1_of_contracts`.
The default `lake build` checks the whole library. The acceptance audit checks
the wrapper's type and reports only `propext`, `Classical.choice`, and `Quot.sound`.

`LV07MixingProof.lean` proves the original restricted `Cited.LV07Mixing` for
every starting law. It uses measurable events attaining the bounded-test
optimum at fixed stationary mass and stationarity for cut-flow symmetry.
The paper cites the ordinary-conductance warm-start estimate in
Lovász–Simonovits (1993), Corollary 1.5. The accepted intermediate Lean
statements below still record the `LV07Mixing` premise discharged by the wrapper.

Both algorithmic hypotheses use the `PolyBit` model. The manuscript gives the
Turing-machine characterization as a separate mathematical proof. GLS
Definition (2.1.20)(d) counts the dimension, radius encoding, and instance
name in the size of a circumscribed body. For full input length `L`, the
rounded ellipsoid procedure bounds both the number of calls and each query's
length by a polynomial `q(L)`. A fixed separator with running-time bound
`p` therefore uses at most `q(L) p(L + q(L))` work across all calls, with
encoding constants absorbed into `p`. Each answer length is bounded by the
time for its call.

For `LVVolume`, the finite-grid algorithm of Dyer, Frieze and Kannan
(JACM 1991, §§2–3 and §6, Remark 2) supplies the fair-bit weak-membership
implementation. Truncating each independent constant-confidence run at a public
polynomial time bound and taking a median gives the stated worst-case tape
budget and confidence. LV06 supplies the arithmetic-operation estimate.

### 0.1 Three layers

Every statement on the path to Theorem 8.1 belongs to one of three layers. A layer is
done only when its own statement is proved; a proof in one layer never counts for another.

* **[L] Law level.** Statements about probability laws built from kernels, continuous
  sources, ideal Bernoulli coins and a PREASSIGNED random cache field: privacy, total
  variation, utility. Real arithmetic, no bit strings.
* **[F] Finite randomness.** The actual finite algorithm as an ordinary Lean function of a
  finite tape, and theorems that its output law under the uniform tape EQUALS (or is within
  the stated TV of) the [L] object. Typical content: uniform integers from fair bits,
  dyadic coins compared with continuous uniforms (A.30), finite sources (A.31), lazy cache
  generation = preassigned independent tapes (proof of A.33), splitting one tape into
  independent blocks, concrete rational evaluators with proved error bounds (A.30).
* **[C] PolyBit cost.** A `RandAlg` (`PolyBit` map plus a polynomial bit count) whose `run`
  equals the bit encoding of the [F] function, on every input and every tape. Bit-size
  bounds (for example `KSEliminationBound`) are [C] inputs but not yet [C] proofs.

### 0.1a Historical ownership and merge notes

Codex works in parallel on the A.30 rational evaluators and on the PolyBit arithmetic packages A–D
(rational arithmetic, exact elimination, matrix products and powers, `Q_G` from `encodeGraph`), in
`~/Desktop/GitLab STOC/ks-polybit-handoff/Solutions/`, building against this tree. Do not rename or
change statements in PolyBit, PolyComputable, PolyNat, KSEliminationBound, KSCertificateMatrix,
KSCertificateAt, CitedAlgorithms, KSFiniteSources, KSLogIntegral, KSAlgorithmLaw, KSA35 without
recording it here. Change log for those files: none so far.

**Merge of Codex packages A–D (2026-11-25, evening, at the user's request).** The 25 files of packages A
(PolyNatDivision, PolyNatGCD, PolyRational, PolyRationalArithmetic, PolyRationalEncoding), B (PolyListOps,
PolyEliminationBounds, PolyEliminationStep, PolyEliminationBackSub, PolyEliminationEncodingBounds,
PolyEliminationBackLoop, PolyElimination), C (PolyMatrixMultiply, PolyMatrixGrowth, PolyMatrixPowerStep,
PolyMatrixPower) and D (PolyGraphDecode, PolyCertificateGridOps, PolyCertificateFormula,
PolyCertificateMatrixOps, PolyGraphPreparation, PolyNonbacktracking, PolyCertificateAlgebra, PolyCertificate,
PolyContractCertQ) were copied byte-for-byte from `~/Desktop/GitLab STOC/ks-polybit-handoff/Solutions/` into
`Solutions/`. Rule from now on: the canonical copies in this tree are AUTHORITATIVE; Codex's copies of these
25 files are superseded and should not be edited there; Codex still does not edit this tree, so any change
to A–D goes into a new file in Codex's folder (or a note in its HANDOFF.md) for the user to merge. Package E
(PolyEval*, PolyContractEval*) — superseded: package E (41 files) was merged the same evening at the
user's request, byte-for-byte, under the same rule (canonical copies authoritative).

**Work split and FREEZE (2026-11-25, evening, at the user's request).** Codex takes `ContractRun` stages 2–3
(new files `KSRunWalk.lean`, `KSRunAssembly.lean` in its folder, built on `KSRunTape.lean` and package A,
ending in `contractRun : ∀ pub, ContractRun pub` with the canonical statement unchanged; Codex reports an
exact mismatch instead of restating a contract and recompiles every importer after any edit). The Claude
session keeps `ContractA24`, `ContractA28` and the final assembly
`theorem8_1 : 0 < ε → 0 < γ → γ < 1 → 1 < d * γ ^ 2 → (WalkWitness, BetheHessianInertia, RandomSignRIP,
PrekopaMarginal, LV07Isoperimetry, LV07Mixing, GLSWeakOptimization, LVVolume) → WeakRecoveryAboveKS d γ ε`
with no other hypothesis. FROZEN: `KSTheorem81.lean` (contract definitions, `A24Outputs.Computable`,
`A28Outputs.Computable`, `RatEvaluators.Computable`, `algInputs`, `sketchEquiv`, `takeBlock`) and the public
statements of `KSRunTape.lean`; any change must be recorded here and told to the user first. If
`LVVolume` or `GLSWeakOptimization` as stated does not fit the paper's use, the gap is reported to the user,
whose decision it is; the cited hypotheses are never adjusted unilaterally.

### 0.2 The one algorithm

`KSMain.WeakRecoveryAboveKS d γ ε` (KSMainStatement.lean:128) speaks about
`labelLaw A G = (A.law (encodeGraph G)).map (decodeLabel n)` for ONE `A : RandAlg`. Every
privacy and utility statement must end up about this same law. The chain is:

1. [F] Define Algorithm A.37 ONCE, as `a37Run prm orc G tape : Label n`, a Lean function of
   the public parameters `prm`, the oracle algorithms `orc` (the [GLS93] and [LV06] procedures
   obtained from the cited hypotheses, see 0.3), the graph, and a tape of fixed length
   `bitsA37 n`. Lazy cache generation, dyadic coins, finite sources and exact rational
   comparisons are all inside `a37Run`. Not yet written.
2. [F] `a37Law prm orc G := (uniform tape).map (a37Run prm orc G)`, and theorems identifying
   `a37Law` with the PMF expressions used by Lemmas A.35 and A.36 (tape splitting, lazy =
   eager cache, coins from bits). The [L] statements A.33–A.36 and (A.62) must be stated
   about these expressions, not about a second, separately defined finite walk.
3. [L] Privacy and utility of `a37Law` for EVERY oracle meeting its contract (A.24, A.27,
   A.28 specifications) and every sketch, including failed RIP sketches and inaccurate
   bounded cache fields (on which A.33–A.35 must still hold).
4. [C] `∃ A : RandAlg, ∀ G tape, decodeLabel n (A.run (encodeGraph G) tape) = a37Run … G
   (split tape)`, with `A.bits.eval (encodeGraph G).length = bitsA37 n`. Then
   `labelLaw A G = a37Law … G`, and steps 2–3 give the last two clauses of
   `WeakRecoveryAboveKS`; the length clause comes from `a37Run`'s output type.

### 0.3 Guardrails

* The statement `WeakRecoveryAboveKS` is not weakened. The final theorem has the form
  `(cited Props) → WeakRecoveryAboveKS d γ ε` under the paper's hypotheses on `d, γ, ε`.
* The only admissible hypotheses are the cited results, each a `Prop` with a docstring
  quoting the source: `WalkWitness` and `BetheHessianInertia` ([MRW24], [BLM18]; or the
  original `WalkWitnessAndInertia`), `RandomSignRIP` ([CP11]), `PrekopaMarginal` ([LV07,
  Thm 5.1]), `LV07Isoperimetry`, `LV07Mixing`, `GLSWeakOptimization` ([GLS93] (4.2.7)),
  `LVVolume` ([LV06, Thm 1.1]).
* Intermediate theorems may carry hypotheses that are exactly the conclusions of other
  lemmas of the paper (for example A.33 takes A.31's coupling and A.30's evaluator errors).
  Each such hypothesis is listed in 0.5 with the lemma that discharges it, and it must be
  discharged before the final theorem. No new mathematical assumption is introduced to
  finish an intermediate proof.

### 0.4 Historical checkpoint by layer

`P` proved, `p` partial, `o` open, `R` running (helper at work), `—` not applicable.
Files are in `Solutions/`. Statuses below were taken from the committed files
(up to `b37c663`) and checked when each file was accepted (no `sorry`, `#print axioms`).

| Entry | Content | [L] | [F] | [C] | Lean files |
|---|---|---|---|---|---|
| E05, E07–E09 | Prop. 8.5 and Lemmas 8.7–8.9 | P (rel. Lemma 8.6) | — | o (compute `Q_G`) | KSCertificate*, KSLocalBounds, KSPivot, KSInertia, KSPosIndex |
| E06 | Lemma 8.6 | P from cited `WalkWitness` + `BetheHessianInertia` (rational `t`); original hypothesis kept | — | — | KSLemma8_6Forms, KSLemma8_6Rational |
| E10 | rational certificate (A.15) | P (rational `t`, `s₀`) | — | p (elimination bit bound `4(N+1)^3(b+1)`; no PolyBit map) | KSCertificateAt, KSEliminationBound, KSGlue |
| E12, E42 | Lemma 8.11, Lemma A.25 | P | — | o | KSCertificateBridge, KSCertificateAt, KSGlue |
| E14, E43 | Lemma 8.12, Lemma A.26 | P, except the orientation step of A.26 | — | o (power method) | KSLocalization |
| E15 | Lemma 8.13 | P | — | — | KSLemma8_13, KSSmoothEigen, KSNearRankOne |
| E16, E40 | public parameters | P | — | o | KSPublicParams |
| E17 | Lemma 8.14 | P from `PrekopaMarginal` | — | — | KSLemma8_14 |
| E20, E21, E29, E55, E56 | Lemmas 8.15, 8.16, 8.21; (A.53)–(A.56); measurable tie-broken top eigenvector | P relative to the hypotheses in 0.5 | — | — | KSPrivacyComparisons |
| E22, E27, E31, E59 | Lemmas 8.17, 8.20, 5.1, A.36 | P | A.36 coin from `29n` bits: P | o | KSPoweredComparison, KSFiniteRepair, PrivacyExtension, KSPrivacyRepair |
| E23, E24, E61 | Lemma 4.2 ((4.1)–(4.7), exact constant), Lemma 8.18 (abstract, public-parameter, latent-law forms), (A.62) count; `A_σ ≤ 2` for every `n ≥ 1` | P relative to the hypotheses in 0.5; (A.62) terms not yet wired to `a37Law` | — | — | KSUtility, KSPublicParams (`Asigma` corrected to the paper's (4.6) exponent `8nX/σ²`) |
| E35 | ball-walk mixing (A.4.2) | P from LV07 Props | — | — | BallWalkKernel, BallWalkMixing |
| E41, E44 | Lemmas A.24, A.27 (GLS oracles) | o (contracts stated: `GLSWeakOptimization`) | o | o | CitedAlgorithms |
| E46 | Lemma A.28 | P relative to the hypotheses in 0.5: lift identity (A.37)–(A.38), weak membership test valid for every `δ > 0`, median amplification with `2⌈log₂(1/ϑ)⌉+1` runs, clamping, assembly `logIntegral_median_J`; LV06 normalization geometry (`normBody_*`) | o (LV06 not instantiated: instance encoding, PolyBit membership oracle, output decoding, tape split) | o (contract stated: `LVVolume`) | KSLogIntegral |
| E48 | Lemma A.29 | P (abstract, KSCachedWalk) and for the algorithm's walk (KSCachedField: `cachedSetting_A29`, `lemmaA29_cached`, `lemmaA29_A42` with factor `e^{±ξ/8}`, stronger than (A.42)); ball indicator handled by `fieldWeight` | — | — | KSCachedWalk, KSCachedField |
| E47 | (A.39)–(A.41) cached field | P: `fieldWeight_compare`, `budget_A39` (log-error `≤ ξ/16`), `componentHyp_J` (from Lemma 8.14 and `PrekopaMarginal`), target `p⁺ ∝ J^α 1_{B_R}` log-concave, `accEvent_compl_le` (union bound over the key cube) | — | — | KSCachedField |
| E49 | Lemma A.30 | coins and adaptive union bound: P | coin from bits: P; rational evaluators of `√`, `log`, `exp`, trig with proved error: o | o | KSDyadicCoins |
| E50 | Lemma A.31 | P | P relative to evaluator error hypotheses (from E49) | o | KSFiniteSources |
| E51 | Lemma A.32 (uniform start, proposals, product form for adaptive centres; off-event agreement of κ and the support test) | P | — | — (constant `boundaryFactor` is rational: `boundaryFactor_ratCast`) | KSBoundaryVolume |
| E52 | Lemma A.33 | P: `lemmaA33_core` (abstract sources, coins, boundary set) and `lemmaA33` (A.31 sources, A.32 boundary, constant `boundaryFactor`), exactly (A.47); any field `a`, no boundedness or accuracy; `lemmaA33_average` over any law of fields | P: finite step and rounding are pushforwards of uniform finite tapes (`finiteStep_map_eq_tape`, `finiteBallStep_tape`, `coinLaw_dyadic`); lazy = preassigned cache (`eagerLaw_eq_lazyLaw`); one-tape bridge DONE (`KSA37Run.CacheProg.run_law`, `run_law_eager`) | o | KSWalkSimulation, KSLazyCache, KSA37Run |
| E53 | Lemma A.34 (exact (A.48)–(A.49), abstract and with the A.31 variance source; after canonicalization; paper instance `v = σ²/(αn)`, `K = 12n`); (A.53) mixture form `refLaw_eq_mixture`, `r ≤ 16^{-12n}` (`refReject_paper`) | P relative to the hypotheses in 0.5 | P: finite reference law is a pushforward of uniform finite tapes (`finiteRefLaw_eq_tape`, `finiteRefLabel_eq_tape`) | o | KSReferenceSimulation |
| E58 | Lemma A.35 | P for Algorithm A.37: `KSA35.lemmaA35`, `lemmaA35_of_precision` (explicit precisions `walkPrecision`, `refPrecision`, least precision `leastWalkPrecision`, branch coins at `30n+4` bits); abstract form in KSMixtureCoupling | P: `exists_dyadic_finite` gives an instance with dyadic coins and dyadic evaluator outputs (`DyadicData`), at this layer by rounding exact reals (existence); computable enclosures are A.30 | o | KSA35, KSMixtureCoupling |
| E54, E57 | (A.50)–(A.52), (A.57)–(A.58) | p | — | — | KSFiniteRepair, KSDepthExtension, KSOuterPrivacy |
| E60 | Algorithm A.37: comparison law `P0` ((A.50)–(A.58)), finite law `Pfin` (same branches, dyadic coins, exact zero test), `a37Law` ((A.60)–(A.61), output through `canonicalToLabel`); both in the `lemmaA35_family` mixture form (`P0_eq_Pmix`, `Pfin_eq_PfinMix`); `A35Holds_of_leaves`; privacy `a37Law_private`, `a37Law_private_of_comparison`; (A.62) event split | P (definitions and wiring) relative to the hypotheses in 0.5 | P: `KSA37.a37Run` (one tape of `bitsA37` fair bits, lazy cache, ball test before cache lookup) with `a37Run_law : (uniform tape).map a37Run = a37Law` for every `F` with `DyadicData`, and for `dyadicFinite`; `a37Run` is noncomputable (real evaluators, real ball test) — the computable rational version is the [C] layer | o | KSAlgorithmLaw, KSA37Run |
| E00 (law level) | Theorem 8.1 for the law of Algorithm A.37: `KSA37.weakRecovery_lawLevel` and, through the tape function, `weakRecovery_lawLevel_run` (KSWeakRecoveryLaw). Hypotheses: `0 < ε`, `0 < γ < 1`, `1 < dγ²`, the six cited Props (`WalkWitness`, `BetheHessianInertia`, `RandomSignRIP`, `PrekopaMarginal`, `LV07Isoperimetry`, `LV07Mixing`), and, for each `n`, inputs `I` with a witness of `A37OracleSpec pub I` (public-parameter matching, Lemma A.24 outputs incl. `X̄_G`, Lemma A.28 accuracy) | P relative to `A37OracleSpec` | P (`a37Run_law`) | o | KSWeakRecoveryLaw |
| E00 (law level, any finite instance) | `KSA37.weakRecovery_lawLevel_gen`, `weakRecovery_lawLevel_run_gen` (KSWeakRecoveryLawGen): every `F : A37Finite I` with `A37FiniteSpecOK pub I F` (FiniteSpec, DyadicData, precisions); `weakRecovery_lawLevel_dyadic` recovers the `dyadicFinite` form. Note: `FiniteSpec` needs `1 ≤ n`, so at `n = 0` the general privacy clause is vacuous; the final theorem must treat `n < n0` by the graph-independent small-size branch (`KS.finalLaw_small_private`) | P relative to `A37OracleSpec`, `A37FiniteSpecOK` | P | o | KSWeakRecoveryLawGen |
| E62, E00 (cost) | running time; `theorem8_1 : … → WeakRecoveryAboveKS d γ ε`: construct, from `GLSWeakOptimization` and `LVVolume`, inputs `I` with `A37OracleSpec` and a `RandAlg` whose `run` decodes to `a37Run` | — | — | o (library: PolyBit, PolyComputable, PolyNat; Codex: arithmetic A–D, A.30) | KSMainStatement |

### 0.5 Historical checklist for the law-level wiring

| Hypothesis (where) | Discharged by | Status |
|---|---|---|
| finite-source evaluators `approx`, `ahat`, `Dn` (KSFiniteSources, A.31) | A.30 rational enclosures | o |
| A.31 evaluators `approx`, `ahat`, `Dn` (initial point and proposals), coin evaluators `coinProb` (`≤ 2ϑ`) and `rProb` (`≤ ϑ`, measurable) (KSWalkSimulation, `lemmaA33`) | A.30 rational enclosures | o (sources and boundary already discharged by A.31, A.32) |
| `CachedSetting` fields, ball indicator (KSCachedWalk, A.29) | Lemmas 8.13, 8.14, A.26, A.28 and the cached-field construction (A.39)–(A.41) | o |
| `hpriv`, `hdom`, `hTV`, `CertifiedLower` (KSOuterPrivacy, KSDepthExtension) | (A.50)–(A.56), Lemma A.35, Lemma A.24 | o |
| Lemma 8.12 / A.26 tail `htail` and the rational balls (KSPrivacyComparisons, Lemmas 8.15, 8.16) | `KSLocalization.lemma8_12_params`, `lemmaA26_params` | o (both proved; not yet plugged in) |
| `hpbar`: the (A.42) comparison `p̄ ≤ e^ξ · symDensity` on `B_R` (KSPrivacyComparisons, (A.54)) | Lemma A.29 with the cached field | o |
| `hP`, `hV0`: `P̄_G` and `V_{0,n}` as rounded PMFs; `r_n ≤ 16^{-12n}` (KSPrivacyComparisons, (A.53)–(A.54)) | construction of the comparison and reference laws, Lemma A.34 setting | o |
| `hTV`: (A.50) `‖P_G − P̄_G‖_TV ≤ e^{-10n}` (KSPrivacyComparisons, (A.56)) | Lemma A.29 TV bound plus `RandomSignRIP` | o |
| `hrun`: one volume estimate within relative error `ζ/32` with failure `≤ 1/8` (KSLogIntegral, A.28) | `LVVolume` applied to the normalized lift body (`normBody_liftFin_balls`, `wmem_normBody`, `volume_normBody`) | o |
| `hL`: rational evaluation of the log-estimate within `ζ/8` (KSLogIntegral, A.28) | A.30 rational `log` enclosures | o |
| `hF`, `hu`, `hg`: continuity of `F_G`, `u_G` on `B̂` and `0 ≤ g_y ≤ W` (KSLogIntegral, A.28) | Lemma 8.13 on the rational ball of Lemma A.26; public bound `W` | o |
| (A.62) stage hypotheses of `a62_utility_count` (KSUtility): term 1 `pBad ≤ C_g e^{-c_g n}`, useful-event split, (A.60) and (A.57) mixtures, Lemma A.35, canonicalization, depth (A.28), inner TV (A.52), averaged term 2 | `KSGlue.lemmaA25` (term 1), WP-J definitions of `a37Law` (splits, mixtures), Lemma A.35, (A.50)–(A.52) | o |
| `lemma8_18_latent` (KSUtility): `|⟪w_G, v*⟫| ≥ √(b − ν)` (first step of (8.28)); measurable unit top-eigenvector decoder on `B_G`; rational ball of A.26 in place of `B_G` | Lemma 8.13 / (8.28); `KSCompare.measurable_topEigvec_sketch`; `lemmaA26_params` | o |
| `a62_term2` (KSUtility): event domination `p̄ ≤ e^ξ 2^{1−α}(1+θ_n)^α p^{B_R}` | (A.42) with Lemmas 8.16, 8.17 (`KSCompare.comparison_density_envelope`) | o |
| A.34 evaluators `hk'`, `happrox`, `hs`, coin evaluator `rProb` (KSReferenceSimulation); `hrad : 16(1+σ²/α) ≤ R²` (`refReject_paper`) | A.30 enclosures; `KSPublicParams.leastRadius_spec` cast to ℝ | o |
| bridge from `refLaw`/label measures to the PMF-level `V0` of `KSCompare` (`hV0`): `(gaussLaw n v)[|B]` = normalized `referenceDensity` on `B_R` with `ακ = 1/v`; label measures as PMFs | WP-J | o |
| point-level symmetrization (`KSCachedWalk.symmetrize`) vs label-level | `KSA35.roundKernel_neg`, `bind_symmetrize_roundKernel` | P |
| `hA35 : A35Holds` (KSAlgorithmLaw) | `KSA35.dyadicFinite_A35` (needs `1 ≤ n`, `0 < h_y`, `0 < M`, `0 < v` from `KSPublicParams`) | P for `dyadicFinite`; computable evaluators open (A.30) |
| `hV`, `hW`: edge sensitivity `≤ guard n Δ` of the exact optima (KSAlgorithmLaw) | `KSA35.certificate_hV_hW` (from the fifth conclusion of `KSGlue.lemmaA25`, `Δ = ΓL`) | P |
| `hTVin` (A.50) | `KSField.hTVin_A50`, `hTVin_A50_of_LV07`, `rip_prob_of_RandomSignRIP` (needs sketch dimension `m ≥ C(δ,12) n`); its own inputs: `hA28` (A.28 per grid point), `hD` (Lemmas 8.13, A.26 per certified graph and RIP sketch), `FieldParams`, `WalkParams` (public parameters (A.39), (A.41)) | P relative to these |
| `henv` (A.54) | `KSField.henv_A54` (KSEnvelopeClose): identity `symDensity_eq_target`, `hpbar_A42`, Gaussian reference `gaussCond_eq_withDensity`, `gaussRef_round_eq`; only a.e. measurability needed | P relative to the hypotheses of `a37Law_private_closed` |
| `hPbar` (P7) | `KSField.hPbar_P7` (KSEnvelopeClose): Lemma 8.15 per RIP sketch; the `e^{±ξ/8}` comparison costs `ξ/4` (paper budget `4ξ`) | P relative to the hypotheses of `a37Law_private_closed` |
| privacy of `a37Law`, closed form | `KSField.a37Law_private_closed`, `a37Law_private_closed_dyadic` (for `dyadicFinite I`: `hA35`, `hV`, `hW` discharged). Left: cited LV07 constant and Prékopa, `FieldParams`/`WalkParams`/`EnvParams` (public parameters; `EnvParams.of_publicParams` exists, `FieldParams.of_publicParams` does not yet), `hA28`, `hA24`, `rip` probability (`rip_prob_of_RandomSignRIP`), and the per-(G,T) component data: `hD` (Valid), `hL` (`localized_of_lemmaA26` from `lemmaA26_params`), `heig` (Lemma 8.13, `gapped_of_lemma8_13`), `hsens` (`KSGlue.latentScore_edge_sensitivity`) | P relative to these |
| construction of the component data `D G T` | `KSField.componentOf` with `componentOf_valid`, `componentOf_localized`, `componentOf_gapped`, `componentOf_sens`, `FieldParams.of_publicParams` (KSComponentData); the chart is the top eigenvector oriented by `q_G` (the unoriented tie rule is not C²) | P |
| Lemma A.26 orientation step | proved inside KSComponentData (`chart_spec`, private): `q_Gᵀu(z) ≥ |⟨q,w⟩| − 3r > 0` on `U` for RIP sketches | P |
| `hXbar`: Lemma A.24 also returns `X̄_G ∈ 𝒦` with `s_G(X̄_G) ≥ ℓ_V` (needed by Lemma A.26); `A37Inputs.A24Spec` omits it, so it is a separate hypothesis of `a37Law_private_componentOf` | Lemma A.24 (`GLSWeakOptimization`) | o |
| privacy + utility with the same rational witnesses | `KSField.a37Law_private_rat` (KSComponentData): from `WalkWitness`, `BetheHessianInertia` (`1 < d`): `A37UtilityClause ∧ A37PrivacyClause` for every `prm`; privacy clause left with `WalkConstant` (LV07), `PrekopaMarginal`, `hrip` (`rip_of_signRIPConst` from `RandomSignRIP` via `signRIPConst_exists`), `hA24`, `hXbar`, `hA28`, `ParamsMatch`, `InputsMatch` | P relative to these |
| key cube: every queried grid key lies in `|g_i| ≤ Kgrid` (`Kgrid ≥ ⌈(R+1)/h_y⌉`) | not needed for `a37Run_law` (keys outside `keyBox` are never queried thanks to the ball test, and get the same default as `cacheLaw`); still a field of `FieldParams` in KSCachedField (A.28 accuracy at every queried key) | P for [F]; public parameter for [L] |
| utility of `a37Law` | `KSA37.a37Law_utility` (KSA37Utility): from `WalkWitnessAndInertia` via `lemmaA25`; leaves `A24Spec`, `A35Holds` (`dyadicFinite_A35`), `hTVin` (`KSField.hTVin_A50`, wired in `A37UtilityClause.cachedField`), and `hterm2` | P relative to these |
| `hterm2`: on useful graphs `P̄_G` fails (overlap `< a*`) with probability `≤ 2e^{2ξ}·11e^{-c_u n}` | `KSField.hterm2_useful`, `term2_sketch` (KSA37Term2); closed utility `a37Law_utility_rat_closed(_LV07)`; left: component data (`componentOf`), planted signal on `B̂` (needs the first step of (8.28) below), `A24Spec`, `A28Spec` | P relative to these |
| first step of (8.28) and the planted signal on `B̂` | `KSA37.planted_overlap_of_signal`, `componentOf_signal`, `planted_signal_useful` (KSWeakRecoveryLaw) | P |
| rational `t`, `s₀` in the utility theorem | `KSA37.a37Law_utility_rat` (KSA37UtilityRat): from the published `WalkWitness` and `BetheHessianInertia` (needs `1 < d`); from the original `WalkWitnessAndInertia` only `s₀` can be made rational (`a37Law_utility_ratShift`), because the inertia clause at one real `t` does not survive perturbation | P |
| oracle specifications A.24, A.27, A.28 (law level) | `GLSWeakOptimization`, `LVVolume` plus the reductions in A.24, A.27, A.28 | o |

### 0.6 Cost contracts of `KST81.theorem8_1_of_contracts`

The contract statements are the frozen definitions in `Solutions/KSTheorem81.lean`.
Each discharge below works for every public parameter bundle.

| Contract | Accepted discharge | Content |
|---|---|---|
| `ContractCertQ` | `KST81.contractCertQ` (`PolyContractCertQ.lean`) | Exact rational `Q_G` from `encodeGraph G`, in `encQMat` format. |
| `ContractA24` | `KST81.contractA24` (`KSContractA24.lean`), from `Cited.GLSWeakOptimization` | Uniform separation by exact symmetric elimination, query construction, and contraction and evaluation of the lower optima and near optimizer. |
| `ContractA28` | `KST81.contractA28` (`KSContractA28.lean`), from `Cited.LVVolume` and `Cited.GLSWeakOptimization` | Rational anchor, score, and chart evaluators. Uniform weak membership for every positive tolerance. One polynomial tape budget in unary graph order, with independent blocks and actual-query-length prefixes. Rational log evaluation, clamping, and median amplification. |
| `ContractEvaluators` | `KST81.contractEvaluators` (`PolyContractEvaluators.lean`) | All 13 rational evaluator and coin maps, meeting `A37FiniteSpecOK`. |
| `ContractRun` | `KST81.contractRun` (`KSRunAssembly.lean`) | One `RandAlg` whose output equals the encoded finite tape function and whose polynomial tape budget bounds `bitsA37`. |

The A.28 cache tests the key cube in exact arithmetic before making a volume query.
It returns zero outside the cube. On admitted keys, the query-name length is bounded
for every graph by a polynomial in its order. The certificate, near optimizer, and
anchor are recovered by uniform PolyBit maps, with polynomial encoding lengths on
all graphs. The sampled field meets the unmodified `A28Spec` at the specified
certified graph, RIP sketch, and in-range query points.

The current batch adds source files to the canonical tree. The six named tracked Lean
files match Git HEAD and the frozen `KSA24Oracle.lean` matches its starting checksum.

---

## 1. Top-level structure

Theorem 8.1 (p.60) is proved together with Proposition A.23 (p.222) in
"Proof of Proposition A.23 and Theorem 8.1" (pp.250–251), using Algorithm A.37 (p.250).
Algorithm 8.22 and its proof (pp.84–85) are the exact-arithmetic version; every one of
their steps is re-done with numerical geometry in A.4.7–A.4.9, and the A.4 versions are the
ones the final proof cites.

Algorithm A.37 (finite bits), in order:

1. `n = 0`: empty output; `1 ≤ n < n0`: uniform canonical labels. Else draw the exact
   dyadic repair coin (A.60), `λ_fin = 2 q0 2^{-29n}`; on success return uniform canonical labels.
2. Compute `Q_G` ((A.15)), the certified lower optima `ℓ_V, ℓ_W` (Lemma A.24) and the numerical
   depth `d̃(G)` ((A.27), Lemma A.25).
3. If `d̃ = 0` take the reference branch; else coin `v_n(d̃)` ((A.57)). Reference branch: dyadic
   mixture (A.55) of the finite Gaussian-reference sampler (A.53)/Lemma A.34 and uniform signs.
4. Inner repair coin `λ_n` ((A.51)); on success uniform labels.
5. Draw the sign map `T` ((A.17)); rational anchor `q_G` and ball `B̂_{G,T}` (Lemma A.26); finite
   simulation (Lemma A.33) of the cached Metropolis walk (Lemma A.29) whose cache entries come from
   the log-integral oracle (Lemma A.28) built on score/chart evaluations (Lemma A.27).
6. Round with dyadic coordinate coins ((A.46)), canonicalize, return.

Ingredient chain of the proof (pp.250–251).

| Step | Ingredient | Role |
|---|---|---|
| P1 | Lemma A.36: `Q_G = (1-λ_fin) P_fin + λ_fin U_can` is `2ε̄ ≤ ε` private | privacy |
| P2 | Lemma A.35: `‖P_fin − P^0‖_TV ≤ 2^{-30n}` on EVERY graph and sketch | privacy, utility, cost |
| P3 | (A.58): `P^0 = c_# P''` is `ε̄`-private (post-processing) | privacy |
| P4 | Lemma 5.1 on `C̃ = {d̃ > 0}` with depth `d̃` (Lemma A.25), reference `U_{2,n}`, constant `R_{2,n}` ((A.55)–(A.56)) | privacy, utility |
| P5 | Domination `P'_G ≤ R_{2,n} U_{2,n}` on `C̃`: (A.53) reference, (A.54) envelope from Lemmas 8.16, 8.17, 8.21 and the cached-density comparison (A.42) | privacy |
| P6 | (A.51): `P'` is `ε_p`-private on `C̃` by Lemma 8.20 | privacy |
| P7 | Comparison family `P̄` is `ε̄/8`-private on `C̃`: Lemma 8.15 on the rational balls (Lemma A.26) plus (A.42) | privacy |
| P8 | (A.50): `‖P_G − P̄_G‖_TV ≤ 2e^{-12n}` on `C̃`: Lemma A.29 TV bound plus RIP failure `≤ e^{-12n}` ([CP11]) | privacy, utility |
| U1 | (A.62) term 1: useful-graph event (A.29) by Lemma A.25 ← Lemma 8.11 ← Proposition 8.5 (Lemma 8.6), Lemma 8.4, (8.5) | utility |
| U2 | (A.62) term 2: `P̄_G` fails with prob. `≤ 2e^{2ξ} C_u e^{-c_u n}`: Lemma 8.18 (Lemma 4.2 and the ball rounding) on the rational balls, Lemmas 8.16, 8.17, (A.42) | utility |
| U3 | (A.62) term 3: inner repair loss (A.52) | utility |
| U4 | (A.62) term 4: extension loss `R_{2,n} e^{-s d̃}` by (5.2), (A.28), (A.20), (A.56) | utility |
| U5 | (A.62) terms 5–6: simulation `2^{-30n}` and final mixture `2 q0 2^{-29n}` | utility |
| U6 | (A.62) ⇒ `≥ 1 − e^{-c_1 n}` after enlarging `n0` | utility |
| C1 | Lemmas A.24, A.26, A.27 ([GLS93] + rational elimination), A.28 ([LV06]), walk length (A.41), A.30–A.35, Proposition 8.5's polynomial-time computation of `Q_G` | running time / random bits |

Structural facts that matter for planning.

1. Pure privacy on every graph depends on TV bounds, so it depends on everything that makes
   those bounds true: the RIP failure probability ([CP11]) in (A.50), the mixing of the
   cached walk (Lemma A.29: log-concavity via Prékopa, [LV07, Theorem 2.5], [LV07, Lemma 9.1]),
   the accuracy specification of the log-integral oracle (Lemma A.28), and the finite simulation
   (Lemmas A.30–A.35). A gap in any of these breaks privacy, not only utility.
2. [GLS93] and [LV06] enter only through specifications of oracles (A.24: one-sided certified
   lower values and an exactly feasible near-optimizer; A.27: interval enclosures; A.28: accuracy
   `ζ` with probability `1−ϑ`, bounded output). The privacy and utility proofs use only these
   specifications. So the Lean development can prove privacy and utility for every oracle meeting
   the specification, and use [GLS93]/[LV06] only to show that the PolyBit implementation meets it.
   The walk itself is part of the algorithm, so [LV07] and Prékopa cannot be pushed out that way.
3. Section 8.1's Theorem 8.2 (constant privacy) is NOT on the path, except for the "SDP geometry"
   paragraph ((8.5)) and the gap argument preceding (8.10), which Lemma 8.11 reuses.
   Lemmas A.14–A.16 are used only by Theorem 8.2 and are off the path.

---

## 2. Statements, in proof order

### Block A. Inputs from Section 8.1

#### E01. Lemma 8.3 (Clipped randomized rounding), p.65
- Content: `x ∈ ℝ^n`, `‖x‖ ≤ 1`, `|⟨x,x*⟩| ≥ a`, `x* ∈ {±1/√n}^n`; independent coins with bias
  `clip(2a√n x_i)`; `E|⟨x̂,x*⟩| ≥ a²`, `Pr(|⟨x̂,x*⟩| ≥ a²/2) ≥ 1 − e^{-na⁴/8}`.
- Uses: Hoeffding. Cites: none.
- Role: utility. On the Theorem 8.1 path only as the template for the final rounding (the bound
  `|u − clip u| ≤ u²/4`), reused by Lemma 8.18 and the A.23 proof.
- Lean: PROVED. `KS1694Rounding.lemma8_3_expectation/_tail/_success_probability/_half_signal`
  (KSRoundingProbability.lean:347–379); law = product of Bernoulli coordinate laws.
- Risks: none.

#### E02. Lemma 8.4 (Sparse bounded differences), p.66
- Content: independent edges, `p_ij ≤ 2d/n`, `f` with edge sensitivity `Λ/n`:
  `Pr(f ≤ Ef − t) ≤ exp(−nt²/(2(dΛ² + Λt/3)))`.
- Uses: Doob martingale/Bernstein (proved inline). Cites: none.
- Role: utility (Lemma 8.11, A.25 statistical part).
- Lean: PROVED. `KS1694SparseConcentration.lemma8_4` (KSSparseConcentration.lean:223), on the
  product law over `Fin (n.choose 2) → Bool`; no concentration premise.
- Risks: none.

#### E03. Equation (8.5) ("SDP geometry" paragraph), p.63
- Content: if `λ_2(Q) ≤ 0`, `(v*)ᵀQv* ≥ η`, row sums `≤ K`, `Γ = 2+4K/η`: the penalized SDP over
  `𝒦 = {X ⪰ 0, Tr X = 1, X_ii ≤ Γ/n}` has unique optimizer `wwᵀ`, `⟨w,v*⟩² ≥ ρ² = η/(2K)`, and
  `V_G − s_G(X) ≥ (η/2)(1 − wᵀXw)` on `𝒦`.
- Uses: first-order optimality, spectral theorem. Cites: none.
- Role: utility (Lemma 8.11 / A.25 on the certificate event).
- Lean: PROVED. `KS1694SDP.penalized_sdp_geometry` (KSSDP.lean:41).
- Risks: none.

#### E04. Gap bounds preceding (8.10), pp.63–64
- Content: on (8.3), `A_G ≥ ην/2` (spectral cap `X ⪯ (1−ν)I`) and `J_G ≥ ηρ²/32`
  (planted cap `(v*)ᵀXv* ≤ ρ²/8`).
- Uses: E03, Cauchy–Schwarz. Cites: none.
- Role: utility.
- Lean: PROVED. `KS1694SDPGaps.certificate_restricted_gap_bounds` (KSSDPGaps.lean:122).
- Risks: none.

#### E05. Proposition 8.5 (Bethe–Hessian certificate), p.67, proof p.70
- Content: fixed `K, L, η > 0`; `Q_G` symmetric with `‖Q_G‖_{∞→∞} ≤ K` and
  `‖Q_G − Q_{G'}‖_{1,1} ≤ L` on every graph (8.12); for balanced `x*`, w.p. `1 − o(1)`,
  `λ_2(Q_G) ≤ 0` and `(v*)ᵀQ_Gv* ≥ η` (8.13), uniformly in `x*`; `Q_G` computable in polynomial time.
- Uses: E06–E09, (8.18). Cites: [MRW24], [BLM18] through E06.
- Role: (8.12) privacy (via `Δ = ΓL`) and utility; (8.13) utility; computability cost.
- Lean: PROVED relative to Lemma 8.6 (math). `KSCert.certQ_bounds` (KSCertificate.lean:42),
  `KSCert.certificate_probability` (KSCertificateProbability.lean:58, hypothesis
  `WalkWitnessAndInertia d γ`), `KSCert.certificate_event_probability`
  (KSCertificateBridge.lean:100). Polynomial-time computation: OPEN (WP-K).
- Risks: the Lean certificate uses real `t`; see E10.

#### E06. Lemma 8.6 (Walk witness and inertia), p.67
- Content: fixed `B, ℓ, 1/(dγ) < t < 1/√d`, `α_w > 0`: under iid uniform labels,
  `(1/n) σᵀW_G H_G W_G σ ≥ α_w` w.p. `→ 1`; for balanced fixed labels `H_G` has `≤ 2` positive
  eigenvalues w.p. `→ 1`.
- Cites: [MRW24, Algorithm 4.1 (1)–(3), Lemma 5.14], [MRW24, Lemma 5.4] (Ihara–Bass inertia),
  [BLM18, Section 3.2, Theorem 4]; interlacing.
- Role: utility.
- Lean: CITED. `KSMain.WalkWitnessAndInertia` (KSMainStatement.lean:208), used as hypothesis.
  Not compared with MRW24/BLM18 (sources not local).
- Risks: (i) the Lean Prop gives ONE real `t`; the bit-model algorithm needs a rational `t`
  (E10). The sources support a stronger statement (any `t` in a small interval above `1/(dγ)`,
  and inertia for every fixed `t < 1/√d`), which is what A.4.1 uses. (ii) MRW24 Lemma 5.14 is for
  iid labels; the transfer is Lemma 8.8 (done).

#### E07. Lemma 8.7 (Local bounds), p.68
- Content: `W_G`, `H_G` and fixed polynomials/products in them have constant row/column sums and
  constant entrywise-ℓ1 edge sensitivity on every graph.
- Lean: PROVED. `KSCert.LocalBounds` (KSLocalBounds.lean:139) with `.add/.mul/.pow`,
  `walkMatrix_localBounds` (KSWalkBounds.lean:318), `filteredBetheHessian_localBounds`
  (KSTruncationBounds.lean:433). Constants as in the paper.
- Role: privacy (sensitivity `L`). Risks: none.

#### E08. Lemma 8.8 (Balanced witness and cross term), p.68
- Content: walk witness `α_w/2` for every balanced labelling; normalized cross term `≤ δ` w.p. `1−ε`.
- Lean: PROVED. `KSCert.balanced_witness` (KSBalancedWitness.lean:364), `KSCert.cross_term_small`
  (KSCrossTerm.lean:142). The transfer compares expectations under two product measures instead of
  the paper's coupling.
- Role: utility. Risks: none.

#### E09. Lemma 8.9 (Positive polynomial pivot), p.69
- Lean: PROVED. `KSCert.positive_polynomial_pivot` (KSPivot.lean:278), form without `√n`.
- Role: utility. Risks: none.

#### E10. Equation (8.18) / (A.15) and the rational construction (A.4.1), pp.69, 223
- Content: `Q_G = W H W − (W H h)(W H h)ᵀ / max{nK₀/(2k), hᵀHh} − s₀ I`, `h = U^k 1`; all constants
  rational; rational `t` chosen "sufficiently close" to the Lemma 8.6 value; witness margin persists
  under small changes of `t`; inertia uses only the strict interval.
- Uses: E05, E06. Cites: none beyond E06.
- Role: privacy, utility, cost (rational arithmetic).
- Lean: PARTIAL. `KSCert.certQ` (KSCertificateMatrix.lean:222) is exactly (A.15) over `ℝ`, with
  `K₀ = certK₀ B t = |t|B + 1 + t²(B+1)`. Missing: rational `t, s₀`; the perturbation argument;
  rational upper bounds `K', L'` and lower bound `η'` (harmless: Lemma 8.11 holds with any row bound
  `K' ≥ K` and any `η' ≤ η`); the fact `η ≤ K` used in A.4.3.
- Risks: as stated, Lemma 8.6 does not license "inertia uses only the strict interval"; either
  strengthen the hypothesis (WP-B) or prove the perturbation for the witness and assume inertia for
  every `t` in the interval.

### Block B. Section 8.2

#### E11. Lemma 8.10 (A common direction on certified graphs), p.72
- Content: `G ∈ 𝒞 = {A_G > h}`, `X ∈ 𝒦`, `s_G(X) ≥ V_G − h/2` ⇒ `w_Gᵀ X w_G > 1 − 5ν` and
  `‖X − w_Gw_Gᵀ‖_* ≤ 2√(5ν)`; `w_G` a top unit eigenvector of an optimizer `X_G`.
- Uses: concavity of `s_G`. Cites: none.
- Role: privacy (Lemma 8.12, A.26), utility.
- Lean: PROVED for the uses. `KS1694Direction.certified_common_direction`
  (KSCertifiedDirection.lean:224) gives `1 − 5ν <` the quadratic form. The nuclear-norm conclusion is
  replaced by `certified_sketch_localization` (line 244): `‖A(X − w_Gw_Gᵀ)‖² < 10(1+δ)ν` under rank-two
  RIP, which is stronger than the paper's `√(1+δ)·2√(5ν)` and is the only downstream use in Lemma 8.12.
- Risks: A.26 uses two other nuclear-norm facts (`‖uuᵀ − wwᵀ‖_* = 2√(1−⟨u,w⟩²)`,
  `‖T(H)‖ ≤ √(1+r)‖H‖_*`); both can be replaced by rank-two RIP on `uuᵀ − wwᵀ` (rank ≤ 2).

#### E12. Lemma 8.11 (Certified depth and planted signal), p.72; definitions (8.19)–(8.21), p.71
- Content: `b = ρ²/8`, `r = √b/1000`, `ν = r²/10⁶`, `h = ην/16`, `Δ = ΓL`,
  `dep(G) = n(A_G − h)_+/(2Δ)`; `dep` vanishes off `𝒞`, has edge sensitivity `≤ 1`; for even
  `n ≥ n0`, balanced `x*`: w.p. `≥ 1 − C_g e^{-c_g n}`, `A_G ≥ 2h`, `(v*)ᵀX_Gv* > b` for every
  optimizer, `dep(G) ≥ hn/(2Δ)` (8.22).
- Uses: E02, E03, E04, E05. Cites: none.
- Role: utility (probability; reused by A.25). The deterministic depth facts are superseded by A.25.
- Lean: PROVED relative to Lemma 8.6. `KS1694ActualUsefulGraph.lemma8_11_from_lemma8_6`
  (KSCertificateBridge.lean:148) for the actual `certQBits`, failure `2 exp(−sourceRate·n)` with
  `sourceRate > 0` independent of `n` and `x*`; `depth_coordinateBound` (KSActualUsefulGraph.lean:271),
  `depth_vanishes` (line 280). Maxima are attained `sSup`s (`value_isGreatest` etc.).
- Risks: none.

#### E13. Latent score and latent privacy ((8.23)–(8.25)), p.73
- Content: `m = ⌈C_A n⌉` (A.4: `m = ⌈√(C_T n)⌉²`), `a = h/(100(1+δ))`, `w = 1 + 1000h/r²`,
  `β = 200(C_A log 2 + 10)/h`; `F_G(z) = max_{X∈𝒦}{s_G(X) − w‖A(X) − z‖²} − a‖z‖²` on
  `𝒵 = [−3,3]^m`, `μ_G ∝ e^{nβF_G}`; `F_G` has sensitivity `Δ/n` for every map, so `μ_G` is
  `2βΔ`-private on every graph; `F_G + a‖·‖²` concave.
- Uses: E05 (8.12), score sensitivity. Cites: none.
- Role: privacy (Lemmas 8.15, 8.21), utility.
- Lean: PARTIAL. `KS1694Latent.latentScore` (KSLatentScore.lean:33), attainment
  `latentScore_isGreatest` (line 50), `latentScore_midpoint_concave` (line 348);
  `Powered.gibbsLaw_private_of_score_sensitivity` (KSPoweredPrivacy.lean:151) proves `2c`-privacy
  of a Gibbs law from pointwise sensitivity `c`. Missing: `|F_G − F_{G'}| ≤ Δ/n` for `latentScore`
  (not stated anywhere); positivity/finiteness of the Gibbs normalizer on the cube; measurability.
- Risks: none mathematically.

#### E14. Lemma 8.12 (Localization of the latent distribution), p.73
- Content: `G ∈ 𝒞`, RIP rank 2 with `δ_A = r`: `B_G = z_G + r𝔹 ⊆ 𝒵` with `z_G = A(w_Gw_Gᵀ)`;
  `F_G(z) ≥ max F_G − h/100 ⇒ ‖z − z_G‖ ≤ r/100`; `μ_G(𝒵 \ B_G) ≤ e^{-9n}` (8.26), via the
  midpoint map `Ψ(z) = (z + z*)/2` (Jacobian `2^{-m}`), `E e^{nβf/2} ≤ 2^m`, Markov and
  `m log 2 − nβh/200 ≤ −10n`.
- Uses: E11, E13. Cites: none.
- Role: privacy (8.15, 8.16, A.26), utility.
- Lean: PARTIAL. Deterministic part PROVED: `KS1694Latent.near_global_latent_localization`
  (KSLatentScore.lean:281), `good_ball_in_cube` (262), `exists_global_latent_maximum` (218),
  `latent_gap_midpoint` (377, the inequality `f(Ψ(z)) ≤ f(z)/2`). Missing: the measure-theoretic tail
  (change of variables under the homothety, Markov), and the parameter arithmetic.
- Risks: none.

#### E15. Lemma 8.13 (Smooth eigenvector), p.74
- Content: on `B_G`: `‖A*z − w_Gw_Gᵀ‖_op ≤ δ + √(1+δ) r ≤ (2+1/1000)r`; top eigengap `> 0.99`;
  unique unit top eigenvector `u_G(z)` with `w_Gᵀu_G > 0`, smooth near `B_G`,
  `‖u_G − w_G‖ < 3r`, `‖Du_G[v]‖ ≤ 2‖v‖`, `‖D²u_G[v,v]‖ ≤ 6(1+δ)‖v‖²` (8.27); if
  `(v*)ᵀX_Gv* > b`, a fixed sign `s*` gives `⟨u_G(z), s*v*⟩ ≥ √b/4` (8.28).
- Uses: RIP polarization, Weyl, first/second-order perturbation, `Π(z)w_G/‖Π(z)w_G‖`.
- Role: privacy (8.14 → mixing; 8.15 common domain, continuity of charts), utility ((8.28)).
- Lean: PARTIAL (first display only). `KS1694RIP.decoded_psd_error` (KSRIPOperator.lean:149) with
  `X = projector w` gives the operator bound; `adjoint_operator_norm` (135). Eigengap, orientation,
  smoothness, derivative bounds, (8.28): OPEN.
- Risks: Mathlib (pinned) has no Weyl/Courant–Fischer inequality for eigenvalues and no
  differentiability of eigenvectors/spectral projectors. The derivative-free route (local midpoint
  concavity from a second-difference bound `‖u(z₁)+u(z₂)−2u(z̄)‖ ≤ c‖z₁−z₂‖²`) needs slack in the
  second scale condition; the proof's `√17‖E‖²/gap² ≈ 4.2(1+δ)` leaves slack below `6(1+δ)`.

#### E16. Parameters (8.29)–(8.31) and §8.2.7 (radius choice), pp.74–75, 80
- Content: `α = min{1/2, ε/(32βΔ)}`, `s = ε/2`, `R = 4√(1+σ²/α)`, `b_σ = αR/σ²`; `σ` large with
  `2R/σ² ≤ 9/2`, `6(R+2)(1+δ)/σ² ≤ 2βa`, `b_σ ≤ sh/(8Δ)`; possible since `R ≍ σ/√α`.
- Role: all. Lean: OPEN (A.4.3 version, E40, is the one needed).
- Risks: none.

#### E17. Lemma 8.14 (Log-concavity of a localized component), p.75
- Content: `ψ(z,y) = βF(z) − ‖y − u(z)‖²/(2σ²)` jointly concave on `B_G × B_{R+1}`; marginal
  `J⁺(y) = ∫_{B_G} e^{nβF}φ_σ(y − u(z)) dz` log-concave on `B_{R+1}`; `p⁺` log-concave on `B_R`.
- Uses: E13 (concavity of `F + a‖·‖²`), E15 ((8.27)), E16 ((8.31)), Prékopa (marginals of
  log-concave functions).
- Cites: NONE in the paper. The marginal step is [LV06, Theorem 3.1] = [LV07, Theorem 5.1]
  (Dinghas–Leindler–Prékopa), checked in the local PDFs.
- Role: privacy and utility (convexity of the lift in A.28; conductance in A.29).
- Lean: OPEN. The cited input is now stated (definition only) as `PurePrivacy1694.Cited.PrekopaMarginal`
  (CitedAnalysis.lean:56): for log-concave measurable `f` on `E n × E m` with integrable slices, the
  marginal over the second factor is log-concave. Apply it to `exp ψ · 1_{B̂} · 1_{B_{R+1}}` with the
  factors ordered `(y, z)`.
- Risks: Prékopa uncited in the paper; Mathlib has no Prékopa–Leindler, Brunn–Minkowski or log-concave
  measures, so it stays a hypothesis.

#### E18. Regularity paragraph after Lemma 8.14, p.75
- Content: `F_G` Lipschitz of constant order on `B_G`; log-integrand Lipschitz/oscillation `O(n)` in `z`;
  `α log J⁺` is `L_y = αn(R+2)/σ²`-Lipschitz on `B_{R+1}`.
- Uses: E15. Role: privacy, utility, cost (inputs to A.28/A.29). Lean: OPEN.
- Risks: the `L_y` claim needs differentiation under the integral sign (A.4.5 restates it).

#### E19. Orientation and symmetrization ((8.34)–(8.37)), p.76
- Content: kernel `Pr(x̂_i = 1 | y) = (1 + clip(√n y_i/M))/2`, `M = 16R²/√b`; `c(x) = x₁x`,
  `|⟨c(x),x*⟩| = |⟨x,x*⟩|`; `r(−y) =_d −r(y)`, `S r(Y) =_d r(SY)`; `J⁻(y) = J⁺(−y)`;
  `p^sym = (p⁺(y)+p⁺(−y))/2 = ((J⁺)^α + (J⁻)^α)/(2Z⁺)` on `B_R`.
- Role: privacy (reduces canonical output to `p^sym`), utility.
- Lean: PARTIAL. `KS.canonicalization_preserves_absoluteOverlap` (KSCanonical.lean:50);
  `Powered.poweredDensity_normalizer_eq_two` (KSPoweredPrivacy.lean:213) gives (8.37)'s normalizer;
  `PComp.symmetrizedLaw_eq_poweredComponentLaw` (KSPoweredComparison.lean:132). Missing: (8.35) for the
  measure-level rounding kernel, and `c_# L(r(Y)) = c_# L(r(SY))`.
- Risks: `KS.sign` (KSCanonical.lean:19) maps `false ↦ +1`, while `KSMain.sign` maps `true ↦ +1`.

#### E20. Lemma 8.15 (Privacy of the symmetrized distribution), p.77
- Content: if `(1 + e^{2βΔ})e^{-9n} ≤ 1/2`, for every RIP map `{p^sym_G : G ∈ 𝒞}` is
  `ε_sym = 2αβΔ + 2α log(1 + 2e^{2βΔ}e^{-9n/2})`-private between adjacent certified graphs.
  Proof: common domain `A = B_G ∩ B_{G'}`, (8.39) masses, charts agree up to one sign `s₀` on `A`
  (connectedness), Gaussian ratio (8.40) `≤ e^{2nR/σ²}`, tail factor `t_n` (8.41), aligned comparison
  (8.42), power and sum over signs.
- Uses: E13, E14, E15 (simple top eigenvalue, continuity), E16. Cites: none.
- Role: privacy.
- Lean: PARTIAL. `Powered.poweredComponentLaw_private` (KSPoweredPrivacy.lean:263) proves the powering,
  sign-sum and normalization step FROM the aligned comparison (8.42) as hypothesis `halign`;
  `gaussianKernel_unit_ratio` (34) is (8.40); `restore_common_domain` (56) is the algebra of (8.42).
  Missing: deriving (8.42) (integral comparisons on `A`, (8.39) from latent privacy and tails, the
  sign `s₀`), positivity/finiteness of the powered normalizers (still hypotheses `h0`, `htop`).
- Risks: A.4.7 applies it with the rational balls `B̂_{G,T}`; state it for any convex balls with the
  tail bound, not for `B_G`.

#### E21. Lemma 8.16 (Localization of the powered comparison distribution), p.78
- Content: with `θ_n = 2e^{-9n/2}`: `(1+θ_n)^{-α} p_G^{B_R} ≤ p_G^loc ≤ (1+θ_n)^α p_G^{B_R}` on `B_R`,
  where `p^loc ∝ (J⁺ + J⁻)^α` and `p_G ∝ q_G^α`,
  `q_G(y) = ∫_𝒵 e^{nβF_G}[φ_σ(y − φ(z)) + φ_σ(y + φ(z))]dz`, `φ` a top eigenvector with a fixed tie rule.
- Uses: E14 (tail), (8.40). Cites: none.
- Role: privacy (domination (A.54)), utility.
- Lean: PARTIAL. Only (8.40) (`gaussianKernel_unit_ratio`). The integral comparison and normalization: OPEN.
- Risks: measurability of the tie-broken `φ` is not discussed in the paper (it enters only through
  `φφᵀ`, continuous where the top eigenvalue is simple).

#### E22. Lemma 8.17 (Comparison of the two powered laws), p.79
- Content: `2^{α−1} p^loc ≤ p^sym ≤ 2^{1−α} p^loc` on `B_R`.
- Lean: PROVED. `PComp.lemma8_17` (KSPoweredComparison.lean:144, every event) and
  `PComp.lemma8_17_density` (line 193, pointwise).
- Role: privacy (A.54), utility. Risks: none.

#### E23. Lemma 4.2 (utility for an arbitrary smoothing parameter), p.25
- Content: `P` on the unit ball, `Pr(|⟨U,v₀⟩| ≥ a) ≥ 1 − β`; smoothing by `N(0,σ²I/n)`, flattening
  `q^θ`, `0 < θ ≤ 1/2`: `Pr(‖Y‖ > 4 max{1,σ/√θ}) ≤ e^{-n}` (4.3);
  `Pr_{p_g}(|⟨Y,v₀⟩| < a/2) ≤ 2e^{-θna²/(8σ²)}` (4.5); `p ≤ A_σ p_g` on the ball (4.7),
  `A_σ = (1 + β/(1−β) exp((8n/σ²) max{1,σ/√θ}))^θ`.
- Uses: χ² MGF, monotone likelihood ratio, concavity of `t ↦ t^θ`. Cites: none.
- Role: utility.
- Lean: OPEN (Section 4 is not formalized).
- Risks: none found; the MLR step needs differentiation under the integral sign.

#### E24. Lemma 8.18 (Utility of the full powered distribution), p.79
- Content: on (8.22) and RIP: rounding a draw from `p_G^{B_R}` with (8.34) gives overlap
  `< b/(512R²)` w.p. `≤ C_u e^{-c_u n}`. Proof: Lemma 4.2 with amplification `2α`, `θ = α`,
  `a = √b/4`, `β = e^{-9n}`, `A_σ ≤ 2` from `2R/σ² ≤ 9/2`; failure `e^{-n} + 4e^{-αnb/(128σ²)}`;
  conditioning on `B_R`; signed expected overlap `≥ √b/(8M) − R²/M² = √b/(16M)`; Hoeffding.
- Uses: E14, E15 ((8.28)), E16, E23, E01-style rounding.
- Role: utility.
- Lean: PARTIAL. The rounding step is PROVED in the A.23 form (with `t_b`):
  `KS1694BallRounding.ball_rounding_failure` (KSBallRounding.lean:119), failure
  `exp(−n t_b²/(2048M²))`, `M = 16R²/t_b`. Missing: Lemma 4.2 and its instantiation.
- Risks: needs a measurable `φ` (E21).

#### E25. Lemma 8.19 (Distributional guarantee for one powered component), p.80
- Content: a procedure `Y_{G,A}` with `‖L(SY) − P̄‖_TV ≤ e^{-An}` and `e^{±ξ}` pointwise comparison
  to `p^sym`; proof in A.4.2 (exact arithmetic, SDP oracle).
- Lean: SUPERSEDED by Lemma A.29 (E48), which the A.23 proof uses. Only A.4.2's mixing argument (E35) is
  load-bearing.

#### E26. Comparison family and (8.48), p.81
- SUPERSEDED by (A.50) (E54).

#### E27. Lemma 8.20 (Privacy repair for total variation error), p.81
- Content: `Ω` finite, `|Ω| = N`; `P̄` `ε_a`-private, `‖P_D − P̄_D‖_TV ≤ τ`;
  `λ = N(1+e^{ε_a})τ/(e^{ε_p} − 1 + N(1+e^{ε_a})τ)`; `Q_D = (1−λ)P_D + λU` is `ε_p`-private,
  `‖Q_D − P_D‖ ≤ λ`, `‖Q_D − P̄_D‖ ≤ λ + (1−λ)τ`; also for larger weights.
- Cites: [BV19, Lemma 3.2] (attribution; the paper's proof is self-contained).
- Role: privacy (P6), utility (U3).
- Lean: PROVED. `FRep.lemma8_20` (KSFiniteRepair.lean:234), `FRep.lemma8_20_largerWeight` (252),
  for PMFs on a `Fintype`, privacy as `SBM.Gated.PureDP`.
- Risks: none.

#### E28. (8.50)–(8.51), p.82
- SUPERSEDED by (A.51)–(A.52) (E54).

#### E29. Lemma 8.21 (Privacy and Gaussian envelope of the full comparison law), p.82
- Content: for every map, `p_G` and `p_G^{B_R}` are `ε_i = 2αβΔ`-private on all graphs;
  `e^{-b_σ n} p_ref ≤ p_G^{B_R} ≤ e^{b_σ n} p_ref` on `B_R`, `p_ref ∝ e^{-αn‖y‖²/(2σ²)} 1_{B_R}`
  (cosh identity for unit centres).
- Uses: E13. Cites: none.
- Role: privacy (domination (A.54)), utility.
- Lean: PARTIAL. `GEnv.poweredGaussianLaw_private` (KSGaussianEnvelope.lean:487) and
  `GEnv.poweredGaussianLaw_envelope` (259), `gaussianPair_eq_cosh` (89),
  `KS.GaussianReference.reference_normalizer` (KSGaussianReference.lean:66) for the ball-restricted law.
  Remaining hypotheses: measurability of `z ↦` kernel (needs a measurable tie-broken `φ`), Gibbs
  normalizer nonzero/finite, score sensitivity (E13). The full-space `p_G` is not covered; only
  `p_G^{B_R}` is used downstream.
- Risks: E21's measurability point.

#### E30. (8.54)–(8.58), p.83
- SUPERSEDED by (A.53)–(A.56) (E55, E56).

#### E31. Lemma 5.1 (Privacy extension by a dominating reference), p.28; (5.2)
- Content: certified `ε₀`-privacy, `P_D ≤ R U`, depth `≥ 0`, vanishing off the class, sensitivity
  `≤ 1` ⇒ extension is `(ε₀+s)`-private on all inputs and `‖P̃_D − P_D‖_TV ≤ R/(e^{s·dep}+R−1) ≤ Re^{-s·dep}`.
- Role: privacy (P4), utility (U4).
- Lean: PROVED. `PurePrivacy1694.lemma_5_1` (PrivacyExtension.lean:103), arbitrary measurable output space.
- Risks: none.

#### E32. (8.59)–(8.60), p.84
- SUPERSEDED by (A.57)–(A.58) (E57).

#### E33. Algorithm 8.22 and (8.61), p.85
- SUPERSEDED by Algorithm A.37 and (A.62) (E60, E61).

### Block C. Appendix A.2

#### E34. Lemma A.13 (Certified score evaluation and public decoding), p.208
- Content: for the elliptope; GLS weak optimization plus "contract toward the interior point" gives
  an exactly feasible rational point with objective loss `≤ ξ`.
- Role: template only. Lemmas A.24 and A.27 cite "the form used in Lemma A.13" and repeat the argument
  for their own spectrahedra. Not needed as stated.
- Lean: OPEN (not needed). Lemmas A.14–A.16: off the path (Theorem 8.2 only).
- Risks: [GLS93] is cited without a theorem number here and in A.24. The local book confirms the
  needed statement is Corollary (4.2.7) (weak separation ⇒ weak optimization for a circumscribed body),
  with WOPT as in (2.1.10): `y ∈ S(K,ε)` and `cᵀx ≤ cᵀy + ε` on `S(K,−ε)`. The paper's loss bound
  `Bη(1+U/r)` follows by the erosion argument written in A.13.

### Block D. Appendix A.4

#### E35. A.4.2 "Mixing for a fixed approximate density" (unnumbered), pp.224–225
- Content: log-concave `π` on a ball of radius `R*` in dimension `d*`, `log π` `L`-Lipschitz; lazy
  Metropolis ball walk with radius `ℓ = min{1/(2(1+L)), R*/(10√d*)}`; constant in-support fraction,
  acceptance `≥ e^{-1/2}`; overlap of one-step laws at distance `≤ cℓ/√d*`; isoperimetry gives
  `Φ ≥ cℓ/(R*√d*)` (cross-ratio distance `≥` Euclidean`/(2R*)`); warm start ⇒ mixing
  `O(Φ^{-2} log(M/δ))`; transfers to densities within `e^{±O(ξ)}` by comparing stationary masses and
  symmetric Metropolis flows.
- Uses: E17. Cites: [LV07, Theorem 2.5], [LV07, Lemma 9.1].
- Role: privacy and utility (TV bound of A.29), cost (walk length).
- Lean: PARTIAL (concurrent files). `PurePrivacy1694.BallWalk.stepMeasure` and `proposal`, `accept`,
  `weightLaw`, `walkRadius = min{1/(2(1+L)), R/(10√d)}` (KSBallWalk.lean:37–61);
  `stepMeasure_isProbability` (BallWalkKernel.lean:167), `exists_stepKernel` (203),
  `stepMeasure_reversible` (310), `stepKernel_stationary` (324), for weights positive exactly on
  `B(0,R)`. The mixing statement is the TARGET `BallWalkMixing` (KSBallWalk.lean:75), taking
  `LV07Isoperimetry → LV07Mixing →` and concluding `TV ≤ δ` after `C(R²d/ℓ²) log(M/δ)` steps for any
  weight within `e^{±ξ}` of a log-concave, `L`-log-Lipschitz density. Not proved: one-step overlap,
  conductance, the transfer to the perturbed weight, the mixing bound.
- Risks: `BallWalkMixing` uses `R/(10√d)` (the A.4.2 radius) while Lemma A.29 uses `R/(10n)`; the target
  covers A.29 only if it is applied with `L` enlarged so that `walkRadius` is the A.29 radius, or restated
  for any `ℓ ≤ walkRadius`. Constants are not explicit ("sufficiently small constant", "constant fraction",
  `C_mix` "sufficiently large universal constant" in (A.41)); a formal proof must fix them.
  Citations checked in the local LV07: Theorem 2.5 is exactly
  `π_f(S₃) ≥ d_K(S₁,S₂) π_f(S₁) π_f(S₂)` for log-concave `f` with support `K`; Lemma 9.1 is the
  s-conductance bound `|σ^m(S) − π(S)| ≤ H_s + (H_s/s)(1 − Φ_s²/2)^m` (LS93 Corollary 1.6(b)).
  With an `M`-warm start `H_s ≤ Ms`, and `Φ_s ≥ Φ`, so `TV ≤ δ` after `(2/Φ²) log(2M/δ)` steps.
  The paper's use is within the cited statements. Mathlib has no conductance theory for
  continuous-state chains.

#### E36. A.4.2 "Runtime-capped integral estimation" (unnumbered), p.225
- SUPERSEDED by Lemma A.28 (E46), which repeats it with explicit constants. Inconsistencies with A.28:
  `j = ⌈max{2W, 4W²/ζ}⌉` vs `j ≥ max{2, 2W, 16W²/ζ}`; lift accuracy `e^{-ζ/4}` vs `e^{-ζ/16}`; LV06 failure
  `1/16` vs `1/32`. Formalize the A.28 version.

#### E37. A.4.2 "A fixed field of cached estimates" (unnumbered), pp.225–226
- SUPERSEDED by the A.4.5 cached field (E47). Inconsistencies: mesh `ξ/(64(1+L_y)√n)` with
  `L_yℓ_grid√n ≤ ξ/32` vs `h_y ≤ ξ/(64(1+L_y)n)` with `≤ ξ/64`; per-point failure `δ_n/(4N_grid)` vs
  `2^{-20n}/(4N_grid)`. Formalize the A.4.5 version.

#### E38. A.4.2 "The auxiliary reference sampler" (unnumbered), p.226
- Content: proposals `N(0, σ²I/(αn))`, accept first in `B_R`, `q_n ≤ 1/16` by Markov,
  fallback `y = 0`, `r_n ≤ e^{-12n}`, `V_n = (1−r_n)V_{0,n} + r_nU_{1,n}`, `V_{0,n} ≤ 2V_n`.
- SUPERSEDED by (A.53) (E55) and Lemma A.34 (E53). Inconsistency: `K_ref = ⌈12n/log 16⌉` (p.226) vs
  `12n` (pp.246–247); both give `r_n ≤ e^{-12n}`.

#### E39. A.4.2 "Arithmetic work of the comparison construction", p.226
- Exact-arithmetic model; not needed for the bit-model statement.

#### E40. A.4.3 Public rational parameters (A.16)–(A.22), pp.227–228
- Content: rational `ε̄ ≤ min{1, ε/2}`; `Γ = 2+4K/η`, `Δ = ΓL`, `b = η/(16K)`,
  rational `r` with `b/(4·10⁶) ≤ r² ≤ b/10⁶`, `δ_T = r`, `ν = r²/10⁶`, `h = ην/16` (A.16);
  `k_T = ⌈√(C_T n)⌉`, `m = k_T² ≤ 4C_T n` (A.17); `a = h/(100(1+r))`, `w = 1 + 1000h/r²`,
  `β = 200(4C_T + 10)/h` (A.18), so `m log 2 − nβh/200 ≤ −10n`; `α = min{1/2, ε̄/(32βΔ)}`,
  `ξ = ε̄/64`, `ε_a = ε̄/4`, `ε_p = s = ε̄/2` (A.19); integer `σ` doubled until (A.20):
  `2R/σ² ≤ 9/2`, `6(R+2)(1+r)/σ² ≤ 2βa`, `b_σ = αR/σ² ≤ sh/(32Δ)` with `R` least integer,
  `R² ≥ 16(1+σ²/α)`; `t_b = 1000r`, `M = 16R²/t_b`, `a* = t_b²/(512R²) ≥ b/(2048R²)` (A.21);
  `n0 ≥ max{4, 4Δ/h, (1+γ)d}` and (A.22): `(1+e^{2βΔ})e^{-9n} ≤ 1/2`,
  `α log(1+θ_n) ≤ ξ`, `α log(1 + 2e^{2βΔ}e^{-9n/2}) ≤ ξ`; plus the enlargements for A.25, `A_σ ≤ 2`,
  and (A.60).
- Uses: E05, E06 (constants), [CP11] (`C_T`). Role: all.
- Lean: OPEN. Only `KS1694Latent.regularization/residualWeight/spectralTolerance` (KSLatentScore.lean:25–27)
  and `KS.repairWeight`/`simulationTolerance` (KSPrivacyRepair.lean:19–20) exist as definitions.
- Risks: none (all are finitely many rational comparisons and eventual inequalities).

#### E41. Lemma A.24 (Feasible rational lower optima), p.229
- Content: for every graph and rational `τ > 0`, a deterministic algorithm returns rationals
  `ℓ_V, ℓ_W` and rational `X̄_G ∈ 𝒦` with `V_G − τ ≤ ℓ_V ≤ V_G`, `W_G − τ ≤ ℓ_W ≤ W_G`,
  `s_G(X̄_G) ≥ ℓ_V`; bit complexity `poly(n, encodings, log(1+1/τ))`. Proof: lift (A.25) with
  `u ≥ Σ X_ii²`, interior ball radius `1/(100n²)` about `X = I/n, u = 1`, outer radius `4n`,
  rational `LDLᵀ` separation, GLS weak optimization, contraction toward the centre.
- Uses: E34 (template). Cites: [GLS93] (Corollary (4.2.7), see E34).
- Role: privacy (one-sided errors make `d̃` 1-sensitive; exact feasibility of `X̄_G` feeds A.26),
  cost.
- Lean: PARTIAL (concurrent file). The rational separation step is proved:
  `PurePrivacy1694.Elim.eliminate_correct` (KSEliminationBound.lean:515: `psd` with `0 ≤ xᵀMx` for all
  rational `x`, or a witness with `vᵀMv < 0`), `eliminate_psd_real` (542), `eliminate_bitSize` (945:
  all intermediate entries, pivots and witness coordinates have size `≤ 4(N+1)³(b+1)`). The cited step is
  stated as `PurePrivacy1694.Cited.GLSWeakOptimization` (CitedAlgorithms.lean:160). Missing: the lift
  (A.25) and its radii, the contraction to an exactly feasible point, the output spec. That spec is
  already the hypothesis `CDepth.CertifiedLower` (KSCertifiedDepth.lean:33) in A.25's Lean proof.
- Risks: GLS theorem number missing in the paper (Corollary (4.2.7), see E34). The objective bound
  `B = n(2K+η+1)` was re-checked in the reduced coordinates (gradient norm `≤ 2√n K + ηn/4`): fine.

#### E42. Lemma A.25 (Numerical depth), p.230; (A.26)–(A.29)
- Content: `ζ_n = Δ/n`, `τ = min{ζ_n, h/4}`, `Ã_G = ℓ_V − ℓ_W`,
  `d̃(G) = n(Ã_G − h − ζ_n)_+/(4Δ)`, `C̃ = {d̃ > 0}`; `d̃` has edge sensitivity `≤ 1`; `C̃ ⊆ 𝒞`;
  `A_G ≥ 2h`, `n ≥ 4Δ/h` ⇒ `d̃ ≥ hn/(8Δ)` (A.28); w.p. `≥ 1 − C_g e^{-c_g n}`: `A_G ≥ 2h` and
  `(v*)ᵀX_Gv* > b` for every exact optimizer (A.29).
- Uses: E41 (spec), E12. Cites: none.
- Role: privacy (deterministic part), utility (statistical part).
- Lean: PARTIAL (glue only). Deterministic: `CDepth.numericalDepth` (KSCertifiedDepth.lean:24),
  `numericalDepth_sensitivity_real` (234), `numericalDepth_vanishes` (151), `numericalDepth_certifies`
  (163), `numericalDepth_deep_margin` (181); `Score.certified_depth_sensitivity_from_matrices`
  (KSScoreSensitivity.lean:143) derives sensitivity from `entrywiseL1 (Q − Q') ≤ L` and attained maxima.
  Statistical: E12. Missing: one theorem instantiating both for `certQBits` and rational parameters.
- Risks: none.

#### E43. Lemma A.26 (Rational localization), p.231; (A.30)–(A.33)
- Content: for `G ∈ C̃`: `λ₁(X̄_G) > 1 − ν` (else `X̄_G` feasible for `W_G`);
  `|⟨v̄_G, w_G⟩|² > 1 − 6ν` (A.33); `k` least with `2^{-k} ≤ r/(32000n)`, `y` = max-norm column of
  `X̄_G^k`, rational `D_y ≥ ‖y‖` with `D_y − ‖y‖ ≤ r2^{-k}/(8000n)`, `q_G = y/D_y`, `‖q_G‖ ≤ 1`,
  `min_s ‖q_G − s v̄_G‖ < r/1000`; `z̄ = T(q_Gq_Gᵀ)`, `B̂ = B(z̄, r/2)`; on RIP:
  `‖z̄ − z_G‖ < r/50`, `B(z_G, r/100) ⊆ B̂ ⊆ B(z_G, r)` (A.31), `μ_G(𝒵 \ B̂) ≤ e^{-9n}` (A.32),
  unique smooth orientation with `q_Gᵀu_G > 0` keeping (8.27), (8.28); on failed RIP
  `‖T(H)‖ ≤ n‖H‖_*`, `‖z‖ ≤ n+1`.
- Uses: E11, E14, E15, E41, E42.
- Role: privacy (rational balls in 8.15/8.16/A.28/A.29), utility, cost (power method).
- Lean: PARTIAL. `KS1694Latent.approximating_center_ball_inclusions` (KSLatentScore.lean:300) is the
  geometric part of (A.31) given `‖z̄ − z_G‖ < r/50`; `near_global_latent_localization` (281) is the
  repeated localization step. Missing: `λ₁(X̄) > 1−ν`, (A.33), the power-method and bisection bounds,
  `‖z̄ − z_G‖ < r/50`, (A.32), the chart orientation by `q_G`.
- Risks: none found; constants re-checked (`2√(1+r)(r/1000 + √(6ν)) < r/50`;
  `‖q_G − w_G‖ ≤ r/1000 + √(12ν) < r/200`).

#### E44. Lemma A.27 (Finite score and chart evaluation), p.233
- Content: for every sign map, rational `z` with `‖z‖ ≤ n+1`, rational `ε_val`: interval of width `ε_val`
  for `F_G(z)` (lift with `t ≥ ‖T(X) − z‖²`, interior radius `1/(100(n+1)⁴)`, outer radius
  `32(n+1)²+4n`, objective norm `n(2K+η+1)+w+1`); on a certified RIP input and `z ∈ B̂`, `û` with
  `‖û‖ ≤ 1`, `‖û − u_G(z)‖ ≤ ε_val` by power iteration on `T*z + I` from `q_G` (ratio `< 3/4`,
  `q_Gᵀu_G > 9/10`); guard `‖y‖² ≥ 1/4` else output `0`; polynomial work on every input.
- Uses: E41's construction, E43. Cites: [GLS93].
- Role: privacy (accuracy feeds A.28), cost.
- Lean: OPEN.
- Risks: none found.

#### E45. Reduced integrand and component ((A.34)–(A.36)), pp.234–235
- Content: `H_G(z,y) = nβF_G(z) − n‖y − u_G(z)‖²/(2σ²)`, `g_y = nβK − H_G`;
  `0 ≤ g_y ≤ W_int = n[β(2K + ηΓ/4 + 25w + 9a) + (R+2)²/(2σ²)]`,
  `Lip_z(g_y) ≤ L_int = n[β(10w + 6a) + 2(R+2)/σ²]`; evaluation of `g_y` to width `ε_val` from A.27;
  `J⁺_{G,T}`, `p⁺_{G,T}`, `p^sym_{G,T}` on `B̂` (A.36).
- Uses: E15, E17, E44. Role: privacy, cost. Lean: OPEN. Risks: none.

#### E46. Lemma A.28 (A bounded finite log-integral oracle), p.236
- Content: for rational `y ∈ B(0,R+1)`, `0 < ζ ≤ 1`, `0 < ϑ < 1`: returns rational `L(y)` with
  `Pr(|L(y) − log J⁺_{G,T}(y)| ≤ ζ) ≥ 1 − ϑ` for `G ∈ C̃` and RIP maps; work and fair bits polynomial
  in `n, ζ^{-1}, log(1/ϑ)` on every input; outputs `O(n log n)`. Proof: lift
  `𝓛_y = {(z,v) : z ∈ B̂, ‖v‖ + g_y(z)/j ≤ 1}` (A.37), `j` least even `≥ max{2, 2W, 16W²/ζ}`;
  `B̂ × B^j(1/2) ⊆ 𝓛_y ⊆ B̂ × B^j(1)`; weak membership; `vol(𝓛_y)/vol(B^j) = ∫(1 − g/j)^j` within
  `e^{-ζ/16}` of `e^{-nβK}J⁺/C_σ` (A.38); LV06 with relative error `ζ/32`, failure `≤ 1/32`, cap `32×`
  expected work (Markov, `+1/32`); clamp to `[nβK + log C_σ − W + m log(r/√m), nβK + log C_σ + m log r]`;
  median of `2⌈log₂(1/ϑ)⌉ + 1` runs.
- Uses: E17 (convexity of `g_y` in `z`), E44, E45. Cites: [LV06, Theorem 1.1 and the following
  computational-model paragraph].
- Role: privacy (accuracy event `𝓔` in A.29), utility, cost.
- Lean: OPEN.
- Risks: checked in the local LV06: Theorem 1.1 is for a convex body with `B ⊆ K ⊆ RB` given by a
  membership oracle, relative error `ε` w.p. `1 − δ` with `O*(n⁴)` oracle calls; the paragraph right
  after it states that a weak membership oracle suffices and that the `O*(n⁶)` arithmetic operations are
  on numbers with polylogarithmically many digits. Weak membership is therefore covered. Not covered explicitly:
  generation of LV06's continuous random variables from fair bits (the paper's "polynomially many fair
  bits on every execution"). For Lean, state LV06 as a Prop in the PolyBit/RandAlg model and say so.

#### E47. Cached field and comparison walk ((A.39)–(A.41)), pp.238–239
- Content: `L_y = αn(R+2)/σ²`; `h_y` largest power of 2 `≤ min{1/n, ξ/(64(1+L_y)n)}`; `κ` nearest
  grid point; `N_grid = (2⌈(R+1)/h_y⌉+1)^n`; independent per-point estimators with accuracy `ξ/32`,
  failure `ϑ_n = 2^{-20n}/(4N_grid)`, lazily evaluated; `w_ω(y) = exp(αL_ω(κ(y)))`, `p⁺_ω ∝ w_ω` on
  `B_R`; uniform start; lazy Metropolis ball walk with `ℓ = min{1/(2(1+L_y)), R/(10n)}`;
  `N = ⌈C_mix(1 + Rn/ℓ)²(2RL_y + 100n + 10)⌉`.
- Uses: E18, E46. Role: privacy, utility, cost. Lean: OPEN.
- Risks: "lazy evaluation has exactly the law of the preassigned field" needs a short coupling proof.

#### E48. Lemma A.29 (The cached comparison sampler), p.239
- Content: for `G ∈ C̃` and RIP maps there is a symmetric `p̄_{G,T}` on `B_R` with
  `e^{-ξ} p^sym ≤ p̄ ≤ e^{ξ} p^sym` and `‖L(SY) − P̄_{G,T}‖_TV ≤ 2^{-20n}/2 ≤ e^{-12n}` (A.42), also after
  rounding; polynomially many cache queries with bounded work on every map. Proof: `Pr(𝓔^c) ≤ 2^{-20n}/4`;
  on `𝓔`, `e^{-ξ/8}p⁺ ≤ p⁺_ω ≤ e^{ξ/8}p⁺` (A.43); conductance `Φ ≥ c'ℓ/(R√n)` for `p⁺`, transferred to
  `p⁺_ω`; warmness `exp(2RL_y + ξ/4)`; mixing; `p̄ = E[p^sym_ω | 𝓔]`.
- Uses: E17, E18, E35, E46, E47. Cites: [LV07, Theorem 2.5], [LV07, Lemma 9.1].
- Role: privacy (P7, P8), utility, cost.
- Lean: OPEN.
- Risks: largest analytic gap on the privacy path (continuous-state Markov chain, conductance,
  log-concave isoperimetry). The cached density is not log-concave; the paper transfers conductance by
  a correct flow comparison, which must be written out.

#### E49. Lemma A.30 (Bounded evaluation and dyadic coins), p.240
- Content: interval evaluations of `√`, `log`, `exp`, trig to width `2^{-k}` in polynomial bit time;
  dyadic coin `p̂ = a/2^b` from `b` fair bits, coupling with `Bernoulli(p)` with mismatch `|p − p̂|`;
  union bound for adaptive sequences.
- Role: privacy (TV in A.35), cost.
- Lean: PARTIAL. `PurePrivacy1694.SBM.dyadicSample_law` (SBMDyadicSampler.lean:161) gives the exact law
  of comparing a uniform `q`-bit ticket with integer thresholds. Missing: the coupling-mismatch bound,
  the adaptive union bound, all elementary-function enclosures.
- Risks: none.

#### E50. Lemma A.31 (Finite Gaussian and uniform-ball sources), p.241
- Content: Box–Muller with `8q`-bit uniforms, `q = k + ⌈log₂(d+1)⌉ + ⌈log₂(1+r)⌉ + 20`; coupling with
  `N(0,I_d)` and `Unif(B^d(r))`, `Pr(‖Ĝ − G‖ > 2^{-k}) ≤ 2^{-k}`, same for `Û`; variance `v` version;
  deterministic norm bounds.
- Cites: none (Box–Muller uncited; proof given). Role: privacy (A.35), cost.
- Lean: OPEN. Mathlib has polar coordinates and Gaussian measures; no Box–Muller.
- Risks: none found.

#### E51. Lemma A.32 (Boundary-volume bound), p.243; (A.45)
- Content: `r₀ = min{R,ℓ}`, `R̄ = R + ℓ + 1`, `H_n = 2n(2R̄/h_y + 3)(2R̄)^{n−1}`,
  `𝓑_n = H_n(n/(2r₀))^n + 2n(R+1)^{n−1}/r₀^n`; a uniform point of `B(R)` or a fresh proposal lies within
  `E ≤ min{1, R/2}` of a grid hyperplane of `κ` or of `∂B(R)` w.p. `≤ E𝓑_n`, conditionally on history.
- Role: privacy (A.33), cost. Lean: OPEN. Risks: none.

#### E52. Lemma A.33 (Finite simulation of the cached walk), p.244; (A.46)–(A.47)
- Content: for dyadic `ϑ = 2^{-k}` with `(N+1)ϑ ≤ min{1, R/2}`: label TV between the finite walk and the
  ideal walk `≤ ϑ((N+1)²𝓑_n + 3N + 1 + n + n(N+1)/(2M))`, for every bounded field, no accuracy/RIP/
  log-concavity assumption; polynomial work and fair bits.
- Uses: E49, E50, E51. Role: privacy (A.35), utility, cost.
- Lean: OPEN. `SBM1694FiniteWalk.walkLaw_totalVariation_le` (SBMFiniteWalk.lean:283) is for a finite
  state space only; the ideal walk has continuous state, so a path coupling on measures is needed.
- Risks: none found.

#### E53. Lemma A.34 (Finite Gaussian-reference simulation), p.245; (A.48)–(A.49)
- Content: `K_ref` proposals from `N(0,vI)`, first in `B(R)`, else `0`; label TV
  `≤ K_refϑ(1 + 𝓑^Gauss_n) + nϑ/(2M) + nϑ`, `𝓑^Gauss_n = 2n2^n(R+1)^{n−1}max{1,v^{-1}}^n`;
  `v = σ²/(αn)`, `K_ref = 12n`.
- Uses: E50, E51. Role: privacy (A.35), cost. Lean: OPEN. Risks: none.

#### E54. A.4.7 comparison privacy and inner repair ((A.50)–(A.52)), p.247
- Content: on `C̃`, `P_G` = symmetrized label law of the comparison walk, `P̄_G` = rounding of
  `E[p̄_{G,T} | RIP]`; privacy of `P̄` `≤ ε_i + 4ξ ≤ ε̄/8 ≤ ε_a` (Lemma 8.15 on `B̂`, (A.22), (A.42));
  `‖P_G − P̄_G‖_TV ≤ 2e^{-12n} ≤ τ^in = e^{-10n}` (A.50); Lemma 8.20 with `N = 2^n` gives
  `P'_G = (1−λ_n)P_G + λ_nU_{1,n}` `ε_p`-private on `C̃`, `‖P' − P̄‖ ≤ λ_n + (1−λ_n)τ^in`,
  `λ_n ≤ (1+e^{ε_a})/(e^{ε_p}−1) e^{-(10−log 2)n}` (A.51)–(A.52).
- Uses: E20, E27, E43, E48, [CP11].
- Role: privacy (P6–P8), utility (U3).
- Lean: PARTIAL. `FRep.lemma8_20` covers the repair; instantiation, the privacy of `P̄` and (A.50): OPEN.
- Risks: the RIP failure probability enters the PRIVACY budget here (see R1).

#### E55. A.4.7 reference ((A.53)), p.247
- Content: `V_{0,n}` from `N(0,σ²I/(αn))` conditioned on `B_R` and rounded; at most `12n` proposals,
  fallback `0`; `V_n = (1−r_n)V_{0,n} + r_nU_{1,n}`, `r_n ≤ 16^{-12n} ≤ e^{-12n}`, `V_{0,n} ≤ 2V_n`.
- Role: privacy (domination). Lean: OPEN. Risks: none.

#### E56. A.4.7 envelope and outer reference ((A.54)–(A.56)), pp.247–248
- Content: `P̄_G ≤ K_nV_n`, `K_n = 4e^{b_σn + 2ξ}` (from (A.42), Lemmas 8.17, 8.16, 8.21, (A.22));
  `P_G ≤ K_nV_n + τ^in 2^nU_{1,n}`; `A_{2,n} = (1−λ_n)K_n`, `B_{2,n} = λ_n + (1−λ_n)τ^in2^n`,
  `R_{2,n} = A_{2,n} + B_{2,n}`, `U_{2,n} = (A_{2,n}V_n + B_{2,n}U_{1,n})/R_{2,n}`;
  `P'_G ≤ R_{2,n}U_{2,n}`, `1 ≤ R_{2,n} ≤ 5e^{b_σn + 2ξ}`.
- Uses: E21, E22, E29, E48, E54, E55. Role: privacy (P5), utility (U4).
- Lean: OPEN (the components E22, E29 are proved; the assembly is not).
- Risks: none.

#### E57. A.4.7 extension and canonical comparison law ((A.57)–(A.58)), p.248
- Content: `P''_G = (1 − v_n(d̃))U_{2,n} + v_n(d̃)P'_G` on `C̃`, `U_{2,n}` off it,
  `v_n(t) = (e^{st}−1)/(e^{st} + R_{2,n} − 1)`; `(ε_p + s) = ε̄`-private on all graphs (Lemma 5.1);
  `P^0 = c_#P''` on `Ω_n`.
- Uses: E31, E42, E54, E56.
- Role: privacy (P3, P4), utility (U4).
- Lean: PARTIAL. `KS1694Extension.numerical_extension_private` (KSDepthExtension.lean:41),
  `numerical_extension_tv_on_deep_input` (74), `KS.canonicalLaw_private` (KSOuterPrivacy.lean:23).
  Remaining hypotheses: `hpriv` (= E54) and `hdom` (= E56), `CertifiedLower` outputs (= E41).
- Risks: none.

#### E58. Lemma A.35 (Uniform approximation on canonical labels), p.248; (A.59)
- Content: a bounded finite simulation with `‖P^fin_G − P^0_G‖_TV ≤ 2^{-30n}` for EVERY graph; same graph
  computations, map bits and estimator tapes; walk by A.33 and reference by A.34 each to `τ^fin/4`;
  `≤ 3` branch coins to `τ^fin/4`; `d̃ = O(n)`, denominators bounded below.
- Uses: E49–E53. Role: privacy (P2), utility (U5), cost.
- Lean: OPEN. Its conclusion is hypothesis `hTV` of `KS.finalLaw_private` and `KS.outer_algorithm_private`.
- Risks: none found.

#### E59. (A.60)–(A.61) and Lemma A.36 (Pure privacy of the finite mechanism), p.249
- Content: integer `q0 ≥ 2/ε̄`, `λ_fin = 2q0 2^{-29n} ≤ 1/2`; `Q_G = (1−λ_fin)P^fin + λ_finU^can`;
  coin from `29n` fair bits; `2ε̄`-private.
- Lean: PROVED. `KS.finalLaw_private` (KSPrivacyRepair.lean:259), `KS.finite_uniform_repair_pureDP` (217),
  `KS.finalLaw_small_private` (253), `KS.repairCoinLaw_true` (37) (exact coin law).
- Role: privacy (P1). Risks: none.

#### E60. Algorithm A.37, p.250
- Content: steps 1–6 of Section 1.
- Role: all.
- Lean: PARTIAL. `KS.outer_algorithm_private` (KSOuterPrivacy.lean:48) chains A.57 → A.58 → A.59 → A.36
  from hypotheses `hpriv`, `hdom`, `hcertV/W`, `hV/W`, `hTV`. The algorithm itself (as a PMF on finite
  tapes, or as a `RandAlg`) is not defined.
- Risks: none.

#### E61. Utility part of the proof of A.23 / Theorem 8.1 and (A.62), pp.250–251
- Content: on (A.29): `‖y‖ ≤ R`, `|⟨y,v*⟩| ≥ √b/8` except w.p. `C_ue^{-c_un}` under `p^{B_R}_G`; signed
  expected overlap `≥ √b/(8M) − R²/M² = (2√b − t_b)/(16M) ≥ 2a*`; Hoeffding `e^{-nt_b²/(2048M²)}`;
  `p̄ ≤ e^{ξ}2^{1−α}(1+θ_n)^α p^{B_R} ≤ 2e^{2ξ}p^{B_R}`; inner repair; extension
  `R_{2,n}e^{-sd̃} ≤ 5e^{2ξ}e^{-3shn/(32Δ)}`; six-term bound (A.62); `≤ e^{-c_1n}` after enlarging `n0`.
- Uses: E24, E42, E43, E54, E56, E57, E58, E59.
- Role: utility.
- Lean: PARTIAL. `KS1694Failure.a62_eventually_exponential` (KSFailureBound.lean:68) proves the
  aggregation of the six exact terms; `KS1694BallRounding.ball_rounding_failure` the rounding step.
  The six probability estimates: OPEN except term 1 (E12) and the repair arithmetic.
- Risks: none.

#### E62. Running-time part of the proof of A.23, p.251
- Content: polynomial worst-case bit complexity and fair-bit count on every execution (A.24, A.26, A.27,
  lift dimension `O(n²)`, `O(n log n)` repetitions, walk length, A.35, public cutoffs and defaults).
- Role: running time. Lean: OPEN. Requires every component as a `PolyBit` map (see WP-K). Started by the
  concurrent `PolyComputable.lean` (typed `Codec`/`PolyComputable` layer, `PolyBit.iterBounded`, unary
  arithmetic; its header refers to a `PolyNat.lean` that is not on disk yet).
- Risks: Mathlib's `TM2ComputableInPolyTime.comp` is `proof_wanted`; the project's `PolyBit` class avoids
  it but needs its own rational-arithmetic library.

#### E00. Theorem 8.1 / Proposition A.23, pp.60, 222
- Lean: OPEN. Statement defined: `KSMain.WeakRecoveryAboveKS` (KSMainStatement.lean:128). Note that
  `KSMain.RandomSignRIP` and `KSMain.WeakRecoveryAboveKS` are not used by any other file yet.

---

## 3. External inputs

| Input | Where used | Exact form needed | Concerns | Lean |
|---|---|---|---|---|
| [MRW24, Alg. 4.1 (1)–(3), Lemma 5.14]; [MRW24, Lemma 5.4]; [BLM18, §3.2, Thm 4] | Lemma 8.6 → Prop. 8.5 (8.13) → Lemma 8.11 → A.25 (A.29) | fixed `B, ℓ, α_w`; witness `(1/n)σᵀWHWσ ≥ α_w` w.p. `→1` under iid labels; `≤ 2` positive eigenvalues of `H_G` w.p. `→1` uniformly over balanced labels; for the bit model at a RATIONAL `t ∈ (1/(dγ), 1/√d)` | Lemma 8.6 as stated gives one real `t`; A.4.1 needs an interval or a rational `t`. Sources not available locally. Utility only. | `KSMain.WalkWitnessAndInertia` (hypothesis) |
| [CP11, Theorem 2.3] | (8.6), §8.2.2, (A.17); (A.50) | random `±1/√m` map on symmetric `n×n` matrices, rank 2, distortion `r`, failure `≤ e^{-12n}` for `m ≥ C_Tn` | CP11 gives `1 − Ce^{-dm}` with `d = d(δ)`; exponent `12n` needs `C_T ≥ (12 + log C)/d`. Used in the PRIVACY budget (A.50), not only utility. Source not local. | `KSMain.RandomSignRIP` (stated, unused); bridge to `KS1694RIP.RankTwoRIP` missing |
| [GLS93, Corollary (4.2.7)] (paper gives no number) | A.24, A.27 (and template A.13) | deterministic oracle-polynomial weak optimization for a circumscribed body given by a (strong ⇒ weak) separation oracle; with interior ball `B(c,r)` and contraction: exactly feasible rational point, loss `≤ τ` | Paper's derived bound `Bη(1+U/r)` is correct by erosion (A.13). Needed for privacy only through the output spec; for cost as an algorithm. | `Cited.GLSWeakOptimization` (CitedAlgorithms.lean:160, concurrent; PolyBit model) |
| [DFK91, §§2–3 and §6, Remark 2]; [LV06, Theorem 1.1] | A.28 | Polynomial-time relative volume estimation with a weak membership oracle after translation and scaling | DFK91 supplies discrete sampling for the fair-bit algorithm. LV06 supplies the arithmetic-operation estimate. | `Cited.LVVolume` (explicit PolyBit hypothesis) |
| [LV07, Theorem 2.5] | A.4.2 mixing → A.29 | `π_f(S₃) ≥ d_K(S₁,S₂)π_f(S₁)π_f(S₂)` for log-concave `f` on convex `K` | Matches (checked). Applied to exact `p⁺`, transferred to cached `p⁺_ω` by the paper's flow comparison. Privacy + utility. | `Cited.LV07Isoperimetry` (CitedAnalysis.lean:91, concurrent; bounded support, cross-ratio distance) |
| [LS93, Corollary 1.5] | A.4.2 → A.29 | Ordinary-conductance warm-start bound with prefactor `√M` and contraction `1 − Φ²/2` | The paper uses this bound for privacy and utility. | The Lean proof path uses the restricted `Cited.LV07Mixing` proved in `LV07MixingProof.lean` |
| Prékopa / Dinghas–Leindler: marginals of log-concave functions are log-concave ([LV06, Thm 3.1] = [LV07, Thm 5.1]) | Lemma 8.14 | `y ↦ ∫_{B} e^{ψ(z,y)}dz` log-concave if `ψ` jointly concave on `B × B_{R+1}` | UNCITED in the paper. Mathlib lacks it. Privacy + utility (A.28 convexity uses only joint concavity; A.29 conductance needs the marginal). | `Cited.PrekopaMarginal` (CitedAnalysis.lean:56, concurrent) |
| Box–Muller, polar change of variables | Lemma A.31 | `√(−2 log U)(cos 2πV, sin 2πV) ∼ N(0,I₂)`; `rW^{1/d}G/‖G‖ ∼ Unif(B^d(r))` | uncited, standard; proof given. Privacy (TV) + cost. | not stated |
| [BV19, Lemma 3.2] | Lemma 8.20 | attribution only | paper proves its variant | not needed |
| [MT07] | Theorem 8.2 only | — | off path; Section 8.2 proves Gibbs privacy directly | not needed |
| [SKZ14] | attribution | — | — | not needed |
| Hoeffding, Markov, χ² MGF, Efron–Stein | 8.3, 8.18, A.23, 4.2, 8.8 | standard | Mathlib has Hoeffding (used), Gaussian MGF | used/partly |

### 3.1 Source check of the three Lemma 8.6 / [CP11] inputs (2026-11-25, evening)

Done by a separate read-only review session at the user's request, against the local PDFs
`MatrixOracle.pdf` (December 2009 preprint of [CP11]; the paper cites the IEEE 2011 version, not
available), `2402.13921v1.pdf` ([MRW24], the cited arXiv version) and `1501.06087v2.pdf` ([BLM18], the
cited arXiv version). Statements and connecting steps were compared; the proofs inside the sources were
not re-verified. These are hand derivations, not Lean proofs. Verdict: all three Lean statements are
consistent with their sources. No statement change is needed. The verified endpoint in §0 uses the following deductions in their
existing Lean formulations.

The November 26 documentation update adds the source-check reference to
`KSMainStatement.lean`.

1. `KSMain.RandomSignRIP` from [CP11, Theorem 2.3]. Source: if a random ensemble satisfies the
   concentration bound (2.2), `P(| ‖A(X)‖² − ‖X‖_F² | > t ‖X‖_F²) ≤ C e^{−cm}` for each fixed `X` and
   `0 < t < 1`, and `m ≥ D n r`, then the rank-`r` isometry constant is at most `δ` with probability
   exceeding `1 − C e^{−dm}`; the paragraph after the theorem says the i.i.d. `±1/√m` ensemble satisfies
   (2.3), hence (2.2). The matrices are `n₁ × n₂` with independent entries, which is the Lean `signSketch`
   (one sign per ordered pair); restricting to symmetric `X` of rank at most 2 only weakens the claim.
   Arbitrary rate `c`: the proof in §3.2 bounds the failure probability by `C₀ exp((n₁+n₂+1) r L − c₀ m)`
   with `L = log(36√2/δ)` and `C₀, c₀` the constants of (2.2) at `t = δ/2`. For `n₁ = n₂ = n ≥ 1`, `r = 2`:
   `(2n+1)·2 ≤ 6n`; for `m ≥ C n` the bound is at most `e^{−cn}` once `c₀ C ≥ c + 6L + log C₀` (`C₀ ≥ 1`).
   So `C = max(threshold of the theorem, (c + 6L + log C₀)/c₀)` works for every `n ≥ 1`.
2. `KSMain.WalkWitness` from [MRW24, Algorithm 4.1, Lemma 5.11, Lemma 5.14]. Lemma 5.14: for
   `G ∼ SBM_n(M, π, d)` with i.i.d. colours and `B` large, with probability `1 − o(1)` every unit `x` in
   `span{ψ₁..ψ_r}` has `⟨x^{(n)}, M̄_{G_B,ℓ} x^{(n)}⟩ < −α n`, with `x^{(n)}` the lift,
   `M̄_{G_B,ℓ}(t) = A^{(ℓ)}_{G_B} H̄_{G_B}(t) A^{(ℓ)}_{G_B}`, `H̄_{G_B}(t) = I − t A_{G_B} + t² (D̄_{G_B} − I)`,
   `D̄ = diag(deg(v) 1[deg(v) ≤ B])` with degrees in the ORIGINAL graph (Algorithm 4.1 (1)–(3)), and `G_B`
   deleting every edge at a vertex of degree above `B`. Match: two communities,
   `M = [[1+γ, 1−γ],[1−γ, 1+γ]]`, `π = (1/2,1/2)`: edge probabilities `d(1 ± γ)/n`, `T` with eigenvalues
   `1, γ`, `r = 1`, the lift of `(1,−1)` is `σ` (another unit normalization only rescales `α`).
   `filteredBetheHessian B t G = −H̄_{G_B}(t)`, `walkMatrix B ℓ G = A^{(ℓ)}_{G_B}`, and `randomLabelSBM` is
   the i.i.d.-colour model; hence `(1/n) σᵀ W_G H_G W_G σ > α` with probability `1 − o(1)`. The one point
   not in the statement of Lemma 5.14 is Lean's `t < 1/√d`: MRW take `t = (1+δ)/(λ₂ d) = (1+δ)/(dγ)` for
   small `δ`; in the proof of Lemma 5.11, with `1 + ε = dγ²`, the sign of `p(λ₂)` is that of
   `−δ(1 − 1/(d²γ²)) + δ²(1/(d²γ²) + 1/(dγ² − 1)) + o_K(1)`, negative for EVERY small `δ > 0` once `K`
   (hence `ℓ`) is large, since `d²γ² > 1`. So `δ` may be taken with `1 + δ < γ√d`, giving
   `1/(dγ) < t < 1/√d`. This uses the PROOF of Lemma 5.11 (as the paper's proof of Lemma 8.6 says in words);
   Lemma 5.14's proof (truncation error `o_B(1)`) does not depend on which small `δ` was chosen.
3. `KSMain.BetheHessianInertia` from [BLM18, §3.2, Theorem 4] and [MRW24, Lemma 5.4]. BLM18 §3.2: FIXED type
   maps `σ_n : [n] → [r]` with `π_n → π`, edges independent with probability `W(σ(u),σ(v))/n ∧ 1`,
   `M = ΠW` with eigenvalues `|μ_r| ≤ … ≤ |μ₂| ≤ μ₁`; hypotheses (8) `μ₁ > 1`, `M` positively regular;
   (11) equal average degree `α`; (13) `‖π − π_n‖_∞ = O(n^{−γ'})`. Theorem 4: with probability `→ 1`,
   `λ_k(B) = μ_k + o(1)` for `k ≤ r₀` and `|λ_k(B)| ≤ √α + o(1)` for `k > r₀`, where `μ_k² > μ₁` exactly
   for `k ≤ r₀`. Two balanced communities: `W = d[[1+γ, 1−γ],[1−γ, 1+γ]]`, `π = (1/2,1/2)`, `μ₁ = α = d > 1`
   (from `dγ² > 1`, `γ < 1`), `μ₂ = dγ`, `M` positive since `γ < 1`, (11) holds, (13) holds exactly at
   balanced labellings, and `μ₂² > μ₁ ⟺ dγ² > 1`, so `r₀ = 2`. For `t ∈ (1/(dγ), 1/√d)`, `1/t > √d`, so with
   probability `→ 1` at most two real eigenvalues of `B_G` exceed `1/t`; [MRW24, Lemma 5.4] (deterministic,
   any simple graph, any `t* > 0`, from Ihara–Bass) bounds the number of negative eigenvalues of
   `H_G(t*) = (D − I)t*² − A t* + I` by the number of real eigenvalues of `B_G` above `1/t*`. Hence
   `positiveEigenvalues (−betheHessian t G) ≤ 2`. Uniformity over balanced `x`: relabelling vertices
   conjugates the matrices by a permutation, so for fixed `n` the probability is the same for every balanced
   `x`, and Theorem 4 for one balanced sequence gives the uniform statement.

Not covered by this check: `Cited.LV07Mixing` (corrected form) and `Cited.LVVolume` (PolyBit rendering) still
need the user's sign-off; `Cited.GLSWeakOptimization` is being checked against the GLS book by the
`ContractA24` work.

---

## 4. Work packages

Design principle (from Section 1, fact 2): prove privacy and utility for Algorithm A.37 with the
numerical oracles replaced by their SPECIFICATIONS (A.24, A.27, A.28); keep the walk, the finite
sources and the coins explicit. Only WP-K needs [GLS93], [LV06] and PolyBit.

Critical-path tags: [P] privacy, [U] utility, [C] running time only.

### WP-A. Interfaces and glue (S) [P][U]
Covers: E13 (latent sensitivity), E19 (sign conventions), E42 glue, E10 (rational bounds), RIP bridge.
Builds on: `KSMain.signSketch`, `KSMain.RankTwoRIP`, `KS1694RIP.RankTwoRIP`, `KS1694Latent.latentScore`,
`Score.optimum_sensitivity_on_subset`, `CDepth.*`, `KSCert.certQBits`, `KS.expandCanonical`.
Targets (proposed):
```lean
noncomputable def signSketchCLM {n m : ℕ} (ξ : Fin m → Fin n → Fin n → Bool) :
    EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)
theorem signSketchCLM_flat (ξ : Fin m → Fin n → Fin n → Bool) (X : Matrix (Fin n) (Fin n) ℝ) (k : Fin m) :
    signSketchCLM ξ (KS1694RIP.flat X) k = KSMain.signSketch ξ X k
theorem rankTwoRIP_bridge {δ : ℝ} {ξ : Fin m → Fin n → Fin n → Bool} (h : KSMain.RankTwoRIP δ ξ) :
    KS1694RIP.RankTwoRIP (signSketchCLM ξ).toLinearMap δ

theorem latentScore_sensitivity {n : ℕ} (hn : 0 < n)
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] F) (Γ η a w L : ℝ) (hΓ : 1 ≤ Γ)
    (Q Q' : Matrix (Fin n) (Fin n) ℝ) (hQ : Score.entrywiseL1 (Q - Q') ≤ L) (z : F) :
    |KS1694Latent.latentScore A Γ η a w Q z - KS1694Latent.latentScore A Γ η a w Q' z| ≤ Γ * L / n

theorem pureDP_pmf_iff_gated {D Ω : Type*} [Fintype Ω] (adj : D → D → Prop) (ε : ℝ) (P : D → PMF Ω) :
    KSMain.PureDP adj ε P ↔ SBM.Gated.PureDP adj P ε

def canonicalToLabel (n : ℕ) (c : KS.CanonicalLabel n) : KSMain.Label n :=
  fun i => !(KS.expandCanonical n c i)          -- KS.sign false = +1, KSMain.sign true = +1
theorem absOverlap_canonicalToLabel ...           -- = KS.absoluteOverlap after the sign change

/-- Lemma A.25 for the actual certificate (glue of E12 and KSCertifiedDepth). -/
theorem lemmaA25 (h86 : KSMain.WalkWitnessAndInertia d γ) :
    ∃ (B ℓ k : ℕ) (t K₀ s₀ η K L : ℝ), 0 < η ∧ 0 < K ∧ 0 < L ∧ ∀ (Γ' L' h ν : ℚ), <rational bounds> →
      (∀ n (ω ω' : KS1694Graph.GraphBits n) (lV lW lV' lW' : ℚ), <CertifiedLower for certQBits ω, ω'> →
         <ω, ω' differ in one bit> →
         |CDepth.numericalDepth n (Γ' * L') h lV lW - CDepth.numericalDepth n (Γ' * L') h lV' lW'| ≤ 1) ∧
      (∃ c > 0, ∃ N, ∀ n ≥ N, Even n → ∀ z balanced, 1 - 2 * Real.exp (-c * n) ≤
         (KS1694Graph.sbmLaw ..).real {ω | 2 * h ≤ value - cappedValue ∧ ∀ X optimal, b < ⟪v*, X v*⟫})
```

### WP-B. Cited inputs as Props, and source checks (S–M) [P][U][C]
Covers: E06 strengthening, CP11, [LV07, Thm 2.5], [LV07, Lemma 9.1], Prékopa, [GLS93], [LV06].
Largely DONE by the concurrent session (definitions only, build not checked here):
`Cited.PrekopaMarginal`, `Cited.LV07Isoperimetry`, `Cited.LV07Mixing` (CitedAnalysis.lean),
`Cited.GLSWeakOptimization`, `Cited.LVVolume` (CitedAlgorithms.lean). Remaining: the rational form of
Lemma 8.6 below, a check of CP11/MRW24/BLM18 against the sources, and a decision whether to restate
`KSMain.RandomSignRIP` with the exact constants of CP11. The sketches below are kept for comparison;
use the existing `Cited.*` names.
```lean
/-- Lemma 8.6 at every rational t in a nontrivial interval (what A.4.1 uses). -/
def WalkWitnessAndInertiaRational (d γ : ℝ) : Prop :=
  ∃ (B ℓ : ℕ) (t₁ t₂ αw : ℝ), 1 ≤ ℓ ∧ 1/(d*γ) < t₁ ∧ t₁ < t₂ ∧ t₂ < 1/Real.sqrt d ∧ 0 < αw ∧
    ∀ t : ℚ, t₁ < t → (t : ℝ) < t₂ → <both conclusions of KSMain.WalkWitnessAndInertia at t>

/-- Dinghas–Leindler–Prékopa, the form used in Lemma 8.14. -/
def PrekopaMarginal : Prop :=
  ∀ (m n : ℕ) (K : Set (EuclideanSpace ℝ (Fin m))) (Y : Set (EuclideanSpace ℝ (Fin n)))
    (ψ : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ),
    Convex ℝ K → IsCompact K → 0 < volume K → Convex ℝ Y →
    ConcaveOn ℝ (K ×ˢ Y) ψ → ContinuousOn ψ (K ×ˢ Y) →
    ConcaveOn ℝ Y (fun y => Real.log (∫ z in K, Real.exp (ψ (z, y))))

/-- [LV07, Theorem 2.5] in a Euclidean ball, cross-ratio distance bounded below by dist/(2R). -/
def LogConcaveBallIsoperimetry : Prop :=
  ∀ (n : ℕ) (R : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ), 0 < R →
    ConcaveOn ℝ (Metric.closedBall 0 R) f → ContinuousOn f (Metric.closedBall 0 R) →
    ∀ (S₁ S₂ S₃ : Set (EuclideanSpace ℝ (Fin n))) (t : ℝ), <measurable partition of closedBall 0 R> →
      (∀ x ∈ S₁, ∀ y ∈ S₂, t ≤ dist x y) →
      t / (2 * R) * πf S₁ * πf S₂ ≤ πf S₃            -- πf = normalized exp f on the ball

/-- [LV07, Lemma 9.1] = [LS93, Cor. 1.6(b)] for lazy reversible kernels. -/
def SConductanceMixing : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (π : ProbabilityMeasure Ω) (P : ProbabilityTheory.Kernel Ω Ω)
    (s Φs : ℝ) (σ₀ : ProbabilityMeasure Ω), <P lazy, π-reversible> → 0 < s → s ≤ 1/2 →
    <Φs ≤ s-conductance of P w.r.t. π> → ∀ (m : ℕ) (S : Set Ω), MeasurableSet S →
    |(σ₀.bind P^m) S − π S| ≤ Hs σ₀ π s + Hs σ₀ π s / s * (1 - Φs^2/2)^m
```
[GLS93] and [LV06] are needed only in WP-K, in the `PolyBit`/`RandAlg` model (see WP-K).
Also: check MRW24/BLM18/CP11 against the sources (not available locally) before the final theorem.

### WP-C. Public parameters (S) [P][U]
Covers: E16, E40.
Builds on: `KS1694Latent.regularization/residualWeight/spectralTolerance`, `KS.repairWeight`.
Target: a structure holding all rational constants of (A.16)–(A.22) with their inequalities as
fields, and
```lean
theorem exists_publicParams (hd : 0 < d) (hγ : γ ∈ Set.Ioo (0:ℝ) 1) (hε : 0 < ε)
    (K L η : ℚ) (hK : 0 < K) (hL : 0 < L) (hη : 0 < η) (hηK : η ≤ K) (CT : ℕ) :
    ∃ P : KSPublicParams d γ ε K L η CT, True
-- fields include: b/(4·10⁶) ≤ r² ≤ b/10⁶; (A.20); R² ≥ 16(1+σ²/α);
-- ∀ n, (m n : ℝ) * Real.log 2 − n*β*h/200 ≤ −10*n; ∀ n ≥ n0, (A.22), (A.60), 4Δ/h ≤ n, d(1+γ) ≤ n.
```

### WP-D. Latent localization (M) [P][U]
Covers: E14 (tail), E43 (A.26), E13 normalizer.
Builds on: `KS1694Latent.near_global_latent_localization`, `latent_gap_midpoint`,
`exists_global_latent_maximum`, `approximating_center_ball_inclusions`, `Powered.gibbsLaw`,
`KS1694Direction.certified_common_direction`, WP-A.
Targets:
```lean
/-- Generic Gibbs tail of Lemma 8.12 (midpoint homothety + Markov). -/
theorem gibbs_tail_of_concave {m : ℕ} (C : Set (EuclideanSpace ℝ (Fin m))) (hC : Convex ℝ C)
    (hCc : IsCompact C) (hpos : 0 < volume C) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hf : ConcaveOn ℝ C f) (hfc : ContinuousOn f C) (κ t : ℝ) (hκ : 0 < κ)
    (S : Set _) (hS : ∀ z ∈ C, sSup (f '' C) - t ≤ f z → z ∈ S) (h0 h⊤) :
    ((Powered.gibbsLaw (volume.restrict C) (fun z => κ * f z) h0 h⊤ : Measure _) (C \ S)).toReal
      ≤ 2 ^ m * Real.exp (-κ * t / 2)

/-- Power-method anchor of Lemma A.26, computable over ℚ. -/
def powerAnchor {n : ℕ} (X : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) (r : ℚ) : Fin n → ℚ
theorem powerAnchor_spec (hX : (X.map (↑)).PosSemidef) (htr : X.trace = 1) (hν : ν < 1/4)
    (hλ : 1 - ν < λ₁) (hrest : Σ_{i ≠ top} λ_i < ν) (hk : (2:ℝ)^(-(k:ℤ)) ≤ r/(32000*n)) :
    ‖powerAnchor X k r‖ ≤ 1 ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ‖powerAnchor X k r − s • v̄‖ < r / 1000

theorem lemmaA26 ... (hGC̃ : 0 < CDepth.numericalDepth ..) (hRIP : KS1694RIP.RankTwoRIP A.toLinearMap r) :
    ‖A (flat (projector q)) − A (flat (projector w_G))‖ < r/50 ∧
    Metric.closedBall z_G (r/100) ⊆ Metric.ball z̄ (r/2) ∧ Metric.closedBall z̄ (r/2) ⊆ Metric.ball z_G r ∧
    μ_G (publicCube m \ Metric.closedBall z̄ (r/2)) ≤ ENNReal.ofReal (Real.exp (-9 * n))
```

### WP-E. Smooth eigenvector and log-concavity (XL) [P][U]
Covers: E15, E17, E18, E44 (chart accuracy half), E45.
Builds on: `KS1694RIP.decoded_psd_error`, `adjoint_operator_norm`, `symmetricAdjoint`,
`KS1694Decoder.ks_decoder_correlation`, `KS1694SDPSpectral.*`, Mathlib `Analysis.Calculus.Implicit`
(implicit function route) or a derivative-free second-difference route; WP-B `PrekopaMarginal`.
Targets:
```lean
theorem lemma8_13 {n m : ℕ} (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (r : ℝ) (hr0 : 0 < r) (hr : r ≤ 1/2000) (hRIP : KS1694RIP.RankTwoRIP A.toLinearMap r)
    (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖ = 1) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin m))) (u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧ Metric.closedBall (A (flat (projector w))) r ⊆ U ∧ ContDiffOn ℝ 2 u U ∧
      ∀ z ∈ Metric.closedBall (A (flat (projector w))) r,
        ‖u z‖ = 1 ∧ 0 < ⟪w, u z⟫ ∧ ‖u z − w‖ < 3 * r ∧ <u z is a top eigenvector of symmetricAdjoint A z,
        the top eigenvalue exceeds every other one by > 0.99> ∧
        ∀ v, ‖fderiv ℝ u z v‖ ≤ 2 * ‖v‖ ∧
             ‖fderiv ℝ (fun z' => fderiv ℝ u z' v) z v‖ ≤ 6 * (1 + r) * ‖v‖ ^ 2
theorem lemma8_13_signal ... (hb : b < ⟪v*, X_G v*⟫) (hν : ν ≤ b / 10^12) (hrb : r ≤ Real.sqrt b / 1000) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ z ∈ closedBall .., Real.sqrt b / 4 ≤ ⟪u z, s • v*⟫
theorem lemma8_14_joint ... :
    ConcaveOn ℝ (Metric.closedBall c' ρ' ×ˢ Metric.closedBall 0 (R + 1))
      (fun p => n * β * F p.1 − n * ‖p.2 − u p.1‖ ^ 2 / (2 * σ ^ 2))
theorem lemma8_14_marginal (hPre : PrekopaMarginal) ... :
    ConcaveOn ℝ (Metric.closedBall 0 (R + 1)) (fun y => Real.log (Jplus y))
theorem logJplus_lipschitz ... : LipschitzOnWith ⟨α * n * (R + 2) / σ ^ 2, _⟩ (fun y => α * Real.log (Jplus y))
    (Metric.closedBall 0 (R + 1))
```
Note: Mathlib has no Weyl/min–max for eigenvalues and no eigenvector perturbation; budget for both.

### WP-F. Powered-law comparisons and domination (M–L) [P] (and [U] via 8.16)
Covers: E19, E20, E21, E29 (instantiation), E55, E56.
Builds on: `Powered.poweredComponentLaw_private`, `gaussianKernel_unit_ratio`, `restore_common_domain`,
`GEnv.poweredGaussianLaw_private/_envelope`, `PComp.lemma8_17`, WP-D, WP-E (continuity of charts).
Targets:
```lean
/-- Lemma 8.15 for an abstract certified family with convex balls (rational balls included). -/
theorem lemma8_15_abstract {D : Type*} (adj : D → D → Prop) (score : D → EuclideanSpace ℝ (Fin m) → ℝ)
    (c ηn κ R α : ℝ) (hsens : ∀ d d', adj d d' → ∀ z, |score d z − score d' z| ≤ c)
    (Ball : D → Set (EuclideanSpace ℝ (Fin m))) (hconv : ∀ d, Convex ℝ (Ball d))
    (htail : ∀ d, <gibbs mass of (publicCube m \ Ball d) under score d> ≤ ηn)
    (hsize : (1 + Real.exp (2 * c)) * ηn ≤ 1/2) (hR : 2 * κ * R ≤ 9 * n / 2)
    (M : EuclideanSpace ℝ (Fin m) → Matrix (Fin n) (Fin n) ℝ) (u : D → _ → EuclideanSpace ℝ (Fin n))
    (hu : ∀ d, ContinuousOn (u d) (Ball d) ∧ ∀ z ∈ Ball d, ‖u d z‖ = 1 ∧ <u d z spans the simple top
          eigenspace of M z>) :
    PurePrivacy1694.PureDP adj (2 * α * c + 2 * α * Real.log (1 + 2 * Real.exp (2 * c) * Real.exp (-9 * n / 2)))
      (fun d => Powered.poweredComponentLaw (volume.restrict (Metric.closedBall 0 R)) α (Jcomp d) _ _)
theorem lemma8_16_abstract ... : ∀ y ∈ closedBall 0 R,
    (1 + θn) ^ (-α) * pBR y ≤ ploc y ∧ ploc y ≤ (1 + θn) ^ α * pBR y
theorem measurable_topEigenvector ... : Measurable φ          -- fixed tie rule
theorem comparison_envelope ... : ∀ x, Pbar G x ≤ 4 * Real.exp (bσ * n + 2 * ξ) * V n x   -- (A.54)
theorem outer_domination ... : ∀ x, P' G x ≤ R₂ n * U₂ n x ∧ 1 ≤ R₂ n ∧ R₂ n ≤ 5 * Real.exp (bσ*n + 2*ξ)
```

### WP-G. Utility of the powered law (M–L) [U]
Covers: E23, E24, E61 (term 2 and the final count).
Builds on: `KS1694BallRounding.ball_rounding_failure`, `KS1694Failure.a62_eventually_exponential`,
`PComp.lemma8_17`, WP-D, WP-E (`lemma8_13_signal`), WP-F (`lemma8_16_abstract`).
Targets:
```lean
/-- Lemma 4.2 (smoothing and flattening with arbitrary σ). -/
theorem lemma4_2 {n : ℕ} (hn : 0 < n) (P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))
    (hP : ∀ᵐ u ∂(P : Measure _), ‖u‖ ≤ 1) (v₀ : EuclideanSpace ℝ (Fin n)) (hv₀ : ‖v₀‖ = 1)
    (a β θ σ : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hβ0 : 0 < β) (hβ : β ≤ 1/2)
    (hθ0 : 0 < θ) (hθ : θ ≤ 1/2) (hσ : 0 < σ)
    (hgood : 1 - β ≤ (P : Measure _).real {u | a ≤ |⟪u, v₀⟫|}) :
    (flattenedSmoothedLaw P θ σ : Measure _).real
        {y | 4 * max 1 (σ / Real.sqrt θ) < ‖y‖ ∨ |⟪y, v₀⟫| < a / 2}
      ≤ Real.exp (-n) + 2 * (1 + β / (1 - β) *
          Real.exp (8 * n / σ^2 * max 1 (σ / Real.sqrt θ))) ^ θ * Real.exp (-(θ * n * a^2) / (8 * σ^2))
theorem lemma8_18 ... : <rounded p_G^{B_R}>.real {x | absOverlap < t_b / (32 * M)} ≤ Cu * Real.exp (-cu * n)
```

### WP-H. Integral oracle spec, cached field and walk mixing (XL) [P][U]
Covers: E35, E46 (law-level: lift identity, median trick, clamping, given a spec-level volume
estimator), E47, E48.
Builds on: WP-B (`Cited.LV07Isoperimetry`, `Cited.LV07Mixing`), the concurrent ball-walk files
(`BallWalk.stepMeasure`, `stepMeasure_reversible`, `stepKernel_stationary`, target `BallWalkMixing`),
WP-E (`lemma8_14_marginal`, `logJplus_lipschitz`, convexity of `g_y`), WP-D, Mathlib
`ProbabilityTheory.Kernel`, ball volume (`MeasureTheory.Measure.addHaar_ball`), Fubini.
First milestone: prove `BallWalkMixing` (restated for any proposal radius `ℓ ≤ walkRadius`, so that it
covers A.29's `R/(10n)`).
Targets:
```lean
/-- Specification of the A.28 oracle (what WP-K must implement using LV06). -/
structure LogIntegralSpec (est : (Fin n → ℚ) → (Fin t → Bool) → ℚ) (logJ : EuclideanSpace ℝ (Fin n) → ℝ)
    (R ζ ϑ B : ℝ) : Prop where
  accurate : ∀ y, ‖(WithLp.equiv 2 _).symm (fun i => (y i : ℝ))‖ ≤ R + 1 →
    1 - ϑ ≤ KSMain.eventProb (PMF.uniformOfFintype (Fin t → Bool))
      {τ | |(est y τ : ℝ) − logJ ((WithLp.equiv 2 _).symm (fun i => (y i : ℝ)))| ≤ ζ}
  bounded : ∀ y τ, |(est y τ : ℝ)| ≤ B
theorem lift_volume_identity ... :   -- (A.38)
    e^{-ζ/16} * e^{-nβK} * Jplus y / Cσ ≤ volume 𝓛_y / volume (ball 0 1 in ℝ^j) ≤ e^{-nβK} * Jplus y / Cσ
theorem median_amplification ... :   -- 2⌈log₂(1/ϑ)⌉+1 runs at success ≥ 7/8 ⇒ failure ≤ ϑ
theorem lemmaA29 (hIso : LogConcaveBallIsoperimetry) (hMix : SConductanceMixing)
    (hlc : ConcaveOn ℝ (closedBall 0 (R+1)) (fun y => Real.log (Jplus y))) (hLip : ..)
    (hest : ∀ g, LogIntegralSpec (est g) .. (ξ/32) ϑn ..) :
    ∃ pbar, (∀ y, pbar (-y) = pbar y) ∧
      (∀ y ∈ closedBall 0 R, Real.exp (-ξ) * psym y ≤ pbar y ∧ pbar y ≤ Real.exp ξ * psym y) ∧
      PurePrivacy1694Measure.totalVariation (law (S • Y_N)) (withDensity pbar) ≤ 2^(-(20*n:ℤ)) / 2
```

### WP-I. Finite simulation (L) [P][U] (and [C] for the bit counts)
Covers: E49, E50, E51, E52, E53, E58. Self-contained: no deep citation.
Builds on: `PurePrivacy1694.SBM.dyadicSample_law`, `SBM1694FiniteWalk.totalVariation` and its lemmas
(finite outputs), `PurePrivacy1694.SBM.eventMass_sub_le_totalVariation`, Mathlib Gaussian measures and
polar coordinates.
Targets:
```lean
theorem dyadicCoin_coupling (p : ℝ) (hp : p ∈ Set.Icc 0 1) (a b : ℕ) (hab : |p − a / 2^b| ≤ 2^(-(k:ℤ))) :
    <coupling of Bernoulli p with the b-bit comparison coin, mismatch ≤ 2^(-k)>
theorem boxMuller_coupling ... : Pr{‖Ĝ − G‖ > 2^(-k)} ≤ 2^(-k)        -- Lemma A.31
theorem boundary_volume ... : Pr{dist(point, decision set) ≤ E} ≤ E * Bn n R ℓ hy   -- Lemma A.32
theorem lemmaA33 (field : (Fin n → ℤ) → ℚ) (R ℓ hy M : ℚ) (N k : ℕ)
    (hϑ : ((N:ℝ) + 1) * 2^(-(k:ℤ)) ≤ min 1 (R / 2)) :
    SBM1694FiniteWalk.totalVariation (finiteWalkLabels field R ℓ hy M N k) (idealWalkLabels field R ℓ hy M N)
      ≤ 2^(-(k:ℤ)) * ((N+1)^2 * Bn n R ℓ hy + 3*N + 1 + n + n*(N+1)/(2*M))
theorem lemmaA34 ... : TV ≤ Kref * ϑ * (1 + BnGauss) + n * ϑ / (2 * M) + n * ϑ
theorem lemmaA35 ... : ∀ G, SBM1694FiniteWalk.totalVariation (Pfin G) (P0 G) ≤ KS.simulationTolerance n
```
`idealWalkLabels` is the label PMF of the continuous-state walk (a `Kernel` iterate followed by the
rounding kernel), turned into a `PMF` on the finite label type.

### WP-J. Law-level assembly of Theorem 8.1 (L) [P][U]
Covers: E54, E57, E59, E60, E61, and E00 modulo cost.
Builds on: everything above; `KS.outer_algorithm_private`, `KS1694Extension.*`, `FRep.lemma8_20`,
`KS.finalLaw_private`, `KS1694Failure.a62_eventually_exponential`, `KSCert.certificate_probability`.
Target:
```lean
/-- Theorem 8.1 for the output law of Algorithm A.37 with spec-level oracles. -/
theorem weakRecovery_lawLevel {d γ ε : ℝ} (hd : 0 < d) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε : 0 < ε)
    (hKS : 1 < d * γ ^ 2) (h86 : WalkWitnessAndInertiaRational d γ) (hCP : KSMain.RandomSignRIP)
    (hPre : Cited.PrekopaMarginal) (hIso : Cited.LV07Isoperimetry) (hMix : Cited.LV07Mixing) :
    ∃ (prm : KSPublicParams ..) (c₀ c₁ : ℝ) (n₀ : ℕ), 0 < c₀ ∧ 0 < c₁ ∧ d * (1 + γ) ≤ n₀ ∧
      ∀ (orc : KSOracles prm), orc.MeetsSpec →            -- A.24, A.27, A.28 specifications
        (∀ n, KSMain.PureDP KSMain.EdgeAdjacent ε (fun G : KSMain.Graph n => a37Law prm orc G)) ∧
        (∀ n, n₀ ≤ n → Even n → ∀ x : KSMain.Label n, KSMain.Balanced x →
          1 - Real.exp (-c₁ * n) ≤
            KSMain.eventProb ((KSMain.sbmLaw d γ x).bind (a37Law prm orc)) {y | c₀ ≤ KSMain.absOverlap y x})
```
`a37Law prm orc G : PMF (KSMain.Label n)` is Algorithm A.37 run on uniform finite tapes, output through
`canonicalToLabel`.

### WP-K. Bit cost and PolyBit implementation (XXL) [C]
Covers: E05 (computation of `Q_G`), E41, E44, E46 (as algorithms), E49–E53 (bit counts), E62, E00.
Builds on: `PurePrivacy1694.PolyBit`, `RandAlg`, WP-J, and the concurrent `PolyComputable.lean`
(typed codecs, bounded iteration) and `KSEliminationBound.lean` (correctness and `4(N+1)³(b+1)` size bound
of rational symmetric elimination, i.e. the separation oracle of A.13/A.24).
Steps: (1) a PolyBit library for binary integers and rationals (`+, ×, ÷, comparison`, fraction-free
elimination, matrix powers) — started; (2) `certQ` computation (walk counting for fixed `ℓ`); (3) cited
algorithmic inputs as Props in the PolyBit model — now `Cited.GLSWeakOptimization`, `Cited.LVVolume`;
the sketches below are superseded by them:
```lean
/-- [GLS93, Corollary (4.2.7)] for input-uniform families of spectrahedra with a PolyBit strong
separation routine, a rational interior ball and an outer radius, plus the contraction step of A.13. -/
def GLS93SpectrahedronOpt : Prop := ∃ opt : List Bool → List Bool, PolyBit opt ∧ ∀ inst, <spec>
/-- [LV06, Theorem 1.1] with a PolyBit weak-membership routine, as a RandAlg. -/
def LV06Volume : Prop := ∀ memb, PolyBit memb → <well-guaranteed family> → ∃ A : RandAlg, <spec>
```
(4) implementations of A.24, A.26 (power method), A.27, A.28 meeting the WP-H/WP-J specs; (5) A.30
enclosures, A.31 sources, the walk loop, padding of tapes; (6) a `RandAlg` `A` with
`labelLaw A G = a37Law prm orc G`, which together with WP-J proves
```lean
theorem theorem8_1 {d γ ε : ℝ} (hd : 0 < d) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hε : 0 < ε) (hKS : 1 < d * γ ^ 2)
    (h86 : WalkWitnessAndInertiaRational d γ) (hCP : KSMain.RandomSignRIP)
    (hGLS : Cited.GLSWeakOptimization) (hLV06 : Cited.LVVolume)
    (hPre : Cited.PrekopaMarginal) (hIso : Cited.LV07Isoperimetry) (hMix : Cited.LV07Mixing) :
    KSMain.WeakRecoveryAboveKS d γ ε
```

### Order and parallelism
1. Start in parallel: WP-A, the rest of WP-B, WP-C (small; everything depends on them).
2. Then in parallel: WP-D, WP-E, WP-I, and the Lemma 4.2 part of WP-G.
3. Then: WP-F (needs D, E), WP-H (needs B, D, E), rest of WP-G (needs D, E, F).
4. WP-J (needs all of A–I).
5. WP-K can start at once (PolyBit arithmetic), and closes after WP-J.

Critical path to privacy: A, B, C, D, E, F, H, I, J. To utility: A, B, C, D, E (signal), F (8.16), G,
H (TV), I (TV), J. Running time only: K.

---

## 5. Summary

Counted entries (50; excluding the top-level E00, the cited Lemma 8.6, 9 SUPERSEDED entries
and 2 not-needed entries):

* PROVED: 14 — E01 (8.3), E02 (8.4), E03 ((8.5)), E04 (gap bounds), E05 (Prop. 8.5, relative to
  Lemma 8.6), E07 (8.7), E08 (8.8), E09 (8.9), E11 (8.10, for its uses), E12 (8.11, relative to
  Lemma 8.6), E22 (8.17), E27 (8.20), E31 (5.1), E59 (A.36 with (A.60)–(A.61)).
* PARTIAL: 18 — E10, E13, E14 (8.12), E15 (8.13), E19, E20 (8.15), E21 (8.16), E24 (8.18), E29 (8.21),
  E35 (A.4.2 mixing: walk kernel, reversibility, stationarity; concurrent files), E41 (A.24: separation
  oracle; concurrent file), E42 (A.25, glue only), E43 (A.26), E49 (A.30), E54, E57, E60 (A.37),
  E61 ((A.62)).
* OPEN: 18 — E16, E17 (8.14), E18, E23 (4.2), E40 (A.4.3), E44 (A.27), E45, E46 (A.28), E47,
  E48 (A.29), E50 (A.31), E51 (A.32), E52 (A.33), E53 (A.34), E55, E56, E58 (A.35), E62 (cost);
  plus E00 itself.
* Without the six concurrent untracked files the counts are 14 / 16 / 20.

Five biggest risks.

* R1. Privacy rests on cited probabilistic and algorithmic results. The repair budget (A.50) absorbs the
  RIP failure `e^{-12n}` ([CP11], not checked locally), and the TV bound of Lemma A.29 needs [LV07,
  Thm 2.5], [LV07, Lemma 9.1] and Prékopa. A gap there breaks pure privacy on every graph, not only the
  utility. LV07's two statements and LV06's weak-membership claim were checked against the local PDFs
  and match the use. LV06 does not detail the fair-bit generation of its random variables, and CP11's
  exponent must be checked.
* R2. Lemma 8.13 and Lemma 8.14 are on the privacy path and need mathematics Mathlib lacks: eigenvalue
  perturbation (no Weyl/min–max), smoothness and derivative bounds of a top eigenvector, and Prékopa's
  marginal theorem, which the paper uses without citation (p.75). This is the largest analytic package.
* R3. The continuous-state Markov chain analysis (A.4.2 mixing argument, Lemma A.29 for a cached,
  non-log-concave density, Lemma A.33 path coupling with continuous proposals) has no Mathlib support,
  and A.4.2 leaves its constants unspecified ("sufficiently small", `C_mix` "sufficiently large").
  The concurrent `BallWalkMixing` target fixes the A.4.2 radius `R/(10√d)`, while A.29 uses `R/(10n)`.
* R4. Running time in the `PolyBit` model needs [GLS93] and [LV06] as algorithms (the paper cites GLS
  without a theorem number; the right one is Corollary (4.2.7); both are now stated as `Cited.*` Props in
  the concurrent files), a rational-arithmetic library (started in `PolyComputable.lean`), and
  Lemma 8.6 at a rational `t`: the Lean `WalkWitnessAndInertia` gives one real `t`, while A.4.1 asserts
  the witness persists under perturbation and that inertia "uses only the strict interval".
* R5. Interface and consistency risks: three privacy notions (`KSMain.PureDP`, `PurePrivacy1694.PureDP`,
  `SBM.Gated.PureDP`), two RIP definitions, two SBM laws, opposite sign conventions (`KS.sign false = +1`
  vs `KSMain.sign true = +1`), `RandomSignRIP`/`WeakRecoveryAboveKS` not yet used anywhere; and the paper's
  A.4.2 constants disagree with A.4.5–A.4.7 (`j`, lift accuracy, grid error `ξ/32` vs `ξ/64`, per-point
  failure, `K_ref = ⌈12n/log 16⌉` vs `12n`, proposal radius `R/(10√n)` vs `R/(10n)`). Each version
  suffices, but the formalization must follow the A.4.5–A.4.7 versions that the A.23 proof uses.
