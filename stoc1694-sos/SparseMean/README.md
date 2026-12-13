# SparseMean: Theorem 10.1 (private sparse mean estimation)

Lean 4.37 library `SparseMean` in the package `stoc1694-sos`. Build: `lake build SparseMean`.
Numbering follows the submitted version of *Pure privacy for structured problems in polynomial time*.
The law-level and bit-model theorems are verified (2026-12-02).

## Headline

```
theorem SparseMean.theorem10_1_law (F : CertFamily) :
    SparseSound F → SparseRIP → Theorem10_1_Law F        -- SparseMean/Main.lean
```

`#print axioms SparseMean.theorem10_1_law`: `[propext, Classical.choice, Quot.sound]`.
The bit-model headline is exposed by `import SparseMean`.

```lean
SparseMean.theorem10_1_bit :
  SparseMean.Bit.HKMNPure → SparseMean.GaussianCore →
    SparseMean.SparseRIP → SparseMean.Bit.Theorem10_1
```

Its axiom audit also reports `propext`, `Classical.choice` and `Quot.sound`.
The bit-model statement and machine conventions are in `Bit/Statement.lean`.
The original bit theorem lets the adversary see the clean Gaussian sample before choosing replacements. The machine then draws its sketch.

`SparseMean.theorem10_1_bit_publicSketch` uses the same machine, sample-size bound and hypotheses.
It allows the adversary to see both the clean Gaussian sample and the sketch signs before choosing
replacements, as in the law-level theorem. The remaining fair coins are drawn privately after
the replacements are fixed. The probability bounds for a bad sketch, a bad clean sample and a bad
estimate conditional on both good events are respectively `β/8`, `β/2` and `β/4`. The estimator is
pure `ε`-differentially private under replace-one adjacency at every fixed public sketch prefix.
The companion statement is in `Bit/PublicSketch.lean`.

The statement a reader checks is `SparseMean/Statement.lean` (imports Mathlib only).

## (a) Hypotheses of the law-level theorem

| Hypothesis | Source | Status |
|---|---|---|
| `F : CertFamily` | the properties of Definition 10.5 used later: Lemma 10.6 (`lem:sparse-basic`: convex, monotone, `0 ∈ M_n`), the neighbor inclusion of Lemma 10.11 part 1 (`lem:sparse-profile`), the link condition `‖A(x)‖ ≤ 2R` of (10.5) | abstract in M1; M2 instantiates it with the SoS family |
| `SparseSound F` | Lemma 10.8 (`lem:sparse-sound`) for `F` | paper lemma, not yet proved (M3) |
| `SparseRIP` | Fact 6.24 (`fact:sparse-rip`), Baraniuk–Davenport–DeVore–Wakin 2008, Thm 5.2 | genuinely cited |

No other hypotheses. In particular Fact 10.17 (`fact:sparse-em`) and Fact 6.25 (`fact:sparse-bp`,
both forms) are **proved** (`gibbs_tail`, `bp_stable`, `bp_minimizer_bound`).

## Paper result → Lean name

| Paper | Lean | File |
|---|---|---|
| Theorem 10.1 (`thm:sparse-main`), statement | `Theorem10_1_Law` | Statement |
| Theorem 10.1, proof | `theorem10_1_law`, `utility_main`, `inner_bound`, `sample_conditions` | Main |
| Algorithm 10.19 (`alg:sparse`), steps 3–4 | `algLaw` (with `coarseMass`, `fineMass`, `radiusOf`, `thetaLaw`, `score`) | Statement |
| Def. 6.23 (`def:sparse-rip`) | `IsRIP` | Statement |
| Fact 6.24 (`fact:sparse-rip`) | `SparseRIP` (hypothesis) | Statement |
| Fact 6.25 (`fact:sparse-bp`) part 2 / part 1 | `bp_stable` (`C_BP = 6`) / `bp_minimizer_bound`; existence `exists_bpMin` | BasisPursuit |
| restricted orthogonality | `restricted_orthogonality` | BasisPursuit |
| Def. 10.5 (`def:sparse-estimates`) | abstract `CertFamily.M` | Statement |
| Lemma 10.6 (`lem:sparse-basic`) | fields `convex`, `mono`, `zero_mem` | Statement |
| Def. 10.7 (`def:sparse-corruption`) | `IsCorruption` | Statement |
| Lemma 10.8 (`lem:sparse-sound`) | `SparseSound`, `SoundConclusions` (hypothesis) | Statement |
| Lemma 10.9 (`lem:sparse-sketch`) | `sketch_lemma` (core: `sketch_bound`, `cone_bound`, `shelling`) | Profile, BasisPursuit, Shelling |
| Def. 10.10 (`def:sparse-profile`) | `profile` | Statement |
| Lemma 10.11 (`lem:sparse-profile`) | `profile_neighbor_le`, `profile_abs_sub_le`, `profile_le_eta` | Profile |
| Lemma 10.12 (`lem:sparse-crossing`) | `expMass_le_exp_mul`, `expMass_tail`, `crossScore_lip`, `crossScore_exists_zero`, `crossScore_le_imp` | Crossing |
| Lemma 10.13 (`lem:sparse-radius`) | privacy `coarseMass_le`, `fineMass_le`; utility `radius_select` (slack form), `lemma10_13` (with (10.12)) | Radius, RadiusPaper |
| Lemma 10.15 (`lem:sparse-score`) | `score_abs_sub_le`, `score_sublevel_convex`, `score_ball` | Score |
| Fact 10.17 (`fact:sparse-em`) | `gibbs_tail` (`C = 8`) | Gibbs |
| Lemma 10.18 (`lem:sparse-volume`) | `volume_lemma` | Score |
| Cor. 6.8 (exp. mechanism), Fact 6.3 (post-processing), Fact 6.4 (composition) | `gibbs_le_of_le`, `PureDP.map`, inline in `algLaw_pureDP` | Gibbs, Privacy |
| ψ monotone, ψ(x)/x decreasing (Sec. 10.2) | `psi_mono`, `psi_le_ratio` | Psi |

## (b) Where the Lean statement differs from the paper

1. **Running time** omitted (out of scope), and the algorithm is the ideal (exact-arithmetic) one.
2. **Output law and step 5.** Privacy is stated, for every fixed linear sketch `A`, for the law of
   the transcript `(L̂, θ)` of steps 3–4 and for every measurable post-processing of it (this covers
   any measurable selection rule in step 5). Utility is stated for **every** minimizer of the
   basis-pursuit program, together with its feasibility. Privacy of the joint law with the random
   map (Fact 6.3(2)) is not stated separately; the paper's privacy proof also argues per fixed map.
3. **Probability structure.** "With probability ≥ 1 − β" is stated sequentially: outside a set of
   signs of probability ≤ β/8 (E1), outside a set of samples of probability ≤ β/4 (E2), for every
   η₀-corruption with η₀ ≤ cα/√log(1/α), the transcript fails with probability ≤ β/2 (E3–E4).
   Probabilities of possibly non-measurable events are outer measures. This is the paper's union
   bound, organized per conditioning stage; a joint statement would need measurability of the
   adversary and of `M_T(X)` in `X`, which the paper never discusses.
4. **Map when `m = d`.** Signs are drawn in both cases and ignored when `m = d` (identity map).
5. **Density proportional to.** `gibbs Θ g (B) = ∫_{B∩Θ} g / ∫_Θ g` w.r.t. Lebesgue measure on
   `EuclideanSpace ℝ (Fin m)`; the crossing laws are explicit finite masses `expMass`.
6. **`‖·‖_{2,k}`** is defined as `max_{|S| ≤ k} ‖x_S‖₂` (the paper's prose definition in Sec. 6.5.2);
   the variational form `max{⟨v,x⟩ : ‖v‖₂ = 1, ‖v‖₀ ≤ k}` of Sec. 10.2 is equal but this equality is
   not proved in Lean.
7. **`CertFamily.zero_mem`** carries the standing assumptions `0 < η ≤ 1/8`, `R ≥ 0`.
8. **Fact 10.17** is proved for `S : Θ → [0, N]` with null-measurable sublevel sets and `Θ`
   measurable of finite volume (paper: measurable score on a convex body), with `C = 8`. The score
   of step 4 has convex, hence Lebesgue- (null-) measurable, sublevel sets; they need not be Borel.
9. **Lemma 10.13** is proved in two forms: `radius_select` assumes the two slack inequalities of its
   proof directly; `lemma10_13` assumes (10.12) with an explicit absolute `C`.
10. **Constants.** `c = min(1/64, 1/(50400 C_rob²))` and an explicit `C` (`constC`). The proof of
    `δ₀ ≤ α/60` uses `ψ(7η) ≤ √(14c)·α` instead of the paper's
    `δ₀ ≤ 7C_rob c √(3/2 + log(1/(7c))) α`; both tend to 0 with `c`. `C_BP = 6`, so the target is
    `60 δ₀ ≤ α` (paper: `20 C_BP δ₀ ≤ α`, i.e. `10 C_BP δ₀ ≤ α` is what is used).
11. Hypotheses of the theorem that the proof does not use: `ε ≤ 1`.

## (c) Paper steps found unclear or wrong

None of the M1 steps failed. Remarks (no fix to the paper needed for M1):

* `fact:sparse-em` (overview_and_proofs.tex, ~line 878): the paper cites HKMN23 Thm 4.1, which is
  not stated in this form; proved here instead (dyadic peeling, `C = 8`).
* `fact:sparse-bp` second form (preliminaries/main.tex, ~line 893): not stated in CRT08/Candès 08;
  proved here.
* "measurable score" in `fact:sparse-em`: the step-4 score is only Lebesgue-measurable (its sublevel
  sets are convex), which is enough.
* The union bound in the proof of Theorem 10.1 conditions on earlier events (E2 depends on the map
  through `‖A(μ⋆)‖ ≤ 2R` and through `M_T`, which contains the constraint `‖A(μ̃)‖ ≤ 2R`); this is
  why the statement is sequential (item b.3).

## Milestone 2: the paper's family of certifiable means (`SparseMean/SoS/`)

Headline: `paperFamily : CertFamily := sosFamily dkEncoding` (`SoS/DK.lean`) and
`theorem10_1_law_paper : SparseSound paperFamily → SparseRIP → Theorem10_1_Law paperFamily`
(axioms: `propext, Classical.choice, Quot.sound`). Sources read: `formalization/diakonikolas22e.pdf`
(COLT 2022, App. A.2, Def. 38, Facts 39–40) and `formalization/2206.03441v2.pdf` (Def. A.8, Facts A.9–A.10).

| Paper | Lean | File |
|---|---|---|
| `𝒜_k` (10.3) | `akSystem` (`axPoly`, `gPoly`) | SoS/Defs |
| (10.4) certifiably bounded sparse variance | `CertBounded` (sos-lean `Derives … 4`) | SoS/Defs |
| `𝒫_{X,T}`, `Ẽ[μ]`, Def. 10.5 `𝓜_T(X)` | `progSystem`, `pEMean`, `certMeans` (degree 8) | SoS/Defs |
| encoding interface (P1 plain + norm, P2, P3 by typing) | `SparseEncoding` | SoS/Defs |
| Lemma 10.6 (`lem:sparse-basic`) parts 1–3 | `certMeans_convex`, `certMeans_mono`, `zero_mem_certMeans` | SoS/Family |
| Lemma 10.11 part 1 (substitution `w_j = 0`) | `certMeans_neighbor` | SoS/Family |
| abstract family → `CertFamily` | `sosFamily` | SoS/Family |
| DKKPP Def. 38 (`t = 4`) + multiplier of `k − ∑ zᵢ` | `dkEqs` (`bPoly`, `hPoly`, `resPoly`) | SoS/Encoding |
| equations quadratic in `(Y, aux)` | `dkEqs_deg_le` | SoS/Encoding |
| proof ⇒ square form (DKKPP "by Fact 30") | `sqCert_of_certBounded` | SoS/SquareForm |
| Fact 39 analogue (direction used), plain / norm-bounded | `dk_extend` / `dk_extend_norm` | SoS/Extension |
| Fact 40 analogue, degree 2 | `dk_derive` | SoS/Derivation |
| size: equations, auxiliaries | `dkEqs_mem_monSet` + `card_monSet_le`, `card_dkAux_eq`, `card_dkAux_le` | SoS/DK |

**Construction.** Free variables `F = (v, z)` (`2d` of them). `b = 1 + η log(1/η) − vᵀΣ_Y v`.
`h = ∑ₗ aₗ pₗ + ∑ⱼ qⱼ² + g ∑ⱼ q'ⱼ²` with unknown coefficients: `pₗ` on monomials of degree
`≤ 4 − deg aₗ` (= 2), `D = |Mon 2|` squares `qⱼ` on monomials of degree `≤ 2`, and
`|Mon q'|` squares `q'ⱼ` on monomials of degree `≤ (4 − deg g)/2` (= 1). `𝒱_Y` = all coefficients
of `b − h` as a polynomial in `F` (monomial by monomial, not modulo the ideal).

**Size check (paper: `O(d⁴)` equations and `O(d⁴)` auxiliaries) — consistent.** Nonzero equations
are coefficients of monomials of degree `≤ 4`: at most `C(2d+4, 4) ≤ (2d+1)⁴`. Auxiliaries (d ≥ 1):
`(2d+1)·C(2d+2,2) + C(2d+2,2)² + (2d+1)²`, proved `≤ (2d+1)³ + 2(2d+1)⁴`. The `O(d⁴)` comes from the
`D² ` Gram coefficients of the `qⱼ`.

### Where the construction differs from or goes beyond the paper's text

1. **Inequality multiplier.** DKKPP's Def. 38 and Facts 39–40 are for equality axioms (their
   sparsity system has `∑ zᵢ = k`). The paper's `𝒜_k` keeps `∑ zᵢ ≤ k` (unchanged here) and adds "a
   sum-of-squares multiplier for `k − ∑ zᵢ ≥ 0`"; we take `g · ∑ⱼ q'ⱼ²` with squares of degree
   `≤ (4 − deg g)/2 = 1`, consistent with the constant multiplier `s/k` in the proof of Lemma 10.21.
   The analogues of Facts 39–40 for this extended system are proved, not cited.
2. **Fact 39** is proved in the direction the paper uses (a certificate ⇒ an extension). The converse
   is not proved (not needed).
3. **Number of squares.** DKKPP: `D < |F|^{O(t)}`. Here `D = |Mon 2| = C(2d+2, 2)` exactly (Gram
   factorization of the given squares, `gram_family`); this is what makes P1 work for every
   certificate.
4. **Norm-bounded P1.** Stated for certificates in square form (`SqCert`: multipliers `pₗ` and
   square roots `qⱼ, q'ⱼ` given explicitly), with squared certificate norm `∑‖pₗ‖₂² + ∑‖qⱼ‖₂² +
   ∑‖q'ⱼ‖₂²`. The auxiliary values have squared norm **equal** to it (`B' = B`). For a proof given
   only by sos-lean's `size` (ℓ₁ norm of the sum-of-squares polynomials, not of their square roots)
   no bound follows: the trace of a Gram matrix is not controlled by the coefficients of the
   polynomial it represents. DKKPP assume bounded bit complexity of the coefficients of the
   certificate polynomials; which certificate representation they bound is not explicit.
5. **Coefficient matching** is over all monomials of `F` (a set of equations indexed by `F →₀ ℕ`);
   only those of degree `≤ 4` can be nonzero (`dkEqs_mem_monSet`).
6. **P3** ("`𝒱_Y` only involves `Y` and the auxiliary indeterminates") holds by typing: the
   equations live in `MvPolynomial ((Fin n × Fin d) ⊕ Aux) ℝ` and are renamed into the program.
7. **Interface hypotheses** of `SparseEncoding` are exactly (P1) plain, (P1) norm-bounded, (P2),
   degree `≤ 2`; Lemma 10.6 and Lemma 10.11 part 1 use only (P1) plain and (P3).
8. **Lemma 10.6 part 3** uses `0 < η ≤ 1/8` (only `η ≤ 1` is needed) and `R ≥ 0`.

No step of the paper failed in M2.

## Milestone 3: Lemma 10.8 from resilience (`SparseMean/Resilience.lean`, `SparseMean/Robust/`)

Final headline (`Robust/Sound.lean`):

```
theorem SparseMean.theorem10_1 : GaussianResilient → SparseRIP → Theorem10_1_Law paperFamily
```

`#print axioms`: `[propext, Classical.choice, Quot.sound]` (also for `certMeans_sound`,
`sparseSound_paper`). `Statement.lean` is byte-identical to the M1 snapshot.

**Hypotheses of `theorem10_1`:** `SparseRIP` (Fact 6.24, cited) and `GaussianResilient`
(Lemma 10.21, `lem:sparse-regular`, a lemma of the paper stated literally: absolute `C, C_res > 0`;
for `1 ≤ k ≤ d`, `d ≥ 2`, `η ∈ (0, 1/8]`, `β ∈ (0, 1)`, `n ≥ C(k² log d + log(1/β))/ψ(η)²`,
`P[samples from N(μ⋆, I_d) are not η-resilient] ≤ β`). `SparseSound` is no longer a hypothesis.

| Paper | Lean | File |
|---|---|---|
| Def. 10.20 (`def:sparse-regular`), `C_res` a parameter, condition 4 = `CertBounded` | `Resilient` | Resilience |
| Lemma 10.21 (`lem:sparse-regular`) | `GaussianResilient` (hypothesis) | Resilience |
| Lemma 10.22 (`lem:sparse-overlap`) parts 1–4 | `pE_null`, `pE_bb`, `pE_sq_mul_b`, `pE_sq_mul_one_sub_b`, `slack_eq`, `pE_sq_mul_slack` | Robust/Tools |
| Lemma 10.23 (`lem:sparse-selector`) | `pE_selector` (+ `exists_top_finset`) | Robust/Tools |
| SoS Cauchy–Schwarz with Boolean weights | `pE_cauchySchwarz`, `pE_weighted` | Robust/Tools, Chain |
| (10.17) split, (10.18)–(10.23), (10.21) | `pE_main_ineq` (uses `mP_eq_avg`, `avg_xL_sq`) | Robust/Bound |
| pE Cauchy–Schwarz, bound `(15 + 10 C_res) ψ(ρ)²` | `pE_direction_bound` | Robust/Sound |
| Lemma 10.8, deterministic, any encoding | `certMeans_sound` (`C_rob = 1 + √(15 + 10 C_res)`) | Robust/Sound |
| Lemma 10.8 for `paperFamily` | `soundConclusions_paper`, `sparseSound_paper` | Robust/Sound |

**Differences from the paper's text (M3).**

1. **Sum-of-squares steps through pseudoexpectations.** The paper proves `𝒫_{X,T} ⊢₆ (10.21)` and
   then applies soundness (Fact 6.13, `fact:pseudo`) and pE Cauchy–Schwarz (Fact 6.15, `fact:pE-CS`). Here each step is proved directly for every
   degree-8 pseudoexpectation satisfying `𝒫_{X,T}` (soundness applied inline): Lemmas 10.22 and
   10.23 are stated as their consequences for such `Ẽ` (e.g. `Ẽ[p² bᵢ] ≥ 0`, `Ẽ[r (bᵢ² − bᵢ)] = 0`
   with explicit degree budgets), not as `⊢` statements. The only genuine sum-of-squares proof used
   is (P2) of the encoding (degree 2, via `Derives.apply_nonneg`). The conclusion of Lemma 10.8 is
   about `𝓜_T(X)` and is unaffected.
2. **Lemma 10.23** is applied with a dominating `q`-set (`exists_top_finset`) instead of sorting;
   the identity (10.20) is the same.
3. **Hypotheses.** `certMeans_sound` needs `n ≥ 1` (implied by the sample size in Lemma 10.8),
   `C_res ≥ 0`, and the `η`-resilience of `X⋆`; it holds for every encoding with (P1) plain and (P2).
   It does not need `η ≤ 1/8` beyond `ρ = η + T/n ≤ 1/8` in part 2.
4. The constants match the paper: `(1 − 3ρ) ≥ 5/8`, `(8/5)(9 + 6 C_res) ≤ 15 + 10 C_res`,
   `C_rob = 1 + √(15 + 10 C_res)`.

**Ingredients of Lemma 10.21's proof cited without theorem numbers** (`deferred_proofs.tex`):
- line 63: smallest eigenvalue of a `k × k` Gaussian sample covariance, `[vershynin2018high]`, no number;
- line 71: `χ²` tail `2j + 3t`, `[vershynin2018high]`, no number;
- line 74: quadratic form on the sphere vs a `1/4`-net, `[vershynin2018high]`, no number;
- line 45: duality of the `ℓ₁` relaxation, `[daspremont2007direct]`, no number;
- line 7: "as usual" deterministic conditions, `[balakrishnan2017computationally, diakonikolas2019outlier]`, no number;
- line 41: conditions 1–3 "standard", `[diakonikolas2023algorithmic, Section 3.6]` (a section) and
  `[li2018principled, Theorems 3.4.5–3.4.6]` (numbered);
- line 44: `[li2018principled, Section 3.4]` (a section; `[balakrishnan2017computationally, Theorem G.1]` is numbered);
- uncited standard facts: Gaussian norm concentration (line ~61), Bernstein's inequality per entry
  (line 96), Gaussian concentration for Lipschitz functions (line 100), the minimax theorem
  (line 103), the `9^k`-point `1/4`-net.

## Resilience survives rounding (`SparseMean/Rounding.lean`)

`resilient_of_rounding`: for `1 ≤ k ≤ d`, `η ∈ (0, 1/8]`, `(η/4)`-resilient `X⋆` with constant
`C_res`, and `‖X̃ᵢ − X⋆ᵢ‖_∞ ≤ τ ≤ ψ(η)/(20k)`, the `X̃ᵢ` are `η`-resilient with constant
`2 C_res + 1`. Proposed for the appendix; **not used by `theorem10_1`**. Axioms: standard three.
Every step of the proposed proof went through with the proposed constants:
`ψ(η/4) ≤ ψ(η)/3` (proposal: `0.33 ψ(η)`), `(η/4) log(4/η) ≤ (5/12) η log(1/η)`, `A ≤ 1.12`,
`|⟨X̃ᵢ − X⋆ᵢ, u⟩| ≤ τ√k`, `2τ²k ≤ log(1/ρ)`, `‖F‖_max ≤ 4.24τ + 4τ² ≤ 10τ ≤ η log(1/η)/(2k)`.
Remarks: (a) the hypothesis `C_res ≥ 0` is not needed and was dropped; (b) the degree-4 bound
`𝒜_k ⊢₄ vᵀFv ≤ s` (`cert_bilinear`, `RoundingCert.lean`) is the identity of lines 113–116 written as
a sum over all ordered pairs `(i, j)`, which covers the diagonal and needs neither symmetry of `F`
nor the separate diagonal term; it uses `s = 10kτ ≥ k‖F‖_max`.

The subsequent finite-bit proof uses the rounding lemma to pass from Gaussian samples to integer records. Its remaining probabilistic input is `GaussianCore`, the concentration and minimax part of Lemma 10.21.

## M4.0: bit model (statement and cited results, for review)

* `SparseMean/Bit/Statement.lean`: `SparseMean.Bit.Theorem10_1`. One Turing machine, with
  absolute `K, D`, reading `((k, d, R, ε, α, β), ℓ₀, records)`; coordinates are integer multiples
  of `2^{-ℓ₀}`, encoded by sign and binary digits with `ℓ₀` digits after the point
  (`numerical_implementation.tex` lines 67–68). Pure `ε`-DP on every data set of such records, for
  every `ℓ₀`. Utility on the records `π(X)` (`def:sparse-record-map`, lines 54–64, with `ℓ₀` the
  least integer with `2^{-ℓ₀} ≤ η/(20k)` for the algorithm's rational `η ∈ [cα/√log(1/α), 2cα/√log(1/α)]`)
  of an `η₀`-corruption of Gaussian samples, for every admissible `R̄`. The tex `ζ` of
  `lem:sparse-rounding` is the Lean `τ` of `resilient_of_rounding`.
* `SparseMean/Bit/Cited.lean`: `HKMNPure` ([HKMN23, Theorem 4.1] as restated in `thm:hkmn-pure`,
  `sampling/main.tex` line 174, for Turing machines; the docstring explains the reading of the
  time bounds and the restrictions that make it a special case of the source), and
  `GaussianResilientSized` (Lemma 10.21 with the certificate size bound of
  `numerical_implementation.tex` lines 248–250, which is prose in the paper).
* `SparseMean/Bit/PLAN.md`: the route for every numerical component, the step list of
  `numerical_implementation.tex`, the M3 upgrade, and the size estimate. It proposes computing
  the deficit with the proved sos-lean solver, with a deficit adapted to its approximate
  satisfaction (a deviation from `def:sparse-cert`), rather than citing HKMN Lemmas C.3–C.6. These
  lemmas do not cover the candidate `μ̃`.

## M4.0 review outcome and route-independent pieces (2026-12-02)

* **Frozen statement.** `SparseMean/Bit/Statement.lean` is accepted as the target and frozen.
  SHA-256 `0bf80a8cc424eda2bde2bca84df1e11b1f9b68578fec5ffe5f4d5f24d2f6c67f`. Its header states
  the parameter tests as a convention and a deviation from the paper's algorithm: the machine
  checks `1/ε ≤ n`, `log₂ R ≤ n`, `α² n ≥ 1` and `log₂(1/β) ≤ n` on the public input, and outputs a
  constant if one fails.
* **`HKMNPure`** is kept as proposed. It is the paper's restatement (`thm:hkmn-pure`), not checked
  against the HKMN23 PDF; Deepak has to sign off on this rendering.
* **`GaussianCore`** (`SparseMean/GaussianCore.lean`) replaces the proposed
  `GaussianResilientSized`. It cites only the probabilistic part of Lemma 10.21: conditions 1–3
  (`deferred_proofs.tex` lines 59–83), and the conclusion of the minimax step (lines 85–104), i.e.
  a symmetric `Z` with `‖Z‖_max ≤ s/k` and `K ⪯ (1 + s) I + Z`, where `s = η log(1/η)/2`.
  Proved from it:
  * `bilinear_identity` (lines 113–116);
  * `core_identity` (lines 106–116);
  * `exists_coreSqCert`, an explicit `SqCert` with `normSq ≤ d ‖mean - μ⋆‖² + 16 (d+1)³`;
  * `derives_of_sqCert`, and `resilient_of_core`;
  * `gaussianResilient_of_core : GaussianCore → GaussianResilient`;
  * `theorem10_1_of_core : GaussianCore → SparseRIP → Theorem10_1_Law paperFamily`.

  The minimax-free form was enough for every step.
* **Route-independent pieces** (`SparseMean/Bit/`):
  * `GaussTail.lean`: Chernoff tails for `N(m, 1)`; `sampleLaw_coord_bound`: with probability
    `≥ 1 - β/8`, every coordinate satisfies `|X⋆ᵢⱼ| ≤ R + 2√d + √(2 log(8n/β))`, so
    `‖X⋆ᵢ‖_∞ ≤ R̄` for every admissible `R̄`.
  * `Records.lean`:
    * `recReal_close` (`‖π(x) - x‖_∞ ≤ 2^{-ℓ₀}`), `mesh_le`, `mesh_le_psi` (eqn:sparse-mesh);
    * `dp_records` (privacy on records), `corruption_records`;
    * `resilient_records` (`lem:sparse-rounding` with `ζ = 2^{-ℓ₀}`);
    * `records_sound`: Lemma 10.8 for records, with `C_rob' = 1 + √(25 + 20 C_res)`.
  * `QueryRound.lean`: `γ_q` (exact, via `Nat.clog 4`), `[θ]_q`, distance `≤ νγ/2`, bounded
    coordinates, and agreement of the rational and real versions (tex 341–350). It imports all of
    Mathlib.
  * `RadiusLaw.lean`: the level-set implementation of an exponential mechanism with sandwiched
    sets (tex 363–386), as a `PMF`. Privacy is
    `DifferentiallyPrivate Adj _ (a ⌈8(Δ + 4γ)⌉/4 + 4τ) 0`, and the law is pointwise within
    `e^{±(2τ + a(4γ + 1/8))}` of the exact mechanism.
* **Deviation from the paper.** The algorithm zeroes records with a coordinate above
  `R̄_alg + 1` (ℓ∞), instead of `‖X_i‖₂ > R̄` (tex 418). Only coordinate tails are then needed.
  Gaussian norm concentration (line 422) is not formalized.
* **`SparseMean/Bit/DEFICIT.md`** is the design note for the solver-based deficit, for an
  independent check. The route is provisional until it is confirmed.

### HKMN23 checked against the source (2026-12-02)

`formalization/2212.05015v3-3.pdf` (arXiv v3) read: §4 (Theorem 4.1, Definition 4.3, Lemmas 4.4,
4.5, Fact 4.6, Lemma 4.7 and the proof of Theorem 4.1), Lemma A.11, Definitions 5.5–5.6 with
§§5.4.5–5.4.6, and Appendix C (C.1–C.6). `HKMNPure` is Theorem 4.1 / Lemma 4.7 with the paper's
patch to Lemma A.11 (output the inner-ball center when rejection sampling times out). The
`Cited.lean` header records this, the reading of the time bounds, and a slip in the proof of
Lemma 4.7 (`T̂` should be shifted by one unit). Two changes to `HKMNPure` follow the source, and
both keep it within the source:
* the hypothesis `ε < 1/2` (Lemma 4.5);
* the conclusion `2 D³ γ₅ ≤ r` (`γ₅ = r γ₆ / d³`, `γ₆ ≤ d^{-100}`).

**Coin count (our reading, approved by Deepak 2026-12-02).** `HKMNScore.Concl` also states that
the sampler's coin count `coins(p, Y)` is computable (to `encNat`) within the same bound
`K' (|(p, Y)| + size + ⌈1/ε⌉ + 1)^F` as the sampler. HKMN do not discuss coin-string conventions;
their sampler, with the paper's timeout patch, uses a polynomially bounded number of fair bits fixed
by public quantities. The one machine of `theorem10_1_bit` needs the count to cut its coin string.
`Bit/Cited.lean` SHA-256 before: `190ec728…5cc58`; after: `64b5d834…c5b6b`.

The deficit route is decided (sos-lean solver). `DEFICIT.md` §0 states the modified deficit in
paper form; its top paragraph explains why `def:sparse-cert` is not an instance of HKMN Assumption
C.1, so Theorem C.6 is not cited.

## M4: the deficit math layer (2026-12-02)

The design note `SparseMean/Bit/DEFICIT.md` passed the independent check with fixes (items 1–7
applied). The route is the proved sos-lean solver, chosen by Deepak. Files in
`SparseMean/Deficit/`:

| file | content |
| --- | --- |
| `Defs` | program `𝒫^L_T` (`sys`), slack `ν_c F(T)`, `Cert`, `CertNP`, `deficit`, `profile` |
| `Slack` | F1–F5 for `F(T) = 2^{⌊κT⌋}(1 + {κT})` |
| `Shift` | Lemma M (`approxSatisfies_sys_add`), Lemma L (`approxSatisfies_sys_L`), constraint identification |
| `Sens` | Lemma S (`approxSatisfies_pEJ`: substitution `w_j ↦ 0`, slack ×4) |
| `Convex`, `Inf`, `Props`, `Instances` | range, monotone certifiability, quasi-convexity, Lipschitz `1/ν_ρ`, sensitivity 1 (`deficit_neighbor`, `profile_neighbor`), profile monotone in `L` up to `1/κ` |
| `Oracle`, `Search`, `Eval`, `LowBall` | solver guarantee on pseudoexpectations (`SolverAnswer`), claims (a), (b), binary search, deficit and profile to `γ/2 + Δ`, Lemma B |
| `FirstMoment`, `Witness` | §5.2 bounds on `Ẽ[μ̃]` (sketch, Euclidean, ℓ₁, top-`k`); §5.1 point witness |
| `Restrict`, `ProgA` | restriction to `PVar`; `progSystemA` (M3 program with Boolean bounds, real `T`) |
| `ApproxTools`, `ApproxSound` | M3 tools and Lemma 10.8 under approximate satisfaction: `pEA_direction_bound` (`(20 + 10 C_res) ψ(ρ)²` plus an explicit error), `pEA_sparseNorm_bound`, `pEA_sound`; the certificate step through `dk_derive_sized` |
| `DKSize` | `dk_derive_sized`: derivation of size `Zdk`, independent of `u`; `Zdk_le` (poly in `d, k`) |
| `Decode` | basis pursuit through the solver (degree 2): `decode_error` |

Also: `Bit/RadiusImpl.lean` (the level sets of the crossing score built by binary search on
approximate profile values, a `LevelHyp` instance, privacy `9ε/32 + 4τ`) and `Bit/GridCount.lean`
(Fact 4.6, proved).

Added since: `Deficit/Volume.lean` (Lemma 10.18 for the deficit, from a soundness hypothesis),
`Bit/GridTail.lean` (the grid version of Fact 10.17, with a `log 4` shift), and
`Deficit/ErrBound.lean`. The last gives `mainK ≤ 132 (n+1)(d(R∞+R+1))²` and
`pEA_sound_explicit`, Lemma 10.8 under approximate satisfaction with an explicit polynomial error.

## Bit-model assembly (2026-12-02)

The bit statement is `SparseMean.Bit.Theorem10_1` in `Bit/Statement.lean`. The
headline uses `Bit.HKMNPure`, `GaussianCore`, and `SparseRIP`. Its SoS solver
comes from `SoS.Solver.exists_solver_quadratic`. `TM/HKMNHyp.lean` proves the
deficit-score hypothesis with that same solver. `Assembly/Concrete.lean`
proves privacy and `Assembly/UtilFinal.lean` proves the frozen utility clause.
The headline proof uses the exact output-law formulas in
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

The implementation reads the frozen coordinate encoding as framed words and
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
deficit's public test fails. Its count is supplied by the frozen HKMN contract.
The machine allocates the full tape using a fixed polynomial in the original
input length and slices off the exact lengths for the sketch, radii and
sampler. The output law is invariant under replacing one sufficient tape
length by another. See [the departures table](Bit/DEFICIT.md#6-departures-from-the-appendix)
for the numerical and algorithmic choices.

The three inputs are HKMN’s pure sampler contract (`thm:hkmn-pure`),
the Gaussian core of Lemma 10.21 (`lem:sparse-regular`), and the sparse
restricted isometry bound of Fact 6.24 (`fact:sparse-rip`).

The sampler adapter fills a short local tape with false bits to present the
cited machine with an exact-length tape on every call. `CoinsEnough` proves
that this fill is inactive on every reached path with the prescribed outer
tape. The parameter gate on the original record word returns `[]` on a rejected
input. `runsWithin_concrete` bounds time, space, and fair coins by a single
absolute polynomial in the original input length.

### Frozen SHA-256 values

| File | SHA-256 |
| --- | --- |
| `SparseMean/Bit/Statement.lean` | `0bf80a8cc424eda2bde2bca84df1e11b1f9b68578fec5ffe5f4d5f24d2f6c67f` |
| `SparseMean/Statement.lean` | `104334773c78a29a6261283b276060000538bcfc55adeef0799a737491bdaa3c` |
| `SparseMean/Bit/Cited.lean` | `64b5d8343f7a1cf89260c6c19d64cbd510ceebb391b9fc2aa225f578361c5b6b` |

## Build note: `allowNonModules` (2026-12-02, approved)

`lakefile.toml` sets `allowNonModules = true` on the `SparseMean` library, and on no other library.
Lake 4.37 warns for every non-module file that imports Mathlib directly, the frozen `SparseMean/Statement.lean`
among them. Every module's trace log then replays its imports' logs once per import path, so the
warnings grew exponentially: `HKMNInstance.trace` held 29,990 copies of `Statement.lean`'s three
warnings, `HKMNSearch.trace` was 629 MB, and `lake build` aborted with a stack overflow. In Lake's
`fetchImportInfo` (`Lake/Build/Module.lean`), the flag gates only these two `logWarning` calls. It
has no effect on elaboration or checking.
