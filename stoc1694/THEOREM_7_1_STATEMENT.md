# Theorem 7.1 statement and proof map

Source at statement freeze: `2e542b4e92c4c9fdcd2f1334ffddf88bb6ff5670`.
The target is the theorem labeled `thm:sbm-partial` in
`sections/sbm_high_accuracy/main.tex`. The finite construction is in
`sections/sbm_high_accuracy/finite_implementation.tex`.

| Clause | Lean rendering |
|---|---|
| One absolute constant | `∃ C : ℝ, 0 < C ∧ ...` precedes every parameter. |
| Runtime polynomial in both inputs for fixed ε | One `RandAlg` per ε. The graph is paired with the unary word of length `m` encoding working accuracy `1/m`. The finite implementation chooses a dyadic `α₀ ∈ (α/4,α/2]`, so `m = 1/α₀` is a power of two and `2/α ≤ m < 4/α`. The paired input has length `2*m + 1 + (n+1+n²)`. Both runtime and fair-bit polynomials belong to the same algorithm for every α. |
| Output and privacy | For every graph on `n ≥ 2` vertices and every fair tape the output is exactly `n` label bits. `KSMain.PureDP KSMain.EdgeAdjacent` bounds all events for every edge-adjacent graph pair. |
| Signal and utility | With the exact two inequalities of `sha:eq:partial-conditions`, for every planted labeling the PMF binds the independent-edge SBM to the algorithm's fair-tape output law. The success event is `(1/2) * (1 - absOverlap y x) ≤ α`, with probability at least `1 - 10 * exp(-n)`. |

## Source differences and resolutions

1. The submitted `eb5d2df` states `n ≥ 2` in Theorem 7.1. HEAD leaves the
   size implicit there and retains it in the finite algorithm and proposition.
   The Lean target follows the requested `n ≥ 2` domain.
2. The submitted theorem includes `d(1+γ) ≤ n`. HEAD drops it from the
   theorem while retaining the same Bernoulli formula and the guard in the
   concentration proof. The Lean theorem keeps the guard as the domain of the
   Bernoulli SBM over **all** planted labelings. For an agreeing pair the
   parameter would otherwise exceed one. Using the total Lean definition with
   clipping outside this domain would be false. For example with `γ=1/2`
   and sufficiently large `d ≥ 2n`, every planted labeling produces the
   complete graph. With `α=1/8`, the recovery events for an all-equal label
   vector and a balanced one are disjoint, so under the same algorithm output
   law both cannot have probability above `1/2`.
3. HEAD's theorem says ε-differentially private. Appendix A states pure edge
   privacy and proves it on all graphs. The Lean statement spells out both
   qualifiers. The submitted text made them explicit at the theorem as well.
4. The same asymptotic polynomial in `n` and `1/α` appears in both source
   versions. The Lean theorem expresses its uniformity by moving the choice of
   a single machine before α and giving it only the dyadic working-accuracy
   word. There is no input for `d`, `γ` or the community sizes.
5. The finite implementation gives `1 - 7e^{-n}`. The final statement uses
   the headline's `1 - 10e^{-n}`. The probability is joint over the graph and
   fair bits as in the submitted statement. The unknown-degree proof was moved
   from `main.tex` to `unknown_degree.tex`. The finite implementation and
   its numerical tools are byte-identical between the revisions.

## External hypotheses

The list is fixed in `SBMPartialStatement.lean` and `SBMPartialAudit.lean`.
See `SBMPartialCited.lean` and `CitedAlgorithms.lean` for the source
statements and their Lean forms.

- GLS, Corollary 4.2.7, weak optimization from weak separation. Checked
  against the corrected second edition. The existing docstring records the
  translation from oracle-polynomial time to `PolyBit` and the dependence
  on answer lengths.
- Candès and Plan, Theorem 2.3, independent random-sign matrix RIP.
- Ferone, Nitsch and Trombetti, Theorem 1.1 at `p=2`, weighted Poincaré inequality.
- Pisier, Theorem 1.1 and equation (4.1), real Grothendieck inequality and its constant.

## Proof map

| Paper component | Lean dependency or obligation |
|---|---|
| Graph noise concentration and empirical edge density | Reuse `KSSBMTools` and `KSSparseConcentration` and obtain the all-label norm bound using Grothendieck's inequality. |
| Random sign sketch and latent score | Instantiate rank-four RIP and prove the required nuclear-norm stability and deterministic sketch geometry. |
| Score and decoder evaluation (A.18) | Give the rational elliptope separation and objective maps, then apply GLS and prove exact feasibility repair. |
| Finite-grid sampler (A.14–A.16) | Use weighted Poincaré for the interpolated log-concave density, prove the finite spectral-gap and mixing estimates, and realize the scan on a tape. |
| Scalar initialization and composition (A.19, A.21) | Reuse the finite PMF samplers and `SBMGatedComposition` and discharge their accuracy and tape-cost bounds. |
| Spectral rounding (A.20) | Prove the exact rational power-column choice and sign bound, with polynomial bit cost using `PolyMatrix`. |
| Finite recovery and the headline | Join the law-level privacy and utility proof with equality to one fair-tape function. Build its `RandAlg` and discharge the exact audited statement. |

## Checked component proofs

- `SBMPartialParameters` supplies the dyadic accuracy and privacy choices,
  the uniform input-length bound, and the two signal inequalities after
  changing to the working parameters.
- `rank_four_rip` in `SBMPartialRIP.lean` specializes Candès–Plan to the exact rank-four
  distortion and failure probability and gives one absolute sketch dimension
  multiplier.
- `uniformNoise` and `uniformNoise_simple` in `SBMPartialNoise.lean` prove the
  all-labeling concentration bound, using the cited real Grothendieck
  inequality and the library's Bernstein bound.
- `spectralRound_accuracy` in `SBMSpectralPower.lean` proves the error bound for the
  exact first maximal nonzero rational Rayleigh column in Corollary A.20.
- `SBMPartialGrid` proves reference grid atom floors and sensitivity.
  `Mixing.totalVariation_walkLaw_le` in `SBMPartialMixing.lean` proves exact TV decay for
  the implemented walk's ideal finite kernel given its Dirichlet gap.

- `poly_spectralRound` in `SBMRationalRoundingCost.lean` computes the A.20
  function on the encoded rational inputs in deterministic polynomial bit time.
- `SBMPartialEmpirical` proves score sensitivity, the population optimum and
  correlation gap for every labeling, and the uniform empirical-to-population
  comparison needed by the gate.
- `SBMPartialHat1D` and `SBMPartialHatProduct` prove the hat partition of
  unity, boundary masses, and exact product integrals used for the grid gap.
- `SBMPartialLaplace` proves the scalar reference law's normalization, CDF,
  pure-privacy event comparison and exponential tail. `SBMPartialMetropolis`
  proves detailed balance and laziness of the finite ideal kernel.

- `SBMPartialBranch` proves the exact rational acceptance test, degree
  estimate and deterministic utility bounds in both branches. The accepted
  branch takes an explicit RIP reconciliation inequality for the decoder.
- The grid modules prove nearest-neighbor geometry and reversibility,
  product variance tensorization, the interpolant's almost-everywhere
  gradient bound and the Poincaré transfer, and the Dirichlet comparison.
- `SBMPartialLaplaceEval` gives certified rational CDF intervals at polynomial
  bit cost. `SBMPartialScalarLaw` proves the law of clipping and rounding the
  reference Laplace release and its eventwise privacy and tail estimates.
- `SBMPartialSchur`, `SBMPartialSDPRepair` and `SBMPartialPSDCut` verify the
  normalized cone, exact feasibility repair from weak optimization, and
  separation of affine PSD pencils using symmetric elimination.

- `SBMPartialHatVariance`, `SBMPartialGridEnergy`, `SBMPartialHatEnergy`,
  `SBMPartialHatGap` and `SBMPartialHatScore` prove the exact Dirichlet gap
  for the ideal finite-grid walk and check the mesh bound for the score.
- `SBMPartialGridRows`, `SBMPartialSchedule` and `SBMPartialGridSampler`
  prove pure privacy for the actual finite transition kernel given certified
  lower endpoints and the public schedule. `SBMPartialHatTail` proves the
  Gibbs score tail for any finite law with the required pointwise upper bound.
- `SBMPartialScalarAtoms` computes the ideal rounded atom masses and proves
  a uniform lower bound. `SBMPartialScalarTape` proves the pointwise
  comparison for the actual ticket sampler from certified intervals.
- `SBMPartialPSDCutCost`, `SBMPartialSDPChart` and `SBMPartialSDPSeparation`
  give the rational PSD cut cost, the elliptope coordinates, and the exact
  lifted-body separation guarantee for A.18.
- `SBMPartialDecodeTransfer` proves the paper's decoder deficit inequality
  using the frozen rank-four RIP premise. The proof uses the positive
  block-matrix tangent decomposition and gets `2*Def X+3/n` before taking
  the paper's upper bound `3*Def X+6/n`.

- `SBMPartialSDPGeometry`, `SBMPartialSDPSeparationCost` and
  `SBMPartialSDPGLS` verify the radii, compile the exact separation oracle
  and instantiate GLS uniformly for the lifted family.
  `SBMPartialSDPObjective` proves feasible repaired score intervals and
  the decoder's residual guarantee as quantitative optimization statements.
- `SBMPartialGridEnvelope` and `SBMPartialGridLaw` give the privacy budget
  and the score tail for the same finite dyadic grid law.
  `SBMPartialPenalized` proves the score's concavity, Lipschitz bound, and
  edge sensitivity on all graphs and sign maps.
- `SBMPartialScalarRelease`, `SBMPartialScalarLower` and
  `SBMPartialScalarSchedule` prove the privacy and accuracy of each scalar
  law with the public precision and certified CDF intervals.
  `SBMPartialTicketCost` and `SBMPartialTableCost` compile the actual exact
  integer ticket table, including its final residual slot.
- `SBMPartialUtility.a22_utility` proves the joint `1-7*exp(-n)` bound for
  the A.21 law given the scalar, RIP, sketch and decoder guarantees, for
  every planted labeling. Pure privacy is tracked separately on all graphs.

- The `SBMPartialSDP*Cost` modules compile the exact semidefinite pencils,
  empirical coefficients, tolerance schedule, feasible repair and matrix
  reconstruction. `SBMPartialSDPRawQueries` compiles the three A.18 inputs
  directly from graph, sign and rational point encodings. `SBMPartialOracleAdapter`
  obtains the certified value intervals and decoder from the fixed GLS hypothesis.
- `SBMPartialInitialization` and `SBMPartialScalarCost` identify each clipped
  scalar release with its exact ticket computation. `SBMPartialGridRowTape` and
  `SBMPartialGridProgramCost` identify each encoded walk with the finite law.
  The mesh starts at the deterministic all-zero index vertex. Each nontrivial
  direction uses separately certified score and exponential intervals.
- `SBMPartialProgram`, `SBMPartialTapeCost` and `SBMPartialRandAlg` compile
  Algorithm A.21 as a single tape program with a polynomial fair-bit budget.
  The gate, both scalar releases, the sign map, the sketch and spectral rounding
  agree with the law at every valid input and tape.
- `SBMPartialRecoveryLaw` proves all-event pure edge privacy and the headline
  recovery probability. `Solutions/SBMPartialFinal.lean` proves
  `PurePrivacy1694.theorem7_1` with the four frozen cited hypotheses. The
  frozen audit restates the full conclusion with the universal constant and
  uniform algorithm quantifiers expanded.

Run `./accept_lemma4_1_theorem7_1.sh --all` from `formalization/stoc1694`
to rebuild the library and check the exact theorem statements and axioms.
