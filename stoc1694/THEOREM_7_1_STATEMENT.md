# Theorem 7.1 · Partial recovery in the SBM

See Section 7 and Appendix A.3. [`SBMPartialStatement`](Solutions/SBMPartialStatement.lean) specifies the result, [`SBMPartialFinal`](Solutions/SBMPartialFinal.lean) proves `PurePrivacy1694.theorem7_1` and [`SBMPartialAudit`](Solutions/SBMPartialAudit.lean) checks the expanded quantifiers.

| Clause | Lean rendering |
|---|---|
| One absolute constant | `∃ C : ℝ, 0 < C ∧ ...` precedes every parameter. |
| Runtime polynomial in both inputs for fixed ε | One `RandAlg` per ε. The graph is paired with the unary word of length `m` encoding working accuracy `1/m`. The finite implementation chooses a dyadic `α₀ ∈ (α/4,α/2]`, so `m = 1/α₀` is a power of two and `2/α ≤ m < 4/α`. The paired input has length `2*m + 1 + (n+1+n²)`. Both runtime and fair-bit polynomials belong to the same algorithm for every α. |
| Output and privacy | For every graph on `n ≥ 2` vertices and every fair tape the output is exactly `n` label bits. `KSMain.PureDP KSMain.EdgeAdjacent` bounds all events for every edge-adjacent graph pair. |
| Signal and utility | For $0<\alpha<1/2$, $\gamma^2d\ge C/\alpha^4$ and $\varepsilon\gamma d\ge C/\alpha^2$, every planted labeling has error at most $\alpha$ up to global sign with probability at least $1-10e^{-n}$ over both the graph and the fair bits. |

The utility guarantee uses $n\ge2$ and $d(1+\gamma)\le n$, so the Bernoulli parameters are valid for every planted labeling. The algorithm receives neither $d$ nor $\gamma$. The proof gives $1-7e^{-n}$ before weakening to the headline bound.

## Dependence on privacy

Lean fixes $\varepsilon$ before choosing the machine. Appendix A.3 separately gives a uniform time bound polynomial in $n$, $1/\alpha$ and $L=1+\log(1/\min\{\varepsilon,1\})$. The machine in that argument also reads a dyadic $\varepsilon_0\in(\min\{\varepsilon,1\}/4,\min\{\varepsilon,1\}/2]$.

Each scalar release uses $O(n^2+L)$ bits. The mesh is independent of the privacy input. With $\lambda=\varepsilon_0/8$ and $\Lambda=128(C_0+1)n/\varepsilon_0$, the score contributes at most $2\lambda\Lambda n^3=32(C_0+1)n^4$ to the log-weight oscillation. The log accuracy $\omega=\min\{\varepsilon_0/32,1/1000\}$ costs $O(L)$ bits of precision. This is the uniformity argument in the paper.

## External hypotheses

The list is fixed in [`SBMPartialStatement.lean`](Solutions/SBMPartialStatement.lean) and [`SBMPartialAudit.lean`](Solutions/SBMPartialAudit.lean).
See [`SBMPartialCited.lean`](Solutions/SBMPartialCited.lean) and [`CitedAlgorithms.lean`](Solutions/CitedAlgorithms.lean) for the source
statements and their Lean forms.

- GLS, Corollary 4.2.7, weak optimization from weak separation. Checked
  against the corrected second edition. The existing docstring records the
  translation from oracle-polynomial time to [`PolyBit`](Solutions/PolyBit.lean) and the dependence
  on answer lengths.
- Candès and Plan, Theorem 2.3, independent random-sign matrix RIP.
- Ferone, Nitsch and Trombetti, Theorem 1.1 at `p=2`, weighted Poincaré inequality.
- Pisier, Theorem 1.1 and equation (4.1), real Grothendieck inequality and its constant.

## Implementation index

Tags A13–A22 refer to steps in the Lean construction. A13 is the separation and optimization reduction, A14–A17 cover the grid, its mixing and the score tail, A18 gives the oracle, A19 the scalar releases, A20 the rounding, A21 the program and A22 the guarantee. See Appendix A.3 for the combined argument.

| Paper component | Lean dependency or obligation |
|---|---|
| Graph noise concentration and empirical edge density | Reuse [`KSSBMTools`](Solutions/KSSBMTools.lean) and [`KSSparseConcentration`](Solutions/KSSparseConcentration.lean) and obtain the all-label norm bound using Grothendieck's inequality. |
| Random sign sketch and latent score | Instantiate rank-four RIP and prove the required nuclear-norm stability and deterministic sketch geometry. |
| Score and decoder evaluation (A18) | Give the rational elliptope separation and objective maps, then apply GLS and prove exact feasibility repair. |
| Finite-grid sampler (A14–A16) | Use weighted Poincaré for the interpolated log-concave density, prove the finite spectral-gap and mixing estimates, and realize the scan on a tape. |
| Scalar initialization and composition (A19, A21) | Reuse the finite PMF samplers and [`SBMGatedComposition`](Solutions/SBMGatedComposition.lean) and discharge their accuracy and tape-cost bounds. |
| Spectral rounding (A20) | Prove the exact rational power-column choice and sign bound, with polynomial bit cost using `PolyMatrix`. |
| Finite recovery and the headline | Join the law-level privacy and utility proof with equality to one fair-tape function. Build its `RandAlg` and discharge the exact audited statement. |

## Checked component proofs

- [`SBMPartialParameters`](Solutions/SBMPartialParameters.lean) supplies the dyadic accuracy and privacy choices,
  the uniform input-length bound, and the two signal inequalities after
  changing to the working parameters.
- `rank_four_rip` in [`SBMPartialRIP.lean`](Solutions/SBMPartialRIP.lean) specializes Candès–Plan to the exact rank-four
  distortion and failure probability and gives one absolute sketch dimension
  multiplier.
- `uniformNoise` and `uniformNoise_simple` in [`SBMPartialNoise.lean`](Solutions/SBMPartialNoise.lean) prove the
  all-labeling concentration bound, using the cited real Grothendieck
  inequality and the library's Bernstein bound.
- `spectralRound_accuracy` in [`SBMSpectralPower.lean`](Solutions/SBMSpectralPower.lean) proves the error bound for the
  exact first maximal nonzero rational Rayleigh column in Corollary A20.
- [`SBMPartialGrid`](Solutions/SBMPartialGrid.lean) proves reference grid atom floors and sensitivity.
  `Mixing.totalVariation_walkLaw_le` in [`SBMPartialMixing.lean`](Solutions/SBMPartialMixing.lean) proves exact TV decay for
  the implemented walk's ideal finite kernel given its Dirichlet gap.

- `poly_spectralRound` in [`SBMRationalRoundingCost.lean`](Solutions/SBMRationalRoundingCost.lean) computes the A20
  function on the encoded rational inputs in deterministic polynomial bit time.
- [`SBMPartialEmpirical`](Solutions/SBMPartialEmpirical.lean) proves score sensitivity, the population optimum and
  correlation gap for every labeling, and the uniform empirical-to-population
  comparison needed by the gate.
- [`SBMPartialHat1D`](Solutions/SBMPartialHat1D.lean) and [`SBMPartialHatProduct`](Solutions/SBMPartialHatProduct.lean) prove the hat partition of
  unity, boundary masses, and exact product integrals used for the grid gap.
- [`SBMPartialLaplace`](Solutions/SBMPartialLaplace.lean) proves the scalar reference law's normalization, CDF,
  pure-privacy event comparison and exponential tail. [`SBMPartialMetropolis`](Solutions/SBMPartialMetropolis.lean)
  proves detailed balance and laziness of the finite ideal kernel.

- [`SBMPartialBranch`](Solutions/SBMPartialBranch.lean) proves the exact rational acceptance test, degree
  estimate and deterministic utility bounds in both branches. The accepted
  branch takes an explicit RIP reconciliation inequality for the decoder.
- The grid modules prove nearest-neighbor geometry and reversibility,
  product variance tensorization, the interpolant's almost-everywhere
  gradient bound and the Poincaré transfer, and the Dirichlet comparison.
- [`SBMPartialLaplaceEval`](Solutions/SBMPartialLaplaceEval.lean) gives certified rational CDF intervals at polynomial
  bit cost. [`SBMPartialScalarLaw`](Solutions/SBMPartialScalarLaw.lean) proves the law of clipping and rounding the
  reference Laplace release and its eventwise privacy and tail estimates.
- [`SBMPartialSchur`](Solutions/SBMPartialSchur.lean), [`SBMPartialSDPRepair`](Solutions/SBMPartialSDPRepair.lean) and [`SBMPartialPSDCut`](Solutions/SBMPartialPSDCut.lean) verify the
  normalized cone, exact feasibility repair from weak optimization, and
  separation of affine PSD pencils using symmetric elimination.

- [`SBMPartialHatVariance`](Solutions/SBMPartialHatVariance.lean), [`SBMPartialGridEnergy`](Solutions/SBMPartialGridEnergy.lean), [`SBMPartialHatEnergy`](Solutions/SBMPartialHatEnergy.lean),
  [`SBMPartialHatGap`](Solutions/SBMPartialHatGap.lean) and [`SBMPartialHatScore`](Solutions/SBMPartialHatScore.lean) prove the exact Dirichlet gap
  for the ideal finite-grid walk and check the mesh bound for the score.
- [`SBMPartialGridRows`](Solutions/SBMPartialGridRows.lean), [`SBMPartialSchedule`](Solutions/SBMPartialSchedule.lean) and [`SBMPartialGridSampler`](Solutions/SBMPartialGridSampler.lean)
  prove pure privacy for the actual finite transition kernel given certified
  lower endpoints and the public schedule. [`SBMPartialHatTail`](Solutions/SBMPartialHatTail.lean) proves the
  Gibbs score tail for any finite law with the required pointwise upper bound.
- [`SBMPartialScalarAtoms`](Solutions/SBMPartialScalarAtoms.lean) computes the ideal rounded atom masses and proves
  a uniform lower bound. [`SBMPartialScalarTape`](Solutions/SBMPartialScalarTape.lean) proves the pointwise
  comparison for the actual ticket sampler from certified intervals.
- [`SBMPartialPSDCutCost`](Solutions/SBMPartialPSDCutCost.lean), [`SBMPartialSDPChart`](Solutions/SBMPartialSDPChart.lean) and [`SBMPartialSDPSeparation`](Solutions/SBMPartialSDPSeparation.lean)
  give the rational PSD cut cost, the elliptope coordinates, and the exact
  lifted-body separation guarantee for A18.
- [`SBMPartialDecodeTransfer`](Solutions/SBMPartialDecodeTransfer.lean) proves the paper's decoder deficit inequality
  using the rank-four RIP premise. The proof uses the positive
  block-matrix tangent decomposition and gets `2*Def X+3/n` before taking
  the paper's upper bound `3*Def X+6/n`.

- [`SBMPartialSDPGeometry`](Solutions/SBMPartialSDPGeometry.lean), [`SBMPartialSDPSeparationCost`](Solutions/SBMPartialSDPSeparationCost.lean) and
  [`SBMPartialSDPGLS`](Solutions/SBMPartialSDPGLS.lean) verify the radii, compile the exact separation oracle
  and instantiate GLS uniformly for the lifted family.
  [`SBMPartialSDPObjective`](Solutions/SBMPartialSDPObjective.lean) proves feasible repaired score intervals and
  the decoder's residual guarantee as quantitative optimization statements.
- [`SBMPartialGridEnvelope`](Solutions/SBMPartialGridEnvelope.lean) and [`SBMPartialGridLaw`](Solutions/SBMPartialGridLaw.lean) give the privacy budget
  and the score tail for the same finite dyadic grid law.
  [`SBMPartialPenalized`](Solutions/SBMPartialPenalized.lean) proves the score's concavity, Lipschitz bound, and
  edge sensitivity on all graphs and sign maps.
- [`SBMPartialScalarRelease`](Solutions/SBMPartialScalarRelease.lean), [`SBMPartialScalarLower`](Solutions/SBMPartialScalarLower.lean) and
  [`SBMPartialScalarSchedule`](Solutions/SBMPartialScalarSchedule.lean) prove the privacy and accuracy of each scalar
  law with the public precision and certified CDF intervals.
  [`SBMPartialTicketCost`](Solutions/SBMPartialTicketCost.lean) and [`SBMPartialTableCost`](Solutions/SBMPartialTableCost.lean) compile the actual exact
  integer ticket table, including its final residual slot.
- `SBMPartialUtility.a22_utility` proves the joint `1-7*exp(-n)` bound for
  the A21 law given the scalar, RIP, sketch and decoder guarantees, for
  every planted labeling. Pure privacy is tracked separately on all graphs.

- The `SBMPartialSDP*Cost` modules compile the exact semidefinite pencils,
  empirical coefficients, tolerance schedule, feasible repair and matrix
  reconstruction. [`SBMPartialSDPRawQueries`](Solutions/SBMPartialSDPRawQueries.lean) compiles the three A18 inputs
  directly from graph, sign and rational point encodings. [`SBMPartialOracleAdapter`](Solutions/SBMPartialOracleAdapter.lean)
  obtains the certified value intervals and decoder from the fixed GLS hypothesis.
- [`SBMPartialInitialization`](Solutions/SBMPartialInitialization.lean) and [`SBMPartialScalarCost`](Solutions/SBMPartialScalarCost.lean) identify each clipped
  scalar release with its exact ticket computation. [`SBMPartialGridRowTape`](Solutions/SBMPartialGridRowTape.lean) and
  [`SBMPartialGridProgramCost`](Solutions/SBMPartialGridProgramCost.lean) identify each encoded walk with the finite law.
  The mesh starts at the deterministic all-zero index vertex. Each nontrivial
  direction uses separately certified score and exponential intervals.
- [`SBMPartialProgram`](Solutions/SBMPartialProgram.lean), [`SBMPartialTapeCost`](Solutions/SBMPartialTapeCost.lean) and [`SBMPartialRandAlg`](Solutions/SBMPartialRandAlg.lean) compile
  Algorithm A21 as a single tape program with a polynomial fair-bit budget.
  The gate, both scalar releases, the sign map, the sketch and spectral rounding
  agree with the law at every valid input and tape.
- [`SBMPartialRecoveryLaw`](Solutions/SBMPartialRecoveryLaw.lean) proves all-event pure edge privacy and the headline
  recovery probability. [`SBMPartialFinal`](Solutions/SBMPartialFinal.lean) assembles the four hypotheses into the final statement.
