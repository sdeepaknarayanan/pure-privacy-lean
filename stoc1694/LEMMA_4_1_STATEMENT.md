# Lemma 4.1 statement

See Section 4 and Appendix A.2. The [statement](Solutions/Lemma41Statement.lean) and [proof](Solutions/Lemma41.lean) cover both forms of the lemma.

## Inputs and mechanism

- The constants `c₀` and `c₁` are existential positive reals. They are fixed before the dimension, parameters, dataset space, adjacency and input family. The parameters satisfy `0 < ε₀`, `0 < α ≤ 1` and `0 < β ≤ 1/2`.
- `n` is a positive natural number, as required by the Gaussian covariance `σ²/n` and the ratios in the TeX bound. The space `Vec n` is Euclidean `ℝⁿ`. The type `UnitBallLaw n` represents probability laws giving the closed unit ball full measure, via the almost-everywhere condition `‖v‖ ≤ 1`.
- The dataset type and its adjacency are arbitrary. `Adjacent adj` treats related datasets as an unordered pair by accepting either orientation of `adj`. `PureDP` therefore bounds the likelihood of any measurable event in both directions, as in the paper.
- The common map `amp` fixes `θ = α/2` and `σ = (16/√θ) max(1,n/log(1/β))` for the whole input family. It uses the existing probability-normalized powered Gaussian convolution `KSUtility.flattenedSmoothedLaw` and pushes forward by `y ↦ ‖y‖⁻¹ • y`. The Gaussian density constant cancels when normalizing the powered density. At the origin, Lean's total division gives zero, a value on a null event of this absolutely continuous law.

## Privacy and utility

- An `ε₀`-pure-DP input family yields an `α ε₀`-pure-DP output family.
- For every dataset and unit vector `v₀`, and each `a ∈ (0,1]`, utility assumes probability at least `1 − β` for `|⟪v,v₀⟫| ≥ a` under the original law. Under the transformed law the threshold is `c₀ a α min(log(1/β)/n,1)` and the success probability is at least `1 − exp(−n) − 4 exp(−c₁ a² α² n min(1,log(1/β)²/n²))`.
- Since $n>0$, the factor $n\min\{1,(\log(1/\beta)/n)^2\}$ is $\min\{n,\log^2(1/\beta)/n\}$.

## Zero-mass components in the proof

Lemma 4.2 uses restricted measures and normalizes only when the mass is positive. A sign component or the bad event may therefore have probability zero.

## Exponential consequence

`ExponentialUtility` fixes `a,b,α` before quantifying a positive threshold, a positive exponential rate, and a lower dimension cutoff. All three witnesses can depend only on those parameters. For every dimension above the cutoff and every family and direction satisfying the paper's hypotheses with `β = exp(−b n)`, the transformed law attains that threshold with probability at least `1 − exp(−rate n)`. The cutoff allows the paper's range `β ≤ 1/2` and expresses the asymptotic guarantee.

## Audit

`Solutions/Lemma41Statement.lean` defines the common map and both propositions. `Solutions/Lemma41Audit.lean` checks the expanded binder types of the two intended theorems and prints their dependencies. The target theorems take no external results as assumptions.

## Proof

`Solutions/Lemma41.lean` proves `PurePrivacy1694.lemma4_1` with
`c₀ = 1/256` and `c₁ = 1/8192`. It uses pure privacy to bound
the smoothed densities in both directions, normalizes the powered densities
and takes the direction by measurable post-processing. The utility proof
substitutes the paper's parameters into `KSUtility.lemma4_2_normalized`.
`PurePrivacy1694.lemma4_1_exponential` supplies explicit positive threshold
and exponential rate witnesses and a dimension cutoff.
