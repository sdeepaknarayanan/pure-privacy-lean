# Bounded log-integral estimates for weak recovery

Step A28 of the [proof of Theorem 1.1](THEOREM_8_1_MAP.md) in Appendix A.4.

## Volume instance

Fix the public bundle and a graph, sketch, and grid point in the accuracy clause of
`A37Inputs.A28Spec`. Use the exact `KSField.componentOf` center, score, and oriented chart.
Write $m$ for the sketch dimension, $\widehat B=B(\bar z,r/2)$, and
$g_y(z)=C-n\beta F_G(z)+n\lVert y-u_G(z)\rVert^2/(2\sigma^2)$. Choose the rational offset $C$
and upper bound $W$ so that $0\le g_y\le W$ on $\widehat B$. Choose an even
$j\ge\max(2,2W,16W^2/\zeta)$.
`componentOf_valid` and `gY_convexOn` establish convexity on the ball.
Use the lift $K=\{(z,v):z\in\widehat B,\ \lVert v\rVert+g_y(z)/j\le1\}$ from
`KSLogIntegral.liftFin`. Translate by $p_0=(\bar z,0)$ and divide by
$s=\min(r/2,1/2)$. The resulting instance has dimension $m+j$ in unary and rational
outer radius $(r/2+1)/s$. The compactness and ball inclusions required by
`Cited.LVVolume` are supplied by `liftFin_isCompact`, `normBody_isCompact`,
and `normBody_liftFin_balls`. The instance name can carry the graph, sketch, and grid key
in their canonical encodings.

The universal quantifier over `A37Public` requires a public polynomial magnitude bound
for the actual certificate. Its fields do not imply a row bound of `pub.K` or
`1 ≤ pub.k`. For positive powers use `certQ_bounds`. At power zero the Bethe–Hessian
entries have fixed rational denominator dividing $\operatorname{den}(t)^2$, so a
positive scalar denominator in the rank-one correction has a fixed lower bound.
These estimates supply a polynomial choice of $C,W,j$.

## Membership oracle

Map a rational query $(x,\delta)$ to $(p_0+sx,s\delta)$. Test the $z$ block against
$\widehat B$ by the exact rational squared-distance comparison. Inside that ball,
compute $\widehat h$ within $s\delta/2$ of $\lVert v\rVert+g_y(z)/j$ using the A27
score and chart approximations and rational square-root bounds. Accept when
$\widehat h\le 1+s\delta/2$. `memTest_valid` and `wmem_normBody` give the literal
`WMEMValid` result for every positive tolerance. Correctness is required at the
certified, RIP instances, while the bit map has a total implementation on all inputs.

## Output and tape

Request relative error $1/\lceil32/\zeta\rceil$ and failure $1/32$ from the cited
algorithm. Decode each answer as a rational with a fixed fallback on malformed
words. Multiply by $s^{m+j}$ to undo the volume normalization, apply
`paperLogEstimate` with the Gaussian normalizer, then clamp to a public rational
interval containing $\log(C_\sigma J^+_{G,T}(y))$. The relative-volume and log
identities fit `paperLogEstimate_hL` and `logIntegral_median_J` directly.
Use $2\lceil\log_2(1/\vartheta_n)\rceil+1$ independent repeats. For each repeat,
allocate a common polynomial block length at size $n$ and pass its actual-length
prefix to the cited algorithm. `mem_keyBoxAt` bounds the keys that require accuracy,
and `uniform_map_takeBlock` gives the exact uniform prefix law. A bounded default
outside the key cube and clamping inside it give the bound for every tape.

The result fits `A28Outputs.Computable` and `A37Inputs.A28Spec` as written.
[KSContractA28](Solutions/KSContractA28.lean) assembles the polynomial bounds, oracle estimates and tape implementation.
