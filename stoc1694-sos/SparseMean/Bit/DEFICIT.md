# The deficit for the sos-lean solver (design note, mathematics only)

Status: the route is decided, and the independent check came back "go with fixes" (2026-12-02);
the fixes are applied below. The route was decided Deepak chose the proved sos-lean solver on 2026-12-02. This note
fixes the modified deficit and is to be checked independently before any deficit code is written.
It replaces `def:sparse-cert` (`sections/sparse_mean/numerical_implementation.tex` lines 229–239)
by a deficit that `SoS.Solver.exists_solver_quadratic` computes. §0 is the definition in a form that
could go into the paper. Tex line numbers refer to the 468-line `numerical_implementation.tex` of
2026-12-02.

**Why not HKMN23 Appendix C.** [HKMN23, Assumption C.1] covers families $\{Q_T\}$ of constraints
on a linear functional $\mathcal L$ only:
* regular constraints, $\mathcal L q \ge -\tau T$;
* PSD constraints, $\mathcal L(qh^2) \ge -\tau T$ for $\lVert h\rVert = 1$;
* matrix PSD constraints, $\mathcal L q \succeq -\tau T\,I$;
* exactly one $T$-constraint, a PSD constraint with $q_T - q_{T'} = (T - T')/(2T_{\max})$;
* plus the norm bound $\lVert\mathcal R(\mathcal L)\rVert \le R + \tau T$ (Definition C.2).

Theorem C.6 computes $\inf\{T : \exists\mathcal L \models_\tau Q_T\}$ by binary search over the
ellipsoid search of Lemma C.3, with Lemmas C.4 and C.5. In HKMN's own use (Definition 5.5) the
candidate $\tilde\mu$ is the scored parameter itself; it enters $Q_T$ only as coefficients
(condition 3 is a regular constraint).

In `def:sparse-cert` the scored parameter is $\theta \in \mathbb R^m$, and $\tilde\mu \in \mathbb R^d$ is
an extra search variable. Its conditions ($\lVert\tilde\mu - \mathcal L\mu\rVert_{2,k} \le \psi + \nu T$,
the norm and $\ell_1$ bounds, and proximity to $\theta$) are not constraints on $\mathcal L$. So
`def:sparse-cert` as written is not an instance of Assumption C.1, and Theorem C.6 does not apply
to it. It could be made one:
* turn $\tilde\mu$ into indeterminates of $\mathcal L$, with the $\ell_1$ and top-$k$ bounds as
  regular constraints through auxiliary indeterminates;
* turn the Euclidean bounds and proximity into $(d+1)\times(d+1)$ Schur-complement matrix PSD
  constraints;
* normalize the cardinality constraint to $(\sum_i w_i - n + T)/(2n)$, slack $2\nu Tn$ instead of
  $5\nu Tn$;
* write each equality as two PSD constraints.

Theorem C.6 would then still be a cited result. With the solver, no Appendix C result is cited.

Notation: for a real polynomial $p$, $\lVert p\rVert$ is the Euclidean norm of its coefficient
vector (sos-lean `coeffNorm`), and $\lVert p\rVert_1$ is the sum of the absolute values of the
coefficients (`coeffNorm1`); $\lVert p\rVert \le \lVert p\rVert_1$.

## 0. The modified deficit, in paper form

The text below is written so that it could replace `def:sparse-cert` and the paragraph before it.
To avoid clashes with the paper, it writes:
* $\varsigma(T)$ for the constraint slack, since $\eta$ is the corruption fraction;
* $\kappa$ for the rate, since $c$ is the paper's constant;
* $g^{\rm card}_T$ for the cardinality polynomial;
* $\Lambda$ for the ball constant, since $B$ is the score bound;
* $\varphi$ and $\chi$ for multipliers, since $r$ is the proximity radius.

> **Program.** Let $\mathcal P^L_T$ be the system in the indeterminates $w, Y, \iota$ of
> $\mathcal P_{\mathcal X,T}$, together with $\tilde\mu, s, y, t \in \mathbb R^d$ and
> $\lambda \in \mathbb R$. It has the equations of $\mathcal P_{\mathcal X,T}$, with the rational
> bound $\bar s \ge 1 + \eta\log(1/\eta)$ in place of $1 + \eta\log(1/\eta)$ in the encoding
> $\mathcal V_Y$. Its inequalities are
> $$\Lambda - \textstyle\sum_v v^2 \ge 0,\quad g^{\rm card}_T := \textstyle\sum_i w_i - n + T \ge 0,\quad w_i \ge 0,\quad 1 - w_i \ge 0,$$
> $$s_j \pm \tilde\mu_j \ge 0,\quad L - \textstyle\sum_j s_j \ge 0,\quad R^2 - \lVert\tilde\mu\rVert_2^2 \ge 0,\quad 4R^2 - \lVert\mathscr A\tilde\mu\rVert_2^2 \ge 0,$$
> $$y_j - (\tilde\mu_j - \mu_j)^2 \ge 0,\quad t_j \ge 0,\quad t_j - y_j + \lambda \ge 0,\quad \bar\psi^2 - k\lambda - \textstyle\sum_j t_j \ge 0 .$$
> Here $\sum_v$ runs over all indeterminates and $\mu_j = \frac1n\sum_i Y_{ij}$.
>
> **Approximate satisfaction.** A degree-$8$ pseudoexpectation $\tilde{\mathbb E}$ satisfies a
> system up to $a \ge 0$ if two conditions hold:
> * for every set $S$ of its inequalities and every sum of squares $\varphi$ with
>   $\deg\varphi + \sum_{p\in S}\deg p \le 8$:
>   $\tilde{\mathbb E}[\varphi\prod_{p\in S}p] \ge -a\lVert\varphi\rVert_2\prod_{p\in S}\lVert p\rVert_2$;
> * for every equation $h = 0$ and every $\chi$ with $\deg\chi + \deg h \le 8$:
>   $\lvert\tilde{\mathbb E}[\chi h]\rvert \le a\lVert\chi\rVert_2\lVert h\rVert_2$.
>
> Norms of polynomials are Euclidean norms of coefficient vectors.
>
> **Definition (deficit).** Fix an integer $\kappa \ge 128$, $\nu_c, \nu_\rho \in (0,1]$, and let
> $\varsigma(T) = \nu_c\,2^{\lfloor\kappa T\rfloor}(1 + \{\kappa T\})$. A point $\theta \in \mathbb R^m$
> is *$T$-certifiable* for $\mathcal X$ if some pseudoexpectation $\tilde{\mathbb E}$ satisfies
> $\mathcal P^L_T$ up to $\varsigma(T)$ and has
> $\lVert\theta - \mathscr A\,\tilde{\mathbb E}[\tilde\mu]\rVert_2 \le r + \nu_\rho T$. The
> *deficit* $\sigma_{\mathcal X,L}(\theta)$ is the infimum of the $T \in [0,n]$ at which $\theta$ is
> $T$-certifiable, and $n$ if there is none. The *profile* $f_{\mathcal X}(L)$ is the same infimum
> without the proximity condition.
>
> **Lemma (properties of the deficit).** For data sets of $n \ge 64$ points:
> * $\sigma_{\mathcal X,L}$ takes values in $[0,n]$, has sensitivity $1$ and is quasi-convex;
> * $\sigma_{\mathcal X,L}(\theta') \le \sigma_{\mathcal X,L}(\theta) + \lVert\theta'-\theta\rVert_2/\nu_\rho$;
> * certifiability is monotone in $T$;
> * $f_{\mathcal X}(L') \le f_{\mathcal X}(L) + 1/\kappa$ for $L' \ge L$.
>
> The implementation checks $n \ge 64$ on the public input and uses the constant score $0$
> otherwise (§1.0). Proofs: §3 below, where $\varsigma$, $\kappa$, $g^{\rm card}_T$, $\Lambda$ are
> written $\eta(T)$, $c$, $c_T$, $B$.

### 0.1 Totality (`HKMNPure.Hyp` holds for every public input and every list of records)

`HKMNPure.Hyp` quantifies sensitivity, the evaluator and the low-scoring ball over every public
input $p$ and every list $Y$, of any length and with records of any length. The frozen privacy
clause is for every $n$. The score handed to `HKMNPure` is therefore total:

* **Public input.** $p$ carries $n$, together with the parameters $(k, d, R, \varepsilon, \alpha, \beta)$,
  $\ell_0$, the selected radius $L$, the sketch $A$ and the derived rationals ($\eta$, $\bar\psi$,
  $\bar s$, $r$, $\nu$'s, $\Lambda$, $\kappa$, $\bar R_{\rm alg}$).
* **Parameter tests.** $p$ is *valid* if the tests of the statement header pass, together with
  $n \ge 64$, $1 \le k \le d$, $R \ge 2$, $0 < r < 1$, and a sampler privacy parameter
  $\varepsilon/C \in (0, 1/2)$. These are exactly the bounds `Hyp.params` needs: $r < 1$ and $\varepsilon < 1/2$.
  On invalid $p$ the score is the constant $0$, and `Hyp` holds trivially:
  * sensitivity $0$;
  * constant, hence quasi-convex;
  * computed exactly;
  * the low-scoring ball is $B(0, r_0)$ for a fixed $r_0 < 1 < \rho_0$.

  The parameter functions return fixed values in range there.
* **Shape.** For valid $p$, a list $Y$ whose length is not $n$ gets the constant score $0$. Under
  `ReplaceOne`, neighbors have the same length, so they fall in the same case. Each record is
  normalized separately before the program is built:
  * truncated or padded with zeros to length $d$;
  * replaced by $0$ if a coordinate exceeds $\bar R_{\rm alg} + 1$ (the $\ell_\infty$ zeroing).

  Normalization maps `ReplaceOne`-neighbors to neighbors or to equal lists, so Lemma S applies.

Where the bounds on $n$ are used:
* $n \ge 2$: `Problem.Valid.nodup`. At $n = 1$, $T = 1$ the cardinality polynomial is $w_1$,
  which equals the Boolean bound $w_1 \ge 0$.
* $n \ge 4$: Lemma M ($2/\sqrt n \le 1$).
* $n \ge 6$: Lemma S ($1 + (1+\sqrt2)/\sqrt n \le 2$).
* $n \ge 64$: the sample-size condition, and §4.1(b) with margin.

## 1. The modified deficit

### 1.1 Data and parameters

* Records $X = (X_1,\dots,X_n)$, $X_i \in \mathbb{Q}^d$, with $\lVert X_i\rVert_\infty \le R_\infty$.
  The algorithm enforces this before anything else, by replacing every record with a coordinate
  above $R_\infty := \bar R_{\rm alg} + 1$ by $0$. Here $\bar R_{\rm alg}$ is the algorithm's own
  rational upper bound for $R + 2\sqrt d + \sqrt{2\log(8n/\beta)} + 1$. The test is per record, so
  neighbors stay neighbors and the records of uncorrupted samples are untouched on the event of
  `SparseMean.Bit.sampleLaw_coord_bound`.
* $n \ge 64$ (from the sample-size condition), $1 \le k \le d$, the rational $\eta$ of the
  computational model, the rational $\bar\psi \ge \psi(\eta)$ and $\bar s \ge 1 + \eta\log(1/\eta)$
  (lines 31–35), the sketch $A \in \mathbb{Q}^{m\times d}$, $R \ge 2$, the radius $L \ge 0$ (rational),
  and the proximity radius $r \in (0, 1)$. The bounds on $n$ are discussed in §0.1.
* Slacks: an integer $c \ge 128$, rationals $\nu_c, \nu_\rho \in (0,1]$, and the ball radius
  $B \ge 1$ (rational). They are chosen in §5.5. The bound $c \ge 128$ comes from the tolerance
  of Lemma L in the radius selection (§5.6); claim (b) of §4.1 needs only $c \ge 4$, and
  sensitivity and (F4) need only $c \ge 2$.

### 1.2 Indeterminates and the system $\mathrm{Sys}^L_T(X)$

Indeterminates $V$:
* $w_i$ ($i \le n$);
* $Y_{ia}$;
* the auxiliary indeterminates $\iota$ of the DKKPP22 encoding (M2, `dkEqs`);
* the candidate $\tilde\mu_j$;
* the $\ell_1$ variables $s_j$;
* the top-$k$ variables $y_j$, $\lambda$, $t_j$ ($j \le d$).

Write $N = |V|$ and $\mu_j(Y) = \frac1n\sum_i Y_{ij}$.

Inequalities (polynomials $p$ with the constraint $p \ge 0$), for $T \in [0, n]$:

| name | polynomial | degree |
| --- | --- | --- |
| ball $b$ | $B - \sum_{v \in V} v^2$ | 2 |
| cardinality $c_T$ | $\sum_i w_i - n + T$ | 1 |
| Boolean bounds | $w_i$, $\ 1 - w_i$ | 1 |
| $\ell_1$ | $s_j - \tilde\mu_j$, $\ s_j + \tilde\mu_j$, $\ g_L := L - \sum_j s_j$ | 1 |
| norms | $R^2 - \sum_j \tilde\mu_j^2$, $\ 4R^2 - \lVert A\tilde\mu\rVert_2^2$ | 2 |
| top-$k$ | $y_j - (\tilde\mu_j - \mu_j(Y))^2$, $\ t_j$, $\ t_j - y_j + \lambda$, $\ \bar\psi^2 - k\lambda - \sum_j t_j$ | $\le 2$ |

Equalities ($h = 0$):
* $w_i^2 - w_i$;
* $w_i(Y_{ia} - X_{ia})$;
* the DKKPP22 equalities (M2 `dkEqs`), in $Y$ and $\iota$, of degree $\le 2$, built with $\bar s$
  in place of $1 + \eta\log(1/\eta)$. In Lean `dkEqs` is a `Set.range` over all monomials $m$; it
  contains the zero polynomial, and its nonzero members are the coefficients at $m \in$ `monSet`
  (`dkEqs_mem_monSet`). The solver gets the finite list of these coefficients over `monSet`, with
  zeros removed. A zero equation is satisfied by every functional, so the two systems are satisfied
  by the same $\tilde E$, up to the same $a$. Equalities are not subject to `nodup`.

Degree $\ell = 8$.

The top-$k$ block encodes $\lVert\cdot\rVert_{2,k}$. For $u \in \mathbb{R}^d$ and $\tau \ge 0$, the
sum of the $k$ largest $u_j^2$ is at most $\tau$ iff there are $\lambda, t$ with $t_j \ge 0$,
$t_j \ge u_j^2 - \lambda$ and $k\lambda + \sum_j t_j \le \tau$. For "if": for $|S| = k$,
$\sum_{j \in S} u_j^2 \le \sum_{j\in S}(t_j + \lambda) \le \tau$. For "only if": take $\lambda$ =
the $k$-th largest $u_j^2$ and $t_j = (u_j^2 - \lambda)_+$.

### 1.3 Approximate satisfaction (the solver's notion, sos-lean `ApproxSatisfies`)

For $a \ge 0$, a degree-$\ell$ pseudoexpectation $\tilde E$ (exact: $\tilde E 1 = 1$,
$\tilde E[q^2] \ge 0$ for $\deg q \le \ell/2$) satisfies a system up to $a$, written
$\tilde E \models_a \mathrm{Sys}$, if:

* (ineq) for every finite set $S$ of inequality polynomials and every sum of squares $q$ with
  $\deg q + \sum_{p\in S}\deg p \le \ell$:
  $\tilde E[q\prod_{p\in S}p] \ge -a\lVert q\rVert\prod_{p\in S}\lVert p\rVert$;
* (eq) for every equality $h$ and every $r$ with $\deg r + \deg h \le \ell$:
  $\lvert\tilde E[rh]\rvert \le a\lVert r\rVert\lVert h\rVert$.

This is the notion of `SoS.Solver.Correct`. The output is an exact pseudoexpectation; only the
constraints are approximate.

### 1.4 Slack schedules, deficit, profile

$$F(T) := 2^{\lfloor cT\rfloor}\,(1 + \{cT\}), \qquad \eta(T) := \nu_c F(T), \qquad \rho(T) := \nu_\rho T .$$

$F$ is the piecewise-linear interpolation of $2^{cT}$; it is rational at rational $T$.

* **Feasibility.** $\mathrm{Feas}^L_X(\theta, T)$ :⟺ there is $\tilde E \models_{\eta(T)} \mathrm{Sys}^L_T(X)$
  with $\lVert A\tilde E[\tilde\mu] - \theta\rVert_2 \le r + \rho(T)$. Here
  $\tilde E[\tilde\mu] = (\tilde E[\tilde\mu_j])_j$.
* **Deficit.** $\sigma^L_X(\theta) := \inf\{T \in [0,n] : \mathrm{Feas}^L_X(\theta,T)\}$, and $n$ if
  the set is empty.
* **Profile.** $f_X(L) := \inf\{T \in [0, n] : \exists \tilde E \models_{\eta(T)} \mathrm{Sys}^L_T(X)\}$,
  and $n$ if empty. This is the deficit without proximity.

### 1.5 Facts about $F$

* (F1) $F(0) = 1$; $F$ is continuous and strictly increasing.
* (F2) $F(T + 1/c) = 2F(T)$, hence $F(T+1) = 2^c F(T)$.
* (F3) $F(T + \delta) \ge F(T)(1 + c\delta/2)$ for $0 \le \delta \le 1/c$.
* (F4) $F(T + \delta) \ge (1 + \delta)F(T)$ for all $\delta \ge 0$.
* (F5) $F(T) \le 2^{cT+1}$.

*Proof.* (F1), (F2) and (F5) are direct.

(F3): write $cT = m + \varphi$ and $u = c\delta \in [0,1]$. If $\varphi + u < 1$, the ratio is
$(1 + \varphi + u)/(1 + \varphi) \ge 1 + u/2$. Otherwise
$F(T+\delta) = 2^{m+1}(\varphi + u)$, and
$2(\varphi + u) - (1+\varphi)(1 + u/2) = \varphi + \tfrac32 u - 1 - \tfrac12\varphi u$. This
vanishes to $\tfrac12(1-\varphi)^2 \ge 0$ at $\varphi + u = 1$, and it is increasing in both
$\varphi$ and $u$ on $[0,1]^2$.

(F4): for $\delta \le 1/c$ use (F3) and $c/2 \ge 1$. For $c\delta \ge 1$ use (F2) and (F1):
$F(T+\delta) \ge 2^{\lfloor c\delta\rfloor}F(T) \ge (1 + \lfloor c\delta\rfloor)F(T) \ge (1 + c\delta/2)F(T)$. ∎

### 1.6 Norm facts

* (N1) Substituting $w_j \mapsto 0$ deletes monomials, so it does not increase $\lVert\cdot\rVert$.
* (N2) If $q$ does not contain $w_j$, then $\lVert w_j^2 q\rVert = \lVert q\rVert$.
* (N3) $\lVert c_T\rVert^2 = n + (n-T)^2$, so $\sqrt n \le \lVert c_T\rVert \le \lVert c_{T+\delta}\rVert + \delta$.
* (N4) $\lVert g_L\rVert^2 = d + L^2$, so $\lVert g_L\rVert + \Delta \le \sqrt2\,\lVert g_{L+\Delta}\rVert$, since
  $(a + \Delta)^2 \le 2(a^2 + \Delta^2) \le 2(d + (L+\Delta)^2)$.
* (N5) $\lVert b\rVert \ge \sqrt N \ge 1$, and $\lVert 1 - w_j\rVert = \sqrt2$.

## 2. Why a slack linear in $T$ fails, and why the doubling schedule works

**The calculation.** Sensitivity (§3.2) maps a witness $\tilde E$ for $X$ at threshold $T$ to
$\tilde E' = \tilde E \circ (w_j \mapsto 0)$ for the neighbor $X'$ at $T+1$. For a product that
contains the cardinality constraint of $X'$:
$$c'_{T+1}\big|_{w_j=0} = c_T + (1 - w_j) .$$
So the term costs $a\lVert q\rVert\Pi\,(\lVert c_T\rVert + \lVert 1-w_j\rVert)$. The new system allows
$a'\lVert q\rVert\Pi\lVert c'_{T+1}\rVert$, so the argument needs
$$\frac{a'}{a} \ \ge\ \frac{\lVert c_T\rVert + \sqrt 2}{\lVert c'_{T+1}\rVert} = \frac{\sqrt{n + (n-T)^2} + \sqrt2}{\sqrt{n + (n-T-1)^2}} .$$
With the HKMN schedule $a = \nu T$, $a' = \nu(T+1)$, at $T = n-1$ this reads
$(n-1)(\sqrt{n+1} + \sqrt 2) \le n\sqrt n$. The left side minus the right side is
$\sqrt2\,n - O(\sqrt n) > 0$; numerically it fails at $n = 10, 100, 10^4$. HKMN avoid this because
their slack is absolute, $-\nu T$ for $\lVert h\rVert = 1$, with the separate slack $5\nu Tn$ for the
cardinality constraint (line 227). The solver's slack is relative to $\prod\lVert p\rVert$, so the
argument above is the one available. (This shows the direct argument fails; it does not prove that
no linear schedule works. The checker found that the direct bound fails for every $T > n/(2+\sqrt2)$, and that
padding the cardinality constraint, $c_T + Mz$ with an equation $z = 0$ and $M, B \ge 8n$, passes the
one-step inequality numerically with $a(T) = \nu(1+T)$. We keep the doubling schedule, which is
sufficient.)

**The fix.** With $\eta(T) = \nu_c F(T)$ the ratio available over one unit of $T$ is
$F(T+1)/F(T) = 2^c \ge 4$. The needed ratio is at most $\big(1 + (1+\sqrt2)/\sqrt n\big)\cdot 2 \le 4$
(§3.2; the factor 2 comes from the ball). Over $\delta$ units the ratio is $1 + \delta$ (F4), which
covers monotonicity, $1 + 2\delta/\sqrt n$ (§3.1).

**Cost.** $\eta(T) \le \nu_c 2^{cn+1}$. The utility analysis needs $\eta(T) \le \nu_0$ at all
$T \le n$ for a polynomially small $\nu_0$ (§5.5), so $\nu_c := \nu_0 2^{-cn-1}$. This has
$O(cn + \log(1/\nu_0))$ bits, and the solver's time is polynomial in the bit length of its
accuracies. With $c = 128$ this is $O(n + \log(nd R/\varepsilon))$ bits.

## 3. The properties the sampler needs

Throughout, $X, X'$ are data sets of $n \ge 64$ records, $L$ and $\theta$ are fixed unless
varied, and $T \le n$.

### 3.1 Monotonicity in $T$

**Lemma M.** If $\tilde E \models_a \mathrm{Sys}^L_T$ and $T + \delta \le n$, then
$\tilde E \models_{a(1+2\delta/\sqrt n)} \mathrm{Sys}^L_{T+\delta}$. Hence $\mathrm{Feas}(\theta, T)$
implies $\mathrm{Feas}(\theta, T')$ for all $T' \in [T, n]$, and the feasible set is $[\sigma, n]$
or $(\sigma, n]$.

*Proof.* Only $c_T$ depends on $T$, and $c_{T+\delta} = c_T + \delta$. Let $S$ contain
$c_{T+\delta}$ and let $S_0 = S \setminus \{c_{T+\delta}\}$. Then
$\tilde E[q\,c_{T+\delta}\prod_{S_0}] = \tilde E[q\,c_T\prod_{S_0}] + \delta\,\tilde E[q\prod_{S_0}]$.

* The first term is $\ge -a\lVert q\rVert\lVert c_T\rVert\Pi_0$.
* The second term is $\ge 0$ if $S_0 = \emptyset$, because $q$ is a sum of squares of degree
  $\le \ell$. Otherwise it is $\ge -a\lVert q\rVert\Pi_0$, since $\deg q + \sum_{S_0}\deg p \le \ell$.

So the sum is $\ge -a\lVert q\rVert\Pi_0(\lVert c_T\rVert + \delta) \ge -a(1 + 2\delta/\sqrt n)\lVert q\rVert\Pi_0\lVert c_{T+\delta}\rVert$
by (N3). Products without $c$, and the equalities, are unchanged.

For feasibility: $\eta(T+\delta) \ge (1+\delta)\eta(T) \ge (1+2\delta/\sqrt n)\eta(T)$ by (F4) and
$n \ge 4$. Moreover $\rho(T') \ge \rho(T)$. ∎

### 3.2 Sensitivity $1$

**Lemma S.** Let $X, X'$ differ only in record $j$. If $\mathrm{Feas}^L_X(\theta,T)$ and
$T + 1 \le n$, then $\mathrm{Feas}^L_{X'}(\theta, T+1)$. Hence
$\lvert\sigma^L_X(\theta) - \sigma^L_{X'}(\theta)\rvert \le 1$, and likewise
$\lvert f_X(L) - f_{X'}(L)\rvert \le 1$.

*Proof.* Let $\tilde E' := \tilde E\circ\phi$, where $\phi$ substitutes $w_j \mapsto 0$; it is a ring
map that does not raise degrees. Then $\tilde E'$ is a degree-$\ell$ pseudoexpectation, since
$\tilde E'[q^2] = \tilde E[\phi(q)^2] \ge 0$. Moreover $\tilde E'[\tilde\mu] = \tilde E[\tilde\mu]$,
so proximity holds with $\rho(T) \le \rho(T+1)$. Write $a = \eta(T)$ and $a' = \eta(T+1) = 2^c a$.

*Equalities of $\mathrm{Sys}(X')$.* $w_j^2 - w_j$ and $w_j(Y_{ja} - X'_{ja})$ map to $0$. Every other
equality $h$ is fixed by $\phi$ and belongs to $\mathrm{Sys}(X)$; the DK equalities do not depend on
the data. So $\lvert\tilde E'[rh]\rvert = \lvert\tilde E[\phi(r)h]\rvert \le a\lVert r\rVert\lVert h\rVert$ by (N1).

*Inequalities.* Under $\phi$:
* $w_j \mapsto 0$, and a product containing it vanishes;
* $1 - w_j \mapsto 1$, which is dropped from the product, with $\lVert 1\rVert = 1 < \sqrt 2$;
* $b \mapsto b + w_j^2$;
* $c'_{T+1} \mapsto c_T + (1 - w_j)$;
* every other inequality is fixed and lies in $\mathrm{Sys}(X)$.

Expand $\tilde E'[q\prod_S p] = \tilde E[\phi(q)\prod_S\phi(p)]$. In the worst case $S$ contains
both $c'_{T+1}$ and $b$. With $S_0$ the remaining members, mapped by $\phi$ to inequalities of
$\mathrm{Sys}_T(X)$ (with $1 - w_j \mapsto 1$ dropped), the product expands into exactly four terms:

1. $\tilde E[\phi(q)\, b\, c_T \prod_{S_0}p]$;
2. $\tilde E[\phi(q)\, b\, (1 - w_j) \prod_{S_0}p]$;
3. $\tilde E[\phi(q)w_j^2\, c_T \prod_{S_0}p]$;
4. $\tilde E[\phi(q)w_j^2\, (1 - w_j) \prod_{S_0}p]$.

In terms 3 and 4 the sum of squares $\phi(q)w_j^2$ is the multiplier. If $S$ contains only one of
$c'_{T+1}$ and $b$, the corresponding two terms remain.

The degree is unchanged: $w_j^2$ replaces $b$, both of degree 2, and $1 - w_j$ replaces $c$, both
of degree 1. The sets have no repetitions: the only new member, $1 - w_j$ of $\mathrm{Sys}(X)$, is
not the image of any member of $S$ other than $c'_{T+1}$. By (N1) and (N2) the sum of the four lower bounds is
$-a\lVert q\rVert\Pi(\lVert b\rVert + 1)(\lVert c_T\rVert + \sqrt2)$, which is at least
$$-a\lVert q\rVert\,\Pi\cdot\frac{\lVert c_T\rVert + \sqrt2}{\lVert c'_{T+1}\rVert}\cdot\frac{\lVert b\rVert + 1}{\lVert b\rVert}\cdot\lVert c'_{T+1}\rVert\lVert b\rVert
\ \ge\ -4a\lVert q\rVert\Pi\lVert c'_{T+1}\rVert\lVert b\rVert,$$
where $\Pi$ is the product of the norms of the remaining factors. The factors present are only those
that occur in $S$. The inequality uses
$\lVert c_T\rVert \le \lVert c'_{T+1}\rVert + 1$ and
$(\lVert c'_{T+1}\rVert + 1 + \sqrt 2)/\lVert c'_{T+1}\rVert \le 1 + (1+\sqrt2)/\sqrt n \le 2$ for
$n \ge 6$, together with (N5). Since $4a \le a'$, we get $\tilde E' \models_{a'}\mathrm{Sys}_{T+1}(X')$.

*Conclusion.* For every $T > \sigma_X(\theta)$ (with $T + 1 \le n$), $\mathrm{Feas}_X(\theta,T)$ holds
by Lemma M, so $\sigma_{X'}(\theta) \le T + 1$. If $\sigma_X(\theta) + 1 \ge n$, use
$\sigma_{X'} \le n$. By symmetry the claim follows. The profile is the same argument without
proximity. ∎

### 3.3 Range and quasi-convexity

**Range.** $\sigma^L_X(\theta) \in [0,n]$ by definition.

**Lemma Q.** $\sigma^L_X$ is quasi-convex on $\mathbb{R}^m$.

*Proof.* Fix $T$. The set of pairs $(\tilde E, \theta)$ with $\tilde E \models_{\eta(T)}\mathrm{Sys}_T$
and $\lVert A\tilde E[\tilde\mu] - \theta\rVert \le r + \rho(T)$ is convex:
* the pseudoexpectations form a convex set;
* every condition of §1.3 is a linear inequality in $\tilde E$;
* the proximity condition is a norm bound on an affine function of $(\tilde E, \theta)$.

Let $T > \max(\sigma(\theta_1), \sigma(\theta_2))$. By Lemma M both $\theta_i$ are feasible at $T$, so
every convex combination is feasible at $T$ and has deficit $\le T$. Let $T \downarrow \max$; if the
maximum is $n$, use $\sigma \le n$. ∎

### 3.4 Lipschitz bound in $\theta$

**Lemma Lip.** $\sigma^L_X(\theta') \le \sigma^L_X(\theta) + \lVert\theta'-\theta\rVert_2/\nu_\rho$.

*Proof.* Let $D = \lVert\theta' - \theta\rVert/\nu_\rho$. If $\sigma(\theta) + D \ge n$ we are done.
Otherwise take $T \in (\sigma(\theta), n - D]$ and a witness $\tilde E$ at $T$. By Lemma M it
satisfies $\mathrm{Sys}_{T+D}$ up to $\eta(T+D)$. Moreover
$\lVert A\tilde E\tilde\mu - \theta'\rVert \le r + \nu_\rho T + \nu_\rho D = r + \rho(T+D)$. So
$\sigma(\theta') \le T + D$; let $T \downarrow \sigma(\theta)$. ∎

### 3.5 Low-scoring ball

**Lemma B.** Run the profile search of §4.2 (no proximity).
* If Test$(n)$ fails, then $\sigma^L_X \equiv n$, and the ball $B(0, r) \subseteq \Theta$ works.
* Otherwise let $T_{\rm hi}$ be its output and $\tilde E^\ast$ the solver output at $T_{\rm hi}$.
  Every $\theta' \in B(A\tilde E^\ast[\tilde\mu], r)$ has
  $\sigma^L_X(\theta') \le \inf_{\mathbb{R}^m}\sigma^L_X + 1$, and
  $B(A\tilde E^\ast[\tilde\mu], r) \subseteq \Theta = B(0, 3R)$.

*Proof.* If Test$(n)$ fails, (a) of §4.1 gives $f_X(L) \ge n$, so every $\theta$ has $\sigma(\theta) = n$.

Otherwise §4.2 gives $\tilde E^\ast \models_{\eta(T_{\rm hi})+\gamma_s}\mathrm{Sys}_{T_{\rm hi}}$, and a
lower end $T_{\rm lo}$:
* either $T_{\rm lo} = T_{\rm hi} = 0$ (Test$(0)$ passed);
* or Test$(T_{\rm lo})$ failed and $T_{\rm hi} - T_{\rm lo} \le \tfrac12$. This includes the case
  $T_{\rm hi} = n$, $T_{\rm lo} \ge n - \tfrac12$.

By the proof of Lemma M (with slack
$\eta(T_{\rm hi}) + \gamma_s \le \eta(T_{\rm hi} + \Delta_\gamma)/(1 + 2\Delta_\gamma/\sqrt n)$, see §4.1),
$\tilde E^\ast$ is feasible without proximity at $T_{\rm hi} + \Delta_\gamma$, so
$f_X(L) \le T_{\rm hi} + \Delta_\gamma$. Proximity holds for every
$\theta' \in B(A\tilde E^\ast\tilde\mu, r)$, since $\rho \ge 0$. Hence
$\sigma(\theta') \le \min(n,\ T_{\rm hi} + \Delta_\gamma)$.

Every $\theta$ has $\sigma(\theta) \ge f_X(L) \ge T_{\rm lo}$: a witness for the deficit is a witness
for the profile, and a failed test gives $f_X(L) \ge T_{\rm lo}$ by (a). So
$\inf\sigma \ge T_{\rm lo}$, and $T_{\rm hi} + \Delta_\gamma - T_{\rm lo} \le \tfrac12 + \tfrac12 = 1$.

Containment: the norm constraint $4R^2 - \lVert A\tilde\mu\rVert^2$ and $\tilde E[p]^2 \le \tilde E[p^2]$
give $\lVert A\tilde E^\ast\tilde\mu\rVert^2 \le 4R^2 + a\lVert 4R^2 - \lVert A\tilde\mu\rVert^2\rVert \le (2R + 1/2)^2$
for $a \le 2\nu_0$ small. So the ball lies in $B(0, 2R + 3/2) \subseteq B(0, 3R)$, as $R \ge 2$. ∎

### 3.6 Monotonicity in $L$ (approximate)

**Lemma L.** If $\tilde E \models_a \mathrm{Sys}^L_T$ and $L' \ge L$, then
$\tilde E \models_{\sqrt2 a}\mathrm{Sys}^{L'}_T$. Hence $f_X(L') \le f_X(L) + 1/c$ and
$\sigma^{L'}_X \le \sigma^L_X + 1/c$.

*Proof.* As in Lemma M with $g_{L'} = g_L + (L'-L)$ and (N4): $\tilde E \models_{\sqrt2 a}\mathrm{Sys}^{L'}_T$.
By Lemma M, then $\tilde E \models_{\sqrt2(1 + 2/(c\sqrt n))a}\mathrm{Sys}^{L'}_{T+1/c}$. With $a = \eta(T)$ this
is at most $\eta(T + 1/c) = 2\eta(T)$ by (F2), since $\sqrt2(1 + 2/(c\sqrt n)) \le \sqrt2\cdot 1.01 < 2$. Moreover
$\rho$ is increasing. ∎

Exact monotonicity in $L$ fails for the same reason as in §2: the constant of $g_L$ enters its norm.
The profile is used only through binary searches over grid indices (§5.6), which tolerate this
error.

## 4. Computing the deficit with `exists_solver_quadratic`

### 4.1 One test

Fix $(X, L, \theta)$, a threshold $T \in [0,n]$ (rational), and $\gamma_s > 0$. The problem
$P_T$ is:
* $(N, \ell = 8)$;
* the lists of inequalities and equalities of $\mathrm{Sys}^L_T(X)$ as `RawPoly`;
* linear term $0$;
* squared terms $q_j := (A\tilde\mu)_j - \theta_j$, $j \le m$.

The objective is $\sum_j\tilde E[q_j]^2 = \lVert A\tilde E[\tilde\mu] - \theta\rVert^2$, exactly a
first-moment quantity. Call the solver with accuracies $(\eta(T), \gamma_s)$.

**Test$(T)$ passes** iff the output is `some` $M$ with objective $\le (r + \rho(T))^2 + \gamma_s$.
The objective is computed exactly from the rational moments in $M$.

**Claim.**
* (a) If $\sigma(\theta) < T$, the test passes.
* (b) If it passes, $\sigma(\theta) \le T + \Delta_\gamma$ with
  $\Delta_\gamma := \max(8\gamma_s/\nu_c,\ \sqrt{\gamma_s}/\nu_\rho)$, provided $\Delta_\gamma \le 1/c$.

*Proof.* (a) By Lemma M, $\mathrm{Feas}(\theta, T)$: some $\tilde E' \models_{\eta(T)}$ has objective
$\le (r+\rho(T))^2$. By `Correct`, the output is `some`, with objective at most that plus
$\gamma_s$.

(b) `Correct` gives $\tilde E \models_{\eta(T)+\gamma_s}\mathrm{Sys}_T$ with
$\lVert A\tilde E\tilde\mu - \theta\rVert \le r + \rho(T) + \sqrt{\gamma_s}$. By Lemma M's proof,
$\tilde E \models_{(\eta(T)+\gamma_s)(1 + 2\delta/\sqrt n)}\mathrm{Sys}_{T+\delta}$. With
$\delta = \Delta_\gamma \le 1/c$, (F3) and $n \ge 64$:
$$\eta(T+\delta) - (1 + 2\delta/\sqrt n)\eta(T) \ge \nu_c F(T)\,\delta\,(c/2 - 2/\sqrt n) \ge \nu_c\delta \ge 8\gamma_s \ge 2\gamma_s \ge (1 + 2\delta/\sqrt n)\gamma_s .$$
Also $\rho(T+\delta) \ge \rho(T) + \sqrt{\gamma_s}$. So $\mathrm{Feas}(\theta, T+\delta)$. ∎

### 4.2 Binary search and its error

* If Test$(n)$ fails, then $\sigma \ge n$ by (a), so $\sigma = n$; output $n$.
* If Test$(0)$ passes, then $\sigma \le \Delta_\gamma$; output $0$.
* Otherwise keep $T_{\rm lo}$ failing and $T_{\rm hi}$ passing, and halve until
  $T_{\rm hi} - T_{\rm lo} \le \gamma/2$. Output $T_{\rm hi}$.

Then $\sigma \in [T_{\rm lo}, T_{\rm hi} + \Delta_\gamma]$, so the error is at most
$\gamma/2 + \Delta_\gamma \le \gamma$ for $\gamma_s := \min(\nu_c\gamma/16,\ (\nu_\rho\gamma/2)^2,\ \nu_c/(8c),\ (\nu_\rho/c)^2)$
(the last two give $\Delta_\gamma \le 1/c$, as (b) requires).
This takes $O(\log(n/\gamma))$ solver calls at dyadic thresholds.

The same search without the squared terms (objective $0$) computes the profile $f_X(L)$, and the
low-scoring ball of Lemma B (in the case where Test$(n)$ passes, $\tilde E^\ast$ is the output at
$T_{\rm hi}$ and the center is $A\tilde E^\ast[\tilde\mu]$, with rational coordinates).

### 4.3 Validity and time

*Validity* (`Problem.Valid`):
* $\ell = 8$ is even and $\ge 2$, and the objective has degree $1 \le 8$;
* $b$ is the explicit ball over all $N$ indeterminates;
* the listed inequalities are pairwise distinct polynomials. $R^2 - \lVert\tilde\mu\rVert^2$ and
  $4R^2 - \lVert A\tilde\mu\rVert^2$ differ even when $A = I$, since $R \ne 0$. No inequality is
  constant, and $N \ge 1$.

*Time.* By `timeBound`, one call costs $(\lvert P_T\rvert + 2)^{9C}(\lvert\eta,\gamma_s\rvert + 2)^C$. Here:
* $N = n + nd + \lvert\iota\rvert + 4d + 1$, with $\lvert\iota\rvert \le (2d+1)^3 + 2(2d+1)^4$
  (M2 `card_dkAux_le`);
* the problem has $O(n + d)$ inequalities and $\mathrm{poly}(n, d)$ equalities, with coefficients of
  bit length polynomial in the input, $\log B$, and the bits of $\bar\psi, \bar s, L, R, \theta$;
* $\lvert\eta(T)\rvert = O(cn + \log(1/\nu_0))$ bits, and $\lvert\gamma_s\rvert$ similarly.

So $\mathrm{poly}(n, d, \ell_{\rm in}, \log(1/\gamma))$ in total, with an absolute exponent.

## 5. Utility transfer

### 5.1 Witness (completeness)

Let $X^\ast$ be $(\eta/4)$-resilient (via `GaussianCore`, at $\eta/4$) with
$\lVert X^\ast_i\rVert_\infty \le \bar R$. Let $Z$ be the matrix of `MinimaxCert`, and let $X$ be an
$\eta$-corruption of the records $\pi(X^\ast)$. At $T_0 = \lfloor\eta n\rfloor$ (the number of corrupted records is an integer $\le \eta n$, as in the
paper and `certMeans_sound`), evaluate at the point:
* $w$ = indicator of the uncorrupted indices;
* $Y_i = \pi(X^\ast_i)$;
* the DK auxiliaries from the certificate of the records: `exists_coreSqCert` for $X^\ast$ at
  $\eta/4$, plus the rounding part (lines 440–443). Its `normSq` is
  $\le d\lVert m\rVert^2 + 16(d+1)^3 + \mathrm{poly}(n,d)$ with $m = \bar X^\ast - \mu^\ast$, by
  (P1) `dk_extend_norm`;
* $\tilde\mu = \mu^\ast$ and $s = \lvert\mu^\ast\rvert$;
* $y_j = (\mu^\ast_j - \mu_j(Y))^2$, with $\lambda$ the $k$-th largest $y_j$ and
  $t_j = (y_j - \lambda)_+$.

All inequalities hold exactly at this point:
* $g_L$ holds for $L \ge \lVert\mu^\ast\rVert_1$;
* the top-$k$ block holds by resilience condition 1 for the records
  (`SparseMean.Bit.resilient_records`), i.e. $\lVert\mu^\ast - \mu(Y)\rVert_{2,k} \le \psi(\eta) \le \bar\psi$;
* the norms hold since $\lVert\mu^\ast\rVert \le R$ and $\lVert A\mu^\ast\rVert \le 2R$ on the RIP event;
* the ball holds once $B$ exceeds the squared norm of the point, which is
  $\le n + nd R_\infty^2 + \mathrm{normSq} + 2R^2 + d(2R_\infty + R)^4 + \dots = \mathrm{poly}(n, d, R)$
  ($R_\infty = \mathrm{poly}(n,d,R)$ by $\log(1/\beta) \le n$).

The equalities hold exactly. The evaluation at a point is a pseudoexpectation satisfying everything
exactly, hence up to every $a \ge 0$. So $f_X(L) \le T_0$, and $\sigma^L_X(\theta) \le T_0$ for
$\theta \in B(A\mu^\ast, r)$.

### 5.2 First-moment consequences, with explicit slack

Let $\tilde E \models_a \mathrm{Sys}^L_T$ with $a \le 2\nu_0$ (solver outputs have $a = \eta(T) + \gamma_s \le 2\nu_0$) and $\bar m := \tilde E[\tilde\mu]$.
Each item uses one constraint and $\tilde E[p]^2 \le \tilde E[p^2]$ (exact):

1. $\lVert\bar m\rVert_1 \le L + a(\sqrt{d + L^2} + \sqrt2\,d)$, since
   $\tilde E[s_j] \ge \lvert\bar m_j\rvert - \sqrt2 a$ and $\sum_j\tilde E[s_j] \le L + a\lVert g_L\rVert$.
2. $\lVert\bar m\rVert^2 \le R^2 + a\sqrt{R^4 + d}$, and
   $\lVert A\bar m\rVert^2 \le 4R^2 + a\lVert 4R^2 - \lVert A\tilde\mu\rVert^2\rVert$.
3. For $\lvert S\rvert = k$:
   $\sum_{j\in S}(\bar m_j - \tilde E\mu_j)^2 \le \sum_{j\in S}\tilde E[y_j] + a\sum_j\lVert y_j - (\tilde\mu_j - \mu_j)^2\rVert$.
   Moreover $\sum_{j\in S}\tilde E[y_j] \le \sum_{j\in S}(\tilde E t_j + \tilde E\lambda) + ka\sqrt3$
   and $\sum_j\tilde E t_j + k\tilde E\lambda \le \bar\psi^2 + a\lVert\bar\psi^2 - k\lambda - \sum t\rVert + da$.
   So $\lVert\bar m - \tilde E\mu\rVert_{2,k}^2 \le \bar\psi^2 + a\cdot\mathrm{poly}(d, k, \bar\psi)$.

These replace conditions 3 of `def:sparse-cert` and condition 4 (proximity is exact on first
moments).

### 5.3 Lemma 10.8 for approximate satisfaction (the M3 upgrade) — OPEN WORK, a plan, not a proof

Missing pieces, to be built in Lean:
* (i) a sized `Derives` for each M3 step (table below);
* (ii) a restriction lemma, from approximate satisfaction of the enlarged system in the variables
  $V$ to the M3 statements in `PVar`. The extra indeterminates $\tilde\mu, s, y, \lambda, t$ and the
  new inequalities are dropped, by `ApproxSatisfies.of_subset` and renaming;
* (iii) the scalar recombination of the error terms in `pE_main_ineq` and `pE_direction_bound`;
* (iv) uniformity in the $k$-sparse unit vector $u$ of all sizes.

Moment bounds come from sos-lean's `abs_apply_monomial_le` / `abs_apply_le`
(`SumOfSquares/PseudoBounds.lean`), not from the induction sketched below. The DK size is to be
read off the existing proof of `dk_derive`.

`certMeans_sound` (M3) is proved at the pseudoexpectation level from `E.Satisfies (progSystem …)`.
For $\tilde E \models_a$, every step that uses a constraint gets an error:
* an equality used as $\tilde E[rh] = 0$ (`pE_null`, `pE_bb`, `pE_W`, `pE_WY`, `pE_card`,
  `pE_null_sum`) becomes $\lvert\tilde E[rh]\rvert \le a\lVert r\rVert\lVert h\rVert$;
* a derived inequality (`pE_sq_mul_b/w/one_sub_w/one_sub_b`, `pE_sq_mul_slack`, `pE_bb_sq`,
  `pE_cauchySchwarz`, `pE_selector`, `pE_weighted`) becomes $\tilde E g \ge -aZ$ through an explicit
  `Derives sys k q Z g` and `Derives.neg_le_apply`.

The sizes needed, all for fixed $k$-sparse unit $u$, and the multipliers involved:

| step | multipliers | needed bound |
| --- | --- | --- |
| Boolean facts $w_i \ge 0$, $1 - w_i \ge 0$, $w_i^2 = w_i$ times squares of degree $\le 3$ polynomials in $(w, Y)$ | now constraints of the system | $Z \le \lVert f\rVert^2\cdot O(1)$, where $f$ is the square's base, of norm $\mathrm{poly}(n, d, R_\infty)$ |
| `pE_null` ($w_i(\langle Y_i - X_i, u\rangle)$ times degree-6 $r$) | $r$ of norm $\mathrm{poly}(n,d,R_\infty)$ | direct (eq) |
| `pE_cauchySchwarz`, `pE_weighted` | sum-of-squares identities with coefficients $\le$ poly | $Z = \mathrm{poly}(n, d, R_\infty)$ |
| `pE_selector` (dominating set) | per set $S$: $(\lvert S\rvert - \sum_{i\in S}w_i)$ times squares | $Z = \mathrm{poly}(n,d,R_\infty)$ |
| certificate step: $\bar s - u^\top\Sigma_Y u \ge 0$ from DK equalities (`SparseEncoding.derive`, M2 `dk_derive`) | the DK identity at the fixed $u$: multipliers are the auxiliaries and $u$-monomials | **explicit $Z \le \mathrm{poly}(n, d)$ uniformly in $u$; not yet computed (M2 states only $\exists Z$)** |

The error terms are combined through the scalar inequalities of `pE_main_ineq` and
`pE_direction_bound`. That needs $\lvert\tilde E[x^\alpha]\rvert \le (B + 1)^{\lvert\alpha\rvert/2}$
for $\lvert\alpha\rvert \le 8$. This follows from $b$ and exact positivity: by induction,
$\tilde E[(\sum v^2)^{j+1}] \le B\,\tilde E[(\sum v^2)^j] + a\lVert(\sum v^2)^j\rVert\lVert b\rVert$
(the product of $b$ with the sum of squares $(\sum v^2)^j$), then Cauchy–Schwarz. The conclusion
is the M3 bound
$\langle\tilde E\mu - \mu^\ast, u\rangle^2 \le (\text{M3 bound}) + a\cdot\mathrm{poly}(n, d, R_\infty, B)$,
which is $\le (\delta_0/200)^2$ for $a \le 2\nu_0$, as in line 394.

### 5.4 Lemma 10.18 for this deficit

This follows the paper's route (lines 259–265, 396–414). Thresholds $T$ are real. For the M3
soundness at integer thresholds use $\lceil T\rceil$ and Lemma M: $\rho = \eta + T/n$ grows by less
than $1/n$, as in lines 396–399.
* **Lower bound on $V_{3\eta}$.** A profile witness at $\hat L$ with $f_X(\hat L) < T$ (§5.1 and
  §5.6) gives a ball $B(A\tilde E\tilde\mu, r) \subseteq \{\sigma \le T + \Delta\}$.
* **Upper bounds.** If $\sigma(\theta) \le T$, take a witness at $T' \in (T, T + \epsilon)$. Then §5.2
  and §5.3 give $\lVert\bar m - \mu^\ast\rVert_{2,k} \le C'_{\rm rob}\psi(\eta + T'/n) + \delta_0/100$,
  $\lVert\bar m\rVert_1 \le \hat L + \mathrm{small}$ and $\lVert A\bar m - \theta\rVert \le r + \nu_\rho T'$.
  The sketch lemma (`sketch_lemma`, M1) then gives the paper's bound, with the changes listed in
  lines 404–414. The proximity slack is now $\nu_\rho n$ instead of $\nu T$.

### 5.5 Choice of slacks

* $\nu_0 := (ndR/\varepsilon)^{-C}$ (line 390) also covers the term $a\cdot\mathrm{poly}$ of §5.3.
* $\nu_c := \nu_0 2^{-cn-1}$, so $\eta(T) \le \nu_0$ for $T \le n$ (F5).
* $\nu_\rho := \nu_0$.
* $B := $ the polynomial of §5.1, rounded up to a power of two.
* The Lipschitz constant $1/\nu_\rho$ enters the query rounding: $\gamma_q \approx \nu_\rho\gamma/\sqrt m$,
  `SparseMean.Bit.QueryRound`.

### 5.6 Radius selection with the approximate profile

Lemma L gives $f_X(L') \le f_X(L) + 1/c$ for $L' \ge L$. On a grid, the sets
$\{j : \Gamma(j) \le s\}$ of the crossing score
$\Gamma(j) = \max(f_j - b,\ b - f_{j-1},\ 0)$ are then intervals up to $1/c$. Binary search with
evaluations of error $\gamma$ returns a set $I_s$ with
$\{\Gamma \le s - 2(\gamma + 1/c)\} \subseteq I_s \subseteq \{\Gamma \le s + 2(\gamma + 1/c)\}$:
* on the side kept, $f_j \le f_{\rm boundary} + 1/c$;
* on the side discarded, $f_j \ge f_{\rm boundary} - 1/c$.

`SparseMean.Bit.RadiusLaw` takes exactly such sandwiched sets, with $\gamma$ replaced by
$\gamma + 1/c$. Its explicit constants are privacy $a\lceil 8(\Delta + 4\gamma')\rceil/4 + 4\tau$ and
accuracy $e^{\pm(2\tau + a(4\gamma' + 1/8))}$, with $\gamma' = \gamma + 1/c$. With $\gamma \le 1/128$, $c \ge 128$, $\tau = \varepsilon/16$
and $\Delta = 1$, this gives $\gamma' \le 1/64$ and $r = \lceil 8(1 + 1/16)\rceil = 9$. The
lem:sparse-radius analysis does not use monotonicity of the profile itself:
* a crossing index exists by the discrete intermediate value property;
* $f(L_{j-1}) \ge b - s$ forces $L_{j-1} < L^\ast$ through the witness of §5.1 at every
  $L \ge \lVert\mu^\ast\rVert_1$.

## 6. Departures from the appendix

| # | tex lines | paper | this note |
| --- | --- | --- | --- |
| 1 | 229–239, 221–227 | linear functionals $\mathcal L$ with $\mathcal L(h^2) \ge -\nu T$, constraint slacks $\nu T$ (cardinality $5\nu Tn$), norm bound $\lVert\mathcal R(\mathcal L)\rVert \le R_{\mathcal L} + \nu T$ | exact pseudoexpectations; the solver's relative slack $\nu_c F(T)$ on all constraints and products; explicit ball $B - \sum v^2 \ge 0$ instead of $R_{\mathcal L}$ |
| 2 | 234 | $\mathcal L(gh^2) \ge -\nu T$ for $g \in \{w_i, 1-w_i\}$ | $w_i \ge 0$, $1 - w_i \ge 0$ are inequalities of the system (with products) |
| 3 | 235 | candidate $\tilde\mu \in \mathbb R^d$ with $\lVert\tilde\mu - \mathcal L\mu\rVert_{2,k} \le \psi + \nu T$, norm and $\ell_1$ bounds | indeterminates $\tilde\mu, s, y, \lambda, t$ with polynomial constraints (top-$k$ LP for $\lVert\cdot\rVert_{2,k}$); consequences on $\tilde E[\tilde\mu]$ in §5.2 |
| 4 | 236 | proximity $\lVert\theta - \mathscr A\tilde\mu\rVert \le r + \nu T$ | $\lVert\theta - A\tilde E[\tilde\mu]\rVert \le r + \nu_\rho T$, computed as the solver's quadratic objective |
| 5 | 312–334, 142–146 | ellipsoid method of `thm:hkmn-compute`, `lem:hkmn-search/robust/gamma`, adapted to $\tilde\mu$ in prose (not an instance of HKMN Assumption C.1, see the top of this note) | binary search with `exists_solver_quadratic` (§4); no HKMN Appendix C result is cited |
| 6 | 267–310 (`lem:sparse-deficit`) | the same five properties, for the HKMN notion | re-proved in §3 for the solver's notion; sensitivity needs the geometric schedule |
| 7 | 270, 341–350 | Lipschitz constant $1/\nu$ | $1/\nu_\rho$ |
| 8 | 372–386 | profile nonincreasing in $L$ | nonincreasing up to $1/\kappa$ (Lemma L); tolerance $\gamma + 1/c$ in the radius binary search |
| 9 | 390 | $\nu = (ndR/\varepsilon)^{-C}$ | $\nu_\rho = \nu_0$, $\nu_c = \nu_0 2^{-\kappa n-1}$ ($O(n)$ more bits) |
| 10 | 418–422 | zero records with $\lVert X_i\rVert_2 > \bar R$, Gaussian norm concentration | zero records with an absolute coordinate above $\bar R_{\rm alg} + 1$; coordinate tails (`GaussTail.lean`) suffice |
| 11 | 437–443 | $R_{\mathcal L}$ from the certificate's entries | $B$ from `exists_coreSqCert` (normSq $\le d\lVert m\rVert^2 + 16(d+1)^3$) plus the rounding part |
| 12 | 3–7 (and the statement) | — | parameter tests before running (statement header) |
| 13 | 241–248 | deficit as a minimum, attained by a compactness argument | deficit as an infimum; the compactness paragraph is dropped (no proof uses attainment). It is in fact attained: moment bounds from the ball give a compact set of $\tilde E$, the conditions are closed, and $F$ is continuous |
| 14 | 267–310 | `lem:sparse-deficit` for every data set | the properties need $n \ge 64$ (§0.1); the score is the constant $0$ on invalid public inputs and on lists of the wrong length |
| 15 | 235 | candidate conditions with additive slack $\nu T$ | polynomial constraints with the solver's relative slack, used through first moments (§5.2) |
| 16 | 325–334 | low-scoring ball with $\sigma \le \min + \gamma$ | $\sigma \le \min + 1$ (Lemma B), which is what `thm:hkmn-pure` needs |
| 17 | 31, 248 (and `eqn:sparse-cert`) | bound $1 + \eta\log(1/\eta)$ in the certificate | rational $\bar s$ inside the encoding $\mathcal V_Y$ |
| 18 | 235, `lem:sparse-sound` | soundness applied to a free candidate $\tilde\mu$ | soundness applied to $\tilde E[\tilde\mu]$, a first moment of the program |
| 19 | `thm:hkmn-pure` (`sampling/main.tex` 174–183) | coin strings not discussed | `HKMNPure`'s conclusion also states that the coin count `coins(p, Y)` is computable within the sampler's time bound (our reading, approved by the author 2026-12-02; `Bit/Cited.lean` header) |
| 20 | `lem:sparse-sound` | soundness of exact pseudoexpectations | soundness of the solver's approximate output: error $(2 + \sqrt{20 + 10 C_{\rm res}})\psi(\eta + \lceil T\rceil/n) + s_{\rm err}$ (`sound_deficit`, `Assembly/DeficitInstance.lean`) |
| 21 | 235, Lemma M | soundness at the real threshold $T$ | soundness at the integer threshold $\lceil T\rceil$, reached by Lemma M (§5) |
| 22 | `fact:sparse-em`, Fact 4.6 | grid tail of the exponential mechanism | grid version with $\log 4$ added to the volume ratio (`GridTail.lean`, `grid_law_tail_two`) |
| 23 | 54–68 (`def:sparse-record-map`) | records of length $d$ | the score reads records with `getD` (pads or truncates), so it is defined and has sensitivity $1$ on every list; the algorithm outputs `[]` unless every record has length $d$ (always true on `Data n d`) |
| 24 | 25–43 | relative $1+\nu$ rational upper bounds and the least square above the rounded sketch threshold | dyadic logarithm brackets and explicit constant-factor bounds (`etaQ`, `psiQ`, `sbarQ`, `stepQ`). `mQ` uses $\min(d,(\lfloor\sqrt{\lceil\mathrm{threshold}\rceil}\rfloor+1)^2)$ for the rational threshold from `mThreshQ`. `sbClamp` keeps the certificate constant in $[1,4/3]$ on all inputs and is inactive in the tuned utility range. |
| 25 | 54–69, 418–444 | the record map uses any admissible $\bar R$ and the implementation must preserve uncorrupted records | the executable zeroing radius is its own rational upper bound `RbarQ`. The good data event uses $\min(\bar R,\texttt{RbarQ}-1)$, which is admissible and leaves room for the rounding error before zeroing. |
| 26 | overview lines 739–797, appendix lines 364–386 and 453–457 | approximate mixture weights, fine grid with $J=\lceil(1+C_0)/\delta_0\rceil+1$ and a common rescaling of budgets | `radiusDraw` implements the level mixture and the interval index with bounded fair coins. The fine grid uses $J_f=\lceil2(1+C_0)/\bar\delta_0\rceil+1$. The proof absorbs the draw’s pointwise factor $e^{\pm\zeta}$ in each stage. The explicit budget split gives total privacy loss at most $13\varepsilon/16$. The utility proof accounts separately for radius and sampler error before the final union bound. |
| 27 | 445–450 | bounded second-order cone program with additive fit and objective errors $\delta_0$ | `bpProblem` encodes basis pursuit as a degree-two solver problem with a squared fit constraint, linear absolute-value auxiliaries, an explicit ball and tolerances $\nu_0$. The decoder reads first moments and returns an empty list on a solver failure. `decode_error` and `tuneOf_del0_le` check the final bound $72\bar\delta_0\le\alpha$. |
| 28 | 351–359, 458–460 | polynomial execution specified on admissible parameters and with no coin-string layout | `guardS` returns an empty list when the sampler's public parameter test fails. The whole machine uses a polynomial fixed-length fair-coin tape with exact stage prefixes. A local adapter fills short tapes with false bits, and the outer tape bound proves that this fill is inactive on reached calls. The proof uses per-call unary pads at the fixed SoS degrees to implement the certified solver calls. |

## 7. Historical proof checklist

The following checklist predates the completed assembly. The verified solver bridge, sized rounding proof, and utility argument discharge the listed proof obligations.

1. **General constant $\bar s$ (work item).** In Lean the following are tied to the real constant
   $1 + \eta\log(1/\eta)$:
   * `certPoly`, `bPoly`, `targetPoly`, `SqCert`, `SparseEncoding`;
   * `dkEqs`, `dk_derive`, `dk_extend_norm`, `exists_coreSqCert`, `certMeans_sound`.

   `RawPoly` needs rationals. These are to be generalized over the constant, not duplicated. The
   current definitions become the instances at $1 + \eta\log(1/\eta)$, the existing theorem names
   keep their statements, and `SparseMean/Statement.lean` stays byte-identical.

   **Chosen approach.** Everything in M2 depends on $\eta$ only through the real number
   $1 + \eta\log(1/\eta)$, and $x \mapsto 1 + x\log(1/x)$ is continuous and increasing on
   $(0, 1/e]$, from $1$ to $1 + 1/e$. For a rational $\bar s \in [1 + \eta\log(1/\eta),\ 1 + 1/e]$
   there is $\hat\eta \in [\eta, 1/e]$ with $1 + \hat\eta\log(1/\hat\eta) = \bar s$, and the encoding is
   M2's at $\hat\eta$:
   * `dkEqs n d k η̂`, `dkEncoding n d k η̂`, `dk_derive`, `dk_extend_norm` apply unchanged;
   * their coefficients are rational, since the only irrational constant was $\bar s$;
   * no M2 definition changes.

   What does change is `certMeans_sound`, which uses one $\eta$ for resilience, corruptions and
   the certificate constant. In the M3 upgrade (§5.3) it is generalized to a certificate constant
   $\bar s \le 1 + 2\eta\log(1/\eta)$ separate from $\eta$. The existing name keeps its statement as
   the instance $\bar s = 1 + \eta\log(1/\eta)$, and `exists_coreSqCert` is used at $\eta$ with the
   constant raised by the nonnegative $\bar s - (1 + \eta\log(1/\eta))$.
2. **M3 upgrade (§5.3)**: items (i)–(iv) there.
3. **Rounding part of the certificate** (lines 440–443) in sized form. `cert_bilinear` is proved in
   `Derives` form; the `SqCert` form with a norm bound for the rounded records is not yet in Lean.
4. **Not verified by the checker**, still on me:
   * the error polynomial of the M3 upgrade;
   * the numbers inside `card_dkAux_le`, `dk_extend_norm` and the `normSq` formula. These three
     are proved in Lean, so the numbers are machine-checked statements; what remains to check is
     that they are the ones the solver's problem size needs.
