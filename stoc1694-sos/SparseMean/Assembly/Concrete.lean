import SparseMean.Assembly.AlgPrivacy
import SparseMean.Assembly.RadiusRational
import SparseMean.Assembly.Constants
import SparseMean.TM.HKMNInstance
import SparseMean.TM.DecodeProblem

/-!
# The concrete components of the algorithm, and their privacy (`ASSEMBLY_PLAN.md`, A3, A4)

This file instantiates the abstract record `Parts` of `AlgPrivacy.lean` with the solver-based
components, for a solver function `solve` and a sampler `(S, coinsS)` for the deficit score
`deficitScore Cst.dp` (as `HKMNScore.Concl` provides it), and discharges the stage hypotheses of
`alg_dp_le`.

## The absolute constants (`Tune`)

The utility analysis fixes them later; privacy holds for all of them (with `c, C_rob ≥ 0`):
`c` (the bound `α ≤ c`), `C_rob'` (in `δ̄₀`), `C_A` (in `m`), `C₀` (the slack of (S), in the
number of fine indices), `K_ν, E_ν` (in `ν₀`), and the natural number `C_p ≥ Cp` (the
privacy constant of `HKMNPure`, rounded up).

## The components (`parts`)

* **Validity** (`ValidIn`): the frozen statement's parameter hypotheses `1 ≤ k ≤ d`, `2 ≤ d`,
  `0 < ε ≤ 1`, `0 < β < 1/10`, `0 < α ≤ c`, `2 ≤ R`, and the plan's tests `n ≥ 64`, `1/ε ≤ n`,
  `⌈log₂ ⌈R⌉⌉ ≤ n`, `α² n ≥ 1`, `⌈log₂ ⌈1/β⌉⌉ ≤ n`.
* **Constants** (`mkCst`): `η̂ = etaQ c α`, `ψ̄ = psiQ η̂`, `s̄ = sbarQ η̂` clamped to
  `[1, 4/3]` (`sbClamp`), `δ̄₀ = delta0Q C_rob η̂`, `r = δ̄₀`, `m = mQ C_A d k β`,
  `R̄ = RbarQ R n d β` (the zeroing radius `R̄_alg + 1`), `κ = 128`,
  `ν₀ = 1/((K_ν + 1)(n + d + ⌈R̄⌉ + ⌈1/δ̄₀⌉ + 1)^{E_ν})`, `ν_ρ = ν₀`, `ν_c = ν₀ 2^{-(κn+1)}`,
  the ball `Λ = ballQ n d R̄ R` (the rational form of `ballBound`), the sampler's privacy
  parameter `ε'' = ε/(8(C_p + 1))`; the radius budget `a = ε/18`, `τ = ε/32`, `ζ = ε/64`; the
  grid step `h = stepQ k`, the fine ratio `δ̄₀`, `J_c = ⌈R⌉`, `J_f = ⌈2(1 + C₀)/δ̄₀⌉ + 1`; the
  decoder's `E = 10 δ̄₀`, `ℓ₁` bound `stepQ k · R + δ̄₀` and ball `2 (ℓ₁ bound)² + 1`.
* **Sketch**: the sketch is the canonical list of the first `m·d` coins; the matrix
  (`rowsOfSigns`) is the identity if `m = d`, and otherwise the signs `± 1/√m` (`m` is then a
  perfect square, `√m = Nat.sqrt m`), the sign of `(i, j)` being the coin at `j + d i`.
* **Radius stages**: the profile values `profVal` are the binary search, with accuracy `1/128`,
  over the profile test `profTest` (the solver on `profProblem`), at the grid points
  `coarseGridQ h j` and `fineGridQ h δ̄₀ (coarseGridQ h j₁) j`; thresholds `n/32` and `2 η̂ n`;
  `L = 8n + 8⌈|thr|⌉` levels (`levelsQ`); weights `levelWeightApprox a τ L`; bits
  `levelBitsQ L (p₀Q a τ L (J + 1)) ζ` and `indexBitsQ (J + 1) ζ`.
* **Radius** `L̂ = fineGridQ h δ̄₀ (coarseGridQ h (min j₁ J_c)) (min j₂ J_f)`.
* **Sampler**: `S` on the public input `(c, rows, L̂)`, guarded by the parameter test
  `TM.valid Cst.dp` of the deficit score (output `[]` and no coins if it fails; see below).
* **Decoder**: `decodeOut` of `bpProblem` with solver accuracies `ν₀, ν₀`, `[]` on `none`.

## Privacy (`concrete_dp`)

For every `Tune` with `c, C_rob ≥ 0`, every correct solver, every sampler with the law clauses of
`HKMNScore.Concl` for `deficitScore Cst.dp` (constant `Cp ≤ C_p`), every parameter tuple with
`0 ≤ ε`, every `n` and `ℓ₀`, the algorithm is pure `ε`-DP under `QNeighbor`, with the explicit
coin count `coinsNOf` (`coinsEnough_parts`).

## Choices and deviations

* **Sampler guard.** `Parts.Samp` quantifies over every sketch, radius and public input. If the
  deficit score's parameter test fails, `deficitScore` uses `ε = 1/4` and the score `0`, so the
  sampler's law would only be `e^{Cp/2}`-private. The guard makes the stage constant there. On
  the real sketches with the utility constants the test is expected to pass; that is a utility
  obligation.
* **Sketch type** `List Bool` (the sign coins), so that the sampler's public input ranges over
  finitely many matrices for each constant tuple, which `CoinsEnough` needs.
* **`s̄` clamp** to `[1, 4/3]`, so that the solver's answers are always read as answers on
  `dkEqs` at the level `etaC s̄` (inactive for small `c`).
* **`coinsNOf`** is an explicit finite maximum over the inputs of each length, not a polynomial;
  a polynomial bound is blocked by `TM_PLAN.md` B1 (no record-shape test, `d` unbounded) and by
  the encodings of the sampler's public input, which are not fixed yet.
-/

open scoped ENNReal
open MvPolynomial SoS SoS.Solver

noncomputable section

namespace SparseMean.Assembly

open SparseMean SparseMean.Bit SparseMean.TM SparseMean.Deficit

/-! ### The absolute constants -/

/-- The absolute constants of the algorithm. -/
structure Tune where
  /-- The bound `α ≤ c`. -/
  c : ℚ
  /-- `C_rob'` in `δ̄₀ = C_rob' ψ̄(7 η̂)`. -/
  Crob : ℚ
  /-- `C_A` in the sketch dimension. -/
  CA : ℚ
  /-- `C₀` in the number of fine indices. -/
  C0 : ℚ
  /-- The factor `K_ν` in `ν₀`. -/
  Knu : ℕ
  /-- The exponent `E_ν` in `ν₀`. -/
  Enu : ℕ
  /-- `C_p ≥ Cp`, the privacy constant of `HKMNPure`, rounded up. -/
  Cp : ℕ

/-- The sign conditions used by the privacy proof. -/
def Tune.OK (T : Tune) : Prop := 0 ≤ T.c ∧ 0 ≤ T.Crob

/-! ### Rational formulas -/

/-- `ν₀ = 1/((K_ν + 1)(n + d + ⌈R̄⌉ + ⌈1/δ̄₀⌉ + 1)^{E_ν})`. -/
def nu0Q (T : Tune) (n d : ℕ) (Rb del0 : ℚ) : ℚ :=
  1 / (((T.Knu : ℚ) + 1) * ((n : ℚ) + d + ⌈Rb⌉₊ + ⌈1 / del0⌉₊ + 1) ^ T.Enu)

/-- `ν_c = ν₀ 2^{-(κ n + 1)}`, so that `η(T) ≤ ν₀` for `T ≤ n`. -/
def nucQ (κ n : ℕ) (nu0 : ℚ) : ℚ := nu0 / 2 ^ (κ * n + 1)

/-- The rational ball `Λ`, the formula of `ballBound n d R∞ R`. -/
def ballQ (n d : ℕ) (Rinf R : ℚ) : ℚ :=
  n + n * d * Rinf ^ 2 + (d * (d * (Rinf + R) ^ 2) + 16 * ((d : ℚ) + 1) ^ 3 + 1) + 2 * R ^ 2 +
    3 * (d * (Rinf + R) ^ 4)

/-- `s̄` clamped to `[1, 4/3]`. -/
def sbClamp (x : ℚ) : ℚ := max 1 (min x (4 / 3))

/-- The sampler's privacy parameter `ε'' = ε/(8(C_p + 1))`. -/
def epsS (T : Tune) (ε : ℚ) : ℚ := ε / (8 * ((T.Cp : ℚ) + 1))

/-- The number of levels `8n + 8⌈|thr|⌉`, so that `n + |thr| ≤ L/8`. -/
def levelsQ (n : ℕ) (thr : ℚ) : ℕ := 8 * n + 8 * ⌈|thr|⌉₊

/-! ### The constants -/

/-- The public constants of the algorithm. -/
structure Cst where
  /-- The deficit's constants (`n, d, m, k, R, ψ̄, Λ, r, ν_c, ν_ρ, κ, s̄, ε''`). -/
  dp : DPar
  /-- `ℓ₀`. -/
  l0 : ℕ
  /-- `η̂`. -/
  eta : ℚ
  /-- `δ̄₀`. -/
  del0 : ℚ
  /-- The zeroing radius `R̄_alg + 1`. -/
  Rb : ℚ
  /-- The grid step. -/
  h : ℚ
  /-- The coarse and fine index ranges. -/
  Jc : ℕ
  Jf : ℕ
  /-- The radius budget `a, τ, ζ`. -/
  a : ℚ
  tau : ℚ
  zeta : ℚ
  /-- `ν₀`. -/
  nu0 : ℚ
  /-- The decoder's fit radius, `ℓ₁` bound and ball. -/
  E : ℚ
  Lb : ℚ
  Bd : ℚ

/-- `η̂ = etaQ c α`. -/
def etaHat (T : Tune) (α : ℚ) : ℚ := etaQ T.c α

/-- `δ̄₀ = delta0Q C_rob η̂`. -/
def del0Hat (T : Tune) (α : ℚ) : ℚ := delta0Q T.Crob (etaHat T α)

/-- The constants from the parameters, `ℓ₀` and `n`. -/
def mkCst (T : Tune) (k d : ℕ) (R ε α β : ℚ) (ℓ₀ n : ℕ) : Cst where
  dp :=
    { n := n
      d := d
      m := mQ T.CA d k β
      k := k
      R := R
      psiB := psiQ (etaHat T α)
      ball := ballQ n d (RbarQ R n d β) R
      r := del0Hat T α
      nuc := nucQ 128 n (nu0Q T n d (RbarQ R n d β) (del0Hat T α))
      nur := nu0Q T n d (RbarQ R n d β) (del0Hat T α)
      kappa := 128
      sb := sbClamp (sbarQ (etaHat T α))
      eps := epsS T ε }
  l0 := ℓ₀
  eta := etaHat T α
  del0 := del0Hat T α
  Rb := RbarQ R n d β
  h := stepQ k
  Jc := ⌈R⌉₊
  Jf := ⌈2 * (1 + T.C0) / del0Hat T α⌉₊ + 1
  a := ε / 18
  tau := ε / 32
  zeta := ε / 64
  nu0 := nu0Q T n d (RbarQ R n d β) (del0Hat T α)
  E := 10 * del0Hat T α
  Lb := stepQ k * R + del0Hat T α
  Bd := 2 * (stepQ k * R + del0Hat T α) ^ 2 + 1

/-- The constants of the parameter tuple `p = (k, d, R, ε, α, β)`. -/
def cstOf (T : Tune) (p : Bit.Params) (ℓ₀ n : ℕ) : Cst :=
  mkCst T p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 ℓ₀ n

/-- The coarse threshold `n/32`. -/
def thrc (c : Cst) : ℚ := (c.dp.n : ℚ) / 32

/-- The fine threshold `2 η̂ n`. -/
def thrf (c : Cst) : ℚ := 2 * c.eta * c.dp.n

/-- The coarse number of levels. -/
def Lc (c : Cst) : ℕ := levelsQ c.dp.n (thrc c)

/-- The fine number of levels. -/
def Lf (c : Cst) : ℕ := levelsQ c.dp.n (thrf c)

/-! ### Validity -/

/-- The parameter tests: the frozen statement's hypotheses and the plan's tests. -/
def ValidIn (T : Tune) (p : Bit.Params) (n : ℕ) : Prop :=
  1 ≤ p.1 ∧ p.1 ≤ p.2.1 ∧ 2 ≤ p.2.1 ∧ 0 < p.2.2.2.1 ∧ p.2.2.2.1 ≤ 1 ∧ 0 < p.2.2.2.2.2 ∧
    p.2.2.2.2.2 < 1 / 10 ∧ 0 < p.2.2.2.2.1 ∧ p.2.2.2.2.1 ≤ T.c ∧ 2 ≤ p.2.2.1 ∧ 64 ≤ n ∧
    1 / p.2.2.2.1 ≤ n ∧ Nat.clog 2 ⌈p.2.2.1⌉₊ ≤ n ∧ 1 ≤ p.2.2.2.2.1 ^ 2 * n ∧
    Nat.clog 2 ⌈1 / p.2.2.2.2.2⌉₊ ≤ n

instance (T : Tune) (p : Bit.Params) (n : ℕ) : Decidable (ValidIn T p n) := by
  unfold ValidIn; infer_instance

/-! ### The sketch -/

/-- The sign of `(i, j)`: the coin at `j + d i`. -/
def signAt (d : ℕ) (l : List Bool) (i j : ℕ) : Bool := l.getD (j + d * i) false

/-- The sketch matrix as rows: the identity if `m = d`, else the signs `± 1/√m`. -/
def rowsOf (m d : ℕ) (l : List Bool) : List (List ℚ) :=
  if m = d then List.ofFn fun i : Fin m => List.ofFn fun j : Fin d => if (i : ℕ) = j then 1 else 0
  else List.ofFn fun i : Fin m => List.ofFn fun j : Fin d =>
    (if signAt d l i j then 1 else -1) / (Nat.sqrt m : ℚ)

/-- The rows of the sketch of the constants `c`. -/
def skRows (c : Cst) (l : List Bool) : List (List ℚ) := rowsOf c.dp.m c.dp.d l

/-- The canonical coin list of a sketch: its first `m·d` coins. -/
def canonSk (c : Cst) (l : List Bool) : List Bool :=
  List.ofFn fun t : Fin (c.dp.m * c.dp.d) => l.getD t false

/-! ### Profile values -/

/-- The profile value at the radius `L`: the binary search with accuracy `1/128` over the
profile test (the solver on `profProblem`). -/
def profVal (solve : Input → Output) (c : Cst) (A : List (List ℚ)) (Y : List (List ℚ)) (L : ℚ) :
    ℚ :=
  bsearch (profTest solve c.dp.n c.dp.d c.dp.k (qpar Cst.dp (c, A, L)) (dataQ c.dp.n c.dp.d Y)
    c.dp.sb) c.dp.n (bsearchSteps c.dp.n (1 / 128))

/-! ### Sampler guard and decoder -/

/-- The guarded sampler: `S` if the deficit's parameter test passes, else `[]`. -/
def guardS (S : (SP Cst × List (List ℚ)) × List Bool → List ℚ)
    (x : (SP Cst × List (List ℚ)) × List Bool) : List ℚ :=
  if TM.valid Cst.dp x.1.1 then S x else []

/-- The guarded coin count. -/
def guardC (coinsS : SP Cst × List (List ℚ) → ℕ) (x : SP Cst × List (List ℚ)) : ℕ :=
  if TM.valid Cst.dp x.1 then coinsS x else 0

/-- The sketch as a rational matrix. -/
def matOf (m d : ℕ) (A : List (List ℚ)) : Fin m → Fin d → ℚ := fun i j => (A.getD i []).getD j 0

/-- **The decoder**: basis pursuit at `E = 10 δ̄₀`, `ℓ₁` bound and ball from the constants,
solver accuracies `ν₀, ν₀`; `[]` if the solver returns `none`. -/
def decOf (solve : Input → Output) (c : Cst) (A : List (List ℚ)) (θ : List ℚ) : List ℚ :=
  match decodeOut c.dp.d (solve (bpProblem c.dp.d (matOf c.dp.m c.dp.d A) (qvec c.dp.m θ) c.E
      c.Lb c.Bd, c.nu0, c.nu0)) with
  | some z => List.ofFn z
  | none => []

/-! ### The concrete components -/

/-- **The concrete components.** -/
def parts (T : Tune) (solve : Input → Output) (S : (SP Cst × List (List ℚ)) × List Bool → List ℚ)
    (coinsS : SP Cst × List (List ℚ) → ℕ) : Parts Cst (List Bool) (List ℚ) where
  valid p n := decide (ValidIn T p n)
  cst := cstOf T
  norm c := normRec c.dp.d c.l0 c.Rb
  m c := c.dp.m
  sketch c l := canonSk c l
  J₁ c := c.Jc
  L₁ c := Lc c
  thr₁ c := thrc c
  w₁ c l := levelWeightApprox c.a c.tau (Lc c) l
  q₁ c := levelBitsQ (Lc c) (p₀Q c.a c.tau (Lc c) (c.Jc + 1)) c.zeta
  b₁ c := indexBitsQ (c.Jc + 1) c.zeta
  prof₁ c sk Y j := profVal solve c (skRows c sk) Y (coarseGridQ c.h j)
  J₂ c := c.Jf
  L₂ c := Lf c
  thr₂ c := thrf c
  w₂ c l := levelWeightApprox c.a c.tau (Lf c) l
  q₂ c := levelBitsQ (Lf c) (p₀Q c.a c.tau (Lf c) (c.Jf + 1)) c.zeta
  b₂ c := indexBitsQ (c.Jf + 1) c.zeta
  prof₂ c sk j₁ Y j := profVal solve c (skRows c sk) Y (fineGridQ c.h c.del0 (coarseGridQ c.h j₁) j)
  Lhat c j₁ j₂ := fineGridQ c.h c.del0 (coarseGridQ c.h (min j₁ c.Jc)) (min j₂ c.Jf)
  S x := guardS S (((x.1.1.1, skRows x.1.1.1 x.1.1.2.1, x.1.1.2.2), x.1.2), x.2)
  coinsS x := guardC coinsS ((x.1.1, skRows x.1.1 x.1.2.1, x.1.2.2), x.2)
  dec c sk _ θ := decOf solve c (skRows c sk) θ

/-! ### Accuracy of the profile values -/

/-- **The profile search is accurate**: within `γ/2 + 1/κ` of the exact profile, for a correct
solver (`profile_eval` through `solverAnswer_profProblem`, as in `loCenter_correct`). -/
theorem profSearch_approx {solve : Input → Output} (hsolve : SolverCorrect solve) {n d k m : ℕ}
    (Q : QPar d m) (Xq : Fin n → Fin d → ℚ) {sb : ℚ} (hsb1 : 1 ≤ sb) (hsb2 : sb ≤ 4 / 3)
    (hn : 16 ≤ n) (hd : 1 ≤ d) (hκ : 4 ≤ Q.kappa) (hnuc : 0 < Q.nuc) (hR : Q.R ≠ 0)
    (hball : 0 ≤ Q.ball) {γ : ℚ} (hγ : 0 < γ) :
    |((bsearch (profTest solve n d k Q Xq sb) n (bsearchSteps n γ) : ℚ) : ℝ) -
        Deficit.profile Q.toParams (dkEqs n d k (etaC sb)) (vecOf Xq)| ≤ (γ : ℝ) / 2 + 1 / (Q.kappa : ℝ) := by
  have hs := etaC_spec hsb1 hsb2
  have hM : MonoM Q.toParams (dkEqs n d k (etaC sb)) (vecOf Xq) := monoM (by omega)
  have hκR : (4 : ℝ) ≤ Q.kappa := by exact_mod_cast hκ
  have hgl : 0 < gsLo Q := by
    unfold gsLo
    have : (0 : ℚ) < Q.kappa := by exact_mod_cast (by omega : 0 < Q.kappa)
    positivity
  have hcorr : ∀ T : ℚ, Correct (profProblem n d k Q Xq T sb) (slackQ Q T) (gsLo Q)
      (solve (profProblem n d k Q Xq T sb, slackQ Q T, gsLo Q)) := fun T =>
    hsolve _ (valid_profProblem (by omega) hd Q hR hball Xq T sb) _ _ (slackQ_pos hnuc T) hgl
  let ans : ℚ → Option (PseudoExpectation (DVar n d (DKAux d k)) 8) := fun T =>
    readAns n d k (solve (profProblem n d k Q Xq T sb, slackQ Q T, gsLo Q))
  have htest : profTest solve n d k Q Xq sb = testNPOf ans := by
    funext T
    exact isSome_eq (hcorr T)
  have hans : ∀ T : ℚ, 0 ≤ T → T ≤ n → SolverAnswer (sys Q.toParams (dkEqs n d k (etaC sb))
      (vecOf Xq) T) (slack Q.toParams T) (gsLo Q) (fun _ => 0) (ans T) := fun T _ _ => by
    have := solverAnswer_profProblem Q Xq T sb _ hs (hcorr T)
    rwa [slackQ_cast] at this
  have hg1 : 2 * ((gsLo Q : ℚ) : ℝ) ≤ Q.toParams.nuc * (1 / (Q.kappa : ℝ)) := by
    show 2 * ((gsLo Q : ℚ) : ℝ) ≤ (Q.nuc : ℝ) * (1 / (Q.kappa : ℝ))
    unfold gsLo; push_cast
    have : (0 : ℝ) < Q.kappa := by linarith
    field_simp; ring_nf; exact le_rfl
  rw [htest]
  exact profile_eval hM hn hκ (by show (0 : ℝ) < (Q.nuc : ℝ); exact_mod_cast hnuc) hγ
    (by exact_mod_cast hgl.le) (by positivity) le_rfl hg1 ans hans

/-! ### One radius stage -/

/-- The conditions on the constants used by the radius stages. -/
def CstOK (c : Cst) : Prop :=
  64 ≤ c.dp.n ∧ 1 ≤ c.dp.d ∧ c.dp.kappa = 128 ∧ 0 < c.dp.nuc ∧ c.dp.R ≠ 0 ∧ 0 ≤ c.dp.ball ∧
    1 ≤ c.dp.sb ∧ c.dp.sb ≤ 4 / 3

/-- The exact profile at the radius `L`. -/
def profExact (c : Cst) (A : List (List ℚ)) (Y : List (List ℚ)) (L : ℚ) : ℝ :=
  Deficit.profile (qpar Cst.dp (c, A, L)).toParams (dkEqs c.dp.n c.dp.d c.dp.k (etaC c.dp.sb))
    (vecOf (dataQ c.dp.n c.dp.d Y))

theorem levelsQ_range (n : ℕ) (thr : ℚ) :
    (n : ℝ) + |(thr : ℝ)| ≤ (levelsQ n thr : ℝ) / 8 := by
  have h : |thr| ≤ (⌈|thr|⌉₊ : ℚ) := Nat.le_ceil _
  have h' : |(thr : ℝ)| ≤ (⌈|thr|⌉₊ : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 h
    push_cast at this
    exact this
  unfold levelsQ
  push_cast
  linarith

/-- **One radius stage** on a monotone nonnegative rational grid `G`: `RadStage` with the exact
profile `profExact`, `nb = n`, `δ = 1/128` (`profile_le_of_L_le`), `γ = 3/256`
(`profSearch_approx` at accuracy `1/128`), the weights `levelWeightApprox`, the floor `p₀Q` and
the bits `levelBitsQ`, `indexBitsQ`. -/
theorem radStage_grid {solve : Input → Output} (hsolve : SolverCorrect solve) (c : Cst)
    (hc : CstOK c) (A : List (List ℚ)) {D : Type*} {Adj : D → D → Prop}
    (Yof : D → List (List ℚ)) (hadj : ∀ x x', Adj x x' → ReplaceOne (Yof x) (Yof x'))
    (G : ℕ → ℚ) (hG0 : ∀ j, 0 ≤ G j) (hGm : Monotone G) (J : ℕ) (thr a τ ζ : ℚ) (ha : 0 < a)
    (hτ : 0 < τ) (hζ0 : 0 < ζ) (hζ2 : ζ ≤ 2) :
    RadStage Adj J (levelsQ c.dp.n thr) thr
      (fun l => levelWeightApprox a τ (levelsQ c.dp.n thr) l)
      (levelBitsQ (levelsQ c.dp.n thr) (p₀Q a τ (levelsQ c.dp.n thr) (J + 1)) ζ)
      (indexBitsQ (J + 1) ζ)
      (fun x j => profVal solve c A (Yof x) (G j)) (fun x j => profExact c A (Yof x) (G j))
      c.dp.n (1 / 128) (3 / 256) a τ ζ (p₀Q a τ (levelsQ c.dp.n thr) (J + 1)) := by
  obtain ⟨hn, hd, hκ, hnuc, hR, hball, hsb1, hsb2⟩ := hc
  have hκR : ((qpar Cst.dp (c, A, (0 : ℚ))).kappa : ℝ) = 128 := by
    show ((c.dp.kappa : ℕ) : ℝ) = 128
    rw [hκ]; norm_num
  have hnucR : (0 : ℝ) ≤ (c.dp.nuc : ℝ) := by exact_mod_cast hnuc.le
  set L := levelsQ c.dp.n thr with hL
  have hp₀ : 0 < p₀Q a τ L (J + 1) := p₀Q_pos ha hτ L (Nat.succ_pos J)
  refine
    { profile := ?_
      slack := by norm_num
      range := levelsQ_range c.dp.n thr
      a_pos := by exact_mod_cast ha
      τ_nonneg := by exact_mod_cast hτ.le
      weight_lo := fun l => (levelWeightApprox_bounds ha.le hτ (Nat.lt_succ_iff.mp l.isLt)).1
      weight_hi := fun l => (levelWeightApprox_bounds ha.le hτ (Nat.lt_succ_iff.mp l.isLt)).2
      level_lo := fun x l hl => p₀Q_le_levelProb ha hτ
        (fun l' => by have := ivOf_inRange (fun j => profVal solve c A (Yof x) (G j)) thr J L l'; omega) l hl
      ζ_nonneg := by exact_mod_cast hζ0.le
      ζ_le := by exact_mod_cast hζ2
      level_bits := by
        rw [levelBitsQ_eq]
        exact levelBits_spec (by exact_mod_cast hp₀) (by exact_mod_cast hζ0)
      index_bits := by
        rw [indexBitsQ_eq]
        exact indexBits_spec (J + 1) (by exact_mod_cast hζ0) }
  refine
    { sens := fun x x' hxx j _ => ?_
      mono := fun x j j' hjj _ => ?_
      nonneg := fun x j _ => (profile_mem_Icc (P := (qpar Cst.dp (c, A, G j)).toParams)).1
      le_n := fun x j _ => (profile_mem_Icc (P := (qpar Cst.dp (c, A, G j)).toParams)).2
      approx := fun x j _ => ?_
      δ_nonneg := by norm_num
      γ_nonneg := by norm_num }
  · exact profile_neighbor (by omega) (by show 2 ≤ c.dp.kappa; omega) hnucR
      (neighbor_of_replaceOne (by omega) (hadj x x' hxx))
  · have h := profile_le_of_L_le (P := (qpar Cst.dp (c, A, G j)).toParams)
      (eqs := dkEqs c.dp.n c.dp.d c.dp.k (etaC c.dp.sb)) (X := vecOf (dataQ c.dp.n c.dp.d (Yof x)))
      (by omega) hd (by show 4 ≤ c.dp.kappa; omega) hnucR
      (by show (0 : ℝ) ≤ ((G j : ℚ) : ℝ); exact_mod_cast hG0 j)
      (L' := ((G j' : ℚ) : ℝ)) (by show ((G j : ℚ) : ℝ) ≤ ((G j' : ℚ) : ℝ); exact_mod_cast hGm hjj)
    have e : (1 : ℝ) / ((qpar Cst.dp (c, A, G j)).toParams.kappa : ℝ) = 1 / 128 := by
      show (1 : ℝ) / ((c.dp.kappa : ℕ) : ℝ) = 1 / 128
      rw [hκ]; norm_num
    rw [e] at h
    exact h
  · have h := profSearch_approx hsolve (qpar Cst.dp (c, A, G j)) (dataQ c.dp.n c.dp.d (Yof x))
      (k := c.dp.k) hsb1 hsb2 (by omega) hd (by show 4 ≤ c.dp.kappa; omega) hnuc hR hball
      (γ := 1 / 128) (by norm_num)
    have e : ((1 / 128 : ℚ) : ℝ) / 2 + 1 / (((qpar Cst.dp (c, A, G j)).kappa : ℕ) : ℝ) = 3 / 256 := by
      show ((1 / 128 : ℚ) : ℝ) / 2 + 1 / ((c.dp.kappa : ℕ) : ℝ) = 3 / 256
      rw [hκ]; norm_num
    rw [e] at h
    exact h

/-! ### The constants satisfy the stage conditions -/

theorem sqrtLogQ_nonneg (y : ℚ) : 0 ≤ sqrtLogQ y := by unfold sqrtLogQ; positivity

theorem etaHat_nonneg {T : Tune} (hT : T.OK) {α : ℚ} (hα : 0 ≤ α) : 0 ≤ etaHat T α :=
  div_nonneg (mul_nonneg hT.1 hα) (sqrtLogQ_nonneg α)

theorem del0Hat_nonneg {T : Tune} (hT : T.OK) {α : ℚ} (hα : 0 ≤ α) : 0 ≤ del0Hat T α := by
  unfold del0Hat delta0Q psiQ
  have := etaHat_nonneg hT hα
  exact mul_nonneg hT.2 (mul_nonneg (by positivity) (sqrtLogQ_nonneg _))

theorem stepQ_nonneg (k : ℕ) : 0 ≤ stepQ k := by unfold stepQ; positivity

/-- On valid parameters the constants satisfy `CstOK`. -/
theorem cstOK_of_valid (T : Tune) (k d : ℕ) (R ε α β : ℚ) (ℓ₀ n : ℕ)
    (hv : ValidIn T (k, d, R, ε, α, β) n) : CstOK (cstOf T (k, d, R, ε, α, β) ℓ₀ n) := by
  obtain ⟨-, -, hd, -, -, -, -, -, -, hR, hn, -⟩ := hv
  refine ⟨hn, le_trans (by norm_num : 1 ≤ 2) hd, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · show 0 < nucQ 128 n (nu0Q T n d (RbarQ R n d β) (del0Hat T α))
    unfold nucQ nu0Q
    positivity
  · show R ≠ 0
    exact ne_of_gt (by linarith)
  · show 0 ≤ ballQ n d (RbarQ R n d β) R
    unfold ballQ
    positivity
  · show 1 ≤ sbClamp _
    exact le_max_left _ _
  · show sbClamp _ ≤ 4 / 3
    exact max_le (by norm_num) (min_le_right _ _)

/-! ### The grids -/

theorem coarseGridQ_nonneg {h : ℚ} (hh : 0 ≤ h) (j : ℕ) : 0 ≤ coarseGridQ h j := by
  unfold coarseGridQ; positivity

theorem coarseGridQ_mono {h : ℚ} (hh : 0 ≤ h) : Monotone (coarseGridQ h) := fun a b hab => by
  unfold coarseGridQ
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hh

theorem fineGridQ_nonneg {h δ : ℚ} (hh : 0 ≤ h) (hδ : 0 ≤ δ) (Lc : ℚ) (j : ℕ) :
    0 ≤ fineGridQ h δ Lc j := by
  unfold fineGridQ
  exact add_nonneg (le_max_left _ _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hh) hδ)

theorem fineGridQ_mono {h δ : ℚ} (hh : 0 ≤ h) (hδ : 0 ≤ δ) (Lc : ℚ) :
    Monotone (fineGridQ h δ Lc) := fun a b hab => by
  unfold fineGridQ
  have : (a : ℚ) * h ≤ (b : ℚ) * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hh
  have := mul_le_mul_of_nonneg_right this hδ
  linarith

/-! ### The sampler stage -/

/-- The sampler law through `MaxCut.coins`. -/
theorem hkmnLaw_eq_coins {P Rec : Type} (S : (P × List Rec) × List Bool → List ℚ)
    (coins : P × List Rec → ℕ) (x : P × List Rec) :
    HKMNScore.lawOf S coins x = (MaxCut.coins (coins x)).map fun l => S (x, l) := by
  unfold HKMNScore.lawOf MaxCut.coins
  rw [PMF.map_comp]
  rfl

/-- **Finiteness of the grid points in a ball**: `γ ℤ^D ∩ B(0, ρ)` (as lists) is finite for
`γ > 0`. -/
theorem finite_grid (D : ℕ) {γ : ℚ} (hγ : 0 < γ) (ρ : ℝ) :
    Set.Finite {θ : List ℚ | OnGrid D γ θ ∧
      vecOfList D θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) ρ} := by
  set M : ℤ := ⌈ρ / (γ : ℝ)⌉ with hM
  set V : Finset ℚ := (Finset.Icc (-M) M).image fun z : ℤ => (z : ℚ) * γ with hV
  have hγR : (0 : ℝ) < γ := by exact_mod_cast hγ
  refine ((List.finite_length_eq V D).image (List.map Subtype.val)).subset ?_
  rintro θ ⟨⟨hlen, hz⟩, hball⟩
  have hmem : ∀ q ∈ θ, q ∈ V := by
    intro q hq
    obtain ⟨z, rfl⟩ := hz q hq
    obtain ⟨i, hi, hiq⟩ := List.getElem_of_mem hq
    have hnorm : ‖vecOfList D θ‖ ≤ ρ := by
      rwa [Metric.mem_closedBall, dist_zero_right] at hball
    have hco := PiLp.norm_apply_le (vecOfList D θ) ⟨i, hlen ▸ hi⟩
    have hval : (vecOfList D θ).ofLp ⟨i, hlen ▸ hi⟩ = ((z : ℚ) * γ : ℚ) := by
      simp [vecOfList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hiq]
    rw [hval, Real.norm_eq_abs] at hco
    have habs : |(z : ℝ)| * γ ≤ ρ := by
      have : |(((z : ℚ) * γ : ℚ) : ℝ)| = |(z : ℝ)| * γ := by
        push_cast; rw [abs_mul, abs_of_pos hγR]
      linarith
    have hle : |(z : ℝ)| ≤ ρ / γ := by rw [le_div_iff₀ hγR]; exact habs
    have hc := Int.le_ceil (ρ / (γ : ℝ))
    have h1 : (z : ℝ) ≤ M := by rw [hM]; linarith [le_abs_self (z : ℝ)]
    have h2 : -(M : ℝ) ≤ z := by rw [hM]; linarith [neg_abs_le (z : ℝ)]
    refine Finset.mem_image.2 ⟨z, Finset.mem_Icc.2 ⟨?_, ?_⟩, rfl⟩
    · exact_mod_cast h2
    · exact_mod_cast h1
  refine ⟨θ.pmap (fun q hq => (⟨q, hq⟩ : V)) hmem, ?_, ?_⟩
  · simp [hlen]
  · simp [List.map_pmap]

/-- The guarded sampler is the sampler when the guard passes. -/
theorem guard_law_valid (S : (SP Cst × List (List ℚ)) × List Bool → List ℚ)
    (coinsS : SP Cst × List (List ℚ) → ℕ) {p : SP Cst} (hv : TM.valid Cst.dp p = true)
    (Y : List (List ℚ)) :
    HKMNScore.lawOf (guardS S) (guardC coinsS) (p, Y) = HKMNScore.lawOf S coinsS (p, Y) := by
  rw [hkmnLaw_eq_coins, hkmnLaw_eq_coins]
  have hc : guardC coinsS (p, Y) = coinsS (p, Y) := by simp [guardC, hv]
  rw [hc]
  congr 1
  funext l
  simp [guardS, hv]

/-- The guarded sampler is the point mass at `[]` when the guard fails. -/
theorem guard_law_invalid (S : (SP Cst × List (List ℚ)) × List Bool → List ℚ)
    (coinsS : SP Cst × List (List ℚ) → ℕ) {p : SP Cst} (hv : TM.valid Cst.dp p = false)
    (Y : List (List ℚ)) :
    HKMNScore.lawOf (guardS S) (guardC coinsS) (p, Y) = PMF.pure [] := by
  rw [hkmnLaw_eq_coins]
  have e : (fun l => guardS S ((p, Y), l)) = Function.const _ [] := by
    funext l; simp [guardS, hv]
  rw [e, PMF.map_const]

theorem normZ_singleton :
    normZ (fun θ : List ℚ => θ = []) 0 (fun _ => 0) = 1 := by
  unfold normZ
  simp

/-- **The guarded sampler stage**, from the law clauses of `HKMNScore.Concl` for the deficit score
(grid spacing `γ₅ > 0`, constant `Cp`): on a public input that passes the guard, `SamplerStage`
with `ε = ε''_p` and `c = Cp ε''_p`; otherwise the constant stage with `ε = c = 0`. -/
theorem samp_guard (S : (SP Cst × List (List ℚ)) × List Bool → List ℚ)
    (coinsS : SP Cst × List (List ℚ) → ℕ) (γ₅ : SP Cst → ℚ) (Cp : ℝ) (hγ : ∀ p, 0 < γ₅ p)
    (hlaw : ∀ (p : SP Cst) (Y : List (List ℚ)),
      (∀ θ ∈ (HKMNScore.lawOf S coinsS (p, Y)).support,
        OnGrid ((deficitScore Cst.dp).dim p) (γ₅ p) θ ∧
          vecOfList ((deficitScore Cst.dp).dim p) θ ∈ (deficitScore Cst.dp).Theta p) ∧
      ∀ θ : List ℚ, OnGrid ((deficitScore Cst.dp).dim p) (γ₅ p) θ →
        vecOfList ((deficitScore Cst.dp).dim p) θ ∈ (deficitScore Cst.dp).Theta p →
        ENNReal.ofReal (Real.exp (-(Cp * (deficitScore Cst.dp).eps p)) *
            (deficitScore Cst.dp).weight p Y θ / (deficitScore Cst.dp).normalizer p Y (γ₅ p)) ≤
          HKMNScore.lawOf S coinsS (p, Y) θ ∧
        HKMNScore.lawOf S coinsS (p, Y) θ ≤ ENNReal.ofReal (Real.exp (Cp * (deficitScore Cst.dp).eps p) *
            (deficitScore Cst.dp).weight p Y θ / (deficitScore Cst.dp).normalizer p Y (γ₅ p)))
    (p : SP Cst) {cS ε'' : ℝ}
    (hb : ValidP Cst.dp p → Cp * ((p.1.dp.eps : ℚ) : ℝ) + ((p.1.dp.eps : ℚ) : ℝ) ≤ cS + ε'')
    (h0 : 0 ≤ cS + ε'') :
    ∃ (good : List ℚ → Prop) (σ : List (List ℚ) → List ℚ → ℝ) (e c' : ℝ), c' + e ≤ cS + ε'' ∧
      SamplerStage ReplaceOne (fun Y => HKMNScore.lawOf (guardS S) (guardC coinsS) (p, Y))
        good σ e c' := by
  cases hv : TM.valid Cst.dp p
  · refine ⟨fun θ => θ = [], fun _ _ => 0, 0, 0, by simpa using h0, ?_⟩
    have e : (fun Y => HKMNScore.lawOf (guardS S) (guardC coinsS) (p, Y)) =
        fun _ => PMF.pure [] := funext fun Y => guard_law_invalid S coinsS hv Y
    rw [e]
    refine
      { finite := Set.finite_singleton ([] : List ℚ)
        eps_nonneg := le_rfl
        supp := fun Y θ hθ => PMF.pure_apply_of_ne _ _ hθ
        env := fun Y θ hθ => ?_
        sens := fun Y Y' _ θ _ => by simp }
    subst hθ
    have hZ : normZ (fun θ : List ℚ => θ = []) 0 ((fun (_ : List (List ℚ)) (_ : List ℚ) => (0 : ℝ)) Y) = 1 :=
      normZ_singleton
    rw [hZ]
    simp
  · have hvP : ValidP Cst.dp p := of_decide_eq_true hv
    have e : (fun Y => HKMNScore.lawOf (guardS S) (guardC coinsS) (p, Y)) =
        fun Y => HKMNScore.lawOf S coinsS (p, Y) := funext fun Y => guard_law_valid S coinsS hv Y
    rw [e]
    have heps : (deficitScore Cst.dp).eps p = p.1.dp.eps := by
      show (if ValidP Cst.dp p then (Cst.dp p.1).eps else 1 / 4) = _
      simp [hvP]
    have hst := samplerStage_of_concl (deficitScore Cst.dp) S coinsS γ₅ Cp p
      (finite_grid _ (hγ p) _) (by exact_mod_cast (deficitScore_params Cst.dp p).1.le) (hlaw p)
      (fun Y Y' h θ _ => deficitScore_sens Cst.dp p Y Y' h θ)
    refine ⟨_, _, _, _, ?_, hst⟩
    rw [heps]
    exact hb hvP

/-! ### The coin count -/

/-- The sketch rows read only the first `m·d` coins. -/
theorem skRows_canonSk (c : Cst) (l : List Bool) : skRows c (canonSk c l) = skRows c l := by
  unfold skRows rowsOf
  split_ifs
  · rfl
  · congr 1
    funext i
    congr 1
    funext j
    have hlt : (j : ℕ) + c.dp.d * i < c.dp.m * c.dp.d := by
      have h1 : c.dp.d * ((i : ℕ) + 1) ≤ c.dp.d * c.dp.m := Nat.mul_le_mul_left _ i.isLt
      have h2 := j.isLt
      rw [Nat.mul_comm c.dp.m]
      nlinarith
    simp [signAt, canonSk, List.getD_eq_getElem?_getD, hlt]

/-- The finitely many inputs of a given length. -/
theorem finite_inst_len (m : ℕ) : Set.Finite {x : Inst | (encInst x).length = m} :=
  (List.finite_length_eq Bool m).preimage (encInst.injective.injOn)

/-- The largest number of coins read on an input, over the canonical sketches and the indices in
range. -/
def needMax (T : Tune) (solve : Input → Output) (S : (SP Cst × List (List ℚ)) × List Bool → List ℚ)
    (coinsS : SP Cst × List (List ℚ) → ℕ) (x : Inst) : ℕ :=
  ((Finset.univ.image fun r : Fin ((cstOf T x.1 x.2.1 x.2.2.length).dp.m *
      (cstOf T x.1 x.2.1 x.2.2.length).dp.d) → Bool => List.ofFn r) ×ˢ
    (Finset.range ((cstOf T x.1 x.2.1 x.2.2.length).Jc + 1) ×ˢ
      Finset.range ((cstOf T x.1 x.2.1 x.2.2.length).Jf + 1))).sup fun t =>
    (parts T solve S coinsS).need (cstOf T x.1 x.2.1 x.2.2.length) x.1.2.1
      (x.2.2.map ((parts T solve S coinsS).norm (cstOf T x.1 x.2.1 x.2.2.length))) t.1 t.2.1 t.2.2

/-- **The coin count**: the largest `needMax` over the inputs of length `m` (a finite set). -/
def coinsNOf (T : Tune) (solve : Input → Output) (S : (SP Cst × List (List ℚ)) × List Bool → List ℚ)
    (coinsS : SP Cst × List (List ℚ) → ℕ) (m : ℕ) : ℕ :=
  (finite_inst_len m).toFinset.sup (needMax T solve S coinsS)

/-- **`CoinsEnough`** for `coinsNOf`. -/
theorem coinsEnough_parts (T : Tune) (solve : Input → Output)
    (S : (SP Cst × List (List ℚ)) × List Bool → List ℚ) (coinsS : SP Cst × List (List ℚ) → ℕ) :
    (parts T solve S coinsS).CoinsEnough (coinsNOf T solve S coinsS) := by
  intro x _ _ sk j₁ j₂
  set C := parts T solve S coinsS
  set c := cstOf T x.1 x.2.1 x.2.2.length
  set Y := x.2.2.map (C.norm c)
  have hL : C.Lhat c j₁ j₂ = C.Lhat c (min j₁ c.Jc) (min j₂ c.Jf) := by
    show fineGridQ c.h c.del0 (coarseGridQ c.h (min j₁ c.Jc)) (min j₂ c.Jf) =
      fineGridQ c.h c.del0 (coarseGridQ c.h (min (min j₁ c.Jc) c.Jc)) (min (min j₂ c.Jf) c.Jf)
    rw [min_eq_left (min_le_right j₁ c.Jc), min_eq_left (min_le_right j₂ c.Jf)]
  have hS : C.coinsS ((c, sk, C.Lhat c j₁ j₂), Y) =
      C.coinsS ((c, canonSk c sk, C.Lhat c (min j₁ c.Jc) (min j₂ c.Jf)), Y) := by
    show guardC coinsS ((c, skRows c sk, C.Lhat c j₁ j₂), Y) =
      guardC coinsS ((c, skRows c (canonSk c sk), C.Lhat c (min j₁ c.Jc) (min j₂ c.Jf)), Y)
    rw [skRows_canonSk, ← hL]
  have hneed : C.need c x.1.2.1 Y sk j₁ j₂ =
      C.need c x.1.2.1 Y (canonSk c sk) (min j₁ c.Jc) (min j₂ c.Jf) := by
    unfold Parts.need
    rw [hS]
  show C.need c x.1.2.1 Y sk j₁ j₂ ≤ coinsNOf T solve S coinsS (encInst x).length
  rw [hneed]
  calc C.need c x.1.2.1 Y (canonSk c sk) (min j₁ c.Jc) (min j₂ c.Jf)
      ≤ needMax T solve S coinsS x := by
        refine Finset.le_sup (f := fun t : List Bool × ℕ × ℕ => C.need c x.1.2.1 Y t.1 t.2.1 t.2.2)
          (b := (canonSk c sk, min j₁ c.Jc, min j₂ c.Jf)) ?_
        refine Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩,
          Finset.mem_product.2 ⟨Finset.mem_range.2 ?_, Finset.mem_range.2 ?_⟩⟩
        · exact Nat.lt_succ_of_le (min_le_right _ _)
        · exact Nat.lt_succ_of_le (min_le_right _ _)
    _ ≤ coinsNOf T solve S coinsS (encInst x).length :=
        Finset.le_sup ((Set.Finite.mem_toFinset _).2 rfl)

/-! ### Privacy -/

/-- The concrete radius and sampler stage hypotheses for valid public parameters. -/
theorem concrete_stage_hyp (T : Tune) (hT : T.OK) {solve : Input → Output} (hsolve : SolverCorrect solve)
    (S : (SP Cst × List (List ℚ)) × List Bool → List ℚ) (coinsS : SP Cst × List (List ℚ) → ℕ)
    (γ₅ : SP Cst → ℚ) {Cp : ℝ} (hCp : Cp ≤ T.Cp) (hγ : ∀ p, 0 < γ₅ p)
    (hlaw : ∀ (p : SP Cst) (Y : List (List ℚ)),
      (∀ θ ∈ (HKMNScore.lawOf S coinsS (p, Y)).support,
        OnGrid ((deficitScore Cst.dp).dim p) (γ₅ p) θ ∧
          vecOfList ((deficitScore Cst.dp).dim p) θ ∈ (deficitScore Cst.dp).Theta p) ∧
      ∀ θ : List ℚ, OnGrid ((deficitScore Cst.dp).dim p) (γ₅ p) θ →
        vecOfList ((deficitScore Cst.dp).dim p) θ ∈ (deficitScore Cst.dp).Theta p →
        ENNReal.ofReal (Real.exp (-(Cp * (deficitScore Cst.dp).eps p)) *
            (deficitScore Cst.dp).weight p Y θ / (deficitScore Cst.dp).normalizer p Y (γ₅ p)) ≤
          HKMNScore.lawOf S coinsS (p, Y) θ ∧
        HKMNScore.lawOf S coinsS (p, Y) θ ≤ ENNReal.ofReal (Real.exp (Cp * (deficitScore Cst.dp).eps p) *
            (deficitScore Cst.dp).weight p Y θ / (deficitScore Cst.dp).normalizer p Y (γ₅ p)))
    (k d : ℕ) (R ε α β : ℚ) (n ℓ₀ : ℕ)
    (hv : ValidIn T (k, d, R, ε, α, β) n) :
    let C := parts T solve S coinsS
    let c := cstOf T (k, d, R, ε, α, β) ℓ₀ n
    C.Coarse n d c ((ε : ℝ) / 18) ((ε : ℝ) / 32) ((ε : ℝ) / 64) ∧
      C.Fine n d c ((ε : ℝ) / 18) ((ε : ℝ) / 32) ((ε : ℝ) / 64) ∧
        C.Samp c ((T.Cp : ℝ) * ((ε : ℝ) / (8 * ((T.Cp : ℝ) + 1))))
          ((ε : ℝ) / (8 * ((T.Cp : ℝ) + 1))) := by
  let C := parts T solve S coinsS
  set c := cstOf T (k, d, R, ε, α, β) ℓ₀ n with hc
  have hok : CstOK c := cstOK_of_valid T k d R ε α β ℓ₀ n hv
  obtain ⟨-, -, -, hε0, hε1, -, -, hα0, -⟩ := hv
  have hε0' : (0 : ℚ) < ε := hε0
  have hε1' : ε ≤ 1 := hε1
  have hα0' : (0 : ℚ) ≤ α := le_of_lt hα0
  have hh : 0 ≤ c.h := stepQ_nonneg k
  have hδ : 0 ≤ c.del0 := del0Hat_nonneg hT hα0'
  have ha : 0 < c.a := by show 0 < ε / 18; positivity
  have hτ : 0 < c.tau := by show 0 < ε / 32; positivity
  have hζ : 0 < c.zeta := by show 0 < ε / 64; positivity
  have hζ2 : c.zeta ≤ 2 := by show ε / 64 ≤ 2; linarith
  have ea : ((c.a : ℚ) : ℝ) = (ε : ℝ) / 18 := by show ((ε / 18 : ℚ) : ℝ) = _; push_cast; ring
  have eτ : ((c.tau : ℚ) : ℝ) = (ε : ℝ) / 32 := by show ((ε / 32 : ℚ) : ℝ) = _; push_cast; ring
  have eζ : ((c.zeta : ℚ) : ℝ) = (ε : ℝ) / 64 := by show ((ε / 64 : ℚ) : ℝ) = _; push_cast; ring
  have hadj : ∀ X X' : Data n d, QNeighbor X X' → ReplaceOne (C.nrec c X) (C.nrec c X') :=
    fun X X' h => C.nrec_replaceOne c h
  refine ⟨fun sk => ?_, fun sk j₁ => ?_, fun sk j₁ j₂ => ?_⟩
  · have h := radStage_grid hsolve c hok (skRows c sk) (C.nrec c) hadj (coarseGridQ c.h)
      (coarseGridQ_nonneg hh) (coarseGridQ_mono hh) c.Jc (thrc c) c.a c.tau c.zeta ha hτ hζ hζ2
    rw [ea, eτ, eζ] at h
    exact ⟨_, _, _, _, _, h⟩
  · have h := radStage_grid hsolve c hok (skRows c sk) (C.nrec c) hadj
      (fineGridQ c.h c.del0 (coarseGridQ c.h j₁)) (fineGridQ_nonneg hh hδ _)
      (fineGridQ_mono hh hδ _) c.Jf (thrf c) c.a c.tau c.zeta ha hτ hζ hζ2
    rw [ea, eτ, eζ] at h
    exact ⟨_, _, _, _, _, h⟩
  · have heps : ((c.dp.eps : ℚ) : ℝ) = (ε : ℝ) / (8 * ((T.Cp : ℝ) + 1)) := by
      show ((epsS T ε : ℚ) : ℝ) = _
      unfold epsS; push_cast; ring
    have he0 : (0 : ℝ) ≤ (ε : ℝ) / (8 * ((T.Cp : ℝ) + 1)) := by positivity
    exact samp_guard S coinsS γ₅ Cp hγ hlaw (c, skRows c sk, C.Lhat c j₁ j₂)
      (fun _ => by
        show Cp * ((c.dp.eps : ℚ) : ℝ) + ((c.dp.eps : ℚ) : ℝ) ≤ _
        rw [heps]
        nlinarith [mul_le_mul_of_nonneg_right hCp he0])
      (by positivity)

/-- **Privacy of the concrete algorithm.** For absolute constants with `c, C_rob ≥ 0`, a correct
solver, a sampler `(S, coinsS)` with the law clauses of `HKMNScore.Concl` for the deficit score
(grid spacing `γ₅ > 0`, constant `Cp ≤ C_p`), every parameter tuple with `ε ≥ 0`, every `n` and
every `ℓ₀`: the algorithm with the coin count `coinsNOf` is pure `ε`-differentially private under
`QNeighbor`. -/
theorem concrete_dp (T : Tune) (hT : T.OK) {solve : Input → Output} (hsolve : SolverCorrect solve)
    (S : (SP Cst × List (List ℚ)) × List Bool → List ℚ) (coinsS : SP Cst × List (List ℚ) → ℕ)
    (γ₅ : SP Cst → ℚ) {Cp : ℝ} (hCp : Cp ≤ T.Cp) (hγ : ∀ p, 0 < γ₅ p)
    (hlaw : ∀ (p : SP Cst) (Y : List (List ℚ)),
      (∀ θ ∈ (HKMNScore.lawOf S coinsS (p, Y)).support,
        OnGrid ((deficitScore Cst.dp).dim p) (γ₅ p) θ ∧
          vecOfList ((deficitScore Cst.dp).dim p) θ ∈ (deficitScore Cst.dp).Theta p) ∧
      ∀ θ : List ℚ, OnGrid ((deficitScore Cst.dp).dim p) (γ₅ p) θ →
        vecOfList ((deficitScore Cst.dp).dim p) θ ∈ (deficitScore Cst.dp).Theta p →
        ENNReal.ofReal (Real.exp (-(Cp * (deficitScore Cst.dp).eps p)) *
            (deficitScore Cst.dp).weight p Y θ / (deficitScore Cst.dp).normalizer p Y (γ₅ p)) ≤
          HKMNScore.lawOf S coinsS (p, Y) θ ∧
        HKMNScore.lawOf S coinsS (p, Y) θ ≤ ENNReal.ofReal (Real.exp (Cp * (deficitScore Cst.dp).eps p) *
            (deficitScore Cst.dp).weight p Y θ / (deficitScore Cst.dp).normalizer p Y (γ₅ p)))
    (k d : ℕ) (R ε α β : ℚ) (hε : 0 ≤ ε) (n ℓ₀ : ℕ) :
    Cslib.Privacy.DifferentiallyPrivate (QNeighbor (n := n) (d := d))
      (fun X => lawOf (alg (parts T solve S coinsS)) (coinsNOf T solve S coinsS)
        ((k, d, R, ε, α, β), ℓ₀, records X)) ε 0 := by
  set C := parts T solve S coinsS with hC
  have hεR : (0 : ℝ) ≤ ε := by exact_mod_cast hε
  have hCp0 : (0 : ℝ) ≤ (T.Cp : ℝ) := Nat.cast_nonneg _
  refine alg_dp_le C (coinsNOf T solve S coinsS) (coinsEnough_parts T solve S coinsS) k d R ε α β
    n ℓ₀ (a₁ := (ε : ℝ) / 18) (τ₁ := (ε : ℝ) / 32) (ζ₁ := (ε : ℝ) / 64) (a₂ := (ε : ℝ) / 18)
    (τ₂ := (ε : ℝ) / 32) (ζ₂ := (ε : ℝ) / 64)
    (cS := (T.Cp : ℝ) * ((ε : ℝ) / (8 * ((T.Cp : ℝ) + 1))))
    (ε'' := (ε : ℝ) / (8 * ((T.Cp : ℝ) + 1))) ?_ (budget_le hεR hCp0) hεR
  intro hv
  exact concrete_stage_hyp T hT hsolve S coinsS γ₅ hCp hγ hlaw k d R ε α β n ℓ₀
    (of_decide_eq_true hv)

/-- **From `HKMNScore.Concl`.** A sampler for the deficit score with constant `Cp ≤ C_p` gives a
sampler `(S, coinsS)` for which the concrete algorithm is pure `ε`-DP for every parameter tuple with
`ε ≥ 0`, every `n` and every `ℓ₀`. -/
theorem concrete_dp_of_concl (T : Tune) (hT : T.OK) {solve : Input → Output}
    (hsolve : SolverCorrect solve) (encP : SP Cst ↪ List Bool) (encR : List ℚ ↪ List Bool)
    {Cp : ℝ} {F : ℕ} (hCp : Cp ≤ T.Cp) (hcon : (deficitScore Cst.dp).Concl encP encR Cp F) :
    ∃ (S : (SP Cst × List (List ℚ)) × List Bool → List ℚ) (coinsS : SP Cst × List (List ℚ) → ℕ),
      ∀ (k d : ℕ) (R ε α β : ℚ), 0 ≤ ε → ∀ n ℓ₀ : ℕ,
        Cslib.Privacy.DifferentiallyPrivate (QNeighbor (n := n) (d := d))
          (fun X => lawOf (alg (parts T solve S coinsS)) (coinsNOf T solve S coinsS)
            ((k, d, R, ε, α, β), ℓ₀, records X)) ε 0 := by
  obtain ⟨S, coinsS, -, γ₅, -, -, -, hγ, hlaw⟩ := hcon
  exact ⟨S, coinsS, fun k d R ε α β hε n ℓ₀ =>
    concrete_dp T hT hsolve S coinsS γ₅ hCp (fun p => (hγ p).1) hlaw k d R ε α β hε n ℓ₀⟩

end SparseMean.Assembly
