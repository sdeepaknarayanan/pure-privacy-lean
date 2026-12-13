module

public import MaxCut.WalkStage
public import MaxCut.RoundFinal
public import MaxCut.ReleaseConcrete
public import MaxCut.SelectConcrete
public import MaxCut.Signs
public import MaxCut.DecoderConcrete
public import MaxCut.Compose

@[expose] public section

/-!
# The algorithm of Theorem 9.1, as a function of the graph and the coins

`alg solve P` is the algorithm, for a solver function `solve` (sos-lean's
`exists_solver_quadratic` provides one) and a parameter record `P n` for each number of vertices.
It reads its coins in stages (`coinsOf`):

1. release the degrees (`relDraw`, `n` blocks), and form rational weights `b` (`weightsOf`);
2. read the signs `ξ` (`signsOf`), `Z = ±1/s` (`signZ`);
3. run the certified grid walk (`walkTab`, `finiteGridLaw`) to a sketch point `v`;
4. decode `v` with one solver call and repair (`decTab`);
5. run `J + 1` independent rounding attempts (`roundAttempt`);
6. select one cut with the rational-base exponential mechanism (`catDraw`, `selProb`).

`lawOf_alg`: the output law is the corresponding bind of the stage laws.
-/

set_option autoImplicit false

open SoS.Solver PurePrivacy1694 PurePrivacy1694.SBMPartial PurePrivacy1694.SBMPartial.Grid
  SBM1694FiniteWalk PurePrivacy1694.SBM

namespace MaxCut

open Classical

/-- The parameters of the algorithm for one number of vertices. -/
structure Par where
  /-- release: bits per vertex, base, and weight precision -/
  qR : ℕ
  w : ℕ
  βR : ℚ
  /-- sketch: `k = s²` coordinates -/
  s : ℕ
  /-- walk: box radius, mesh, inverse temperature, oscillation bound, Taylor terms, start -/
  R : ℚ
  M : ℕ
  lam : ℚ
  Wq : ℚ
  N : ℕ
  /-- score: penalty root and relaxation degree -/
  lp : ℚ
  D : ℕ
  /-- solver accuracies and repair weights: score (1) and decoder (2) -/
  η₁ : ℚ
  γ₁ : ℚ
  θ₁ : ℚ
  η₂ : ℚ
  γ₂ : ℚ
  θ₂ : ℚ
  /-- rounding: bits per draw and depth bits -/
  qr : ℕ
  t : ℕ
  /-- selection: `J + 1` attempts, base, bits -/
  J : ℕ
  βS : ℚ
  qS : ℕ

namespace Par

variable (P : Par)

abbrev k : ℕ := P.s ^ 2

def walkBits : ℕ := rowBits P.k P.M P.lam P.Wq

def walkSteps : ℕ := steps P.k P.M P.lam P.Wq

end Par

variable {n : ℕ}

/-- The start of the walk: the corner of the grid. -/
def startV (k M : ℕ) : Vertex k M := fun _ ↦ 0

/-- The decoded table, from the solver output (the uniform table if the solver gives up). -/
noncomputable def decTab (solve : Input → Output) (P : Par) (Z : Fin P.k → Fin n → Fin n → ℚ)
    (b : Fin n → ℚ) (v : Vertex P.k P.M) : Tab n :=
  match solve (decProblem Z b (pointQ P.R v) P.D, P.η₂, P.γ₂) with
  | some out => repTab P.θ₂ (outTab n P.D out)
  | none => fun S ↦ if S = ∅ then 1 else 0

/-- The coins of each stage. -/
def Par.c₁ (P : Par) (n : ℕ) : ℕ := n * P.qR
def Par.c₂ (P : Par) (n : ℕ) : ℕ := P.k * (n * n)
def Par.c₃ (P : Par) : ℕ := P.walkSteps * P.walkBits
def Par.c₅ (P : Par) (n : ℕ) : ℕ := (P.J + 1) * attemptCoins n P.qr P.t

/-- The number of coins for `n` vertices. -/
def coinsOf (P : Par) (n : ℕ) : ℕ := P.c₁ n + (P.c₂ n + (P.c₃ + (P.c₅ n + P.qS)))

/-- Stage 6: selection, and the output. -/
noncomputable def stage6 (P : Par) (G : SimpleGraph (Fin n)) (cuts : Fin (P.J + 1) → Fin n → Bool)
    (l : List Bool) : List Bool :=
  List.ofFn (cuts (catDraw (Nat.succ_pos P.J) P.qS (selProb P.βS cuts G) (blockOf P.qS l)))

/-- Stage 5: the attempts. -/
noncomputable def stage5 (hn : 0 < n) (P : Par) (T₀ : Tab n) (b : Fin n → ℚ) (l : List Bool) :
    Fin (P.J + 1) → Fin n → Bool :=
  fun j ↦ roundAttempt hn P.qr P.t (seedQ b) T₀
    (List.ofFn (vblocks (P.J + 1) (attemptCoins n P.qr P.t) l j))

/-- Stage 3: the walk. -/
noncomputable def stage3 (solve : Input → Output) (P : Par) (G : SimpleGraph (Fin n))
    (Z : Fin P.k → Fin n → Fin n → ℚ) (b : Fin n → ℚ) (l : List Bool) : Vertex P.k P.M :=
  run (SBM.roundedNeighborStep (q := P.walkBits)
      (walkTab solve G Z b P.lp P.D P.η₁ P.γ₁ P.θ₁ P.R P.lam P.N) directionNext)
    (startV P.k P.M) (toBlocks P.walkBits P.walkSteps l)

/-- The algorithm on `n ≥ 1` vertices, reading exactly `coinsOf P n` coins. -/
noncomputable def algCore (solve : Input → Output) (P : Par) (hn : 0 < n) (G : SimpleGraph (Fin n))
    (l : List Bool) : List Bool :=
  let z := relDraw hn P.qR P.βR G (vblocks n P.qR (l.take (P.c₁ n)))
  let b := weightsOf (3 * n ^ 2 * P.w) z
  let l₂ := l.drop (P.c₁ n)
  let Z := signZ P.s (signsOf P.k n (l₂.take (P.c₂ n)))
  let l₃ := l₂.drop (P.c₂ n)
  let v := stage3 solve P G Z b (l₃.take P.c₃)
  let l₄ := l₃.drop P.c₃
  let T₀ := decTab solve P Z b v
  let cuts := stage5 hn P T₀ b (l₄.take (P.c₅ n))
  stage6 P G cuts (l₄.drop (P.c₅ n))

/-- The number of coins for an input of length `m`: enough for every graph with that encoding. -/
def coinsFn (Pf : ℕ → Par) (m : ℕ) : ℕ := (Finset.range (m + 1)).sup fun n ↦ coinsOf (Pf n) n

/-- **The algorithm.** -/
noncomputable def alg (solve : Input → Output) (Pf : ℕ → Par) (xr : Graph × List Bool) :
    List Bool :=
  if hn : 0 < xr.1.1 then
    algCore solve (Pf xr.1.1) hn xr.1.2 (xr.2.take (coinsOf (Pf xr.1.1) xr.1.1))
  else []

end MaxCut
