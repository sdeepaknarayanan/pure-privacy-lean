import Solutions.KSWeakRecoveryLawGen
import Solutions.PolyNat
import Solutions.CitedAlgorithms

set_option autoImplicit false

/-!
# Theorem 8.1 from the law-level theorem and explicit cost contracts (layer [C])

Source: STOC 2027 submission 1694, Theorem 8.1 (printed p.60) and Proposition A.23 (printed
p.222), proved in "Proof of Proposition A.23 and Theorem 8.1" (printed pp.250–251) with
Algorithm A.37 (printed p.250).

## The cost layer

The law level is complete: `KSA37.weakRecovery_lawLevel_run_gen` (KSWeakRecoveryLawGen) proves
privacy and utility of the law of the tape function `A37Finite.a37Run` of Algorithm A.37, for every
input `I` meeting `A37OracleSpec pub I` and every finite instance `F` meeting
`A37FiniteSpecOK pub I F`. What is left for Theorem 8.1 is the cost layer [C]: one `RandAlg` whose
output on `encodeGraph G` and a fair tape IS `a37Run` on a prefix of that tape, with every oracle of
the algorithm computed by `PolyBit` maps. This file

1. fixes the public part of the inputs of Algorithm A.37 at every size `n`
   (`inputsAt`: mesh `h_y` (A.39), key cube `K_grid = ⌈(R+1)/h_y⌉`, proposal radius `ℓ` and walk
   length `N` of A.4.5 with `C_mix`), proves `KSA37.ParamsMatch` and `KSField.InputsMatch` for it,
   and fixes the bit layout of the sketch (`sketchEquiv`) and of the cache tapes;
2. states one contract per component, each a `Prop` about an ARBITRARY public bundle
   `pub : A37Public d γ ε` (the skeleton obtains `pub` existentially from the law-level theorem);
3. proves `theorem8_1_of_contracts`: the paper's hypotheses on `d, γ, ε`, the six cited `Prop`s and
   the five contracts give `KSMain.WeakRecoveryAboveKS d γ ε`, unweakened.

## The contracts

| Contract | Owner | Paper | Content |
|---|---|---|---|
| `ContractCertQ` | Codex (package D) | Prop. 8.5, (A.15), A.4.1, pp.67, 223 | a `PolyBit` map `encodeGraph G ↦ encQMat Q_G` |
| `ContractA24` | Claude | Lemma A.24, p.229 | `PolyBit` lower optima `ℓ_V, ℓ_W` and near optimizer `X̄_G` meeting the A.24 spec |
| `ContractA28` | Claude | Lemmas A.26–A.28, pp.231, 233, 236 | the cache field, a `PolyBit` map of (graph, sketch, key, tape), meeting `A28Spec` |
| `ContractEvaluators` | Codex (package E) | Lemmas A.30, A.31, pp.240–241 | rational evaluators and coins meeting `A37FiniteSpecOK` |
| `ContractRun` | Claude | Algorithm A.37, proof of A.23 (running time), pp.250–251 | one `RandAlg` whose run is `List.ofFn (a37Run …)` on a tape prefix |

Packages A (rational arithmetic), B (exact elimination) and C (matrix products and powers) of
Codex are not named inputs: they are used inside the discharges of `ContractCertQ`, `ContractA24`,
`ContractA28` and `ContractRun` (see the docstrings).

## Caveat on cost

`PolyBit` (Solutions/PolyBit.lean) is an inductive class of bit-string maps closed under
composition, case distinction and polynomially bounded iteration. Its equivalence with
polynomial-time Turing machines is the standard simulation argument and is NOT formalized
(Mathlib's `TM2ComputableInPolyTime.comp` is `proof_wanted`). Every cost statement here is a
statement in the `PolyBit`/`RandAlg` model. Output-length bounds of every map are not stated
separately: `PolyBit.length_le` gives a polynomial bound for every `PolyBit` map.

## Design choices (left to the implementation by the paper)

* The cache field of the algorithm is the A.28 estimate on the key cube and the public default
  `0` off it (`clampField`), so that `a37Run`'s use of `Classical.arbitrary` tapes off the cube is
  never computed. Every grid point of `B(0, R+1)` lies in the cube (`mem_keyBoxAt`), so the A.28
  specification transfers (`a28Spec_clamp`).
* The walk length is `N = ⌈C_mix⌉ · ⌈(1 + Rn/ℓ)²(2RL_y + 100n + 10)⌉` (a product of a natural
  constant and a rational ceiling, so it is computable for every real `C_mix`); the proposal radius
  uses `max(n, 1)` in place of `n`, which changes nothing for `n ≥ 1`.
* The sketch is read from `m n²` tape bits in row-major order (`sketchEquiv`); one cache tape is a
  block of `m_T(n)` bits, `m_T` computed in unary by the A.28 contract.
* Sizes `n < n₀(pub)` (including `n = 0`) use the graph-independent first branch of `a37Run`
  (`a37Run_eq_of_lt`); the component specifications are only required for `n ≥ n₀(pub)`.
* The utility size of the final statement is `max(n₀, n₀(pub))`.
-/

open MeasureTheory

namespace PurePrivacy1694.KST81

open PurePrivacy1694.KSA37 PurePrivacy1694KSCertifiedDepth KS1694ActualUsefulGraph
  PurePrivacy1694KSScoreSensitivity KS1694Extension

noncomputable section

/-! ## 1. Encodings -/

section Encodings

/-- A natural number in unary. -/
def unary (n : ℕ) : List Bool := List.replicate n true

/-- The list format of `Codec.list` for an arbitrary element encoder: `[]` is `[false]` and
`a :: l` is `true :: bitPair (e a) (encList e l)`. -/
def encList {α : Type*} (e : α → List Bool) : List α → List Bool
  | [] => [false]
  | a :: l => true :: bitPair (e a) (encList e l)

/-- `Codec.list` encodes with `encList` of its element encoder (bridge to Codex's codecs). -/
theorem listEncode_eq_encList {α : Type*} (c : Codec α) (l : List α) :
    (Codec.list c).encode l = encList c.encode l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [Codec.list_encode_cons, ih]; rfl

/-- A rational vector in the `Codec.list` format with `Cited.encRat` entries (Codex's `vecCodec`). -/
def encQVec {n : ℕ} (y : Fin n → ℚ) : List Bool := encList Cited.encRat (List.ofFn y)

/-- A rational square matrix, row by row, in the format of Codex's `gridCodec` and `encodeRect`. -/
def encQMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : List Bool :=
  encList (encList Cited.encRat) (List.ofFn fun i => List.ofFn (M i))

/-- An integer vector (a cache key), as the rational vector of its entries. -/
def encZVec {n : ℕ} (g : Fin n → ℤ) : List Bool := encQVec fun i => (g i : ℚ)

/-- A tape of pairs of bounded integers (the A.31 Box–Muller tapes), as a list of pairs of binary
naturals. -/
def encNatPairs {k a b : ℕ} (t : Fin k → Fin a × Fin b) : List Bool :=
  (Codec.list (Codec.nat.prod Codec.nat)).encode (List.ofFn fun j => (((t j).1 : ℕ), ((t j).2 : ℕ)))

/-- The bit layout of the sign sketch (A.17): entry `(k, i, j)` is bit `k n² + i n + j`. -/
def sketchEquiv (m n : ℕ) : (Fin m → Fin n → Fin n → Bool) ≃ (Fin (m * (n * n)) → Bool) :=
  ((Equiv.arrowCongr (Equiv.refl (Fin m)) (Equiv.curry (Fin n) (Fin n) Bool).symm).trans
      (Equiv.curry (Fin m) (Fin n × Fin n) Bool).symm).trans
    (Equiv.arrowCongr ((Equiv.prodCongr (Equiv.refl (Fin m)) finProdFinEquiv).trans finProdFinEquiv)
      (Equiv.refl Bool))

/-- The encoding of a sketch: its `m n²` bits in the layout of `sketchEquiv`. -/
def encSketch {m n : ℕ} (T : Fin m → Fin n → Fin n → Bool) : List Bool :=
  List.ofFn (sketchEquiv m n T)

/-- A rational vector as a point of `Cited.E n`. -/
def ratPoint {n : ℕ} (y : Fin n → ℚ) : Cited.E n := WithLp.toLp 2 fun i => (y i : ℝ)

end Encodings

/-! ## 2. The public part of the inputs of Algorithm A.37 -/

section Public

variable {d γ ε : ℝ}

/-- The Lipschitz constant `L_y = α n (R + 2)/σ²` of (A.39), in rationals. -/
def lipQ (pub : A37Public d γ ε) (n : ℕ) : ℚ :=
  pub.prm.α * ((n : ℚ) * ((pub.prm.R : ℚ) + 2) / (pub.prm.σ : ℚ) ^ 2)

/-- The proposal radius `ℓ = min{1/(2(1 + L_y)), R/(10n)}` of A.4.5 (with `max(n, 1)` for `n`). -/
def proposalRadius (pub : A37Public d γ ε) (n : ℕ) : ℚ :=
  min (1 / (2 * (1 + lipQ pub n))) ((pub.prm.R : ℚ) / (10 * max (n : ℚ) 1))

/-- The mesh `h_y = min{1/n, ξ/(64(1 + L_y)n)}` of the cache key (A.39). -/
def mesh (pub : A37Public d γ ε) (n : ℕ) : ℚ :=
  min (1 / (n : ℚ)) (pub.prm.ξ / (64 * (1 + lipQ pub n) * n))

/-- The key-cube bound `K_grid = ⌈(R + 1)/h_y⌉` of A.4.5. -/
def gridBound (pub : A37Public d γ ε) (n : ℕ) : ℕ := ⌈((pub.prm.R : ℚ) + 1) / mesh pub n⌉₊

/-- The rational factor `(1 + Rn/ℓ)²(2RL_y + 100n + 10)` of the walk length (A.41). -/
def walkFactor (pub : A37Public d γ ε) (n : ℕ) : ℚ :=
  (1 + (pub.prm.R : ℚ) * n / proposalRadius pub n) ^ 2 *
    (2 * (pub.prm.R : ℚ) * lipQ pub n + 100 * n + 10)

/-- The walk length `N = ⌈C_mix⌉ · ⌈(1 + Rn/ℓ)²(2RL_y + 100n + 10)⌉` (at least (A.41)). -/
def walkLength (pub : A37Public d γ ε) (n : ℕ) : ℕ := ⌈pub.Cmix⌉₊ * ⌈walkFactor pub n⌉₊

/-- The number of tape bits of the sign sketch (A.17). -/
def sketchBits (pub : A37Public d γ ε) (n : ℕ) : ℕ := KSParams.sketchDim pub.prm.CT n * (n * n)

/-- `L_y ≥ 0`. -/
theorem lipQ_nonneg (pub : A37Public d γ ε) (n : ℕ) : 0 ≤ lipQ pub n := by
  unfold lipQ
  have hα := pub.prm.α_pos
  have hσ : (0 : ℚ) < (pub.prm.σ : ℚ) := by exact_mod_cast pub.prm.one_le_σ
  positivity

/-- `R > 0`. -/
private theorem R_pos' (pub : A37Public d γ ε) : (0 : ℚ) < (pub.prm.R : ℚ) := by
  have := pub.prm.four_le_R
  exact_mod_cast (by omega : 0 < pub.prm.R)

/-- `ℓ > 0`. -/
theorem proposalRadius_pos (pub : A37Public d γ ε) (n : ℕ) : 0 < proposalRadius pub n := by
  have hL := lipQ_nonneg pub n
  have hR := R_pos' pub
  have hm : (0 : ℚ) < max (n : ℚ) 1 := lt_max_of_lt_right one_pos
  exact lt_min (by positivity) (by positivity)

/-- `h_y > 0` for `n ≥ 1`. -/
theorem mesh_pos (pub : A37Public d γ ε) {n : ℕ} (hn : 1 ≤ n) : 0 < mesh pub n := by
  have hL := lipQ_nonneg pub n
  have hξ := pub.prm.ξ_pos
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  exact lt_min (by positivity) (by positivity)

/-- The key cube `{g : |g_i| ≤ K_grid}` of A.4.5. -/
def keyBoxAt (pub : A37Public d γ ε) (n : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(gridBound pub n : ℤ)) (gridBound pub n)

/-- **The inputs of Algorithm A.37 at size `n`** with the public parameters of `pub` and the given
graph-dependent outputs `ℓ_V, ℓ_W` (Lemma A.24) and cache field (Lemma A.28). -/
def inputsAt (pub : A37Public d γ ε) (n : ℕ) {Tp : Type} (lowerV lowerW : KSMain.Graph n → ℚ)
    (field : KSMain.Graph n → SignSketch pub.prm.CT n → (Fin n → ℤ) → Tp → ℝ) :
    A37Inputs n (SignSketch pub.prm.CT n) Tp where
  Δ := pub.prm.Δ
  h := pub.prm.h
  Δ_pos := pub.prm.Δ_pos
  lowerV := lowerV
  lowerW := lowerW
  field := field
  Kgrid := gridBound pub n
  α := (pub.prm.α : ℝ)
  R := (pub.prm.R : ℝ)
  ℓ := (proposalRadius pub n : ℝ)
  hy := (mesh pub n : ℝ)
  Mr := (pub.prm.M : ℝ)
  N := walkLength pub n
  R_pos := by exact_mod_cast R_pos' pub
  ℓ_pos := by exact_mod_cast proposalRadius_pos pub n
  v := (pub.prm.σ : ℝ) ^ 2 / ((pub.prm.α : ℝ) * n)
  Kref := 12 * n
  εa := (pub.prm.εa : ℝ)
  εp := (pub.prm.εp : ℝ)
  s := (pub.prm.s : ℝ)
  ξ := (pub.prm.ξ : ℝ)
  bσ := (pub.prm.bσ : ℝ)
  εp_pos := by exact_mod_cast pub.prm.εa_pos.trans_le pub.prm.εa_le_εp
  s_nonneg := by exact_mod_cast pub.prm.s_pos.le
  ξ_nonneg := by exact_mod_cast pub.prm.ξ_pos.le
  bσ_nonneg := by exact_mod_cast pub.prm.bσ_nonneg

/-- The key cube of `inputsAt` is `keyBoxAt`. -/
theorem inputsAt_keyBox (pub : A37Public d γ ε) (n : ℕ) {Tp : Type}
    (lowerV lowerW : KSMain.Graph n → ℚ)
    (field : KSMain.Graph n → SignSketch pub.prm.CT n → (Fin n → ℤ) → Tp → ℝ) :
    (inputsAt pub n lowerV lowerW field).keyBox = keyBoxAt pub n := rfl

/-- **(A.16), (A.19), (A.20)**: the constants of `inputsAt` are those of `pub`. -/
theorem paramsMatch_inputsAt (pub : A37Public d γ ε) (n : ℕ) {Tp : Type}
    (lowerV lowerW : KSMain.Graph n → ℚ)
    (field : KSMain.Graph n → SignSketch pub.prm.CT n → (Fin n → ℤ) → Tp → ℝ) :
    ParamsMatch pub.prm (inputsAt pub n lowerV lowerW field) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `C·P ≤ ⌈C⌉·⌈P⌉` for `P ≥ 0` given as a rational. -/
private theorem mul_le_ceil_mul_ceil (C : ℝ) (q : ℚ) (hq : 0 ≤ q) :
    C * (q : ℝ) ≤ ((⌈C⌉₊ * ⌈q⌉₊ : ℕ) : ℝ) := by
  have hq' : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h1 : (q : ℝ) ≤ (⌈q⌉₊ : ℝ) := by exact_mod_cast Nat.le_ceil q
  have h2 : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
  have h3 : (0 : ℝ) ≤ (⌈C⌉₊ : ℝ) := Nat.cast_nonneg _
  push_cast
  rcases le_or_gt C 0 with hC | hC
  · have : C * (q : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC hq'
    have : (0 : ℝ) ≤ (⌈C⌉₊ : ℝ) * (⌈q⌉₊ : ℝ) := mul_nonneg h3 (Nat.cast_nonneg _)
    linarith
  · calc C * (q : ℝ) ≤ (⌈C⌉₊ : ℝ) * (q : ℝ) := mul_le_mul_of_nonneg_right h2 hq'
      _ ≤ (⌈C⌉₊ : ℝ) * (⌈q⌉₊ : ℝ) := mul_le_mul_of_nonneg_left h1 h3

/-- `L_y` of `inputsAt` at `σ` is the cast of `lipQ`. -/
theorem Ly_inputsAt (pub : A37Public d γ ε) (n : ℕ) {Tp : Type}
    (lowerV lowerW : KSMain.Graph n → ℚ)
    (field : KSMain.Graph n → SignSketch pub.prm.CT n → (Fin n → ℤ) → Tp → ℝ) :
    KSField.Ly (inputsAt pub n lowerV lowerW field) (pub.prm.σ : ℝ) = (lipQ pub n : ℝ) := by
  simp only [KSField.Ly, inputsAt, lipQ]
  push_cast
  ring

/-- `(R + 1)/h_y ≤ K_grid`. -/
theorem div_mesh_le_gridBound (pub : A37Public d γ ε) (n : ℕ) :
    ((pub.prm.R : ℝ) + 1) / (mesh pub n : ℝ) ≤ (gridBound pub n : ℝ) := by
  have h := Nat.le_ceil (((pub.prm.R : ℚ) + 1) / mesh pub n)
  have h' : ((((pub.prm.R : ℚ) + 1) / mesh pub n : ℚ) : ℝ) ≤
      ((⌈((pub.prm.R : ℚ) + 1) / mesh pub n⌉₊ : ℚ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  exact h'

/-- **(A.19)–(A.21), (A.39), (A.41), (A.53)**: `inputsAt` meets `KSField.InputsMatch` with the
mixing constant `C_mix` of `pub`, for `n ≥ 1`. -/
theorem inputsMatch_inputsAt (pub : A37Public d γ ε) {n : ℕ} (hn : 1 ≤ n) {Tp : Type}
    (lowerV lowerW : KSMain.Graph n → ℚ)
    (field : KSMain.Graph n → SignSketch pub.prm.CT n → (Fin n → ℤ) → Tp → ℝ) :
    KSField.InputsMatch pub.prm (inputsAt pub n lowerV lowerW field) pub.Cmix := by
  have hLy := Ly_inputsAt pub n lowerV lowerW field
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmax : max (n : ℚ) 1 = n := max_eq_left (by exact_mod_cast hn)
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · show (0 : ℝ) < (mesh pub n : ℝ)
    exact_mod_cast mesh_pos pub hn
  · rw [hLy]
    show (mesh pub n : ℝ) ≤ min (1 / (n : ℝ)) ((pub.prm.ξ : ℝ) / (64 * (1 + (lipQ pub n : ℝ)) * n))
    unfold mesh
    push_cast
    exact le_rfl
  · exact div_mesh_le_gridBound pub n
  · rw [hLy]
    show (proposalRadius pub n : ℝ) ≤
      min (1 / (2 * (1 + (lipQ pub n : ℝ)))) ((pub.prm.R : ℝ) / (10 * n))
    unfold proposalRadius
    rw [hmax]
    push_cast
    exact le_rfl
  · rw [hLy]
    show pub.Cmix * (1 + (pub.prm.R : ℝ) * n / (proposalRadius pub n : ℝ)) ^ 2 *
        (2 * (pub.prm.R : ℝ) * (lipQ pub n : ℝ) + 100 * n + 10) ≤ ((walkLength pub n : ℕ) : ℝ)
    have hW : (walkFactor pub n : ℝ) = (1 + (pub.prm.R : ℝ) * n / (proposalRadius pub n : ℝ)) ^ 2 *
        (2 * (pub.prm.R : ℝ) * (lipQ pub n : ℝ) + 100 * n + 10) := by
      unfold walkFactor
      push_cast
      ring
    have hW0 : 0 ≤ walkFactor pub n := by
      unfold walkFactor
      have := lipQ_nonneg pub n
      have := R_pos' pub
      positivity
    rw [mul_assoc, ← hW]
    exact mul_le_ceil_mul_ceil pub.Cmix (walkFactor pub n) hW0

/-- **Every grid point of `B(0, R + 1)` has its key in the key cube** (for `n ≥ 1`). -/
theorem mem_keyBoxAt (pub : A37Public d γ ε) {n : ℕ} (hn : 1 ≤ n) (g : Fin n → ℤ)
    (hg : ‖(WithLp.toLp 2 fun i => (mesh pub n : ℝ) * g i : Cited.E n)‖ ≤ (pub.prm.R : ℝ) + 1) :
    g ∈ keyBoxAt pub n := by
  have hh : (0 : ℝ) < (mesh pub n : ℝ) := by exact_mod_cast mesh_pos pub hn
  rw [keyBoxAt, Fintype.mem_piFinset]
  intro i
  have h1 := PiLp.norm_apply_le (WithLp.toLp 2 fun i => (mesh pub n : ℝ) * g i : Cited.E n) i
  rw [PiLp.toLp_apply, Real.norm_eq_abs, abs_mul, abs_of_pos hh] at h1
  have h3 : |(g i : ℝ)| ≤ ((pub.prm.R : ℝ) + 1) / (mesh pub n : ℝ) := by
    rw [le_div_iff₀ hh]
    linarith
  have h4 := h3.trans (div_mesh_le_gridBound pub n)
  have h5 : |g i| ≤ (gridBound pub n : ℤ) := by
    have : ((|g i| : ℤ) : ℝ) ≤ ((gridBound pub n : ℤ) : ℝ) := by
      rw [Int.cast_abs]
      exact_mod_cast h4
    exact_mod_cast this
  exact Finset.mem_Icc.mpr (abs_le.mp h5)

end Public

/-! ## 3. Outputs of the components -/

section Components

variable {d γ ε : ℝ}

/-- The outputs of Lemma A.24 at every size: the certified lower optima `ℓ_V, ℓ_W` and the
rational near optimizer `X̄_G`. -/
structure A24Outputs where
  /-- The certified lower optimum `ℓ_V(G)` of `V_G`. -/
  lowerV : (n : ℕ) → KSMain.Graph n → ℚ
  /-- The certified lower optimum `ℓ_W(G)` of `W_G`. -/
  lowerW : (n : ℕ) → KSMain.Graph n → ℚ
  /-- The rational near optimizer `X̄_G ∈ 𝒦`. -/
  Xbar : (n : ℕ) → KSMain.Graph n → Matrix (Fin n) (Fin n) ℚ

/-- One `PolyBit` map computes `(ℓ_V(G), ℓ_W(G), X̄_G)` from `encodeGraph G`, for all `n`. -/
def A24Outputs.Computable (o : A24Outputs) : Prop :=
  ∃ f : List Bool → List Bool, PolyBit f ∧ ∀ (n : ℕ) (G : KSMain.Graph n),
    f (KSMain.encodeGraph G) =
      bitPair (Cited.encRat (o.lowerV n G)) (bitPair (Cited.encRat (o.lowerW n G)) (encQMat (o.Xbar n G)))

/-- **The specification of Lemma A.24 at size `n`** (the fields `lowerSpec` and `nearOpt` of
`A37OracleSpec`): `ℓ_V, ℓ_W` are certified lower values of the exact optima of (A.23) with
tolerance `τ = min{Δ/n, h/4}`, and on `C̃` the matrix `X̄_G` lies in `𝒦` with `s_G(X̄_G) ≥ ℓ_V`. -/
def A24Outputs.Spec (pub : A37Public d γ ε) (o : A24Outputs) (n : ℕ) : Prop :=
  (∀ G : KSMain.Graph n,
      CertifiedLower (value (KSGlue.ksGamma pub.K pub.η : ℝ) pub.η (pub.certificate n G))
          (o.lowerV n G) (certificateTolerance n pub.prm.Δ pub.prm.h) ∧
        CertifiedLower
          (cappedValue (KSGlue.ksGamma pub.K pub.η : ℝ) pub.prm.ν pub.η (pub.certificate n G))
          (o.lowerW n G) (certificateTolerance n pub.prm.Δ pub.prm.h)) ∧
    ∀ G : KSMain.Graph n, computedCertified n pub.prm.Δ pub.prm.h (o.lowerV n) (o.lowerW n) G →
      ((o.Xbar n G).map (↑) : Matrix (Fin n) (Fin n) ℝ) ∈
          feasibleSet (KSGlue.ksGamma pub.K pub.η : ℝ) ∧
        (o.lowerV n G : ℝ) ≤
          penalizedScore (pub.η : ℝ) (pub.certificate n G) ((o.Xbar n G).map (↑))

/-- The outputs of Lemma A.28 (with Lemmas A.26, A.27) at every size: the number `m_T(n)` of fair
bits of one cache tape, the rational estimate `L(G, T, g, t)` of `log(C_σ J⁺_{G,T}(h_y g))` on tape
`t`, the normalizing constant `C_σ` of (A.36) and the output bound `W_out`. -/
structure A28Outputs (pub : A37Public d γ ε) where
  /-- Fair bits of one cache tape. -/
  mT : ℕ → ℕ
  /-- The estimate at graph `G`, sketch `T`, grid key `g` and cache tape `t`. -/
  fieldQ : (n : ℕ) → KSMain.Graph n → SignSketch pub.prm.CT n → (Fin n → ℤ) →
    (Fin (mT n) → Bool) → ℚ
  /-- The normalizing constant `C_σ` of (A.36). -/
  Cσ : ℕ → ℝ
  /-- The output bound `W_out`. -/
  Wout : ℕ → ℝ

/-- One `PolyBit` map computes `m_T(n)` in unary from `n` in unary, and one `PolyBit` map computes
the estimate from `(encodeGraph G, sketch, key, tape)` (a randomized algorithm with an explicit
tape of `m_T(n)` fair bits). -/
structure A28Outputs.Computable {pub : A37Public d γ ε} (o : A28Outputs pub) : Prop where
  /-- `m_T(n)` in unary. -/
  tapeBits : ∃ f : List Bool → List Bool, PolyBit f ∧ ∀ n, f (unary n) = unary (o.mT n)
  /-- The estimate. -/
  field : ∃ f : List Bool → List Bool, PolyBit f ∧
    ∀ (n : ℕ) (G : KSMain.Graph n) (T : SignSketch pub.prm.CT n) (g : Fin n → ℤ)
      (t : Fin (o.mT n) → Bool),
      f (bitPair (KSMain.encodeGraph G) (bitPair (encSketch T) (bitPair (encZVec g) (List.ofFn t)))) =
        Cited.encRat (o.fieldQ n G T g t)

/-- The inputs of Algorithm A.37 with the RAW cache field `L(G, T, g, t)` (no default off the key
cube); the A.28 contract is stated for these. -/
abbrev rawInputs (pub : A37Public d γ ε) (a24 : A24Outputs) (o : A28Outputs pub) (n : ℕ) :
    A37Inputs n (SignSketch pub.prm.CT n) (Fin (o.mT n) → Bool) :=
  inputsAt pub n (a24.lowerV n) (a24.lowerW n) fun G T g t => (o.fieldQ n G T g t : ℝ)

/-- The cache field of the algorithm: the A.28 estimate on the key cube, the public default `0`
off it. -/
def clampField (pub : A37Public d γ ε) (n : ℕ) {m : ℕ}
    (fieldQ : KSMain.Graph n → SignSketch pub.prm.CT n → (Fin n → ℤ) → (Fin m → Bool) → ℚ) :
    KSMain.Graph n → SignSketch pub.prm.CT n → (Fin n → ℤ) → (Fin m → Bool) → ℝ :=
  fun G T g t => if g ∈ keyBoxAt pub n then (fieldQ G T g t : ℝ) else 0

/-- **The inputs of Algorithm A.37 run by the final algorithm**: public part of `pub`, Lemma A.24
outputs, and the clamped A.28 cache field. -/
abbrev algInputs (pub : A37Public d γ ε) (a24 : A24Outputs) (o : A28Outputs pub) (n : ℕ) :
    A37Inputs n (SignSketch pub.prm.CT n) (Fin (o.mT n) → Bool) :=
  inputsAt pub n (a24.lowerV n) (a24.lowerW n) (clampField pub n (o.fieldQ n))

/-- The rational evaluators and coins of Lemmas A.30, A.31 at one size `n`: the fields of
`A37Finite` with rational values; the evaluators that `A37Finite` applies to points of `Cited.E n`
or to reals are total real functions that agree with a rational map at rational points. -/
structure RatEvaluators (n : ℕ) where
  /-- Walk tolerance exponent `k_W`. -/
  kW : ℕ
  /-- Precision of the start source. -/
  qR : ℕ
  /-- Box–Muller evaluator of the start source. -/
  approx₀ : GaussTape n qR → Fin n → ℚ
  /-- Radial evaluator of the start source. -/
  ahat₀ : Fin (KSFinite.gridSize qR) → ℚ
  /-- Norm evaluator of the start source. -/
  Dn₀ : Cited.E n → ℝ
  /-- Its rational restriction. -/
  Dn₀Q : (Fin n → ℚ) → ℚ
  /-- Agreement at rational points. -/
  Dn₀_rat : ∀ y, Dn₀ (ratPoint y) = (Dn₀Q y : ℝ)
  /-- Precision of the proposal source. -/
  qℓ : ℕ
  /-- Box–Muller evaluator of the proposal source. -/
  approx : GaussTape n qℓ → Fin n → ℚ
  /-- Radial evaluator of the proposal source. -/
  ahat : Fin (KSFinite.gridSize qℓ) → ℚ
  /-- Norm evaluator of the proposal source. -/
  Dn : Cited.E n → ℝ
  /-- Its rational restriction. -/
  DnQ : (Fin n → ℚ) → ℚ
  /-- Agreement at rational points. -/
  Dn_rat : ∀ y, Dn (ratPoint y) = (DnQ y : ℝ)
  /-- Acceptance coin evaluator. -/
  accEval : ℝ → ℝ → ℝ
  /-- Its rational restriction. -/
  accEvalQ : ℚ → ℚ → ℚ
  /-- Agreement at rational points. -/
  accEval_rat : ∀ L L' : ℚ, accEval L L' = (accEvalQ L L' : ℝ)
  /-- Walk rounding coins. -/
  rProbW : Cited.E n → Fin n → ℝ
  /-- Measurability of the walk rounding coins. -/
  rProbW_meas : Measurable rProbW
  /-- Their rational restriction. -/
  rProbWQ : (Fin n → ℚ) → Fin n → ℚ
  /-- Agreement at rational points. -/
  rProbW_rat : ∀ y i, rProbW (ratPoint y) i = (rProbWQ y i : ℝ)
  /-- Reference tolerance exponent `k_Ref`. -/
  kRef : ℕ
  /-- Gaussian-source exponent `k'`. -/
  kG : ℕ
  /-- Precision of the reference Gaussian source. -/
  qG : ℕ
  /-- Box–Muller evaluator of the reference source. -/
  approxG : GaussTape n qG → Fin n → ℚ
  /-- Evaluation of `√v`. -/
  shat : ℚ
  /-- Reference rounding coins. -/
  rProbRef : Cited.E n → Fin n → ℝ
  /-- Measurability of the reference rounding coins. -/
  rProbRef_meas : Measurable rProbRef
  /-- Their rational restriction. -/
  rProbRefQ : (Fin n → ℚ) → Fin n → ℚ
  /-- Agreement at rational points. -/
  rProbRef_rat : ∀ y i, rProbRef (ratPoint y) i = (rProbRefQ y i : ℝ)
  /-- Bits of the extension coin. -/
  bV : ℕ
  /-- Numerator of the extension coin at a rational depth. -/
  numV : ℚ → ℕ
  /-- Bits of the inner repair coin. -/
  bL : ℕ
  /-- Numerator of the inner repair coin. -/
  numL : ℕ
  /-- Bits of the reference coin. -/
  bR : ℕ
  /-- Numerator of the reference coin. -/
  numR : ℕ

/-- The finite instance of Algorithm A.37 given by rational evaluators. -/
def RatEvaluators.toFinite {n : ℕ} {Sk Tp : Type} (E : RatEvaluators n) (I : A37Inputs n Sk Tp) :
    A37Finite I where
  kW := E.kW
  qR := E.qR
  approx₀ := fun t => ratPoint (E.approx₀ t)
  ahat₀ := fun c => (E.ahat₀ c : ℝ)
  Dn₀ := E.Dn₀
  qℓ := E.qℓ
  approx := fun t => ratPoint (E.approx t)
  ahat := fun c => (E.ahat c : ℝ)
  Dn := E.Dn
  accEval := E.accEval
  rProbW := E.rProbW
  rProbW_meas := E.rProbW_meas
  kRef := E.kRef
  kG := E.kG
  qG := E.qG
  approxG := fun t => ratPoint (E.approxG t)
  shat := (E.shat : ℝ)
  rProbRef := E.rProbRef
  rProbRef_meas := E.rProbRef_meas
  bV := E.bV
  numV := E.numV
  bL := E.bL
  numL := E.numL
  bR := E.bR
  numR := E.numR

/-- **The rational evaluators are computed by `PolyBit` maps, uniformly in `n`**: the precisions
in unary from `n` in unary; each evaluator from `n` in unary and its encoded rational (or tape)
argument; the coin numerators in binary. -/
structure RatEvaluators.Computable (E : (n : ℕ) → RatEvaluators n) : Prop where
  /-- `k_W, q_R, q_ℓ, k_Ref, k_G, q_G, b_V, b_L, b_R` in unary. -/
  precisions : ∃ f : List Bool → List Bool, PolyBit f ∧ ∀ n, f (unary n) =
    encList unary [(E n).kW, (E n).qR, (E n).qℓ, (E n).kRef, (E n).kG, (E n).qG, (E n).bV,
      (E n).bL, (E n).bR]
  /-- The start Box–Muller evaluator. -/
  approx₀ : ∃ f : List Bool → List Bool, PolyBit f ∧ ∀ n (t : GaussTape n (E n).qR),
    f (bitPair (unary n) (encNatPairs t)) = encQVec ((E n).approx₀ t)
  /-- The start radial evaluator. -/
  ahat₀ : ∃ f : List Bool → List Bool, PolyBit f ∧ ∀ n (c : Fin (KSFinite.gridSize (E n).qR)),
    f (bitPair (unary n) (Codec.nat.encode c)) = Cited.encRat ((E n).ahat₀ c)
  /-- The start norm evaluator at rational points. -/
  Dn₀ : ∃ f : List Bool → List Bool, PolyBit f ∧ ∀ n (y : Fin n → ℚ),
    f (bitPair (unary n) (encQVec y)) = Cited.encRat ((E n).Dn₀Q y)
  /-- The proposal Box–Muller evaluator. -/
  approx : ∃ f : List Bool → List Bool, PolyBit f ∧ ∀ n (t : GaussTape n (E n).qℓ),
    f (bitPair (unary n) (encNatPairs t)) = encQVec ((E n).approx t)
  /-- The proposal radial evaluator. -/
  ahat : ∃ f : List Bool → List Bool, PolyBit f ∧ ∀ n (c : Fin (KSFinite.gridSize (E n).qℓ)),
    f (bitPair (unary n) (Codec.nat.encode c)) = Cited.encRat ((E n).ahat c)
  /-- The proposal norm evaluator at rational points. -/
  Dn : ∃ f : List Bool → List Bool, PolyBit f ∧ ∀ n (y : Fin n → ℚ),
    f (bitPair (unary n) (encQVec y)) = Cited.encRat ((E n).DnQ y)
  /-- The acceptance coin at rational arguments. -/
  accEval : ∃ f : List Bool → List Bool, PolyBit f ∧ ∀ n (L L' : ℚ),
    f (bitPair (unary n) (bitPair (Cited.encRat L) (Cited.encRat L'))) =
      Cited.encRat ((E n).accEvalQ L L')
  /-- The walk rounding coins at rational points. -/
  rProbW : ∃ f : List Bool → List Bool, PolyBit f ∧ ∀ n (y : Fin n → ℚ) (i : Fin n),
    f (bitPair (unary n) (bitPair (encQVec y) (Codec.nat.encode i))) =
      Cited.encRat ((E n).rProbWQ y i)
  /-- The reference Box–Muller evaluator. -/
  approxG : ∃ f : List Bool → List Bool, PolyBit f ∧ ∀ n (t : GaussTape n (E n).qG),
    f (bitPair (unary n) (encNatPairs t)) = encQVec ((E n).approxG t)
  /-- The reference rounding coins at rational points. -/
  rProbRef : ∃ f : List Bool → List Bool, PolyBit f ∧ ∀ n (y : Fin n → ℚ) (i : Fin n),
    f (bitPair (unary n) (bitPair (encQVec y) (Codec.nat.encode i))) =
      Cited.encRat ((E n).rProbRefQ y i)
  /-- The extension coin numerator at a rational depth. -/
  numV : ∃ f : List Bool → List Bool, PolyBit f ∧ ∀ n (t : ℚ),
    f (bitPair (unary n) (Cited.encRat t)) = Codec.nat.encode ((E n).numV t)
  /-- `ŝ`, and the numerators of the inner repair and reference coins. -/
  constants : ∃ f : List Bool → List Bool, PolyBit f ∧ ∀ n, f (unary n) =
    bitPair (Cited.encRat (E n).shat)
      (bitPair (Codec.nat.encode (E n).numL) (Codec.nat.encode (E n).numR))

end Components

/-! ## 4. The contracts -/

section Contracts

variable {d γ ε : ℝ}

/-- **Contract D: the certificate matrix `Q_G`** (Proposition 8.5, printed p.67; the rational
certificate (A.15) of A.4.1, printed p.223). Owner: Codex, package D. One `PolyBit` map sends
`encodeGraph G` to `encQMat Q`, where `Q` is the rational matrix whose entries cast to
`pub.certificate n G = certQ B ℓ k t (certK₀ B t) s₀ G` (rational `t`, `s₀`). Met by Codex's
`PolyCertificate.poly_certQ pub.B pub.ℓ pub.k pub.t pub.s₀` with `Q = certQRat …`
(`certQRat_cast`), after rewriting `gridCodec.encode (encodeRect Q) = encQMat Q` with
`listEncode_eq_encList` (twice; `citedCodec.encode = Cited.encRat`). Uses packages A and C. -/
def ContractCertQ (pub : A37Public d γ ε) : Prop :=
  ∃ f : List Bool → List Bool, PolyBit f ∧ ∀ (n : ℕ) (G : KSMain.Graph n),
    ∃ Q : Matrix (Fin n) (Fin n) ℚ,
      (∀ i j, (Q i j : ℝ) = pub.certificate n G i j) ∧ f (KSMain.encodeGraph G) = encQMat Q

/-- **Contract A.24: feasible rational lower optima** (Lemma A.24, printed p.229). Owner: Claude;
to be discharged from `Cited.GLSWeakOptimization` (the lift (A.25), rational `LDLᵀ` separation by
`Elim.eliminate` (package B), weak optimization, contraction to an exactly feasible point), with
`Q_G` supplied by `ContractCertQ`. Content: `PolyBit`-computable `ℓ_V, ℓ_W, X̄_G` meeting the A.24
specification `A24Outputs.Spec` at every `n ≥ n₀(pub)`. -/
def ContractA24 (pub : A37Public d γ ε) : Prop :=
  ContractCertQ pub → ∃ o : A24Outputs, o.Computable ∧ ∀ n, pub.prm.n0 ≤ n → o.Spec pub n

/-- **Contract A.28: the cache field** (Lemma A.28, printed p.236, with the rational localization of
Lemma A.26, printed p.231, and the score and chart evaluation of Lemma A.27, printed p.233). Owner:
Claude; to be discharged from `Cited.LVVolume` (A.28) and `Cited.GLSWeakOptimization` (A.27), with
`Q_G` from `ContractCertQ`, the A.24 outputs and their specification as inputs, and the power method
of A.26 (package C), A.30 `log` enclosures (package E). Content: `PolyBit`-computable tape length
`m_T` and estimate `L(G, T, g, t)`, and for every `n ≥ n₀(pub)` a constant `C_σ > 0` and a bound
`W_out` such that the raw field meets `A37Inputs.A28Spec` for the exact log-integral
`log(C_σ J⁺_{G,T})` of `KSField.componentOf` built from `X̄`, with `ζ = ξ/32` and
`ϑ = ϑ_n = 2^{-20n}/(4 N_grid)`. -/
def ContractA28 (pub : A37Public d γ ε) : Prop :=
  ContractCertQ pub → ∀ a24 : A24Outputs, a24.Computable →
    (∀ n, pub.prm.n0 ≤ n → a24.Spec pub n) →
    ∃ o : A28Outputs pub, o.Computable ∧ ∀ n, pub.prm.n0 ≤ n →
      0 < o.Cσ n ∧
      (rawInputs pub a24 o n).A28Spec
        (KSField.logJOf (pub.prm.β : ℝ) (pub.prm.σ : ℝ) (o.Cσ n)
          (KSField.componentOf pub.prm (pub.certificate n) (a24.Xbar n)))
        (fun T => KSMain.RankTwoRIP (pub.prm.r : ℝ) T) ((pub.prm.ξ : ℝ) / 32)
        (KSField.cacheFailure (rawInputs pub a24 o n)) (o.Wout n)

/-- **Contract E: rational evaluators and dyadic coins** (Lemma A.30, printed p.240; the sources of
Lemma A.31, printed p.241; the precisions of Lemma A.35, printed p.248). Owner: Codex, package E.
Content: a family of rational evaluators computed by `PolyBit` maps (`RatEvaluators.Computable`)
whose finite instance meets `A37FiniteSpecOK` for the public part of `inputsAt` at every
`n ≥ n₀(pub)` (whatever the graph-dependent outputs). Codex's `PolyEval.acceptanceEval`,
`roundingEval`, `bmVectorRat`, `extensionCoin_spec`, `repairCoin_spec`, `referenceCoin_spec` are
pieces of it. Uses package A. -/
def ContractEvaluators (pub : A37Public d γ ε) : Prop :=
  ∃ ev : (n : ℕ) → RatEvaluators n, RatEvaluators.Computable ev ∧
    ∀ n, pub.prm.n0 ≤ n → ∀ {Tp : Type} (lowerV lowerW : KSMain.Graph n → ℚ)
      (field : KSMain.Graph n → SignSketch pub.prm.CT n → (Fin n → ℤ) → Tp → ℝ),
      A37FiniteSpecOK pub (inputsAt pub n lowerV lowerW field) ((ev n).toFinite _)

/-- **Contract Run: Algorithm A.37 as one randomized bit algorithm** (Algorithm A.37, printed p.250;
running-time part of the proof of Proposition A.23, printed p.251). Owner: Claude. Content: for any
`PolyBit`-computable A.24 outputs, A.28 outputs and rational evaluators (no accuracy is assumed),
there is ONE `RandAlg` `A`, uniform in `n`, which on every graph uses at least `bitsA37` fair bits
and whose output on `encodeGraph G` and any tape is `List.ofFn` of `a37Run` (the instance of the
algorithm inputs `algInputs`, sketch layout `sketchEquiv`, cache tapes as raw blocks, cutoff `n₀`
and repair numerator `q₀` of `pub`) on the first `bitsA37` bits of the tape. The public parameters
of `inputsAt` (rationals and `⌈C_mix⌉`) are part of the algorithm. Uses packages A–C. -/
def ContractRun (pub : A37Public d γ ε) : Prop :=
  ∀ (a24 : A24Outputs) (a28 : A28Outputs pub) (ev : (n : ℕ) → RatEvaluators n),
    a24.Computable → a28.Computable → RatEvaluators.Computable ev →
    ∃ A : RandAlg, ∀ (n : ℕ) (G : KSMain.Graph n),
      ((ev n).toFinite (algInputs pub a24 a28 n)).bitsA37 (sketchBits pub n) (a28.mT n) ≤
          A.bits.eval (KSMain.encodeGraph G).length ∧
        ∀ tape : Fin (A.bits.eval (KSMain.encodeGraph G).length) → Bool,
          A.run (KSMain.encodeGraph G) (List.ofFn tape) =
            List.ofFn (((ev n).toFinite (algInputs pub a24 a28 n)).a37Run
              (sketchEquiv (KSParams.sketchDim pub.prm.CT n) n) (Equiv.refl _)
              pub.prm.n0 pub.prm.q0 G (takeBlock _ (List.ofFn tape)))

end Contracts

/-! ## 5. From the contracts to the law-level hypotheses -/

section Bridges

variable {d γ ε : ℝ}

/-- **The clamped cache field meets the A.28 specification of the raw one** (for `n ≥ 1`): every
grid point of `B(0, R + 1)` has its key in the key cube, where the two fields agree, and off the
cube the clamped field is `0 ≤ W_out`. -/
theorem a28Spec_clamp (pub : A37Public d γ ε) (a24 : A24Outputs) (o : A28Outputs pub) {n : ℕ}
    (hn : 1 ≤ n) {logJ : KSMain.Graph n → SignSketch pub.prm.CT n → Cited.E n → ℝ}
    {rip : SignSketch pub.prm.CT n → Prop} {ζ ϑ W : ℝ}
    (h : (rawInputs pub a24 o n).A28Spec logJ rip ζ ϑ W) :
    (algInputs pub a24 o n).A28Spec logJ rip ζ ϑ W := by
  obtain ⟨hb, hacc⟩ := h
  have hW : 0 ≤ W := (abs_nonneg _).trans
    (hb (fun _ => false) (fun _ _ _ => false) (fun _ => 0) (fun _ => false))
  refine ⟨fun G T g t => ?_, fun G hG T hT g hg => ?_⟩
  · show |clampField pub n (o.fieldQ n) G T g t| ≤ W
    unfold clampField
    split_ifs
    · exact hb G T g t
    · simpa using hW
  · have hmem : g ∈ keyBoxAt pub n := mem_keyBoxAt pub hn g hg
    have hacc' := hacc G hG T hT g hg
    have e : ∀ t, clampField pub n (o.fieldQ n) G T g t = (o.fieldQ n G T g t : ℝ) :=
      fun t => if_pos hmem
    show 1 - ϑ ≤ KSMain.eventProb (PMF.uniformOfFintype (Fin (o.mT n) → Bool))
      {t | |clampField pub n (o.fieldQ n) G T g t -
        logJ G T ((rawInputs pub a24 o n).gridPoint g)| ≤ ζ}
    simp only [e]
    exact hacc'

/-- **`A37OracleSpec` for the inputs of the final algorithm** at `n ≥ n₀(pub)`, from the A.24 and
A.28 specifications. -/
def oracleSpecAt (pub : A37Public d γ ε) (a24 : A24Outputs) (o : A28Outputs pub) {n : ℕ}
    (hn : pub.prm.n0 ≤ n) (h24 : a24.Spec pub n)
    (h28 : 0 < o.Cσ n ∧
      (rawInputs pub a24 o n).A28Spec
        (KSField.logJOf (pub.prm.β : ℝ) (pub.prm.σ : ℝ) (o.Cσ n)
          (KSField.componentOf pub.prm (pub.certificate n) (a24.Xbar n)))
        (fun T => KSMain.RankTwoRIP (pub.prm.r : ℝ) T) ((pub.prm.ξ : ℝ) / 32)
        (KSField.cacheFailure (rawInputs pub a24 o n)) (o.Wout n)) :
    A37OracleSpec pub (algInputs pub a24 o n) where
  params := paramsMatch_inputsAt pub n _ _ _
  inputs := inputsMatch_inputsAt pub (le_trans (by have := pub.prm.four_le_n0; omega) hn) _ _ _
  Xbar := a24.Xbar n
  lowerSpec := h24.1
  nearOpt := h24.2
  Cσ := o.Cσ n
  Wout := o.Wout n
  Cσ_pos := h28.1
  logIntegralSpec :=
    a28Spec_clamp pub a24 o (le_trans (by have := pub.prm.four_le_n0; omega) hn) h28.2

/-- Uniform tapes of `T ≥ k` bits restricted to their first `k` bits are uniform on `k` bits. -/
theorem uniform_map_takeBlock {k T : ℕ} (h : k ≤ T) :
    (PMF.uniformOfFintype (Fin T → Bool)).map (fun t => takeBlock k (List.ofFn t)) =
      PMF.uniformOfFintype (Fin k → Bool) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  have e := bitsLaw_add_map k m (fun t => takeBlock k (List.ofFn t))
  have e2 : ∀ b : Fin k → Bool,
      ((bitsLaw m).map fun r => takeBlock k (List.ofFn (Fin.append b r))) = PMF.pure b := by
    intro b
    simp only [List.ofFn_fin_append, takeBlock_ofFn_append]
    exact PMF.map_const _ _
  simp only [e2] at e
  rw [PMF.bind_pure] at e
  exact e

/-- Decoding the `List.ofFn` of a labelling returns it. -/
private theorem decodeLabel_ofFn {n : ℕ} (x : KSMain.Label n) :
    KSMain.decodeLabel n (List.ofFn x) = x := by
  funext i
  simp [KSMain.decodeLabel]

/-- **Law of an algorithm that runs a function on a tape prefix**: if the run on every tape is
`List.ofFn (f (first k bits))` with `k` at most the number of fair bits, the label law is the law of
`f` on `k` uniform bits (the unused suffix of the tape is independent). -/
theorem labelLaw_eq_of_run (A : RandAlg) {n : ℕ} (G : KSMain.Graph n) {k : ℕ}
    (hk : k ≤ A.bits.eval (KSMain.encodeGraph G).length) (f : (Fin k → Bool) → KSMain.Label n)
    (hrun : ∀ tape : Fin (A.bits.eval (KSMain.encodeGraph G).length) → Bool,
      A.run (KSMain.encodeGraph G) (List.ofFn tape) = List.ofFn (f (takeBlock k (List.ofFn tape)))) :
    KSMain.labelLaw A G = (PMF.uniformOfFintype (Fin k → Bool)).map f := by
  unfold KSMain.labelLaw RandAlg.law
  rw [PMF.map_comp]
  have e : (KSMain.decodeLabel n ∘ fun tape : Fin (A.bits.eval (KSMain.encodeGraph G).length) → Bool =>
      A.run (KSMain.encodeGraph G) (List.ofFn tape)) = f ∘ fun t => takeBlock k (List.ofFn t) := by
    funext tape
    simp only [Function.comp_apply, hrun, decodeLabel_ofFn]
  rw [e, ← PMF.map_comp, uniform_map_takeBlock hk]

/-- **Below the size cutoff, `a37Run` does not depend on the graph** (first branch of step 1 of
Algorithm A.37: uniform canonical labels). -/
theorem a37Run_eq_of_lt {n : ℕ} {Sk Tp : Type} [Nonempty Tp] {I : A37Inputs n Sk Tp}
    (F : A37Finite I) {mS mT : ℕ} (eS : Sk ≃ (Fin mS → Bool)) (eT : Tp ≃ (Fin mT → Bool))
    {cutoff : ℕ} (q0 : ℕ) (hn : n < cutoff) (G G' : KSMain.Graph n) :
    F.a37Run eS eT cutoff q0 G = F.a37Run eS eT cutoff q0 G' := by
  funext tape
  unfold A37Finite.a37Run A37Finite.a37Prog finalProg
  rw [if_pos (Or.inr hn), if_pos (Or.inr hn)]

/-- A graph-independent family of laws is pure `ε`-private for every `ε ≥ 0`. -/
theorem pureDP_of_const {X Y : Type*} (adj : X → X → Prop) {ε : ℝ} (hε : 0 ≤ ε)
    (law : X → PMF Y) (h : ∀ x x', law x = law x') : KSMain.PureDP adj ε law := by
  intro x x' _ E
  rw [h x x']
  have h0 : 0 ≤ KSMain.eventProb (law x') E := ENNReal.toReal_nonneg
  have h1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  nlinarith

end Bridges

/-! ## 6. The skeleton theorem -/

section Main

variable {d γ ε : ℝ}

/-- **Theorem 8.1 from the law-level theorem and the cost contracts**: under the hypotheses of
Theorem 8.1 on `d, γ, ε` (printed p.60), the six cited results, and the five contracts (each for
every public bundle `pub`), `KSMain.WeakRecoveryAboveKS d γ ε` holds. -/
theorem theorem8_1_of_contracts (hε : 0 < ε) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hKS : 1 < d * γ ^ 2)
    (hW : KSMain.WalkWitness d γ) (hI : KSMain.BetheHessianInertia d γ)
    (hRIP : KSMain.RandomSignRIP) (hPre : Cited.PrekopaMarginal)
    (hIso : Cited.LV07Isoperimetry) (hMix : Cited.LV07Mixing)
    (hQ : ∀ pub : A37Public d γ ε, ContractCertQ pub)
    (h24 : ∀ pub : A37Public d γ ε, ContractA24 pub)
    (h28 : ∀ pub : A37Public d γ ε, ContractA28 pub)
    (hEv : ∀ pub : A37Public d γ ε, ContractEvaluators pub)
    (hRun : ∀ pub : A37Public d γ ε, ContractRun pub) :
    KSMain.WeakRecoveryAboveKS d γ ε := by
  obtain ⟨pub, c₀, c₁, n₀, hc₀, hc₁, hn₀, hpriv, hutil⟩ :=
    weakRecovery_lawLevel_run_gen hε hγ0 hγ1 hKS hW hI hRIP hPre hIso hMix
  obtain ⟨a24, ha24c, ha24⟩ := h24 pub (hQ pub)
  obtain ⟨a28, ha28c, ha28⟩ := h28 pub (hQ pub) a24 ha24c ha24
  obtain ⟨ev, hevc, hev⟩ := hEv pub
  obtain ⟨A, hA⟩ := hRun pub a24 a28 ev ha24c ha28c hevc
  have hlaw : ∀ (n : ℕ) (G : KSMain.Graph n), KSMain.labelLaw A G =
      (PMF.uniformOfFintype (Fin (((ev n).toFinite (algInputs pub a24 a28 n)).bitsA37
        (sketchBits pub n) (a28.mT n)) → Bool)).map
        (((ev n).toFinite (algInputs pub a24 a28 n)).a37Run
          (sketchEquiv (KSParams.sketchDim pub.prm.CT n) n) (Equiv.refl _)
          pub.prm.n0 pub.prm.q0 G) :=
    fun n G => labelLaw_eq_of_run A G (hA n G).1 _ (hA n G).2
  refine ⟨A, c₀, c₁, max n₀ pub.prm.n0, hc₀, hc₁, ?_, ?_, ?_, ?_⟩
  · exact hn₀.trans (by exact_mod_cast le_max_left n₀ pub.prm.n0)
  · intro n G tape
    rw [(hA n G).2 tape, List.length_ofFn]
  · intro n
    by_cases hn : pub.prm.n0 ≤ n
    · rw [show (fun G : KSMain.Graph n => KSMain.labelLaw A G) = _ from funext (hlaw n)]
      exact hpriv n (algInputs pub a24 a28 n)
        (oracleSpecAt pub a24 a28 hn (ha24 n hn) (ha28 n hn)) _ (hev n hn _ _ _)
        (sketchEquiv (KSParams.sketchDim pub.prm.CT n) n) (Equiv.refl _)
    · refine pureDP_of_const _ hε.le _ (fun G G' => ?_)
      rw [hlaw n G, hlaw n G', a37Run_eq_of_lt _ _ _ _ (not_le.mp hn) G G']
  · intro n hn hev' x hx
    have hn0 : pub.prm.n0 ≤ n := (le_max_right _ _).trans hn
    rw [show (fun G : KSMain.Graph n => KSMain.labelLaw A G) = _ from funext (hlaw n)]
    exact hutil n ((le_max_left _ _).trans hn) hev' x hx (algInputs pub a24 a28 n)
      (oracleSpecAt pub a24 a28 hn0 (ha24 n hn0) (ha28 n hn0)) _ (hev n hn0 _ _ _)
      (sketchEquiv (KSParams.sketchDim pub.prm.CT n) n) (Equiv.refl _)

end Main

end

end PurePrivacy1694.KST81
