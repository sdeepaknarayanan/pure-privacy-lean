import Solutions.KSTheorem81
import Solutions.KSEliminationBound

set_option autoImplicit false

/-!
# Lemma A.24 as a `PolyBit` oracle, from [GLS93, Corollary (4.2.7)] (layer [C])

Source: STOC 2027 submission 1694, Lemma A.24 "Feasible rational lower optima" (printed p.229,
proof pp.229–230), whose proof repeats the argument of Lemma A.13 (printed pp.208–210). The cited
result is M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and Combinatorial
Optimization*, 2nd ed., Springer 1993, Corollary (4.2.7) (printed p.106), stated in this tree as
`Cited.GLSWeakOptimization` (Solutions/CitedAlgorithms.lean).

## Fit check: the instance of `Cited.GLSWeakOptimization` used by the proof of A.24

The bodies are (A.23): `𝒦 = {X ⪰ 0, Tr X = 1, Xᵢᵢ ≤ Γ/n}` (for `V_G`) and
`𝒦 ∩ {X ⪯ (1 - ν) I}` (for `W_G`), with `Γ = 2 + 4K/η`, rational `ν`, and the score
`s_G(X) = ⟨Q_G, X⟩ - (ηn/4) ∑ᵢ Xᵢᵢ²`.

1. **Dimension and coordinates.** The trace-one slice has empty interior among symmetric matrices,
   while [GLS93, (4.2.7)] is stated for convex bodies (compact and full-dimensional, GLS p.53) and
   `Cited.CircumscribedBody` requires a nonempty interior. The paper removes the slice: coordinates
   are the first `n - 1` diagonal entries and the upper off-diagonal entries, `X_nn = 1 - ∑_{i<n} Xᵢᵢ`,
   plus the epigraph scalar `u` (dimension `n(n+1)/2`). This file uses an equivalent full-dimensional
   lift of dimension `N = n²` (`dimA`): coordinates `zᵢⱼ` for all positions, `X(z)ᵢⱼ = (zᵢⱼ + zⱼᵢ)/2`,
   `X(z)_nn = 1 - ∑_{i<n} zᵢᵢ`, `u` stored in the slot of `(n, n)`, and the box `zᵢⱼ - zⱼᵢ ≤ 1` on the
   antisymmetric directions (which carry objective coefficient `0`). Its image in `(X, u)` is the
   paper's body; only the bookkeeping differs (chosen for an explicit row-major index order).
2. **Objective.** `s_G` is not linear. The paper adds `u` with the Schur-complement constraint
   `[[u, diag(X)ᵀ], [diag(X), I]] ⪰ 0` (equivalently `u ≥ ∑ᵢ Xᵢᵢ²`) and `0 ≤ u ≤ 2` (A.25), and
   maximizes the affine function `ℓ_G = ⟨Q_G, X⟩ - (ηn/4) u` (its constant `Q_nn` comes from the trace
   slot; GLS needs a linear `cᵀx`, the constant is added back). Since `η ≥ 0`, `ℓ_G ≤ s_G(X)` on the
   lifted body, with equality at `u = ∑ᵢ Xᵢᵢ² ≤ 1`, so the maxima are `V_G` and `W_G`
   (`objR_le_score`, `objR_liftZ`). Matches.
3. **Radii.** Interior ball: radius `r = 1/(100 n²)` about `c = (I/n, u = 1)`, as in the paper;
   proved here for `n ≥ 4`, `Γ ≥ 2`, `ν ≤ 1/4` (`ball_subset_body`; the paper's margins are
   `(Γ - 1)/n ≥ 1/n` and `1 - ν - 1/n ≥ 1/2`). Outer radius: the paper gives `U = 4n` about `c`, but
   [GLS93, (2.1.16)(b)] (p.53) and `Cited.CircumscribedBody` need `K ⊆ S(0, R)` about the ORIGIN,
   which the paper does not state (`R = U + ‖c‖` works). Here `R = 2N` (`outerR`; every coordinate
   lies in `[-2, 2]`, `coord_bound`). Not a gap.
4. **Encoding.** One family per public bundle: instance `(N, R, name)` with `N` in unary
   (`Cited.instanceCode`), `R = outerR m`, `name = nameCode m b` (cap flag, then `m = n - 1` in
   unary); `Γ, ν` are constants of the oracle. The objective `c = objCoef η m Q` (from the rational
   certificate `Q_G`) and the precision `ε` are the query, as in GLS (2.1.10).
5. **Precision.** WOPT (2.1.10) (p.50) returns `y ∈ S(K, ε)` with `cᵀx ≤ cᵀy + ε` only for
   `x ∈ S(K, -ε)`, with an absolute (unnormalized) error `ε`. The paper's form
   `ℓ_G(p) ≥ max_C ℓ_G - Bε(1 + U/r)` is NOT the literal GLS output; it follows from it by the
   erosion argument written out in Lemma A.13 (printed p.209: shrink an optimizer toward the centre
   by `ε/r`), which needs the interior ball and `B ≥ max{1, ‖ℓ_G‖}`; A.24 cites it as "the form used
   in Lemma A.13". The paper's `B = n(2K + η + 1)` does bound `‖ℓ_G‖` on every graph, because (8.12)
   holds on every graph. This file uses instead `B = ‖objCoef‖₁` (`bOne`), the sup-norm radius `3`
   about `c`, and `ε = r · min{τ, 1}/(20(B + 1))` (`epsA24`); the total loss is `≤ (7/20) τ`
   (`a24_core`). The alternative answer (ii) of WOPT, `S(K, -ε) = ∅`, is impossible since `ε ≤ r`
   (the paper does not mention it; `ε_geom ≤ r_SDP/2` excludes it).
6. **Exact feasibility.** GLS returns only a weakly feasible point (`y ∈ S(K, ε)`), while A.24 needs
   `X̄_G ∈ 𝒦` exactly. The paper contracts `p' = (1 - θ)p + θc`, `θ = ε/(r + ε)`, using the interior
   ball (`contract_mem`). Matches.
7. **Separation oracle.** GLS needs a weak separation oracle (2.1.13) (p.51): answer `y ∈ S(K, δ)` or
   a rational `c` with `‖c‖_∞ = 1` and `cᵀx ≤ cᵀy + δ` on `S(K, -δ)`. The paper supplies a strong one
   (scalar constraints directly; `X ⪰ 0` and `(1 - ν)I - X ⪰ 0` by rational symmetric elimination,
   the witness `v` giving the cut `vᵀM(x, u)v ≥ 0`). After normalization by the rational `‖·‖_∞` a
   strong cut is a valid WSEP answer for every `δ > 0` (`wsep_of_cut`, `sepOracle_valid`); the cut
   direction is nonzero because the centre is feasible. For the Schur block this file uses the
   tangent cut at the query, which is the elimination cut `wᵀMw ≥ 0` with `w = (1, -diag X(y))`.
   Matches.
8. **Uniformity.** `GLSWeakOptimization` gives one `PolyBit` map `opt` for one `PolyBit` map `sep`
   on a whole family; GLS's oracle-polynomial bound holds for each fixed polynomial bounding the
   oracle's answer lengths (GLS (1.2.1), p.26), here `PolyBit.length_le` of `sep`. The A.24 family is
   uniform in `n` (dimension in unary) and the precision has encoding length polynomial in `n`, the
   encoding of `Q_G` and `log(1/τ)`, as in A.24's complexity claim. Matches.

**Verdict.** The transcription `Cited.GLSWeakOptimization` fits the use in the proof of A.24; no
mismatch was found. The paper leaves implicit only the outer radius about the origin (item 3) and
answer (ii) of WOPT (item 5); both are handled here.

## Contents

* `body Γ ν m capped`: the lifted body; `body_circumscribed` (convex, compact, nonempty interior,
  inside `S(0, 2N)`).
* `sepOracle` (a Lean function of the rational query, using `Elim.eliminate` for both
  semidefinite constraints) and `sepOracle_valid` (WSEP for every `δ > 0`).
* `a24_core`: from any valid WOPT answer at precision `epsA24`, the contracted point is exactly in the
  body and its objective is within `τ` of every body point.
* `SepOracleComputable pub`: the `PolyBit` contract of the oracle (`sep`) and of its rational glue
  (`query`: objective and precision; `post`: contraction, exact evaluation, output encoding). The
  glue is needed because the cost layer of this tree has no `PolyBit` rational arithmetic; all three
  fields are to be discharged from Codex's packages A (rational arithmetic) and B (`poly_eliminate`).
* `contractA24_of_GLS : GLSWeakOptimization → (∀ pub, SepOracleComputable pub) → ∀ pub,
  ContractA24 pub`, with `A24Outputs.Spec` proved for every `n ≥ 4` (in particular `n ≥ n₀`); the
  near-optimality `X̄_G ∈ 𝒦`, `s_G(X̄_G) ≥ ℓ_V` holds on every graph, not only on `C̃`.

## Caveat on cost

`PolyBit` (Solutions/PolyBit.lean) is an inductive class of bit-string maps; its equivalence with
polynomial-time Turing machines is the standard simulation argument and is NOT formalized. Every cost
statement here is a statement in the `PolyBit` model.
-/

open MeasureTheory

namespace PurePrivacy1694.KST81

open PurePrivacy1694.KSA37 PurePrivacy1694KSCertifiedDepth KS1694ActualUsefulGraph
  PurePrivacy1694KSScoreSensitivity

/-! All constructions of this file live in the namespace `KST81.A24`. -/

namespace A24

/-! ## 1. Coordinates -/

section Coords

variable {𝕜 : Type*} [Field 𝕜] {m : ℕ}

/-- The dimension `N = n²` of the lifted body for graph size `n = m + 1`. -/
abbrev dimA (m : ℕ) : ℕ := (m + 1) * (m + 1)

/-- The coordinate slot of the matrix position `(i, j)` (row-major). -/
def slot (m : ℕ) (i j : Fin (m + 1)) : Fin (dimA m) := finProdFinEquiv (i, j)

/-- The coordinate at position `(i, j)`. -/
def ent (z : Fin (dimA m) → 𝕜) (i j : Fin (m + 1)) : 𝕜 := z (slot m i j)

/-- The epigraph variable `u`, stored in the slot of `(n, n)`. -/
def uOf (z : Fin (dimA m) → 𝕜) : 𝕜 := ent z (Fin.last m) (Fin.last m)

/-- The linear part of the trace-one matrix of a coordinate vector. -/
def matLin (z : Fin (dimA m) → 𝕜) : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
  Matrix.of fun i j => if i = Fin.last m ∧ j = Fin.last m then
    -∑ k : Fin m, ent z k.castSucc k.castSucc else (ent z i j + ent z j i) / 2

/-- The matrix unit at `(n, n)`. -/
def eLL : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
  Matrix.of fun i j => if i = Fin.last m ∧ j = Fin.last m then 1 else 0

/-- The symmetric trace-one matrix `X(z)` of a coordinate vector. -/
def matOf (z : Fin (dimA m) → 𝕜) : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 := eLL + matLin z

private theorem slot_eq_iff {i j i' j' : Fin (m + 1)} : slot m i j = slot m i' j' ↔ i = i' ∧ j = j' := by
  constructor
  · intro h
    have := finProdFinEquiv.injective h
    exact Prod.mk.inj this
  · rintro ⟨rfl, rfl⟩; rfl

private theorem matLin_apply (z : Fin (dimA m) → 𝕜) (i j : Fin (m + 1)) :
    matLin z i j = if i = Fin.last m ∧ j = Fin.last m then
      -∑ k : Fin m, ent z k.castSucc k.castSucc else (ent z i j + ent z j i) / 2 := rfl

/-- The entries of `X(z)`: `1 - ∑_{k<n} z_kk` at `(n, n)`, `(zᵢⱼ + zⱼᵢ)/2` elsewhere. -/
theorem matOf_apply (z : Fin (dimA m) → 𝕜) (i j : Fin (m + 1)) :
    matOf z i j = if i = Fin.last m ∧ j = Fin.last m then
      1 - ∑ k : Fin m, ent z k.castSucc k.castSucc else (ent z i j + ent z j i) / 2 := by
  simp only [matOf, Matrix.add_apply, eLL, Matrix.of_apply, matLin_apply]
  split_ifs <;> ring

/-- `X(z)` is symmetric. -/
theorem matOf_symm (z : Fin (dimA m) → 𝕜) (i j : Fin (m + 1)) : matOf z j i = matOf z i j := by
  rw [matOf_apply, matOf_apply]
  by_cases h : i = Fin.last m ∧ j = Fin.last m
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · have h' : ¬ (j = Fin.last m ∧ i = Fin.last m) := fun h2 => h ⟨h2.2, h2.1⟩
    rw [if_neg h, if_neg h', add_comm]

private theorem matOf_diag_castSucc [CharZero 𝕜] (z : Fin (dimA m) → 𝕜) (k : Fin m) :
    matOf z k.castSucc k.castSucc = ent z k.castSucc k.castSucc := by
  rw [matOf_apply, if_neg (fun h => Fin.castSucc_ne_last k h.1)]
  exact add_self_div_two _

/-- `X(z)` has trace one. -/
theorem matOf_trace [CharZero 𝕜] (z : Fin (dimA m) → 𝕜) : ∑ i, matOf z i i = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp only [matOf_diag_castSucc]
  rw [matOf_apply, if_pos ⟨rfl, rfl⟩]
  ring

/-- `matLin` as a linear map. -/
def matLinₗ : (Fin (dimA m) → 𝕜) →ₗ[𝕜] Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 where
  toFun := matLin
  map_add' z w := by
    ext i j
    simp only [matLin_apply, Matrix.add_apply, ent, Pi.add_apply, Finset.sum_add_distrib]
    split_ifs <;> ring
  map_smul' a z := by
    ext i j
    simp only [matLin_apply, Matrix.smul_apply, ent, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, ← Finset.mul_sum]
    split_ifs <;> ring

private theorem matLin_add (z w : Fin (dimA m) → 𝕜) : matLin (z + w) = matLin z + matLin w :=
  (matLinₗ (𝕜 := 𝕜) (m := m)).map_add z w

private theorem matLin_smul (a : 𝕜) (z : Fin (dimA m) → 𝕜) : matLin (a • z) = a • matLin z :=
  map_smul (matLinₗ (𝕜 := 𝕜) (m := m)) a z

/-- The coefficient of coordinate `k` in the functional `z ↦ ∑_{ab} W_ab X(z)_ab`. -/
def coef (W : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) (k : Fin (dimA m)) : 𝕜 :=
  ∑ a, ∑ b, W a b * matLin (fun j => if k = j then (1 : 𝕜) else 0) a b

private theorem pair_matLin (W : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) (z : Fin (dimA m) → 𝕜) :
    ∑ a, ∑ b, W a b * matLin z a b = ∑ k, z k * coef W k := by
  have h := LinearMap.pi_apply_eq_sum_univ (matLinₗ (𝕜 := 𝕜) (m := m)) z
  change matLin z = _ at h
  rw [h]
  simp only [matLinₗ, LinearMap.coe_mk, AddHom.coe_mk, coef, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  calc ∑ a, ∑ b, ∑ k, W a b * (z k * matLin (fun j => if k = j then (1 : 𝕜) else 0) a b)
      = ∑ a, ∑ k, ∑ b, z k * (W a b * matLin (fun j => if k = j then (1 : 𝕜) else 0) a b) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ k, ∑ a, ∑ b, z k * (W a b * matLin (fun j => if k = j then (1 : 𝕜) else 0) a b) :=
        Finset.sum_comm

/-- The functional `z ↦ ∑ₐᵦ W_ab X(z)_ab` is affine with constant `W_nn` and coefficients `coef W`. -/
theorem pair_matOf (W : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) (z : Fin (dimA m) → 𝕜) :
    ∑ a, ∑ b, W a b * matOf z a b = W (Fin.last m) (Fin.last m) + ∑ k, z k * coef W k := by
  rw [← pair_matLin]
  simp only [matOf, Matrix.add_apply, mul_add, Finset.sum_add_distrib, eLL, Matrix.of_apply]
  congr 1
  simp only [mul_ite, mul_one, mul_zero, ite_and]
  simp [Finset.sum_ite_eq']

private theorem matOf_combo (a b : 𝕜) (hab : a + b = 1) (z w : Fin (dimA m) → 𝕜) (i j : Fin (m + 1)) :
    matOf (a • z + b • w) i j = a * matOf z i j + b * matOf w i j := by
  simp only [matOf_apply, ent, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  split_ifs
  · linear_combination (-1 : 𝕜) * hab
  · ring

end Coords

/-! ## 2. Rational to real -/

section Cast

variable {m : ℕ}

private theorem matLin_cast (z : Fin (dimA m) → ℚ) (i j : Fin (m + 1)) :
    matLin (Cited.toReal z) i j = ((matLin z i j : ℚ) : ℝ) := by
  simp only [matLin_apply, ent, Cited.toReal]
  split_ifs <;> push_cast <;> rfl

/-- `X(z)` commutes with the cast `ℚ → ℝ`. -/
theorem matOf_cast (z : Fin (dimA m) → ℚ) (i j : Fin (m + 1)) :
    matOf (Cited.toReal z) i j = ((matOf z i j : ℚ) : ℝ) := by
  simp only [matOf_apply, ent, Cited.toReal]
  split_ifs <;> push_cast <;> rfl

/-- `coef` commutes with the cast `ℚ → ℝ`. -/
theorem coef_cast (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ) (k : Fin (dimA m)) :
    coef (W.map ((↑) : ℚ → ℝ)) k = ((coef W k : ℚ) : ℝ) := by
  have e : (fun j => if k = j then (1 : ℝ) else 0) =
      Cited.toReal (fun j => if k = j then (1 : ℚ) else 0) := by
    funext j; simp only [Cited.toReal]; split_ifs <;> simp
  simp only [coef, Matrix.map_apply, e, matLin_cast]
  push_cast
  rfl

end Cast

/-! ## 3. The lifted bodies -/

section Body

variable {m : ℕ}

/-- The quadratic form `∑ᵢ ∑ⱼ xᵢ Mᵢⱼ xⱼ`, in the summation order of `Elim.eliminate_correct`. -/
def qf {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] (M : Matrix (Fin n) (Fin n) 𝕜) (x : Fin n → 𝕜) : 𝕜 :=
  ∑ i, ∑ j, x i * M i j * x j

/-- The cap matrix `(1 - ν) I - X`. -/
def capMat {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] (ν : 𝕜) (X : Matrix (Fin n) (Fin n) 𝕜) :
    Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.of fun i j => (if i = j then 1 - ν else 0) - X i j

/-- **The lifted body of (A.25)** for graph size `n = m + 1`, in the coordinates of `matOf`:
`X(z) ⪰ 0`, `X(z)ᵢᵢ ≤ Γ/n`, `u ≤ 2`, `∑ᵢ X(z)ᵢᵢ² ≤ u`, the box `zᵢⱼ - zⱼᵢ ≤ 1` on the
antisymmetric coordinates, and, when `capped`, `(1 - ν) I - X(z) ⪰ 0`. -/
def body (Γ ν : ℚ) (m : ℕ) (capped : Bool) : Set (Fin (dimA m) → ℝ) :=
  {z | (∀ x, 0 ≤ qf (matOf z) x) ∧ (∀ i, matOf z i i ≤ (Γ : ℝ) / ((m : ℝ) + 1)) ∧
    uOf z ≤ 2 ∧ ∑ i, matOf z i i ^ 2 ≤ uOf z ∧ (∀ i j, ent z i j - ent z j i ≤ 1) ∧
    (capped = true → ∀ x, 0 ≤ qf (capMat (ν : ℝ) (matOf z)) x)}

private theorem qf_combo {n : ℕ} (M M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ)
    (h : ∀ i j, M i j = a * M₁ i j + b * M₂ i j) (x : Fin n → ℝ) :
    qf M x = a * qf M₁ x + b * qf M₂ x := by
  simp only [qf, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h]; ring

private theorem posSemidef_of_qf {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hs : ∀ i j, M j i = M i j)
    (h : ∀ x, 0 ≤ qf M x) : M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · exact Matrix.IsHermitian.ext fun i j => by simp [hs]
  · intro x
    have hx := h x
    simpa [qf, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using hx

private theorem qf_of_posSemidef {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosSemidef)
    (x : Fin n → ℝ) : 0 ≤ qf M x := by
  have hx := hM.dotProduct_mulVec_nonneg x
  simpa [qf, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using hx

/-- **Every point of the body has coordinates of magnitude at most `2`.** -/
theorem coord_bound {Γ ν : ℚ} {b : Bool} {z : Fin (dimA m) → ℝ} (hz : z ∈ body Γ ν m b)
    (k : Fin (dimA m)) : |z k| ≤ 2 := by
  obtain ⟨hpsd, -, hu2, hschur, hbox, -⟩ := hz
  have hX : (matOf z).PosSemidef := posSemidef_of_qf _ (matOf_symm z) hpsd
  have hdiag : ∀ i, 0 ≤ matOf z i i := fun i => hX.diag_nonneg
  have hdiag1 : ∀ i, matOf z i i ≤ 1 := fun i => by
    rw [← matOf_trace z]
    exact Finset.single_le_sum (fun j _ => hdiag j) (Finset.mem_univ i)
  have hent := abs_entry_le_diagonal_cap (matOf z) hX 1 hdiag1
  have hu0 : 0 ≤ uOf z := le_trans (Finset.sum_nonneg fun i _ => sq_nonneg _) hschur
  obtain ⟨⟨i, j⟩, rfl⟩ : ∃ p : Fin (m + 1) × Fin (m + 1), finProdFinEquiv p = k :=
    ⟨finProdFinEquiv.symm k, finProdFinEquiv.apply_symm_apply k⟩
  change |ent z i j| ≤ 2
  by_cases hll : i = Fin.last m ∧ j = Fin.last m
  · obtain ⟨rfl, rfl⟩ := hll
    change |uOf z| ≤ 2
    rw [abs_of_nonneg hu0]; exact hu2
  · have hX' : matOf z i j = (ent z i j + ent z j i) / 2 := by rw [matOf_apply, if_neg hll]
    have h1 := hbox i j
    have h2 := hbox j i
    have h3 := abs_le.mp (hent i j)
    rw [hX'] at h3
    exact abs_le.mpr ⟨by linarith [h3.1], by linarith [h3.2]⟩

/-- The interior point `X = I/n`, `u = 1` of both bodies. -/
def center (m : ℕ) : Fin (dimA m) → ℚ := fun k =>
  if (finProdFinEquiv.symm k).1 = (finProdFinEquiv.symm k).2 then
    (if (finProdFinEquiv.symm k).1 = Fin.last m then 1 else 1 / ((m : ℚ) + 1)) else 0

private theorem ent_center (i j : Fin (m + 1)) :
    ent (center m) i j = if i = j then (if i = Fin.last m then 1 else 1 / ((m : ℚ) + 1)) else 0 := by
  simp only [ent, slot, center, Equiv.symm_apply_apply]

private theorem matOf_center (i j : Fin (m + 1)) :
    matOf (center m) i j = if i = j then 1 / ((m : ℚ) + 1) else 0 := by
  rw [matOf_apply]
  by_cases hll : i = Fin.last m ∧ j = Fin.last m
  · obtain ⟨rfl, rfl⟩ := hll
    simp only [and_self, if_true, ent_center, Fin.castSucc_ne_last, if_false]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (m : ℚ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  · rw [if_neg hll, ent_center, ent_center]
    by_cases hij : i = j
    · subst hij
      have hi : i ≠ Fin.last m := fun h => hll ⟨h, h⟩
      simp [hi]
    · simp [hij, Ne.symm hij]

private theorem uOf_center : uOf (center m) = 1 := by
  simp [uOf, ent_center]

private theorem abs_center_le (k : Fin (dimA m)) : |(center m k : ℝ)| ≤ 1 := by
  have hm : (1 : ℚ) ≤ (m : ℚ) + 1 := by have := (Nat.cast_nonneg m : (0 : ℚ) ≤ m); linarith
  have h : |center m k| ≤ 1 := by
    simp only [center]
    split_ifs
    · simp
    · rw [abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ hm (by positivity)
    · simp
  exact_mod_cast h

/-- The interior radius `r = 1/(100 n²)` of A.24. -/
def rBall (m : ℕ) : ℚ := 1 / (100 * ((m : ℚ) + 1) ^ 2)

private theorem rBall_pos (m : ℕ) : 0 < rBall m := by unfold rBall; positivity

private theorem rBall_le (m : ℕ) : rBall m ≤ 1 / 100 := by
  unfold rBall
  have hm : (1 : ℚ) ≤ ((m : ℚ) + 1) ^ 2 := by
    have : (1 : ℚ) ≤ (m : ℚ) + 1 := by have := (Nat.cast_nonneg m : (0 : ℚ) ≤ m); linarith
    nlinarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- `∑ᵢⱼ g(slot i j) = ∑ₖ g k`. -/
private theorem sum_slot (g : Fin (dimA m) → ℝ) : ∑ i, ∑ j, g (slot m i j) = ∑ k, g k := by
  rw [← Fintype.sum_prod_type']
  exact Equiv.sum_comp finProdFinEquiv g

/-- The Frobenius norm of the linear part is at most `n` times the coordinate norm. -/
private theorem frob_matLin_le (h : Fin (dimA m) → ℝ) :
    ∑ i, ∑ j, matLin h i j ^ 2 ≤ ((m : ℝ) + 1) * ∑ k, h k ^ 2 := by
  set S := ∑ k, h k ^ 2 with hS
  set D := ∑ k : Fin m, ent h k.castSucc k.castSucc with hD
  have hpt : ∀ i j, matLin h i j ^ 2 ≤ ((ent h i j + ent h j i) / 2) ^ 2 +
      (if i = Fin.last m ∧ j = Fin.last m then D ^ 2 else 0) := by
    intro i j
    rw [matLin_apply]
    split_ifs with hll
    · nlinarith [sq_nonneg ((ent h i j + ent h j i) / 2)]
    · simp
  have h1 : ∑ i, ∑ j, ((ent h i j + ent h j i) / 2) ^ 2 ≤ S := by
    have hle : ∀ i j, ((ent h i j + ent h j i) / 2) ^ 2 ≤ (ent h i j ^ 2 + ent h j i ^ 2) / 2 :=
      fun i j => by nlinarith [sq_nonneg (ent h i j - ent h j i)]
    have e1 : ∑ i, ∑ j, ent h i j ^ 2 = S := sum_slot (fun k => h k ^ 2)
    have e2 : ∑ i, ∑ j, ent h j i ^ 2 = S := by rw [Finset.sum_comm]; exact e1
    calc ∑ i, ∑ j, ((ent h i j + ent h j i) / 2) ^ 2
        ≤ ∑ i, ∑ j, (ent h i j ^ 2 + ent h j i ^ 2) / 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hle i j
      _ = ((∑ i, ∑ j, ent h i j ^ 2) + ∑ i, ∑ j, ent h j i ^ 2) / 2 := by
          simp only [Finset.sum_div, ← Finset.sum_add_distrib, add_div]
      _ = S := by rw [e1, e2]; ring
  have h2 : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      (if i = Fin.last m ∧ j = Fin.last m then D ^ 2 else 0) = D ^ 2 := by
    simp [ite_and, Finset.sum_ite_eq']
  have h3 : D ^ 2 ≤ (m : ℝ) * S := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m)))
      (f := fun k => ent h k.castSucc k.castSucc)
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    have hdiag : ∑ k : Fin m, ent h k.castSucc k.castSucc ^ 2 ≤ S := by
      calc ∑ k : Fin m, ent h k.castSucc k.castSucc ^ 2
          ≤ ∑ i : Fin (m + 1), ent h i i ^ 2 := by
            rw [Fin.sum_univ_castSucc]
            exact le_add_of_nonneg_right (sq_nonneg _)
        _ ≤ ∑ i, ∑ j, ent h i j ^ 2 :=
            Finset.sum_le_sum fun i _ =>
              Finset.single_le_sum (f := fun j => ent h i j ^ 2) (fun j _ => sq_nonneg _)
                (Finset.mem_univ i)
        _ = S := sum_slot (fun k => h k ^ 2)
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    calc D ^ 2 ≤ (m : ℝ) * ∑ k : Fin m, ent h k.castSucc k.castSucc ^ 2 := hcs
      _ ≤ (m : ℝ) * S := mul_le_mul_of_nonneg_left hdiag hm0
  calc ∑ i, ∑ j, matLin h i j ^ 2
      ≤ ∑ i, ∑ j, (((ent h i j + ent h j i) / 2) ^ 2 +
          (if i = Fin.last m ∧ j = Fin.last m then D ^ 2 else 0)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
    _ = ∑ i, ∑ j, ((ent h i j + ent h j i) / 2) ^ 2 + D ^ 2 := by
        simp only [Finset.sum_add_distrib, h2]
    _ ≤ S + (m : ℝ) * S := add_le_add h1 h3
    _ = ((m : ℝ) + 1) * S := by ring

/-- Cauchy–Schwarz for a quadratic form: `(xᵀHx)² ≤ ‖H‖_F² ‖x‖⁴`. -/
private theorem qf_sq_le {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    qf H x ^ 2 ≤ (∑ i, ∑ j, H i j ^ 2) * (∑ i, x i ^ 2) ^ 2 := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
    (fun p => H p.1 p.2) (fun p => x p.1 * x p.2)
  simp only [← Finset.univ_product_univ, Finset.sum_product] at h1
  have e1 : qf H x = ∑ i, ∑ j, H i j * (x i * x j) := by
    simp only [qf]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ i, ∑ j, (x i * x j) ^ 2 = (∑ i, x i ^ 2) ^ 2 := by
    rw [sq (∑ i, x i ^ 2), Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e1, ← e2]
  exact h1

/-- **The interior ball (A.24): the Euclidean ball of radius `r = 1/(100 n²)` about the centre lies
in both bodies** (for `n ≥ 4`, `Γ ≥ 2`, `0 ≤ ν ≤ 1/4`). -/
theorem ball_subset_body {Γ ν : ℚ} (hm : 3 ≤ m) (hΓ : 2 ≤ Γ) (hν : ν ≤ 1 / 4)
    (b : Bool) (w : Fin (dimA m) → ℝ)
    (hw : ∑ k, (w k - (center m k : ℝ)) ^ 2 ≤ (rBall m : ℝ) ^ 2) : w ∈ body Γ ν m b := by
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (m : ℝ) + 1 := ⟨_, rfl⟩
  have hn4 : 4 ≤ n := by
    have : (3 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hn0 : 0 < n := by linarith
  have hn256 : 256 ≤ n ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hn4 4
    norm_num at this
    linarith
  obtain ⟨ι, hι⟩ : ∃ ι : ℝ, ι = 1 / n := ⟨_, rfl⟩
  have hιn : n * ι = 1 := by rw [hι]; field_simp
  have hι0 : 0 < ι := by rw [hι]; positivity
  have hι4 : ι ≤ 1 / 4 := by
    rw [hι, div_le_div_iff₀ hn0 (by norm_num)]; linarith
  obtain ⟨h, hh⟩ : ∃ h : Fin (dimA m) → ℝ, h = fun k => w k - (center m k : ℝ) := ⟨_, rfl⟩
  have hwk : ∀ k, w k = (center m k : ℝ) + h k := fun k => by rw [hh]; ring
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ k, h k ^ 2 := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; exact Finset.sum_nonneg fun k _ => sq_nonneg _
  have hSr : 10000 * n ^ 4 * S ≤ 1 := by
    have e : (rBall m : ℝ) = 1 / (100 * n ^ 2) := by rw [hn]; unfold rBall; push_cast; ring
    have hw' : S ≤ (1 / (100 * n ^ 2)) ^ 2 := by
      rw [← e, hS, hh]; exact hw
    rw [div_pow, one_pow, le_div_iff₀ (by positivity)] at hw'
    nlinarith
  have hwfun : w = Cited.toReal (center m) + h := by
    funext k; simp only [Pi.add_apply, Cited.toReal]; exact hwk k
  have hX : ∀ i j, matOf w i j = (if i = j then ι else 0) + matLin h i j := by
    intro i j
    rw [hwfun]
    have e1 : matOf (Cited.toReal (center m) + h) i j =
        matOf (Cited.toReal (center m)) i j + matLin h i j := by
      simp only [matOf, Matrix.add_apply, matLin_add]; ring
    rw [e1, matOf_cast, matOf_center]
    split_ifs
    · rw [hι, hn]; push_cast; ring
    · simp
  obtain ⟨H, hH⟩ : ∃ H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ, H = matLin h := ⟨_, rfl⟩
  rw [← hH] at hX
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = ∑ i, ∑ j, H i j ^ 2 := ⟨_, rfl⟩
  have hFS : F ≤ n * S := by rw [hF, hH, hS, hn]; exact frob_matLin_le h
  have hF4 : 4 * n ^ 2 * F ≤ 1 := by
    have h1 : 4 * n ^ 2 * F ≤ 4 * n ^ 2 * (n * S) :=
      mul_le_mul_of_nonneg_left hFS (by positivity)
    have h3 : 0 < n ^ 3 := by positivity
    have h2 : 4 * n ^ 2 * (n * S) ≤ 10000 * n ^ 4 * S := by
      have e1 : 4 * n ^ 2 * (n * S) = (4 * n ^ 3) * S := by ring
      have e2 : 10000 * n ^ 4 * S = (10000 * n * n ^ 3) * S := by ring
      rw [e1, e2]
      apply mul_le_mul_of_nonneg_right _ hS0
      nlinarith [mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ 10000 * n by linarith) h3.le]
    linarith
  -- the quadratic form of `matOf w`
  have hqf : ∀ x, qf (matOf w) x = ι * ∑ i, x i ^ 2 + qf H x := by
    intro x
    have e : ∀ i j, x i * matOf w i j * x j =
        (if i = j then ι * x i ^ 2 else 0) + x i * H i j * x j := by
      intro i j
      rw [hX]
      split_ifs with hij
      · subst hij; ring
      · ring
    simp only [qf, e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.mul_sum]
  have hqH : ∀ x, (2 * n * qf H x) ^ 2 ≤ (∑ i, x i ^ 2) ^ 2 := by
    intro x
    have hcs := qf_sq_le H x
    rw [← hF] at hcs
    have : (2 * n * qf H x) ^ 2 = 4 * n ^ 2 * qf H x ^ 2 := by ring
    rw [this]
    have hT2 : 0 ≤ (∑ i, x i ^ 2) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℝ) ≤ 4 * n ^ 2),
      mul_le_mul_of_nonneg_right hF4 hT2]
  have hιq : ∀ x, ι * (2 * n * qf H x) = 2 * qf H x := by
    intro x
    rw [show ι * (2 * n * qf H x) = 2 * (n * ι) * qf H x by ring, hιn]; ring
  have hqf_lb : ∀ x, ι / 2 * ∑ i, x i ^ 2 ≤ qf (matOf w) x := by
    intro x
    rw [hqf]
    have hT : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h1 := (abs_le_of_sq_le_sq' (hqH x) hT).1
    have h2 := mul_le_mul_of_nonneg_left h1 hι0.le
    rw [hιq] at h2
    nlinarith
  have hqf_ub : ∀ x, qf (matOf w) x ≤ 3 * ι / 2 * ∑ i, x i ^ 2 := by
    intro x
    rw [hqf]
    have hT : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h1 := (abs_le_of_sq_le_sq' (hqH x) hT).2
    have h2 := mul_le_mul_of_nonneg_left h1 hι0.le
    rw [hιq] at h2
    nlinarith
  -- diagonal entries
  have hdiag : ∀ i, ι / 2 ≤ matOf w i i ∧ matOf w i i ≤ 3 * ι / 2 := by
    intro i
    have hHii : H i i ^ 2 ≤ F := by
      rw [hF]
      calc H i i ^ 2 ≤ ∑ j, H i j ^ 2 :=
            Finset.single_le_sum (f := fun j => H i j ^ 2) (fun j _ => sq_nonneg _)
              (Finset.mem_univ i)
        _ ≤ ∑ i, ∑ j, H i j ^ 2 := Finset.single_le_sum (f := fun i => ∑ j, H i j ^ 2)
              (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have h1 : (2 * n * H i i) ^ 2 ≤ 1 ^ 2 := by
      have : (2 * n * H i i) ^ 2 = 4 * n ^ 2 * H i i ^ 2 := by ring
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left hHii (by positivity : (0 : ℝ) ≤ 4 * n ^ 2)]
    have h2 := abs_le_of_sq_le_sq' h1 zero_le_one
    have h3 : ι * (2 * n * H i i) = 2 * H i i := by
      rw [show ι * (2 * n * H i i) = 2 * (n * ι) * H i i by ring, hιn]; ring
    have e : matOf w i i = ι + H i i := by rw [hX, if_pos rfl]
    have h4 := mul_le_mul_of_nonneg_left h2.2 hι0.le
    have h5 := mul_le_mul_of_nonneg_left h2.1 hι0.le
    rw [h3] at h4 h5
    rw [e]
    constructor <;> nlinarith
  -- the coordinate of `u`
  have hu : 7 / 8 ≤ uOf w ∧ uOf w ≤ 9 / 8 := by
    have hk : h (slot m (Fin.last m) (Fin.last m)) ^ 2 ≤ S := by
      rw [hS]
      exact Finset.single_le_sum (f := fun k => h k ^ 2) (fun k _ => sq_nonneg _)
        (Finset.mem_univ _)
    have h1 : (8 * h (slot m (Fin.last m) (Fin.last m))) ^ 2 ≤ 1 ^ 2 := by
      have : (8 * h (slot m (Fin.last m) (Fin.last m))) ^ 2 =
          64 * h (slot m (Fin.last m) (Fin.last m)) ^ 2 := by ring
      rw [this]
      nlinarith
    have h2 := abs_le_of_sq_le_sq' h1 zero_le_one
    have hc1 : (center m (slot m (Fin.last m) (Fin.last m)) : ℝ) = 1 := by
      have := uOf_center (m := m)
      simp only [uOf, ent] at this
      rw [this]; norm_num
    have e : uOf w = 1 + h (slot m (Fin.last m) (Fin.last m)) := by
      simp only [uOf, ent]; rw [hwk, hc1]
    constructor <;> linarith [h2.1, h2.2]
  refine ⟨fun x => ?_, fun i => ?_, by linarith [hu.2], ?_, fun i j => ?_, fun _ x => ?_⟩
  · have hT : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h1 := hqf_lb x
    have h2 : 0 ≤ ι / 2 * ∑ i, x i ^ 2 := by positivity
    linarith
  · have h1 := (hdiag i).2
    have hΓ' : (2 : ℝ) ≤ Γ := by exact_mod_cast hΓ
    have e : (Γ : ℝ) / ((m : ℝ) + 1) = Γ * ι := by rw [hι, ← hn]; ring
    rw [e]
    nlinarith
  · have htr := matOf_trace w
    have h1 : ∀ i, matOf w i i ^ 2 ≤ 3 * ι / 2 * matOf w i i := fun i => by
      have h2 := hdiag i
      have h0 : 0 ≤ matOf w i i := by linarith [h2.1]
      nlinarith [h2.2]
    calc ∑ i, matOf w i i ^ 2 ≤ ∑ i, 3 * ι / 2 * matOf w i i :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = 3 * ι / 2 := by rw [← Finset.mul_sum, htr, mul_one]
      _ ≤ uOf w := by linarith [hu.1]
  · have hcs : (center m (slot m i j) : ℝ) = center m (slot m j i) := by
      have h1 := ent_center (m := m) i j
      have h2 := ent_center (m := m) j i
      simp only [ent] at h1 h2
      rw [h1, h2]
      by_cases hij : i = j
      · subst hij; rfl
      · simp [hij, Ne.symm hij]
    have e : ent w i j - ent w j i = h (slot m i j) - h (slot m j i) := by
      simp only [ent]; rw [hwk, hwk, hcs]; ring
    rw [e]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : slot m i j ≠ slot m j i := fun h' => hij (slot_eq_iff.mp h').1
      have h2 : h (slot m i j) ^ 2 + h (slot m j i) ^ 2 ≤ S := by
        have := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ {slot m i j, slot m j i}) (f := fun k => h k ^ 2)
          (fun k _ _ => sq_nonneg (h k))
        rw [Finset.sum_pair hne] at this
        rw [hS]; exact this
      have h3 : (h (slot m i j) - h (slot m j i)) ^ 2 ≤ 1 ^ 2 := by
        nlinarith [sq_nonneg (h (slot m i j) + h (slot m j i))]
      exact (abs_le_of_sq_le_sq' h3 zero_le_one).2
  · have hT : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have e2 : ∀ i j, x i * capMat (ν : ℝ) (matOf w) i j * x j =
        (if i = j then (1 - (ν : ℝ)) * x i ^ 2 else 0) - x i * matOf w i j * x j := by
      intro i j
      simp only [capMat, Matrix.of_apply]
      split_ifs with hij
      · subst hij; ring
      · ring
    have e : qf (capMat (ν : ℝ) (matOf w)) x = (1 - (ν : ℝ)) * ∑ i, x i ^ 2 - qf (matOf w) x := by
      simp only [qf, e2, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        Finset.mul_sum]
    rw [e]
    have h1 := hqf_ub x
    have hν' : (ν : ℝ) ≤ 1 / 4 := by
      have h0 := (Rat.cast_le (K := ℝ)).mpr hν
      push_cast at h0
      exact h0
    have h2 : (3 * ι / 2) * ∑ i, x i ^ 2 ≤ (1 - ν) * ∑ i, x i ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ hT
      linarith
    linarith

/-- The centre lies in both bodies. -/
theorem center_mem_body {Γ ν : ℚ} (hm : 3 ≤ m) (hΓ : 2 ≤ Γ) (hν : ν ≤ 1 / 4)
    (b : Bool) : Cited.toReal (center m) ∈ body Γ ν m b := by
  apply ball_subset_body hm hΓ hν b
  have e : ∑ k, (Cited.toReal (center m) k - (center m k : ℝ)) ^ 2 = 0 := by
    simp [Cited.toReal]
  rw [e]
  positivity

end Body

/-! ## 4. The bodies are circumscribed convex bodies -/

section Circumscribed

variable {m : ℕ}

/-- Both bodies are convex. -/
theorem body_convex (Γ ν : ℚ) (b : Bool) : Convex ℝ (body Γ ν m b) := by
  intro z hz w hw a c ha hc hac
  obtain ⟨hz1, hz2, hz3, hz4, hz5, hz6⟩ := hz
  obtain ⟨hw1, hw2, hw3, hw4, hw5, hw6⟩ := hw
  have hM : ∀ i j, matOf (a • z + c • w) i j = a * matOf z i j + c * matOf w i j :=
    matOf_combo a c hac z w
  have hE : ∀ i j, ent (a • z + c • w) i j = a * ent z i j + c * ent w i j := fun i j => rfl
  have hU : uOf (a • z + c • w) = a * uOf z + c * uOf w := rfl
  have hc' : c = 1 - a := by linarith
  refine ⟨fun x => ?_, fun i => ?_, ?_, ?_, fun i j => ?_, fun hb x => ?_⟩
  · rw [qf_combo _ _ _ a c hM x]
    exact add_nonneg (mul_nonneg ha (hz1 x)) (mul_nonneg hc (hw1 x))
  · rw [hM]
    calc a * matOf z i i + c * matOf w i i
        ≤ a * ((Γ : ℝ) / ((m : ℝ) + 1)) + c * ((Γ : ℝ) / ((m : ℝ) + 1)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hz2 i) ha) (mul_le_mul_of_nonneg_left (hw2 i) hc)
      _ = (Γ : ℝ) / ((m : ℝ) + 1) := by rw [← add_mul, hac, one_mul]
  · rw [hU]
    calc a * uOf z + c * uOf w ≤ a * 2 + c * 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hz3 ha) (mul_le_mul_of_nonneg_left hw3 hc)
      _ = 2 := by rw [← add_mul, hac, one_mul]
  · rw [hU]
    have hpt : ∀ i, matOf (a • z + c • w) i i ^ 2 ≤
        a * matOf z i i ^ 2 + c * matOf w i i ^ 2 := by
      intro i
      rw [hM, hc']
      have hb' : 0 ≤ 1 - a := by linarith
      nlinarith [mul_nonneg ha hb', sq_nonneg (matOf z i i - matOf w i i)]
    calc ∑ i, matOf (a • z + c • w) i i ^ 2
        ≤ ∑ i, (a * matOf z i i ^ 2 + c * matOf w i i ^ 2) := Finset.sum_le_sum fun i _ => hpt i
      _ = a * ∑ i, matOf z i i ^ 2 + c * ∑ i, matOf w i i ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ a * uOf z + c * uOf w :=
          add_le_add (mul_le_mul_of_nonneg_left hz4 ha) (mul_le_mul_of_nonneg_left hw4 hc)
  · rw [hE, hE]
    calc a * ent z i j + c * ent w i j - (a * ent z j i + c * ent w j i)
        = a * (ent z i j - ent z j i) + c * (ent w i j - ent w j i) := by ring
      _ ≤ a * 1 + c * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hz5 i j) ha)
            (mul_le_mul_of_nonneg_left (hw5 i j) hc)
      _ = 1 := by rw [← add_mul, hac, one_mul]
  · have hcap : ∀ i j, capMat (ν : ℝ) (matOf (a • z + c • w)) i j =
        a * capMat (ν : ℝ) (matOf z) i j + c * capMat (ν : ℝ) (matOf w) i j := by
      intro i j
      simp only [capMat, Matrix.of_apply]
      rw [hM, hc']
      split_ifs <;> ring
    rw [qf_combo _ _ _ a c hcap x]
    exact add_nonneg (mul_nonneg ha (hz6 hb x)) (mul_nonneg hc (hw6 hb x))

private theorem continuous_matOf_apply (i j : Fin (m + 1)) :
    Continuous fun z : Fin (dimA m) → ℝ => matOf z i j := by
  simp only [matOf_apply, ent]
  split_ifs <;> fun_prop

private theorem continuous_qf_matOf (x : Fin (m + 1) → ℝ) :
    Continuous fun z : Fin (dimA m) → ℝ => qf (matOf z) x :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_const.mul (continuous_matOf_apply i j)).mul continuous_const

private theorem continuous_qf_capMat (ν : ℝ) (x : Fin (m + 1) → ℝ) :
    Continuous fun z : Fin (dimA m) → ℝ => qf (capMat ν (matOf z)) x := by
  simp only [qf, capMat, Matrix.of_apply]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_const.mul (continuous_const.sub (continuous_matOf_apply i j))).mul
      continuous_const

/-- Both bodies are closed. -/
theorem body_closed (Γ ν : ℚ) (b : Bool) : IsClosed (body Γ ν m b) := by
  have h1 : IsClosed {z : Fin (dimA m) → ℝ | ∀ x, 0 ≤ qf (matOf z) x} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_qf_matOf x)
  have h2 : IsClosed {z : Fin (dimA m) → ℝ | ∀ i, matOf z i i ≤ (Γ : ℝ) / ((m : ℝ) + 1)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (continuous_matOf_apply i i) continuous_const
  have hu : Continuous fun z : Fin (dimA m) → ℝ => uOf z := by
    unfold uOf ent; exact continuous_apply _
  have h3 : IsClosed {z : Fin (dimA m) → ℝ | uOf z ≤ 2} := isClosed_le hu continuous_const
  have h4 : IsClosed {z : Fin (dimA m) → ℝ | ∑ i, matOf z i i ^ 2 ≤ uOf z} :=
    isClosed_le (continuous_finsetSum _ fun i _ => (continuous_matOf_apply i i).pow 2) hu
  have h5 : IsClosed {z : Fin (dimA m) → ℝ | ∀ i j, ent z i j - ent z j i ≤ 1} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le ?_ continuous_const
    unfold ent; exact (continuous_apply _).sub (continuous_apply _)
  have h6 : IsClosed {z : Fin (dimA m) → ℝ |
      b = true → ∀ x, 0 ≤ qf (capMat (ν : ℝ) (matOf z)) x} := by
    cases b
    · simp
    · have e : {z : Fin (dimA m) → ℝ | true = true → ∀ x, 0 ≤ qf (capMat (ν : ℝ) (matOf z)) x} =
          ⋂ x, {z | 0 ≤ qf (capMat (ν : ℝ) (matOf z)) x} := by
        ext z; simp
      rw [e]
      exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_qf_capMat _ x)
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

/-- Both bodies are compact. -/
theorem body_isCompact (Γ ν : ℚ) (b : Bool) : IsCompact (body Γ ν m b) := by
  refine Metric.isCompact_of_isClosed_isBounded (body_closed Γ ν b) ?_
  refine (Metric.isBounded_closedBall (x := (0 : Fin (dimA m) → ℝ)) (r := 2)).subset
    fun z hz => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro k
  rw [Real.norm_eq_abs]
  exact coord_bound hz k

private theorem one_le_dimA (m : ℕ) : (1 : ℝ) ≤ (dimA m : ℝ) := by
  have : 1 ≤ dimA m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  exact_mod_cast this

/-- The centre is an interior point of both bodies. -/
theorem center_mem_interior {Γ ν : ℚ} (hm : 3 ≤ m) (hΓ : 2 ≤ Γ)
    (hν : ν ≤ 1 / 4) (b : Bool) : Cited.toReal (center m) ∈ interior (body Γ ν m b) := by
  have hN := one_le_dimA m
  set ρ : ℝ := (rBall m : ℝ) / (dimA m : ℝ) with hρdef
  have hr : (0 : ℝ) < rBall m := by exact_mod_cast rBall_pos m
  have hρ : 0 < ρ := div_pos hr (by linarith)
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset (Metric.ball_mem_nhds _ hρ) fun w hw => ?_
  apply ball_subset_body hm hΓ hν b
  rw [Metric.mem_ball, dist_pi_lt_iff hρ] at hw
  have hk : ∀ k, (w k - (center m k : ℝ)) ^ 2 ≤ ρ ^ 2 := by
    intro k
    have h1 := hw k
    rw [Real.dist_eq] at h1
    have h2 : |w k - (center m k : ℝ)| ≤ ρ := le_of_lt h1
    have h3 := sq_abs (w k - (center m k : ℝ))
    nlinarith [abs_nonneg (w k - (center m k : ℝ))]
  calc ∑ k, (w k - (center m k : ℝ)) ^ 2 ≤ ∑ _k : Fin (dimA m), ρ ^ 2 :=
        Finset.sum_le_sum fun k _ => hk k
    _ = (dimA m : ℝ) * ρ ^ 2 := by simp
    _ = (rBall m : ℝ) ^ 2 / (dimA m : ℝ) := by
        rw [hρdef]; field_simp
    _ ≤ (rBall m : ℝ) ^ 2 := div_le_self (sq_nonneg _) hN

/-- The outer radius `R = 2N` about the origin (coordinates have magnitude at most `2`). -/
def outerR (m : ℕ) : ℚ := 2 * (dimA m : ℚ)

/-- Both bodies lie in the Euclidean ball of radius `outerR m = 2N` about the origin. -/
theorem body_subset_eBall {Γ ν : ℚ} {b : Bool} :
    body Γ ν m b ⊆ Cited.eBall (dimA m) (outerR m) := by
  intro z hz
  have hN := one_le_dimA m
  simp only [Cited.eBall, Cited.eNorm, Set.mem_ofPred_eq]
  rw [outerR, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, Real.sqrt_le_left (by positivity)]
  calc ∑ k, z k ^ 2 ≤ ∑ _k : Fin (dimA m), (2 : ℝ) ^ 2 :=
        Finset.sum_le_sum fun k _ => by
          have h1 := coord_bound hz k
          nlinarith [sq_abs (z k), abs_nonneg (z k)]
    _ = (dimA m : ℝ) * 4 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    _ ≤ (2 * (dimA m : ℝ)) ^ 2 := by nlinarith

/-- **Both bodies are circumscribed convex bodies** in the sense of [GLS93, (2.1.16)] (with the
nonempty interior required by `Cited.CircumscribedBody`), with outer radius `R = 2N`. -/
theorem body_circumscribed {Γ ν : ℚ} (hm : 3 ≤ m) (hΓ : 2 ≤ Γ) (hν : ν ≤ 1 / 4)
    (b : Bool) : Cited.CircumscribedBody (body Γ ν m b) (outerR m) :=
  ⟨body_convex Γ ν b, body_isCompact Γ ν b, ⟨_, center_mem_interior hm hΓ hν b⟩,
    by unfold outerR; positivity, body_subset_eBall⟩

end Circumscribed

/-! ## 5. The family of instances -/

section Family

/-- The name of an instance: the cap flag, then `m` in unary. -/
def nameCode (m : ℕ) (b : Bool) : List Bool := b :: List.replicate m true

/-- **The family of the A.24 bodies** for fixed `Γ, ν`: the instance `(dimA m, R, nameCode m b)`
is `body Γ ν m b` (for every `R`); every other instance is empty. -/
def a24Family (Γ ν : ℚ) : (N : ℕ) → ℚ → List Bool → Set (Fin N → ℝ) := fun N _ name =>
  {z | ∃ (m : ℕ) (b : Bool) (h : dimA m = N), name = nameCode m b ∧
    (fun k => z (Fin.cast h k)) ∈ body Γ ν m b}

/-- The instance `(dimA m, R, nameCode m b)` of the family is `body Γ ν m b`. -/
theorem a24Family_eq (Γ ν : ℚ) (m : ℕ) (R : ℚ) (b : Bool) :
    a24Family Γ ν (dimA m) R (nameCode m b) = body Γ ν m b := by
  ext z
  constructor
  · rintro ⟨m', b', h, hname, hz⟩
    simp only [nameCode, List.cons.injEq] at hname
    obtain ⟨rfl, hrep⟩ := hname
    have e : m = m' := by simpa using congrArg List.length hrep
    subst e
    simpa using hz
  · intro hz
    exact ⟨m, b, rfl, rfl, by simpa using hz⟩

end Family

/-! ## 6. Lifting matrices and the linear objective -/

section Lift

variable {m : ℕ}

/-- The lift of a matrix: its entries, with `u = ∑ᵢ Xᵢᵢ²` in the slot of `(n, n)`. -/
def liftZ (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : Fin (dimA m) → ℝ := fun k =>
  if (finProdFinEquiv.symm k).1 = Fin.last m ∧ (finProdFinEquiv.symm k).2 = Fin.last m then
    ∑ i, X i i ^ 2 else X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

private theorem ent_liftZ (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (i j : Fin (m + 1)) :
    ent (liftZ X) i j = if i = Fin.last m ∧ j = Fin.last m then ∑ i, X i i ^ 2 else X i j := by
  simp only [ent, slot, liftZ, Equiv.symm_apply_apply]

/-- For a symmetric trace-one matrix, `X(liftZ X) = X`. -/
theorem matOf_liftZ (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hs : ∀ i j, X j i = X i j)
    (htr : ∑ i, X i i = 1) : matOf (liftZ X) = X := by
  ext i j
  rw [matOf_apply]
  split_ifs with hll
  · obtain ⟨rfl, rfl⟩ := hll
    have hcs : ∀ k : Fin m, ent (liftZ X) k.castSucc k.castSucc = X k.castSucc k.castSucc :=
      fun k => by rw [ent_liftZ, if_neg (fun h => Fin.castSucc_ne_last k h.1)]
    simp only [hcs]
    rw [Fin.sum_univ_castSucc] at htr
    linarith
  · have hji : ¬ (j = Fin.last m ∧ i = Fin.last m) := fun h => hll ⟨h.2, h.1⟩
    rw [ent_liftZ, ent_liftZ, if_neg hll, if_neg hji, hs]
    ring

private theorem uOf_liftZ (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : uOf (liftZ X) = ∑ i, X i i ^ 2 := by
  simp [uOf, ent_liftZ]

private theorem capMat_eq {n : ℕ} (ν : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    capMat ν X = (1 - ν) • (1 : Matrix (Fin n) (Fin n) ℝ) - X := by
  ext i j
  simp only [capMat, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Matrix.one_apply]
  split_ifs <;> ring

/-- **A body point gives a feasible matrix**: `X(z) ∈ 𝒦`. -/
theorem matOf_mem_feasible {Γ ν : ℚ} {b : Bool} {z : Fin (dimA m) → ℝ}
    (hz : z ∈ body Γ ν m b) : matOf z ∈ feasibleSet (n := m + 1) (Γ : ℝ) := by
  refine ⟨posSemidef_of_qf _ (matOf_symm z) hz.1, matOf_trace z, fun i => ?_⟩
  have := hz.2.1 i
  push_cast
  exact this

/-- **A capped body point gives a capped feasible matrix**: `X(z) ∈ 𝒦 ∩ {X ⪯ (1 - ν) I}`. -/
theorem matOf_mem_capped {Γ ν : ℚ} {z : Fin (dimA m) → ℝ} (hz : z ∈ body Γ ν m true) :
    matOf z ∈ cappedFeasibleSet (n := m + 1) (Γ : ℝ) (ν : ℝ) := by
  refine ⟨matOf_mem_feasible hz, ?_⟩
  rw [← capMat_eq]
  refine posSemidef_of_qf _ (fun i j => ?_) (hz.2.2.2.2.2 rfl)
  simp only [capMat, Matrix.of_apply, matOf_symm z i j, eq_comm (a := j)]

/-- **The lift of a feasible matrix lies in the body.** -/
theorem liftZ_mem {Γ ν : ℚ} {b : Bool} {X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hX : X ∈ feasibleSet (n := m + 1) (Γ : ℝ))
    (hcap : b = true → ((1 - (ν : ℝ)) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) - X).PosSemidef) :
    liftZ X ∈ body Γ ν m b := by
  obtain ⟨hpsd, htr, hdiag⟩ := hX
  have hs : ∀ i j, X j i = X i j := fun i j => by
    have := hpsd.isHermitian.apply i j
    simpa using this
  have htr' : ∑ i, X i i = 1 := htr
  have hM := matOf_liftZ X hs htr'
  have hd0 : ∀ i, 0 ≤ X i i := fun i => hpsd.diag_nonneg
  have hd1 : ∀ i, X i i ≤ 1 := fun i => by
    rw [← htr']; exact Finset.single_le_sum (fun j _ => hd0 j) (Finset.mem_univ i)
  have hsq : ∑ i, X i i ^ 2 ≤ 1 := by
    calc ∑ i, X i i ^ 2 ≤ ∑ i, X i i := Finset.sum_le_sum fun i _ => by
          nlinarith [hd0 i, hd1 i]
      _ = 1 := htr'
  refine ⟨fun x => ?_, fun i => ?_, ?_, ?_, fun i j => ?_, fun hb x => ?_⟩
  · rw [hM]; exact qf_of_posSemidef X hpsd x
  · rw [hM]
    have := hdiag i
    push_cast at this
    exact this
  · rw [uOf_liftZ]; linarith
  · rw [uOf_liftZ, hM]
  · rw [ent_liftZ, ent_liftZ]
    by_cases hll : i = Fin.last m ∧ j = Fin.last m
    · obtain ⟨rfl, rfl⟩ := hll; simp
    · have hji : ¬ (j = Fin.last m ∧ i = Fin.last m) := fun h => hll ⟨h.2, h.1⟩
      rw [if_neg hll, if_neg hji, hs]; simp
  · rw [hM, capMat_eq]; exact qf_of_posSemidef _ (hcap hb) x

/-- The coefficient vector of the linear objective `ℓ_G(z) = ⟨Q, X(z)⟩ - (ηn/4) u` of (A.25)
(its constant term is `Q_nn`). -/
def objCoef (η : ℚ) (m : ℕ) (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ) : Fin (dimA m) → ℚ :=
  fun k => coef Q k - (if k = slot m (Fin.last m) (Fin.last m) then η * ((m : ℚ) + 1) / 4 else 0)

/-- The objective `ℓ_G(z) = Q_nn + objCoefᵀ z` at a real point. -/
def objR (η : ℚ) (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ) (z : Fin (dimA m) → ℝ) : ℝ :=
  (Q (Fin.last m) (Fin.last m) : ℝ) + Cited.pairing (objCoef η m Q) z

/-- The linear objective is `⟨Q, X(z)⟩ - (ηn/4) u`. -/
theorem objR_eq (η : ℚ) (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ) (z : Fin (dimA m) → ℝ) :
    objR η Q z = matrixPairing (Q.map ((↑) : ℚ → ℝ)) (matOf z) -
      (η : ℝ) * ((m + 1 : ℕ) : ℝ) / 4 * uOf z := by
  have h1 : ∀ k, ((objCoef η m Q k : ℚ) : ℝ) * z k = z k * ((coef Q k : ℚ) : ℝ) -
      (if k = slot m (Fin.last m) (Fin.last m) then (η : ℝ) * ((m : ℝ) + 1) / 4 * z k else 0) := by
    intro k
    simp only [objCoef]
    split_ifs <;> push_cast <;> ring
  have h2 : matrixPairing (Q.map ((↑) : ℚ → ℝ)) (matOf z) =
      (Q (Fin.last m) (Fin.last m) : ℝ) + ∑ k, z k * ((coef Q k : ℚ) : ℝ) := by
    simp only [matrixPairing]
    rw [pair_matOf]
    simp only [Matrix.map_apply, coef_cast]
  rw [h2]
  simp only [objR, Cited.pairing, h1, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, uOf, ent]
  push_cast
  ring

/-- On the body the linear objective is at most the penalized score of `X(z)`. -/
theorem objR_le_score {Γ ν η : ℚ} (hη : 0 ≤ η) {b : Bool} (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ)
    {z : Fin (dimA m) → ℝ} (hz : z ∈ body Γ ν m b) :
    objR η Q z ≤ penalizedScore (η : ℝ) (Q.map ((↑) : ℚ → ℝ)) (matOf z) := by
  rw [objR_eq, penalizedScore]
  have h1 := hz.2.2.2.1
  have h2 : (0 : ℝ) ≤ (η : ℝ) * ((m + 1 : ℕ) : ℝ) / 4 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h2]

/-- At the lift of a feasible matrix the linear objective equals the penalized score. -/
theorem objR_liftZ (η : ℚ) (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ)
    (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hs : ∀ i j, X j i = X i j) (htr : ∑ i, X i i = 1) :
    objR η Q (liftZ X) = penalizedScore (η : ℝ) (Q.map ((↑) : ℚ → ℝ)) X := by
  rw [objR_eq, penalizedScore, matOf_liftZ X hs htr, uOf_liftZ]

end Lift

/-! ## 7. The separation oracle -/

section Oracle

variable {m : ℕ}

/-- The sup norm of a rational vector (`0` in dimension `0`). -/
def supNormQ {N : ℕ} (c : Fin N → ℚ) : ℚ :=
  if h : (Finset.univ : Finset (Fin N)).Nonempty then Finset.univ.sup' h (fun k => |c k|) else 0

/-- The normalization `c / ‖c‖_∞` of a separating direction (GLS (2.1.13) requires `‖c‖_∞ = 1`). -/
def normalizeQ {N : ℕ} (c : Fin N → ℚ) : Fin N → ℚ := fun k => c k / supNormQ c

private theorem normalizeQ_spec {N : ℕ} (c : Fin N → ℚ) (hc : c ≠ 0) :
    ((∀ i, |normalizeQ c i| ≤ 1) ∧ ∃ i, |normalizeQ c i| = 1) ∧ 0 < supNormQ c := by
  obtain ⟨k, hk⟩ : ∃ k, c k ≠ 0 := by
    by_contra h
    push Not at h
    exact hc (funext h)
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨k, Finset.mem_univ k⟩
  have hM : supNormQ c = Finset.univ.sup' hne (fun k => |c k|) := dif_pos hne
  have hle : ∀ i, |c i| ≤ supNormQ c := fun i => by
    rw [hM]; exact Finset.le_sup' (fun k => |c k|) (Finset.mem_univ i)
  have hpos : 0 < supNormQ c := lt_of_lt_of_le (abs_pos.mpr hk) (hle k)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' hne (fun k => |c k|)
  refine ⟨⟨fun i => ?_, j, ?_⟩, hpos⟩
  · simp only [normalizeQ, abs_div, abs_of_pos hpos]
    exact div_le_one_of_le₀ (hle i) hpos.le
  · simp only [normalizeQ, abs_div, abs_of_pos hpos]
    rw [hM, hj]
    exact div_self (by rw [← hj, ← hM]; exact hpos.ne')

/-- A valid cut for the body `K` at the query `y`: an affine function `z ↦ αᵀz + β`, nonnegative
on `K` and negative at `y`. -/
def CutValid {N : ℕ} (K : Set (Fin N → ℝ)) (y : Fin N → ℚ) (αβ : (Fin N → ℚ) × ℚ) : Prop :=
  (∀ x ∈ K, 0 ≤ Cited.pairing αβ.1 x + αβ.2) ∧ Cited.pairing αβ.1 (Cited.toReal y) + αβ.2 < 0

private theorem eNorm_sub_self {N : ℕ} (x : Fin N → ℝ) : Cited.eNorm (x - x) = 0 := by
  simp [Cited.eNorm]

private theorem mem_of_innerNbhd {N : ℕ} {K : Set (Fin N → ℝ)} {δ : ℝ} (hδ : 0 ≤ δ)
    {x : Fin N → ℝ} (hx : x ∈ Cited.innerNbhd K δ) : x ∈ K :=
  hx x (by rw [eNorm_sub_self]; exact hδ)

private theorem pairing_sub {N : ℕ} (c c' : Fin N → ℚ) (x : Fin N → ℝ) :
    Cited.pairing (c - c') x = Cited.pairing c x - Cited.pairing c' x := by
  simp only [Cited.pairing, Pi.sub_apply, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]

private theorem pairing_neg {N : ℕ} (c : Fin N → ℚ) (x : Fin N → ℝ) :
    Cited.pairing (-c) x = -Cited.pairing c x := by
  simp only [Cited.pairing, Pi.neg_apply, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]

/-- The unit vector `e_k`. -/
def unitQ {N : ℕ} (k : Fin N) : Fin N → ℚ := fun j => if j = k then 1 else 0

private theorem pairing_unitQ {N : ℕ} (k : Fin N) (x : Fin N → ℝ) :
    Cited.pairing (unitQ k) x = x k := by
  simp only [Cited.pairing, unitQ]
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ k) h)]
  simp

/-- **A valid cut gives a valid weak separation answer** (GLS (2.1.13)(ii)) after normalization;
it is even a strong separation. -/
theorem wsep_of_cut {N : ℕ} {K : Set (Fin N → ℝ)} (hK : K.Nonempty) (y : Fin N → ℚ) (δ : ℚ)
    (hδ : 0 ≤ δ) (αβ : (Fin N → ℚ) × ℚ) (h : CutValid K y αβ) :
    Cited.WSEPValid K y δ (some (normalizeQ (-αβ.1))) := by
  obtain ⟨x0, hx0⟩ := hK
  have hα : -αβ.1 ≠ 0 := by
    intro h0
    have hz : αβ.1 = 0 := neg_eq_zero.mp h0
    have h1 := h.1 x0 hx0
    have h2 := h.2
    simp only [Cited.pairing, hz, Pi.zero_apply, Rat.cast_zero, zero_mul, Finset.sum_const_zero,
      zero_add] at h1 h2
    linarith
  obtain ⟨hnorm, hpos⟩ := normalizeQ_spec _ hα
  refine ⟨hnorm, fun x hx => ?_⟩
  have hxK := mem_of_innerNbhd (by exact_mod_cast hδ) hx
  have h1 := h.1 x hxK
  have h2 := h.2
  have key : ∀ v : Fin N → ℝ, Cited.pairing (normalizeQ (-αβ.1)) v =
      -(Cited.pairing αβ.1 v) / (supNormQ (-αβ.1) : ℝ) := by
    intro v
    simp only [Cited.pairing, normalizeQ, Pi.neg_apply]
    push_cast
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [key, key]
  have hM : (0 : ℝ) < supNormQ (-αβ.1) := by exact_mod_cast hpos
  have h3 : -(Cited.pairing αβ.1 x) / (supNormQ (-αβ.1) : ℝ) ≤
      -(Cited.pairing αβ.1 (Cited.toReal y)) / (supNormQ (-αβ.1) : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hM.le
  have hδ' : (0 : ℝ) ≤ δ := by exact_mod_cast hδ
  linarith

private theorem pair_matOf_cast (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ) (z : Fin (dimA m) → ℝ) :
    ∑ a, ∑ b, (W a b : ℝ) * matOf z a b =
      (W (Fin.last m) (Fin.last m) : ℝ) + Cited.pairing (coef W) z := by
  have h := pair_matOf (W.map ((↑) : ℚ → ℝ)) z
  simp only [Matrix.map_apply, coef_cast] at h
  rw [h, Cited.pairing]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

private theorem capMat_cast (ν : ℚ) (z : Fin (dimA m) → ℚ) (i j : Fin (m + 1)) :
    capMat (ν : ℝ) (matOf (Cited.toReal z)) i j = ((capMat ν (matOf z) i j : ℚ) : ℝ) := by
  simp only [capMat, Matrix.of_apply, matOf_cast]
  split_ifs <;> push_cast <;> rfl

private theorem isSymm_matOf (z : Fin (dimA m) → ℚ) : (matOf z).IsSymm :=
  Matrix.IsSymm.ext fun i j => matOf_symm z i j

private theorem isSymm_capMat (ν : ℚ) (z : Fin (dimA m) → ℚ) : (capMat ν (matOf z)).IsSymm :=
  Matrix.IsSymm.ext fun i j => by
    simp only [capMat, Matrix.of_apply, matOf_symm z i j, eq_comm (a := j)]

/-- The witness of a failed positive-semidefiniteness test, if any. -/
def witnessOf {N : ℕ} : Elim.Result N → Option (Fin N → ℚ)
  | .witness v => some v
  | _ => none

private theorem psd_of_witnessOf_none {N : ℕ} (M : Matrix (Fin N) (Fin N) ℚ) (hM : M.IsSymm)
    (h : witnessOf (Elim.eliminate M) = none) (x : Fin N → ℝ) :
    0 ≤ ∑ i, ∑ j, x i * (M i j : ℝ) * x j := by
  apply Elim.eliminate_psd_real M hM _ x
  rcases Elim.eliminate_correct M hM with ⟨hp, _⟩ | ⟨v, hv, _⟩
  · exact hp
  · rw [hv] at h; simp [witnessOf] at h

private theorem neg_of_witnessOf_some {N : ℕ} (M : Matrix (Fin N) (Fin N) ℚ) (hM : M.IsSymm)
    {v : Fin N → ℚ} (h : witnessOf (Elim.eliminate M) = some v) :
    ∑ i, ∑ j, v i * M i j * v j < 0 := by
  rcases Elim.eliminate_correct M hM with ⟨hp, _⟩ | ⟨w, hw, hneg⟩
  · rw [hp] at h; simp [witnessOf] at h
  · rw [hw] at h
    simp only [witnessOf, Option.some.injEq] at h
    subst h
    exact hneg

/-- The rank-one matrix `v vᵀ`. -/
def outerQ {n : ℕ} (v : Fin n → ℚ) : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun a b => v a * v b

/-- The matrix unit at `(i, i)`. -/
def unitMat {n : ℕ} (i : Fin n) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun a b => if a = i ∧ b = i then 1 else 0

/-- The diagonal matrix with diagonal `d`. -/
def diagMat {n : ℕ} (d : Fin n → ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun a b => if a = b then d a else 0

private theorem pair_outerQ {n : ℕ} (v : Fin n → ℚ) (X : Matrix (Fin n) (Fin n) ℝ) :
    ∑ a, ∑ b, ((outerQ v a b : ℚ) : ℝ) * X a b = qf X (Cited.toReal v) := by
  simp only [outerQ, Matrix.of_apply, qf, Cited.toReal]
  push_cast
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem pair_unitMat {n : ℕ} (i : Fin n) (X : Matrix (Fin n) (Fin n) ℝ) :
    ∑ a, ∑ b, ((unitMat i a b : ℚ) : ℝ) * X a b = X i i := by
  simp only [unitMat, Matrix.of_apply]
  rw [Finset.sum_eq_single i (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [ha])
    (fun h => absurd (Finset.mem_univ i) h)]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ i) h)]
  simp

private theorem pair_diagMat {n : ℕ} (d : Fin n → ℚ) (X : Matrix (Fin n) (Fin n) ℝ) :
    ∑ a, ∑ b, ((diagMat d a b : ℚ) : ℝ) * X a b = ∑ i, (d i : ℝ) * X i i := by
  simp only [diagMat, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb])
    (fun h => absurd (Finset.mem_univ a) h)]
  simp

/-- Cut for the box `zᵢⱼ - zⱼᵢ ≤ 1`. -/
def boxCut (z : Fin (dimA m) → ℚ) : Option ((Fin (dimA m) → ℚ) × ℚ) :=
  ((List.finRange (m + 1) ×ˢ List.finRange (m + 1)).find?
      (fun p => decide (1 < ent z p.1 p.2 - ent z p.2 p.1))).map
    fun p => (unitQ (slot m p.2 p.1) - unitQ (slot m p.1 p.2), 1)

/-- Cut for `u ≤ 2`. -/
def uCut (z : Fin (dimA m) → ℚ) : Option ((Fin (dimA m) → ℚ) × ℚ) :=
  if 2 < uOf z then some (-unitQ (slot m (Fin.last m) (Fin.last m)), 2) else none

/-- Cut for the diagonal cap `X(z)ᵢᵢ ≤ Γ/n`. -/
def diagCut (Γ : ℚ) (z : Fin (dimA m) → ℚ) : Option ((Fin (dimA m) → ℚ) × ℚ) :=
  ((List.finRange (m + 1)).find? (fun i => decide (Γ / ((m : ℚ) + 1) < matOf z i i))).map
    fun i => (-coef (unitMat i), Γ / ((m : ℚ) + 1) - unitMat i (Fin.last m) (Fin.last m))

/-- The diagonal of `X(z)`. -/
def diagOf (z : Fin (dimA m) → ℚ) : Fin (m + 1) → ℚ := fun i => matOf z i i

/-- Cut for the epigraph constraint `∑ᵢ X(z)ᵢᵢ² ≤ u` (the tangent cut at the query, which is
the Schur-complement cut `wᵀ M w ≥ 0` with `w = (1, -diag X(y))`). -/
def schurCut (z : Fin (dimA m) → ℚ) : Option ((Fin (dimA m) → ℚ) × ℚ) :=
  if uOf z < ∑ i, diagOf z i ^ 2 then
    some (fun k => unitQ (slot m (Fin.last m) (Fin.last m)) k - 2 * coef (diagMat (diagOf z)) k,
      ∑ i, diagOf z i ^ 2 - 2 * diagMat (diagOf z) (Fin.last m) (Fin.last m))
  else none

/-- Cut for `X(z) ⪰ 0` from the witness of rational symmetric elimination. -/
def psdCut (z : Fin (dimA m) → ℚ) : Option ((Fin (dimA m) → ℚ) × ℚ) :=
  (witnessOf (Elim.eliminate (matOf z))).map
    fun v => (coef (outerQ v), outerQ v (Fin.last m) (Fin.last m))

/-- Cut for `(1 - ν) I - X(z) ⪰ 0` from the witness of rational symmetric elimination. -/
def capCut (ν : ℚ) (z : Fin (dimA m) → ℚ) : Option ((Fin (dimA m) → ℚ) × ℚ) :=
  (witnessOf (Elim.eliminate (capMat ν (matOf z)))).map
    fun v => (-coef (outerQ v), (1 - ν) * ∑ a, v a ^ 2 - outerQ v (Fin.last m) (Fin.last m))

/-- The first violated constraint, as a cut, or `none` if the query lies in the body. -/
def cutQ (Γ ν : ℚ) (m : ℕ) (capped : Bool) (z : Fin (dimA m) → ℚ) :
    Option ((Fin (dimA m) → ℚ) × ℚ) :=
  (boxCut z).or ((uCut z).or ((diagCut Γ z).or ((schurCut z).or
    ((psdCut z).or (if capped then capCut ν z else none)))))

/-- **The separation oracle of A.24** for `body Γ ν m capped`: `none` (the query lies in the body)
or the normalized direction `-α/‖α‖_∞` of the first violated constraint. -/
def sepOracle (Γ ν : ℚ) (m : ℕ) (capped : Bool) (y : Fin (dimA m) → ℚ) :
    Option (Fin (dimA m) → ℚ) :=
  (cutQ Γ ν m capped y).map fun αβ => normalizeQ (-αβ.1)

private theorem or_cases {α : Type*} {o o' : Option α} {a : α} (h : o.or o' = some a) :
    o = some a ∨ o' = some a := by
  cases o with
  | none => right; simpa using h
  | some b => left; simpa using h

private theorem boxCut_valid {Γ ν : ℚ} {b : Bool} {z : Fin (dimA m) → ℚ} {αβ}
    (h : boxCut z = some αβ) : CutValid (body Γ ν m b) z αβ := by
  unfold boxCut at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have hpred := List.find?_some hp
  simp only [decide_eq_true_eq] at hpred
  refine ⟨fun x hx => ?_, ?_⟩
  · simp only [pairing_sub, pairing_unitQ]
    have := hx.2.2.2.2.1 p.1 p.2
    simp only [ent] at this
    push_cast
    linarith
  · simp only [pairing_sub, pairing_unitQ, Cited.toReal]
    have h1 : (1 : ℝ) < ((ent z p.1 p.2 - ent z p.2 p.1 : ℚ) : ℝ) := by exact_mod_cast hpred
    simp only [ent] at h1
    push_cast at h1 ⊢
    linarith

private theorem boxCut_none {z : Fin (dimA m) → ℚ} (h : boxCut z = none) (i j : Fin (m + 1)) :
    ent (Cited.toReal z) i j - ent (Cited.toReal z) j i ≤ 1 := by
  unfold boxCut at h
  rw [Option.map_eq_none_iff, List.find?_eq_none] at h
  have := h (i, j) (List.mem_product.mpr ⟨List.mem_finRange i, List.mem_finRange j⟩)
  simp only [decide_eq_true_eq, not_lt] at this
  have h1 : (((ent z i j - ent z j i : ℚ)) : ℝ) ≤ 1 := by exact_mod_cast this
  simp only [ent, Cited.toReal] at h1 ⊢
  push_cast at h1
  exact h1

private theorem uCut_valid {Γ ν : ℚ} {b : Bool} {z : Fin (dimA m) → ℚ} {αβ}
    (h : uCut z = some αβ) : CutValid (body Γ ν m b) z αβ := by
  unfold uCut at h
  split_ifs at h with hu
  cases h
  refine ⟨fun x hx => ?_, ?_⟩
  · simp only [pairing_neg, pairing_unitQ]
    have := hx.2.2.1
    simp only [uOf, ent] at this
    push_cast
    linarith
  · simp only [pairing_neg, pairing_unitQ, Cited.toReal]
    have h1 : (2 : ℝ) < ((uOf z : ℚ) : ℝ) := by exact_mod_cast hu
    simp only [uOf, ent] at h1
    push_cast
    linarith

private theorem uCut_none {z : Fin (dimA m) → ℚ} (h : uCut z = none) :
    uOf (Cited.toReal z) ≤ 2 := by
  unfold uCut at h
  split_ifs at h with hu
  have h1 : ((uOf z : ℚ) : ℝ) ≤ 2 := by exact_mod_cast not_lt.mp hu
  exact h1

private theorem diagCut_valid {Γ ν : ℚ} {b : Bool} {z : Fin (dimA m) → ℚ} {αβ}
    (h : diagCut Γ z = some αβ) : CutValid (body Γ ν m b) z αβ := by
  unfold diagCut at h
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
  have hpred := List.find?_some hi
  simp only [decide_eq_true_eq] at hpred
  have key : ∀ x : Fin (dimA m) → ℝ, Cited.pairing (-coef (unitMat i)) x +
      ((Γ / ((m : ℚ) + 1) - unitMat i (Fin.last m) (Fin.last m) : ℚ) : ℝ) =
      (Γ : ℝ) / ((m : ℝ) + 1) - matOf x i i := by
    intro x
    have h1 := pair_matOf_cast (unitMat i) x
    rw [pair_unitMat] at h1
    rw [pairing_neg]
    push_cast
    linarith
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [key]; linarith [hx.2.1 i]
  · rw [key, matOf_cast]
    have h1 : ((Γ / ((m : ℚ) + 1) : ℚ) : ℝ) < ((matOf z i i : ℚ) : ℝ) := by exact_mod_cast hpred
    push_cast at h1
    linarith

private theorem diagCut_none {Γ : ℚ} {z : Fin (dimA m) → ℚ} (h : diagCut Γ z = none)
    (i : Fin (m + 1)) : matOf (Cited.toReal z) i i ≤ (Γ : ℝ) / ((m : ℝ) + 1) := by
  unfold diagCut at h
  rw [Option.map_eq_none_iff, List.find?_eq_none] at h
  have := h i (List.mem_finRange i)
  simp only [decide_eq_true_eq, not_lt] at this
  have h1 : ((matOf z i i : ℚ) : ℝ) ≤ ((Γ / ((m : ℚ) + 1) : ℚ) : ℝ) := by exact_mod_cast this
  rw [matOf_cast]
  push_cast at h1
  exact h1

private theorem schurCut_valid {Γ ν : ℚ} {b : Bool} {z : Fin (dimA m) → ℚ} {αβ}
    (h : schurCut z = some αβ) : CutValid (body Γ ν m b) z αβ := by
  unfold schurCut at h
  split_ifs at h with hu
  cases h
  have key : ∀ x : Fin (dimA m) → ℝ,
      Cited.pairing (fun k => unitQ (slot m (Fin.last m) (Fin.last m)) k -
          2 * coef (diagMat (diagOf z)) k) x +
        ((∑ i, diagOf z i ^ 2 - 2 * diagMat (diagOf z) (Fin.last m) (Fin.last m) : ℚ) : ℝ) =
      uOf x - 2 * ∑ i, (diagOf z i : ℝ) * matOf x i i + ∑ i, (diagOf z i : ℝ) ^ 2 := by
    intro x
    have h1 := pair_matOf_cast (diagMat (diagOf z)) x
    rw [pair_diagMat] at h1
    have h2 : Cited.pairing (fun k => unitQ (slot m (Fin.last m) (Fin.last m)) k -
        2 * coef (diagMat (diagOf z)) k) x =
        uOf x - 2 * Cited.pairing (coef (diagMat (diagOf z))) x := by
      simp only [Cited.pairing, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, sub_mul,
        Finset.sum_sub_distrib, Finset.mul_sum, uOf, ent]
      congr 1
      · exact pairing_unitQ _ x
      · exact Finset.sum_congr rfl fun k _ => by ring
    rw [h2]
    push_cast
    linarith
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [key]
    have h1 := hx.2.2.2.1
    have h2 : ∀ i, 2 * ((diagOf z i : ℝ) * matOf x i i) - (diagOf z i : ℝ) ^ 2 ≤ matOf x i i ^ 2 :=
      fun i => by nlinarith [sq_nonneg (matOf x i i - (diagOf z i : ℝ))]
    have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h3
    linarith
  · rw [key]
    have hd : ∀ i, matOf (Cited.toReal z) i i = (diagOf z i : ℝ) := fun i => matOf_cast z i i
    simp only [hd]
    have h1 : ((uOf z : ℚ) : ℝ) < ((∑ i, diagOf z i ^ 2 : ℚ) : ℝ) := by exact_mod_cast hu
    have hu' : uOf (Cited.toReal z) = ((uOf z : ℚ) : ℝ) := rfl
    rw [hu']
    push_cast at h1 ⊢
    have h2 : ∑ i, (diagOf z i : ℝ) * (diagOf z i : ℝ) = ∑ i, (diagOf z i : ℝ) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by ring
    linarith

private theorem schurCut_none {z : Fin (dimA m) → ℚ} (h : schurCut z = none) :
    ∑ i, matOf (Cited.toReal z) i i ^ 2 ≤ uOf (Cited.toReal z) := by
  unfold schurCut at h
  split_ifs at h with hu
  have h1 : ((∑ i, diagOf z i ^ 2 : ℚ) : ℝ) ≤ ((uOf z : ℚ) : ℝ) := by exact_mod_cast not_lt.mp hu
  have hd : ∀ i, matOf (Cited.toReal z) i i = (diagOf z i : ℝ) := fun i => matOf_cast z i i
  simp only [hd]
  push_cast at h1
  exact h1

private theorem psdCut_valid {Γ ν : ℚ} {b : Bool} {z : Fin (dimA m) → ℚ} {αβ}
    (h : psdCut z = some αβ) : CutValid (body Γ ν m b) z αβ := by
  unfold psdCut at h
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  have key : ∀ x : Fin (dimA m) → ℝ, Cited.pairing (coef (outerQ v)) x +
      ((outerQ v (Fin.last m) (Fin.last m) : ℚ) : ℝ) = qf (matOf x) (Cited.toReal v) := by
    intro x
    rw [← pair_outerQ, pair_matOf_cast]
    ring
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [key]; exact hx.1 _
  · rw [key]
    have hneg := neg_of_witnessOf_some _ (isSymm_matOf z) hv
    have e : qf (matOf (Cited.toReal z)) (Cited.toReal v) =
        ((∑ i, ∑ j, v i * matOf z i j * v j : ℚ) : ℝ) := by
      simp only [qf, matOf_cast, Cited.toReal]
      push_cast
      rfl
    rw [e]
    exact_mod_cast hneg

private theorem psdCut_none {z : Fin (dimA m) → ℚ} (h : psdCut z = none)
    (x : Fin (m + 1) → ℝ) : 0 ≤ qf (matOf (Cited.toReal z)) x := by
  unfold psdCut at h
  rw [Option.map_eq_none_iff] at h
  have := psd_of_witnessOf_none _ (isSymm_matOf z) h x
  simp only [qf, matOf_cast]
  exact this

private theorem capCut_valid {Γ ν : ℚ} {z : Fin (dimA m) → ℚ} {αβ}
    (h : capCut ν z = some αβ) : CutValid (body Γ ν m true) z αβ := by
  unfold capCut at h
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  have key : ∀ x : Fin (dimA m) → ℝ, Cited.pairing (-coef (outerQ v)) x +
      (((1 - ν) * ∑ a, v a ^ 2 - outerQ v (Fin.last m) (Fin.last m) : ℚ) : ℝ) =
      qf (capMat (ν : ℝ) (matOf x)) (Cited.toReal v) := by
    intro x
    have h1 := pair_matOf_cast (outerQ v) x
    rw [pair_outerQ] at h1
    have e2 : ∀ i j, Cited.toReal v i * capMat (ν : ℝ) (matOf x) i j * Cited.toReal v j =
        (if i = j then (1 - (ν : ℝ)) * Cited.toReal v i ^ 2 else 0) -
          Cited.toReal v i * matOf x i j * Cited.toReal v j := by
      intro i j
      simp only [capMat, Matrix.of_apply]
      split_ifs with hij
      · subst hij; ring
      · ring
    have e : qf (capMat (ν : ℝ) (matOf x)) (Cited.toReal v) =
        (1 - (ν : ℝ)) * ∑ i, Cited.toReal v i ^ 2 - qf (matOf x) (Cited.toReal v) := by
      simp only [qf, e2, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        Finset.mul_sum]
    rw [e, pairing_neg]
    simp only [Cited.toReal] at h1 ⊢
    push_cast
    linarith
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [key]; exact hx.2.2.2.2.2 rfl _
  · rw [key]
    have hneg := neg_of_witnessOf_some _ (isSymm_capMat ν z) hv
    have e : qf (capMat (ν : ℝ) (matOf (Cited.toReal z))) (Cited.toReal v) =
        ((∑ i, ∑ j, v i * capMat ν (matOf z) i j * v j : ℚ) : ℝ) := by
      simp only [qf, capMat_cast, Cited.toReal]
      push_cast
      rfl
    rw [e]
    exact_mod_cast hneg

private theorem capCut_none {ν : ℚ} {z : Fin (dimA m) → ℚ} (h : capCut ν z = none)
    (x : Fin (m + 1) → ℝ) : 0 ≤ qf (capMat (ν : ℝ) (matOf (Cited.toReal z))) x := by
  unfold capCut at h
  rw [Option.map_eq_none_iff] at h
  have := psd_of_witnessOf_none _ (isSymm_capMat ν z) h x
  simp only [qf, capMat_cast]
  exact this

private theorem cutQ_valid {Γ ν : ℚ} {b : Bool} {z : Fin (dimA m) → ℚ} {αβ}
    (h : cutQ Γ ν m b z = some αβ) : CutValid (body Γ ν m b) z αβ := by
  unfold cutQ at h
  rcases or_cases h with h | h
  · exact boxCut_valid h
  rcases or_cases h with h | h
  · exact uCut_valid h
  rcases or_cases h with h | h
  · exact diagCut_valid h
  rcases or_cases h with h | h
  · exact schurCut_valid h
  rcases or_cases h with h | h
  · exact psdCut_valid h
  cases b with
  | false => simp at h
  | true => exact capCut_valid h

private theorem cutQ_none {Γ ν : ℚ} {b : Bool} {z : Fin (dimA m) → ℚ}
    (h : cutQ Γ ν m b z = none) : Cited.toReal z ∈ body Γ ν m b := by
  unfold cutQ at h
  simp only [Option.or_eq_none_iff] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨psdCut_none h5, diagCut_none h3, uCut_none h2, schurCut_none h4, boxCut_none h1,
    fun hb => ?_⟩
  subst hb
  simp only [if_true] at h6
  exact capCut_none h6

/-- **The separation oracle answers the weak separation problem** (GLS (2.1.13)) for both bodies,
for every rational query and every `δ > 0` (it is a strong separation oracle). -/
theorem sepOracle_valid {Γ ν : ℚ} (hm : 3 ≤ m) (hΓ : 2 ≤ Γ) (hν : ν ≤ 1 / 4)
    (b : Bool) (y : Fin (dimA m) → ℚ) (δ : ℚ) (hδ : 0 < δ) :
    Cited.WSEPValid (body Γ ν m b) y δ (sepOracle Γ ν m b y) := by
  unfold sepOracle
  cases h : cutQ Γ ν m b y with
  | none =>
    simp only [Option.map_none]
    exact ⟨_, cutQ_none h, by rw [eNorm_sub_self]; exact_mod_cast hδ.le⟩
  | some αβ =>
    simp only [Option.map_some]
    exact wsep_of_cut ⟨_, center_mem_body hm hΓ hν b⟩ y δ hδ.le αβ (cutQ_valid h)

end Oracle

/-! ## 8. From a weak optimization answer to an exactly feasible point -/

section Contraction

variable {m : ℕ}

/-- The ℓ¹ norm `B = ∑ₖ |aₖ|` of the objective coefficients (an explicit rational bound, used in
place of the paper's `B = n(2K + η + 1)`). -/
def bOne {N : ℕ} (a : Fin N → ℚ) : ℚ := ∑ k, |a k|

/-- The query precision `ε = r · min{τ, 1} / (20 (B + 1))` (the paper's `ε_geom`, with the ℓ¹ bound
`B` and the sup-norm outer radius `3` about the centre). -/
def epsA24 (τ : ℚ) (m : ℕ) (a : Fin (dimA m) → ℚ) : ℚ :=
  rBall m * min τ 1 / (20 * (bOne a + 1))

/-- The contraction `y' = (1 - θ) y + θ c` toward the centre, `θ = ε/(r + ε)`. -/
def contract (m : ℕ) (eps : ℚ) (y : Fin (dimA m) → ℚ) : Fin (dimA m) → ℚ :=
  fun k => (1 - eps / (rBall m + eps)) * y k + eps / (rBall m + eps) * center m k

/-- The exactly feasible point made from a weak optimization answer (the centre on `none`). -/
def solPoint (m : ℕ) (eps : ℚ) : Option (Fin (dimA m) → ℚ) → Fin (dimA m) → ℚ
  | none => center m
  | some y => contract m eps y

/-- The objective value `Q_nn + aᵀp` at a rational point. -/
def objQ (η : ℚ) (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ) (p : Fin (dimA m) → ℚ) : ℚ :=
  Q (Fin.last m) (Fin.last m) + ∑ k, objCoef η m Q k * p k

private theorem objQ_cast (η : ℚ) (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ)
    (p : Fin (dimA m) → ℚ) : ((objQ η Q p : ℚ) : ℝ) = objR η Q (Cited.toReal p) := by
  simp only [objQ, objR, Cited.pairing, Cited.toReal]
  push_cast
  rfl

private theorem sum_sq_le_of_eNorm {N : ℕ} {x : Fin N → ℝ} {e : ℝ} (he : 0 ≤ e)
    (h : Cited.eNorm x ≤ e) : ∑ k, x k ^ 2 ≤ e ^ 2 :=
  (Real.sqrt_le_left he).mp h

private theorem abs_le_of_eNorm {N : ℕ} {x : Fin N → ℝ} {e : ℝ} (h : Cited.eNorm x ≤ e)
    (k : Fin N) : |x k| ≤ e :=
  le_trans (Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => x j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ k))) h

private theorem pairing_affine {N : ℕ} (a : Fin N → ℚ) (s t : ℝ) (x y : Fin N → ℝ) :
    Cited.pairing a (fun k => s * x k + t * y k) = s * Cited.pairing a x + t * Cited.pairing a y := by
  simp only [Cited.pairing, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem pairing_sub_le {N : ℕ} (a : Fin N → ℚ) (x y : Fin N → ℝ) (U : ℝ)
    (h : ∀ k, |x k - y k| ≤ U) :
    Cited.pairing a x - Cited.pairing a y ≤ (bOne a : ℝ) * U := by
  have e : Cited.pairing a x - Cited.pairing a y = ∑ k, (a k : ℝ) * (x k - y k) := by
    simp only [Cited.pairing, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e, bOne]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  calc (a k : ℝ) * (x k - y k) ≤ |(a k : ℝ) * (x k - y k)| := le_abs_self _
    _ = |(a k : ℝ)| * |x k - y k| := abs_mul _ _
    _ ≤ |(a k : ℝ)| * U := mul_le_mul_of_nonneg_left (h k) (abs_nonneg _)

/-- **Contraction to exact feasibility** (proof of A.24, after (A.25)): a point within distance
`ε` of the body, moved toward the centre by `θ = ε/(r + ε)`, lies in the body. -/
theorem contract_mem {Γ ν : ℚ} (hm : 3 ≤ m) (hΓ : 2 ≤ Γ) (hν : ν ≤ 1 / 4)
    {b : Bool} {eps : ℚ} (heps : 0 < eps) {y : Fin (dimA m) → ℚ}
    (hy : Cited.toReal y ∈ Cited.outerNbhd (body Γ ν m b) eps) :
    Cited.toReal (contract m eps y) ∈ body Γ ν m b := by
  obtain ⟨y0, hy0, hd⟩ := hy
  have he : (0 : ℝ) < eps := by exact_mod_cast heps
  have hr : (0 : ℝ) < rBall m := by exact_mod_cast rBall_pos m
  set r : ℝ := (rBall m : ℝ) with hrdef
  set c : Fin (dimA m) → ℝ := Cited.toReal (center m) with hc
  set θ : ℝ := (eps : ℝ) / (r + eps) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one (by positivity)]; linarith
  set v : Fin (dimA m) → ℝ := fun k => c k + r / eps * (Cited.toReal y k - y0 k) with hv
  have hvK : v ∈ body Γ ν m b := by
    apply ball_subset_body hm hΓ hν b
    have h1 := sum_sq_le_of_eNorm he.le hd
    simp only [Pi.sub_apply] at h1
    calc ∑ k, (v k - (center m k : ℝ)) ^ 2
        = (r / eps) ^ 2 * ∑ k, (Cited.toReal y k - y0 k) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by simp only [hv, hc, Cited.toReal]; ring
      _ ≤ (r / eps) ^ 2 * (eps : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = r ^ 2 := by field_simp
  have hcomb : Cited.toReal (contract m eps y) = (1 - θ) • y0 + θ • v := by
    funext k
    have hne : (rBall m : ℝ) + eps ≠ 0 := by positivity
    have hne2 : (eps : ℝ) ≠ 0 := he.ne'
    have key : θ * (r / eps) = 1 - θ := by
      rw [hθ, hrdef]; field_simp; ring
    have e1 : Cited.toReal (contract m eps y) k = (1 - θ) * Cited.toReal y k + θ * c k := by
      simp only [contract, Cited.toReal, hc, hθ, hrdef]
      push_cast
      ring
    rw [e1]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv]
    linear_combination (-(Cited.toReal y k - y0 k)) * key
  rw [hcomb]
  exact body_convex Γ ν b hy0 hvK (by linarith) hθ0 (by ring)

/-- **Erosion** (proof of Lemma A.13): a body point moved toward the centre by `λ = ε/r` has its
`ε`-ball inside the body. -/
theorem eroded_mem {Γ ν : ℚ} (hm : 3 ≤ m) (hΓ : 2 ≤ Γ) (hν : ν ≤ 1 / 4)
    {b : Bool} {eps : ℚ} (heps : 0 < eps) (hepsr : eps ≤ rBall m) {z : Fin (dimA m) → ℝ}
    (hz : z ∈ body Γ ν m b) :
    (fun k => (1 - (eps : ℝ) / rBall m) * z k + (eps : ℝ) / rBall m * (center m k : ℝ)) ∈
      Cited.innerNbhd (body Γ ν m b) eps := by
  intro w hw
  have he : (0 : ℝ) < eps := by exact_mod_cast heps
  have hr : (0 : ℝ) < rBall m := by exact_mod_cast rBall_pos m
  have her : (eps : ℝ) ≤ rBall m := by exact_mod_cast hepsr
  set r : ℝ := (rBall m : ℝ) with hrdef
  set lam : ℝ := (eps : ℝ) / r with hlam
  have hl0 : 0 < lam := by positivity
  have hl1 : lam ≤ 1 := by rw [hlam, div_le_one hr]; exact her
  set x' : Fin (dimA m) → ℝ := fun k => (1 - lam) * z k + lam * (center m k : ℝ) with hx'
  set v : Fin (dimA m) → ℝ := fun k => (center m k : ℝ) + (w k - x' k) / lam with hv
  have hvK : v ∈ body Γ ν m b := by
    apply ball_subset_body hm hΓ hν b
    have h1 := sum_sq_le_of_eNorm he.le hw
    simp only [Pi.sub_apply] at h1
    calc ∑ k, (v k - (center m k : ℝ)) ^ 2 = (1 / lam) ^ 2 * ∑ k, (x' k - w k) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by simp only [hv]; field_simp; ring
      _ ≤ (1 / lam) ^ 2 * (eps : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = r ^ 2 := by rw [hlam]; field_simp
  have hcomb : w = (1 - lam) • z + lam • v := by
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv, hx']
    field_simp
    ring
  rw [hcomb]
  exact body_convex Γ ν b hz hvK (by linarith) hl0.le (by ring)

/-- **The core of Lemma A.24 for one body**: from a valid weak optimization answer at precision
`ε = epsA24 τ m a`, the point `solPoint` lies in the body exactly, and its objective value is within
`τ` of the objective at every body point. -/
theorem a24_core {Γ ν η τ : ℚ} (hm : 3 ≤ m) (hΓ : 2 ≤ Γ) (hν : ν ≤ 1 / 4)
    (hτ : 0 < τ) (b : Bool) (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ)
    (ans : Option (Fin (dimA m) → ℚ))
    (hans : Cited.WOPTValid (body Γ ν m b) (objCoef η m Q) (epsA24 τ m (objCoef η m Q)) ans) :
    Cited.toReal (solPoint m (epsA24 τ m (objCoef η m Q)) ans) ∈ body Γ ν m b ∧
      ∀ z ∈ body Γ ν m b,
        objR η Q z ≤ (objQ η Q (solPoint m (epsA24 τ m (objCoef η m Q)) ans) : ℝ) + τ := by
  set a := objCoef η m Q with ha
  set eps := epsA24 τ m a with heps
  have hB : 0 ≤ bOne a := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hmin0 : 0 < min τ 1 := lt_min hτ one_pos
  have hmin1 : min τ 1 ≤ 1 := min_le_right _ _
  have hminτ : min τ 1 ≤ τ := min_le_left _ _
  have hr0 := rBall_pos m
  have hr1 := rBall_le m
  have heps0 : 0 < eps := by rw [heps, epsA24]; positivity
  have hepsr : eps ≤ rBall m := by
    rw [heps, epsA24, div_le_iff₀ (by positivity)]
    have : rBall m * min τ 1 ≤ rBall m * 1 := mul_le_mul_of_nonneg_left hmin1 hr0.le
    nlinarith
  have hcK := center_mem_body hm hΓ hν (Γ := Γ) b
  -- the eroded centre shows that `none` is impossible
  cases ans with
  | none =>
    exfalso
    have h1 : Cited.innerNbhd (body Γ ν m b) eps = ∅ := hans
    have h2 := eroded_mem hm hΓ hν heps0 hepsr hcK
    rw [h1] at h2
    exact h2
  | some y =>
    obtain ⟨hy1, hy2⟩ := hans
    refine ⟨contract_mem hm hΓ hν heps0 hy1, fun z hz => ?_⟩
    -- real abbreviations
    have he : (0 : ℝ) < eps := by exact_mod_cast heps0
    have hr : (0 : ℝ) < rBall m := by exact_mod_cast hr0
    have her : (eps : ℝ) ≤ rBall m := by exact_mod_cast hepsr
    have hr1' : (rBall m : ℝ) ≤ 1 := by
      have h0 := (Rat.cast_le (K := ℝ)).mpr hr1
      push_cast at h0
      linarith
    have hBR : (0 : ℝ) ≤ bOne a := by exact_mod_cast hB
    set c : Fin (dimA m) → ℝ := Cited.toReal (center m) with hc
    set B : ℝ := (bOne a : ℝ) with hBdef
    set r : ℝ := (rBall m : ℝ) with hrdef
    -- erosion step
    have hx' := eroded_mem hm hΓ hν heps0 hepsr hz
    have hw1 := hy2 _ hx'
    rw [pairing_affine] at hw1
    have hzc : Cited.pairing a z - Cited.pairing a c ≤ B * 3 := by
      apply pairing_sub_le
      intro k
      have h1 := coord_bound hz k
      have h2 := abs_center_le (m := m) k
      calc |z k - c k| ≤ |z k| + |c k| := abs_sub _ _
        _ ≤ 2 + 1 := add_le_add h1 h2
        _ = 3 := by norm_num
    -- contraction step
    obtain ⟨y0, hy0, hd⟩ := hy1
    have hyc : Cited.pairing a (Cited.toReal y) - Cited.pairing a c ≤ B * (3 + eps) := by
      apply pairing_sub_le
      intro k
      have h1 : |Cited.toReal y k - y0 k| ≤ eps := abs_le_of_eNorm hd k
      have h2 := coord_bound hy0 k
      have h3 : |c k| ≤ 1 := abs_center_le (m := m) k
      calc |Cited.toReal y k - c k| ≤ |Cited.toReal y k - y0 k| + |y0 k - c k| := abs_sub_le _ _ _
        _ ≤ eps + (|y0 k| + |c k|) := add_le_add h1 (abs_sub _ _)
        _ ≤ eps + (2 + 1) := by linarith
        _ = 3 + eps := by ring
    have hp : Cited.toReal (contract m eps y) =
        fun k => (1 - (eps : ℝ) / (r + eps)) * Cited.toReal y k + (eps : ℝ) / (r + eps) * c k := by
      funext k
      simp only [contract, Cited.toReal, hc, hrdef]
      push_cast
      ring
    have hobj : objR η Q z ≤ (objQ η Q (contract m eps y) : ℝ) + τ := by
      rw [objQ_cast, objR, objR, hp, pairing_affine]
      set θ : ℝ := (eps : ℝ) / (r + eps) with hθ
      set lam : ℝ := (eps : ℝ) / r with hlam
      have hθ0 : 0 ≤ θ := by positivity
      have hθl : θ ≤ lam := by
        rw [hθ, hlam]; exact div_le_div_of_nonneg_left he.le hr (by linarith)
      have hl0 : 0 ≤ lam := by positivity
      have he1 : (eps : ℝ) ≤ 1 := by linarith
      -- the three losses
      have L1 : Cited.pairing a z ≤ (1 - lam) * Cited.pairing a z + lam * Cited.pairing a c +
          lam * (B * 3) := by nlinarith
      have L2 : Cited.pairing a (Cited.toReal y) ≤ (1 - θ) * Cited.pairing a (Cited.toReal y) +
          θ * Cited.pairing a c + lam * (B * (3 + eps)) := by
        have hBe : 0 ≤ B * (3 + eps) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hyc hθ0, mul_le_mul_of_nonneg_right hθl hBe]
      have L3 : (eps : ℝ) + lam * (B * 3) + lam * (B * (3 + eps)) ≤ τ := by
        have hlamB : lam * (B + 1) = min τ 1 / 20 := by
          rw [hlam, heps, epsA24]
          push_cast
          field_simp
          rw [hBdef, hrdef]
          ring
        have hm1 : ((min τ 1 : ℚ) : ℝ) ≤ τ := by exact_mod_cast hminτ
        have hm2 : ((min τ 1 : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hmin1
        have hepsl : (eps : ℝ) ≤ lam := by
          rw [hlam, le_div_iff₀ hr]; nlinarith
        have h7 : lam * (B * 3) + lam * (B * (3 + eps)) ≤ 7 * (lam * (B + 1)) := by
          nlinarith [mul_nonneg hl0 hBR]
        have h8 : (eps : ℝ) ≤ lam * (B + 1) := by nlinarith [mul_nonneg hl0 hBR]
        have h9 : (min τ 1 : ℝ) = ((min τ 1 : ℚ) : ℝ) := by push_cast; rfl
        rw [hlamB] at h7 h8
        have hm0 : (0 : ℝ) ≤ ((min τ 1 : ℚ) : ℝ) := by exact_mod_cast hmin0.le
        push_cast at hm1 hm2 h7 h8 ⊢
        linarith
      have hw1' : (1 - lam) * Cited.pairing a z + lam * Cited.pairing a c ≤
          Cited.pairing a (Cited.toReal y) + eps := by
        rw [hlam]; exact hw1
      linarith
    exact hobj

end Contraction

/-! ## 9. Lemma A.24 as a `PolyBit` oracle -/

section Contract

variable {d γ ε : ℝ}

/-- The diagonal cap `Γ = 2 + 4K/η` of the public data. -/
abbrev gamA (pub : A37Public d γ ε) : ℚ := KSGlue.ksGamma pub.K pub.η

/-- The tolerance `τ = min{Δ/n, h/4}` of (A.26) at size `n`. -/
abbrev tauA (pub : A37Public d γ ε) (n : ℕ) : ℚ := certificateTolerance n pub.prm.Δ pub.prm.h

/-- The precision of both A.24 queries at size `m + 1`. -/
abbrev epsAt (pub : A37Public d γ ε) (m : ℕ) (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ) : ℚ :=
  epsA24 (tauA pub (m + 1)) m (objCoef pub.η m Q)

/-- The A.24 values `(ℓ_V, ℓ_W, X̄_G)` at size `m + 1`, computed from the two weak optimization
answers (uncapped and capped body) by contraction and exact evaluation. -/
def a24Vals (pub : A37Public d γ ε) (m : ℕ) (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ)
    (aV aW : Option (Fin (dimA m) → ℚ)) : ℚ × ℚ × Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
  (objQ pub.η Q (solPoint m (epsAt pub m Q) aV), objQ pub.η Q (solPoint m (epsAt pub m Q) aW),
    matOf (solPoint m (epsAt pub m Q) aV))

/-- The output format of `A24Outputs.Computable`. -/
def encA24 {n : ℕ} (v : ℚ × ℚ × Matrix (Fin n) (Fin n) ℚ) : List Bool :=
  bitPair (Cited.encRat v.1) (bitPair (Cited.encRat v.2.1) (encQMat v.2.2))

/-- **The `PolyBit` contract of the A.24 oracle** (to be discharged from Codex's packages A,
rational arithmetic, and B, `poly_eliminate` simulating `Elim.eliminate`):
* `sep`: one `PolyBit` map answers every separation query `(y, δ)` on every instance
  `(dimA m, outerR m, nameCode m b)` with the encoding of `sepOracle`;
* `query`: one `PolyBit` map builds the weak optimization query (objective `objCoef`, precision
  `epsAt`) from the cap flag and `encQMat Q`;
* `post`: one `PolyBit` map turns `encQMat Q` and the two answers into the output bits (contraction,
  exact evaluation of `ℓ_V, ℓ_W`, extraction of `X̄_G`), and returns zeros for `n < 4`.
The last two are rational arithmetic only; they are needed because the cost layer of this tree has
no `PolyBit` rational arithmetic yet. -/
structure SepOracleComputable (pub : A37Public d γ ε) : Prop where
  /-- The separation oracle. -/
  sep : ∃ s : List Bool → List Bool, PolyBit s ∧
    ∀ (m : ℕ) (b : Bool) (y : Fin (dimA m) → ℚ) (δ : ℚ),
      s (Cited.pointQuery (dimA m) (outerR m) (nameCode m b) y δ) =
        Cited.encOptVec (sepOracle (gamA pub) pub.prm.ν m b y)
  /-- The query builder. -/
  query : ∃ q : List Bool → List Bool, PolyBit q ∧
    ∀ (m : ℕ) (b : Bool) (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ),
      q (b :: encQMat Q) =
        Cited.optQuery (dimA m) (outerR m) (nameCode m b) (objCoef pub.η m Q) (epsAt pub m Q)
  /-- The post-processing. -/
  post : ∃ p : List Bool → List Bool, PolyBit p ∧
    (∀ (n : ℕ) (Q : Matrix (Fin n) (Fin n) ℚ) (w : List Bool), n < 4 →
      p (bitPair (encQMat Q) w) = encA24 ((0, 0, 0) : ℚ × ℚ × Matrix (Fin n) (Fin n) ℚ)) ∧
    ∀ (m : ℕ), 3 ≤ m → ∀ (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ)
      (aV aW : Option (Fin (dimA m) → ℚ)),
      p (bitPair (encQMat Q) (bitPair (Cited.encOptVec aV) (Cited.encOptVec aW))) =
        encA24 (a24Vals pub m Q aV aW)

/-- The answer of `opt` to the A.24 query, when it is a valid weak optimization answer. -/
noncomputable def gAns (pub : A37Public d γ ε) (opt : List Bool → List Bool) (m : ℕ) (b : Bool)
    (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ) : Option (Fin (dimA m) → ℚ) := by
  classical
  exact if h : ∃ a, opt (Cited.optQuery (dimA m) (outerR m) (nameCode m b) (objCoef pub.η m Q)
      (epsAt pub m Q)) = Cited.encOptVec a ∧
      Cited.WOPTValid (body (gamA pub) pub.prm.ν m b) (objCoef pub.η m Q) (epsAt pub m Q) a
    then Classical.choose h else none

/-- The A.24 values at every size (zeros for `n < 4`). -/
noncomputable def valsAt (pub : A37Public d γ ε) (opt : List Bool → List Bool)
    (Qof : (n : ℕ) → KSMain.Graph n → Matrix (Fin n) (Fin n) ℚ) :
    (n : ℕ) → KSMain.Graph n → ℚ × ℚ × Matrix (Fin n) (Fin n) ℚ
  | 0, _ => (0, 0, 0)
  | m + 1, G => if 3 ≤ m then
      a24Vals pub m (Qof (m + 1) G) (gAns pub opt m false (Qof (m + 1) G))
        (gAns pub opt m true (Qof (m + 1) G))
    else (0, 0, 0)

/-- The A.24 outputs built from `opt` and the certificate matrices. -/
noncomputable def outputsOf (pub : A37Public d γ ε) (opt : List Bool → List Bool)
    (Qof : (n : ℕ) → KSMain.Graph n → Matrix (Fin n) (Fin n) ℚ) : A24Outputs where
  lowerV n G := (valsAt pub opt Qof n G).1
  lowerW n G := (valsAt pub opt Qof n G).2.1
  Xbar n G := (valsAt pub opt Qof n G).2.2

private theorem pub_facts (pub : A37Public d γ ε) :
    2 ≤ gamA pub ∧ pub.prm.ν ≤ 1 / 4 ∧ 0 ≤ pub.η ∧ 4 ≤ pub.prm.n0 := by
  refine ⟨?_, pub.prm.ν_lt_quarter.le, pub.prm.η_pos.le, pub.prm.four_le_n0⟩
  have e : gamA pub = pub.prm.Γ := by rw [pub.prm.Γ_eq]; rfl
  rw [e]
  exact pub.prm.Γ_ge_two

private theorem tauA_pos (pub : A37Public d γ ε) {n : ℕ} (hn : 0 < n) : 0 < tauA pub n := by
  unfold tauA certificateTolerance PurePrivacy1694KSCertifiedDepth.guard
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  exact lt_min (div_pos pub.prm.Δ_pos hn') (by linarith [pub.prm.h_pos])

private theorem epsA24_pos {τ : ℚ} (hτ : 0 < τ) (m : ℕ) (a : Fin (dimA m) → ℚ) :
    0 < epsA24 τ m a := by
  have hB : 0 ≤ bOne a := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hr := rBall_pos m
  have hmin : 0 < min τ 1 := lt_min hτ one_pos
  unfold epsA24
  positivity

/-- **[GLS93, Corollary (4.2.7)] applied to the A.24 family**: one `PolyBit` map answers the weak
optimization problem on both bodies at every size `n = m + 1 ≥ 4`. -/
theorem gls_answer (hGLS : Cited.GLSWeakOptimization) (pub : A37Public d γ ε)
    (s : List Bool → List Bool) (hs : PolyBit s)
    (hsSpec : ∀ (m : ℕ) (b : Bool) (y : Fin (dimA m) → ℚ) (δ : ℚ),
      s (Cited.pointQuery (dimA m) (outerR m) (nameCode m b) y δ) =
        Cited.encOptVec (sepOracle (gamA pub) pub.prm.ν m b y)) :
    ∃ opt : List Bool → List Bool, PolyBit opt ∧ ∀ m, 3 ≤ m → ∀ (b : Bool)
      (c : Fin (dimA m) → ℚ) (e : ℚ), 0 < e → ∃ a,
        opt (Cited.optQuery (dimA m) (outerR m) (nameCode m b) c e) = Cited.encOptVec a ∧
          Cited.WOPTValid (body (gamA pub) pub.prm.ν m b) c e a := by
  obtain ⟨opt, hopt, hspec⟩ := hGLS (a24Family (gamA pub) pub.prm.ν) s hs
  refine ⟨opt, hopt, fun m hm b c e he => ?_⟩
  obtain ⟨hΓ, hν, -, -⟩ := pub_facts pub
  have hK := a24Family_eq (gamA pub) pub.prm.ν m (outerR m) b
  have h := hspec (dimA m) (outerR m) (nameCode m b)
    (by rw [hK]; exact body_circumscribed hm hΓ hν b)
    (fun y δ hδ => ⟨sepOracle (gamA pub) pub.prm.ν m b y, hsSpec m b y δ,
      by rw [hK]; exact sepOracle_valid hm hΓ hν b y δ hδ⟩) c e he
  rw [hK] at h
  exact h

/-- **Lemma A.24 (feasible rational lower optima) as a `PolyBit` oracle, from [GLS93, Corollary
(4.2.7)]** for one public bundle. -/
theorem contractA24_of_GLS_pub (hGLS : Cited.GLSWeakOptimization) (pub : A37Public d γ ε)
    (hS : SepOracleComputable pub) : ContractA24 pub := by
  intro hQ
  obtain ⟨fQ, hfQ, hQspec⟩ := hQ
  obtain ⟨s, hs, hsSpec⟩ := hS.sep
  obtain ⟨q, hq, hqSpec⟩ := hS.query
  obtain ⟨p, hp, hpSmall, hpSpec⟩ := hS.post
  obtain ⟨opt, hopt, hoptSpec⟩ := gls_answer hGLS pub s hs hsSpec
  obtain ⟨hΓ, hν, hη, hn0⟩ := pub_facts pub
  let Qof : (n : ℕ) → KSMain.Graph n → Matrix (Fin n) (Fin n) ℚ :=
    fun n G => Classical.choose (hQspec n G)
  have hQof : ∀ n G, (∀ i j, ((Qof n G i j : ℚ) : ℝ) = pub.certificate n G i j) ∧
      fQ (KSMain.encodeGraph G) = encQMat (Qof n G) :=
    fun n G => Classical.choose_spec (hQspec n G)
  have hans : ∀ m, 3 ≤ m → ∀ (b : Bool) (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ),
      opt (Cited.optQuery (dimA m) (outerR m) (nameCode m b) (objCoef pub.η m Q)
        (epsAt pub m Q)) = Cited.encOptVec (gAns pub opt m b Q) ∧
      Cited.WOPTValid (body (gamA pub) pub.prm.ν m b) (objCoef pub.η m Q) (epsAt pub m Q)
        (gAns pub opt m b Q) := by
    intro m hm b Q
    have hex := hoptSpec m hm b (objCoef pub.η m Q) (epsAt pub m Q)
      (epsA24_pos (tauA_pos pub (Nat.succ_pos m)) m _)
    unfold gAns
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  refine ⟨outputsOf pub opt Qof, ?_, ?_⟩
  · refine ⟨fun w => p (bitPair (fQ w) (bitPair (opt (q (false :: fQ w)))
        (opt (q (true :: fQ w))))),
      hp.comp (hfQ.pair ((hopt.comp (hq.comp ((PolyBit.cons false).comp hfQ))).pair
        (hopt.comp (hq.comp ((PolyBit.cons true).comp hfQ))))), fun n G => ?_⟩
    show p (bitPair (fQ (KSMain.encodeGraph G)) (bitPair (opt (q (false :: fQ (KSMain.encodeGraph G))))
        (opt (q (true :: fQ (KSMain.encodeGraph G)))))) = encA24 (valsAt pub opt Qof n G)
    rw [(hQof n G).2]
    rcases n with _ | m
    · rw [hpSmall 0 _ _ (by norm_num)]
      rfl
    · by_cases hm : 3 ≤ m
      · rw [hqSpec, hqSpec, (hans m hm false _).1, (hans m hm true _).1, hpSpec m hm]
        simp only [valsAt, if_pos hm]
      · rw [hpSmall (m + 1) _ _ (by omega)]
        simp only [valsAt, if_neg hm]
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : 3 ≤ m := by omega
    have hτ := tauA_pos pub (Nat.succ_pos m)
    have hΓ1 : (1 : ℝ) ≤ (gamA pub : ℝ) := by
      have : (1 : ℚ) ≤ gamA pub := by linarith
      exact_mod_cast this
    have hsize : 1 / (((m + 1 : ℕ) : ℝ)) ≤ 1 - (pub.prm.ν : ℝ) := by
      have hν' : (pub.prm.ν : ℝ) ≤ 1 / 4 := by
        have h0 := (Rat.cast_le (K := ℝ)).mpr hν
        push_cast at h0
        exact h0
      have hm' : (4 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
        have : 4 ≤ m + 1 := by omega
        exact_mod_cast this
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    -- the values at `G`
    have hvals : ∀ G : KSMain.Graph (m + 1), valsAt pub opt Qof (m + 1) G =
        a24Vals pub m (Qof (m + 1) G) (gAns pub opt m false (Qof (m + 1) G))
          (gAns pub opt m true (Qof (m + 1) G)) := fun G => by
      simp only [valsAt, if_pos hm]
    have hQc : ∀ G : KSMain.Graph (m + 1),
        (Qof (m + 1) G).map ((↑) : ℚ → ℝ) = pub.certificate (m + 1) G :=
      fun G => Matrix.ext fun i j => by rw [Matrix.map_apply]; exact (hQof _ G).1 i j
    have hXc : ∀ (z : Fin (dimA m) → ℚ),
        (matOf z).map ((↑) : ℚ → ℝ) = matOf (Cited.toReal z) :=
      fun z => Matrix.ext fun i j => by rw [Matrix.map_apply, matOf_cast]
    -- the uncapped body
    have hV : ∀ G : KSMain.Graph (m + 1),
        CertifiedLower (value (gamA pub : ℝ) pub.η (pub.certificate (m + 1) G))
          ((outputsOf pub opt Qof).lowerV (m + 1) G) (tauA pub (m + 1)) ∧
        ((outputsOf pub opt Qof).Xbar (m + 1) G).map ((↑) : ℚ → ℝ) ∈
          feasibleSet (gamA pub : ℝ) ∧
        (((outputsOf pub opt Qof).lowerV (m + 1) G : ℚ) : ℝ) ≤
          penalizedScore (pub.η : ℝ) (pub.certificate (m + 1) G)
            (((outputsOf pub opt Qof).Xbar (m + 1) G).map ((↑) : ℚ → ℝ)) := by
      intro G
      set Q := Qof (m + 1) G with hQdef
      obtain ⟨hpK, hbd⟩ := a24_core (η := pub.η) hm hΓ hν hτ false Q _ (hans m hm false Q).2
      have eV : (outputsOf pub opt Qof).lowerV (m + 1) G =
          objQ pub.η Q (solPoint m (epsAt pub m Q) (gAns pub opt m false Q)) := by
        simp only [outputsOf, hvals G, a24Vals, hQdef]
      have eX : (outputsOf pub opt Qof).Xbar (m + 1) G =
          matOf (solPoint m (epsAt pub m Q) (gAns pub opt m false Q)) := by
        simp only [outputsOf, hvals G, a24Vals, hQdef]
      rw [eV, eX, hXc, ← hQc G]
      set pV := solPoint m (epsAt pub m Q) (gAns pub opt m false Q)
      have hfeas := matOf_mem_feasible hpK
      have hls : ((objQ pub.η Q pV : ℚ) : ℝ) ≤
          penalizedScore (pub.η : ℝ) (Q.map ((↑) : ℚ → ℝ)) (matOf (Cited.toReal pV)) := by
        rw [objQ_cast]; exact objR_le_score hη Q hpK
      have hG := value_isGreatest (Nat.succ_pos m) (gamA pub : ℝ) (pub.η : ℝ) hΓ1
        (Q.map ((↑) : ℚ → ℝ))
      have hsv := hG.2 ⟨_, hfeas, rfl⟩
      obtain ⟨X, hX, hsX⟩ := hG.1
      have hXs : ∀ i j, X j i = X i j := fun i j => by
        have := hX.1.isHermitian.apply i j
        simpa using this
      have hXt : ∑ i, X i i = 1 := hX.2.1
      have hzK : liftZ X ∈ body (gamA pub) pub.prm.ν m false :=
        liftZ_mem hX (fun h => absurd h Bool.false_ne_true)
      have h1 := hbd _ hzK
      rw [objR_liftZ pub.η Q X hXs hXt, hsX] at h1
      exact ⟨⟨by linarith, le_trans hls hsv⟩, hfeas, hls⟩
    -- the capped body
    have hW : ∀ G : KSMain.Graph (m + 1),
        CertifiedLower (cappedValue (gamA pub : ℝ) pub.prm.ν pub.η (pub.certificate (m + 1) G))
          ((outputsOf pub opt Qof).lowerW (m + 1) G) (tauA pub (m + 1)) := by
      intro G
      set Q := Qof (m + 1) G with hQdef
      obtain ⟨hpK, hbd⟩ := a24_core (η := pub.η) hm hΓ hν hτ true Q _ (hans m hm true Q).2
      have eW : (outputsOf pub opt Qof).lowerW (m + 1) G =
          objQ pub.η Q (solPoint m (epsAt pub m Q) (gAns pub opt m true Q)) := by
        simp only [outputsOf, hvals G, a24Vals, hQdef]
      rw [eW, ← hQc G]
      set pW := solPoint m (epsAt pub m Q) (gAns pub opt m true Q)
      have hcap := matOf_mem_capped hpK
      have hls : ((objQ pub.η Q pW : ℚ) : ℝ) ≤
          penalizedScore (pub.η : ℝ) (Q.map ((↑) : ℚ → ℝ)) (matOf (Cited.toReal pW)) := by
        rw [objQ_cast]; exact objR_le_score hη Q hpK
      have hG := cappedValue_isGreatest (Nat.succ_pos m) (gamA pub : ℝ) (pub.prm.ν : ℝ)
        (pub.η : ℝ) hΓ1 hsize (Q.map ((↑) : ℚ → ℝ))
      have hsv := hG.2 ⟨_, hcap, rfl⟩
      obtain ⟨X, hX, hsX⟩ := hG.1
      have hXs : ∀ i j, X j i = X i j := fun i j => by
        have := hX.1.1.isHermitian.apply i j
        simpa using this
      have hXt : ∑ i, X i i = 1 := hX.1.2.1
      have hzK : liftZ X ∈ body (gamA pub) pub.prm.ν m true := liftZ_mem hX.1 (fun _ => hX.2)
      have h1 := hbd _ hzK
      rw [objR_liftZ pub.η Q X hXs hXt, hsX] at h1
      exact ⟨by linarith, le_trans hls hsv⟩
    refine ⟨fun G => ⟨(hV G).1, hW G⟩, fun G _ => ⟨(hV G).2.1, (hV G).2.2⟩⟩

/-- **Lemma A.24 as a `PolyBit` oracle** (Lemma A.24, printed p.229; the template of Lemma A.13;
[GLS93, Corollary (4.2.7)]): the cited weak-optimization theorem and the `PolyBit` contract of the
separation oracle and its rational glue give `ContractA24` for every public bundle. -/
theorem contractA24_of_GLS (hGLS : Cited.GLSWeakOptimization)
    (hS : ∀ pub : A37Public d γ ε, SepOracleComputable pub) :
    ∀ pub : A37Public d γ ε, ContractA24 pub :=
  fun pub => contractA24_of_GLS_pub hGLS pub (hS pub)

end Contract

end A24

end PurePrivacy1694.KST81
