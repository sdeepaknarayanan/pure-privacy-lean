import SparseMean.Statement
import SumOfSquares.Calculus
import SumOfSquares.PseudoExpectation
import SumOfSquares.SumSq
import SumOfSquares.Gram

/-!
# The sum-of-squares program of Section 10.2 (`sec:sparse-program`)

The system for certifiable means includes the system `𝒜_k` (10.3) (`eqn:ksparse`), certifiably bounded sparse
variance (10.4) (`eqn:sparse-cert`), the interface `SparseEncoding` for the encoding `𝒱_Y`
with the properties the paper uses, the program `𝒫_{X,T}`, and the certifiable means
`𝓜_T(X)` of Definition 10.3 (`def:sparse-estimates`).

## Conventions

* Pseudoexpectations, satisfaction of a system and sum-of-squares proofs are those of sos-lean
  (`SoS.PseudoExpectation`, `SoS.PseudoExpectation.Satisfies`, `SoS.Derives`). `Satisfies`
  includes products of inequality constraints, as in the proof of Lemma 10.4.
* The free variables of `𝒜_k` are `FVar d = Fin d ⊕ Fin d` (`v_i`, then `z_i`).
* The program's variables are `PVar n d ι = Fin n ⊕ ((Fin n × Fin d) ⊕ ι)`: the selectors `w_i`,
  the points `Y_{i,a}`, and the auxiliary variables `ι` of the encoding.
* An encoding (`SparseEncoding`) is a set of equations in the variables `Y` and `ι` only (this is
  property (P3), used in the proof of Lemma 10.9), of degree at most `2`, with
  (P1) the extension property (plain, and with the auxiliary norm bounded by the norm of a
  certificate in square form, `SqCert`), and (P2) the degree-`2` derivation of
  `uᵀ Σ_Y u ≤ 1 + η log(1/η)` for every fixed `k`-sparse unit vector `u`.
-/

open MvPolynomial SoS
open scoped BigOperators

noncomputable section

namespace SparseMean

/-! ### The free variables `v, z` and the system `𝒜_k` -/

/-- The free variables of `𝒜_k`: `inl i` is `v_i` and `inr i` is `z_i`. -/
abbrev FVar (d : ℕ) := Fin d ⊕ Fin d

/-- The variable `v_i`. -/
def vX {d : ℕ} (i : Fin d) : MvPolynomial (FVar d) ℝ := X (Sum.inl i)
/-- The variable `z_i`. -/
def zX {d : ℕ} (i : Fin d) : MvPolynomial (FVar d) ℝ := X (Sum.inr i)

/-- The equality axioms of `𝒜_k`, indexed by `i` (`z_i² = z_i`), `i` (`v_i z_i = v_i`) and `()`
(`∑ v_i² = 1`). -/
abbrev AxIdx (d : ℕ) := Fin d ⊕ Fin d ⊕ Unit

/-- The equality axioms `z_i² - z_i`, `v_i z_i - v_i` and `∑ v_i² - 1` of `𝒜_k`. -/
def axPoly {d : ℕ} : AxIdx d → MvPolynomial (FVar d) ℝ
  | Sum.inl i => zX i ^ 2 - zX i
  | Sum.inr (Sum.inl i) => vX i * zX i - vX i
  | Sum.inr (Sum.inr _) => ∑ i, vX i ^ 2 - 1

/-- The inequality axiom `k - ∑ z_i ≥ 0` of `𝒜_k`. -/
def gPoly (d k : ℕ) : MvPolynomial (FVar d) ℝ := C (k : ℝ) - ∑ i, zX i

/-- **The system `𝒜_k`** (10.3) (`eqn:ksparse`): `z_i² = z_i`, `v_i z_i = v_i`, `∑ z_i ≤ k`,
`∑ v_i² = 1`. -/
def akSystem (d k : ℕ) : System (FVar d) where
  ineq := {gPoly d k}
  eq := Set.range axPoly

/-! ### Certifiably bounded sparse variance -/

/-- The empirical mean of real points. -/
def meanR {n d : ℕ} (y : Fin n → Vec d) (a : Fin d) : ℝ := (1 / n : ℝ) * ∑ i, y i a

/-- The empirical covariance `Σ_Y` of real points. -/
def covR {n d : ℕ} (y : Fin n → Vec d) (a b : Fin d) : ℝ :=
  (1 / n : ℝ) * ∑ i, (y i a - meanR y a) * (y i b - meanR y b)

/-- The polynomial `1 + η log(1/η) - vᵀ S v` in the free variables. -/
def certPoly {d : ℕ} (η : ℝ) (S : Fin d → Fin d → ℝ) : MvPolynomial (FVar d) ℝ :=
  C (1 + η * Real.log (1 / η)) - ∑ a, ∑ b, C (S a b) * (vX a * vX b)

/-- **Certifiably bounded sparse variance** (10.4) (`eqn:sparse-cert`):
`𝒜_k ⊢₄ {vᵀ Σ_Y v ≤ 1 + η log(1/η)}` for real points `Y`. -/
def CertBounded {n d : ℕ} (k : ℕ) (η : ℝ) (y : Fin n → Vec d) : Prop :=
  ∃ (q : ℕ) (Z : ℝ), Derives (akSystem d k) 4 q Z (certPoly η (covR y))

/-- A certificate of (10.4) in square form: `1 + η log(1/η) - vᵀ S v = ∑ₗ aₗ pₗ + ∑ⱼ qⱼ² +
(k - ∑ zᵢ) ∑ⱼ q'ⱼ²`, every term of degree at most `4` (Equation (3) of DKKPP22 with `t = 4`, plus
the multiplier of the inequality axiom). -/
structure SqCert (d k : ℕ) (η : ℝ) (S : Fin d → Fin d → ℝ) where
  /-- The multipliers of the equality axioms. -/
  p : AxIdx d → MvPolynomial (FVar d) ℝ
  /-- The number of squares. -/
  nq : ℕ
  /-- The squares. -/
  q : Fin nq → MvPolynomial (FVar d) ℝ
  /-- The number of squares in the multiplier of `k - ∑ zᵢ`. -/
  nq' : ℕ
  /-- The squares in the multiplier of `k - ∑ zᵢ`. -/
  q' : Fin nq' → MvPolynomial (FVar d) ℝ
  deg_p : ∀ l, (p l).totalDegree + (axPoly l).totalDegree ≤ 4
  deg_q : ∀ j, 2 * (q j).totalDegree ≤ 4
  deg_q' : ∀ j, 2 * (q' j).totalDegree + (gPoly d k).totalDegree ≤ 4
  eq : certPoly η S = ∑ l, axPoly l * p l + ∑ j, q j ^ 2 + gPoly d k * ∑ j, q' j ^ 2

/-- The squared coefficient norm of a certificate in square form: the sum of the squared
Euclidean norms of the coefficient vectors of all `pₗ`, `qⱼ` and `q'ⱼ`. -/
def SqCert.normSq {d k : ℕ} {η : ℝ} {S : Fin d → Fin d → ℝ} (c : SqCert d k η S) : ℝ :=
  ∑ l, coeffNorm (c.p l) ^ 2 + ∑ j, coeffNorm (c.q j) ^ 2 + ∑ j, coeffNorm (c.q' j) ^ 2

/-! ### Polynomials in the points `Y` -/

section YPoly

variable {n d : ℕ} {ι : Type*}

/-- The variable `Y_{i,a}`, among the variables `Y` and the auxiliaries `ι`. -/
def yV (i : Fin n) (a : Fin d) : MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ := X (Sum.inl (i, a))

/-- The mean `μ_a = (1/n) ∑ᵢ Y_{i,a}` as a polynomial. -/
def meanV (a : Fin d) : MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ :=
  C (1 / n : ℝ) * ∑ i : Fin n, yV i a

/-- The covariance entry `(Σ_Y)_{ab}` as a polynomial. -/
def covV (a b : Fin d) : MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ :=
  C (1 / n : ℝ) * ∑ i : Fin n, (yV i a - meanV a) * (yV i b - meanV b)

/-- The polynomial `1 + η log(1/η) - uᵀ Σ_Y u` for a fixed vector `u`. -/
def targetPoly (η : ℝ) (u : Vec d) : MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ :=
  C (1 + η * Real.log (1 / η)) - ∑ a, ∑ b, C (u a * u b) * covV a b

/-- The assignment of real points to the variables `Y`, and of `aux` to the auxiliaries. -/
def yAssign (y : Fin n → Vec d) (aux : ι → ℝ) : (Fin n × Fin d) ⊕ ι → ℝ :=
  Sum.elim (fun p => y p.1 p.2) aux

end YPoly

/-! ### Encodings of (10.4) -/

/-- **An encoding `𝒱_Y` of (10.4)** with the properties used by the paper (Section 10.2, after
(10.4)): equations of degree at most `2` in the points `Y` and auxiliary variables only (P3);
(P1) real points satisfying (10.4) extend to a solution, and a certificate of squared norm `B`
in square form extends with auxiliary values of squared norm at most `B`; (P2) for every fixed
`k`-sparse unit vector `u`, the equations prove `uᵀ Σ_Y u ≤ 1 + η log(1/η)` in degree `2`. -/
structure SparseEncoding (n d k : ℕ) (η : ℝ) where
  /-- The auxiliary variables. -/
  Aux : Type
  [fintype : Fintype Aux]
  /-- The equations `𝒱_Y`. -/
  eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ Aux) ℝ)
  deg_le : ∀ e ∈ eqs, e.totalDegree ≤ 2
  /-- (P1), plain form. -/
  extend : ∀ y : Fin n → Vec d, CertBounded k η y →
    ∃ aux : Aux → ℝ, ∀ e ∈ eqs, eval (yAssign y aux) e = 0
  /-- (P1), norm-bounded form. -/
  extend_norm : ∀ (y : Fin n → Vec d) (c : SqCert d k η (covR y)),
    ∃ aux : Aux → ℝ, (∀ e ∈ eqs, eval (yAssign y aux) e = 0) ∧ ∑ x, aux x ^ 2 ≤ c.normSq
  /-- (P2). -/
  derive : ∀ u : Vec d, ‖u‖ = 1 → IsSparse k u →
    ∃ Z : ℝ, Derives ⟨∅, eqs⟩ 2 0 Z (targetPoly η u)

attribute [instance] SparseEncoding.fintype

/-! ### The program `𝒫_{X,T}` and certifiable means -/

/-- The variables of the program: `w_i`, then `Y_{i,a}` and the auxiliaries. -/
abbrev PVar (n d : ℕ) (ι : Type) := Fin n ⊕ ((Fin n × Fin d) ⊕ ι)

section Program

variable {n d : ℕ} {ι : Type}

/-- The selector `w_i`. -/
def wP (i : Fin n) : MvPolynomial (PVar n d ι) ℝ := X (Sum.inl i)
/-- The point variable `Y_{i,a}`. -/
def yP (i : Fin n) (a : Fin d) : MvPolynomial (PVar n d ι) ℝ := X (Sum.inr (Sum.inl (i, a)))

/-- The cardinality constraint `∑ wᵢ - n + T ≥ 0`. -/
def cardPoly (n : ℕ) (T : ℕ) : MvPolynomial (PVar n d ι) ℝ :=
  ∑ i, wP i + C ((T : ℝ) - n)

/-- **The program `𝒫_{X,T}`** (Section 10.2): `wᵢ² = wᵢ`, `wᵢ (Y_{i,a} - X_{i,a}) = 0`,
`∑ wᵢ ≥ n - T`, and the equations `𝒱_Y` (renamed into the program's variables). -/
def progSystem (eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)) (X : Fin n → Vec d)
    (T : ℕ) : System (PVar n d ι) where
  ineq := {cardPoly n T}
  eq := Set.range (fun i : Fin n => wP i ^ 2 - wP i) ∪
    Set.range (fun p : Fin n × Fin d => wP p.1 * (yP p.1 p.2 - C (X p.1 p.2))) ∪
    rename Sum.inr '' eqs

/-- The mean `μ_a = (1/n) ∑ᵢ Y_{i,a}` in the program's variables. -/
def meanP (a : Fin d) : MvPolynomial (PVar n d ι) ℝ := C (1 / n : ℝ) * ∑ i, yP i a

/-- `Ẽ[μ] ∈ ℝ^d`. -/
def pEMean {ℓ : ℕ} (E : PseudoExpectation (PVar n d ι) ℓ) : Vec d :=
  WithLp.toLp 2 fun a => E (meanP a)

/-- **Certifiable means** `𝓜_T(X)` (Definition 10.3, `def:sparse-estimates`) for an encoding:
the `μ̃` for which a degree-`8` pseudoexpectation satisfying `𝒫_{X,T}` has
`‖μ̃ - Ẽ[μ]‖_{2,k} ≤ ψ(η)`, `‖μ̃‖₂ ≤ R` and `‖A(μ̃)‖₂ ≤ 2R` (10.5). -/
def certMeans {m : ℕ} (eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)) (k : ℕ) (R η : ℝ)
    (A : Vec d →ₗ[ℝ] Vec m) (X : Fin n → Vec d) (T : ℕ) : Set (Vec d) :=
  {x | ∃ E : PseudoExpectation (PVar n d ι) 8, E.Satisfies (progSystem eqs X T) ∧
    sparseNorm k (x - pEMean E) ≤ psi η ∧ ‖x‖ ≤ R ∧ ‖A x‖ ≤ 2 * R}

end Program

end SparseMean
