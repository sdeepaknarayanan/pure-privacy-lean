import Solutions.KSCertificateMatrix

set_option autoImplicit false

/-!
# Quadratic forms and the positive index of a symmetric matrix

Interface for the eigenvalue-count step in the proof of Proposition 8.5 of
STOC 2027 submission 1694 (printed p.70) and for Lemma 8.9 (p.69).

`PosIndexLE M p` says that every subspace on which the quadratic form of `M`
is positive definite has dimension at most `p`. For a real symmetric matrix
this means that `M` has at most `p` positive eigenvalues, but the definition
needs no eigenvalues and no ordering of them, which makes the three steps of
the paper's argument short: removing one positive direction by a rank-one
correction, conjugating by a symmetric matrix, and subtracting a nonnegative
multiple of the identity.

This file contains the two definitions and two rewriting lemmas only.
-/

open scoped BigOperators
open PurePrivacy1694.KSMain

namespace PurePrivacy1694.KSCert

variable {n : ℕ}

/-- The quadratic form `xᵀ M x`. -/
def quadForm (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * M i j * x j

/-- Every subspace on which the quadratic form of `M` is positive definite has
dimension at most `p`. -/
def PosIndexLE (M : Matrix (Fin n) (Fin n) ℝ) (p : ℕ) : Prop :=
  ∀ V : Submodule ℝ (Fin n → ℝ),
    (∀ x ∈ V, x ≠ 0 → 0 < quadForm M x) → Module.finrank ℝ V ≤ p

/-- The quadratic form as a dot product with `M x`. -/
theorem quadForm_eq_dotProduct (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadForm M x = x ⬝ᵥ M.mulVec x := by
  unfold quadForm
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

/-- The signed quadratic form of `KSMainStatement` is `quadForm` at the sign vector. -/
theorem signQuadForm_eq (M : Matrix (Fin n) (Fin n) ℝ) (σ : Label n) :
    signQuadForm M σ = quadForm M fun i => sign (σ i) := rfl

end PurePrivacy1694.KSCert
