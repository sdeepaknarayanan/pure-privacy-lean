import Solutions.KSMainStatement

set_option autoImplicit false

/-!
# Lemma 8.6, split into its two published inputs

The finite algorithm (Appendix A.4.1) computes the certificate matrix in exact
rational arithmetic, so the parameter `t` of the filtered Bethe-Hessian must be
rational. The original hypothesis `WalkWitnessAndInertia` of
`Solutions/KSMainStatement.lean` gives one real `t`. It is KEPT unchanged, together
with every theorem proved from it; this file adds a second form.

Lemma 8.6 (submitted p.67) combines two published inputs:

* the walk witness, from [MRW24, Algorithm 4.1 and Lemma 5.14], at one `t`
  slightly above `1/(dγ)`: `WalkWitness`;
* the inertia bound. [BLM18, Theorem 4] shows that, with probability tending to
  one, the non-backtracking matrix has the outliers `d` and `dγ` and all other
  eigenvalues at most `√d + o(1)` in modulus; [MRW24, Lemma 5.4] then bounds the
  number of negative eigenvalues of the Bethe-Hessian `I - t A + t² (D - I)` at
  every `t ∈ (0, 1/√d)` by the number of real non-backtracking eigenvalues above
  `1/t`. Together: at most two negative eigenvalues, for every fixed `t` in the
  interval: `BetheHessianInertia`.

`BetheHessianInertia` speaks about the ORIGINAL, untruncated Bethe-Hessian, as
the sources do. The passage to the paper's truncated `filteredBetheHessian` and
to a nearby rational `t` are proved, not assumed (other files).

This file contains definitions and one bridge lemma only.
-/

open scoped BigOperators

namespace PurePrivacy1694.KSMain

/-! ## Parametrized forms of the two clauses of Lemma 8.6 -/

/-- The walk-witness clause of Lemma 8.6 at fixed parameters `B, ℓ, t, α_w`. -/
def WalkWitnessAt (d γ : ℝ) (B ℓ : ℕ) (t αw : ℝ) : Prop :=
  Filter.Tendsto
    (fun n : ℕ => eventProb (randomLabelSBM d γ n)
      {p : Label n × Graph n |
        αw ≤ (1 / (n : ℝ)) *
          signQuadForm
            (walkMatrix B ℓ p.2 * filteredBetheHessian B t p.2 * walkMatrix B ℓ p.2)
            p.1})
    Filter.atTop (nhds 1)

/-- The inertia clause of Lemma 8.6 for the TRUNCATED filtered Bethe-Hessian at
fixed `B, t`. -/
def TruncatedInertiaAt (d γ : ℝ) (B : ℕ) (t : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    ∀ x : Label n, Balanced x →
      1 - δ ≤ eventProb (sbmLaw d γ x)
        {G | positiveEigenvalues (filteredBetheHessian B t G) ≤ 2}

/-- Both clauses of Lemma 8.6 at fixed parameters. -/
def WalkWitnessAndInertiaAt (d γ : ℝ) (B ℓ : ℕ) (t αw : ℝ) : Prop :=
  WalkWitnessAt d γ B ℓ t αw ∧ TruncatedInertiaAt d γ B t

/-- The original hypothesis follows from its parametrized form. -/
theorem walkWitnessAndInertia_of_at {d γ : ℝ} {B ℓ : ℕ} {t αw : ℝ}
    (hℓ : 1 ≤ ℓ) (ht1 : 1 / (d * γ) < t) (ht2 : t < 1 / Real.sqrt d) (hαw : 0 < αw)
    (h : WalkWitnessAndInertiaAt d γ B ℓ t αw) : WalkWitnessAndInertia d γ :=
  ⟨B, ℓ, t, αw, hℓ, ht1, ht2, hαw, h.1, h.2⟩

/-- The original hypothesis, unpacked into its parametrized form. -/
theorem walkWitnessAndInertia_iff (d γ : ℝ) :
    WalkWitnessAndInertia d γ ↔
      ∃ (B ℓ : ℕ) (t αw : ℝ), 1 ≤ ℓ ∧ 1 / (d * γ) < t ∧ t < 1 / Real.sqrt d ∧ 0 < αw ∧
        WalkWitnessAndInertiaAt d γ B ℓ t αw := by
  constructor
  · rintro ⟨B, ℓ, t, αw, hℓ, h1, h2, hα, hw, hi⟩
    exact ⟨B, ℓ, t, αw, hℓ, h1, h2, hα, hw, hi⟩
  · rintro ⟨B, ℓ, t, αw, hℓ, h1, h2, hα, hw, hi⟩
    exact ⟨B, ℓ, t, αw, hℓ, h1, h2, hα, hw, hi⟩

/-! ## The untruncated Bethe-Hessian and the two published inputs -/

/-- The adjacency matrix of `G`. -/
def adjMatrix {n : ℕ} (G : Graph n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if adj G i j then 1 else 0

/-- The diagonal matrix of degrees of `G`. -/
def degreeMatrix {n : ℕ} (G : Graph n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i => (degree G i : ℝ)

/-- The Bethe-Hessian `H_G(t) = I - t A + t² (D - I)` in the convention of
[MRW24, §4]. The paper's `filteredBetheHessian` is the NEGATIVE of its truncated
version, so positive eigenvalues there correspond to negative eigenvalues here. -/
noncomputable def betheHessian {n : ℕ} (t : ℝ) (G : Graph n) : Matrix (Fin n) (Fin n) ℝ :=
  1 - t • adjMatrix G + t ^ 2 • (degreeMatrix G - 1)

/-- **Walk witness** ([MRW24, Algorithm 4.1 and Lemma 5.14], as used in Lemma 8.6):
there are a degree cutoff `B`, a walk length `ℓ ≥ 1`, a parameter
`1/(dγ) < t < 1/√d` and `α_w > 0` such that the planted quadratic form of
`W_G H_G W_G` is at least `α_w n` with probability tending to one under uniformly
random labels. -/
def WalkWitness (d γ : ℝ) : Prop :=
  ∃ (B ℓ : ℕ) (t αw : ℝ), 1 ≤ ℓ ∧ 1 / (d * γ) < t ∧ t < 1 / Real.sqrt d ∧ 0 < αw ∧
    WalkWitnessAt d γ B ℓ t αw

/-- **Bethe-Hessian inertia** ([BLM18, Theorem 4] with [MRW24, Lemma 5.4]): for every
fixed `t` in `(1/(dγ), 1/√d)`, the untruncated Bethe-Hessian of `G ∼ SBM(d, γ, x)`
has at most two negative eigenvalues (counted as positive roots of the
characteristic polynomial of its negative), with probability tending to one as
even `n → ∞`, uniformly over balanced labellings. -/
def BetheHessianInertia (d γ : ℝ) : Prop :=
  ∀ t : ℝ, 1 / (d * γ) < t → t < 1 / Real.sqrt d →
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ∀ x : Label n, Balanced x →
        1 - δ ≤ eventProb (sbmLaw d γ x)
          {G | positiveEigenvalues (-betheHessian t G) ≤ 2}

end PurePrivacy1694.KSMain
