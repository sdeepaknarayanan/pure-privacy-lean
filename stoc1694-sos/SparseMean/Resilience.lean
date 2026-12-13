import SparseMean.SoS.Defs

/-!
# Resilient samples (Definition 10.20) and Lemma 10.21 as a hypothesis

* `Resilient k η C_res μ⋆ X⋆`: Definition 10.20 (`def:sparse-regular`), with the constant `C_res`
  as a parameter and condition 4 the certificate (10.4) (`CertBounded`).
* `GaussianResilient`: Lemma 10.21 (`lem:sparse-regular`), stated literally; an explicit
  hypothesis (not proved in Lean).
-/

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace SparseMean

/-- **Definition 10.20** (`def:sparse-regular`, resilient samples) with constant `C_res`:
1. `‖(1/n) ∑ᵢ X⋆ᵢ - μ⋆‖_{2,k} ≤ ψ(η)`;
2. `(1/n) ∑ᵢ ⟨X⋆ᵢ - μ⋆, u⟩² ≥ 1 - η log(1/η)` for every `k`-sparse unit `u`;
3. `(1/n) ∑_{i ∈ B} ⟨X⋆ᵢ - μ⋆, u⟩² ≤ C_res ρ log(1/ρ)` for every `ρ ∈ [η, 1/8]`, every `k`-sparse
   unit `u` and every `B ⊆ [n]` with `|B| ≤ ρ n`;
4. the points have certifiably bounded sparse variance (10.4). -/
def Resilient {n d : ℕ} (k : ℕ) (η Cres : ℝ) (μs : Vec d) (Xs : Fin n → Vec d) : Prop :=
  sparseNorm k ((1 / n : ℝ) • ∑ i, Xs i - μs) ≤ psi η ∧
  (∀ u : Vec d, ‖u‖ = 1 → IsSparse k u →
    1 - η * Real.log (1 / η) ≤ (1 / n : ℝ) * ∑ i, inner ℝ (Xs i - μs) u ^ 2) ∧
  (∀ ρ : ℝ, η ≤ ρ → ρ ≤ 1 / 8 → ∀ u : Vec d, ‖u‖ = 1 → IsSparse k u →
    ∀ B : Finset (Fin n), (B.card : ℝ) ≤ ρ * n →
      (1 / n : ℝ) * ∑ i ∈ B, inner ℝ (Xs i - μs) u ^ 2 ≤ Cres * (ρ * Real.log (1 / ρ))) ∧
  CertBounded k η Xs

/-- **Lemma 10.21** (`lem:sparse-regular`, Gaussian samples are resilient). There are absolute
constants `C, C_res > 0` such that for `η ∈ (0, 1/8]`, `β ∈ (0, 1)` and
`n ≥ C (k² log d + log(1/β))/ψ(η)²`, independent samples from `N(μ⋆, I_d)` are `η`-resilient
around `μ⋆` with probability at least `1 - β` (standing assumptions of Section 10:
`1 ≤ k ≤ d`, `d ≥ 2`). A lemma of the paper; an explicit hypothesis here. -/
def GaussianResilient : Prop :=
  ∃ C Cres : ℝ, 0 < C ∧ 0 < Cres ∧
    ∀ (n d k : ℕ) (η β : ℝ) (μs : Vec d), 1 ≤ k → k ≤ d → 2 ≤ d → 0 < η → η ≤ 1 / 8 →
      0 < β → β < 1 → C * (k ^ 2 * Real.log d + Real.log (1 / β)) / psi η ^ 2 ≤ n →
      sampleLaw μs n {Xs | ¬ Resilient k η Cres μs Xs} ≤ ENNReal.ofReal β

end SparseMean
