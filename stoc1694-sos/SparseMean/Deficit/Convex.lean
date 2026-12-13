import SparseMean.Deficit.Defs

/-!
# Convexity facts for the deficit

`DEFICIT.md` §3.3 (Lemma Q) and §3.4 (Lipschitz bound):
* approximate satisfaction is preserved by convex combinations of pseudoexpectations, since every
  condition is a linear inequality in `Ẽ`;
* the proximity distance `‖A Ẽ[μ̃] - θ‖₂` is jointly convex in `(Ẽ, θ)` and `1`-Lipschitz in `θ`.
-/

open MvPolynomial SoS
open scoped BigOperators

noncomputable section

namespace SparseMean.Deficit

variable {σ : Type*} {ℓ : ℕ}

/-- Approximate satisfaction is convex. -/
theorem pEConvex_approxSatisfies {E₁ E₂ : PseudoExpectation σ ℓ} {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) {A : System σ} {a : ℝ} (hE₁ : E₁.ApproxSatisfies A a)
    (hE₂ : E₂.ApproxSatisfies A a) : (pEConvex E₁ E₂ h0 h1).ApproxSatisfies A a := by
  have h1t : 0 ≤ 1 - t := by linarith
  refine ⟨fun S hS s hs hd => ?_, fun h hh r hd => ?_⟩
  · have e1 := hE₁.1 S hS s hs hd
    have e2 := hE₂.1 S hS s hs hd
    rw [pEConvex_apply]
    nlinarith [mul_le_mul_of_nonneg_left e1 h0, mul_le_mul_of_nonneg_left e2 h1t]
  · have e1 := hE₁.2 h hh r hd
    have e2 := hE₂.2 h hh r hd
    rw [pEConvex_apply]
    calc |t * E₁ (r * h) + (1 - t) * E₂ (r * h)|
        ≤ |t * E₁ (r * h)| + |(1 - t) * E₂ (r * h)| := abs_add_le _ _
      _ = t * |E₁ (r * h)| + (1 - t) * |E₂ (r * h)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg h1t]
      _ ≤ t * (a * coeffNorm r * coeffNorm h) + (1 - t) * (a * coeffNorm r * coeffNorm h) := by
          gcongr
      _ = a * coeffNorm r * coeffNorm h := by ring

variable {n d m : ℕ} {ι : Type}

/-- The Euclidean vector `A Ẽ[μ̃] - θ`. -/
def proxVec (P : Params d m) {ℓ : ℕ} (E : PseudoExpectation (DVar n d ι) ℓ) (θ : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i => ∑ j, P.A i j * meanT E j - θ i

theorem proxDist_eq_norm (P : Params d m) {ℓ : ℕ} (E : PseudoExpectation (DVar n d ι) ℓ)
    (θ : Fin m → ℝ) : proxDist P E θ = ‖proxVec P E θ‖ := by
  rw [EuclideanSpace.norm_eq, proxDist]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp [proxVec, sq_abs]

theorem meanT_pEConvex {E₁ E₂ : PseudoExpectation (DVar n d ι) ℓ} {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) (j : Fin d) :
    meanT (pEConvex E₁ E₂ h0 h1) j = t * meanT E₁ j + (1 - t) * meanT E₂ j := rfl

/-- The proximity distance is jointly convex. -/
theorem proxDist_pEConvex_le (P : Params d m) {E₁ E₂ : PseudoExpectation (DVar n d ι) ℓ} {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) (θ₁ θ₂ : Fin m → ℝ) :
    proxDist P (pEConvex E₁ E₂ h0 h1) (fun i => t * θ₁ i + (1 - t) * θ₂ i) ≤
      t * proxDist P E₁ θ₁ + (1 - t) * proxDist P E₂ θ₂ := by
  have h1t : 0 ≤ 1 - t := by linarith
  have hv : proxVec P (pEConvex E₁ E₂ h0 h1) (fun i => t * θ₁ i + (1 - t) * θ₂ i) =
      t • proxVec P E₁ θ₁ + (1 - t) • proxVec P E₂ θ₂ := by
    ext i
    simp only [proxVec, meanT_pEConvex, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    simp only [mul_add, Finset.sum_add_distrib, mul_sub]
    rw [Finset.mul_sum, Finset.mul_sum]
    have e1 : ∀ j, P.A i j * (t * meanT E₁ j) = t * (P.A i j * meanT E₁ j) := fun j => by ring
    have e2 : ∀ j, P.A i j * ((1 - t) * meanT E₂ j) = (1 - t) * (P.A i j * meanT E₂ j) :=
      fun j => by ring
    simp only [e1, e2]
    ring
  rw [proxDist_eq_norm, proxDist_eq_norm, proxDist_eq_norm, hv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg h1t]

/-- The proximity distance is `1`-Lipschitz in `θ`. -/
theorem proxDist_le_add (P : Params d m) {ℓ : ℕ} (E : PseudoExpectation (DVar n d ι) ℓ)
    (θ θ' : Fin m → ℝ) :
    proxDist P E θ' ≤ proxDist P E θ + ‖(WithLp.toLp 2 (θ' - θ) : EuclideanSpace ℝ (Fin m))‖ := by
  rw [proxDist_eq_norm, proxDist_eq_norm]
  have : proxVec P E θ' = proxVec P E θ - WithLp.toLp 2 (θ' - θ) := by
    ext i; simp [proxVec]
  rw [this]
  exact norm_sub_le _ _

end SparseMean.Deficit
