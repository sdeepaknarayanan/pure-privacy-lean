module

public import MaxCut.SolverBridge
public import MaxCut.Score

/-!
# The public decoder through sos-lean's solver

With rational weights `b`, a rational sketch map `Z` and a rational query `v`, the decoder asks the
solver to minimize `∑ₗ Ẽ[pₗ - vₗ]²` over degree-`ℓ` pseudo-expectations satisfying `xᵢ² = 1`
and the ball, where `pₗ = ∑ᵢⱼ Zₗᵢⱼ bᵢ bⱼ xᵢ xⱼ`, so that `Ẽ[pₗ] - vₗ` is the `l`-th coordinate of
`sketch(S X(Ẽ) S) - v`. It then repairs the output.

`decoder_bound`: if the output `Ẽ` satisfies `xᵢ² = 1` up to `η'`, is within `γ` of optimal among
the valid functionals, and the repair moves each `Ẽ[pₗ]` by at most `Δ`, then the repaired
functional `L` satisfies, for every valid `L'`,

`‖sketch(S X(L) S) - v‖ ≤ ‖sketch(S X(L') S) - v‖ + √γ + √k Δ`.

This is the decoder tolerance `ξ = √γ + √k Δ` of Lemma 9.14.
-/

@[expose] public section

open MvPolynomial Matrix SoS SoS.Solver

namespace MaxCut

variable {n k : ℕ}

/-- `pₗ = ∑ᵢⱼ Zₗᵢⱼ bᵢ bⱼ xᵢ xⱼ`. -/
noncomputable def sketchPoly (Z : Fin k → Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (l : Fin k) :
    Poly n :=
  ∑ i, ∑ j, C (Z l i j * b i * b j) * (X i * X j)

theorem apply_sketchPoly (Z : Fin k → Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (L : Fnl n)
    (l : Fin k) :
    L (sketchPoly Z b l) = (sketch Z (weightS b * pmom L * weightS b)) l := by
  show _ = frob (Z l) (weightS b * pmom L * weightS b)
  simp only [sketchPoly, map_sum, ← smul_eq_C_mul, map_smul, smul_eq_mul, frob,
    weightS, diagonal_mul, mul_diagonal, pmom]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem totalDegree_sketchPoly (Z : Fin k → Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (l : Fin k) : (sketchPoly Z b l).totalDegree ≤ 2 := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦ ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact totalDegree_X_mul_X i j

/-- The squared distance as a sum over coordinates. -/
theorem norm_sketch_sub_sq (Z : Fin k → Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (L : Fnl n)
    (v : EuclideanSpace ℝ (Fin k)) :
    ‖sketch Z (weightS b * pmom L * weightS b) - v‖ ^ 2 = ∑ l, (L (sketchPoly Z b l) - v l) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, apply_sketchPoly]

/-- **The decoder bound.** -/
theorem decoder_bound (Z : Fin k → Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (v : EuclideanSpace ℝ (Fin k)) {ℓ : ℕ} (E : PseudoExpectation (Fin n) ℓ) {γ θ Δ : ℝ}
    (hγ : 0 ≤ γ) (hΔ : 0 ≤ Δ)
    (hopt : ∀ L' : Fnl n, Valid L' ℓ →
      ∑ l, (E (sketchPoly Z b l) - v l) ^ 2 ≤ ∑ l, (L' (sketchPoly Z b l) - v l) ^ 2 + γ)
    (hmove : ∀ l, |repair E θ (sketchPoly Z b l) - E (sketchPoly Z b l)| ≤ Δ)
    {L' : Fnl n} (hL' : Valid L' ℓ) :
    ‖sketch Z (weightS b * pmom (repair E θ) * weightS b) - v‖ ≤
      ‖sketch Z (weightS b * pmom L' * weightS b) - v‖ + Real.sqrt γ + Real.sqrt k * Δ := by
  set d' := ‖sketch Z (weightS b * pmom L' * weightS b) - v‖
  -- the solver's point `Ẽ`, as a vector
  set wE : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun l ↦ E (sketchPoly Z b l) - v l
  have hwE : ‖wE‖ ^ 2 ≤ d' ^ 2 + γ := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      norm_sketch_sub_sq]
    simpa [wE, Real.norm_eq_abs, sq_abs] using hopt L' hL'
  have hwE' : ‖wE‖ ≤ d' + Real.sqrt γ := by
    have h0 : 0 ≤ d' := norm_nonneg _
    have : ‖wE‖ ≤ Real.sqrt (d' ^ 2 + γ) := by
      rw [← Real.sqrt_sq (norm_nonneg wE)]; exact Real.sqrt_le_sqrt hwE
    refine this.trans ?_
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt hγ, Real.sqrt_nonneg γ]
  -- the repair moves the vector by at most `√k Δ`
  set u : EuclideanSpace ℝ (Fin k) :=
    sketch Z (weightS b * pmom (repair E θ) * weightS b) - v - wE
  have hu : ‖u‖ ≤ Real.sqrt k * Δ := by
    rw [EuclideanSpace.norm_eq]
    have hcoord : ∀ l, ‖u l‖ ^ 2 ≤ Δ ^ 2 := fun l ↦ by
      have : u l = repair E θ (sketchPoly Z b l) - E (sketchPoly Z b l) := by
        simp only [u, wE, PiLp.sub_apply, PiLp.toLp_apply, ← apply_sketchPoly]; ring
      rw [this, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hmove l) 2
    calc Real.sqrt (∑ l, ‖u l‖ ^ 2) ≤ Real.sqrt (∑ _l : Fin k, Δ ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun l _ ↦ hcoord l)
      _ = Real.sqrt k * Δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hΔ]
  have hsplit : sketch Z (weightS b * pmom (repair E θ) * weightS b) - v = wE + u := by
    simp only [u]; abel
  rw [hsplit]
  calc ‖wE + u‖ ≤ ‖wE‖ + ‖u‖ := norm_add_le _ _
    _ ≤ d' + Real.sqrt γ + Real.sqrt k * Δ := by linarith

end MaxCut
