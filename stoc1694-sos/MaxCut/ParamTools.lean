module

public import MaxCut.UtilityFinal

@[expose] public section

/-!
# Tools for choosing the parameters

* `clogQ x = ⌈log₂ ⌈x⌉⌉`, with `x ≤ 2^{clogQ x}` (`le_two_pow_clogQ`);
* `card_levels_le`: at most `2ⁿ` multilinear monomials;
* `enclB_le`: the solver's a priori bound is at most `(1 + 3n)^{D/2}` for accuracies with
  `η + γ ≤ 1`;
* `enclδ_le`, `ω_le`: the repair error and the walk's table width are linear in a small accuracy
  `ι` (with `η = γ = ι`, `θ = 2ι D 2ⁿ`).
-/

set_option autoImplicit false

open MvPolynomial SoS SoS.Solver PurePrivacy1694 PurePrivacy1694.SBMPartial
  PurePrivacy1694.SBMPartial.Grid SBM1694FiniteWalk PurePrivacy1694.SBM

namespace MaxCut

/-- `⌈log₂ ⌈x⌉⌉`. -/
def clogQ (x : ℚ) : ℕ := Nat.clog 2 ⌈x⌉₊

theorem le_two_pow_clogQ (x : ℚ) : x ≤ 2 ^ clogQ x := by
  have h1 := Nat.le_ceil x
  have h2 : ⌈x⌉₊ ≤ 2 ^ clogQ x := Nat.le_pow_clog one_lt_two _
  calc x ≤ (⌈x⌉₊ : ℚ) := h1
    _ ≤ ((2 ^ clogQ x : ℕ) : ℚ) := by exact_mod_cast h2
    _ = 2 ^ clogQ x := by push_cast; rfl

theorem le_two_pow_clogQ_real (x : ℚ) : (x : ℝ) ≤ 2 ^ clogQ x := by
  have := le_two_pow_clogQ x
  exact_mod_cast this

/-- `c 2^{-clogQ x} ≤ c / x` for `c ≥ 0`, `x > 0`. -/
theorem inv_two_pow_clogQ_le {x : ℚ} (hx : 0 < x) : ((2 : ℝ) ^ clogQ x)⁻¹ ≤ 1 / (x : ℝ) := by
  rw [one_div]
  exact inv_anti₀ (by exact_mod_cast hx) (le_two_pow_clogQ_real x)

variable {n : ℕ}

theorem card_levels_le (k : ℕ) :
    ((Duality.Boolean.levels k : Finset (Finset (Fin n))).card : ℝ) ≤ 2 ^ n := by
  have h := Finset.card_le_univ (Duality.Boolean.levels k : Finset (Finset (Fin n)))
  rw [Fintype.card_finset, Fintype.card_fin] at h
  exact_mod_cast h

theorem coeffNorm_ball_le : coeffNorm ((C (n : ℝ) - ∑ i : Fin n, X i ^ 2 : Poly n)) ≤ 2 * n := by
  refine (coeffNorm_le_coeffNorm1 _).trans ?_
  refine (coeffNorm1_sub_le _ _).trans ?_
  rw [coeffNorm1_C, coeffNorm1_sum_X_sq, Fintype.card_fin, abs_of_nonneg (Nat.cast_nonneg n)]
  linarith

theorem enclB_le (D : ℕ) {η γ : ℚ} (hη : 0 ≤ η) (hγ : 0 ≤ γ) (h1 : (η : ℝ) + γ ≤ 1) :
    enclB n D η γ ≤ (1 + 3 * n) ^ (D / 2) := by
  unfold enclB
  have hc := coeffNorm_ball_le (n := n)
  have hc0 := coeffNorm_nonneg ((C (n : ℝ) - ∑ i : Fin n, X i ^ 2 : Poly n))
  have : (0 : ℝ) ≤ η := by exact_mod_cast hη
  have : (0 : ℝ) ≤ γ := by exact_mod_cast hγ
  refine pow_le_pow_left₀ (by positivity) ?_ _
  nlinarith

theorem enclB_nonneg (D : ℕ) {η γ : ℚ} (hη : 0 ≤ η) (hγ : 0 ≤ γ) : 0 ≤ enclB n D η γ := by
  unfold enclB
  have := coeffNorm_nonneg ((C (n : ℝ) - ∑ i : Fin n, X i ^ 2 : Poly n))
  have : (0 : ℝ) ≤ η := by exact_mod_cast hη
  have : (0 : ℝ) ≤ γ := by exact_mod_cast hγ
  positivity

/-- The repair error at accuracy `ι`. -/
theorem enclδ_le (D : ℕ) {ι : ℚ} (hι : 0 ≤ ι) (hι1 : (ι : ℝ) ≤ 1 / 2) {Q : ℝ} (hQ : 0 ≤ Q) :
    enclδ n D ι ι (2 * ι * D * 2 ^ n) Q ≤
      ι * (4 * Q + 2 * D * 2 ^ n * (Q + Q * (1 + 3 * n) ^ (D / 2))) := by
  unfold enclδ
  have hB := enclB_le (n := n) D hι hι (by linarith)
  have hB0 := enclB_nonneg (n := n) D hι hι
  have hιr : (0 : ℝ) ≤ ι := by exact_mod_cast hι
  push_cast
  have : Q * enclB n D ι ι ≤ Q * (1 + 3 * n) ^ (D / 2) := mul_le_mul_of_nonneg_left hB hQ
  have h2 : (0 : ℝ) ≤ 2 * ι * D * 2 ^ n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left this h2]

theorem theta_ok (D : ℕ) {ι : ℚ} (hι : 0 ≤ ι) :
    ((ι : ℝ) + ι) * D * ((Duality.Boolean.levels (D / 2) : Finset (Finset (Fin n))).card) ≤
      ((2 * ι * D * 2 ^ n : ℚ) : ℝ) := by
  have := card_levels_le (n := n) (D / 2)
  have hιr : (0 : ℝ) ≤ ι := by exact_mod_cast hι
  push_cast
  have : (0 : ℝ) ≤ (ι + ι) * D := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (card_levels_le (n := n) (D / 2)) this]

/-- `N! ≥ 2^{N-1}`, so the Taylor remainder is at most `4/2^N`. -/
theorem expErr_le {N : ℕ} (hN : 1 ≤ N) : (expErr N : ℝ) ≤ 4 / 2 ^ N := by
  have hfact : ∀ N : ℕ, (2 : ℝ) ^ N ≤ 2 * N.factorial := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      rcases Nat.eq_zero_or_pos N with h | h
      · subst h; norm_num
      · have h1 : (1 : ℝ) ≤ N := by exact_mod_cast h
        have h2 : (2 : ℝ) ≤ N + 1 := by linarith
        have h3 : (0 : ℝ) ≤ N.factorial := by positivity
        nlinarith
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hf := hfact N
  have hfp : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  simp only [expErr]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end MaxCut
