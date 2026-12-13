import Mathlib

set_option autoImplicit false

/-!
The final exponential-error accounting in (E62), the utility estimate for Theorem 1.1.
This proves the uniform-in-n analytic conclusion once the six probabilistic
error estimates are established. It does not assume that those estimates have
already been proved for the SBM or assert a running-time theorem.
-/

namespace KS1694Failure

/-- A finite sum of exponential tails has a pure exponential bound after a
fixed cutoff. Both the exponent and the cutoff depend only on the coefficients
and rates, not on a dataset or planted labeling. -/
theorem finite_exponential_sum_eventually {ι : Type*} [Fintype ι] [Nonempty ι]
    (C r : ι → ℝ) (hC : ∀ i, 0 ≤ C i) (hr : ∀ i, 0 < r i) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∑ i, C i * Real.exp (-r i * n)) ≤ Real.exp (-c * n) := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  let M : ℝ := max 1 (∑ i, C i)
  have hM : 0 < M := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _)
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * Real.log M / r j)
  refine ⟨r j / 2, div_pos (hr j) (by norm_num), N, ?_⟩
  intro n hn
  have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hcut : Real.log M ≤ (r j / 2) * n := by
    have hfrac : 2 * Real.log M / r j ≤ (n : ℝ) := hN.trans hnR
    have := (div_le_iff₀ (hr j)).mp hfrac
    nlinarith
  have hMexp : M ≤ Real.exp ((r j / 2) * n) := (Real.log_le_iff_le_exp hM).mp hcut
  calc
    _ ≤ ∑ i, C i * Real.exp (-r j * n) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hC i)
      apply Real.exp_le_exp.mpr
      have hji := hj i (Finset.mem_univ i)
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    _ = (∑ i, C i) * Real.exp (-r j * n) := (Finset.sum_mul _ _ _).symm
    _ ≤ M * Real.exp (-r j * n) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    _ ≤ Real.exp ((r j / 2) * n) * Real.exp (-r j * n) :=
      mul_le_mul_of_nonneg_right hMexp (Real.exp_pos _).le
    _ = Real.exp (-(r j / 2) * n) := by rw [← Real.exp_add]; congr 1; ring

theorem dyadic_decay_eq_exp (k n : ℕ) :
    (2 ^ (k * n) : ℝ)⁻¹ = Real.exp (-((k : ℝ) * Real.log 2) * n) := by
  have heq : -((k : ℝ) * Real.log 2) * n = -((k * n : ℕ) * Real.log 2) := by
    push_cast
    ring
  rw [heq, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]

/-- The six explicit terms of equation (E62). -/
noncomputable def a62Bound (Cg cg Cu cu Cε ξ s h Δ : ℝ) (q₀ n : ℕ) : ℝ :=
  Cg * Real.exp (-cg * n) +
  2 * Real.exp (2 * ξ) * Cu * Real.exp (-cu * n) +
  Cε * Real.exp (-(10 - Real.log 2) * n) +
  5 * Real.exp (2 * ξ) * Real.exp (-(3 * s * h / (32 * Δ)) * n) +
  (2 ^ (30 * n) : ℝ)⁻¹ + 2 * q₀ * (2 ^ (29 * n) : ℝ)⁻¹

/-- A62 implies Theorem 1.1's exponential confidence form, with no hidden
dependence on the planted vector. The six probability estimates themselves
remain separate mathematical obligations. -/
theorem a62_eventually_exponential (Cg cg Cu cu Cε ξ s h Δ : ℝ) (q₀ : ℕ)
    (hCg : 0 ≤ Cg) (hCu : 0 ≤ Cu) (hCε : 0 ≤ Cε)
    (hcg : 0 < cg) (hcu : 0 < cu) (hs : 0 < s) (hh : 0 < h) (hΔ : 0 < Δ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      a62Bound Cg cg Cu cu Cε ξ s h Δ q₀ n ≤ Real.exp (-c * n) := by
  let coeff : Fin 6 → ℝ := ![Cg, 2 * Real.exp (2 * ξ) * Cu, Cε,
    5 * Real.exp (2 * ξ), 1, 2 * q₀]
  let rate : Fin 6 → ℝ := ![cg, cu, 10 - Real.log 2,
    3 * s * h / (32 * Δ), 30 * Real.log 2, 29 * Real.log 2]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogUpper : Real.log 2 ≤ 1 := by
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hc : ∀ i, 0 ≤ coeff i := by
    intro i
    fin_cases i <;> norm_num [coeff] <;> positivity
  have hr : ∀ i, 0 < rate i := by
    intro i
    fin_cases i <;> norm_num [rate]
    all_goals first | positivity | linarith
  obtain ⟨c, hcpos, N, hN⟩ := finite_exponential_sum_eventually coeff rate hc hr
  refine ⟨c, hcpos, N, ?_⟩
  intro n hn
  have hb := hN n hn
  have heq : (∑ i, coeff i * Real.exp (-rate i * n)) =
      a62Bound Cg cg Cu cu Cε ξ s h Δ q₀ n := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, coeff, rate,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one,
      one_mul, add_zero, a62Bound, dyadic_decay_eq_exp]
    norm_num only [Nat.cast_ofNat]
    ring
  rwa [heq] at hb

end KS1694Failure
