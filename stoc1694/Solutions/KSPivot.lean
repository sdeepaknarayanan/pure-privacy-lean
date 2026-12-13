import Solutions.KSPosIndex

set_option autoImplicit false

open scoped BigOperators

namespace PurePrivacy1694.KSCert

/-!
# Lemma 8.25: the positive polynomial pivot

For a symmetric matrix `H` with nonnegative off-diagonal entries and absolute
row sums at most `K₀`, put `U = 1 + (1 / K₀) • H`. The matrix `U` is symmetric,
positive semidefinite, entrywise nonnegative, and has row sums at most `2`.
If some vector `r` with entries of size `Rw / √n` has `ηw ≤ rᵀ H r`, then the
vector `h = U ^ k 𝟙` has `hᵀ H h ≥ n K₀ / k` for an integer `k` depending only
on `K₀, Rw, ηw`.

The proof uses the moments `m_j = xᵀ U ^ j x`. Positive semidefiniteness of
`U` gives `m_{j+2} - 2 c m_{j+1} + c² m_j ≥ 0` for every real `c`, because the
left side is `xᵀ U ^ j (U - c) ² x`. With `c = 1 + ρ` this propagates the
growth `m_1 ≥ (1 + ρ) m_0` to all `j`; with `c = 1` it says that the moments
form a convex sequence. No eigenvalues are needed.
-/

open Matrix

section Scalar

/-- A sequence with `m (j + 2) - 2 c m (j + 1) + c² m j ≥ 0` for all `c` keeps a
growth factor `q ≥ 0` once it has it between the first two terms. -/
private theorem seq_pow_le {m : ℕ → ℝ}
    (h : ∀ (j : ℕ) (c : ℝ), 0 ≤ m (j + 2) - 2 * c * m (j + 1) + c ^ 2 * m j)
    (q : ℝ) (hq : 0 ≤ q) (h0 : q * m 0 ≤ m 1) : ∀ j, q ^ j * m 0 ≤ m j := by
  have hstep : ∀ j, q * m j ≤ m (j + 1) := by
    intro j
    induction j with
    | zero => exact h0
    | succ j ih =>
      have h1 := h j q
      have h2 := mul_le_mul_of_nonneg_left ih hq
      show q * m (j + 1) ≤ m (j + 2)
      nlinarith [h1, h2]
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    calc q ^ (j + 1) * m 0 = q * (q ^ j * m 0) := by ring
      _ ≤ q * m j := mul_le_mul_of_nonneg_left ih hq
      _ ≤ m (j + 1) := hstep j

/-- For a convex sequence, the total increase over the first `N` steps is at most
`N` times the next increment. -/
private theorem seq_convex_bound {m : ℕ → ℝ}
    (h : ∀ j : ℕ, 0 ≤ m (j + 2) - 2 * m (j + 1) + m j) :
    ∀ N : ℕ, m N - m 0 ≤ N * (m (N + 1) - m N) := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 := h N
    have h2 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
    have h3 := mul_nonneg h2 h1
    push_cast
    show m (N + 1) - m 0 ≤ ((N : ℝ) + 1) * (m (N + 2) - m (N + 1))
    nlinarith [h3, ih]

/-- An exponent `k ≥ 1` with `ρ (1 + ρ) ^ (2 k) ≥ 3`. -/
private theorem exists_pivot_exponent (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ k : ℕ, 1 ≤ k ∧ 3 ≤ ρ * (1 + ρ) ^ (2 * k) := by
  refine ⟨⌈3 / ρ ^ 2⌉₊ + 1, Nat.le_add_left 1 _, ?_⟩
  have h1 : 3 / ρ ^ 2 ≤ ((⌈3 / ρ ^ 2⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact (Nat.le_ceil _).trans (by linarith)
  generalize ⌈3 / ρ ^ 2⌉₊ + 1 = k at h1 ⊢
  have h2 : 3 ≤ (k : ℝ) * ρ ^ 2 := by rwa [div_le_iff₀ (by positivity)] at h1
  have h3 : 1 + ((2 * k : ℕ) : ℝ) * ρ ≤ (1 + ρ) ^ (2 * k) :=
    one_add_mul_le_pow (by linarith) (2 * k)
  push_cast at h3
  have h4 := mul_le_mul_of_nonneg_left h3 hρ.le
  nlinarith [h4, h2]

end Scalar

section Moments

variable {n : ℕ}

/-- A symmetric matrix with absolute row sums at most `K` has quadratic form at
most `K ‖x‖²` in absolute value. -/
private theorem abs_quadForm_le (H : Matrix (Fin n) (Fin n) ℝ) (K : ℝ)
    (hsymm : H.IsSymm) (hrow : ∀ i, ∑ j, |H i j| ≤ K) (x : Fin n → ℝ) :
    |quadForm H x| ≤ K * ∑ i, x i ^ 2 := by
  have hterm : ∀ i j,
      |x i * H i j * x j| ≤ |H i j| * x i ^ 2 / 2 + |H j i| * x j ^ 2 / 2 := by
    intro i j
    rw [abs_mul, abs_mul, hsymm.apply i j, ← sq_abs (x i), ← sq_abs (x j)]
    nlinarith [mul_nonneg (abs_nonneg (H i j)) (sq_nonneg (|x i| - |x j|))]
  calc |quadForm H x| ≤ ∑ i, ∑ j, |x i * H i j * x j| := by
        unfold quadForm
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, (|H i j| * x i ^ 2 / 2 + |H j i| * x j ^ 2 / 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = ∑ i, x i ^ 2 * ∑ j, |H i j| := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun i j => |H j i| * x j ^ 2 / 2), ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ ≤ ∑ i, x i ^ 2 * K :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg _)
    _ = K * ∑ i, x i ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The quadratic form of `1 + c • H` is `‖x‖² + c xᵀ H x`. -/
private theorem dotProduct_one_add_smul_mulVec (H : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (x : Fin n → ℝ) : x ⬝ᵥ (1 + c • H) *ᵥ x = x ⬝ᵥ x + c * quadForm H x := by
  rw [quadForm_eq_dotProduct, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- A symmetric matrix moves across the dot product. -/
private theorem mulVec_dotProduct_of_isSymm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (y z : Fin n → ℝ) : (A *ᵥ y) ⬝ᵥ z = y ⬝ᵥ A *ᵥ z := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq]

/-- The moment `xᵀ U ^ j x`. -/
private def moment (U : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (j : ℕ) : ℝ :=
  x ⬝ᵥ (U ^ j) *ᵥ x

/-- The zeroth moment is the squared norm. -/
private theorem moment_zero (U : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    moment U x 0 = x ⬝ᵥ x := by
  simp [moment]

/-- The first moment is the quadratic form of `U`. -/
private theorem moment_one (U : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    moment U x 1 = x ⬝ᵥ U *ᵥ x := by
  simp [moment]

/-- The even moment `2 k` is the squared norm of `U ^ k x`. -/
private theorem moment_two_mul {U : Matrix (Fin n) (Fin n) ℝ} (hU : U.IsSymm)
    (x : Fin n → ℝ) (k : ℕ) :
    moment U x (2 * k) = (U ^ k *ᵥ x) ⬝ᵥ (U ^ k *ᵥ x) := by
  rw [mulVec_dotProduct_of_isSymm (hU.pow k), Matrix.mulVec_mulVec, ← pow_add, ← two_mul]
  rfl

/-- The odd moment `2 k + 1` is the quadratic form of `U` at `U ^ k x`. -/
private theorem moment_two_mul_add_one {U : Matrix (Fin n) (Fin n) ℝ} (hU : U.IsSymm)
    (x : Fin n → ℝ) (k : ℕ) :
    moment U x (2 * k + 1) = (U ^ k *ᵥ x) ⬝ᵥ U *ᵥ (U ^ k *ᵥ x) := by
  have hpow : U ^ (2 * k + 1) = U ^ k * (U * U ^ k) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    ring
  rw [mulVec_dotProduct_of_isSymm (hU.pow k), moment, hpow, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]

/-- Replacing `x` by `U x` shifts the moments by two. -/
private theorem moment_mulVec {U : Matrix (Fin n) (Fin n) ℝ} (hU : U.IsSymm)
    (x : Fin n → ℝ) (j : ℕ) : moment U (U *ᵥ x) j = moment U x (j + 2) := by
  have hpow : U ^ (j + 2) = U * (U ^ j * U) := by
    rw [← pow_succ, ← pow_succ']
  rw [moment, moment, mulVec_dotProduct_of_isSymm hU, hpow, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]

/-- For a symmetric positive semidefinite `U`, `xᵀ U ^ j (U - c) ² x ≥ 0`. -/
private theorem moment_second_diff {U : Matrix (Fin n) (Fin n) ℝ} (hU : U.IsSymm)
    (hpsd : ∀ w : Fin n → ℝ, 0 ≤ w ⬝ᵥ U *ᵥ w) (c : ℝ) :
    ∀ (j : ℕ) (x : Fin n → ℝ),
      0 ≤ moment U x (j + 2) - 2 * c * moment U x (j + 1) + c ^ 2 * moment U x j := by
  have e2 : ∀ x : Fin n → ℝ, moment U x 2 = (U *ᵥ x) ⬝ᵥ (U *ᵥ x) := by
    intro x
    rw [← moment_mulVec hU x 0, moment_zero]
  have e3 : ∀ x : Fin n → ℝ, moment U x 3 = (U *ᵥ x) ⬝ᵥ U *ᵥ (U *ᵥ x) := by
    intro x
    rw [← moment_mulVec hU x 1, moment_one]
  intro j
  induction j using Nat.twoStepInduction with
  | zero =>
    intro x
    have h : 0 ≤ (U *ᵥ x - c • x) ⬝ᵥ (U *ᵥ x - c • x) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hexp : (U *ᵥ x - c • x) ⬝ᵥ (U *ᵥ x - c • x) =
        (U *ᵥ x) ⬝ᵥ (U *ᵥ x) - 2 * c * (x ⬝ᵥ U *ᵥ x) + c ^ 2 * (x ⬝ᵥ x) := by
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [dotProduct_comm (U *ᵥ x) x]
      ring
    show 0 ≤ moment U x 2 - 2 * c * moment U x 1 + c ^ 2 * moment U x 0
    rw [e2, moment_one, moment_zero, ← hexp]
    exact h
  | one =>
    intro x
    have h := hpsd (U *ᵥ x - c • x)
    have e2' : x ⬝ᵥ U *ᵥ (U *ᵥ x) = (U *ᵥ x) ⬝ᵥ (U *ᵥ x) :=
      (mulVec_dotProduct_of_isSymm hU x _).symm
    have hexp : (U *ᵥ x - c • x) ⬝ᵥ U *ᵥ (U *ᵥ x - c • x) =
        (U *ᵥ x) ⬝ᵥ U *ᵥ (U *ᵥ x) - 2 * c * ((U *ᵥ x) ⬝ᵥ (U *ᵥ x)) +
          c ^ 2 * (x ⬝ᵥ U *ᵥ x) := by
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, e2']
      ring
    show 0 ≤ moment U x 3 - 2 * c * moment U x 2 + c ^ 2 * moment U x 1
    rw [e3, e2, moment_one, ← hexp]
    exact h
  | more j ih1 _ =>
    intro x
    have h := ih1 (U *ᵥ x)
    rw [moment_mulVec hU, moment_mulVec hU, moment_mulVec hU] at h
    exact h

/-- Powers of an entrywise nonnegative matrix are entrywise nonnegative. -/
private theorem pow_apply_nonneg {U : Matrix (Fin n) (Fin n) ℝ} (hU : ∀ i j, 0 ≤ U i j) :
    ∀ (k : ℕ) (i j : Fin n), 0 ≤ (U ^ k) i j := by
  intro k
  induction k with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hU l j)

/-- Row sums at most `2` give row sums at most `2 ^ k` for the `k`th power. -/
private theorem pow_mulVec_one_le {U : Matrix (Fin n) (Fin n) ℝ} (hU : ∀ i j, 0 ≤ U i j)
    (hrow : ∀ i, ∑ j, U i j ≤ 2) :
    ∀ (k : ℕ) (i : Fin n), ((U ^ k) *ᵥ fun _ => (1 : ℝ)) i ≤ 2 ^ k := by
  intro k
  induction k with
  | zero =>
    intro i
    simp
  | succ k ih =>
    intro i
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    calc (U *ᵥ (U ^ k *ᵥ fun _ => (1 : ℝ))) i
        = ∑ j, U i j * ((U ^ k) *ᵥ fun _ => (1 : ℝ)) j := rfl
      _ ≤ ∑ j, U i j * 2 ^ k :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (hU i j)
      _ = (∑ j, U i j) * 2 ^ k := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 * 2 ^ k := mul_le_mul_of_nonneg_right (hrow i) (by positivity)
      _ = 2 ^ (k + 1) := by ring

/-- An entrywise nonnegative matrix power is monotone on vectors `0 ≤ v ≤ s 𝟙`. -/
private theorem pow_mulVec_sq_le {U : Matrix (Fin n) (Fin n) ℝ} (hU : ∀ i j, 0 ≤ U i j)
    (k : ℕ) (v : Fin n → ℝ) (s : ℝ) (hv0 : ∀ i, 0 ≤ v i) (hvs : ∀ i, v i ≤ s) :
    (U ^ k *ᵥ v) ⬝ᵥ (U ^ k *ᵥ v) ≤
      s ^ 2 * ((U ^ k *ᵥ fun _ => (1 : ℝ)) ⬝ᵥ (U ^ k *ᵥ fun _ => (1 : ℝ))) := by
  have hnn := pow_apply_nonneg hU k
  have h0 : ∀ i, 0 ≤ (U ^ k *ᵥ v) i := by
    intro i
    show 0 ≤ ∑ j, (U ^ k) i j * v j
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hnn i j) (hv0 j)
  have hle : ∀ i, (U ^ k *ᵥ v) i ≤ s * (U ^ k *ᵥ fun _ => (1 : ℝ)) i := by
    intro i
    calc (U ^ k *ᵥ v) i = ∑ j, (U ^ k) i j * v j := rfl
      _ ≤ ∑ j, (U ^ k) i j * s :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hvs j) (hnn i j)
      _ = s * ∑ j, (U ^ k) i j * 1 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = s * (U ^ k *ᵥ fun _ => (1 : ℝ)) i := rfl
  calc (U ^ k *ᵥ v) ⬝ᵥ (U ^ k *ᵥ v) = ∑ i, (U ^ k *ᵥ v) i * (U ^ k *ᵥ v) i := rfl
    _ ≤ ∑ i, s * (U ^ k *ᵥ fun _ => (1 : ℝ)) i * (s * (U ^ k *ᵥ fun _ => (1 : ℝ)) i) :=
        Finset.sum_le_sum fun i _ => mul_self_le_mul_self (h0 i) (hle i)
    _ = s ^ 2 * ∑ i, (U ^ k *ᵥ fun _ => (1 : ℝ)) i * (U ^ k *ᵥ fun _ => (1 : ℝ)) i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := rfl

end Moments

/-- Lemma 8.25 (positive polynomial pivot), without the `√n` normalization. -/
theorem positive_polynomial_pivot (K₀ Rw ηw : ℝ) (hK₀ : 0 < K₀) (hRw : 0 < Rw) (hηw : 0 < ηw) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ),
      H.IsSymm → (∀ i j, i ≠ j → 0 ≤ H i j) → (∀ i, ∑ j, |H i j| ≤ K₀) →
      (∀ i, |r i| ≤ Rw / Real.sqrt n) → ηw ≤ quadForm H r →
      (n : ℝ) * K₀ / k ≤ quadForm H (((1 + (1 / K₀) • H) ^ k).mulVec fun _ => 1) ∧
      ∀ i, 0 ≤ (((1 + (1 / K₀) • H) ^ k).mulVec fun _ => 1) i ∧
        (((1 + (1 / K₀) • H) ^ k).mulVec fun _ => 1) i ≤ 2 ^ k := by
  have hρ : 0 < ηw / (K₀ * Rw ^ 2) := by positivity
  obtain ⟨k, hk1, hk⟩ := exists_pivot_exponent (ηw / (K₀ * Rw ^ 2)) hρ
  refine ⟨k, hk1, ?_⟩
  intro n H r hsymm hoff hrow hr hη
  generalize hρdef : ηw / (K₀ * Rw ^ 2) = ρ at hρ hk
  have hρR : ηw / K₀ = ρ * Rw ^ 2 := by
    rw [← hρdef]
    field_simp
  -- The case `n = 0` is excluded by the hypothesis on `r`.
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      have hzero : quadForm H r = 0 := by simp [quadForm]
      linarith
    · exact hpos
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  -- Properties of `U = 1 + (1 / K₀) • H`.
  have hUdef : ∀ i j, (1 + (1 / K₀) • H) i j =
      (1 : Matrix (Fin n) (Fin n) ℝ) i j + 1 / K₀ * H i j := by
    intro i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hUsymm : (1 + (1 / K₀) • H).IsSymm := Matrix.isSymm_one.add (hsymm.smul _)
  have hUquad : ∀ x : Fin n → ℝ,
      x ⬝ᵥ (1 + (1 / K₀) • H) *ᵥ x = x ⬝ᵥ x + 1 / K₀ * quadForm H x :=
    dotProduct_one_add_smul_mulVec H (1 / K₀)
  generalize 1 + (1 / K₀) • H = U at hUdef hUsymm hUquad ⊢
  have hss : ∀ x : Fin n → ℝ, ∑ i, x i ^ 2 = x ⬝ᵥ x := by
    intro x
    simp only [dotProduct, pow_two]
  have hHbound : ∀ x : Fin n → ℝ, |quadForm H x| ≤ K₀ * (x ⬝ᵥ x) := by
    intro x
    rw [← hss]
    exact abs_quadForm_le H K₀ hsymm hrow x
  have hUpsd : ∀ w : Fin n → ℝ, 0 ≤ w ⬝ᵥ U *ᵥ w := by
    intro w
    rw [hUquad]
    have h1 := (abs_le.mp (hHbound w)).1
    have h2 : -(w ⬝ᵥ w) ≤ 1 / K₀ * quadForm H w := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hK₀]
      linarith
    linarith
  have hUnn : ∀ i j, 0 ≤ U i j := by
    intro i j
    have habs : |H i j| ≤ K₀ :=
      (Finset.single_le_sum (fun l _ => abs_nonneg (H i l)) (Finset.mem_univ j)).trans (hrow i)
    rw [hUdef, Matrix.one_apply]
    by_cases hij : i = j
    · rw [if_pos hij]
      have h1 : -K₀ ≤ H i j := (abs_le.mp habs).1
      have h2 : -1 ≤ 1 / K₀ * H i j := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hK₀]
        linarith
      linarith
    · rw [if_neg hij, zero_add]
      exact mul_nonneg (by positivity) (hoff i j hij)
  have hUrow : ∀ i, ∑ j, U i j ≤ 2 := by
    intro i
    simp only [hUdef, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j = 1 := by simp [Matrix.one_apply]
    have h2 : ∑ j, H i j ≤ K₀ :=
      (Finset.sum_le_sum fun j _ => le_abs_self (H i j)).trans (hrow i)
    have h3 : 1 / K₀ * ∑ j, H i j ≤ 1 := by
      rw [one_div, ← div_eq_inv_mul, div_le_one hK₀]
      exact h2
    linarith
  -- The vector `v = |r|` has a quadratic form at least as large as that of `r`.
  obtain ⟨v, hv0, hvs, hquadv⟩ : ∃ v : Fin n → ℝ, (∀ i, 0 ≤ v i) ∧
      (∀ i, v i ≤ Rw / Real.sqrt n) ∧ quadForm H r ≤ quadForm H v := by
    refine ⟨fun i => |r i|, fun i => abs_nonneg _, hr, ?_⟩
    unfold quadForm
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      refine le_of_eq ?_
      calc r i * H i i * r i = H i i * (r i * r i) := by ring
        _ = H i i * (|r i| * |r i|) := by rw [abs_mul_abs_self]
        _ = |r i| * H i i * |r i| := by ring
    · calc r i * H i j * r j ≤ |r i * H i j * r j| := le_abs_self _
        _ = |r i| * H i j * |r j| := by rw [abs_mul, abs_mul, abs_of_nonneg (hoff i j hij)]
  have hηv : ηw ≤ quadForm H v := hη.trans hquadv
  -- The squared norm of `v` lies between `ηw / K₀` and `Rw ^ 2`.
  have hs2 : (Rw / Real.sqrt n) ^ 2 = Rw ^ 2 / n := by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hvv_le : v ⬝ᵥ v ≤ Rw ^ 2 := by
    calc v ⬝ᵥ v = ∑ i, v i * v i := rfl
      _ ≤ ∑ _i : Fin n, Rw / Real.sqrt n * (Rw / Real.sqrt n) :=
          Finset.sum_le_sum fun i _ => mul_self_le_mul_self (hv0 i) (hvs i)
      _ = n * (Rw ^ 2 / n) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← pow_two, hs2]
      _ = Rw ^ 2 := by field_simp
  have hvv_ge : ηw / K₀ ≤ v ⬝ᵥ v := by
    have h1 := (abs_le.mp (hHbound v)).2
    rw [div_le_iff₀ hK₀]
    linarith
  -- Growth of the moments of `v`.
  have hgrow : (1 + ρ) ^ (2 * k) * (v ⬝ᵥ v) ≤ (U ^ k *ᵥ v) ⬝ᵥ (U ^ k *ᵥ v) := by
    have h1 : (1 + ρ) * moment U v 0 ≤ moment U v 1 := by
      rw [moment_zero, moment_one, hUquad]
      have h2 : ρ * (v ⬝ᵥ v) ≤ ηw / K₀ := by
        rw [hρR]
        exact mul_le_mul_of_nonneg_left hvv_le hρ.le
      have h3 : ηw / K₀ ≤ 1 / K₀ * quadForm H v := by
        rw [one_div, ← div_eq_inv_mul]
        exact div_le_div_of_nonneg_right hηv hK₀.le
      linarith
    have h4 := seq_pow_le (m := moment U v)
      (fun j c => moment_second_diff hUsymm hUpsd c j v) (1 + ρ) (by positivity) h1 (2 * k)
    rwa [moment_zero, moment_two_mul hUsymm] at h4
  -- The squared norm of `h = U ^ k 𝟙` is at least `3 n`.
  have hhh : 3 * (n : ℝ) ≤
      (U ^ k *ᵥ fun _ => (1 : ℝ)) ⬝ᵥ (U ^ k *ᵥ fun _ => (1 : ℝ)) := by
    have h5 := pow_mulVec_sq_le hUnn k v (Rw / Real.sqrt n) hv0 hvs
    rw [hs2] at h5
    have h6 : (1 + ρ) ^ (2 * k) * (ρ * Rw ^ 2) ≤
        Rw ^ 2 / n * ((U ^ k *ᵥ fun _ => (1 : ℝ)) ⬝ᵥ (U ^ k *ᵥ fun _ => (1 : ℝ))) := by
      rw [← hρR]
      exact (mul_le_mul_of_nonneg_left hvv_ge (by positivity)).trans (hgrow.trans h5)
    generalize (U ^ k *ᵥ fun _ => (1 : ℝ)) ⬝ᵥ (U ^ k *ᵥ fun _ => (1 : ℝ)) = S at h6 ⊢
    have hRw2 : 0 < Rw ^ 2 := by positivity
    have h7 : (1 + ρ) ^ (2 * k) * (ρ * Rw ^ 2) * n ≤ Rw ^ 2 * S := by
      calc (1 + ρ) ^ (2 * k) * (ρ * Rw ^ 2) * n ≤ Rw ^ 2 / n * S * n :=
            mul_le_mul_of_nonneg_right h6 hnR.le
        _ = Rw ^ 2 * S := by field_simp
    have h8 : (n : ℝ) * (ρ * (1 + ρ) ^ (2 * k)) ≤ S := by
      refine le_of_mul_le_mul_left ?_ hRw2
      calc Rw ^ 2 * ((n : ℝ) * (ρ * (1 + ρ) ^ (2 * k)))
          = (1 + ρ) ^ (2 * k) * (ρ * Rw ^ 2) * n := by ring
        _ ≤ Rw ^ 2 * S := h7
    calc 3 * (n : ℝ) = n * 3 := by ring
      _ ≤ n * (ρ * (1 + ρ) ^ (2 * k)) := mul_le_mul_of_nonneg_left hk hnR.le
      _ ≤ S := h8
  constructor
  · -- Convexity of the moments of the all-ones vector.
    have hconv := seq_convex_bound (m := moment U fun _ => (1 : ℝ))
      (fun j => by
        have h1 := moment_second_diff hUsymm hUpsd 1 j fun _ => (1 : ℝ)
        linarith) (2 * k)
    have hone : (fun _ : Fin n => (1 : ℝ)) ⬝ᵥ (fun _ => (1 : ℝ)) = n := by
      simp [dotProduct]
    rw [moment_two_mul hUsymm, moment_two_mul_add_one hUsymm, moment_zero, hone, hUquad]
      at hconv
    push_cast at hconv
    generalize (U ^ k *ᵥ fun _ => (1 : ℝ)) = h at hhh hconv ⊢
    have h9 : 2 * (n : ℝ) ≤ 2 * (quadForm H h * k) / K₀ := by
      have h10 : 2 * (k : ℝ) * (h ⬝ᵥ h + 1 / K₀ * quadForm H h - h ⬝ᵥ h) =
          2 * (quadForm H h * k) / K₀ := by ring
      linarith
    rw [le_div_iff₀ hK₀] at h9
    rw [div_le_iff₀ hkR]
    linarith
  · intro i
    refine ⟨?_, pow_mulVec_one_le hUnn hUrow k i⟩
    show 0 ≤ ∑ j, (U ^ k) i j * 1
    exact Finset.sum_nonneg fun j _ => mul_nonneg (pow_apply_nonneg hUnn k i j) zero_le_one

end PurePrivacy1694.KSCert
