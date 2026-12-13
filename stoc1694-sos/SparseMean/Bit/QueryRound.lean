import Mathlib

/-!
# Query rounding of the sparse sketch sampler

This file formalizes the query rounding of the sampler for private sparse mean estimation
(`sections/sparse_mean/numerical_implementation.tex`, lines 341–350).

Given rationals `ν, γ ∈ (0, 1]` and a dimension `m ≥ 1`, the grid spacing `γ_q` is the largest
power of two with `γ_q ≤ νγ/√m` (tex line 342). We write `γ_q = 2^{-j}` with
`j = Nat.clog 4 ⌈m / (νγ)²⌉₊`, the least `j` with `4^j ≥ m / (νγ)²`. It is computed exactly from
rationals, by comparing squares, with no square roots.

For `θ ∈ ℝ^m`, the point `[θ]_q` has coordinates `γ_q r_i`, where `r_i` is the integer nearest to
`θ_i / γ_q`, ties going to the smaller one (tex line 343). Explicitly `r_i = ⌈θ_i / γ_q - 1/2⌉`,
the unique integer with `r_i - 1/2 < θ_i / γ_q ≤ r_i + 1/2`.

The deficit is evaluated at `[θ]_q` (tex line 346), which is

* a deterministic function of `θ` (it is a function of `θ`; for a rational query it is computed
  from the rational `θ`, see `qRound_ratCast`),
* within `√m γ_q / 2 ≤ νγ/2` of `θ` in Euclidean norm (tex line 347, `qPoint_dist_le_gammaQ`),
* a point whose coordinates have absolute value at most `ρ + 1` when `‖θ‖₂ ≤ ρ`
  (tex line 349, `qPoint_abs_le`).

Together with the Lipschitz bound `σ(θ') ≤ σ(θ) + ‖θ' - θ‖₂ / ν` of the deficit, the second
point turns an evaluation of `σ([θ]_q)` up to additive error `γ/2` into an evaluation of `σ(θ)`
up to additive error `γ` (tex line 348).
-/

namespace SparseMean.Bit

/-! ## The grid spacing `γ_q` -/

/-- The exponent `j` with `γ_q = 2^{-j}`: the least `j` with `4^j ≥ m / (νγ)²`
(`numerical_implementation.tex` line 342). -/
def qExp (ν γ : ℚ) (m : ℕ) : ℕ :=
  Nat.clog 4 ⌈(m : ℚ) / (ν * γ) ^ 2⌉₊

/-- The grid spacing `γ_q = 2^{-qExp ν γ m}`, the largest power of two with `γ_q ≤ νγ/√m`
(`numerical_implementation.tex` line 342). -/
def gammaQ (ν γ : ℚ) (m : ℕ) : ℚ :=
  (1 / 2) ^ qExp ν γ m

theorem gammaQ_pos (ν γ : ℚ) (m : ℕ) : 0 < gammaQ ν γ m := by
  unfold gammaQ; positivity

/-- `m / (νγ)² ≤ 4^j`. -/
theorem ratio_le_four_pow (ν γ : ℚ) (m : ℕ) :
    (m : ℚ) / (ν * γ) ^ 2 ≤ 4 ^ qExp ν γ m := by
  have h1 := Nat.le_ceil ((m : ℚ) / (ν * γ) ^ 2)
  have h2 : ⌈(m : ℚ) / (ν * γ) ^ 2⌉₊ ≤ 4 ^ qExp ν γ m :=
    Nat.le_pow_clog (by norm_num) _
  have h3 : ((⌈(m : ℚ) / (ν * γ) ^ 2⌉₊ : ℕ) : ℚ) ≤ ((4 ^ qExp ν γ m : ℕ) : ℚ) := by
    exact_mod_cast h2
  push_cast at h3
  linarith

/-- If `j = k + 1`, then `4^k < m / (νγ)²` (minimality of `j`). -/
theorem four_pow_lt_ratio (ν γ : ℚ) (m k : ℕ) (hk : qExp ν γ m = k + 1) :
    (4 : ℚ) ^ k < (m : ℚ) / (ν * γ) ^ 2 := by
  have hN : 1 < ⌈(m : ℚ) / (ν * γ) ^ 2⌉₊ := by
    by_contra h
    have h0 := Nat.clog_of_right_le_one (not_lt.mp h) 4
    unfold qExp at hk
    omega
  have h1 := Nat.pow_pred_clog_lt_self 4 hN
  have h2 : (Nat.clog 4 ⌈(m : ℚ) / (ν * γ) ^ 2⌉₊).pred = k := by
    unfold qExp at hk; rw [hk]; rfl
  rw [h2, Nat.lt_ceil] at h1
  exact_mod_cast h1

/-- `m / (νγ)² > 0` for `ν, γ > 0` and `m ≥ 1`. -/
theorem ratio_pos {ν γ : ℚ} {m : ℕ} (hν : 0 < ν) (hγ : 0 < γ) (hm : 1 ≤ m) :
    0 < (m : ℚ) / (ν * γ) ^ 2 := by
  have : (0 : ℚ) < m := by exact_mod_cast hm
  positivity

/-- `γ_q² = 1 / 4^j`. -/
theorem gammaQ_sq (ν γ : ℚ) (m : ℕ) : gammaQ ν γ m ^ 2 = 1 / (4 : ℚ) ^ qExp ν γ m := by
  unfold gammaQ
  rw [div_pow, one_pow, div_pow, one_pow, ← pow_mul, mul_comm, pow_mul]
  norm_num

/-- `γ_q² ≤ (νγ)² / m`. -/
theorem gammaQ_sq_le {ν γ : ℚ} {m : ℕ} (hν : 0 < ν) (hγ : 0 < γ) (hm : 1 ≤ m) :
    gammaQ ν γ m ^ 2 ≤ (ν * γ) ^ 2 / m := by
  have h := one_div_le_one_div_of_le (ratio_pos hν hγ hm) (ratio_le_four_pow ν γ m)
  rw [one_div_div] at h
  rw [gammaQ_sq]
  exact h

/-- `(νγ)² / m < (2γ_q)²` (maximality), for `νγ ≤ 1 ≤ m`. -/
theorem lt_two_gammaQ_sq {ν γ : ℚ} {m : ℕ} (hν : 0 < ν) (hγ : 0 < γ) (hνγ : ν * γ ≤ 1)
    (hm : 1 ≤ m) : (ν * γ) ^ 2 / m < (2 * gammaQ ν γ m) ^ 2 := by
  have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
  rcases hj : qExp ν γ m with _ | k
  · have h1 : (ν * γ) ^ 2 ≤ 1 := by
      have : 0 ≤ ν * γ := by positivity
      nlinarith
    have h2 : (ν * γ) ^ 2 / m ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    unfold gammaQ; rw [hj]; norm_num; linarith
  · have h1 := four_pow_lt_ratio ν γ m k hj
    have h2 := one_div_lt_one_div_of_lt (by positivity : (0 : ℚ) < 4 ^ k) h1
    rw [one_div_div] at h2
    have h3 : (2 * gammaQ ν γ m) ^ 2 = 1 / (4 : ℚ) ^ k := by
      rw [mul_pow, gammaQ_sq, hj, pow_succ]
      field_simp
      ring
    rw [h3]; exact h2

/-- `γ_q ≤ νγ/√m` (`numerical_implementation.tex` line 342). -/
theorem gammaQ_le {ν γ : ℚ} {m : ℕ} (hν : 0 < ν) (hγ : 0 < γ) (hm : 1 ≤ m) :
    (gammaQ ν γ m : ℝ) ≤ (ν : ℝ) * γ / Real.sqrt m := by
  have hνγ : (0 : ℝ) ≤ (ν : ℝ) * γ := by positivity
  have e : (ν : ℝ) * γ / Real.sqrt m = Real.sqrt (((ν : ℝ) * γ) ^ 2 / m) := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hνγ]
  rw [e, Real.le_sqrt (by exact_mod_cast (gammaQ_pos ν γ m).le) (by positivity)]
  have h := gammaQ_sq_le hν hγ hm
  have h' : ((gammaQ ν γ m ^ 2 : ℚ) : ℝ) ≤ (((ν * γ) ^ 2 / m : ℚ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  exact h'

/-- Maximality: `νγ/√m < 2γ_q`, so `γ_q` is the largest power of two below `νγ/√m`
(`numerical_implementation.tex` line 342). -/
theorem lt_two_gammaQ {ν γ : ℚ} {m : ℕ} (hν : 0 < ν) (hγ : 0 < γ) (hνγ : ν * γ ≤ 1)
    (hm : 1 ≤ m) : (ν : ℝ) * γ / Real.sqrt m < 2 * (gammaQ ν γ m : ℝ) := by
  have hνγ0 : (0 : ℝ) ≤ (ν : ℝ) * γ := by positivity
  have e : (ν : ℝ) * γ / Real.sqrt m = Real.sqrt (((ν : ℝ) * γ) ^ 2 / m) := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hνγ0]
  have hg : (0 : ℝ) < 2 * (gammaQ ν γ m : ℝ) := by
    have := gammaQ_pos ν γ m
    positivity
  rw [e, Real.sqrt_lt' hg]
  have h := lt_two_gammaQ_sq hν hγ hνγ hm
  have h' : (((ν * γ) ^ 2 / m : ℚ) : ℝ) < (((2 * gammaQ ν γ m) ^ 2 : ℚ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  exact h'

/-- Maximality under the hypotheses of the paper, `ν, γ ∈ (0, 1]` and `m ≥ 1`. -/
theorem lt_two_gammaQ_of_le_one {ν γ : ℚ} {m : ℕ} (hν : 0 < ν) (hγ : 0 < γ) (hν1 : ν ≤ 1)
    (hγ1 : γ ≤ 1) (hm : 1 ≤ m) : (ν : ℝ) * γ / Real.sqrt m < 2 * (gammaQ ν γ m : ℝ) :=
  lt_two_gammaQ hν hγ (by nlinarith) hm

/-! ## Rounding a query point to the grid `g ℤ^m` -/

/-- The integers `r_i = ⌈θ_i / g - 1/2⌉`: `r_i` is the integer nearest to `θ_i / g`, ties going
to the smaller one, so `[θ]_q = g r` (`numerical_implementation.tex` line 343). -/
noncomputable def qRound {m : ℕ} (g : ℚ) (θ : Fin m → ℝ) : Fin m → ℤ :=
  fun i => ⌈θ i / (g : ℝ) - 1 / 2⌉

/-- The rounded point `[θ]_q = g r`, with rational coordinates. -/
noncomputable def qPoint {m : ℕ} (g : ℚ) (θ : Fin m → ℝ) : Fin m → ℚ :=
  fun i => g * qRound g θ i

/-- The same rounding of a rational query, computed in `ℚ`. -/
def qRoundRat {m : ℕ} (g : ℚ) (θ : Fin m → ℚ) : Fin m → ℤ :=
  fun i => ⌈θ i / g - 1 / 2⌉

/-- For a rational query, the rounding is the rational computation `qRoundRat`: `[θ]_q` is a
function of the rational query `θ`. -/
theorem qRound_ratCast {m : ℕ} (g : ℚ) (θ : Fin m → ℚ) :
    qRound g (fun i => (θ i : ℝ)) = qRoundRat g θ := by
  funext i
  unfold qRound qRoundRat
  rw [← Rat.ceil_cast (α := ℝ)]
  push_cast
  rfl

theorem qPoint_cast {m : ℕ} (g : ℚ) (θ : Fin m → ℝ) (i : Fin m) :
    (qPoint g θ i : ℝ) = (g : ℝ) * (qRound g θ i : ℝ) := by
  simp [qPoint]

/-- `r_i` is the unique integer with `r_i - 1/2 < θ_i / g ≤ r_i + 1/2`; in particular ties go to
the smaller multiple (`numerical_implementation.tex` line 343). -/
theorem qRound_spec {m : ℕ} (g : ℚ) (θ : Fin m → ℝ) (i : Fin m) :
    (qRound g θ i : ℝ) - 1 / 2 < θ i / g ∧ θ i / g ≤ (qRound g θ i : ℝ) + 1 / 2 := by
  unfold qRound
  have h1 := Int.ceil_lt_add_one (θ i / (g : ℝ) - 1 / 2)
  have h2 := Int.le_ceil (θ i / (g : ℝ) - 1 / 2)
  constructor <;> linarith

/-- Each coordinate moves by at most `g/2`: `|g r_i - θ_i| ≤ g/2`. -/
theorem qPoint_coord_le {m : ℕ} {g : ℚ} (hg : 0 < g) (θ : Fin m → ℝ) (i : Fin m) :
    |(qPoint g θ i : ℝ) - θ i| ≤ (g : ℝ) / 2 := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  obtain ⟨h1, h2⟩ := qRound_spec g θ i
  have e : θ i = (g : ℝ) * (θ i / g) := by field_simp
  rw [qPoint_cast, abs_le]
  constructor
  · rw [e]; nlinarith
  · rw [e]; nlinarith

/-- The Euclidean bound `‖[θ]_q - θ‖₂ ≤ √m g / 2` (`numerical_implementation.tex` line 347). -/
theorem qPoint_dist_le {m : ℕ} {g : ℚ} (hg : 0 < g) (θ : Fin m → ℝ) :
    Real.sqrt (∑ i, ((qPoint g θ i : ℝ) - θ i) ^ 2) ≤ Real.sqrt m * (g : ℝ) / 2 := by
  have hg' : (0 : ℝ) ≤ (g : ℝ) / 2 := by
    have : (0 : ℝ) < g := by exact_mod_cast hg
    positivity
  have hsum : ∑ i, ((qPoint g θ i : ℝ) - θ i) ^ 2 ≤ m * ((g : ℝ) / 2) ^ 2 := by
    have : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        ((qPoint g θ i : ℝ) - θ i) ^ 2 ≤ ((g : ℝ) / 2) ^ 2 := by
      intro i _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (qPoint_coord_le hg θ i) 2
    calc ∑ i, ((qPoint g θ i : ℝ) - θ i) ^ 2
        ≤ ∑ _i : Fin m, ((g : ℝ) / 2) ^ 2 := Finset.sum_le_sum this
      _ = m * ((g : ℝ) / 2) ^ 2 := by simp
  calc Real.sqrt (∑ i, ((qPoint g θ i : ℝ) - θ i) ^ 2)
      ≤ Real.sqrt (m * ((g : ℝ) / 2) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt m * (g : ℝ) / 2 := by
      rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hg']; ring

/-- With the spacing `γ_q`: `‖[θ]_q - θ‖₂ ≤ √m γ_q / 2 ≤ νγ/2`
(`numerical_implementation.tex` line 347). -/
theorem qPoint_dist_le_gammaQ {ν γ : ℚ} {m : ℕ} (hν : 0 < ν) (hγ : 0 < γ) (hm : 1 ≤ m)
    (θ : Fin m → ℝ) :
    Real.sqrt (∑ i, ((qPoint (gammaQ ν γ m) θ i : ℝ) - θ i) ^ 2) ≤ (ν : ℝ) * γ / 2 := by
  refine (qPoint_dist_le (gammaQ_pos ν γ m) θ).trans ?_
  have hsm : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  have h := gammaQ_le hν hγ hm
  rw [le_div_iff₀ hsm] at h
  linarith

/-- Bounded coordinates: if `‖θ‖₂ ≤ ρ` then `|g r_i| ≤ ρ + g/2`. -/
theorem qPoint_abs_le_add_half {m : ℕ} {g : ℚ} (hg : 0 < g) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (θ : Fin m → ℝ) (hθ : ∑ i, θ i ^ 2 ≤ ρ ^ 2) (i : Fin m) :
    |(qPoint g θ i : ℝ)| ≤ ρ + (g : ℝ) / 2 := by
  have hi : θ i ^ 2 ≤ ρ ^ 2 :=
    (Finset.single_le_sum (fun j _ => sq_nonneg (θ j)) (Finset.mem_univ i)).trans hθ
  have h1 : |θ i| ≤ ρ := abs_le_of_sq_le_sq hi hρ
  have h2 := qPoint_coord_le hg θ i
  calc |(qPoint g θ i : ℝ)| = |((qPoint g θ i : ℝ) - θ i) + θ i| := by ring_nf
    _ ≤ |(qPoint g θ i : ℝ) - θ i| + |θ i| := abs_add_le _ _
    _ ≤ ρ + (g : ℝ) / 2 := by linarith

/-- Bounded coordinates: if `‖θ‖₂ ≤ ρ` and `g ≤ 1`, then `|g r_i| ≤ ρ + 1`
(`numerical_implementation.tex` line 349, with `ρ = 3R`). -/
theorem qPoint_abs_le {m : ℕ} {g : ℚ} (hg : 0 < g) (hg1 : g ≤ 1) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (θ : Fin m → ℝ) (hθ : ∑ i, θ i ^ 2 ≤ ρ ^ 2) (i : Fin m) :
    |(qPoint g θ i : ℝ)| ≤ ρ + 1 := by
  have h := qPoint_abs_le_add_half hg hρ θ hθ i
  have : (g : ℝ) ≤ 1 := by exact_mod_cast hg1
  linarith

/-- `γ_q ≤ 1` (for all inputs), so the coordinate bound `qPoint_abs_le` applies to `γ_q`. -/
theorem gammaQ_le_one (ν γ : ℚ) (m : ℕ) : gammaQ ν γ m ≤ 1 := by
  unfold gammaQ
  exact pow_le_one₀ (by norm_num) (by norm_num)

end SparseMean.Bit
