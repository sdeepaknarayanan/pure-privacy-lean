import Mathlib

/-!
# Public rational parameters of the finite KS algorithm (WP-C)

This file records the constants that Algorithm A.37 of Submission 1694 ("Finite-bit private
weak recovery above KS") fixes once and for all, and proves that the paper's choices exist.
Equation numbers are those of the submitted PDF (commit `eb5d2df`).

* (A.16) `Γ = 2 + 4K/η`, `Δ = ΓL`, `b = η/(16K)`, a rational `r` with
  `√b/2000 ≤ r ≤ √b/1000` (equivalently `b/(4·10⁶) ≤ r² ≤ b/10⁶`), `δ_T = r`,
  `ν = r²/10⁶`, `h = ην/16`.
* (A.17) `k_T = ⌈√(C_T n)⌉`, `m = k_T² ≤ 4 C_T n`, where `C_T` is large enough for rank-two RIP
  of distortion `r` [CP11, Theorem 2.3].
* (A.18) `a = h/(100(1+r))`, `w = 1 + 1000h/r²`, `β = 200(4C_T + 10)/h`, and
  `m log 2 − nβh/200 ≤ −10n`.
* (A.19) `α = min{1/2, ε̄/(32βΔ)}`, `ξ = ε̄/64`, `ε_a = ε̄/4`, `ε_p = s = ε̄/2`.
* (A.20) an integer `σ ≥ 1` (found by doubling), the least integer `R` with
  `R² ≥ 16(1+σ²/α)`, and `2R/σ² ≤ 9/2`, `6(R+2)(1+r)/σ² ≤ 2βa`, `b_σ = αR/σ² ≤ sh/(32Δ)`.
* (A.21) `t_b = 1000r`, `M = 16R²/t_b`, `a_* = t_b/(32M) = t_b²/(512R²) ≥ b/(2048R²)`.
* (A.22) `n₀ ≥ max{4, 4Δ/h, (1+γ)d}` and, for `n ≥ n₀`, `(1+e^{2βΔ})e^{-9n} ≤ 1/2`,
  `α log(1+θ_n) ≤ ξ`, `α log(1 + 2e^{2βΔ}e^{-9n/2}) ≤ ξ`, and the factor `A_σ` of the proof of
  Lemma 8.18 is at most two.
* (A.60) an integer `q₀ ≥ 2/ε̄` and `λ_n^fin = 2q₀2^{-29n} ≤ 1/2` for `n ≥ n₀`.

The exact-arithmetic counterparts are (8.19), (8.23), (8.29)–(8.31) and §8.2.7.

`KSParamChoices` holds the choices themselves: the defining equations and the conditions that
the paper imposes on `r`, `C_T`, `σ`, `R`, `q₀` and `n₀`.  `KSPublicParams` extends it by every
inequality between the constants that the proofs of Lemmas 8.10–8.18, 4.2, A.24–A.27, A.36,
(A.53)–(A.56) and Proposition A.23 use.  `KSParamChoices.toPublic` proves all of them from the
choices, and `exists_publicParams` constructs the choices explicitly.  The cutoff can be enlarged
afterwards (`KSPublicParams.withCutoff`) to absorb any further eventually-true condition, such as
the probability bound of Lemma A.25 or the final enlargement after (A.62).

The constant `C_T` depends on `r`.  It is therefore a field, and the requirement of
[CP11, Theorem 2.3] enters through an abstract predicate `RIPConst δ C` ("`C` is a sufficient
constant for rank-two RIP of distortion `δ` with failure probability `e^{-12n}`").
-/

set_option autoImplicit false

namespace PurePrivacy1694.KSParams

/-- Casting an inequality of rationals to the reals. -/
theorem ratCast_le {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := Rat.cast_le.mpr h

/-! ## Auxiliary public quantities depending on `n` -/

/-- Some natural number has square at least `C_T n`. -/
theorem exists_sq_ge (CT n : ℕ) : ∃ k : ℕ, CT * n ≤ k ^ 2 :=
  ⟨CT * n, Nat.le_self_pow two_ne_zero _⟩

/-- `k_T = ⌈√(C_T n)⌉` of (A.17): the least natural number whose square is at least `C_T n`. -/
def kT (CT n : ℕ) : ℕ := Nat.find (exists_sq_ge CT n)

/-- The sketch dimension `m = k_T²` of (A.17). -/
def sketchDim (CT n : ℕ) : ℕ := kT CT n ^ 2

/-- (A.17): the sketch dimension is at least `C_T n`. -/
theorem le_sketchDim (CT n : ℕ) : CT * n ≤ sketchDim CT n := by
  unfold sketchDim kT
  exact Nat.find_spec (exists_sq_ge CT n)

/-- (A.17): `m = k_T² ≤ 4 C_T n`. -/
theorem sketchDim_le (CT n : ℕ) : sketchDim CT n ≤ 4 * CT * n := by
  unfold sketchDim
  rcases Nat.eq_zero_or_pos (kT CT n) with h0 | hpos
  · rw [h0]; simp
  · obtain ⟨j, hj⟩ : ∃ j, kT CT n = j + 1 := ⟨kT CT n - 1, by omega⟩
    have hlt : j < kT CT n := by omega
    have hmin : ¬ CT * n ≤ j ^ 2 := Nat.find_min (exists_sq_ge CT n) hlt
    have hx : j ^ 2 + 1 ≤ CT * n := Nat.succ_le_of_lt (not_le.mp hmin)
    rw [hj]
    zify at hx ⊢
    nlinarith [sq_nonneg ((j : ℤ) - 1), sq_nonneg (j : ℤ)]

/-- `θ_n = 2e^{-9n/2}`, the quantity of Lemma 8.16 used in (A.22). -/
noncomputable def theta (n : ℕ) : ℝ := 2 * Real.exp (-9 * (n : ℝ) / 2)

/-- The factor `A_σ = (1 + β/(1-β) exp((8n/σ²) max{1, σ/√θ}))^θ` of Lemma 4.2, after (4.6)
(printed p.26), as used in the proof of Lemma 8.18: flattening power `θ = α` and failure
probability `β = e^{-9n}`. -/
noncomputable def Asigma (α σ : ℝ) (n : ℕ) : ℝ :=
  (1 + Real.exp (-9 * (n : ℝ)) / (1 - Real.exp (-9 * (n : ℝ))) *
      Real.exp (8 * (n : ℝ) / σ ^ 2 * max 1 (σ / Real.sqrt α))) ^ α

/-- Some natural number `R` satisfies `R² ≥ 16(1 + σ²/α)`. -/
theorem exists_radius (α : ℚ) (σ : ℕ) : ∃ R : ℕ, 16 * (1 + (σ : ℚ) ^ 2 / α) ≤ (R : ℚ) ^ 2 := by
  refine ⟨⌈16 * (1 + (σ : ℚ) ^ 2 / α)⌉₊ + 1, ?_⟩
  have h1 := Nat.le_ceil (16 * (1 + (σ : ℚ) ^ 2 / α))
  have h2 : (0 : ℚ) ≤ (⌈16 * (1 + (σ : ℚ) ^ 2 / α)⌉₊ : ℚ) := Nat.cast_nonneg _
  push_cast
  nlinarith

/-- The least natural number `R` with `R² ≥ 16(1 + σ²/α)` (A.4.3, before (A.20)). -/
def leastRadius (α : ℚ) (σ : ℕ) : ℕ := Nat.find (exists_radius α σ)

/-- The least radius satisfies its defining inequality. -/
theorem leastRadius_spec (α : ℚ) (σ : ℕ) :
    16 * (1 + (σ : ℚ) ^ 2 / α) ≤ (leastRadius α σ : ℚ) ^ 2 :=
  Nat.find_spec (exists_radius α σ)

/-- Every natural number below the least radius violates the defining inequality. -/
theorem lt_of_lt_leastRadius {α : ℚ} {σ R' : ℕ} (h : R' < leastRadius α σ) :
    (R' : ℚ) ^ 2 < 16 * (1 + (σ : ℚ) ^ 2 / α) :=
  not_le.mp (Nat.find_min (exists_radius α σ) h)

/-- The least radius is at most every natural number satisfying the defining inequality. -/
theorem leastRadius_le {α : ℚ} {σ N : ℕ} (h : 16 * (1 + (σ : ℚ) ^ 2 / α) ≤ (N : ℚ) ^ 2) :
    leastRadius α σ ≤ N :=
  Nat.find_min' (exists_radius α σ) h

/-- The three stopping tests (A.20) of the doubling search at scale `σ`, with the least radius. -/
def ScaleOK (α β a r s h Δ : ℚ) (σ : ℕ) : Prop :=
  2 * (leastRadius α σ : ℚ) / (σ : ℚ) ^ 2 ≤ 9 / 2 ∧
    6 * ((leastRadius α σ : ℚ) + 2) * (1 + r) / (σ : ℚ) ^ 2 ≤ 2 * β * a ∧
    α * (leastRadius α σ : ℚ) / (σ : ℚ) ^ 2 ≤ s * h / (32 * Δ)

instance (α β a r s h Δ : ℚ) : DecidablePred (ScaleOK α β a r s h Δ) := fun _ => by
  unfold ScaleOK; infer_instance

/-- The doubling search of (A.20), started at `σ = 1`, terminates. -/
theorem exists_scaleOK {α β a r s h Δ : ℚ} (hα : 0 < α) (hα1 : α ≤ 1 / 2) (hβ : 0 < β)
    (ha : 0 < a) (hr : 0 < r) (hs : 0 < s) (hh : 0 < h) (hΔ : 0 < Δ) :
    ∃ j : ℕ, ScaleOK α β a r s h Δ (2 ^ j) := by
  set N : ℕ := ⌈32 / α⌉₊ with hN
  have hNge : 32 / α ≤ (N : ℚ) := Nat.le_ceil _
  have h64 : (64 : ℚ) ≤ 32 / α := by rw [le_div_iff₀ hα]; linarith
  have hN1 : (1 : ℚ) ≤ N := by linarith
  have hRle : ∀ σ : ℕ, 1 ≤ σ → (leastRadius α σ : ℚ) ≤ N * σ := by
    intro σ hσ
    have hσq : (1 : ℚ) ≤ σ := by exact_mod_cast hσ
    have hdiv : 1 ≤ (σ : ℚ) ^ 2 / α := by
      rw [le_div_iff₀ hα]; nlinarith
    have hN2 : 32 / α ≤ (N : ℚ) ^ 2 := by nlinarith
    have key : 16 * (1 + (σ : ℚ) ^ 2 / α) ≤ ((N * σ : ℕ) : ℚ) ^ 2 := by
      have e1 : (((N * σ : ℕ) : ℚ)) ^ 2 = (N : ℚ) ^ 2 * (σ : ℚ) ^ 2 := by push_cast; ring
      have e2 : 32 / α * (σ : ℚ) ^ 2 = 32 * ((σ : ℚ) ^ 2 / α) := by ring
      have e3 : 32 / α * (σ : ℚ) ^ 2 ≤ (N : ℚ) ^ 2 * (σ : ℚ) ^ 2 :=
        mul_le_mul_of_nonneg_right hN2 (sq_nonneg _)
      rw [e1]; nlinarith
    have := leastRadius_le key
    have h' : ((leastRadius α σ : ℕ) : ℚ) ≤ ((N * σ : ℕ) : ℚ) := by exact_mod_cast this
    push_cast at h'
    exact h'
  set T : ℚ := max (max (N : ℚ) (3 * ((N : ℚ) + 2) * (1 + r) / (β * a)))
    (32 * Δ * α * N / (s * h)) with hT
  refine ⟨⌈T⌉₊, ?_⟩
  have hσT : T ≤ ((2 ^ ⌈T⌉₊ : ℕ) : ℚ) := by
    have h1 : T ≤ (⌈T⌉₊ : ℚ) := Nat.le_ceil T
    have h2 : (⌈T⌉₊ : ℚ) < ((2 ^ ⌈T⌉₊ : ℕ) : ℚ) := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  set σ : ℕ := 2 ^ ⌈T⌉₊ with hσdef
  have hσ1 : 1 ≤ σ := Nat.one_le_two_pow
  have hσq : (1 : ℚ) ≤ σ := by exact_mod_cast hσ1
  have hσpos : (0 : ℚ) < σ := by linarith
  have hσ2 : (0 : ℚ) < (σ : ℚ) ^ 2 := by positivity
  have hR := hRle σ hσ1
  have hR0 : (0 : ℚ) ≤ leastRadius α σ := Nat.cast_nonneg _
  have hT1 : (N : ℚ) ≤ σ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hσT
  have hT2 : 3 * ((N : ℚ) + 2) * (1 + r) / (β * a) ≤ σ :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hσT
  have hT3 : 32 * Δ * α * N / (s * h) ≤ σ := le_trans (le_max_right _ _) hσT
  unfold ScaleOK
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ hσ2]
    have := mul_le_mul_of_nonneg_right hT1 hσpos.le
    nlinarith
  · rw [div_le_iff₀ hσ2]
    have hba : 0 < β * a := mul_pos hβ ha
    have h' : 3 * ((N : ℚ) + 2) * (1 + r) ≤ σ * (β * a) := (div_le_iff₀ hba).mp hT2
    have hR2 : (leastRadius α σ : ℚ) + 2 ≤ ((N : ℚ) + 2) * σ := by nlinarith
    have h1r : (0 : ℚ) < 1 + r := by linarith
    calc 6 * ((leastRadius α σ : ℚ) + 2) * (1 + r)
        ≤ 6 * (((N : ℚ) + 2) * σ) * (1 + r) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR2 (by norm_num)) h1r.le
      _ = 2 * (3 * ((N : ℚ) + 2) * (1 + r)) * σ := by ring
      _ ≤ 2 * (σ * (β * a)) * σ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h' (by norm_num)) hσpos.le
      _ = 2 * β * a * (σ : ℚ) ^ 2 := by ring
  · rw [div_le_iff₀ hσ2]
    have hsh : 0 < s * h := mul_pos hs hh
    have h' : 32 * Δ * α * N ≤ σ * (s * h) := (div_le_iff₀ hsh).mp hT3
    have hΔ32 : 0 < 32 * Δ := by linarith
    have h2 := mul_le_mul_of_nonneg_left hR (le_of_lt (mul_pos hΔ32 hα))
    have h3 := mul_le_mul_of_nonneg_right h' hσpos.le
    have key : α * (leastRadius α σ : ℚ) * (32 * Δ) ≤ s * h * (σ : ℚ) ^ 2 := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hΔ32]
    linarith

/-- An explicit dyadic choice of `r` in (A.16): `r = 2^{-j}/1000` with `j` least such that
`4^{-j} ≤ b`. -/
theorem exists_dyadic_radius {b : ℚ} (hb0 : 0 < b) (hb1 : b < 1) :
    ∃ j : ℕ, b / (4 * 10 ^ 6) ≤ (1 / (1000 * 2 ^ j) : ℚ) ^ 2 ∧
      (1 / (1000 * 2 ^ j) : ℚ) ^ 2 ≤ b / 10 ^ 6 := by
  have hex : ∃ j : ℕ, 1 ≤ b * 4 ^ j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / b) (by norm_num : (1 : ℚ) < 4)
    refine ⟨j, ?_⟩
    rw [div_lt_iff₀ hb0] at hj
    linarith
  classical
  set j := Nat.find hex with hjdef
  have hspec : 1 ≤ b * 4 ^ j := Nat.find_spec hex
  have hj0 : j ≠ 0 := by
    intro h0
    rw [h0, pow_zero, mul_one] at hspec
    linarith
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hmin : ¬ 1 ≤ b * 4 ^ i := Nat.find_min hex (by omega)
  have hlt : b * 4 ^ i < 1 := not_le.mp hmin
  have e : (1 / (1000 * 2 ^ j) : ℚ) ^ 2 = 1 / (10 ^ 6 * 4 ^ j) := by
    rw [div_pow, mul_pow, ← pow_mul, mul_comm j 2, pow_mul]; norm_num
  have h4 : (0 : ℚ) < 4 ^ j := by positivity
  refine ⟨j, ?_, ?_⟩ <;> rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  · rw [hi, pow_succ (4 : ℚ) i]
    nlinarith
  · nlinarith

/-- The size conditions of (A.22) hold as soon as `n ≥ 2βΔ + 1/ξ`. -/
theorem cutoff_conditions {B ξ α : ℝ} (hB : 0 ≤ B) (hξ : 0 < ξ) (hξ1 : ξ ≤ 1 / 64)
    (hα : α ≤ 1 / 2) (n : ℕ) (hn : B + 1 / ξ ≤ n) :
    (1 + Real.exp B) * Real.exp (-9 * n) ≤ 1 / 2 ∧
      α * Real.log (1 + 2 * Real.exp B * Real.exp (-9 * n / 2)) ≤ ξ := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hkey : Real.exp B * Real.exp (-9 * n / 2) ≤ ξ := by
    rw [← Real.exp_add]
    have hinv : 0 ≤ 1 / ξ := by positivity
    have h1 : B + -9 * n / 2 ≤ -(1 / ξ) := by nlinarith
    calc Real.exp (B + -9 * n / 2) ≤ Real.exp (-(1 / ξ)) := Real.exp_le_exp.mpr h1
      _ = (Real.exp (1 / ξ))⁻¹ := Real.exp_neg _
      _ ≤ (1 / ξ)⁻¹ := by
          apply inv_anti₀ (by positivity)
          linarith [Real.add_one_le_exp (1 / ξ)]
      _ = ξ := by rw [one_div, inv_inv]
  have hF : 0 < Real.exp (-9 * (n : ℝ) / 2) := Real.exp_pos _
  have hFle : Real.exp (-9 * (n : ℝ) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  constructor
  · have hE1 : 1 ≤ Real.exp B := Real.one_le_exp hB
    have h9 : Real.exp (-9 * (n : ℝ)) =
        Real.exp (-9 * (n : ℝ) / 2) * Real.exp (-9 * (n : ℝ) / 2) := by
      rw [← Real.exp_add]; ring_nf
    have hEF : 0 ≤ Real.exp B * Real.exp (-9 * (n : ℝ) / 2) := by positivity
    calc (1 + Real.exp B) * Real.exp (-9 * (n : ℝ))
        ≤ 2 * Real.exp B * Real.exp (-9 * (n : ℝ)) := by
          have := Real.exp_pos (-9 * (n : ℝ))
          nlinarith
      _ = 2 * (Real.exp B * Real.exp (-9 * (n : ℝ) / 2)) * Real.exp (-9 * (n : ℝ) / 2) := by
          rw [h9]; ring
      _ ≤ 2 * ξ * 1 := by
          apply mul_le_mul (by linarith) hFle hF.le (by linarith)
      _ ≤ 1 / 2 := by linarith
  · have hx : 0 ≤ 2 * Real.exp B * Real.exp (-9 * (n : ℝ) / 2) := by positivity
    have hlog : Real.log (1 + 2 * Real.exp B * Real.exp (-9 * (n : ℝ) / 2)) ≤
        2 * Real.exp B * Real.exp (-9 * (n : ℝ) / 2) := by
      have := Real.log_le_sub_one_of_pos
        (by linarith : (0 : ℝ) < 1 + 2 * Real.exp B * Real.exp (-9 * (n : ℝ) / 2))
      linarith
    have hlog0 : 0 ≤ Real.log (1 + 2 * Real.exp B * Real.exp (-9 * (n : ℝ) / 2)) :=
      Real.log_nonneg (by linarith)
    calc α * Real.log (1 + 2 * Real.exp B * Real.exp (-9 * (n : ℝ) / 2))
        ≤ (1 / 2) * (2 * Real.exp B * Real.exp (-9 * (n : ℝ) / 2)) :=
          mul_le_mul hα hlog hlog0 (by norm_num)
      _ = Real.exp B * Real.exp (-9 * (n : ℝ) / 2) := by ring
      _ ≤ ξ := hkey

/-- `4q₀ ≤ 2^{29n}` once `n ≥ max{4, q₀}`; this gives (A.60). -/
theorem repair_of_large {q0 n : ℕ} (h4 : 4 ≤ n) (hq : q0 ≤ n) : 4 * q0 ≤ 2 ^ (29 * n) := by
  have h1 : n < 2 ^ n := Nat.lt_two_pow_self
  have h2 : 2 ^ (n + 2) ≤ 2 ^ (29 * n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [pow_add]; ring
  calc 4 * q0 ≤ 4 * n := by omega
    _ ≤ 4 * 2 ^ n := Nat.mul_le_mul_left 4 h1.le
    _ = 2 ^ (n + 2) := h3.symm
    _ ≤ 2 ^ (29 * n) := h2

/-- For `x ≥ 1`, `e^{-x} ≤ 1/2`. -/
theorem exp_neg_le_half {x : ℝ} (hx : 1 ≤ x) : Real.exp (-x) ≤ 1 / 2 := by
  have h := Real.add_one_le_exp x
  have hpos := Real.exp_pos x
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ hpos (by norm_num)]
  linarith

/-- The factor `A_σ` of Lemma 4.2 is at most two for every `n ≥ 1`, as soon as `σ ≥ 1`,
`R ≥ 4 max{1, σ/√α}` and `2R/σ² ≤ 9/2`. -/
theorem Asigma_le_two {α σ R : ℝ} (hα1 : α ≤ 1) (hσ : 1 ≤ σ)
    (hR : 4 * max 1 (σ / Real.sqrt α) ≤ R) (hscale : 2 * R / σ ^ 2 ≤ 9 / 2) (n : ℕ)
    (hn : 1 ≤ n) : Asigma α σ n ≤ 2 := by
  unfold Asigma
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hE0 : 0 < Real.exp (-9 * (n : ℝ)) := Real.exp_pos _
  have hE : Real.exp (-9 * (n : ℝ)) ≤ 1 / 2 := by
    have := exp_neg_le_half (x := 9 * (n : ℝ)) (by linarith)
    rwa [neg_mul]
  have hσ2 : (1 : ℝ) ≤ σ ^ 2 := by nlinarith
  have hσ2pos : (0 : ℝ) < σ ^ 2 := by linarith
  have hX : Real.exp (8 * (n : ℝ) / σ ^ 2 * max 1 (σ / Real.sqrt α)) ≤
      Real.exp (9 * (n : ℝ) / 2) := by
    apply Real.exp_le_exp.mpr
    have h2 : R ≤ 9 / 4 * σ ^ 2 := by
      rw [div_le_iff₀ hσ2pos] at hscale; linarith
    have hn0 : (0 : ℝ) ≤ n := by linarith
    have h3 : (n : ℝ) * (4 * max 1 (σ / Real.sqrt α)) ≤ n * R :=
      mul_le_mul_of_nonneg_left hR hn0
    have h4 := mul_le_mul_of_nonneg_left h2 hn0
    have e : 8 * (n : ℝ) / σ ^ 2 * max 1 (σ / Real.sqrt α) =
        2 * ((n : ℝ) * (4 * max 1 (σ / Real.sqrt α))) / σ ^ 2 := by ring
    rw [e, div_le_iff₀ hσ2pos]
    nlinarith
  have hden : (1 : ℝ) / 2 ≤ 1 - Real.exp (-9 * (n : ℝ)) := by linarith
  have hratio : Real.exp (-9 * (n : ℝ)) / (1 - Real.exp (-9 * (n : ℝ))) ≤
      2 * Real.exp (-9 * (n : ℝ)) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hE0.le (by linarith : (0 : ℝ) ≤ 1 - 2 * Real.exp (-9 * (n : ℝ)))]
  have hprod : Real.exp (-9 * (n : ℝ)) * Real.exp (9 * (n : ℝ) / 2) ≤ 1 / 2 := by
    rw [← Real.exp_add]
    have := exp_neg_le_half (x := 9 * (n : ℝ) / 2) (by linarith)
    have e : -9 * (n : ℝ) + 9 * (n : ℝ) / 2 = -(9 * (n : ℝ) / 2) := by ring
    rw [e]; exact this
  set X := Real.exp (8 * (n : ℝ) / σ ^ 2 * max 1 (σ / Real.sqrt α)) with hXdef
  have hX0 : 0 < X := Real.exp_pos _
  have hq0 : 0 ≤ Real.exp (-9 * (n : ℝ)) / (1 - Real.exp (-9 * (n : ℝ))) :=
    div_nonneg hE0.le (by linarith)
  have hbase1 : 1 ≤ 1 + Real.exp (-9 * (n : ℝ)) / (1 - Real.exp (-9 * (n : ℝ))) * X := by
    have : 0 ≤ Real.exp (-9 * (n : ℝ)) / (1 - Real.exp (-9 * (n : ℝ))) * X :=
      mul_nonneg hq0 hX0.le
    linarith
  have hbase2 : 1 + Real.exp (-9 * (n : ℝ)) / (1 - Real.exp (-9 * (n : ℝ))) * X ≤ 2 := by
    have h1 : Real.exp (-9 * (n : ℝ)) / (1 - Real.exp (-9 * (n : ℝ))) * X ≤
        2 * Real.exp (-9 * (n : ℝ)) * Real.exp (9 * (n : ℝ) / 2) :=
      mul_le_mul hratio hX hX0.le (by positivity)
    nlinarith
  calc (1 + Real.exp (-9 * (n : ℝ)) / (1 - Real.exp (-9 * (n : ℝ))) * X) ^ α
      ≤ (1 + Real.exp (-9 * (n : ℝ)) / (1 - Real.exp (-9 * (n : ℝ))) * X) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hbase1 hα1
    _ = 1 + Real.exp (-9 * (n : ℝ)) / (1 - Real.exp (-9 * (n : ℝ))) * X := Real.rpow_one _
    _ ≤ 2 := hbase2

/-! ## Numerical margins in the radius `r` -/

/-- `√(1+x) < 2` for `0 ≤ x < 3`. -/
theorem sqrt_one_add_lt_two {x : ℝ} (hx : x < 3) : Real.sqrt (1 + x) < 2 :=
  (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith)

/-- `√(1+x) ≤ 1 + 1/1000` for `0 ≤ x ≤ 1/4000`. -/
theorem sqrt_one_add_le {x : ℝ} (hx : x ≤ 1 / 4000) :
    Real.sqrt (1 + x) ≤ 1 + 1 / 1000 :=
  (Real.sqrt_le_left (by norm_num)).mpr (by nlinarith)

/-- The center margin in the proof of Lemma A.26. -/
theorem center_margin_aux {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 4000) :
    2 * Real.sqrt (1 + x) * (x / 1000 + Real.sqrt (6 * (x ^ 2 / 10 ^ 6))) < x / 50 := by
  have h6 : Real.sqrt (6 * (x ^ 2 / 10 ^ 6)) ≤ 3 * x / 1000 :=
    (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
  have h2 : Real.sqrt (1 + x) < 2 := sqrt_one_add_lt_two (by linarith)
  have hs0 := Real.sqrt_nonneg (6 * (x ^ 2 / 10 ^ 6))
  have hpos : 0 < x / 1000 + Real.sqrt (6 * (x ^ 2 / 10 ^ 6)) := by linarith
  calc 2 * Real.sqrt (1 + x) * (x / 1000 + Real.sqrt (6 * (x ^ 2 / 10 ^ 6)))
      < 2 * 2 * (x / 1000 + Real.sqrt (6 * (x ^ 2 / 10 ^ 6))) := by
        have := mul_lt_mul_of_pos_right h2 hpos
        linarith
    _ ≤ 2 * 2 * (x / 1000 + 3 * x / 1000) := by linarith
    _ < x / 50 := by linarith

/-- The spectral part of the localization radius in Lemmas 8.12 and A.26. -/
theorem loc_spectral_aux {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 4000) :
    2 * Real.sqrt (5 * (1 + x) * (x ^ 2 / 10 ^ 6)) ≤ x / 200 := by
  have : Real.sqrt (5 * (1 + x) * (x ^ 2 / 10 ^ 6)) ≤ x / 400 :=
    (Real.sqrt_le_left (by positivity)).mpr
      (by nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ 1 / 4 - x)])
  linarith

/-- The residual part of the localization radius in Lemmas 8.12 and A.26. -/
theorem loc_residual_aux {x hh w : ℝ} (hx0 : 0 < x) (hh0 : 0 < hh)
    (hw : w = 1 + 1000 * hh / x ^ 2) : Real.sqrt (hh / (50 * w)) ≤ x / 200 := by
  have hx2 : 0 < x ^ 2 := by positivity
  have hw' : w * x ^ 2 = x ^ 2 + 1000 * hh := by
    rw [hw, add_mul, div_mul_cancel₀ _ hx2.ne']; ring
  have hwpos : 0 < w := by rw [hw]; positivity
  apply (Real.sqrt_le_left (by positivity)).mpr
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- The anchor margin in the proof of Lemma A.26. -/
theorem anchor_margin_aux {x : ℝ} (hx0 : 0 < x) :
    x / 1000 + Real.sqrt (12 * (x ^ 2 / 10 ^ 6)) < x / 200 := by
  have hx2 : 0 < x ^ 2 := by positivity
  have : Real.sqrt (12 * (x ^ 2 / 10 ^ 6)) < 4 * x / 1000 :=
    (Real.sqrt_lt' (by positivity)).mpr (by nlinarith)
  linarith

/-- The planted-signal margin in the proof of Lemma 8.13, (8.28). -/
theorem signal_aux {b ν x : ℝ} (hb : 0 ≤ b) (hν : ν ≤ b / 10 ^ 12)
    (hx : x ≤ Real.sqrt b / 1000) : Real.sqrt b / 4 ≤ Real.sqrt (b - ν) - 3 * x := by
  have hs : 9 / 10 * Real.sqrt b ≤ Real.sqrt (b - ν) := by
    apply Real.le_sqrt_of_sq_le
    have := Real.sq_sqrt hb
    nlinarith
  have := Real.sqrt_nonneg b
  linarith

/-- The eigenvector distance bound in the proof of Lemma 8.13. -/
theorem eigvec_distance_aux {x : ℝ} (hx0 : 0 < x) :
    Real.sqrt 2 * ((2 + 1 / 50) * x) < 3 * x := by
  have h2 : Real.sqrt 2 < 29 / 20 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hp : 0 < (2 + 1 / 50) * x := by positivity
  have := mul_lt_mul_of_pos_right h2 hp
  linarith

/-! ## The parameter choices -/

/-- The public constants of Algorithm A.37 as the paper chooses them in (A.16)–(A.22) and
(A.60), from the certificate constants `K, L, η` of Proposition 8.5 and the privacy target `ε`.
`RIPConst δ C` stands for the requirement of [CP11, Theorem 2.3] on `C_T`. -/
structure KSParamChoices (d γ ε : ℝ) (K L η : ℚ) (RIPConst : ℚ → ℕ → Prop) where
  /-- Certificate constants of Proposition 8.5 (fixed rationals). -/
  K_pos : 0 < K
  L_pos : 0 < L
  η_pos : 0 < η
  /-- `η ≤ K` (A.4.3: the certificate event is nonempty). -/
  η_le_K : η ≤ K
  /-- The rational privacy level `ε̄` of the comparison law, `0 < ε̄ ≤ min{1, ε/2}`. -/
  εbar : ℚ
  εbar_pos : 0 < εbar
  εbar_le_one : εbar ≤ 1
  εbar_le_half : (εbar : ℝ) ≤ ε / 2
  /-- (A.16) diagonal cap `Γ = 2 + 4K/η`. -/
  Γ : ℚ
  Γ_eq : Γ = 2 + 4 * K / η
  /-- (A.16) score sensitivity `Δ = ΓL`. -/
  Δ : ℚ
  Δ_eq : Δ = Γ * L
  /-- (A.16) overlap threshold `b = η/(16K)`. -/
  b : ℚ
  b_eq : b = η / (16 * K)
  /-- (A.16) localization radius `r`, rational with `b/(4·10⁶) ≤ r² ≤ b/10⁶`. -/
  r : ℚ
  r_pos : 0 < r
  r_sq_ge : b / (4 * 10 ^ 6) ≤ r ^ 2
  r_sq_le : r ^ 2 ≤ b / 10 ^ 6
  /-- (A.16) RIP distortion `δ_T = r`. -/
  δT : ℚ
  δT_eq : δT = r
  /-- (A.16) spectral tolerance `ν = r²/10⁶`. -/
  ν : ℚ
  ν_eq : ν = r ^ 2 / 10 ^ 6
  /-- (A.16) score threshold `h = ην/16`. -/
  h : ℚ
  h_eq : h = η * ν / 16
  /-- (A.17) sketch constant `C_T ≥ 1`, sufficient for rank-two RIP of distortion `r`. -/
  CT : ℕ
  one_le_CT : 1 ≤ CT
  CT_rip : RIPConst r CT
  /-- (A.18) regularization `a = h/(100(1+r))`. -/
  a : ℚ
  a_eq : a = h / (100 * (1 + r))
  /-- (A.18) residual weight `w = 1 + 1000h/r²`. -/
  w : ℚ
  w_eq : w = 1 + 1000 * h / r ^ 2
  /-- (A.18) inverse temperature `β = 200(4C_T + 10)/h`. -/
  β : ℚ
  β_eq : β = 200 * (4 * (CT : ℚ) + 10) / h
  /-- (A.19) flattening power `α = min{1/2, ε̄/(32βΔ)}`. -/
  α : ℚ
  α_eq : α = min (1 / 2) (εbar / (32 * β * Δ))
  /-- (A.19) sampler tolerance `ξ = ε̄/64`. -/
  ξ : ℚ
  ξ_eq : ξ = εbar / 64
  /-- (A.19) comparison privacy budget `ε_a = ε̄/4`. -/
  εa : ℚ
  εa_eq : εa = εbar / 4
  /-- (A.19) repaired privacy budget `ε_p = ε̄/2`. -/
  εp : ℚ
  εp_eq : εp = εbar / 2
  /-- (A.19) extension rate `s = ε̄/2`. -/
  s : ℚ
  s_eq : s = εbar / 2
  /-- (A.20) smoothing scale, an integer `σ ≥ 1`. -/
  σ : ℕ
  one_le_σ : 1 ≤ σ
  /-- (A.20) output radius: the least integer `R` with `R² ≥ 16(1 + σ²/α)`. -/
  R : ℕ
  R_sq : 16 * (1 + (σ : ℚ) ^ 2 / α) ≤ (R : ℚ) ^ 2
  R_least : ∀ R' : ℕ, R' < R → (R' : ℚ) ^ 2 < 16 * (1 + (σ : ℚ) ^ 2 / α)
  /-- (A.20) Gaussian envelope rate `b_σ = αR/σ²`. -/
  bσ : ℚ
  bσ_eq : bσ = α * R / (σ : ℚ) ^ 2
  /-- (A.20), first test: `2R/σ² ≤ 9/2`. -/
  scale_one : 2 * (R : ℚ) / (σ : ℚ) ^ 2 ≤ 9 / 2
  /-- (A.20), second test: `6(R+2)(1+r)/σ² ≤ 2βa`. -/
  scale_two : 6 * ((R : ℚ) + 2) * (1 + r) / (σ : ℚ) ^ 2 ≤ 2 * β * a
  /-- (A.20), third test: `b_σ ≤ sh/(32Δ)`. -/
  scale_three : bσ ≤ s * h / (32 * Δ)
  /-- (A.21) rounding threshold `t_b = 1000r`. -/
  tb : ℚ
  tb_eq : tb = 1000 * r
  /-- (A.21) rounding scale `M = 16R²/t_b`. -/
  M : ℚ
  M_eq : M = 16 * (R : ℚ) ^ 2 / tb
  /-- (A.21) overlap level `a_* = t_b/(32M)`. -/
  aStar : ℚ
  aStar_eq : aStar = tb / (32 * M)
  /-- (A.60) repair numerator, an integer `q₀ ≥ 2/ε̄`. -/
  q0 : ℕ
  q0_ge : 2 ≤ (q0 : ℚ) * εbar
  /-- The public size cutoff `n₀`. -/
  n0 : ℕ
  /-- A.4.3: `n₀ ≥ 4`. -/
  four_le_n0 : 4 ≤ n0
  /-- A.4.3: `n₀ ≥ 4Δ/h` (used in Lemma A.25). -/
  depth_le_n0 : 4 * Δ / h ≤ (n0 : ℚ)
  /-- A.4.3: `n₀ ≥ (1+γ)d` (valid SBM edge probabilities). -/
  edge_le_n0 : (1 + γ) * d ≤ (n0 : ℝ)
  /-- (A.22), first condition (size assumption of Lemma 8.15). -/
  cutoff_size : ∀ n : ℕ, n0 ≤ n → (1 + Real.exp (2 * β * Δ)) * Real.exp (-9 * n) ≤ 1 / 2
  /-- (A.22), third condition (tail term of (8.38)). -/
  cutoff_tail : ∀ n : ℕ, n0 ≤ n →
    (α : ℝ) * Real.log (1 + 2 * Real.exp (2 * β * Δ) * Real.exp (-9 * n / 2)) ≤ ξ
  /-- (A.60): `λ_n^fin = 2q₀2^{-29n} ≤ 1/2`. -/
  cutoff_repair : ∀ n : ℕ, n0 ≤ n → 2 * (q0 : ℝ) / (2 : ℝ) ^ (29 * n) ≤ 1 / 2

/-- The public constants of Algorithm A.37 together with every inequality between them that the
paper's proofs use. -/
structure KSPublicParams (d γ ε : ℝ) (K L η : ℚ) (RIPConst : ℚ → ℕ → Prop) extends
    KSParamChoices d γ ε K L η RIPConst where
  /-- Lemma A.24: the diagonal-cap margin `(Γ-1)/n ≥ 1/n`. -/
  Γ_ge_two : 2 ≤ Γ
  Δ_pos : 0 < Δ
  b_pos : 0 < b
  /-- A.4.3: `b ≤ 1/16`. -/
  b_le : b ≤ 1 / 16
  /-- Lemma A.25: `b = ρ²/8` with `ρ² = η/(2K)`. -/
  b_eq_rho : b = η / (2 * K) / 8
  /-- (A.16): `r ≤ √b/1000`. -/
  r_le_sqrt_b : (r : ℝ) ≤ Real.sqrt b / 1000
  /-- (A.16): `√b/2000 ≤ r`. -/
  sqrt_b_le_r : Real.sqrt b / 2000 ≤ (r : ℝ)
  /-- A.4.3: `r ≤ 1/4000`. -/
  r_le : r ≤ 1 / 4000
  ν_pos : 0 < ν
  /-- A.4.3 and Lemma 8.13: `ν ≤ b/10¹²`. -/
  ν_le_b : ν ≤ b / 10 ^ 12
  /-- Lemma A.26: `λ₂ ≤ ν < 1/4`. -/
  ν_lt_quarter : ν < 1 / 4
  /-- Lemma A.26: `λ₁ > 1 - ν ≥ 1/2`. -/
  one_sub_ν_ge : 1 / 2 ≤ 1 - ν
  /-- Lemma A.26: the power-method ratio `λ₂/λ₁ ≤ ν/(1-ν) ≤ 1/2`. -/
  power_ratio : ν / (1 - ν) ≤ 1 / 2
  h_pos : 0 < h
  /-- Lemma A.25: `ην/8 = 2h`. -/
  two_h_eq : 2 * h = η * ν / 8
  a_pos : 0 < a
  /-- Lemma 8.12: `a(1+δ_T) + h/100 = h/50`. -/
  latent_value_gap : a * (1 + δT) + h / 100 = h / 50
  one_le_w : 1 ≤ w
  β_pos : 0 < β
  /-- (A.18): `βh = 200(4C_T + 10)`. -/
  β_mul_h : β * h = 200 * (4 * (CT : ℚ) + 10)
  /-- (A.17): `m ≥ C_T n`. -/
  le_sketchDim' : ∀ n : ℕ, CT * n ≤ sketchDim CT n
  /-- (A.17): `m ≤ 4C_T n`. -/
  sketchDim_le' : ∀ n : ℕ, sketchDim CT n ≤ 4 * CT * n
  /-- (A.18): `m log 2 − nβh/200 ≤ −10n` (latent tail, Lemmas 8.12 and A.26). -/
  latent_tail : ∀ n : ℕ,
    (sketchDim CT n : ℝ) * Real.log 2 - n * β * h / 200 ≤ -10 * n
  α_pos : 0 < α
  α_le_half : α ≤ 1 / 2
  /-- (A.19) and §A.4.9: `ε_i = 2αβΔ ≤ ε̄/16`. -/
  εi_le : 2 * α * β * Δ ≤ εbar / 16
  /-- §A.4.9: `ε_i + 4ξ ≤ ε̄/8`. -/
  comparison_budget : 2 * α * β * Δ + 4 * ξ ≤ εbar / 8
  /-- §A.4.9: `ε̄/8 ≤ ε_a`. -/
  budget_le_εa : εbar / 8 ≤ εa
  εa_pos : 0 < εa
  /-- Lemma 8.20: `ε_a ≤ ε_p`. -/
  εa_le_εp : εa ≤ εp
  /-- §A.4.9: the extension gives `(ε_p + s) = ε̄`. -/
  εp_add_s : εp + s = εbar
  /-- Lemma A.36: `2ε̄ ≤ ε`. -/
  two_εbar_le : 2 * (εbar : ℝ) ≤ ε
  ξ_pos : 0 < ξ
  /-- Lemmas 8.19 and A.28: `ξ ≤ 1` (indeed `ξ ≤ 1/64`). -/
  ξ_le : ξ ≤ 1 / 64
  s_pos : 0 < s
  /-- Lemma 4.2: `R ≥ R_σ ≥ 4`. -/
  four_le_R : 4 ≤ R
  /-- Proof of Lemma 8.18: the norm threshold `4 max{1, σ/√α}` is at most `R`. -/
  norm_threshold : 4 * max 1 ((σ : ℝ) / Real.sqrt α) ≤ R
  /-- Proof of Proposition A.23: `R ≥ 4√(1 + σ²/α)`. -/
  radius_ge : 4 * Real.sqrt (1 + (σ : ℝ) ^ 2 / α) ≤ R
  /-- (A.53): proposals have expected squared norm `σ²/α ≤ R²/16`. -/
  reference_markov : (σ : ℚ) ^ 2 / α ≤ (R : ℚ) ^ 2 / 16
  bσ_nonneg : 0 ≤ bσ
  /-- (A.62): `sh/(8Δ) − b_σ ≥ 3sh/(32Δ)`. -/
  extension_rate : 3 * s * h / (32 * Δ) ≤ s * h / (8 * Δ) - bσ
  /-- (A.62): the extension exponent is positive. -/
  extension_exponent_pos : 0 < 3 * s * h / (32 * Δ)
  tb_pos : 0 < tb
  M_pos : 0 < M
  aStar_pos : 0 < aStar
  /-- (A.21): `a_* = t_b²/(512R²)`. -/
  aStar_eq_sq : aStar = tb ^ 2 / (512 * (R : ℚ) ^ 2)
  /-- (A.21): `a_* ≥ b/(2048R²)`. -/
  aStar_ge : b / (2048 * (R : ℚ) ^ 2) ≤ aStar
  /-- (A.21): `t_b ≤ √b`. -/
  tb_le_sqrt_b : (tb : ℝ) ≤ Real.sqrt b
  /-- (A.21): `√b/2 ≤ t_b`. -/
  sqrt_b_le_two_tb : Real.sqrt b ≤ 2 * (tb : ℝ)
  /-- Proof of Proposition A.23: `√b/(8M) − R²/M² ≥ t_b/(16M) = 2a_*`. -/
  rounding_margin : 2 * (aStar : ℝ) ≤ Real.sqrt b / (8 * M) - (R : ℝ) ^ 2 / (M : ℝ) ^ 2
  /-- Lemma A.26 and (A.35): `√(1+r) < 2`. -/
  rip_sqrt_lt_two : Real.sqrt (1 + r) < 2
  /-- Lemma 8.12: `√(1+δ_T) + r < 3`, so `B_G ⊆ 3𝔹_m ⊆ 𝒵`. -/
  ball_in_cube : Real.sqrt (1 + r) + r < 3
  /-- Lemma 8.13: `δ_T + √(1+δ_T) r ≤ (2 + 1/1000) r`. -/
  weyl_perturbation : (r : ℝ) + Real.sqrt (1 + r) * r ≤ (2 + 1 / 1000) * r
  /-- Lemma 8.13: eigengap `1 − 6r > 0.99`. -/
  eigengap_margin : 99 / 100 < 1 - 6 * r
  /-- Lemma 8.13: `(2 + 1/1000) r/(1 − 3r) ≤ (2 + 1/50) r`. -/
  eigvec_angle : (2 + 1 / 1000) * r / (1 - 3 * r) ≤ (2 + 1 / 50) * r
  /-- Lemma 8.13: sine at most `(2 + 1/50) r` gives distance `< 3r`. -/
  eigvec_distance : Real.sqrt 2 * ((2 + 1 / 50) * r) < 3 * r
  /-- Lemma 8.13, (8.28): `√(b − ν) − 3r ≥ √b/4`. -/
  signal_margin : Real.sqrt b / 4 ≤ Real.sqrt (b - ν) - 3 * r
  /-- Lemmas 8.12 and A.26: `2√(5(1+δ_T)ν) ≤ r/200`. -/
  localization_spectral : 2 * Real.sqrt (5 * (1 + δT) * ν) ≤ r / 200
  /-- Lemmas 8.12 and A.26: `√(h/(50w)) ≤ r/200`. -/
  localization_residual : Real.sqrt (h / (50 * w)) ≤ r / 200
  /-- Lemma A.26, (A.31): `2√(1+r)(r/1000 + √(6ν)) < r/50`. -/
  center_margin : 2 * Real.sqrt (1 + r) * ((r : ℝ) / 1000 + Real.sqrt (6 * ν)) < r / 50
  /-- Lemma A.26: `r/1000 + √(12ν) < r/200`. -/
  anchor_margin : (r : ℝ) / 1000 + Real.sqrt (12 * ν) < r / 200
  /-- Lemmas A.26 and A.27: `1 − (3 + 1/200) r > 9/10`. -/
  anchor_orientation : 9 / 10 < 1 - (3 + 1 / 200) * r
  /-- Lemma A.27: `(1+3r)/(2−3r) < 3/4`. -/
  chart_ratio : (1 + 3 * r) / (2 - 3 * r) < 3 / 4
  /-- (A.22), second condition. -/
  cutoff_loc : ∀ n : ℕ, n0 ≤ n → (α : ℝ) * Real.log (1 + theta n) ≤ ξ
  /-- A.4.3: `A_σ ≤ 2` for `n ≥ n₀` (it holds for every `n ≥ 1`). -/
  cutoff_Asigma : ∀ n : ℕ, n0 ≤ n → Asigma α σ n ≤ 2
  /-- (A.60): the repair coin threshold `2q₀ ≤ 2^{29n}`. -/
  repair_threshold : ∀ n : ℕ, n0 ≤ n → 2 * q0 ≤ 2 ^ (29 * n)
  /-- Lemma A.25: `2Δ/n ≤ h/2` for `n ≥ n₀`. -/
  depth_margin : ∀ n : ℕ, n0 ≤ n → 2 * Δ / n ≤ h / 2
  /-- A.4.3: `(d/n)(1+γ) ≤ 1` for `n ≥ n₀`. -/
  edge_prob_le_one : ∀ n : ℕ, n0 ≤ n → d / n * (1 + γ) ≤ 1
  /-- Lemma A.24: the spectral-cap margin `1 − ν − 1/n ≥ 1/2` for `n ≥ n₀`. -/
  spectral_cap_margin : ∀ n : ℕ, n0 ≤ n → 1 / 2 ≤ 1 - ν - 1 / (n : ℚ)
  /-- (8.41) with the present parameters: the tail factor `t_n ≤ 2e^{2βΔ}e^{-9n/2}`. -/
  phase_tail : ∀ n : ℕ, n0 ≤ n →
    Real.exp (2 * β * Δ) * Real.exp (-9 * n) /
        (1 - (1 + Real.exp (2 * β * Δ)) * Real.exp (-9 * n)) *
        Real.exp (2 * n * R / (σ : ℝ) ^ 2) ≤
      2 * Real.exp (2 * β * Δ) * Real.exp (-9 * n / 2)
  /-- Proof of Proposition A.23: `e^ξ 2^{1−α}(1+θ_n)^α ≤ 2e^{2ξ}` for `n ≥ n₀`. -/
  utility_envelope : ∀ n : ℕ, n0 ≤ n →
    Real.exp ξ * (2 : ℝ) ^ (1 - (α : ℝ)) * (1 + theta n) ^ (α : ℝ) ≤ 2 * Real.exp (2 * ξ)
  /-- (A.56): `K_n + τ_n^in 2^n ≤ 5e^{b_σ n + 2ξ}`. -/
  outer_envelope : ∀ n : ℕ,
    4 * Real.exp (bσ * n + 2 * ξ) + Real.exp (-10 * n) * 2 ^ n ≤ 5 * Real.exp (bσ * n + 2 * ξ)
  /-- Lemma A.36: `1 + e^{ε̄} < 4`. -/
  final_privacy_const : 1 + Real.exp εbar < 4
  /-- Lemma A.36: `e^{2ε̄} − 1 ≥ 2ε̄`. -/
  exp_two_εbar : 2 * (εbar : ℝ) ≤ Real.exp (2 * εbar) - 1
  /-- Lemma A.36: `q₀ε̄ ≥ 1`. -/
  q0_εbar_ge_one : 1 ≤ (q0 : ℚ) * εbar

namespace KSParamChoices

variable {d γ ε : ℝ} {K L η : ℚ} {RIPConst : ℚ → ℕ → Prop}
variable (C : KSParamChoices d γ ε K L η RIPConst)

/-- `Γ ≥ 2`. -/
theorem Γ_ge_two : 2 ≤ C.Γ := by
  rw [C.Γ_eq]
  have := div_nonneg (by linarith [C.K_pos] : (0 : ℚ) ≤ 4 * K) C.η_pos.le
  linarith

/-- `Δ > 0`. -/
theorem Δ_pos : 0 < C.Δ := by
  rw [C.Δ_eq]; exact mul_pos (by linarith [C.Γ_ge_two]) C.L_pos

/-- `b > 0`. -/
theorem b_pos : 0 < C.b := by
  rw [C.b_eq]; exact div_pos C.η_pos (by linarith [C.K_pos])

/-- `b ≤ 1/16`. -/
theorem b_le : C.b ≤ 1 / 16 := by
  rw [C.b_eq, div_le_iff₀ (by linarith [C.K_pos])]; linarith [C.η_le_K]

/-- `b = ρ²/8` with `ρ² = η/(2K)`. -/
theorem b_eq_rho : C.b = η / (2 * K) / 8 := by
  rw [C.b_eq]; ring

/-- `r ≤ 1/4000`. -/
theorem r_le : C.r ≤ 1 / 4000 := by
  by_contra hc
  replace hc := not_le.mp hc
  have h1 := C.r_sq_le
  have h2 := C.b_le
  nlinarith [mul_pos (sub_pos.mpr hc) (by linarith [C.r_pos] : (0 : ℚ) < C.r + 1 / 4000)]

private theorem r_pos_real : (0 : ℝ) < C.r := by exact_mod_cast C.r_pos

private theorem r_le_real : (C.r : ℝ) ≤ 1 / 4000 := by
  have h := ratCast_le C.r_le
  push_cast at h
  exact h

private theorem b_nonneg_real : (0 : ℝ) ≤ C.b := by exact_mod_cast C.b_pos.le

/-- `r ≤ √b/1000`. -/
theorem r_le_sqrt_b : (C.r : ℝ) ≤ Real.sqrt C.b / 1000 := by
  have h : (1000 * C.r) ^ 2 ≤ C.b := by nlinarith [C.r_sq_le]
  have h' : ((1000 * (C.r : ℝ))) ^ 2 ≤ (C.b : ℝ) := by exact_mod_cast h
  have := Real.le_sqrt_of_sq_le h'
  rw [le_div_iff₀ (by norm_num)]
  linarith

/-- `√b/2000 ≤ r`. -/
theorem sqrt_b_le_r : Real.sqrt C.b / 2000 ≤ (C.r : ℝ) := by
  have h : C.b ≤ (2000 * C.r) ^ 2 := by nlinarith [C.r_sq_ge]
  have h' : (C.b : ℝ) ≤ (2000 * (C.r : ℝ)) ^ 2 := by exact_mod_cast h
  have h2 := Real.sqrt_le_sqrt h'
  rw [Real.sqrt_sq (by linarith [C.r_pos_real])] at h2
  rw [div_le_iff₀ (by norm_num)]
  linarith

/-- `ν > 0`. -/
theorem ν_pos : 0 < C.ν := by
  rw [C.ν_eq]; have := C.r_pos; positivity

/-- `ν ≤ b/10¹²`. -/
theorem ν_le_b : C.ν ≤ C.b / 10 ^ 12 := by
  rw [C.ν_eq]; have := C.r_sq_le; linarith

/-- `ν < 1/4`. -/
theorem ν_lt_quarter : C.ν < 1 / 4 := by
  have := C.ν_le_b; have := C.b_le; linarith

/-- `1/2 ≤ 1 − ν`. -/
theorem one_sub_ν_ge : 1 / 2 ≤ 1 - C.ν := by
  have := C.ν_lt_quarter; linarith

/-- `ν/(1−ν) ≤ 1/2`. -/
theorem power_ratio : C.ν / (1 - C.ν) ≤ 1 / 2 := by
  have := C.ν_lt_quarter
  rw [div_le_iff₀ (by linarith)]
  linarith [C.ν_pos]

/-- `h > 0`. -/
theorem h_pos : 0 < C.h := by
  rw [C.h_eq]; exact div_pos (mul_pos C.η_pos C.ν_pos) (by norm_num)

/-- `2h = ην/8`. -/
theorem two_h_eq : 2 * C.h = η * C.ν / 8 := by rw [C.h_eq]; ring

/-- `a > 0`. -/
theorem a_pos : 0 < C.a := by
  rw [C.a_eq]; exact div_pos C.h_pos (by linarith [C.r_pos])

/-- `a(1 + δ_T) + h/100 = h/50`. -/
theorem latent_value_gap : C.a * (1 + C.δT) + C.h / 100 = C.h / 50 := by
  have hr : (1 : ℚ) + C.r ≠ 0 := by linarith [C.r_pos]
  rw [C.a_eq, C.δT_eq, div_mul_eq_mul_div, mul_div_mul_right _ _ hr]; ring

/-- `w ≥ 1`. -/
theorem one_le_w : 1 ≤ C.w := by
  rw [C.w_eq]
  have : 0 ≤ 1000 * C.h / C.r ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) C.h_pos.le) (sq_nonneg _)
  linarith

/-- `β > 0`. -/
theorem β_pos : 0 < C.β := by
  rw [C.β_eq]; exact div_pos (by positivity) C.h_pos

/-- `βh = 200(4C_T + 10)`. -/
theorem β_mul_h : C.β * C.h = 200 * (4 * (C.CT : ℚ) + 10) := by
  rw [C.β_eq, div_mul_cancel₀ _ C.h_pos.ne']

/-- (A.18): `m log 2 − nβh/200 ≤ −10n`. -/
theorem latent_tail (n : ℕ) :
    (sketchDim C.CT n : ℝ) * Real.log 2 - n * C.β * C.h / 200 ≤ -10 * n := by
  have hβh : (C.β : ℝ) * C.h = 200 * (4 * C.CT + 10) := by
    have := C.β_mul_h
    exact_mod_cast this
  have hm : (sketchDim C.CT n : ℝ) ≤ 4 * C.CT * n := by exact_mod_cast sketchDim_le C.CT n
  have hlog : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have hm0 : (0 : ℝ) ≤ sketchDim C.CT n := Nat.cast_nonneg _
  have h1 : (sketchDim C.CT n : ℝ) * Real.log 2 ≤ sketchDim C.CT n := by nlinarith
  have h2 : (n : ℝ) * C.β * C.h / 200 = n * (4 * C.CT + 10) := by
    rw [mul_assoc, hβh]; ring
  rw [h2]
  linarith

/-- `α > 0`. -/
theorem α_pos : 0 < C.α := by
  rw [C.α_eq]
  exact lt_min (by norm_num)
    (div_pos C.εbar_pos (mul_pos (mul_pos (by norm_num) C.β_pos) C.Δ_pos))

/-- `α ≤ 1/2`. -/
theorem α_le_half : C.α ≤ 1 / 2 := by rw [C.α_eq]; exact min_le_left _ _

/-- `ε_i = 2αβΔ ≤ ε̄/16`. -/
theorem εi_le : 2 * C.α * C.β * C.Δ ≤ C.εbar / 16 := by
  have hpos : 0 < 32 * C.β * C.Δ := mul_pos (mul_pos (by norm_num) C.β_pos) C.Δ_pos
  have h : C.α ≤ C.εbar / (32 * C.β * C.Δ) := by rw [C.α_eq]; exact min_le_right _ _
  rw [le_div_iff₀ hpos] at h
  have e : 2 * C.α * C.β * C.Δ = C.α * (32 * C.β * C.Δ) / 16 := by ring
  rw [e]
  linarith

/-- `ε_i + 4ξ ≤ ε̄/8`. -/
theorem comparison_budget : 2 * C.α * C.β * C.Δ + 4 * C.ξ ≤ C.εbar / 8 := by
  have := C.εi_le; rw [C.ξ_eq]; linarith

/-- `ε̄/8 ≤ ε_a`. -/
theorem budget_le_εa : C.εbar / 8 ≤ C.εa := by
  rw [C.εa_eq]; linarith [C.εbar_pos]

/-- `ε_a > 0`. -/
theorem εa_pos : 0 < C.εa := by rw [C.εa_eq]; linarith [C.εbar_pos]

/-- `ε_a ≤ ε_p`. -/
theorem εa_le_εp : C.εa ≤ C.εp := by
  rw [C.εa_eq, C.εp_eq]; linarith [C.εbar_pos]

/-- `ε_p + s = ε̄`. -/
theorem εp_add_s : C.εp + C.s = C.εbar := by rw [C.εp_eq, C.s_eq]; ring

/-- `2ε̄ ≤ ε`. -/
theorem two_εbar_le : 2 * (C.εbar : ℝ) ≤ ε := by linarith [C.εbar_le_half]

/-- `ξ > 0`. -/
theorem ξ_pos : 0 < C.ξ := by rw [C.ξ_eq]; linarith [C.εbar_pos]

/-- `ξ ≤ 1/64`. -/
theorem ξ_le : C.ξ ≤ 1 / 64 := by rw [C.ξ_eq]; linarith [C.εbar_le_one]

/-- `s > 0`. -/
theorem s_pos : 0 < C.s := by rw [C.s_eq]; linarith [C.εbar_pos]

/-- `R ≥ 4`. -/
theorem four_le_R : 4 ≤ C.R := by
  by_contra hc
  have h3' : C.R ≤ 3 := by omega
  have h3 : (C.R : ℚ) ≤ 3 := by exact_mod_cast h3'
  have h0 : (0 : ℚ) ≤ C.R := Nat.cast_nonneg _
  have hd : 0 ≤ (C.σ : ℚ) ^ 2 / C.α := div_nonneg (sq_nonneg _) C.α_pos.le
  have := C.R_sq
  nlinarith

private theorem R_sq_real : 16 * (1 + (C.σ : ℝ) ^ 2 / C.α) ≤ (C.R : ℝ) ^ 2 := by
  have := C.R_sq
  exact_mod_cast this

/-- `4 max{1, σ/√α} ≤ R`. -/
theorem norm_threshold : 4 * max 1 ((C.σ : ℝ) / Real.sqrt C.α) ≤ C.R := by
  have hα : (0 : ℝ) < C.α := by exact_mod_cast C.α_pos
  have hR4 : (4 : ℝ) ≤ C.R := by exact_mod_cast C.four_le_R
  have hRsq := C.R_sq_real
  have hsa : 0 < Real.sqrt C.α := Real.sqrt_pos.mpr hα
  rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4), max_le_iff]
  refine ⟨by linarith, ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ hsa]
  have h1 : (C.R : ℝ) * Real.sqrt C.α = Real.sqrt ((C.R : ℝ) ^ 2 * C.α) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  rw [h1]
  apply Real.le_sqrt_of_sq_le
  have e : (C.σ : ℝ) ^ 2 / C.α * C.α = (C.σ : ℝ) ^ 2 := div_mul_cancel₀ _ hα.ne'
  have := mul_le_mul_of_nonneg_right hRsq hα.le
  nlinarith

/-- `4√(1 + σ²/α) ≤ R`. -/
theorem radius_ge : 4 * Real.sqrt (1 + (C.σ : ℝ) ^ 2 / C.α) ≤ C.R := by
  have hα : (0 : ℝ) < C.α := by exact_mod_cast C.α_pos
  have e : 4 * Real.sqrt (1 + (C.σ : ℝ) ^ 2 / C.α) =
      Real.sqrt (16 * (1 + (C.σ : ℝ) ^ 2 / C.α)) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]
    congr 1
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [e]
  calc Real.sqrt (16 * (1 + (C.σ : ℝ) ^ 2 / C.α)) ≤ Real.sqrt ((C.R : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt C.R_sq_real
    _ = C.R := Real.sqrt_sq (Nat.cast_nonneg _)

/-- `σ²/α ≤ R²/16`. -/
theorem reference_markov : (C.σ : ℚ) ^ 2 / C.α ≤ (C.R : ℚ) ^ 2 / 16 := by
  have := C.R_sq; linarith

/-- `b_σ ≥ 0`. -/
theorem bσ_nonneg : 0 ≤ C.bσ := by
  rw [C.bσ_eq]
  exact div_nonneg (mul_nonneg C.α_pos.le (Nat.cast_nonneg _)) (sq_nonneg _)

/-- `sh/(8Δ) − b_σ ≥ 3sh/(32Δ)`. -/
theorem extension_rate : 3 * C.s * C.h / (32 * C.Δ) ≤ C.s * C.h / (8 * C.Δ) - C.bσ := by
  have e1 : C.s * C.h / (8 * C.Δ) = 4 * (C.s * C.h / (32 * C.Δ)) := by ring
  have e2 : 3 * C.s * C.h / (32 * C.Δ) = 3 * (C.s * C.h / (32 * C.Δ)) := by ring
  rw [e1, e2]
  linarith [C.scale_three]

/-- The extension exponent `3sh/(32Δ)` is positive. -/
theorem extension_exponent_pos : 0 < 3 * C.s * C.h / (32 * C.Δ) :=
  div_pos (mul_pos (mul_pos (by norm_num) C.s_pos) C.h_pos) (mul_pos (by norm_num) C.Δ_pos)

/-- `t_b > 0`. -/
theorem tb_pos : 0 < C.tb := by rw [C.tb_eq]; linarith [C.r_pos]

private theorem R_pos_rat : (0 : ℚ) < C.R := by
  have := C.four_le_R
  exact_mod_cast (by omega : 0 < C.R)

/-- `M > 0`. -/
theorem M_pos : 0 < C.M := by
  rw [C.M_eq]
  have := C.R_pos_rat
  exact div_pos (by positivity) C.tb_pos

/-- `a_* > 0`. -/
theorem aStar_pos : 0 < C.aStar := by
  rw [C.aStar_eq]; exact div_pos C.tb_pos (by linarith [C.M_pos])

/-- `a_* = t_b²/(512R²)`. -/
theorem aStar_eq_sq : C.aStar = C.tb ^ 2 / (512 * (C.R : ℚ) ^ 2) := by
  rw [C.aStar_eq, C.M_eq, ← mul_div_assoc, div_div_eq_mul_div]
  ring

/-- `a_* ≥ b/(2048R²)`. -/
theorem aStar_ge : C.b / (2048 * (C.R : ℚ) ^ 2) ≤ C.aStar := by
  rw [C.aStar_eq_sq, C.tb_eq]
  have hR := C.R_pos_rat
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_right C.r_sq_ge (sq_nonneg (C.R : ℚ))
  nlinarith

/-- `t_b ≤ √b`. -/
theorem tb_le_sqrt_b : (C.tb : ℝ) ≤ Real.sqrt C.b := by
  have h := C.r_le_sqrt_b
  have e : (C.tb : ℝ) = 1000 * C.r := by rw [C.tb_eq]; norm_num
  rw [e]; linarith

/-- `√b ≤ 2t_b`. -/
theorem sqrt_b_le_two_tb : Real.sqrt C.b ≤ 2 * (C.tb : ℝ) := by
  have h := C.sqrt_b_le_r
  have e : (C.tb : ℝ) = 1000 * C.r := by rw [C.tb_eq]; norm_num
  rw [e]; linarith

/-- `2a_* ≤ √b/(8M) − R²/M²`. -/
theorem rounding_margin :
    2 * (C.aStar : ℝ) ≤ Real.sqrt C.b / (8 * C.M) - (C.R : ℝ) ^ 2 / (C.M : ℝ) ^ 2 := by
  have htb : (0 : ℝ) < C.tb := by exact_mod_cast C.tb_pos
  have hMpos : (0 : ℝ) < C.M := by exact_mod_cast C.M_pos
  have hM : (C.M : ℝ) = 16 * (C.R : ℝ) ^ 2 / C.tb := by rw [C.M_eq]; norm_num
  have ha : (C.aStar : ℝ) = C.tb / (32 * C.M) := by rw [C.aStar_eq]; norm_num
  have hMt : (C.M : ℝ) * C.tb = 16 * (C.R : ℝ) ^ 2 := by rw [hM, div_mul_cancel₀ _ htb.ne']
  have hRM : (C.R : ℝ) ^ 2 / (C.M : ℝ) ^ 2 = C.tb / (16 * C.M) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination -(C.M : ℝ) * hMt
  rw [ha, hRM]
  have key : Real.sqrt C.b / (8 * C.M) - C.tb / (16 * C.M) - 2 * (C.tb / (32 * C.M)) =
      (Real.sqrt C.b - C.tb) / (8 * C.M) := by ring
  have hnn : 0 ≤ (Real.sqrt C.b - C.tb) / (8 * C.M) :=
    div_nonneg (by linarith [C.tb_le_sqrt_b]) (by positivity)
  linarith

private theorem ν_real : (C.ν : ℝ) = (C.r : ℝ) ^ 2 / 10 ^ 6 := by
  rw [C.ν_eq]; norm_num

/-- `√(1+r) < 2`. -/
theorem rip_sqrt_lt_two : Real.sqrt (1 + C.r) < 2 :=
  sqrt_one_add_lt_two (by linarith [C.r_le_real])

/-- `√(1+r) + r < 3`. -/
theorem ball_in_cube : Real.sqrt (1 + C.r) + C.r < 3 := by
  have := C.rip_sqrt_lt_two; linarith [C.r_le_real]

/-- `r + √(1+r) r ≤ (2 + 1/1000) r`. -/
theorem weyl_perturbation : (C.r : ℝ) + Real.sqrt (1 + C.r) * C.r ≤ (2 + 1 / 1000) * C.r := by
  have h := sqrt_one_add_le C.r_le_real
  have := mul_le_mul_of_nonneg_right h C.r_pos_real.le
  linarith

/-- `1 − 6r > 99/100`. -/
theorem eigengap_margin : 99 / 100 < 1 - 6 * C.r := by linarith [C.r_le]

/-- `(2 + 1/1000) r/(1 − 3r) ≤ (2 + 1/50) r`. -/
theorem eigvec_angle : (2 + 1 / 1000) * C.r / (1 - 3 * C.r) ≤ (2 + 1 / 50) * C.r := by
  have h1 := C.r_le
  have h0 := C.r_pos
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg h0.le (by linarith : (0 : ℚ) ≤ 19 / 1000 - 606 / 100 * C.r)]

/-- `√2 (2 + 1/50) r < 3r`. -/
theorem eigvec_distance : Real.sqrt 2 * ((2 + 1 / 50) * C.r) < 3 * C.r :=
  eigvec_distance_aux C.r_pos_real

/-- `√(b − ν) − 3r ≥ √b/4`. -/
theorem signal_margin : Real.sqrt C.b / 4 ≤ Real.sqrt (C.b - C.ν) - 3 * C.r := by
  have hν : (C.ν : ℝ) ≤ C.b / 10 ^ 12 := by
    have := C.ν_le_b
    exact_mod_cast this
  exact signal_aux C.b_nonneg_real hν C.r_le_sqrt_b

/-- `2√(5(1+δ_T)ν) ≤ r/200`. -/
theorem localization_spectral : 2 * Real.sqrt (5 * (1 + C.δT) * C.ν) ≤ C.r / 200 := by
  rw [C.δT_eq, C.ν_real]
  exact loc_spectral_aux C.r_pos_real C.r_le_real

/-- `√(h/(50w)) ≤ r/200`. -/
theorem localization_residual : Real.sqrt (C.h / (50 * C.w)) ≤ C.r / 200 := by
  have hh : (0 : ℝ) < C.h := by exact_mod_cast C.h_pos
  have hw : (C.w : ℝ) = 1 + 1000 * C.h / (C.r : ℝ) ^ 2 := by rw [C.w_eq]; norm_num
  exact loc_residual_aux C.r_pos_real hh hw

/-- `2√(1+r)(r/1000 + √(6ν)) < r/50`. -/
theorem center_margin :
    2 * Real.sqrt (1 + C.r) * ((C.r : ℝ) / 1000 + Real.sqrt (6 * C.ν)) < C.r / 50 := by
  rw [C.ν_real]
  exact center_margin_aux C.r_pos_real C.r_le_real

/-- `r/1000 + √(12ν) < r/200`. -/
theorem anchor_margin : (C.r : ℝ) / 1000 + Real.sqrt (12 * C.ν) < C.r / 200 := by
  rw [C.ν_real]
  exact anchor_margin_aux C.r_pos_real

/-- `1 − (3 + 1/200) r > 9/10`. -/
theorem anchor_orientation : 9 / 10 < 1 - (3 + 1 / 200) * C.r := by linarith [C.r_le]

/-- `(1+3r)/(2−3r) < 3/4`. -/
theorem chart_ratio : (1 + 3 * C.r) / (2 - 3 * C.r) < 3 / 4 := by
  have := C.r_le
  have := C.r_pos
  rw [div_lt_iff₀ (by linarith)]
  linarith

private theorem βΔ_nonneg : (0 : ℝ) ≤ 2 * C.β * C.Δ := by
  have hβ : (0 : ℝ) < C.β := by exact_mod_cast C.β_pos
  have hΔ : (0 : ℝ) < C.Δ := by exact_mod_cast C.Δ_pos
  positivity

/-- (A.22), second condition, from the third. -/
theorem cutoff_loc (n : ℕ) (hn : C.n0 ≤ n) : (C.α : ℝ) * Real.log (1 + theta n) ≤ C.ξ := by
  refine le_trans ?_ (C.cutoff_tail n hn)
  have hα : (0 : ℝ) ≤ C.α := by exact_mod_cast C.α_pos.le
  apply mul_le_mul_of_nonneg_left _ hα
  have hF := Real.exp_pos (-9 * (n : ℝ) / 2)
  have hE : 1 ≤ Real.exp (2 * (C.β : ℝ) * C.Δ) := Real.one_le_exp C.βΔ_nonneg
  apply Real.log_le_log (by unfold theta; positivity)
  unfold theta
  nlinarith

/-- `A_σ ≤ 2` for `n ≥ n₀`. -/
theorem cutoff_Asigma (n : ℕ) (hn : C.n0 ≤ n) : Asigma C.α C.σ n ≤ 2 := by
  have hα1 : (C.α : ℝ) ≤ 1 := by
    have h' := ratCast_le C.α_le_half
    push_cast at h'
    linarith
  have hσ : (1 : ℝ) ≤ C.σ := by exact_mod_cast C.one_le_σ
  have hscale : 2 * (C.R : ℝ) / (C.σ : ℝ) ^ 2 ≤ 9 / 2 := by
    have h := ratCast_le C.scale_one
    push_cast at h
    exact h
  exact Asigma_le_two hα1 hσ C.norm_threshold hscale n (by have := C.four_le_n0; omega)

/-- `2q₀ ≤ 2^{29n}` for `n ≥ n₀`. -/
theorem repair_threshold (n : ℕ) (hn : C.n0 ≤ n) : 2 * C.q0 ≤ 2 ^ (29 * n) := by
  have h := C.cutoff_repair n hn
  have hp : (0 : ℝ) < (2 : ℝ) ^ (29 * n) := by positivity
  rw [div_le_iff₀ hp] at h
  have h' : ((2 * C.q0 : ℕ) : ℝ) ≤ ((2 ^ (29 * n) : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h'

/-- `2Δ/n ≤ h/2` for `n ≥ n₀`. -/
theorem depth_margin (n : ℕ) (hn : C.n0 ≤ n) : 2 * C.Δ / n ≤ C.h / 2 := by
  have hn4 : (4 : ℚ) ≤ n := by exact_mod_cast le_trans C.four_le_n0 hn
  have hnpos : (0 : ℚ) < n := by linarith
  have h1 : 4 * C.Δ / C.h ≤ n := le_trans C.depth_le_n0 (by exact_mod_cast hn)
  rw [div_le_iff₀ C.h_pos] at h1
  rw [div_le_iff₀ hnpos]
  linarith

/-- `(d/n)(1+γ) ≤ 1` for `n ≥ n₀`. -/
theorem edge_prob_le_one (n : ℕ) (hn : C.n0 ≤ n) : d / n * (1 + γ) ≤ 1 := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast le_trans C.four_le_n0 hn
  have hnpos : (0 : ℝ) < n := by linarith
  have h1 : (1 + γ) * d ≤ n := le_trans C.edge_le_n0 (by exact_mod_cast hn)
  rw [div_mul_eq_mul_div, div_le_one hnpos]
  linarith

/-- `1 − ν − 1/n ≥ 1/2` for `n ≥ n₀`. -/
theorem spectral_cap_margin (n : ℕ) (hn : C.n0 ≤ n) : 1 / 2 ≤ 1 - C.ν - 1 / (n : ℚ) := by
  have hn4 : (4 : ℚ) ≤ n := by exact_mod_cast le_trans C.four_le_n0 hn
  have hnpos : (0 : ℚ) < n := by linarith
  have h1 : 1 / (n : ℚ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hnpos (by norm_num)]; linarith
  linarith [C.ν_lt_quarter]

/-- (8.41): `t_n ≤ 2e^{2βΔ}e^{-9n/2}` for `n ≥ n₀`. -/
theorem phase_tail (n : ℕ) (hn : C.n0 ≤ n) :
    Real.exp (2 * C.β * C.Δ) * Real.exp (-9 * n) /
        (1 - (1 + Real.exp (2 * C.β * C.Δ)) * Real.exp (-9 * n)) *
        Real.exp (2 * n * C.R / (C.σ : ℝ) ^ 2) ≤
      2 * Real.exp (2 * C.β * C.Δ) * Real.exp (-9 * n / 2) := by
  have hsize := C.cutoff_size n hn
  set E := Real.exp (2 * (C.β : ℝ) * C.Δ) with hEdef
  set F := Real.exp (-9 * (n : ℝ)) with hFdef
  have hE : 0 < E := Real.exp_pos _
  have hF : 0 < F := Real.exp_pos _
  have hden : 1 / 2 ≤ 1 - (1 + E) * F := by linarith
  have hσ : (1 : ℝ) ≤ C.σ := by exact_mod_cast C.one_le_σ
  have hσ2 : (0 : ℝ) < (C.σ : ℝ) ^ 2 := by positivity
  have hG : Real.exp (2 * n * C.R / (C.σ : ℝ) ^ 2) ≤ Real.exp (9 * n / 2) := by
    apply Real.exp_le_exp.mpr
    have h1 : 2 * (C.R : ℝ) / (C.σ : ℝ) ^ 2 ≤ 9 / 2 := by
      have h := ratCast_le C.scale_one
      push_cast at h
      exact h
    have e : 2 * (n : ℝ) * C.R / (C.σ : ℝ) ^ 2 = n * (2 * C.R / (C.σ : ℝ) ^ 2) := by ring
    rw [e]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hFG : F * Real.exp (9 * n / 2) = Real.exp (-9 * n / 2) := by
    rw [hFdef, ← Real.exp_add]; ring_nf
  have hEF : 0 ≤ E * F := by positivity
  calc E * F / (1 - (1 + E) * F) * Real.exp (2 * n * C.R / (C.σ : ℝ) ^ 2)
      ≤ E * F / (1 / 2) * Real.exp (9 * n / 2) := by
        apply mul_le_mul _ hG (Real.exp_pos _).le (by positivity)
        exact div_le_div_of_nonneg_left hEF (by norm_num) hden
    _ = 2 * E * (F * Real.exp (9 * n / 2)) := by ring
    _ = 2 * E * Real.exp (-9 * n / 2) := by rw [hFG]

/-- `e^ξ 2^{1−α}(1+θ_n)^α ≤ 2e^{2ξ}` for `n ≥ n₀`. -/
theorem utility_envelope (n : ℕ) (hn : C.n0 ≤ n) :
    Real.exp C.ξ * (2 : ℝ) ^ (1 - (C.α : ℝ)) * (1 + theta n) ^ (C.α : ℝ) ≤
      2 * Real.exp (2 * C.ξ) := by
  have hθ : 0 ≤ theta n := by unfold theta; positivity
  have hα : (0 : ℝ) < C.α := by exact_mod_cast C.α_pos
  have h1 : (1 + theta n) ^ (C.α : ℝ) ≤ Real.exp C.ξ := by
    rw [Real.rpow_def_of_pos (by linarith)]
    apply Real.exp_le_exp.mpr
    have := C.cutoff_loc n hn
    linarith
  have h2 : (2 : ℝ) ^ (1 - (C.α : ℝ)) ≤ 2 := by
    calc (2 : ℝ) ^ (1 - (C.α : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := Real.rpow_one 2
  have h3 : 0 ≤ (2 : ℝ) ^ (1 - (C.α : ℝ)) := by positivity
  have h4 : 0 ≤ (1 + theta n) ^ (C.α : ℝ) := by positivity
  have hx := Real.exp_pos (C.ξ : ℝ)
  calc Real.exp C.ξ * (2 : ℝ) ^ (1 - (C.α : ℝ)) * (1 + theta n) ^ (C.α : ℝ)
      ≤ Real.exp C.ξ * 2 * Real.exp C.ξ := by
        apply mul_le_mul _ h1 h4 (by positivity)
        exact mul_le_mul_of_nonneg_left h2 hx.le
    _ = 2 * Real.exp (2 * C.ξ) := by
        rw [show (2 : ℝ) * C.ξ = C.ξ + C.ξ by ring, Real.exp_add]; ring

/-- (A.56): `4e^{b_σ n + 2ξ} + e^{-10n}2^n ≤ 5e^{b_σ n + 2ξ}`. -/
theorem outer_envelope (n : ℕ) :
    4 * Real.exp (C.bσ * n + 2 * C.ξ) + Real.exp (-10 * n) * 2 ^ n ≤
      5 * Real.exp (C.bσ * n + 2 * C.ξ) := by
  have hb : (0 : ℝ) ≤ C.bσ := by exact_mod_cast C.bσ_nonneg
  have hξ : (0 : ℝ) ≤ C.ξ := by exact_mod_cast C.ξ_pos.le
  have h1 : 1 ≤ Real.exp (C.bσ * n + 2 * C.ξ) := Real.one_le_exp (by positivity)
  have h2 : Real.exp (-10 * n) * 2 ^ n ≤ 1 := by
    have h10 : (2 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
    have : (2 : ℝ) ^ n ≤ Real.exp (10 * n) := by
      rw [show (10 : ℝ) * n = n * 10 by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) h10 n
    calc Real.exp (-10 * n) * 2 ^ n ≤ Real.exp (-10 * n) * Real.exp (10 * n) :=
          mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
      _ = 1 := by
          rw [← Real.exp_add, show -10 * (n : ℝ) + 10 * n = 0 by ring, Real.exp_zero]
  linarith

/-- `1 + e^{ε̄} < 4`. -/
theorem final_privacy_const : 1 + Real.exp C.εbar < 4 := by
  have h1 : Real.exp C.εbar ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr (by exact_mod_cast C.εbar_le_one)
  have h2 := Real.exp_one_lt_d9
  norm_num at h2
  linarith

/-- `e^{2ε̄} − 1 ≥ 2ε̄`. -/
theorem exp_two_εbar : 2 * (C.εbar : ℝ) ≤ Real.exp (2 * C.εbar) - 1 := by
  linarith [Real.add_one_le_exp (2 * (C.εbar : ℝ))]

/-- `q₀ε̄ ≥ 1`. -/
theorem q0_εbar_ge_one : 1 ≤ (C.q0 : ℚ) * C.εbar := by linarith [C.q0_ge]

/-- Every consequence above, packaged with the choices. -/
def toPublic : KSPublicParams d γ ε K L η RIPConst where
  toKSParamChoices := C
  Γ_ge_two := C.Γ_ge_two
  Δ_pos := C.Δ_pos
  b_pos := C.b_pos
  b_le := C.b_le
  b_eq_rho := C.b_eq_rho
  r_le_sqrt_b := C.r_le_sqrt_b
  sqrt_b_le_r := C.sqrt_b_le_r
  r_le := C.r_le
  ν_pos := C.ν_pos
  ν_le_b := C.ν_le_b
  ν_lt_quarter := C.ν_lt_quarter
  one_sub_ν_ge := C.one_sub_ν_ge
  power_ratio := C.power_ratio
  h_pos := C.h_pos
  two_h_eq := C.two_h_eq
  a_pos := C.a_pos
  latent_value_gap := C.latent_value_gap
  one_le_w := C.one_le_w
  β_pos := C.β_pos
  β_mul_h := C.β_mul_h
  le_sketchDim' := le_sketchDim C.CT
  sketchDim_le' := sketchDim_le C.CT
  latent_tail := C.latent_tail
  α_pos := C.α_pos
  α_le_half := C.α_le_half
  εi_le := C.εi_le
  comparison_budget := C.comparison_budget
  budget_le_εa := C.budget_le_εa
  εa_pos := C.εa_pos
  εa_le_εp := C.εa_le_εp
  εp_add_s := C.εp_add_s
  two_εbar_le := C.two_εbar_le
  ξ_pos := C.ξ_pos
  ξ_le := C.ξ_le
  s_pos := C.s_pos
  four_le_R := C.four_le_R
  norm_threshold := C.norm_threshold
  radius_ge := C.radius_ge
  reference_markov := C.reference_markov
  bσ_nonneg := C.bσ_nonneg
  extension_rate := C.extension_rate
  extension_exponent_pos := C.extension_exponent_pos
  tb_pos := C.tb_pos
  M_pos := C.M_pos
  aStar_pos := C.aStar_pos
  aStar_eq_sq := C.aStar_eq_sq
  aStar_ge := C.aStar_ge
  tb_le_sqrt_b := C.tb_le_sqrt_b
  sqrt_b_le_two_tb := C.sqrt_b_le_two_tb
  rounding_margin := C.rounding_margin
  rip_sqrt_lt_two := C.rip_sqrt_lt_two
  ball_in_cube := C.ball_in_cube
  weyl_perturbation := C.weyl_perturbation
  eigengap_margin := C.eigengap_margin
  eigvec_angle := C.eigvec_angle
  eigvec_distance := C.eigvec_distance
  signal_margin := C.signal_margin
  localization_spectral := C.localization_spectral
  localization_residual := C.localization_residual
  center_margin := C.center_margin
  anchor_margin := C.anchor_margin
  anchor_orientation := C.anchor_orientation
  chart_ratio := C.chart_ratio
  cutoff_loc := C.cutoff_loc
  cutoff_Asigma := C.cutoff_Asigma
  repair_threshold := C.repair_threshold
  depth_margin := C.depth_margin
  edge_prob_le_one := C.edge_prob_le_one
  spectral_cap_margin := C.spectral_cap_margin
  phase_tail := C.phase_tail
  utility_envelope := C.utility_envelope
  outer_envelope := C.outer_envelope
  final_privacy_const := C.final_privacy_const
  exp_two_εbar := C.exp_two_εbar
  q0_εbar_ge_one := C.q0_εbar_ge_one

/-- The same choices with a larger cutoff `N ≥ n₀`. -/
def withCutoff (N : ℕ) (hN : C.n0 ≤ N) : KSParamChoices d γ ε K L η RIPConst :=
  { C with
    n0 := N
    four_le_n0 := le_trans C.four_le_n0 hN
    depth_le_n0 := le_trans C.depth_le_n0 (by exact_mod_cast hN)
    edge_le_n0 := le_trans C.edge_le_n0 (by exact_mod_cast hN)
    cutoff_size := fun n hn => C.cutoff_size n (le_trans hN hn)
    cutoff_tail := fun n hn => C.cutoff_tail n (le_trans hN hn)
    cutoff_repair := fun n hn => C.cutoff_repair n (le_trans hN hn) }

end KSParamChoices

/-! ## Existence of the paper's choices -/

/-- The paper's choices exist: `ε̄ = 1/N_ε` with `N_ε = ⌈2/ε⌉ + 1`, the dyadic `r` of
`exists_dyadic_radius`, `C_T` from the RIP hypothesis, `σ = 2^j` with `j` least such that (A.20)
holds for the least radius `R`, `q₀ = 2N_ε = 2/ε̄`, and
`n₀ = 4 + ⌈4Δ/h⌉ + ⌈(1+γ)d⌉ + ⌈2βΔ + 1/ξ⌉ + q₀`. -/
theorem exists_paramChoices (d γ : ℝ) {ε : ℝ} (hε : 0 < ε) {K L η : ℚ} (hK : 0 < K)
    (hL : 0 < L) (hη : 0 < η) (hηK : η ≤ K) {RIPConst : ℚ → ℕ → Prop}
    (hrip : ∀ δ : ℚ, 0 < δ → δ < 1 → ∃ C : ℕ, 1 ≤ C ∧ RIPConst δ C) :
    Nonempty (KSParamChoices d γ ε K L η RIPConst) := by
  classical
  -- `ε̄ = 1/N_ε`
  set Nε : ℕ := ⌈2 / ε⌉₊ + 1 with hNε
  have hNε1 : 1 ≤ Nε := by omega
  have hNεε : 2 / ε ≤ (Nε : ℝ) := by
    have := Nat.le_ceil (2 / ε)
    rw [hNε]; push_cast; linarith
  have hNεq : (1 : ℚ) ≤ Nε := by exact_mod_cast hNε1
  have hNεpos : (0 : ℚ) < Nε := Nat.cast_pos.mpr hNε1
  set εb : ℚ := 1 / (Nε : ℚ) with hεb
  have hεb0 : 0 < εb := by rw [hεb]; exact div_pos one_pos hNεpos
  have hεb1 : εb ≤ 1 := by rw [hεb, div_le_one (by linarith)]; exact hNεq
  have hεbε : (εb : ℝ) ≤ ε / 2 := by
    rw [hεb]; push_cast
    have hN0 : (0 : ℝ) < Nε := by exact_mod_cast hNε1
    rw [div_le_div_iff₀ hN0 (by norm_num)]
    have := (div_le_iff₀ hε).mp hNεε
    linarith
  -- (A.16)
  set Γ : ℚ := 2 + 4 * K / η with hΓ
  set Δ : ℚ := Γ * L with hΔ
  set b : ℚ := η / (16 * K) with hb
  have hΓ2 : 2 ≤ Γ := by
    have := div_nonneg (by linarith : (0 : ℚ) ≤ 4 * K) hη.le
    rw [hΓ]; linarith
  have hΔ0 : 0 < Δ := by rw [hΔ]; exact mul_pos (by linarith) hL
  have hb0 : 0 < b := by rw [hb]; exact div_pos hη (by linarith)
  have hb1 : b < 1 := by rw [hb, div_lt_one (by linarith)]; linarith
  obtain ⟨j, hj1, hj2⟩ := exists_dyadic_radius hb0 hb1
  set r : ℚ := 1 / (1000 * 2 ^ j) with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r < 1 := by
    have : (1 : ℚ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    rw [hr, div_lt_one (by positivity)]; linarith
  set ν : ℚ := r ^ 2 / 10 ^ 6 with hν
  set h : ℚ := η * ν / 16 with hh
  have hν0 : 0 < ν := by rw [hν]; positivity
  have hh0 : 0 < h := by rw [hh]; exact div_pos (mul_pos hη hν0) (by norm_num)
  -- (A.17)
  obtain ⟨CT, hCT1, hCTrip⟩ := hrip r hr0 hr1
  -- (A.18), (A.19)
  set a : ℚ := h / (100 * (1 + r)) with ha
  set w : ℚ := 1 + 1000 * h / r ^ 2 with hw
  set β : ℚ := 200 * (4 * (CT : ℚ) + 10) / h with hβ
  set α : ℚ := min (1 / 2) (εb / (32 * β * Δ)) with hα
  set ξ : ℚ := εb / 64 with hξ
  set s : ℚ := εb / 2 with hs
  have ha0 : 0 < a := by rw [ha]; exact div_pos hh0 (by linarith)
  have hβ0 : 0 < β := by rw [hβ]; exact div_pos (by positivity) hh0
  have hα0 : 0 < α := by
    rw [hα]
    exact lt_min (by norm_num) (div_pos hεb0 (mul_pos (mul_pos (by norm_num) hβ0) hΔ0))
  have hα1 : α ≤ 1 / 2 := by rw [hα]; exact min_le_left _ _
  have hs0 : 0 < s := by rw [hs]; linarith
  have hξ0 : 0 < ξ := by rw [hξ]; linarith
  have hξ1 : ξ ≤ 1 / 64 := by rw [hξ]; linarith
  -- (A.20): doubling search from `σ = 1`
  have hex := exists_scaleOK hα0 hα1 hβ0 ha0 hr0 hs0 hh0 hΔ0
  set σ : ℕ := 2 ^ Nat.find hex with hσ
  have hσok : ScaleOK α β a r s h Δ σ := Nat.find_spec hex
  unfold ScaleOK at hσok
  obtain ⟨hsc1, hsc2, hsc3⟩ := hσok
  set R : ℕ := leastRadius α σ with hR
  -- (A.21), (A.60)
  set q0 : ℕ := 2 * Nε with hq0
  have hq0e : (q0 : ℚ) * εb = 2 := by
    rw [hq0, hεb]; push_cast
    rw [mul_one_div, mul_div_assoc, div_self hNεpos.ne', mul_one]
  have hq0ε : 2 ≤ (q0 : ℚ) * εb := hq0e.ge
  -- the cutoff
  set n0 : ℕ := 4 + ⌈4 * Δ / h⌉₊ + ⌈(1 + γ) * d⌉₊ + ⌈2 * β * Δ + 1 / ξ⌉₊ + q0 with hn0
  have hn4 : 4 ≤ n0 := by omega
  have hdepth : 4 * Δ / h ≤ (n0 : ℚ) := by
    have h1 := Nat.le_ceil (4 * Δ / h)
    have h2 : ⌈4 * Δ / h⌉₊ ≤ n0 := by omega
    have h3 : (⌈4 * Δ / h⌉₊ : ℚ) ≤ n0 := by exact_mod_cast h2
    linarith
  have hedge : (1 + γ) * d ≤ (n0 : ℝ) := by
    have h1 := Nat.le_ceil ((1 + γ) * d)
    have h2 : ⌈(1 + γ) * d⌉₊ ≤ n0 := by omega
    have h3 : (⌈(1 + γ) * d⌉₊ : ℝ) ≤ n0 := by exact_mod_cast h2
    linarith
  have hbig : ∀ n : ℕ, n0 ≤ n → 2 * (β : ℝ) * Δ + 1 / (ξ : ℝ) ≤ n := by
    intro n hn
    have h1 := Nat.le_ceil (2 * β * Δ + 1 / ξ)
    have h2 : ⌈2 * β * Δ + 1 / ξ⌉₊ ≤ n := by omega
    have h4 : (2 * β * Δ + 1 / ξ : ℚ) ≤ n := le_trans h1 (by exact_mod_cast h2)
    have h3 : 2 * (β : ℝ) * Δ + 1 / (ξ : ℝ) ≤ n := by exact_mod_cast h4
    exact h3
  have hq0n : ∀ n : ℕ, n0 ≤ n → q0 ≤ n := fun n hn => by omega
  have hBnn : (0 : ℝ) ≤ 2 * (β : ℝ) * Δ := by
    have : (0 : ℝ) < β := by exact_mod_cast hβ0
    have : (0 : ℝ) < Δ := by exact_mod_cast hΔ0
    positivity
  have hξr : (0 : ℝ) < ξ := by exact_mod_cast hξ0
  have hξr1 : (ξ : ℝ) ≤ 1 / 64 := by
    have h' := ratCast_le hξ1
    push_cast at h'
    exact h'
  have hαr1 : (α : ℝ) ≤ 1 / 2 := by
    have h' := ratCast_le hα1
    push_cast at h'
    exact h'
  exact ⟨{
    K_pos := hK
    L_pos := hL
    η_pos := hη
    η_le_K := hηK
    εbar := εb
    εbar_pos := hεb0
    εbar_le_one := hεb1
    εbar_le_half := hεbε
    Γ := Γ
    Γ_eq := rfl
    Δ := Δ
    Δ_eq := rfl
    b := b
    b_eq := rfl
    r := r
    r_pos := hr0
    r_sq_ge := hj1
    r_sq_le := hj2
    δT := r
    δT_eq := rfl
    ν := ν
    ν_eq := rfl
    h := h
    h_eq := rfl
    CT := CT
    one_le_CT := hCT1
    CT_rip := hCTrip
    a := a
    a_eq := rfl
    w := w
    w_eq := rfl
    β := β
    β_eq := rfl
    α := α
    α_eq := rfl
    ξ := ξ
    ξ_eq := rfl
    εa := εb / 4
    εa_eq := rfl
    εp := εb / 2
    εp_eq := rfl
    s := s
    s_eq := rfl
    σ := σ
    one_le_σ := Nat.one_le_two_pow
    R := R
    R_sq := leastRadius_spec α σ
    R_least := fun _ h' => lt_of_lt_leastRadius h'
    bσ := α * R / (σ : ℚ) ^ 2
    bσ_eq := rfl
    scale_one := hsc1
    scale_two := hsc2
    scale_three := hsc3
    tb := 1000 * r
    tb_eq := rfl
    M := 16 * (R : ℚ) ^ 2 / (1000 * r)
    M_eq := rfl
    aStar := 1000 * r / (32 * (16 * (R : ℚ) ^ 2 / (1000 * r)))
    aStar_eq := rfl
    q0 := q0
    q0_ge := hq0ε
    n0 := n0
    four_le_n0 := hn4
    depth_le_n0 := hdepth
    edge_le_n0 := hedge
    cutoff_size := fun n hn =>
      (cutoff_conditions hBnn hξr hξr1 hαr1 n (hbig n hn)).1
    cutoff_tail := fun n hn =>
      (cutoff_conditions hBnn hξr hξr1 hαr1 n (hbig n hn)).2
    cutoff_repair := fun n hn => by
      have h4 : 4 ≤ n := le_trans hn4 hn
      have hle := repair_of_large h4 (hq0n n hn)
      have hle' : (4 * q0 : ℝ) ≤ (2 : ℝ) ^ (29 * n) := by exact_mod_cast hle
      rw [div_le_iff₀ (by positivity)]
      linarith }⟩

/-- WP-C: for all admissible inputs the public parameters of Algorithm A.37 exist. -/
theorem exists_publicParams (d γ : ℝ) {ε : ℝ} (hε : 0 < ε) {K L η : ℚ} (hK : 0 < K)
    (hL : 0 < L) (hη : 0 < η) (hηK : η ≤ K) {RIPConst : ℚ → ℕ → Prop}
    (hrip : ∀ δ : ℚ, 0 < δ → δ < 1 → ∃ C : ℕ, 1 ≤ C ∧ RIPConst δ C) :
    Nonempty (KSPublicParams d γ ε K L η RIPConst) :=
  (exists_paramChoices d γ hε hK hL hη hηK hrip).map KSParamChoices.toPublic

namespace KSPublicParams

variable {d γ ε : ℝ} {K L η : ℚ} {RIPConst : ℚ → ℕ → Prop}

/-- The same public parameters with a larger cutoff `N ≥ n₀`. -/
def withCutoff (P : KSPublicParams d γ ε K L η RIPConst) (N : ℕ) (hN : P.n0 ≤ N) :
    KSPublicParams d γ ε K L η RIPConst :=
  (P.toKSParamChoices.withCutoff N hN).toPublic

/-- Enlarging the cutoff changes only `n₀`. -/
theorem withCutoff_toKSParamChoices (P : KSPublicParams d γ ε K L η RIPConst) (N : ℕ)
    (hN : P.n0 ≤ N) :
    (P.withCutoff N hN).toKSParamChoices = { P.toKSParamChoices with
      n0 := N
      four_le_n0 := le_trans P.four_le_n0 hN
      depth_le_n0 := le_trans P.depth_le_n0 (by exact_mod_cast hN)
      edge_le_n0 := le_trans P.edge_le_n0 (by exact_mod_cast hN)
      cutoff_size := fun n hn => P.cutoff_size n (le_trans hN hn)
      cutoff_tail := fun n hn => P.cutoff_tail n (le_trans hN hn)
      cutoff_repair := fun n hn => P.cutoff_repair n (le_trans hN hn) } :=
  rfl

/-- The enlarged cutoff is `N`. -/
@[simp] theorem withCutoff_n0 (P : KSPublicParams d γ ε K L η RIPConst) (N : ℕ)
    (hN : P.n0 ≤ N) : (P.withCutoff N hN).n0 = N := rfl

/-- Any eventually-true condition on `n` (for instance the probability bound of Lemma A.25, or
the final bound after (A.62)) can be added to the cutoff conditions by enlarging `n₀`. -/
theorem exists_withCutoff_eventually (P : KSPublicParams d γ ε K L η RIPConst)
    {Q : ℕ → Prop} (hQ : ∃ N, ∀ n, N ≤ n → Q n) :
    ∃ (N : ℕ) (hN : P.n0 ≤ N), ∀ n, (P.withCutoff N hN).n0 ≤ n → Q n := by
  obtain ⟨N, hN⟩ := hQ
  exact ⟨max P.n0 N, le_max_left _ _, fun n hn => hN n (le_trans (le_max_right _ _) hn)⟩

end KSPublicParams

/-- The public parameters exist with an arbitrarily large cutoff. -/
theorem exists_publicParams_ge (d γ : ℝ) {ε : ℝ} (hε : 0 < ε) {K L η : ℚ} (hK : 0 < K)
    (hL : 0 < L) (hη : 0 < η) (hηK : η ≤ K) {RIPConst : ℚ → ℕ → Prop}
    (hrip : ∀ δ : ℚ, 0 < δ → δ < 1 → ∃ C : ℕ, 1 ≤ C ∧ RIPConst δ C) (N : ℕ) :
    ∃ P : KSPublicParams d γ ε K L η RIPConst, N ≤ P.n0 := by
  obtain ⟨P⟩ := exists_publicParams d γ hε hK hL hη hηK hrip
  exact ⟨P.withCutoff (max P.n0 N) (le_max_left _ _), le_max_right _ _⟩

end PurePrivacy1694.KSParams
