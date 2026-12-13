import SparseMean.RoundingCert
import SparseMean.Profile
import SparseMean.Arith
import SparseMean.Robust.Bound
import SparseMean.SoS.Derivation
import Mathlib.Analysis.Complex.ExponentialBounds
import SumOfSquares.Soundness

/-!
# Resilience survives rounding (a lemma PROPOSED for the paper's appendix)

**Not in the submitted paper.** This file proves a lemma proposed for the appendix; it is not
used by `theorem10_1`.

Lemma (resilience survives rounding). Let `1 ≤ k ≤ d`, `η ∈ (0, 1/8]` (the proposal also assumes
`C_res ≥ 0`; the proof does not need it). If
`X⋆₁, …, X⋆ₙ` are `(η/4)`-resilient around `μ⋆` with constant `C_res`, and `‖X̃ᵢ - X⋆ᵢ‖_∞ ≤ τ` for
all `i`, with `0 ≤ τ ≤ ψ(η)/(20k)`, then `X̃₁, …, X̃ₙ` are `η`-resilient around `μ⋆` with
constant `2 C_res + 1` (`resilient_of_rounding`).
-/

open MvPolynomial SoS
open scoped BigOperators

noncomputable section

namespace SparseMean

variable {n d : ℕ}

/-! ### Numerical facts for `η ≤ 1/8` -/

theorem log_four_le (η : ℝ) (hη : 0 < η) (hη8 : η ≤ 1 / 8) :
    Real.log 4 ≤ 2 / 3 * Real.log (1 / η) := by
  have h8 : Real.log 8 ≤ Real.log (1 / η) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hη]; linarith)
  have e4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have e8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  linarith

theorem log_inv_quarter (η : ℝ) (hη : 0 < η) :
    Real.log (1 / (η / 4)) = Real.log 4 + Real.log (1 / η) := by
  rw [show 1 / (η / 4) = 4 * (1 / η) by field_simp, Real.log_mul (by norm_num) (by positivity)]

/-- `(η/4) log(4/η) ≤ (5/12) η log(1/η)`. -/
theorem xlog_quarter {η : ℝ} (hη : 0 < η) (hη8 : η ≤ 1 / 8) :
    η / 4 * Real.log (1 / (η / 4)) ≤ 5 / 12 * (η * Real.log (1 / η)) := by
  rw [log_inv_quarter η hη]
  have := log_four_le η hη hη8
  nlinarith

/-- `ψ(η/4)² ≤ (5/48) ψ(η)²`, hence `ψ(η/4) ≤ ψ(η)/3`. -/
theorem psi_quarter_le {η : ℝ} (hη : 0 < η) (hη8 : η ≤ 1 / 8) : psi (η / 4) ≤ psi η / 3 := by
  have hL := one_le_log_inv hη hη8
  have hsq : psi (η / 4) ^ 2 ≤ (psi η / 3) ^ 2 := by
    rw [psi_sq (x := η / 4) (by positivity) (by linarith),
      show (psi η / 3) ^ 2 = psi η ^ 2 / 9 by ring, psi_sq hη (by linarith),
      log_inv_quarter η hη]
    have := log_four_le η hη hη8
    nlinarith [sq_nonneg η]
  exact (pow_le_pow_iff_left₀ (psi_nonneg (by positivity))
    (div_nonneg (psi_nonneg hη.le) (by norm_num)) two_ne_zero).1 hsq

/-- `ψ(η) ≤ η log(1/η)`. -/
theorem psi_le_xlog {η : ℝ} (hη : 0 < η) (hη8 : η ≤ 1 / 8) : psi η ≤ η * Real.log (1 / η) := by
  have hL := one_le_log_inv hη hη8
  unfold psi
  refine mul_le_mul_of_nonneg_left ?_ hη.le
  rw [Real.sqrt_le_left (by linarith)]; nlinarith

/-- `η log(1/η) ≤ 0.26` for `η ≤ 1/8`. -/
theorem xlog_le_small {η : ℝ} (hη : 0 < η) (hη8 : η ≤ 1 / 8) : η * Real.log (1 / η) ≤ 0.26 := by
  have h := xlog_mono hη hη8 le_rfl
  have e8 : Real.log (1 / (1 / 8 : ℝ)) = 3 * Real.log 2 := by
    rw [show 1 / (1 / 8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  rw [e8] at h
  have := Real.log_two_lt_d9
  linarith

/-! ### Quadratic forms -/

theorem quad_covR (y : Fin n → Vec d) (u : Vec d) :
    ∑ a, ∑ b, covR y a b * (u a * u b) =
      (1 / n : ℝ) * ∑ i, (∑ a, (y i a - meanR y a) * u a) ^ 2 := by
  set g : Fin n → Fin d → ℝ := fun i a => (y i a - meanR y a) * u a
  have L : ∑ a, ∑ b, covR y a b * (u a * u b) = ∑ a, ∑ b, ∑ i, (1 / n : ℝ) * (g i a * g i b) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [covR, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by simp only [g]; ring
  have R : (1 / n : ℝ) * ∑ i, (∑ a, g i a) ^ 2 = ∑ a, ∑ b, ∑ i, (1 / n : ℝ) * (g i a * g i b) := by
    have h : ∀ i, (1 / n : ℝ) * (∑ a, g i a) ^ 2 = ∑ a, ∑ b, (1 / n : ℝ) * (g i a * g i b) :=
      fun i => by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => h i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
  rw [L, ← R]

/-- `(1/n) ∑ᵢ ⟨yᵢ - μ, u⟩² = uᵀ Σ_y u + ⟨ȳ - μ, u⟩²`. -/
theorem avg_inner_sq (hn : (n : ℝ) ≠ 0) (y : Fin n → Vec d) (μ u : Vec d) :
    (1 / n : ℝ) * ∑ i, inner ℝ (y i - μ) u ^ 2 =
      ∑ a, ∑ b, covR y a b * (u a * u b) + inner ℝ ((1 / n : ℝ) • ∑ i, y i - μ) u ^ 2 := by
  set q := inner ℝ ((1 / n : ℝ) • ∑ i, y i - μ) u
  have hq : q = ∑ a, (meanR y a - μ a) * u a := by
    simp only [q, inner_eq_sum, meanR, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      WithLp.ofLp_sum, Finset.sum_apply]
  have hp : ∀ i, inner ℝ (y i - μ) u = ∑ a, (y i a - meanR y a) * u a + q := fun i => by
    rw [hq, inner_eq_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by simp only [PiLp.sub_apply]; ring
  have hz : ∑ i, ∑ a, (y i a - meanR y a) * u a = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, meanR]
    field_simp; ring
  rw [quad_covR]
  simp only [hp, add_sq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hz,
    mul_zero, zero_mul, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [mul_add]
  congr 1
  field_simp

/-- Soundness of (10.4) at a direction: `uᵀ Σ_y u ≤ 1 + η log(1/η)`. -/
theorem cert_eval {k : ℕ} {η : ℝ} {y : Fin n → Vec d} (h : CertBounded k η y) (u : Vec d)
    (hu : ‖u‖ = 1) (hs : IsSparse k u) :
    ∑ a, ∑ b, covR y a b * (u a * u b) ≤ 1 + η * Real.log (1 / η) := by
  obtain ⟨q, Z, D⟩ := h
  have := Derives.eval_nonneg (y := fPoint u)
    (fun p hp => by
      simp only [akSystem, Set.mem_singleton_iff] at hp
      subst hp; exact eval_gPoly_fPoint_nonneg hs)
    (fun h hh => by obtain ⟨l, rfl⟩ := hh; exact eval_axPoly_fPoint hu l) D
  simp only [certPoly, vX, map_sub, map_sum, map_mul, eval_C, eval_X, fPoint, Sum.elim_inl] at this
  linarith

/-! ### The lemma -/

/-- **Resilience survives rounding** (PROPOSED for the paper's appendix; not in the paper). -/
theorem resilient_of_rounding {k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d) {η Cres τ : ℝ} (hη : 0 < η)
    (hη8 : η ≤ 1 / 8) {μs : Vec d} {Xs Xt : Fin n → Vec d}
    (hres : Resilient k (η / 4) Cres μs Xs) (hτ0 : 0 ≤ τ) (hτ : τ ≤ psi η / (20 * k))
    (hclose : ∀ i a, |Xt i a - Xs i a| ≤ τ) :
    Resilient k η (2 * Cres + 1) μs Xt := by
  classical
  obtain ⟨hr1, hr2, hr3, hr4⟩ := hres
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsk : 1 ≤ Real.sqrt k := Real.one_le_sqrt.2 hk'
  set ηl := η * Real.log (1 / η)
  set ηl' := η / 4 * Real.log (1 / (η / 4))
  have hηl0 : 0 ≤ ηl := mul_nonneg hη.le (log_inv_nonneg hη (by linarith))
  have hηl' : ηl' ≤ 5 / 12 * ηl := xlog_quarter hη hη8
  have hψl : psi η ≤ ηl := psi_le_xlog hη hη8
  have hsmall : ηl ≤ 0.26 := xlog_le_small hη hη8
  have hψ0 : 0 ≤ psi η := psi_nonneg hη.le
  have hτψ : Real.sqrt k * τ ≤ psi η / 20 := by
    have : Real.sqrt k * τ ≤ Real.sqrt k * (psi η / (20 * k)) := mul_le_mul_of_nonneg_left hτ
      (Real.sqrt_nonneg _)
    have e : Real.sqrt k * (psi η / (20 * k)) = psi η / 20 * (Real.sqrt k / k) := by ring
    have h1 : Real.sqrt k / k ≤ 1 := by
      rw [div_le_one (by linarith)]; exact sqrt_le_self_of_one_le hk'
    rw [e] at this
    exact this.trans (mul_le_of_le_one_right (by positivity) h1)
  have hτsmall : τ ≤ psi η / 20 := le_trans (le_mul_of_one_le_left hτ0 hsk) hτψ
  set Δ : Fin n → Vec d := fun i => Xt i - Xs i
  have hΔ : ∀ i a, |Δ i a| ≤ τ := fun i a => by simpa [Δ] using hclose i a
  -- `n > 0`, from condition 2
  have hd1 : 0 < d := by omega
  set e0 : Vec d := EuclideanSpace.single ⟨0, hd1⟩ 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have he0s : IsSparse k e0 := by
    refine isSparse_of_supp_subset (S := {⟨0, hd1⟩}) ?_ (by simpa using hk)
    exact supp_subset_iff.2 fun i hi => by simp at hi; simp [e0, hi]
  have hn : (n : ℝ) ≠ 0 := by
    intro h0
    have := hr2 e0 he0 he0s
    rw [h0, div_zero, zero_mul] at this
    linarith
  have hn0 : (0 : ℝ) < n := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hn)
  -- inner products with sparse unit vectors
  have hinner : ∀ u : Vec d, ‖u‖ = 1 → IsSparse k u → ∀ i, |inner ℝ (Δ i) u| ≤ Real.sqrt k * τ :=
    fun u hu hs i => by
    rw [inner_eq_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a, |Δ i a * u a| ≤ ∑ a, τ * |u a| := Finset.sum_le_sum fun a _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hΔ i a) (abs_nonneg _)
      _ = τ * l1Norm u := by rw [l1Norm, Finset.mul_sum]
      _ ≤ τ * (Real.sqrt k * ‖u‖) := mul_le_mul_of_nonneg_left (l1Norm_le_sqrt_mul_norm hs) hτ0
      _ = Real.sqrt k * τ := by rw [hu]; ring
  have hsplit : ∀ u i, inner ℝ (Xt i - μs) u = inner ℝ (Xs i - μs) u + inner ℝ (Δ i) u :=
    fun u i => by rw [← inner_add_left]; congr 1; simp [Δ]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- condition 1
    have e : (1 / n : ℝ) • ∑ i, Xt i - μs =
        ((1 / n : ℝ) • ∑ i, Xs i - μs) + (1 / n : ℝ) • ∑ i, Δ i := by
      simp only [Δ, Finset.sum_sub_distrib, smul_sub]; abel
    rw [e]
    refine (sparseNorm_add_le k _ _).trans ?_
    have h2 : sparseNorm k ((1 / n : ℝ) • ∑ i, Δ i) ≤ Real.sqrt k * τ := by
      refine ciSup_le fun S => ?_
      refine (norm_restrictTo_le_of_abs_le S.1 _ hτ0 fun a _ => ?_).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast S.2)) hτ0)
      simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / n)]
      calc 1 / (n : ℝ) * |∑ i, Δ i a| ≤ 1 / n * ∑ _i : Fin n, τ :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ => hΔ i a)) (by positivity)
        _ = τ := by simp; field_simp
    have h1 := psi_quarter_le hη hη8
    linarith
  · -- condition 2
    intro u hu hs
    set a : Fin n → ℝ := fun i => inner ℝ (Xs i - μs) u
    set A := (1 / n : ℝ) * ∑ i, a i ^ 2
    have hA_low : 1 - ηl' ≤ A := hr2 u hu hs
    have hA_up : A ≤ 1.12 := by
      have h1 := avg_inner_sq hn Xs μs u
      have h2 : _ ≤ 1 + ηl' := cert_eval hr4 u hu hs
      have h3 := abs_inner_le_sparseNorm ((1 / n : ℝ) • ∑ i, Xs i - μs) u hu hs
      have h4 : inner ℝ ((1 / n : ℝ) • ∑ i, Xs i - μs) u ^ 2 ≤ psi (η / 4) ^ 2 := by
        have := h3.trans hr1
        nlinarith [abs_nonneg (inner ℝ ((1 / n : ℝ) • ∑ i, Xs i - μs) u), sq_abs
          (inner ℝ ((1 / n : ℝ) • ∑ i, Xs i - μs) u)]
      have h5 : psi (η / 4) ^ 2 ≤ 0.01 := by
        have := psi_quarter_le hη hη8
        have : psi (η / 4) ≤ 0.1 := by linarith
        nlinarith [psi_nonneg (show 0 ≤ η / 4 by positivity)]
      simp only [A, a]
      linarith
    have habs : (1 / n : ℝ) * ∑ i, |a i| ≤ 1.06 := by
      have hcs : (∑ i, |a i|) ^ 2 ≤ n * ∑ i, a i ^ 2 := by
        have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |a i|)
        simpa [sq_abs] using this
      have h1 : ∑ i, a i ^ 2 = n * A := by simp only [A]; field_simp
      have h0 : 0 ≤ ∑ i, |a i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h2 : (∑ i, |a i|) ^ 2 ≤ (1.06 * n) ^ 2 := by
        rw [h1] at hcs
        have : (n : ℝ) * (n * A) ≤ n * (n * 1.12) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA_up hn0.le) hn0.le
        nlinarith
      have h3 : ∑ i, |a i| ≤ 1.06 * n :=
        (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).1 h2
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hn0]; linarith
    have hlow : A - 2 * (Real.sqrt k * τ) * ((1 / n : ℝ) * ∑ i, |a i|) ≤
        (1 / n : ℝ) * ∑ i, inner ℝ (Xt i - μs) u ^ 2 := by
      simp only [hsplit, A]
      rw [← mul_assoc, mul_comm (2 * (Real.sqrt k * τ)) (1 / n : ℝ), mul_assoc, ← mul_sub]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have := hinner u hu hs i
      have := abs_mul_abs_self (inner ℝ (Δ i) u)
      nlinarith [abs_nonneg (a i), abs_nonneg (inner ℝ (Δ i) u), abs_mul (a i) (inner ℝ (Δ i) u),
        neg_abs_le (a i * inner ℝ (Δ i) u), sq_nonneg (inner ℝ (Δ i) u)]
    have : 2 * (Real.sqrt k * τ) * ((1 / n : ℝ) * ∑ i, |a i|) ≤ 2 * (psi η / 20) * 1.06 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hτψ (by norm_num)) habs (by positivity) (by positivity)
    linarith
  · -- condition 3
    intro ρ hρ hρ8 u hu hs B hB
    have hρ0 : 0 < ρ := lt_of_lt_of_le hη hρ
    have h1 := hr3 ρ (by linarith) hρ8 u hu hs B hB
    have hLρ := one_le_log_inv hρ0 hρ8
    have ht : Real.sqrt k * τ ≤ 0.02 := by linarith
    have hterm : ∀ i, inner ℝ (Xt i - μs) u ^ 2 ≤
        2 * inner ℝ (Xs i - μs) u ^ 2 + 2 * (Real.sqrt k * τ) ^ 2 := fun i => by
      rw [hsplit]
      have := hinner u hu hs i
      have : inner ℝ (Δ i) u ^ 2 ≤ (Real.sqrt k * τ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
      nlinarith [sq_nonneg (inner ℝ (Xs i - μs) u - inner ℝ (Δ i) u)]
    calc (1 / n : ℝ) * ∑ i ∈ B, inner ℝ (Xt i - μs) u ^ 2
        ≤ (1 / n : ℝ) * ∑ i ∈ B, (2 * inner ℝ (Xs i - μs) u ^ 2 + 2 * (Real.sqrt k * τ) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) (by positivity)
      _ = 2 * ((1 / n : ℝ) * ∑ i ∈ B, inner ℝ (Xs i - μs) u ^ 2) +
          2 * (Real.sqrt k * τ) ^ 2 * (B.card / n) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          field_simp
      _ ≤ 2 * (Cres * (ρ * Real.log (1 / ρ))) + 2 * (0.02 ^ 2) * ρ := by
          have hBn : (B.card : ℝ) / n ≤ ρ := by rw [div_le_iff₀ hn0]; exact hB
          have : (Real.sqrt k * τ) ^ 2 ≤ 0.02 ^ 2 :=
            pow_le_pow_left₀ (by positivity) ht 2
          have : 2 * (Real.sqrt k * τ) ^ 2 * (B.card / n) ≤ 2 * (0.02 ^ 2) * ρ :=
            mul_le_mul (by linarith) hBn (by positivity) (by positivity)
          linarith
      _ ≤ (2 * Cres + 1) * (ρ * Real.log (1 / ρ)) := by nlinarith
  · -- condition 4
    set F : Fin d → Fin d → ℝ := fun a b => covR Xt a b - covR Xs a b
    set s := 10 * k * τ
    have hcovaa : ∀ a, covR Xs a a ≤ 1.11 := fun a => by
      have : _ ≤ 1 + ηl' := cert_eval hr4 (EuclideanSpace.single a 1) (by simp) (by
        refine isSparse_of_supp_subset (S := {a}) ?_ (by simpa using hk)
        exact supp_subset_iff.2 fun i hi => by simp at hi; simp [hi])
      have e : ∑ b, ∑ c, covR Xs b c * ((EuclideanSpace.single a (1 : ℝ) : Vec d) b *
          (EuclideanSpace.single a (1 : ℝ) : Vec d) c) = covR Xs a a := by
        simp
      rw [e] at this
      linarith
    have hFb : ∀ a b, |F a b| ≤ s / k := by
      intro a b
      set x : Fin n → Fin d → ℝ := fun i c => Xs i c - meanR Xs c
      set δ : Fin n → Fin d → ℝ := fun i c => Δ i c - meanR Δ c
      have hδ : ∀ i c, |δ i c| ≤ 2 * τ := fun i c => by
        have h1 := hΔ i c
        have h2 : |meanR Δ c| ≤ τ := by
          rw [meanR, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / n)]
          calc 1 / (n : ℝ) * |∑ i, Δ i c| ≤ 1 / n * ∑ _i : Fin n, τ :=
                mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun i _ => hΔ i c)) (by positivity)
            _ = τ := by simp; field_simp
        calc |δ i c| ≤ |Δ i c| + |meanR Δ c| := abs_sub _ _
          _ ≤ 2 * τ := by linarith
      have hmeanXt : ∀ c, meanR Xt c = meanR Xs c + meanR Δ c := fun c => by
        simp only [meanR, Δ, PiLp.sub_apply, Finset.sum_sub_distrib]; ring
      have hF : F a b = (1 / n : ℝ) * ∑ i, (x i a * δ i b + δ i a * x i b + δ i a * δ i b) := by
        simp only [F, covR, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [x, δ, hmeanXt, Δ, PiLp.sub_apply]; ring
      have hxabs : ∀ c, (1 / n : ℝ) * ∑ i, |x i c| ≤ 1.06 := fun c => by
        have hcs : (∑ i, |x i c|) ^ 2 ≤ n * ∑ i, x i c ^ 2 := by
          have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |x i c|)
          simpa [sq_abs] using this
        have hvar : (1 / n : ℝ) * ∑ i, x i c ^ 2 ≤ 1.11 := by
          have := hcovaa c
          simp only [covR] at this
          simpa [x, sq] using this
        have h1 : ∑ i, x i c ^ 2 ≤ n * 1.11 := by
          rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hn0] at hvar; linarith
        have h0 : 0 ≤ ∑ i, |x i c| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have h2 : (∑ i, |x i c|) ^ 2 ≤ (1.06 * n) ^ 2 := by
          have : (n : ℝ) * ∑ i, x i c ^ 2 ≤ n * (n * 1.11) := mul_le_mul_of_nonneg_left h1 hn0.le
          nlinarith
        have h3 : ∑ i, |x i c| ≤ 1.06 * n :=
          (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).1 h2
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hn0]; linarith
      rw [hF, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / n)]
      have hτs : τ ≤ 0.02 := by linarith
      calc 1 / (n : ℝ) * |∑ i, (x i a * δ i b + δ i a * x i b + δ i a * δ i b)|
          ≤ 1 / n * ∑ i, (2 * τ * |x i a| + 2 * τ * |x i b| + 4 * τ ^ 2) := by
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ => ?_)) (by positivity)
            have h1 := hδ i a
            have h2 := hδ i b
            refine (abs_add_three _ _ _).trans ?_
            rw [abs_mul, abs_mul, abs_mul]
            have := abs_nonneg (x i a); have := abs_nonneg (x i b)
            have := abs_nonneg (δ i a); have := abs_nonneg (δ i b)
            nlinarith
        _ = 2 * τ * ((1 / n : ℝ) * ∑ i, |x i a|) + 2 * τ * ((1 / n : ℝ) * ∑ i, |x i b|) +
              4 * τ ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
            field_simp
        _ ≤ 2 * τ * 1.06 + 2 * τ * 1.06 + 4 * τ * 0.02 := by
            have := hxabs a; have := hxabs b
            nlinarith
        _ ≤ s / k := by
            simp only [s]; field_simp; nlinarith
    obtain ⟨ZF, DF⟩ := cert_bilinear hk F (by positivity : (0 : ℝ) ≤ s) hFb
    obtain ⟨q0, Z0, D0⟩ := hr4
    have hconst : 0 ≤ ηl - ηl' - s := by
      have : s ≤ psi η / 2 := by
        have : (k : ℝ) * τ ≤ psi η / 20 := by
          have h := hτ
          rw [le_div_iff₀ (by positivity)] at h
          linarith
        simp only [s]; linarith
      linarith
    have Dc := Derives.of_isSumSq (akSystem d k) (q := max q0 1) (k := 4)
      (isSumSq_C hconst) (by rw [totalDegree_C]; omega) le_rfl
    have D := ((D0.mono_width (le_max_left q0 1)).add (DF.mono_width (le_max_right q0 1))).add Dc
    refine ⟨max q0 1, _, D.congr ?_⟩
    have hS : ∀ a b, covR Xt a b = covR Xs a b + F a b := fun a b => by simp [F]
    simp only [certPoly, hS, C_add, add_mul, Finset.sum_add_distrib, C_sub]
    ring

end SparseMean
