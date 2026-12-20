import SparseMean.GaussianCore
import SparseMean.Rounding

/-!
# The certificate (10.4) for rounded records (`RoundCert`)

This file proves the rounding step in `Rounding.lean` for certificates in
square form. The bit algorithm uses these bounds for the record map of
Appendix A.6. The ideal law `theorem10_1` uses unrounded observations.

Records `Xt` within `ζ` (entrywise) of data `Xs` carrying the minimax conclusion `MinimaxCert`
around `μ⋆` keep a certificate of (10.4), at a slightly larger level:

* `minimaxCert_perturb`: `Z' = Z + E`, with `E = K_t - K_s` the change of the second-moment
  matrix, satisfies `|E_ab| ≤ 2√2 ζ + ζ²` and is the matrix of the minimax conclusion for `Xt`
  at every level `s₂ ≥ sHalf η₁ + k (2√2 ζ + ζ²)`;
* `exists_sHalf_eq`, `exists_sHalf_eq_of_nonneg`: every value `s ∈ [0, 1/(2e)]` is `sHalf η'` for
  some `η' ∈ [0, 1/e]` (`η' > 0` when `s > 0`), by the intermediate value theorem;
* `sqCert_raise`: a certificate in square form at a larger constant `1 + η₂ log(1/η₂)`, by one
  more constant square;
* `exists_sqCert_of_close`: the combination.
-/

open MvPolynomial SoS
open scoped BigOperators

noncomputable section

namespace SparseMean

variable {n d : ℕ}

/-! ### Perturbation of the second-moment matrix -/

theorem secMom_symm (μs : Vec d) (Xs : Fin n → Vec d) (a b : Fin d) :
    secMom μs Xs a b = secMom μs Xs b a := by
  simp only [secMom]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The quadratic form at the basis vector `e_a` is the diagonal entry. -/
theorem quad_single (M : Fin d → Fin d → ℝ) (a : Fin d) :
    ∑ a', ∑ b', M a' b' * ((Pi.single a (1 : ℝ) : Fin d → ℝ) a' *
      (Pi.single a (1 : ℝ) : Fin d → ℝ) b') = M a a := by
  classical
  rw [Finset.sum_eq_single a (fun a' _ ha' => by simp [Pi.single_apply, ha']) (by simp)]
  rw [Finset.sum_eq_single a (fun b' _ hb' => by simp [hb']) (by simp)]
  simp

/-- On the minimax conclusion with `0 ≤ s ≤ 1/2`, the diagonal second moments are at most `2`. -/
theorem secMom_diag_le_two {k : ℕ} {η : ℝ} (hk : 1 ≤ k) (hs0 : 0 ≤ sHalf η)
    (hs1 : sHalf η ≤ 1 / 2) {μs : Vec d} {Xs : Fin n → Vec d} (h : MinimaxCert k η μs Xs)
    (a : Fin d) : secMom μs Xs a a ≤ 2 := by
  obtain ⟨Z, -, hZ, hq⟩ := h
  have h1 := hq (Pi.single a (1 : ℝ))
  rw [quad_single, quad_single] at h1
  have hsq : ∑ b, (Pi.single a (1 : ℝ) : Fin d → ℝ) b ^ 2 = 1 := by
    classical
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [hsq] at h1
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hck : sHalf η / k ≤ sHalf η := div_le_self hs0 hk1
  have := (abs_le.1 (hZ a a)).2
  linarith

/-- `(1/n) ∑ᵢ |X⋆ᵢₐ - μ⋆ₐ| ≤ √(K_aa)` (Cauchy–Schwarz). -/
theorem mean_abs_le_sqrt_secMom (hn : 0 < n) (μs : Vec d) (Xs : Fin n → Vec d) (a : Fin d) :
    (1 / n : ℝ) * ∑ i, |Xs i a - μs a| ≤ Real.sqrt (secMom μs Xs a a) := by
  have hA0 : 0 ≤ (1 / n : ℝ) * ∑ i, |Xs i a - μs a| :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => abs_nonneg _)
  refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
    (f := fun i => |Xs i a - μs a|)
  simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at hcs
  have hK : secMom μs Xs a a = (1 / n : ℝ) * ∑ i, (Xs i a - μs a) ^ 2 := by
    simp only [secMom, sq]
  rw [hK, mul_pow]
  calc (1 / n : ℝ) ^ 2 * (∑ i, |Xs i a - μs a|) ^ 2
      ≤ (1 / n : ℝ) ^ 2 * (n * ∑ i, (Xs i a - μs a) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (1 / n : ℝ) * ∑ i, (Xs i a - μs a) ^ 2 := by field_simp

/-- `|(K_t - K_s)_ab| ≤ ζ A_a + ζ A_b + ζ²` with `A_a = (1/n) ∑ᵢ |X⋆ᵢₐ - μ⋆ₐ|`. -/
theorem abs_secMom_sub_le (hn : 0 < n) {ζ : ℝ} (hζ : 0 ≤ ζ) (μs : Vec d)
    {Xs Xt : Fin n → Vec d} (hclose : ∀ i a, |Xt i a - Xs i a| ≤ ζ) (a b : Fin d) :
    |secMom μs Xt a b - secMom μs Xs a b| ≤
      ζ * ((1 / n : ℝ) * ∑ i, |Xs i a - μs a|) + ζ * ((1 / n : ℝ) * ∑ i, |Xs i b - μs b|) +
        ζ ^ 2 := by
  set u : Fin n → Fin d → ℝ := fun i c => Xs i c - μs c
  set δ : Fin n → Fin d → ℝ := fun i c => Xt i c - Xs i c
  have hE : secMom μs Xt a b - secMom μs Xs a b =
      (1 / n : ℝ) * ∑ i, (u i a * δ i b + δ i a * u i b + δ i a * δ i b) := by
    simp only [secMom, ← mul_sub, ← Finset.sum_sub_distrib, u, δ]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hterm : ∀ i, |u i a * δ i b + δ i a * u i b + δ i a * δ i b| ≤
      |u i a| * ζ + ζ * |u i b| + ζ * ζ := fun i => by
    have h1 := abs_add_le (u i a * δ i b + δ i a * u i b) (δ i a * δ i b)
    have h2 := abs_add_le (u i a * δ i b) (δ i a * u i b)
    rw [abs_mul, abs_mul] at h2
    rw [abs_mul] at h1
    have ha := hclose i a
    have hb := hclose i b
    have e1 : |u i a| * |δ i b| ≤ |u i a| * ζ := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    have e2 : |δ i a| * |u i b| ≤ ζ * |u i b| := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
    have e3 : |δ i a| * |δ i b| ≤ ζ * ζ := mul_le_mul ha hb (abs_nonneg _) hζ
    linarith
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [hE, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / n)]
  calc (1 / n : ℝ) * |∑ i, (u i a * δ i b + δ i a * u i b + δ i a * δ i b)|
      ≤ (1 / n : ℝ) * ∑ i, (|u i a| * ζ + ζ * |u i b| + ζ * ζ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hterm i)
    _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, u]
        field_simp

/-- The entrywise bound `e = 2√2 ζ + ζ²` on `K_t - K_s`. -/
theorem abs_secMom_sub_le' {k : ℕ} {η₁ ζ : ℝ} (hn : 0 < n) (hk : 1 ≤ k) (hs0 : 0 ≤ sHalf η₁)
    (hs1 : sHalf η₁ ≤ 1 / 2) (hζ : 0 ≤ ζ) {μs : Vec d} {Xs Xt : Fin n → Vec d}
    (hclose : ∀ i a, |Xt i a - Xs i a| ≤ ζ) (h : MinimaxCert k η₁ μs Xs) (a b : Fin d) :
    |secMom μs Xt a b - secMom μs Xs a b| ≤ 2 * Real.sqrt 2 * ζ + ζ ^ 2 := by
  have hA : ∀ c, (1 / n : ℝ) * ∑ i, |Xs i c - μs c| ≤ Real.sqrt 2 := fun c =>
    (mean_abs_le_sqrt_secMom hn μs Xs c).trans
      (Real.sqrt_le_sqrt (secMom_diag_le_two hk hs0 hs1 h c))
  have h1 := abs_secMom_sub_le hn hζ μs hclose a b
  have ha := mul_le_mul_of_nonneg_left (hA a) hζ
  have hb := mul_le_mul_of_nonneg_left (hA b) hζ
  linarith

/-- **Perturbation of the minimax conclusion.** If `MinimaxCert k η₁ μs Xs` holds with
`0 ≤ sHalf η₁ ≤ 1/2` and `|Xtᵢₐ - Xsᵢₐ| ≤ ζ`, then for every `s₂ ≥ sHalf η₁ + k e`,
`e = 2√2 ζ + ζ²`, the symmetric matrix `Z' = Z + (K_t - K_s)` has `|Z'_ab| ≤ s₂/k` and
`K_t ⪯ (1 + s₂) I + Z'`. -/
theorem minimaxCert_perturb {k : ℕ} {η₁ ζ s₂ : ℝ} (hn : 0 < n) (hk : 1 ≤ k)
    (hs0 : 0 ≤ sHalf η₁) (hs1 : sHalf η₁ ≤ 1 / 2) (hζ : 0 ≤ ζ) {μs : Vec d}
    {Xs Xt : Fin n → Vec d} (hclose : ∀ i a, |Xt i a - Xs i a| ≤ ζ)
    (h : MinimaxCert k η₁ μs Xs)
    (hs₂ : sHalf η₁ + k * (2 * Real.sqrt 2 * ζ + ζ ^ 2) ≤ s₂) :
    ∃ Z' : Fin d → Fin d → ℝ, (∀ a b, Z' a b = Z' b a) ∧ (∀ a b, |Z' a b| ≤ s₂ / k) ∧
      ∀ x : Fin d → ℝ, ∑ a, ∑ b, secMom μs Xt a b * (x a * x b) ≤
        (1 + s₂) * ∑ a, x a ^ 2 + ∑ a, ∑ b, Z' a b * (x a * x b) := by
  have hE := abs_secMom_sub_le' hn hk hs0 hs1 hζ hclose h
  obtain ⟨Z, hZs, hZ, hq⟩ := h
  set e := 2 * Real.sqrt 2 * ζ + ζ ^ 2
  set E : Fin d → Fin d → ℝ := fun a b => secMom μs Xt a b - secMom μs Xs a b
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k : ℝ) ≠ 0 := by linarith
  have he0 : 0 ≤ e := by positivity
  refine ⟨fun a b => Z a b + E a b, fun a b => ?_, fun a b => ?_, fun x => ?_⟩
  · simp only [E, hZs a b, secMom_symm μs Xt a b, secMom_symm μs Xs a b]
  · have h1 : sHalf η₁ / k + e ≤ s₂ / k := by
      rw [show sHalf η₁ / k + e = (sHalf η₁ + k * e) / k by field_simp]
      exact div_le_div_of_nonneg_right hs₂ (by linarith)
    exact (abs_add_le _ _).trans (by linarith [hZ a b, hE a b])
  · have hsplit : ∑ a, ∑ b, secMom μs Xt a b * (x a * x b) =
        ∑ a, ∑ b, secMom μs Xs a b * (x a * x b) + ∑ a, ∑ b, E a b * (x a * x b) := by
      simp only [E, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hZE : ∑ a, ∑ b, (Z a b + E a b) * (x a * x b) =
        ∑ a, ∑ b, Z a b * (x a * x b) + ∑ a, ∑ b, E a b * (x a * x b) := by
      simp only [add_mul, Finset.sum_add_distrib]
    have hx : 0 ≤ ∑ a, x a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
    have hle : (1 + sHalf η₁) * ∑ a, x a ^ 2 ≤ (1 + s₂) * ∑ a, x a ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) hx
    rw [hsplit, hZE]
    linarith [hq x]

/-- The perturbed records carry `MinimaxCert` at any `η'` with `sHalf η' = s₂`. -/
theorem minimaxCert_of_close {k : ℕ} {η₁ η' ζ : ℝ} (hn : 0 < n) (hk : 1 ≤ k)
    (hs0 : 0 ≤ sHalf η₁) (hs1 : sHalf η₁ ≤ 1 / 2) (hζ : 0 ≤ ζ) {μs : Vec d}
    {Xs Xt : Fin n → Vec d} (hclose : ∀ i a, |Xt i a - Xs i a| ≤ ζ)
    (h : MinimaxCert k η₁ μs Xs)
    (hη' : sHalf η₁ + k * (2 * Real.sqrt 2 * ζ + ζ ^ 2) ≤ sHalf η') :
    MinimaxCert k η' μs Xt :=
  minimaxCert_perturb hn hk hs0 hs1 hζ hclose h hη'

/-! ### The level `η'` from the value `sHalf η'` -/

theorem sHalf_eq_negMulLog (x : ℝ) : sHalf x = Real.negMulLog x / 2 := by
  simp only [sHalf, Real.negMulLog, one_div, Real.log_inv]
  ring

theorem continuous_sHalf : Continuous sHalf := by
  have : sHalf = fun x => Real.negMulLog x / 2 := funext sHalf_eq_negMulLog
  rw [this]
  exact Real.continuous_negMulLog.div_const 2

theorem sHalf_zero : sHalf 0 = 0 := by simp [sHalf]

theorem sHalf_inv_exp : sHalf (1 / Real.exp 1) = 1 / (2 * Real.exp 1) := by
  simp only [sHalf, one_div_one_div, Real.log_exp]
  field_simp

/-- **Every `s ∈ [0, 1/(2e)]` is a value of `sHalf` on `[0, 1/e]`** (intermediate value
theorem). -/
theorem exists_sHalf_eq_of_nonneg {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / (2 * Real.exp 1)) :
    ∃ η', 0 ≤ η' ∧ η' ≤ 1 / Real.exp 1 ∧ sHalf η' = s := by
  have hab : (0 : ℝ) ≤ 1 / Real.exp 1 := by positivity
  have hivt := intermediate_value_Icc hab continuous_sHalf.continuousOn
  rw [sHalf_zero, sHalf_inv_exp] at hivt
  obtain ⟨η', ⟨h0, h1⟩, he⟩ := hivt ⟨hs0, hs1⟩
  exact ⟨η', h0, h1, he⟩

/-- **Every `s ∈ (0, 1/(2e)]` is `sHalf η'` for some `η' ∈ (0, 1/e]`.** -/
theorem exists_sHalf_eq {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / (2 * Real.exp 1)) :
    ∃ η', 0 < η' ∧ η' ≤ 1 / Real.exp 1 ∧ sHalf η' = s := by
  obtain ⟨η', h0, h1, he⟩ := exists_sHalf_eq_of_nonneg hs0.le hs1
  refine ⟨η', lt_of_le_of_ne h0 fun h => ?_, h1, he⟩
  rw [← h, sHalf_zero] at he
  linarith

/-! ### Raising the constant of a certificate -/

section Raise

variable {k : ℕ} {η η₂ : ℝ} {S : Fin d → Fin d → ℝ}

theorem certPoly_raise (η η₂ : ℝ) (S : Fin d → Fin d → ℝ) :
    certPoly η₂ S = certPoly η S + C (η₂ * Real.log (1 / η₂) - η * Real.log (1 / η)) := by
  simp only [certPoly]
  rw [show 1 + η₂ * Real.log (1 / η₂) =
    (1 + η * Real.log (1 / η)) + (η₂ * Real.log (1 / η₂) - η * Real.log (1 / η)) by ring, C_add]
  ring

/-- **Raising the constant.** A certificate of `1 + η log(1/η) - vᵀ S v ≥ 0` gives one of
`1 + η₂ log(1/η₂) - vᵀ S v ≥ 0` when `η log(1/η) ≤ η₂ log(1/η₂)`, with one more constant square
`(√D)²`, `D = η₂ log(1/η₂) - η log(1/η)`. -/
def sqCertRaise (c : SqCert d k η S) (h : 1 + η * Real.log (1 / η) ≤ 1 + η₂ * Real.log (1 / η₂)) :
    SqCert d k η₂ S :=
  mkSqCert c.p
    (Sum.elim c.q (fun _ : Unit =>
      C (Real.sqrt (η₂ * Real.log (1 / η₂) - η * Real.log (1 / η)))))
    c.q' c.deg_p
    (by
      rintro (j | u)
      · simp only [Sum.elim_inl]; exact c.deg_q j
      · simp only [Sum.elim_inr, totalDegree_C]; norm_num)
    c.deg_q'
    (by
      have hD : (C (Real.sqrt (η₂ * Real.log (1 / η₂) - η * Real.log (1 / η))) :
          MvPolynomial (FVar d) ℝ) ^ 2 = C (η₂ * Real.log (1 / η₂) - η * Real.log (1 / η)) := by
        rw [← map_pow, Real.sq_sqrt (by linarith)]
      have hsum : ∑ j, Sum.elim c.q (fun _ : Unit =>
          (C (Real.sqrt (η₂ * Real.log (1 / η₂) - η * Real.log (1 / η))) :
            MvPolynomial (FVar d) ℝ)) j ^ 2 =
          ∑ j, c.q j ^ 2 + C (η₂ * Real.log (1 / η₂) - η * Real.log (1 / η)) := by
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, Fintype.univ_unit, Finset.sum_singleton, hD]
      rw [certPoly_raise η η₂ S, c.eq, hsum]
      ring)

theorem sqCertRaise_normSq (c : SqCert d k η S)
    (h : 1 + η * Real.log (1 / η) ≤ 1 + η₂ * Real.log (1 / η₂)) :
    (sqCertRaise c h).normSq ≤
      c.normSq + (η₂ * Real.log (1 / η₂) - η * Real.log (1 / η)) := by
  have hD0 : 0 ≤ η₂ * Real.log (1 / η₂) - η * Real.log (1 / η) := by linarith
  unfold sqCertRaise
  rw [mkSqCert_normSq]
  have hsum : ∑ j, coeffNorm (Sum.elim c.q (fun _ : Unit =>
      (C (Real.sqrt (η₂ * Real.log (1 / η₂) - η * Real.log (1 / η))) :
        MvPolynomial (FVar d) ℝ)) j) ^ 2 =
      ∑ j, coeffNorm (c.q j) ^ 2 + coeffNorm (C (Real.sqrt (η₂ * Real.log (1 / η₂) -
        η * Real.log (1 / η))) : MvPolynomial (FVar d) ℝ) ^ 2 := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Fintype.univ_unit, Finset.sum_singleton]
  rw [hsum]
  have hC : coeffNorm (C (Real.sqrt (η₂ * Real.log (1 / η₂) - η * Real.log (1 / η))) :
      MvPolynomial (FVar d) ℝ) ^ 2 ≤ η₂ * Real.log (1 / η₂) - η * Real.log (1 / η) := by
    refine (coeffNorm_sq_le_of_coeffNorm1 (b := Real.sqrt _)
      (by rw [coeffNorm1_C, abs_of_nonneg (Real.sqrt_nonneg _)])).trans ?_
    rw [Real.sq_sqrt hD0]
  have hnorm : c.normSq = ∑ l, coeffNorm (c.p l) ^ 2 + ∑ j, coeffNorm (c.q j) ^ 2 +
      ∑ j, coeffNorm (c.q' j) ^ 2 := rfl
  rw [hnorm]
  linarith

/-- **Raising the constant**, existential form. -/
theorem exists_sqCert_raise (c : SqCert d k η S)
    (h : 1 + η * Real.log (1 / η) ≤ 1 + η₂ * Real.log (1 / η₂)) :
    ∃ c₂ : SqCert d k η₂ S,
      c₂.normSq ≤ c.normSq + (η₂ * Real.log (1 / η₂) - η * Real.log (1 / η)) :=
  ⟨sqCertRaise c h, sqCertRaise_normSq c h⟩

end Raise

/-! ### The combination -/

theorem one_div_two_exp_le_half : 1 / (2 * Real.exp 1) ≤ 1 / 2 := by
  have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- **The certificate (10.4) for records close to data with the minimax conclusion.** Let
`MinimaxCert k η₁ μs Xs` hold with `sHalf η₁ ≥ 0`, let `|Xtᵢₐ - Xsᵢₐ| ≤ ζ`, `e = 2√2 ζ + ζ²`,
`sHalf η₁ + k e ≤ 1/(2e)`, and let `η₂` satisfy `1 + 2 (sHalf η₁ + k e) ≤ 1 + η₂ log(1/η₂)`.
Then `Xt` has a certificate in square form of (10.4) at `η₂`, with
`normSq ≤ d ‖mean(Xt) - μ⋆‖² + 16 (d+1)³ + η₂ log(1/η₂)`. -/
theorem exists_sqCert_of_close {k : ℕ} {η₁ η₂ ζ : ℝ} (hn : 0 < n) (hk : 1 ≤ k)
    (hs0 : 0 ≤ sHalf η₁) (hζ : 0 ≤ ζ) {μs : Vec d} {Xs Xt : Fin n → Vec d}
    (hclose : ∀ i a, |Xt i a - Xs i a| ≤ ζ) (h : MinimaxCert k η₁ μs Xs)
    (hlev : sHalf η₁ + k * (2 * Real.sqrt 2 * ζ + ζ ^ 2) ≤ 1 / (2 * Real.exp 1))
    (hη₂ : 1 + 2 * (sHalf η₁ + k * (2 * Real.sqrt 2 * ζ + ζ ^ 2)) ≤
      1 + η₂ * Real.log (1 / η₂)) :
    ∃ c : SqCert d k η₂ (covR Xt),
      c.normSq ≤ d * ∑ a, meanDev μs Xt a ^ 2 + 16 * (d + 1) ^ 3 + η₂ * Real.log (1 / η₂) := by
  set s₂ := sHalf η₁ + k * (2 * Real.sqrt 2 * ζ + ζ ^ 2)
  have he0 : 0 ≤ (k : ℝ) * (2 * Real.sqrt 2 * ζ + ζ ^ 2) := by positivity
  have hs₂0 : 0 ≤ s₂ := by linarith
  have hhalf := one_div_two_exp_le_half
  have hs1 : sHalf η₁ ≤ 1 / 2 := by linarith
  obtain ⟨η', -, -, hη'⟩ := exists_sHalf_eq_of_nonneg hs₂0 hlev
  have hM : MinimaxCert k η' μs Xt :=
    minimaxCert_of_close hn hk hs0 hs1 hζ hclose h hη'.ge
  obtain ⟨c, hc⟩ := exists_coreSqCert (by exact_mod_cast hn.ne') hk (by rw [hη']; exact hs₂0)
    (by rw [hη']; linarith) hM
  have hconst : η' * Real.log (1 / η') = 2 * s₂ := by
    rw [← hη', sHalf]; ring
  have hraise : 1 + η' * Real.log (1 / η') ≤ 1 + η₂ * Real.log (1 / η₂) := by
    rw [hconst]; exact hη₂
  obtain ⟨c₂, hc₂⟩ := exists_sqCert_raise c hraise
  refine ⟨c₂, hc₂.trans ?_⟩
  rw [hconst]
  linarith

end SparseMean
