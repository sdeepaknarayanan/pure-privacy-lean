import SparseMean.Arith
import SparseMean.Statement

/-!
# The sample size (proof of Theorem 10.1, "The sample size")

Each condition used in the proof, (10.15)–(10.17) together with the two slack conditions of
Lemma 10.13, is bounded by a constant multiple of one of the three terms
`T₁ = (k² log d + log(1/β))/α²`, `T₂ = √(log(1/α))/(αε) (k log d + log(1/(αβ)))` and
`T₃ = log R/ε (k log d + log(1/β))` of (10.1).
-/

noncomputable section

namespace SparseMean

theorem log_le_two_log {R x : ℝ} (hR : 2 ≤ R) (hx0 : 0 < x) (hx : x ≤ 2 * R) :
    Real.log x ≤ 2 * Real.log R := by
  have h1 : Real.log x ≤ Real.log (2 * R) := Real.log_le_log hx0 hx
  rw [Real.log_mul (by norm_num) (by linarith)] at h1
  have : Real.log 2 ≤ Real.log R := Real.log_le_log (by norm_num) hR
  linarith

theorem log_nine_mul_le {y : ℝ} (hy : 3 ≤ y) : Real.log (9 * y) ≤ 2 * y := by
  rw [Real.log_mul (by norm_num) (by linarith)]
  have h9 : Real.log 9 < 3 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.add_one_le_exp (3 : ℝ)
    have h2 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [h3]
    nlinarith [pow_lt_pow_left₀ h2 (by norm_num) (by norm_num : (3 : ℕ) ≠ 0)]
  have := Real.log_le_sub_one_of_pos (by linarith : 0 < y)
  linarith

theorem log_le_two_logInv {β x : ℝ} (hβ : 0 < β) (hβ1 : β < 1 / 10) (hx : 0 < x) (hx10 : x ≤ 10) :
    Real.log (x / β) ≤ 2 * Real.log (1 / β) := by
  rw [div_eq_mul_one_div, Real.log_mul hx.ne' (by positivity)]
  have : Real.log x ≤ Real.log (1 / β) :=
    Real.log_le_log hx (by rw [le_div_iff₀ hβ]; nlinarith)
  linarith

theorem one_le_logInv_beta {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1 / 10) : 1 ≤ Real.log (1 / β) := by
  have := one_le_log_inv hβ (by linarith)
  exact this

/-- (10.15): the sample size of Lemma 10.8 with failure probability `β/4`. -/
theorem cond_sound {Csnd c α β ψη K2 : ℝ} (hC : 0 ≤ Csnd) (hc : 0 < c) (hα : 0 < α)
    (hβ : 0 < β) (hβ1 : β < 1 / 10) (hK2 : 0 ≤ K2) (hψ : c * α ≤ ψη) :
    Csnd * (K2 + Real.log (1 / (β / 4))) / ψη ^ 2 ≤
      2 * Csnd / c ^ 2 * ((K2 + Real.log (1 / β)) / α ^ 2) := by
  have hl : Real.log (1 / (β / 4)) ≤ 2 * Real.log (1 / β) := by
    rw [show 1 / (β / 4) = 4 / β by field_simp]; exact log_le_two_logInv hβ hβ1 (by norm_num)
      (by norm_num)
  have hlb := one_le_logInv_beta hβ hβ1
  have hψpos : 0 < ψη := lt_of_lt_of_le (by positivity) hψ
  have hsq : (c * α) ^ 2 ≤ ψη ^ 2 := pow_le_pow_left₀ (by positivity) hψ 2
  rw [div_le_iff₀ (by positivity)]
  calc Csnd * (K2 + Real.log (1 / (β / 4))) ≤ Csnd * (2 * (K2 + Real.log (1 / β))) :=
        mul_le_mul_of_nonneg_left (by linarith) hC
    _ = 2 * Csnd / c ^ 2 * ((K2 + Real.log (1 / β)) / α ^ 2) * (c * α) ^ 2 := by
        field_simp
    _ ≤ 2 * Csnd / c ^ 2 * ((K2 + Real.log (1 / β)) / α ^ 2) * ψη ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)

/-- Lemma 10.13, coarse slack: `τ_coarse ≤ 16 (log R + log(1/β))/ε` for failure `β/4`. -/
theorem cond_coarse {R β ε : ℝ} (hR : 2 ≤ R) (hβ : 0 < β) (hβ1 : β < 1 / 10) (hε : 0 < ε) :
    (Real.log ((coarseJ R : ℝ) + 1) + Real.log (1 / (β / 4 / 2))) / (ε / 4 / 2) ≤
      16 * (Real.log R / ε + Real.log (1 / β) / ε) := by
  have hJ : (coarseJ R : ℝ) + 1 ≤ 2 * R := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ R)
    unfold coarseJ; linarith
  have h1 := log_le_two_log hR (by positivity) hJ
  have h2 : Real.log (1 / (β / 4 / 2)) ≤ 2 * Real.log (1 / β) := by
    rw [show 1 / (β / 4 / 2) = 8 / β by field_simp; norm_num]
    exact log_le_two_logInv hβ hβ1 (by norm_num) (by norm_num)
  rw [div_le_iff₀ (by positivity)]
  have : 16 * (Real.log R / ε + Real.log (1 / β) / ε) * (ε / 4 / 2) =
      2 * Real.log R + 2 * Real.log (1 / β) := by field_simp; ring
  rw [this]; linarith

/-- Lemma 10.13, fine slack: `τ_fine ≤ 8 (B₀ + log(1/α) + 2 log(1/β))/ε`, where
`B₀ = log(4 + C₀) + |log(1/(C_rob c))|`. -/
theorem cond_fine {Crob c α η β ε : ℝ} (hC : 0 < Crob) (hc : 0 < c) (hα : 0 < α)
    (hβ : 0 < β) (hβ1 : β < 1 / 10) (hε : 0 < ε) (hδ1 : delta0 Crob η ≤ 1)
    (hδlow : Crob * (c * α) ≤ delta0 Crob η) :
    (Real.log ((fineJ Crob η : ℝ) + 1) + Real.log (1 / (β / 4 / 2))) / (ε / 4 / 2) ≤
      8 * (Real.log (4 + constC0 Crob) + |Real.log (1 / (Crob * c))| + Real.log (1 / α) +
        2 * Real.log (1 / β)) / ε := by
  set δ0 := delta0 Crob η
  have hδ0 : 0 < δ0 := lt_of_lt_of_le (by positivity) hδlow
  have hC0 : 0 ≤ constC0 Crob := mul_nonneg hC.le (psi_nonneg (by norm_num))
  have hJ : (fineJ Crob η : ℝ) + 1 ≤ (4 + constC0 Crob) / δ0 := by
    unfold fineJ
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (1 + constC0 Crob) / δ0)
    push_cast
    have h3 : 3 ≤ 3 / δ0 := by rw [le_div_iff₀ hδ0]; linarith
    have : (4 + constC0 Crob) / δ0 = (1 + constC0 Crob) / δ0 + 3 / δ0 := by ring
    rw [this]; linarith
  have h1 : Real.log ((fineJ Crob η : ℝ) + 1) ≤ Real.log (4 + constC0 Crob) + Real.log (1 / δ0) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by rw [mul_one_div]; exact hJ)
  have h2 : Real.log (1 / δ0) ≤ |Real.log (1 / (Crob * c))| + Real.log (1 / α) := by
    have : Real.log (1 / δ0) ≤ Real.log (1 / (Crob * (c * α))) :=
      Real.log_le_log (by positivity) (one_div_le_one_div_of_le (by positivity) hδlow)
    rw [show 1 / (Crob * (c * α)) = 1 / (Crob * c) * (1 / α) by field_simp,
      Real.log_mul (by positivity) (by positivity)] at this
    linarith [le_abs_self (Real.log (1 / (Crob * c)))]
  have h3 : Real.log (1 / (β / 4 / 2)) ≤ 2 * Real.log (1 / β) := by
    rw [show 1 / (β / 4 / 2) = 8 / β by field_simp; norm_num]
    exact log_le_two_logInv hβ hβ1 (by norm_num) (by norm_num)
  rw [div_le_div_iff₀ (by positivity) hε]
  nlinarith

/-- `log(1/δ₀) ≤ |log(1/(C_rob c))| + log(1/α)` when `δ₀ ≥ C_rob c α`. -/
theorem log_inv_delta_le {Crob c α δ0 : ℝ} (hC : 0 < Crob) (hc : 0 < c) (hα : 0 < α)
    (hδlow : Crob * (c * α) ≤ δ0) :
    Real.log (1 / δ0) ≤ |Real.log (1 / (Crob * c))| + Real.log (1 / α) := by
  have hδ0 : 0 < δ0 := lt_of_lt_of_le (by positivity) hδlow
  have : Real.log (1 / δ0) ≤ Real.log (1 / (Crob * (c * α))) :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le (by positivity) hδlow)
  rw [show 1 / (Crob * (c * α)) = 1 / (Crob * c) * (1 / α) by field_simp,
    Real.log_mul (by positivity) (by positivity)] at this
  linarith [le_abs_self (Real.log (1 / (Crob * c)))]

/-- The first range of Fact 10.17's condition, with Lemma 10.18's bound `(9η'/η)^m`. -/
theorem cond_em1 {m η ε η' ℓ : ℝ} (hm : 0 ≤ m) (hη : 0 < η) (hε : 0 < ε) (hℓ : 0 ≤ ℓ)
    (h3 : 3 * η ≤ η') :
    8 * (m * Real.log (9 * η' / η) + ℓ) / (ε / 4 * η') ≤ (64 * m + 11 * ℓ) / (ε * η) := by
  have hη' : 0 < η' := by linarith
  have hy : 3 ≤ η' / η := by rw [le_div_iff₀ hη]; linarith
  have hlog : m * Real.log (9 * η' / η) ≤ m * (2 * (η' / η)) := by
    rw [show 9 * η' / η = 9 * (η' / η) by ring]
    exact mul_le_mul_of_nonneg_left (log_nine_mul_le hy) hm
  have h1 : 8 * (m * Real.log (9 * η' / η) + ℓ) / (ε / 4 * η') ≤
      8 * (m * (2 * (η' / η)) + ℓ) / (ε / 4 * η') :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h2 : 8 * (m * (2 * (η' / η)) + ℓ) / (ε / 4 * η') =
      64 * m / (ε * η) + 32 * ℓ / (ε * η') := by field_simp; ring
  have h3' : 32 * ℓ / (ε * η') ≤ 32 * ℓ / (ε * (3 * η)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have h4 : 32 * ℓ / (ε * (3 * η)) ≤ 11 * ℓ / (ε * η) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [mul_pos hε hη]
  rw [add_div]
  linarith

/-- The second range of Fact 10.17's condition, with Lemma 10.18's bound `(3R/δ₀)^m`. -/
theorem cond_em2 {X η ε η' : ℝ} (hX : 0 ≤ X) (hη64 : η ≤ 1 / 64) (hε : 0 < ε)
    (h : 1 / 8 - η < η') : 8 * X / (ε / 4 * η') ≤ 512 * X / ε := by
  have h16 : 1 / 16 ≤ η' := by linarith
  rw [div_le_div_iff₀ (by positivity) hε]
  nlinarith [mul_nonneg hX hε.le]

/-- `m ≤ (4 C_A + 1)(k log d + log(1/β))`. -/
theorem sketchDim_le {CA : ℝ} (hCA : 0 ≤ CA) {d k : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β)
    (hβ1 : β < 1 / 10) :
    (sketchDim CA d k β : ℝ) ≤ (4 * CA + 1) * (k * Real.log d + Real.log (1 / β)) := by
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have hkd : 0 ≤ (k : ℝ) * Real.log d := by positivity
  have hlb := one_le_logInv_beta hβ hβ1
  have h8 : Real.log (8 / β) ≤ 2 * Real.log (1 / β) := log_le_two_logInv hβ hβ1 (by norm_num)
    (by norm_num)
  have h80 : 0 ≤ Real.log (8 / β) := Real.log_nonneg (by rw [le_div_iff₀ hβ]; linarith)
  have hx0 : 0 ≤ 2 * CA * (k * Real.log d + Real.log (8 / β)) := by positivity
  have h1 : (sketchDim CA d k β : ℝ) ≤ ⌈2 * CA * (k * Real.log d + Real.log (8 / β))⌉₊ := by
    unfold sketchDim; exact_mod_cast min_le_right _ _
  have h2 := Nat.ceil_lt_add_one hx0
  nlinarith

/-- `0 ≤ ℓ ≤ 2 log(1/β) + (2 + log(1/c)) log(1/α)` for `ℓ = log(1/((β/4)(3η)))`. -/
theorem ell_bounds {β η c α : ℝ} (hβ : 0 < β) (hβ1 : β < 1 / 10) (hη : 0 < η) (hη1 : η ≤ 1 / 64)
    (hlogη : Real.log (1 / η) ≤ (2 + Real.log (1 / c)) * Real.log (1 / α)) :
    0 ≤ Real.log (1 / (β / 4 * (3 * η))) ∧
      Real.log (1 / (β / 4 * (3 * η))) ≤
        2 * Real.log (1 / β) + (2 + Real.log (1 / c)) * Real.log (1 / α) := by
  have he : 1 / (β / 4 * (3 * η)) = 4 / 3 * (1 / β) * (1 / η) := by field_simp
  have hlb := one_le_logInv_beta hβ hβ1
  have h43 : Real.log (4 / 3) ≤ Real.log (1 / β) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hβ]; nlinarith)
  have hlη : 0 ≤ Real.log (1 / η) := log_inv_nonneg hη (by linarith)
  have h430 : 0 ≤ Real.log (4 / 3) := Real.log_nonneg (by norm_num)
  rw [he, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity)]
  constructor <;> linarith

/-- From `n ≥ 16 (B₀ + 2)/c · T₂` to the fine slack `8 (B₀ + a + 2 lb)/ε ≤ η n / 2`, for
`η = c α / s`. -/
theorem fine_final {B0 a lb s c α ε n Q : ℝ} (hB0 : 0 ≤ B0) (ha : 1 ≤ a) (hlb : 0 ≤ lb)
    (hs : 1 ≤ s) (hc : 0 < c) (hα : 0 < α) (hε : 0 < ε) (hQ : a + lb ≤ Q)
    (hn : 16 * (B0 + 2) / c * (s / (α * ε) * Q) ≤ n) :
    8 * (B0 + a + 2 * lb) / ε ≤ c * α / s * n / 2 := by
  have hX0 : B0 + a + 2 * lb ≤ (B0 + 2) * Q := by nlinarith
  have hs0 : 0 < s := by linarith
  have e : 16 * (B0 + 2) / c * (s / (α * ε) * Q) = 16 * ((B0 + 2) * Q) * s / (c * α * ε) := by
    field_simp
  rw [e] at hn
  have hn' : 16 * (B0 + a + 2 * lb) * s / (c * α * ε) ≤ n :=
    le_trans (div_le_div_of_nonneg_right (by nlinarith) (by positivity)) hn
  rw [div_le_iff₀ (by positivity)] at hn'
  rw [div_le_iff₀ hε, show c * α / s * n / 2 * ε = c * α * ε * n / (2 * s) by ring,
    le_div_iff₀ (by positivity)]
  nlinarith

/-- From `n ≥ P₁/c · T₂` to the first range of Fact 10.17's condition. -/
theorem em1_final {m ℓ M0 E1 kd lb a Q s c α ε n : ℝ} (hm : m ≤ M0 * (kd + lb))
    (hℓ : ℓ ≤ 2 * lb + E1 * a) (hE1 : 2 ≤ E1) (hM0 : 0 ≤ M0) (hkd : 0 ≤ kd) (hlb : 0 ≤ lb)
    (ha : 0 ≤ a) (hQ : kd + a + lb ≤ Q) (hs : 1 ≤ s) (hc : 0 < c) (hα : 0 < α) (hε : 0 < ε)
    (hn : (64 * M0 + 11 * (2 + E1)) / c * (s / (α * ε) * Q) ≤ n) :
    (64 * m + 11 * ℓ) / (ε * (c * α / s)) ≤ n := by
  have hs0 : 0 < s := by linarith
  have h1 : 64 * m + 11 * ℓ ≤ (64 * M0 + 11 * (2 + E1)) * Q := by nlinarith
  have e1 : (64 * m + 11 * ℓ) / (ε * (c * α / s)) = (64 * m + 11 * ℓ) * s / (c * α * ε) := by
    field_simp
  have e2 : (64 * M0 + 11 * (2 + E1)) / c * (s / (α * ε) * Q) =
      (64 * M0 + 11 * (2 + E1)) * Q * s / (c * α * ε) := by field_simp
  rw [e1]; rw [e2] at hn
  exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hs0.le)
    (by positivity)) hn

/-- The second range of Fact 10.17's condition, split between `T₂` and `T₃`. -/
theorem em2_final {mL ℓ M0 B1 E1 K a lR ε T2 T3 : ℝ}
    (hmL : mL ≤ M0 * K * (3 * lR + (1 + B1) * a)) (hℓ : ℓ ≤ (2 + E1) * (a + K))
    (hM0 : 0 ≤ M0) (hB1 : 0 ≤ B1) (hE1 : 0 ≤ E1) (hε : 0 < ε)
    (hT2a : K * a ≤ T2 * ε) (hT2b : a + K ≤ T2 * ε) (hT3 : T3 * ε = lR * K) :
    512 * (mL + ℓ) / ε ≤
      (512 * M0 * (1 + B1) + 512 * (2 + E1)) * T2 + 1536 * M0 * T3 := by
  rw [div_le_iff₀ hε]
  have h1 := mul_le_mul_of_nonneg_left hT2a (by positivity : (0 : ℝ) ≤ 512 * M0 * (1 + B1))
  have h2 := mul_le_mul_of_nonneg_left hT2b (by positivity : (0 : ℝ) ≤ 512 * (2 + E1))
  have e : ((512 * M0 * (1 + B1) + 512 * (2 + E1)) * T2 + 1536 * M0 * T3) * ε =
      512 * M0 * (1 + B1) * (T2 * ε) + 512 * (2 + E1) * (T2 * ε) + 1536 * M0 * (T3 * ε) := by ring
  rw [e, hT3]
  nlinarith

/-- `0 ≤ log(3R/δ₀) ≤ 3 log R + (1 + B₁) log(1/α)`. -/
theorem log3R_bounds {R δ0 Crob c α : ℝ} (hR2 : 2 ≤ R) (hδ1 : δ0 ≤ 1) (hC : 0 < Crob)
    (hc : 0 < c) (hα : 0 < α) (hδlow : Crob * (c * α) ≤ δ0) (ha1 : 1 ≤ Real.log (1 / α)) :
    0 ≤ Real.log (3 * R / δ0) ∧
      Real.log (3 * R / δ0) ≤
        3 * Real.log R + (1 + |Real.log (1 / (Crob * c))|) * Real.log (1 / α) := by
  have hδ0 : 0 < δ0 := lt_of_lt_of_le (by positivity) hδlow
  refine ⟨Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith), ?_⟩
  rw [div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by linarith)]
  have h3 := log_le_two_log hR2 (by norm_num : (0 : ℝ) < 3) (by linarith)
  have h4 := log_inv_delta_le hC hc hα hδlow
  have hB : 0 ≤ |Real.log (1 / (Crob * c))| := abs_nonneg _
  have : |Real.log (1 / (Crob * c))| ≤ |Real.log (1 / (Crob * c))| * Real.log (1 / α) :=
    le_mul_of_one_le_right hB ha1
  nlinarith

theorem ell_le_mul {ℓ lb E1 a kd : ℝ} (hℓ : ℓ ≤ 2 * lb + E1 * a) (hE1 : 0 ≤ E1) (ha : 0 ≤ a)
    (hkd : 0 ≤ kd) (hlb : 0 ≤ lb) : ℓ ≤ (2 + E1) * (a + (kd + lb)) := by
  nlinarith [mul_nonneg hE1 hkd, mul_nonneg hE1 hlb]

/-- The second range of Fact 10.17's condition, from `n ≥ k₅ T₂ + k₆ T₃`. -/
theorem em2_condition {m L3 ℓ M0 B1 E1 kd lb a lR ε η T2 T3 n : ℝ}
    (hm : m ≤ M0 * (kd + lb)) (hm0 : 0 ≤ m) (hL3 : 0 ≤ L3) (hL3' : L3 ≤ 3 * lR + (1 + B1) * a)
    (hℓ0 : 0 ≤ ℓ) (hℓ : ℓ ≤ 2 * lb + E1 * a) (hM0 : 0 ≤ M0) (hB1 : 0 ≤ B1) (hE1 : 0 ≤ E1)
    (ha : 0 ≤ a) (hkd : 0 ≤ kd) (hlb : 0 ≤ lb) (hη64 : η ≤ 1 / 64) (hε : 0 < ε)
    (hT2a : (kd + lb) * a ≤ T2 * ε) (hT2b : a + (kd + lb) ≤ T2 * ε)
    (hT3 : T3 * ε = lR * (kd + lb))
    (hn : (512 * M0 * (1 + B1) + 512 * (2 + E1)) * T2 + 1536 * M0 * T3 ≤ n) :
    ∀ η' : ℝ, 1 / 8 - η < η' → 8 * (m * L3 + ℓ) / (ε / 4 * η') ≤ n := by
  intro η' h8
  have hmK : m * L3 ≤ M0 * (kd + lb) * (3 * lR + (1 + B1) * a) :=
    mul_le_mul hm hL3' hL3 (by positivity)
  have hℓ' := ell_le_mul hℓ hE1 ha hkd hlb
  refine le_trans (cond_em2 (by positivity) hη64 hε h8) ?_
  exact le_trans (em2_final hmK hℓ' hM0 hB1 hE1 hε hT2a hT2b hT3) hn

end SparseMean
