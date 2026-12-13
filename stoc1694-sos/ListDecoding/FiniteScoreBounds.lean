module

public import ListDecoding.CertificateScoreOracles
public import ListDecoding.FiniteUtilityPrecision

/-!
# The public first-stage parameters satisfy the certificate search bounds
-/

@[expose] public section

namespace ListDecoding

theorem chooseFinite_score_dimension_ge_two (c : FiniteConstants) (p : Parameters)
    (n d T ell : ℕ) (hv : p.Valid n d 1) (hC : 1 ≤ c.C_RIP) (hc : 0 < c.c_RIP) :
    2 ≤ (chooseFiniteParameters c p n d T ell).score.dimension := by
  obtain ⟨hn, hd, ht, _, hα, _, _, _, _, _, _, _⟩ := hv
  let rank := finiteRecoveryRank p
  have hRank : 1 ≤ rank := by
    change 1 ≤ finiteRecoveryRank p
    unfold finiteRecoveryRank
    let coeff : ℚ := if p.model = .additive then 324 else 784
    have hcoeff : 0 < coeff := by dsimp only [coeff]; split <;> norm_num
    have hPos : 0 < coeff ^ p.t / p.α ^ (4 * p.t - 4) := by positivity
    have hs := (ceilPowerRoot_spec (by omega : 0 < p.t) hPos).1
    change 1 ≤ ceilPowerRoot p.t (coeff ^ p.t / p.α ^ (4 * p.t - 4))
    by_contra! hz
    have h0 : ceilPowerRoot p.t (coeff ^ p.t / p.α ^ (4 * p.t - 4)) = 0 := by omega
    rw [h0, Nat.cast_zero, zero_pow (by omega : p.t ≠ 0)] at hs
    exact (not_le_of_gt hPos) hs
  have hd1 : (1 : ℚ) ≤ d := by exact_mod_cast hd
  have hk : (1 : ℚ) ≤ rank := by exact_mod_cast hRank
  have ha : (4 : ℚ) ≤ 4 * c.C_RIP * (d : ℚ) * (rank : ℚ) := by
    calc
      _ = 4 * (1 : ℚ) * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  let value : ℚ := 4 * c.C_RIP * (d : ℚ) * (rank : ℚ) + MaxCut.clogQ (16 / p.β) / c.c_RIP
  have hv : 4 ≤ value := ha.trans (le_add_of_nonneg_right (by positivity))
  have hside := (ceilPowerRoot_spec (by decide : 0 < 2) ((by norm_num : (0 : ℚ) < 4).trans_le hv)).1
  have hs : 2 ≤ ceilPowerRoot 2 value := by
    by_contra! hs
    have hle : (ceilPowerRoot 2 value : ℚ) ≤ 1 := by exact_mod_cast (show ceilPowerRoot 2 value ≤ 1 by omega)
    have hh : (ceilPowerRoot 2 value : ℚ) ^ 2 ≤ 1 := by
      calc
        _ ≤ (1 : ℚ) ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
        _ = _ := by norm_num
    linarith only [hside, hh, hv]
  change 2 ≤ (ceilPowerRoot 2 value) ^ 2
  exact hs.trans (le_self_pow₀ (by omega : 1 ≤ ceilPowerRoot 2 value) (by decide : 2 ≠ 0))

theorem chooseFinite_certificateSamplerValid (c : FiniteConstants) (p : Parameters)
    (n d T ell : ℕ) (hv : p.Valid n d 1) (hM : 1 ≤ (p.α : ℝ) * (n : ℝ))
    (hC : 1 ≤ c.C_RIP) (hc : 0 < c.c_RIP) (hDegree : 1 ≤ c.degreeMultiplier)
    (hPrecision : 100 ≤ c.precisionMultiplier) :
    let cfg := chooseFiniteParameters c p n d T ell
    CertificateSamplerValid cfg.score cfg.certificate := by
  intro cfg
  have hPrec := chooseFinitePrecision_small c p n d T ell hv hM hPrecision
  have hm := chooseFiniteMomentRadius_pos c p n d T ell hv
  have hdim := chooseFinite_score_dimension_ge_two c p n d T ell hv hC hc
  obtain ⟨hn, hd, ht, _, hα, hα₁, hε, hε₁, _, _, hR, _⟩ := hv
  have hηB := finiteSketchTolerance_bounds (show (0 : ℝ) < p.α by exact_mod_cast hα)
    (by exact_mod_cast hα₁) ht (by exact_mod_cast hR)
  have hη : 0 < (cfg.eta : ℝ) := by
    have hp : (0 : ℝ) < p.α := by exact_mod_cast hα
    exact (div_pos hp (by norm_num : (0 : ℝ) < 6)).trans_le hηB.1
  have hηQ : 0 < cfg.eta := by exact_mod_cast hη
  have hηR : cfg.eta ≤ p.R ^ 2 := by exact_mod_cast hηB.2.2.1
  have hr : 0 < 2 * p.R ^ 2 - cfg.eta / 4 := by
    have hp : 0 < p.R := zero_lt_one.trans_le hR
    have h := pow_pos hp 2
    linarith only [h, hηR]
  have hdeg : p.t ≤ c.degreeMultiplier * p.t := by simpa using Nat.mul_le_mul_right p.t hDegree
  refine ⟨⟨ht, hdeg, by exact_mod_cast hPrec.1, hm, hr, hηQ⟩, (by decide : 0 < 2).trans_le hdim, ?_, ?_, ?_, rfl, rfl, rfl,
    le_rfl, ?_⟩
  · change 0 < p.ε / 2
    positivity
  · change p.ε / 2 ≤ 1
    linarith
  · change 1 ≤ 2 * p.R ^ 2 + cfg.eta
    nlinarith only [hR, hηQ, sq_nonneg (p.R - 1)]
  · have hh : (cfg.certificate.nu : ℝ) * (cfg.score.cap cfg.score.levels : ℝ) ≤
        (cfg.eta : ℝ) / 4 := by linarith only [hPrec.2.2.1, hη]
    exact_mod_cast hh

end ListDecoding
