module

public import ListDecoding.ScoreMixture

/-!
# The finite subspace sample-size budget
-/

@[expose] public section

namespace ListDecoding

private theorem baseline_le_one_add_inv {x : ℝ} (hx : 0 < x) :
    ScoreMixture.baseline x ≤ 1 + x⁻¹ := by
  have h : 0 < 1 - Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have he : 1 + x ≤ Real.exp x := by simpa [add_comm] using Real.add_one_le_exp x
  have hh : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) (by linarith)).mpr he
  rw [ScoreMixture.baseline, inv_eq_one_div]
  apply (div_le_iff₀ h).mpr
  calc
    (1 : ℝ) = (1 + x⁻¹) * (1 - (1 + x)⁻¹) := by
      field_simp [hx.ne', show 1 + x ≠ 0 by positivity]
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left hh _) (by positivity)

private theorem log_one_add_budget {c u : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hu : 0 ≤ u) (hlarge : Real.log (2 / c) ≤ c * u / 2) :
    Real.log (1 + u) ≤ c * u := by
  let x := c * (1 + u) / 2
  have hx : 0 < x := by dsimp only [x]; positivity
  have hlog : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx
  have hsplit : Real.log (1 + u) = Real.log (2 / c) + Real.log x := by
    rw [← Real.log_mul (by positivity : (2 / c : ℝ) ≠ 0) hx.ne']
    congr 1
    dsimp only [x]
    field_simp [hc.ne']
  rw [hsplit]
  dsimp only [x] at hlog
  nlinarith only [hlog, hlarge, hc1]

theorem subspaceBadScore_budget {eps α β radius η : ℝ} {D n : ℕ}
    (he : 0 < eps) (he1 : eps ≤ 1) (ha : 0 < α) (ha1 : α ≤ 1)
    (hb : 0 < β) (hb1 : β ≤ 1 / 2) (hη : 0 < η) (hρ : η ≤ radius)
    (hn : 32768 / (eps * α ^ 3) *
      (D * Real.log (radius / η) + Real.log (12 / β) + Real.log (32768 / (eps * α ^ 2))) ≤ n) :
    (ScoreMixture.baseline (eps / 8) + α * n) *
      Real.exp (-(eps / 8) * (α ^ 3 * n / 1024)) * (radius / η) ^ D ≤ β / 12 := by
  let c := eps * α ^ 2 / 16384
  let u : ℝ := α * n
  let S : ℝ := c * u / 2
  let F : ℝ := D * Real.log (radius / η) + Real.log (12 / β)
  have heA : 0 < eps * α ^ 3 := by positivity
  have hc : 0 < c := by dsimp only [c]; positivity
  have hc1 : c ≤ 1 := by
    have hpow : α ^ 2 ≤ 1 := pow_le_one₀ ha.le ha1
    dsimp only [c]
    have hm := mul_le_mul_of_nonneg_left hpow he.le
    nlinarith only [he1, hm]
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have hS : F + Real.log (2 / c) ≤ S := by
    have hmain : F + Real.log (32768 / (eps * α ^ 2)) ≤ (n : ℝ) / (32768 / (eps * α ^ 3)) :=
      (le_div_iff₀ (by positivity)).mpr (by simpa only [F, mul_comm] using hn)
    have hcalc : (n : ℝ) / (32768 / (eps * α ^ 3)) = S := by
      dsimp only [S, c, u]
      field_simp [he.ne', ha.ne']
      ring
    have hconst : 32768 / (eps * α ^ 2) = 2 / c := by
      dsimp only [c]
      field_simp [he.ne', ha.ne']
      ring
    rwa [hcalc, hconst] at hmain
  have hlogratio : 0 ≤ Real.log (radius / η) := Real.log_nonneg ((one_le_div hη).mpr hρ)
  have hF : 0 ≤ F := by
    dsimp only [F]
    have hβlog : 0 ≤ Real.log (12 / β) := Real.log_nonneg ((one_le_div hb).mpr (by linarith))
    positivity
  have hsmall : Real.log (2 / c) ≤ S := (le_add_of_nonneg_left hF).trans hS
  have hx := log_one_add_budget hc hc1 hu hsmall
  have hbase : ScoreMixture.baseline (eps / 8) ≤ 9 / eps := by
    refine (baseline_le_one_add_inv (by positivity : 0 < eps / 8)).trans ?_
    rw [inv_div]
    calc
      _ ≤ 1 / eps + 8 / eps := add_le_add_left ((one_le_div he).mpr he1) _
      _ = _ := by rw [← add_div]; norm_num
  have hbpos : 0 < ScoreMixture.baseline (eps / 8) + u :=
    add_pos_of_pos_of_nonneg (ScoreMixture.baseline_pos (by positivity)) hu
  have ht9 : 1 ≤ 9 / eps := (one_le_div he).mpr (by linarith)
  have hweight : ScoreMixture.baseline (eps / 8) + u ≤ (9 / eps) * (1 + u) := by
    rw [mul_add, mul_one]
    exact add_le_add hbase (le_mul_of_one_le_left hu ht9)
  have hlogconst : Real.log (9 / eps) ≤ Real.log (2 / c) := by
    apply Real.log_le_log (by positivity)
    dsimp only [c]
    have hh : α ^ 2 ≤ 1 := pow_le_one₀ ha.le ha1
    field_simp
    nlinarith only [hh]
  have hlogw : Real.log (ScoreMixture.baseline (eps / 8) + u) ≤ Real.log (2 / c) + c * u := by
    calc
      _ ≤ Real.log ((9 / eps) * (1 + u)) := Real.log_le_log hbpos hweight
      _ = Real.log (9 / eps) + Real.log (1 + u) := Real.log_mul (by positivity) (by positivity)
      _ ≤ _ := add_le_add hlogconst hx
  have hL : Real.log (ScoreMixture.baseline (eps / 8) + u) + F ≤ 3 * S := by
    dsimp only [S] at hS ⊢
    linarith only [hlogw, hS]
  have hL' : Real.log (ScoreMixture.baseline (eps / 8) + u) + F ≤
      (eps / 8) * (α ^ 3 * n / 1024) := by
    have hS0 : 0 ≤ S := by dsimp only [S]; positivity
    have hc' : 4 * S = eps / 8 * (α ^ 3 * n / 1024) := by dsimp only [S, c, u]; ring
    rw [← hc']
    linarith only [hL, hS0]
  have hp : 0 < radius / η := div_pos (hη.trans_le hρ) hη
  have hlog : Real.log ((ScoreMixture.baseline (eps / 8) + α * n) *
      Real.exp (-(eps / 8) * (α ^ 3 * n / 1024)) * (radius / η) ^ D) ≤
      Real.log (β / 12) := by
    change Real.log ((ScoreMixture.baseline (eps / 8) + u) * _ * _) ≤ _
    rw [Real.log_mul (mul_ne_zero hbpos.ne' (Real.exp_pos _).ne') (pow_ne_zero _ hp.ne'),
      Real.log_mul hbpos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]
    have hf : Real.log (12 / β) = -Real.log (β / 12) := by rw [← Real.log_inv, inv_div]
    dsimp only [F] at hL'
    rw [hf] at hL'
    linarith only [hL']
  exact (Real.log_le_log_iff (by positivity [hbpos]) (by positivity)).mp hlog

end ListDecoding
