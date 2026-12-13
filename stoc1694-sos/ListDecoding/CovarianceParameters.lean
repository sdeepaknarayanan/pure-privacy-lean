module

public import ListDecoding.CovarianceTrim

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace ListDecoding

/-- The half-inlier call preserves the public parameter bounds and at least a quarter of
the original inlier fraction. -/
theorem covarianceCall_valid {p : Parameters} {n d : ℕ} (h : p.Valid n d 2)
    (hm : 2 ≤ inlierCount p.α n) :
    (covarianceCall p n).Valid n d 2 ∧
      (p.α : ℝ) / 4 ≤ ((covarianceCall p n).α : ℝ) ∧
      ((covarianceCall p n).α : ℝ) ≤ (p.α : ℝ) := by
  obtain ⟨hn, hd, _, _, hα, hαone, hε, hεone, hβ, hβhalf, hR, hcount⟩ := h
  let m := inlierCount p.α n
  let a := (covarianceCall p n).α
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have haeq : (a : ℝ) * n = ((m / 2 : ℕ) : ℝ) := by
    have hq : a * (n : ℚ) = ((m / 2 : ℕ) : ℚ) := by
      change (((m / 2 : ℕ) : ℚ) / (n : ℚ)) * n = _
      exact div_mul_cancel₀ _ (by exact_mod_cast hn.ne')
    exact_mod_cast hq
  have ham : (0 : ℝ) < a := by
    have hhalf : 0 < m / 2 := by change 2 ≤ m at hm; omega
    have hpos : (0 : ℝ) < ((m / 2 : ℕ) : ℝ) := by exact_mod_cast hhalf
    exact pos_of_mul_pos_left (haeq ▸ hpos) (Nat.cast_nonneg n)
  have hcastlow : (m : ℝ) ≤ 4 * ((m / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show m ≤ 4 * (m / 2) by change 2 ≤ m at hm; omega)
  have hcasthi : ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (Nat.div_le_self m 2)
  change (m : ℝ) = (p.α : ℝ) * n at hcount
  have haLow : (p.α : ℝ) / 4 ≤ (a : ℝ) := by
    apply (mul_le_mul_iff_left₀ hnR).mp
    rw [haeq, show ((p.α : ℝ) / 4) * (n : ℝ) = ((p.α : ℝ) * n) / 4 by ring, ← hcount]
    linarith
  have haHigh : (a : ℝ) ≤ (p.α : ℝ) :=
    (mul_le_mul_iff_left₀ hnR).mp (by rwa [haeq, ← hcount])
  refine ⟨?_, haLow, haHigh⟩
  refine ⟨hn, hd, le_rfl, (show Even (2 : ℕ) by decide), ?_, ?_, hε, hεone, ?_, ?_, hR, ?_⟩
  · exact_mod_cast ham
  · exact (show a ≤ p.α by exact_mod_cast haHigh).trans hαone
  · change 0 < p.β / 2
    positivity
  · change p.β / 2 ≤ 1 / 2
    linarith
  · rw [covarianceCall_count p hn]
    exact haeq.symm

private theorem parameter_logs_nonneg {p : Parameters} {n d : ℕ}
    (h : p.Valid n d 2) :
    0 ≤ Real.log ((d : ℝ) + 1) ∧ 0 ≤ Real.log (1 + Real.log (p.R : ℝ)) ∧
    0 ≤ Real.log (1 / (p.α : ℝ)) ∧ 0 ≤ Real.log (1 / (p.ε : ℝ)) ∧
    0 ≤ Real.log (1 / (p.β : ℝ)) := by
  obtain ⟨_, _, _, _, hα, ha, hε, he, hβ, hb, hR, _⟩ := h
  have hR' : (1 : ℝ) ≤ p.R := by exact_mod_cast (show (1 : ℚ) ≤ p.R by linarith)
  have hα' : (0 : ℝ) < p.α := by exact_mod_cast hα
  have hε' : (0 : ℝ) < p.ε := by exact_mod_cast hε
  have hβ' : (0 : ℝ) < p.β := by exact_mod_cast hβ
  refine ⟨Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d]),
    Real.log_nonneg (by linarith [Real.log_nonneg hR']), ?_, ?_, ?_⟩
  · exact Real.log_nonneg ((le_div_iff₀ hα').2 (by simp; exact_mod_cast ha))
  · exact Real.log_nonneg ((le_div_iff₀ hε').2 (by simp; exact_mod_cast he))
  · apply Real.log_nonneg ((le_div_iff₀ hβ').2 ?_)
    simp
    exact_mod_cast (show p.β ≤ 1 by linarith)

theorem covariance_publicLog_ge_one {p : Parameters} {n d : ℕ} (h : p.Valid n d 2) :
    1 ≤ publicLog p d := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := parameter_logs_nonneg h
  unfold publicLog
  linarith

/-- The two model-dependent trimming sample conditions fit the public nonprivate term. -/
theorem covariance_sampling_log_le {p : Parameters} {n d : ℕ} (h : p.Valid n d 2) :
    (d : ℝ) * Real.log d + Real.log (1 / (p.β / 2 : ℚ)) ≤
      2 * (d : ℝ) * publicLog p d ^ 2 := by
  have hh := h
  obtain ⟨_, hd, _, _, _, _, _, _, hβ, _, _, _⟩ := hh
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := parameter_logs_nonneg h
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdOne : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hb : (0 : ℝ) < p.β := by exact_mod_cast hβ
  have hlog₂ : Real.log (2 : ℝ) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have heq : Real.log (1 / ((p.β / 2 : ℚ) : ℝ)) =
      Real.log 2 + Real.log (1 / (p.β : ℝ)) := by
    push_cast
    rw [show (1 : ℝ) / ((p.β : ℝ) / 2) = 2 * (1 / (p.β : ℝ)) by ring,
      Real.log_mul (by norm_num) (by positivity)]
  have hBlog : Real.log (1 / ((p.β / 2 : ℚ) : ℝ)) ≤ publicLog p d := by
    rw [heq]
    unfold publicLog
    linarith
  have hdLog : Real.log (d : ℝ) ≤ publicLog p d :=
    (Real.log_le_log hdR (show (d : ℝ) ≤ (d : ℝ) + 1 by linarith)).trans (by unfold publicLog; linarith)
  have hL := covariance_publicLog_ge_one h
  calc
    _ ≤ (d : ℝ) * publicLog p d + publicLog p d := by
      exact add_le_add (mul_le_mul_of_nonneg_left hdLog hdR.le) hBlog
    _ ≤ (d : ℝ) * publicLog p d + (d : ℝ) * publicLog p d := by
      gcongr
      exact le_mul_of_one_le_left (by linarith) hdOne
    _ ≤ _ := by
      nlinarith [mul_le_mul_of_nonneg_left (show publicLog p d ≤ publicLog p d ^ 2 by nlinarith) hdR.le]

/-- The public sample check ensures at least two clean records before trimming. -/
theorem covariance_count_of_samples {p : Parameters} {n d : ℕ} {C : ℝ}
    (h : p.Valid n d 2) (hC : 2 ≤ C) (hN : covarianceThreshold C p d ≤ n) :
    2 ≤ inlierCount p.α n := by
  have hh := h
  obtain ⟨_, hd, _, _, ha, _, he, _, _, _, hR, hcount⟩ := hh
  have hL := covariance_publicLog_ge_one h
  have haR : (0 : ℝ) < p.α := by exact_mod_cast ha
  have heR : (0 : ℝ) < p.ε := by exact_mod_cast he
  have hR' : (1 : ℝ) ≤ p.R := by exact_mod_cast (show (1 : ℚ) ≤ p.R by linarith)
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog := Real.log_nonneg hR'
  have hbase : 2 / (p.α : ℝ) ≤ covarianceThreshold C p d := calc
    _ ≤ 2 * (d / (p.α : ℝ)) := by
      rw [show (2 : ℝ) / (p.α : ℝ) = 2 * (1 / (p.α : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hD haR.le) (by norm_num)
    _ ≤ C * ((d : ℝ) / (p.α : ℝ)) :=
      mul_le_mul_of_nonneg_right hC (by positivity)
    _ ≤ _ := by
      unfold covarianceThreshold
      calc
        _ ≤ (C * publicLog p d ^ 2) * ((d : ℝ) / (p.α : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc
            C = C * 1 := (mul_one _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hr := (div_le_iff₀ haR).mp (hbase.trans hN)
  rw [mul_comm, ← hcount] at hr
  exact_mod_cast hr

private theorem covarianceCall_publicLog_le {p : Parameters} {n d : ℕ}
    (h : p.Valid n d 2) (hm : 2 ≤ inlierCount p.α n) :
    publicLog (covarianceCall p n) d ≤ 4 * publicLog p d := by
  have hh := h
  obtain ⟨_, hd, _, _, hα, _, _, _, hβ, _, _, _⟩ := hh
  obtain ⟨hv, hlo, _⟩ := covarianceCall_valid h hm
  have hL := covariance_publicLog_ge_one h
  let a := (covarianceCall p n).α
  have ha : (0 : ℝ) < a := by
    exact_mod_cast hv.2.2.2.2.1
  have hα' : (0 : ℝ) < p.α := by exact_mod_cast hα
  have hβ' : (0 : ℝ) < p.β := by exact_mod_cast hβ
  have hlog₂ : Real.log (2 : ℝ) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hb : Real.log (1 / ((covarianceCall p n).β : ℝ)) =
      Real.log 2 + Real.log (1 / (p.β : ℝ)) := by
    change Real.log (1 / ((p.β / 2 : ℚ) : ℝ)) = _
    push_cast
    rw [show (1 : ℝ) / ((p.β : ℝ) / 2) = 2 * (1 / (p.β : ℝ)) by ring,
      Real.log_mul (by norm_num) (by positivity)]
  have ha' : Real.log (1 / (a : ℝ)) ≤
      2 * Real.log 2 + Real.log (1 / (p.α : ℝ)) := calc
    _ ≤ Real.log (1 / ((p.α : ℝ) / 4)) :=
      Real.log_le_log (by positivity) (one_div_le_one_div_of_le (by positivity) hlo)
    _ = _ := by
      rw [show (1 : ℝ) / ((p.α : ℝ) / 4) = (2 ^ (2 : ℕ)) * (1 / (p.α : ℝ)) by ring,
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
      norm_num
  unfold publicLog at ⊢ hL
  rw [hb]
  change 1 + Real.log (d + 1) + Real.log (1 + Real.log (p.R : ℝ)) +
    Real.log (1 / (a : ℝ)) + Real.log (1 / (p.ε : ℝ)) +
    (Real.log 2 + Real.log (1 / (p.β : ℝ))) ≤ _
  linarith

private theorem covarianceCall_mainThreshold_formula (C : ℝ) (p : Parameters) (n d : ℕ)
    (ha : 0 ≤ ((covarianceCall p n).α : ℝ)) :
    mainThreshold C (covarianceCall p n) d =
      9 * C * Real.log (p.R : ℝ) * mainPublicLog (covarianceCall p n) ^ 2 *
        ((d : ℝ) + 4900) / ((p.ε : ℝ) * ((covarianceCall p n).α : ℝ) ^ 5) := by
  let a : ℝ := (covarianceCall p n).α
  unfold mainThreshold blockTerm
  change C * ((2 : ℝ) + 1) ^ 2 * Real.log (p.R : ℝ) * mainPublicLog (covarianceCall p n) ^ 2 /
    (p.ε : ℝ) * ((d : ℝ) * a ^ (-7 + 4 / (2 : ℝ)) + (if (2 : ℕ) = 2 then _ else _)) = _
  have hp : a ^ (-7 + 4 / (2 : ℝ)) = 1 / a ^ (5 : ℕ) := by
    rw [show (-7 + 4 / (2 : ℝ)) = -((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg ha, Real.rpow_natCast, one_div]
  rw [ite_eq_left (by decide), hp]
  dsimp [a]
  ring

/-- An explicit constant bounds the shared main algorithm's sample threshold after trimming. -/
theorem covarianceCall_threshold_le {p : Parameters} {n d : ℕ} {C D : ℝ}
    (h : p.Valid n d 2) (hm : 2 ≤ inlierCount p.α n) (hC : 0 ≤ C)
    (hD : (9 * 4901 * 16 * 1024 : ℝ) * C ≤ D) :
    mainThreshold C (covarianceCall p n) d ≤ covarianceThreshold D p d := by
  obtain ⟨hv, hlo, _⟩ := covarianceCall_valid h hm
  have hh := h
  obtain ⟨_, hd, _, _, ha, _, he, _, _, _, hR, _⟩ := hh
  have hL := covariance_publicLog_ge_one h
  have hL' : 1 ≤ mainPublicLog (covarianceCall p n) := covariance_publicLog_ge_one hv.unitDimension
  have hLcomp := (mainPublicLog_le_publicLog _ hv.2.1).trans (covarianceCall_publicLog_le h hm)
  have hlogR : 0 ≤ Real.log (p.R : ℝ) := by
    exact Real.log_nonneg (by exact_mod_cast (show (1 : ℚ) ≤ p.R by linarith))
  have hD' : 0 ≤ D := le_trans (by positivity) hD
  have hε : (0 : ℝ) < p.ε := by exact_mod_cast he
  have haR : (0 : ℝ) < p.α := by exact_mod_cast ha
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  let a : ℝ := (covarianceCall p n).α
  have haPos : 0 < a := lt_of_lt_of_le (by positivity) hlo
  have hpowa : ((p.α : ℝ) / 4) ^ 5 ≤ a ^ 5 := pow_le_pow_left₀ (by positivity) hlo _
  have haInv : 1 / a ^ 5 ≤ 1024 / (p.α : ℝ) ^ 5 := calc
    _ ≤ 1 / (((p.α : ℝ) / 4) ^ 5) := one_div_le_one_div_of_le (by positivity) hpowa
    _ = _ := by ring
  have hLp : mainPublicLog (covarianceCall p n) ^ 2 ≤ 16 * publicLog p d ^ 2 := by
    refine (pow_le_pow_left₀ (by linarith) hLcomp 2).trans_eq ?_
    ring
  have hdp : (d : ℝ) + 4900 ≤ 4901 * (d : ℝ) := by linarith
  rw [covarianceCall_mainThreshold_formula C p n d haPos.le]
  calc
    _ = (9 * C * Real.log (p.R : ℝ) / (p.ε : ℝ)) *
      (mainPublicLog (covarianceCall p n) ^ 2 * (((d : ℝ) + 4900) * (1 / a ^ 5))) := by
        dsimp [a]
        ring
    _ ≤ (9 * C * Real.log (p.R : ℝ) / (p.ε : ℝ)) *
      ((16 * publicLog p d ^ 2) * ((4901 * (d : ℝ)) * (1024 / (p.α : ℝ) ^ 5))) := by
      gcongr
    _ = ((9 * 4901 * 16 * 1024 : ℝ) * C) *
      (publicLog p d ^ 2 * ((d : ℝ) * Real.log (p.R : ℝ) / ((p.ε : ℝ) * (p.α : ℝ) ^ 5))) := by ring
    _ ≤ D * (publicLog p d ^ 2 *
      ((d : ℝ) * Real.log (p.R : ℝ) / ((p.ε : ℝ) * (p.α : ℝ) ^ 5))) :=
      mul_le_mul_of_nonneg_right hD (by positivity)
    _ ≤ _ := by
      unfold covarianceThreshold
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

end ListDecoding
