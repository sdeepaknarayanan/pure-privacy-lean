module

public import ListDecoding.CovarianceStability
public import ListDecoding.SamplingTransfer

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ListDecoding

private theorem covarianceThreshold_mono {p : Parameters} {n d : ℕ} (hp : p.Valid n d 2)
    {C D : ℝ} (h : C ≤ D) : covarianceThreshold C p d ≤ covarianceThreshold D p d := by
  have ha : (0 : ℝ) < p.α := by exact_mod_cast hp.2.2.2.2.1
  have he : (0 : ℝ) < p.ε := by exact_mod_cast hp.2.2.2.2.2.2.1
  have hR : (1 : ℝ) ≤ p.R := by
    exact_mod_cast (show (1 : ℚ) ≤ p.R by linarith [hp.2.2.2.2.2.2.2.2.2.2.1])
  have hlog := Real.log_nonneg hR
  unfold covarianceThreshold
  gcongr

private theorem scaled_hits {d H : ℕ} {L : Output} {μ : Vec d} {err : ℝ}
    (hH : 0 < H) (h : Hits L (((H : ℝ)⁻¹) • μ) err) :
    Hits (L.map (List.map ((H : ℚ) * ·))) μ ((H : ℝ) * err) := by
  obtain ⟨y, hy, v, rfl, hv⟩ := h
  let w : QPoint d := fun i ↦ (H : ℚ) * v i
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  have hw : ofRat w = (H : ℝ) • ofRat v := by
    apply PiLp.ext
    intro i
    norm_num [ofRat, w, PiLp.smul_apply]
  refine ⟨(List.ofFn v).map ((H : ℚ) * ·), List.mem_map_of_mem hy, w,
    List.ofFn_comp' v _, ?_⟩
  have hdiff : ofRat w - μ = (H : ℝ) • (ofRat v - ((H : ℝ)⁻¹) • μ) := by
    rw [hw, smul_sub, smul_smul, mul_inv_cancel₀ hHR.ne', one_smul]
  rw [hdiff, norm_smul, Real.norm_of_nonneg hHR.le]
  exact mul_le_mul_of_nonneg_left hv hHR.le

private theorem covarianceCall_error_le {n d H : ℕ} {p : Parameters} (hp : p.Valid n d 2)
    (hm : 2 ≤ inlierCount p.α n) :
    (H : ℝ) * (mainErrorConstant p.model * errorFactor p.model 2 (covarianceCall p n).α) ≤
      2912 * (H : ℝ) * (p.α : ℝ) ^ (if p.model = .additive then (-1 / 2 : ℝ) else -1) := by
  let e : ℝ := if p.model = .additive then -1 / 2 else -1
  let a : ℝ := (covarianceCall p n).α
  have hα : (0 : ℝ) < p.α := by exact_mod_cast hp.2.2.2.2.1
  have hlo := (covarianceCall_valid hp hm).2.1
  have hPos : 0 < a := lt_of_lt_of_le (by positivity) hlo
  have heL : -1 ≤ e := by dsimp [e]; split <;> norm_num
  have heU : e ≤ 0 := by dsimp [e]; split <;> norm_num
  have hinv : (1 / 4 : ℝ) ≤ (4 : ℝ) ^ e := calc
    _ = (4 : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) heL
  have hPow : a ^ e ≤ 4 * (p.α : ℝ) ^ e := calc
    _ ≤ ((p.α : ℝ) / 4) ^ e := Real.rpow_le_rpow_of_nonpos (by positivity) hlo heU
    _ = (p.α : ℝ) ^ e / (4 : ℝ) ^ e := Real.div_rpow hα.le (by norm_num) _
    _ ≤ (p.α : ℝ) ^ e / (1 / 4 : ℝ) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hinv
    _ = _ := by ring
  have hconst : mainErrorConstant p.model ≤ 364 := by
    unfold mainErrorConstant
    split <;> norm_num
  have hsqrt : Real.sqrt 2 ≤ 2 := Real.sqrt_le_left (by norm_num) |>.mpr (by norm_num)
  have heq : errorFactor p.model 2 a = Real.sqrt 2 * a ^ e := by
    unfold errorFactor
    dsimp [e]
    split <;> simp
  change (H : ℝ) * (mainErrorConstant p.model * errorFactor p.model 2 a) ≤ _
  rw [heq]
  calc
    _ ≤ (H : ℝ) * (364 * (2 * (4 * (p.α : ℝ) ^ e))) := by
      have ha0 : 0 ≤ a ^ e := by positivity
      have hC0 : 0 ≤ mainErrorConstant p.model := by unfold mainErrorConstant; split <;> positivity
      gcongr
    _ = _ := by ring

private theorem covariance_fallback_private {p : Parameters} {n d : ℕ} (hp : p.Valid n d 2) :
    PrivateLists (fun _ : Data n d ↦ PMF.pure [List.replicate d 0]) d p.ε (1296 / (p.α : ℝ)) := by
  have hε : (0 : ℝ) ≤ p.ε := by exact_mod_cast hp.2.2.2.2.2.2.1.le
  have hα : (0 : ℝ) < p.α := by exact_mod_cast hp.2.2.2.2.1
  have hαOne : (p.α : ℝ) ≤ 1 := by exact_mod_cast hp.2.2.2.2.2.1
  refine ⟨?_, ?_⟩
  · intro X X' _ S
    simp only [add_zero]
    have hfactor : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (p.ε : ℝ)) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr hε)
    calc
      _ = 1 * (PMF.pure [List.replicate d 0]).toOuterMeasure S := (one_mul _).symm
      _ ≤ _ := by gcongr
  · intro _ L hL
    obtain rfl : L = [List.replicate d 0] := (PMF.mem_support_pure_iff _ _).mp hL
    refine ⟨?_, by simp⟩
    norm_num only [List.length_singleton, Nat.cast_one]
    exact (le_div_iff₀ hα).mpr (by simpa using hαOne.trans (by norm_num : (1 : ℝ) ≤ 1296))

/-- Corollary 11.8 follows from the shared rational main program and the cited sample stability
theorem. Each contamination model uses the exact half-inlier call and the public rounding grid. -/
theorem corollaryB_of_main (hDKP : Cited.DiakonikolasKanePensiaStability)
    (C : ℚ) (A : Program) (hC : 0 < C) (hRuntime : MainRuntime A)
    (hMain : ∀ (p : Parameters) (n d : ℕ), p.Valid n d 2 →
      PrivateLists (fun X : QData n d ↦ lawOf A (mkInput p 0 X)) d p.ε (324 / (p.α : ℝ)) ∧
      ∀ (X : QData n d) (μ : Vec d), ‖μ‖ ≤ (p.R : ℝ) →
        mainThreshold C p d ≤ n →
        InputMoments p.model (inlierCount p.α n) p.t (fun i ↦ ofRat (X i)) μ →
        (lawOf A (mkInput p 0 X)).toOuterMeasure
          {L | ¬ Hits L μ (mainErrorConstant p.model * errorFactor p.model p.t p.α)} ≤
            ENNReal.ofReal p.β) :
    CorollaryB := by
  classical
  obtain ⟨S, H, hS, hH, hSampling⟩ := covariance_goodSample_of_stability hDKP
  obtain ⟨D, hD⟩ := exists_nat_gt (max S ((9 * 4901 * 16 * 1024 : ℝ) * (C : ℝ)))
  have hDS : S ≤ (D : ℝ) := (le_max_left _ _).trans hD.le
  have hDC : (9 * 4901 * 16 * 1024 : ℝ) * (C : ℝ) ≤ (D : ℝ) :=
    (le_max_right _ _).trans hD.le
  have hDpos : (0 : ℚ) < (D : ℚ) := by
    have h : (0 : ℝ) < (D : ℝ) := by linarith
    exact_mod_cast h
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hCR : (0 : ℝ) ≤ C := by exact_mod_cast hC.le
  refine ⟨(D : ℚ), 2912 * (H : ℚ), H, A, hDpos, by positivity, hH, hRuntime, ?_⟩
  intro p n d ν _ μ hp _ hmean hμ hcov
  by_cases hm : inlierCount p.α n < 2
  · simp only [ite_eq_left hm]
    refine ⟨covariance_fallback_private hp, ?_⟩
    intro hSize
    have hSize' : covarianceThreshold (D : ℝ) p d ≤ n := by exact_mod_cast hSize
    exact False.elim (not_lt_of_ge (covariance_count_of_samples hp (hS.trans hDS) hSize') hm)
  have hm' : 2 ≤ inlierCount p.α n := Nat.le_of_not_gt hm
  simp only [ite_eq_right hm]
  let p' := covarianceCall p n
  obtain ⟨hp', hαLow, _⟩ := covarianceCall_valid hp hm'
  obtain ⟨hPrivate, hUtility⟩ := hMain p' n d hp'
  have hε : (0 : ℝ) ≤ p.ε := by exact_mod_cast hp.2.2.2.2.2.2.1.le
  have hα : (0 : ℝ) < p.α := by exact_mod_cast hp.2.2.2.2.1
  have hNewPriv := roundedLaw_privateLists A p' (H : ℚ) _ hε hPrivate
  have hcap : 324 / (p'.α : ℝ) ≤ 1296 / (p.α : ℝ) := calc
    _ ≤ 324 / ((p.α : ℝ) / 4) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hαLow
    _ = _ := by ring
  refine ⟨⟨hNewPriv.1, ?_⟩, ?_⟩
  · intro X L hL
    obtain ⟨hsize, hdim⟩ := hNewPriv.2 X L hL
    exact ⟨hsize.trans hcap, hdim⟩
  · intro hSamples
    have hSamples' : covarianceThreshold (D : ℝ) p d ≤ n := by exact_mod_cast hSamples
    have hSample := hSampling p n d ν μ hp hmean hcov
      ((covarianceThreshold_mono hp hDS).trans hSamples')
    unfold StatisticalGuarantee
    refine (measure_mono ?_).trans hSample
    intro Y hY hGood
    apply hY
    intro X hCorrupt
    obtain ⟨I, q, e, δ, hI, hq, he, hstable, hscale⟩ := hGood
    have hMom := covarianceCall_moments_of_stable p hp.1 hp.2.1 hm' hH Y I hI μ
      hq he hstable hscale X hCorrupt
    let Xq : QData n d := fun i ↦ roundPoint (H : ℚ) (X i)
    let center : Vec d := ((H : ℝ)⁻¹) • μ
    let err := mainErrorConstant p.model * errorFactor p.model 2 p'.α
    have hCenter : ‖center‖ ≤ (p'.R : ℝ) := by
      have hi : ((H : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ hH1
      rw [show center = ((H : ℝ)⁻¹) • μ by rfl,
        norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (by simpa using mul_le_mul_of_nonneg_right hi (norm_nonneg μ) :
        ((H : ℝ)⁻¹) * ‖μ‖ ≤ ‖μ‖).trans hμ
    have hThreshold := (covarianceCall_threshold_le hp hm' hCR hDC).trans hSamples'
    have hCoin := hUtility Xq center hCenter hThreshold hMom
    have hErr := covarianceCall_error_le (H := H) hp hm'
    unfold roundedLaw
    rw [PMF.toOuterMeasure_map_apply]
    refine (measure_mono (μ := (lawOf A (mkInput p' 0 Xq)).toOuterMeasure)
      (t := {L | ¬ Hits L center err}) ?_).trans ?_
    · intro L hL hHit
      apply hL
      obtain ⟨y, hy, v, hv, herr⟩ := scaled_hits hH hHit
      exact ⟨y, hy, v, hv, herr.trans (by push_cast; exact hErr)⟩
    · have hβ : (p'.β : ℝ) = (p.β : ℝ) / 2 := by
        change ((p.β / 2 : ℚ) : ℝ) = (p.β : ℝ) / 2
        push_cast
        rfl
      rw [← hβ]
      exact hCoin

end ListDecoding
