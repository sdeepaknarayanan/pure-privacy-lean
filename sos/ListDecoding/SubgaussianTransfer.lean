module

public import ListDecoding.SamplingTransfer
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The sub-Gaussian extension of Corollary 11.9

The independent samples are normalized through a bijective measurable change of
units. The rounded rational program and its resources are the ones in Corollary A.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset MvPolynomial SoS
open scoped ENNReal RealInnerProductSpace

namespace ListDecoding

noncomputable section

/-- The public dyadic scale rounds a positive real upward by at most a factor of two. -/
theorem dyadicCeil_bounds {a : ℝ} (ha : 0 < a) :
    a ≤ (dyadicCeil a : ℝ) ∧ (dyadicCeil a : ℝ) ≤ 2 * a := by
  let u := Real.log a / Real.log 2
  let z := (⌈u⌉ : ℤ)
  have hcast : (dyadicCeil a : ℝ) = (2 : ℝ) ^ z := by
    norm_num [dyadicCeil, z, u, Rat.cast_zpow]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo : u ≤ (z : ℝ) := Int.le_ceil u
  have hhi : (z : ℝ) < u + 1 := Int.ceil_lt_add_one u
  rw [hcast]
  refine ⟨(Real.le_zpow_iff_log_le ha (by norm_num)).2 ?_, ?_⟩
  · change Real.log a / Real.log 2 ≤ (z : ℝ) at hlo
    exact (div_le_iff₀ hlog2).mp hlo
  · apply (Real.zpow_le_iff_le_log (by norm_num : (0 : ℝ) < 2) (by positivity)).2
    rw [Real.log_mul (by norm_num) ha.ne']
    have h : (z : ℝ) - 1 ≤ Real.log a / Real.log 2 := by
      change (z : ℝ) < Real.log a / Real.log 2 + 1 at hhi
      linarith
    have hh := (le_div_iff₀ hlog2).mp h
    linarith

private theorem subGaussian_norm_integrable {d s : ℕ} {ν : Measure (Vec d)} {μ : Vec d}
    {K : ℝ} (hd : 0 < d) (hs : 1 ≤ s) (h : IsSubGaussian ν μ K) :
    Integrable (fun x ↦ ‖x - μ‖ ^ s) ν := by
  have hcoord (i : Fin d) : Integrable (fun x ↦ |(x - μ) i| ^ s) ν := by
    let v := EuclideanSpace.single i (1 : ℝ)
    have hh := (h.2 s hs v).1
    have heq (x : Vec d) : (∑ j, (x - μ) j * v j) = (x - μ) i := by
      have he : (∑ j, (x - μ) j * v j) = ⟪v, x - μ⟫ := by
        simp [PiLp.inner_apply, RCLike.inner_apply]
      rw [he, EuclideanSpace.inner_single_left]
      simp
    refine hh.congr (ae_of_all _ fun x ↦ ?_)
    change |∑ j, (x - μ) j * v j| ^ s = |(x - μ) i| ^ s
    rw [heq]
  have hg := (integrable_finsetSum Finset.univ (fun i _ ↦ hcoord i)).const_mul ((d : ℝ) ^ s)
  refine hg.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  let y := x - μ
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d))
    (fun j ↦ |y j|) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsq : ‖y‖ ^ 2 ≤ ((d : ℝ) * |y i|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow]
    calc
      _ ≤ ∑ _j : Fin d, |y i| ^ 2 := Finset.sum_le_sum fun j hj ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hi j hj) _
      _ = (d : ℝ) * |y i| ^ 2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((d : ℝ) - 1)]) (sq_nonneg _)
  have hnorm : ‖y‖ ≤ (d : ℝ) * |y i| :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  change ‖‖y‖ ^ s‖ ≤ (d : ℝ) ^ s * ∑ j : Fin d, |y j| ^ s
  rw [norm_pow, norm_norm]
  calc
    _ ≤ ((d : ℝ) * |y i|) ^ s := pow_le_pow_left₀ (norm_nonneg _) hnorm _
    _ = (d : ℝ) ^ s * |y i| ^ s := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ ↦ pow_nonneg (abs_nonneg (y j)) _) (Finset.mem_univ i))
      (by positivity)

private theorem integral_scaled_mean {d : ℕ} {ν : Measure (Vec d)} {μ : Vec d}
    (c : ℝ) (h : IsMean ν μ) :
    IsMean (ν.map (fun x : Vec d ↦ c • x)) (c • μ) := by
  let f : Vec d → Vec d := fun x ↦ c • x
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hmap : Integrable (fun x : Vec d ↦ x) (ν.map f) := by
    apply (integrable_map_measure (by fun_prop) hf.aemeasurable).2
    exact h.1.smul c
  refine ⟨hmap, ?_⟩
  rw [integral_map hf.aemeasurable (by fun_prop)]
  change (∫ x : Vec d, c • x ∂ν) = c • μ
  rw [integral_smul, h.2]

private theorem integrable_scaled_norm {d s : ℕ} {ν : Measure (Vec d)} {μ : Vec d}
    (c : ℝ) (h : Integrable (fun x ↦ ‖x - μ‖ ^ s) ν) :
    Integrable (fun x ↦ ‖x - c • μ‖ ^ s) (ν.map (fun x : Vec d ↦ c • x)) := by
  apply (integrable_map_measure (by fun_prop) (by fun_prop)).2
  change Integrable (fun x ↦ ‖c • x - c • μ‖ ^ s) ν
  simpa only [← smul_sub, norm_smul, mul_pow] using h.const_mul (‖c‖ ^ s)

private theorem populationMoment_scaled {d s : ℕ} {ν : Measure (Vec d)} {μ : Vec d}
    (c : ℝ) (h : Integrable (fun x ↦ ‖x - μ‖ ^ s) ν) :
    populationMoment (ν.map (fun x : Vec d ↦ c • x)) (c • μ) s =
      C (c ^ s) * populationMoment ν μ s := by
  apply MvPolynomial.funext
  intro v
  let w : Vec d := WithLp.toLp 2 v
  change eval (fun j ↦ w j) _ = _
  rw [map_mul, eval_C, eval_populationMoment _ _ (integrable_scaled_norm c h),
    eval_populationMoment _ _ h, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [← smul_sub, real_inner_smul_right, mul_pow]
  rw [integral_const_mul]

private theorem normPower_totalDegree_le {d s : ℕ} : (normPower d s).totalDegree ≤ s := by
  exact (totalDegree_pow_le_of_le _ (totalDegree_finsetSum_le fun i _ ↦
    (totalDegree_X_pow i 2).le)).trans (by omega)

private theorem certifiablyBoundedMoments_normalize
    (hD : Cited.DiakonikolasHopkinsPensiaTiegelCertifiability) :
    ∃ Cscale : ℚ, 1 ≤ Cscale ∧
      ∀ {d t : ℕ} {ν : Measure (Vec d)} [IsProbabilityMeasure ν] {μ : Vec d} {K : ℝ},
        0 < d → IsMean ν μ → IsSubGaussian ν μ K →
        ∀ S : ℚ, (Cscale : ℝ) * K ≤ (S : ℝ) →
        CertifiablyBoundedMoments (ν.map (fun x : Vec d ↦ (S : ℝ)⁻¹ • x))
          ((S : ℝ)⁻¹ • μ) t := by
  obtain ⟨C0, hC, hcert⟩ := hD
  obtain ⟨Cscale, hCS⟩ := exists_rat_gt (max 1 C0)
  have hCS1 : (1 : ℝ) ≤ Cscale := (le_max_left _ _).trans hCS.le
  refine ⟨Cscale, by exact_mod_cast hCS1, ?_⟩
  intro d t ν _ μ K hd hμ hSG S hS s hs heven hst
  have hK := hSG.1
  have hSpos : (0 : ℝ) < S := (by positivity : 0 < (Cscale : ℝ) * K).trans_le hS
  let c := (S : ℝ)⁻¹
  have hc : 0 ≤ c := by positivity
  have hint := subGaussian_norm_integrable hd (show 1 ≤ s by omega) hSG
  refine ⟨integrable_scaled_norm c hint, ?_⟩
  obtain ⟨q, Z, hproof⟩ := hcert d ν μ K hμ.2 hSG s hs heven
  let a := (C0 * K * Real.sqrt s) ^ s
  let b := (s : ℝ) ^ (s / 2)
  have hroot : Real.sqrt s ^ s = b := by
    have hs' : s = 2 * (s / 2) := by
      obtain ⟨k, rfl⟩ := heven
      omega
    change Real.sqrt s ^ s = (s : ℝ) ^ (s / 2)
    conv_lhs => rw [hs']
    rw [pow_mul, Real.sq_sqrt (by positivity)]
    exact congrArg (fun v : ℕ ↦ (v : ℝ) ^ (s / 2)) hs'.symm
  have hCKS : C0 * K ≤ (S : ℝ) :=
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hCS.le) hK.le).trans hS
  have hnormone : c * (C0 * K) ≤ 1 := by
    change (S : ℝ)⁻¹ * (C0 * K) ≤ 1
    rw [← div_eq_inv_mul, div_le_iff₀ hSpos, one_mul]
    exact hCKS
  have hle : c ^ s * a ≤ b := by
    rw [← hroot]
    change c ^ s * (C0 * K * Real.sqrt s) ^ s ≤ Real.sqrt s ^ s
    rw [← mul_pow, ← mul_assoc]
    exact pow_le_pow_left₀ (by positivity)
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hnormone (Real.sqrt_nonneg _)) _
  let slack : Poly d := C (b - c ^ s * a) * normPower d s
  have hslack : IsSumSq slack :=
    isSumSq_C_mul (sub_nonneg.mpr hle)
      ((IsSumSq.sum_sq Finset.univ (fun i : Fin d ↦ (X i : Poly d))).pow _)
  have hdeg : slack.totalDegree ≤ s :=
    (totalDegree_C_mul_le _ _).trans normPower_totalDegree_le
  let hSlack : Derives (∅ : System (Fin d)) s q (coeffNorm1 slack) slack :=
    Derives.of_isSumSq _ hslack hdeg le_rfl
  refine ⟨q, c ^ s * Z + coeffNorm1 slack, ((hproof.C_mul (pow_nonneg hc _)).add hSlack).congr ?_⟩
  rw [populationMoment_scaled c hint]
  change C (c ^ s) * (C a * normPower d s - populationMoment ν μ s) +
    C (b - c ^ s * a) * normPower d s =
      C b * normPower d s - C (c ^ s) * populationMoment ν μ s
  simp only [mul_sub, ← mul_assoc, ← C_mul, map_sub, sub_mul]
  ring

private noncomputable def normalize {d : ℕ} (S : ℚ) (x : Vec d) : Vec d :=
  (S : ℝ)⁻¹ • x

private noncomputable def normalizeData {m d : ℕ} (S : ℚ) (X : Data m d) : Data m d :=
  fun i ↦ normalize S (X i)

private theorem normalizeData_sampleLaw {d m : ℕ} (ν : Measure (Vec d))
    [IsProbabilityMeasure ν] {S : ℚ} (hS : (0 : ℝ) < S) (E : Set (Data m d)) :
    sampleLaw (ν.map (normalize S)) m E = sampleLaw ν m (normalizeData S ⁻¹' E) := by
  let e : Vec d ≃ᵐ Vec d :=
    (Homeomorph.smulOfNeZero (S : ℝ)⁻¹ (inv_ne_zero hS.ne')).toMeasurableEquiv
  let F : Data m d ≃ᵐ Data m d := MeasurableEquiv.piCongrRight fun _ ↦ e
  have he : (e : Vec d → Vec d) = normalize S := rfl
  have hF : (F : Data m d → Data m d) = normalizeData S := rfl
  have : IsProbabilityMeasure (ν.map (normalize S)) :=
    (Measure.isProbabilityMeasure_map_iff
      (he ▸ e.measurable.aemeasurable)).mpr inferInstance
  have hmap : (sampleLaw ν m).map (normalizeData S) = sampleLaw (ν.map (normalize S)) m := by
    unfold sampleLaw normalizeData
    exact Measure.pi_map_pi (fun _ ↦ he ▸ e.measurable.aemeasurable)
  rw [← hmap, ← hF]
  exact F.map_apply E

private theorem corrupts_normalize {p : Parameters} {n d : ℕ} {Y : Data (cleanSize p n) d}
    {X : Data n d} (S : ℚ) (h : Corrupts p Y X) :
    Corrupts p (normalizeData S Y) (normalizeData S X) := by
  cases p with
  | mk model t α ε β R =>
    cases model with
    | additive =>
      change ∃ f : Fin (inlierCount α n) ↪ Fin n, ∀ i, X (f i) = Y i at h
      obtain ⟨f, hf⟩ := h
      exact ⟨f, fun i ↦ congrArg (normalize S) (hf i)⟩
    | strong =>
      change AgreesOn (inlierCount α n) X Y at h
      obtain ⟨I, hcard, hI⟩ := h
      exact ⟨I, hcard, fun i hi ↦ congrArg (normalize S) (hI i hi)⟩

private theorem roundPoint_normalize {d : ℕ} {S : ℚ} (hS : (0 : ℝ) < S) (x : Vec d) :
    roundPoint 2 (normalize S x) = roundPoint (2 * S) x := by
  funext j
  have h : ((S : ℝ)⁻¹ * x j) / 2 = x j / (2 * (S : ℝ)) := by
    field_simp [hS.ne']
  simp only [roundPoint, normalize, PiLp.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_ofNat, h]

private noncomputable def scaleOutputs (S : ℚ) : Output → Output :=
  List.map (List.map (S * ·))

private theorem roundedLaw_normalize {n d : ℕ} (A : Program) (p : Parameters)
    {S : ℚ} (hS : (0 : ℝ) < S) (X : Data n d) :
    roundedLaw A p (2 * S) X = (roundedLaw A p 2 (normalizeData S X)).map (scaleOutputs S) := by
  unfold roundedLaw
  rw [PMF.map_comp]
  have he : (fun i ↦ roundPoint 2 (normalizeData S X i)) =
      (fun i ↦ roundPoint (2 * S) (X i)) := funext fun i ↦ roundPoint_normalize hS (X i)
  rw [he]
  congr 1
  funext L
  simp only [scaleOutputs, Function.comp_apply, List.map_map]
  congr 1
  funext row
  simp only [Function.comp_apply, List.map_map]
  congr 1
  funext x
  simp only [Function.comp_apply]
  ring

private theorem normalize_injective {d : ℕ} {S : ℚ} (hS : (0 : ℝ) < S) :
    Function.Injective (normalize (d := d) S) := by
  intro x y he
  dsimp [normalize] at he
  have h := congrArg (fun z : Vec d ↦ (S : ℝ) • z) he
  simpa only [smul_smul, mul_inv_cancel₀ hS.ne', one_smul] using h

private theorem normalized_roundedLaw_privateLists {n d : ℕ} (A : Program) (p : Parameters)
    {S : ℚ} (hS : (0 : ℝ) < S) {cap : ℝ}
    (h : PrivateLists (fun X : Data n d ↦ roundedLaw A p 2 X) d p.ε cap) :
    PrivateLists (fun X : Data n d ↦ roundedLaw A p (2 * S) X) d p.ε cap := by
  have hpre := h.1.comp (normalizeData (m := n) (d := d) S)
    (Adj' := Replacement) (fun ⦃X X'⦄ hXY ↦ by
      obtain ⟨j, hj, hRest⟩ := hXY
      exact ⟨j, fun he ↦ hj (normalize_injective hS he),
        fun i hi ↦ congrArg (normalize S) (hRest i hi)⟩)
  have hpost := hpre.map (scaleOutputs S)
  refine ⟨?_, ?_⟩
  · simpa only [roundedLaw_normalize A p hS, Function.comp_apply] using hpost
  intro X L hL
  change L ∈ (roundedLaw A p (2 * S) X).support at hL
  rw [roundedLaw_normalize A p hS] at hL
  obtain ⟨L₀, hL₀, rfl⟩ := (PMF.mem_support_map_iff (scaleOutputs S) _ L).mp hL
  obtain ⟨hSize, hOut⟩ := h.2 (normalizeData S X) L₀ hL₀
  refine ⟨by simpa [scaleOutputs] using hSize, ?_⟩
  intro y hy
  change y ∈ L₀.map (List.map (S * ·)) at hy
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  simpa using hOut z hz

private theorem scaled_hits {d : ℕ} {L : Output} {μ : Vec d} {S : ℚ} {err : ℝ}
    (hS : (0 : ℝ) < S) (h : Hits L (normalize S μ) err) :
    Hits (scaleOutputs S L) μ ((S : ℝ) * err) := by
  obtain ⟨y, hy, v, rfl, hv⟩ := h
  let w : QPoint d := fun i ↦ S * v i
  have hw : ofRat w = (S : ℝ) • ofRat v := by
    apply PiLp.ext
    intro i
    simp [ofRat, w, PiLp.smul_apply]
  refine ⟨(List.ofFn v).map (S * ·), List.mem_map_of_mem hy, w, List.ofFn_comp' v _, ?_⟩
  have hdiff : ofRat w - μ = (S : ℝ) • (ofRat v - normalize S μ) := by
    rw [hw, smul_sub, normalize, smul_smul, mul_inv_cancel₀ hS.ne', one_smul]
  rw [hdiff, norm_smul, Real.norm_of_nonneg hS.le]
  exact mul_le_mul_of_nonneg_left hv hS.le

private theorem StatisticalGuarantee.undo_normalize {n d : ℕ} {p : Parameters}
    {ν : Measure (Vec d)} [IsProbabilityMeasure ν] {μ : Vec d}
    (A : Program) {S : ℚ} (hS : (0 : ℝ) < S) {err sf cf : ℝ}
    (h : StatisticalGuarantee p (ν.map (normalize S)) (normalize S μ)
      (fun X : Data n d ↦ roundedLaw A p 2 X) err sf cf) :
    StatisticalGuarantee p ν μ (fun X : Data n d ↦ roundedLaw A p (2 * S) X)
      ((S : ℝ) * err) sf cf := by
  unfold StatisticalGuarantee at h ⊢
  rw [normalizeData_sampleLaw ν hS] at h
  apply (measure_mono ?_).trans h
  intro Y hY hGood
  apply hY
  intro X hCor
  change (roundedLaw A p (2 * S) X).toOuterMeasure
    {L | ¬ Hits L μ ((S : ℝ) * err)} ≤ ENNReal.ofReal cf
  rw [roundedLaw_normalize A p hS, PMF.toOuterMeasure_map_apply]
  -- A bad event in the original units pulls back to a bad event in the normalized units.
  refine (measure_mono ?_).trans (hGood (normalizeData S X) (corrupts_normalize S hCor))
  intro L hL hHit
  exact hL (scaled_hits hS hHit)

/-- Corollary D, with exactly the dyadic scale and sample bound in the statement. -/
theorem corollaryD_of_A (hA : CorollaryA)
    (hD : Cited.DiakonikolasHopkinsPensiaTiegelCertifiability) : CorollaryD := by
  obtain ⟨C, dMin, A, hC, hRun, hA⟩ := hA
  obtain ⟨Cscale, hCscale, hnormMoments⟩ := certifiablyBoundedMoments_normalize hD
  refine ⟨C, 20000 * Cscale, Cscale, dMin, A, hC, ?_, hCscale, hRun, ?_⟩
  · positivity
  intro p n d ν _ μ K hValid hHalf hT hd hDMin hMean hSG S hμ
  have hK := hSG.1
  have hCscale' : (1 : ℝ) ≤ Cscale := by exact_mod_cast hCscale
  have hCs0 : (0 : ℝ) < Cscale := by linarith
  obtain ⟨hSlo, hShi⟩ := dyadicCeil_bounds (mul_pos hCs0 hK)
  change (Cscale : ℝ) * K ≤ (S : ℝ) at hSlo
  change (S : ℝ) ≤ 2 * ((Cscale : ℝ) * K) at hShi
  have hS : (0 : ℝ) < S := (mul_pos hCs0 hK).trans_le hSlo
  have hNorm : ‖normalize S μ‖ ≤ (p.R : ℝ) := by
    rw [normalize, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hS.le),
      ← div_eq_inv_mul, div_le_iff₀ hS]
    simpa only [mul_comm] using hμ
  have (ν' : Measure (Vec d)) (h : ν' = ν.map (normalize S)) : IsProbabilityMeasure ν' := by
    rw [h]
    exact (Measure.isProbabilityMeasure_map_iff (by unfold normalize; fun_prop)).mpr inferInstance
  let ν' := ν.map (normalize S)
  have : IsProbabilityMeasure ν' := this ν' rfl
  have hPow : ∃ j : ℕ, 2 ≤ j ∧ p.t = 2 ^ j := hT ▸ gaussianDegree_power p.α
  have hMean' : IsMean ν' (normalize S μ) := integral_scaled_mean _ hMean
  have hMoments' : CertifiablyBoundedMoments ν' (normalize S μ) (10 * p.t) :=
    hnormMoments (by omega) hMean hSG S hSlo
  obtain ⟨hpriv, hutil⟩ := hA p n d ν' (normalize S μ) hValid hPow hDMin hMean' hNorm hMoments'
  refine ⟨normalized_roundedLaw_privateLists A p hS hpriv, ?_⟩
  intro hSize
  have hC' : (0 : ℝ) ≤ C := by exact_mod_cast hC.le
  obtain ⟨hEmp, hMain⟩ := gaussianThreshold_implies hC' hValid hd hSize
  have hOrig := (hutil hEmp hMain).undo_normalize A hS
  refine hOrig.mono_error ?_
  have hα : 0 < p.α := hValid.2.2.2.2.1
  let L := Real.sqrt (Real.log (1 / (p.α : ℝ)))
  have he := gaussianDegree_error_le p.model p.α hα hHalf
  rw [← hT] at he
  change (S : ℝ) * (2 * mainErrorConstant p.model * errorFactor p.model p.t p.α + 1) ≤
    (((20000 * Cscale : ℚ) : ℝ) * K * L)
  calc
    _ ≤ (S : ℝ) * (10000 * L) := mul_le_mul_of_nonneg_left he hS.le
    _ ≤ (2 * ((Cscale : ℝ) * K)) * (10000 * L) :=
      mul_le_mul_of_nonneg_right hShi (by dsimp [L]; positivity)
    _ = _ := by push_cast; ring

end

end ListDecoding
