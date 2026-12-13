module

public import ListDecoding.CovarianceParameters

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace ListDecoding

private theorem covarianceEntry_integrable {d : ℕ} {ν : Measure (Vec d)} {μ : Vec d}
    (h : Integrable (fun x ↦ ‖x - μ‖ ^ 2) ν) (i j : Fin d) :
    Integrable (fun x ↦ (x i - μ i) * (x j - μ j)) ν := by
  refine h.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul, sq]
  exact mul_le_mul (PiLp.norm_apply_le (x - μ) i) (PiLp.norm_apply_le (x - μ) j)
    (norm_nonneg _) (norm_nonneg _)

private theorem populationCovariance_direction {d : ℕ} {ν : Measure (Vec d)} {μ : Vec d}
    (h : Integrable (fun x ↦ ‖x - μ‖ ^ 2) ν) (v : Vec d) :
    ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (Cited.populationCovariance ν μ) v⟫ =
      ∫ x, ⟪v, x - μ⟫ ^ 2 ∂ν := by
  rw [Matrix.inner_toEuclideanCLM]
  simp only [dotProduct, Matrix.mulVec, Cited.populationCovariance,
    PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial,
    sq, Finset.mul_sum, Finset.sum_mul]
  simp only [← integral_const_mul, ← integral_mul_const]
  let f (i j : Fin d) (x : Vec d) := v i * (((x i - μ i) * (x j - μ j)) * v j)
  have hf (i j : Fin d) : Integrable (f i j) ν :=
    ((covarianceEntry_integrable h i j).mul_const _).const_mul _
  change (∑ i, ∑ j, ∫ x, f i j x ∂ν) = _
  conv_lhs =>
    arg 2
    intro i
    rw [← integral_finsetSum Finset.univ (fun j _ ↦ hf i j)]
  rw [← integral_finsetSum Finset.univ (fun i _ ↦ integrable_finsetSum Finset.univ
    fun j _ ↦ hf i j)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change (∑ i, ∑ j, v i * (((x i - μ i) * (x j - μ j)) * v j)) =
    ∑ i, ∑ j, (x j - μ j) * v j * ((x i - μ i) * v i)
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem populationCovariance_hermitian {d : ℕ} (ν : Measure (Vec d)) (μ : Vec d) :
    (Cited.populationCovariance ν μ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, Cited.populationCovariance]
  congr 1
  funext x
  ring

private theorem populationCovariance_psd {d : ℕ} {ν : Measure (Vec d)} {μ : Vec d}
    (h : Integrable (fun x ↦ ‖x - μ‖ ^ 2) ν) :
    (Cited.populationCovariance ν μ).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (populationCovariance_hermitian ν μ)
  intro v
  let w : Vec d := WithLp.toLp 2 v
  rw [star_trivial, ← Matrix.inner_toEuclideanCLM _ w w,
    populationCovariance_direction h w]
  exact integral_nonneg fun _ ↦ sq_nonneg _

private theorem covariance_opNorm_le_one {d : ℕ} {ν : Measure (Vec d)} {μ : Vec d}
    (h : unitCovariance ν μ) : ‖Cited.populationCovariance ν μ‖ ≤ 1 := by
  let cov := Cited.populationCovariance ν μ
  have hPSD : cov.PosSemidef := populationCovariance_psd h.1
  let hCov := hPSD.1
  have hEigen (i : Fin d) : hCov.eigenvalues i ≤ 1 := by
    let v := hCov.eigenvectorBasis i
    have hForm : hCov.eigenvalues i = ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) cov v⟫ := by
      rw [hCov.eigenvalues_eq i, Matrix.inner_toEuclideanCLM]
      simp [v]
    rw [hForm, populationCovariance_direction h.1]
    simpa [PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, v,
      OrthonormalBasis.norm_eq_one] using h.2 v
  change ‖cov‖ ≤ 1
  conv_lhs => rw [hCov.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
  simpa [RCLike.ofReal_real_eq_id, Real.norm_eq_abs, abs_of_nonneg (hPSD.eigenvalues_nonneg i)]
    using hEigen i

private theorem matrix_diagonal_le_opNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    A i i ≤ ‖A‖ := by
  let x : Vec d := WithLp.toLp 2 (Pi.single i 1)
  have hform : ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫ = A i i := by
    rw [Matrix.inner_toEuclideanCLM]
    change (Pi.single i 1 : Fin d → ℝ) ⬝ᵥ (A *ᵥ (Pi.single i 1 : Fin d → ℝ)) = _
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hx : ‖x‖ = 1 := by
    have hs : ‖x‖ ^ 2 = 1 := by simp [x]
    nlinarith [norm_nonneg x]
  have hv := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm x
  rw [Matrix.l2_opNorm_toEuclideanCLM, hx, mul_one] at hv
  calc
    _ = _ := hform.symm
    _ ≤ ‖x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A x‖ := real_inner_le_norm _ _
    _ ≤ _ := by simpa [hx] using hv

private theorem covariance_effectiveRank_le {d : ℕ} {ν : Measure (Vec d)} {μ : Vec d}
    (h : Integrable (fun x ↦ ‖x - μ‖ ^ 2) ν)
    (hq : 0 < ‖Cited.populationCovariance ν μ‖) :
    let r := (Cited.populationCovariance ν μ).trace / ‖Cited.populationCovariance ν μ‖
    0 ≤ r ∧ r ≤ d := by
  intro r
  have hPSD := populationCovariance_psd h
  refine ⟨div_nonneg hPSD.trace_nonneg hq.le, (div_le_iff₀ hq).mpr ?_⟩
  unfold Matrix.trace
  calc
    _ ≤ ∑ _ : Fin d, ‖Cited.populationCovariance ν μ‖ :=
      Finset.sum_le_sum fun i _ ↦ matrix_diagonal_le_opNorm _ i
    _ = _ := by simp [nsmul_eq_mul]

private theorem covariance_effectiveRank_log_le {r : ℝ} {d : ℕ} (hr : 0 ≤ r)
    (hrd : r ≤ d) (hd : 0 < d) : r * Real.log r ≤ (d : ℝ) * Real.log d := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  by_cases hr1 : 1 ≤ r
  · have hn := Real.log_nonneg hr1
    gcongr
  · have hn : Real.log r ≤ 0 := Real.log_nonpos hr (lt_of_not_ge hr1).le
    exact (mul_nonpos_of_nonneg_of_nonpos hr hn).trans
      (mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg hdR))

private theorem ae_eq_mean_of_covariance_zero {d : ℕ} {ν : Measure (Vec d)} {μ : Vec d}
    (h : Integrable (fun x ↦ ‖x - μ‖ ^ 2) ν)
    (hzero : ‖Cited.populationCovariance ν μ‖ = 0) : ∀ᵐ x ∂ν, x = μ := by
  have hCov := norm_eq_zero.mp hzero
  have hcoord (i : Fin d) : ∀ᵐ x ∂ν, x i = μ i := by
    have he := congrFun (congrFun hCov i) i
    change (∫ x, (x i - μ i) * (x i - μ i) ∂ν) = 0 at he
    have hf : 0 ≤ fun x : Vec d ↦ (x i - μ i) * (x i - μ i) :=
      fun x ↦ mul_self_nonneg _
    have hh := (integral_eq_zero_iff_of_nonneg hf (covarianceEntry_integrable h i i)).1 he
    filter_upwards [hh] with x hx
    change (x i - μ i) * (x i - μ i) = 0 at hx
    exact sub_eq_zero.mp ((mul_eq_zero.mp hx).elim id id)
  filter_upwards [ae_all_iff.mpr hcoord] with x hx
  exact PiLp.ext hx

private theorem stable_of_all_mean {n d : ℕ} {Y : Data n d} {μ : Vec d}
    (hn : 0 < n) (h : ∀ i, Y i = μ) : Cited.CovarianceStable Y Finset.univ μ 0 0 0 := by
  intro J _ hJ
  have hmass : (n : ℝ) ≤ J.card := by simpa using hJ
  have hcard : J.card = n := le_antisymm (by simpa using Finset.card_le_univ J) (by exact_mod_cast hmass)
  have hJn : (J.card : ℝ) ≠ 0 := by rw [hcard]; exact_mod_cast hn.ne'
  have hmean : Cited.subsetMean Y J = μ := by
    unfold Cited.subsetMean
    simp only [h, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    rw [inv_mul_cancel₀ hJn, one_smul]
  have hcov : Cited.empiricalCovariance Y J μ = 0 := by
    ext i j
    simp [Cited.empiricalCovariance, h]
  simp [hmean, hcov]

/-- Data with a large stable set and enough covariance slack for the public normalization. -/
def CovarianceGoodSample {n d H : ℕ} (p : Parameters) (μ : Vec d)
    (Y : Data (cleanSize p n) d) : Prop :=
  ∃ (I : Finset (Fin (cleanSize p n))) (q ε δ : ℝ),
    StableTrim p I ∧ 0 ≤ q ∧ 0 ≤ ε ∧ Cited.CovarianceStable Y I μ q ε δ ∧
      4 * (q + q * δ ^ 2 / ε) ≤ (H : ℝ) ^ 2

/-- The asserted covariance sampling event, with the clean draw's half of the failure budget. -/
theorem covariance_goodSample_of_stability (hDKP : Cited.DiakonikolasKanePensiaStability) :
    ∃ (D : ℝ) (H : ℕ), 2 ≤ D ∧ 0 < H ∧
      ∀ (p : Parameters) (n d : ℕ) (ν : Measure (Vec d)) [IsProbabilityMeasure ν] (μ : Vec d),
        p.Valid n d 2 → IsMean ν μ → unitCovariance ν μ → covarianceThreshold D p d ≤ n →
        sampleLaw ν (cleanSize p n) {Y | ¬ CovarianceGoodSample (H := H) p μ Y} ≤
          ENNReal.ofReal ((p.β : ℝ) / 2) := by
  obtain ⟨c, A, B, C, hc, hc4, hA, hAB, hC, hDKP⟩ := hDKP
  have hB := hA.trans_le hAB
  let θ := c / (2 * (B + 1))
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθBound : 2 * B * θ ≤ c := by
    dsimp [θ]
    have hp : 0 < 2 * (B + 1) := by positivity
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hp).mpr
    nlinarith
  let D := max (2 : ℝ) (2 / θ)
  let L := 1 + 9 * C ^ 2 / (2 * A)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨H, hH⟩ := exists_nat_gt (4 * L + 1)
  have hHPosR : (0 : ℝ) < H := by linarith
  have hHPos : 0 < H := by exact_mod_cast hHPosR
  have hHScale : 4 * L ≤ (H : ℝ) ^ 2 := by
    have hH1 : (1 : ℝ) ≤ H := by linarith
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ H - 1 by linarith) hHPosR.le]
  refine ⟨D, H, le_max_left _ _, hHPos, ?_⟩
  intro p n d ν _ μ hp hmean hcov hN
  have hp' := hp
  obtain ⟨hn, hd, _, _, ha, haOne, he, _, hb, hbHalf, hR, hcount⟩ := hp'
  let m := cleanSize p n
  let τ : ℝ := (p.β : ℝ) / 2
  let u : ℝ := match p.model with
    | .additive => 1
    | .strong => (p.α : ℝ)
  let e := θ * u
  have hα : (0 : ℝ) < p.α := by exact_mod_cast ha
  have hα1 : (p.α : ℝ) ≤ 1 := by exact_mod_cast haOne
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτhalf : τ ≤ 1 / 2 := by
    have hcast := (Rat.cast_le (K := ℝ)).mpr hbHalf
    push_cast at hcast
    dsimp [τ]
    linarith
  have hu : 0 < u := by dsimp [u]; split <;> positivity
  have hu1 : u ≤ 1 := by dsimp [u]; split <;> linarith
  have hePos : 0 < e := mul_pos hθ hu
  have hmTwo := covariance_count_of_samples hp (le_max_left _ _) hN
  have hm : 0 < m := by
    dsimp [m, cleanSize]
    split
    · omega
    · exact hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmu : u * (m : ℝ) = (p.α : ℝ) * n := by
    dsimp [u, m, cleanSize]
    split <;> simp_all
  let q := ‖Cited.populationCovariance ν μ‖
  have hq : 0 ≤ q := norm_nonneg _
  by_cases hz : q = 0
  · have hμ := ae_eq_mean_of_covariance_zero hcov.1 hz
    have heq : ∀ᵐ Y ∂sampleLaw ν m, ∀ i, Y i = μ := by
      apply ae_all_iff.mpr
      intro i
      exact (measurePreserving_eval (fun _ : Fin m ↦ ν) i).quasiMeasurePreserving.ae hμ
    have hGood : ∀ᵐ Y ∂sampleLaw ν m, CovarianceGoodSample (H := H) p μ Y := by
      filter_upwards [heq] with Y hY
      refine ⟨Finset.univ, 0, 0, 0, ?_, le_rfl, le_rfl, stable_of_all_mean hm hY, by simp⟩
      unfold StableTrim
      simp only [Finset.card_univ, Fintype.card_fin]
      cases hc : p.model
      · simpa [cleanSize, hc] using Nat.div_le_self (inlierCount p.α n) 2
      · simp [cleanSize, hc]
    have hzero := ae_iff.mp hGood
    exact hzero.le.trans (by positivity)
  have hqPos : 0 < q := lt_of_le_of_ne hq (Ne.symm hz)
  have hq1 : q ≤ 1 := covariance_opNorm_le_one hcov
  let r := (Cited.populationCovariance ν μ).trace / q
  obtain ⟨hr, hrd⟩ := covariance_effectiveRank_le hcov.1 hqPos
  have hRank := covariance_effectiveRank_log_le hr hrd hd
  have hBlog : 0 ≤ Real.log (1 / τ) := Real.log_nonneg (by
    apply (le_div_iff₀ hτ).mpr
    linarith)
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hαeps : (0 : ℝ) < p.ε := by exact_mod_cast he
  have hR' : (1 : ℝ) ≤ p.R := by exact_mod_cast (show (1 : ℚ) ≤ p.R by linarith)
  have hlogR := Real.log_nonneg hR'
  have hLogBound : (d : ℝ) * Real.log d + Real.log (1 / τ) ≤ e * (m : ℝ) := by
    have hNonpriv : (2 / θ) * publicLog p d ^ 2 * ((d : ℝ) / (p.α : ℝ)) ≤ n := by
      refine le_trans ?_ hN
      unfold covarianceThreshold
      have h1 : (2 / θ) * publicLog p d ^ 2 ≤ D * publicLog p d ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
      calc
        _ ≤ D * publicLog p d ^ 2 * (d / (p.α : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    have hProd := mul_le_mul_of_nonneg_left hNonpriv (show 0 ≤ θ * (p.α : ℝ) by positivity)
    have heq : (θ * (p.α : ℝ)) *
      ((2 / θ) * publicLog p d ^ 2 * ((d : ℝ) / (p.α : ℝ))) =
        2 * (d : ℝ) * publicLog p d ^ 2 := by field_simp
    rw [heq] at hProd
    have hB := covariance_sampling_log_le hp
    push_cast at hB
    exact hB.trans (hProd.trans_eq (by dsimp [e]; rw [mul_assoc, mul_assoc, hmu]))
  have hlogRatio : Real.log (1 / τ) / (m : ℝ) ≤ e := by
    apply (div_le_iff₀ hmR).mpr
    exact (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg hdR))).trans hLogBound
  have hrRatio : r * Real.log r / (m : ℝ) ≤ e := by
    apply (div_le_iff₀ hmR).mpr
    exact (hRank.trans (le_add_of_nonneg_right hBlog)).trans hLogBound
  let a := Real.log (1 / τ) / (m : ℝ) + e
  have haLow : e ≤ a := le_add_of_nonneg_left (div_nonneg hBlog hmR.le)
  have haUp : a ≤ 2 * e := by dsimp [a]; linarith
  have hBau : B * a ≤ c * u := calc
    _ ≤ B * (2 * e) := mul_le_mul_of_nonneg_left haUp hB.le
    _ = (2 * B * θ) * u := by dsimp [e]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hθBound hu.le
  have hBac : B * a ≤ c := hBau.trans (by
    simpa using mul_le_mul_of_nonneg_left hu1 hc.le)
  obtain ⟨e', δ, hel, heu, hdlo, hdup, hbad⟩ :=
    hDKP d m ν μ e τ hm hePos hτ hτhalf hcov.1 hmean.2 hqPos hBac
  have hel' : A * e ≤ e' :=
    (mul_le_mul_of_nonneg_left haLow hA.le).trans hel
  have he'p : 0 < e' := (mul_pos hA hePos).trans_le hel'
  have hδ : 0 ≤ δ := le_trans (by positivity) hdlo
  have hδb : δ ≤ 3 * C * Real.sqrt e := calc
    _ ≤ C * (Real.sqrt e + Real.sqrt e + Real.sqrt e) := by
      exact hdup.trans (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add_left (Real.sqrt_le_sqrt hrRatio) _) (Real.sqrt_le_sqrt hlogRatio))
        hC.le)
    _ = _ := by ring
  have hδsq : δ ^ 2 ≤ 9 * C ^ 2 * e := calc
    _ ≤ (3 * C * Real.sqrt e) ^ 2 := pow_le_pow_left₀ hδ hδb 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hePos.le]; ring
  have hratio : δ ^ 2 / (2 * e') ≤ 9 * C ^ 2 / (2 * A) := calc
    _ ≤ (9 * C ^ 2 * e) / (2 * A * e) := by
      apply div_le_div₀ (by positivity) hδsq (by positivity)
      linarith
    _ = _ := by field_simp
  have hbound : q + q * δ ^ 2 / (2 * e') ≤ L := by
    rw [mul_div_assoc]
    apply add_le_add hq1
    calc
      _ ≤ q * (9 * C ^ 2 / (2 * A)) := mul_le_mul_of_nonneg_left hratio hq
      _ ≤ _ := by simpa only [one_mul] using (mul_le_mul_of_nonneg_right hq1 (by positivity :
        0 ≤ 9 * C ^ 2 / (2 * A)))
  have hscale : 4 * (q + q * δ ^ 2 / (2 * e')) ≤ (H : ℝ) ^ 2 := by
    exact (mul_le_mul_of_nonneg_left hbound (by norm_num)).trans hHScale
  have htrim : match p.model with
      | .additive => e' ≤ 1 / 2
      | .strong => e' * (n : ℝ) ≤ (inlierCount p.α n : ℝ) / 2 := by
    have huu := heu.trans hBau
    cases hmodel : p.model
    · simp [u, hmodel] at huu
      linarith
    · simp [u, hmodel] at huu
      have hhalf : e' ≤ (p.α : ℝ) / 2 :=
        huu.trans (by nlinarith [mul_le_mul_of_nonneg_right (show c ≤ 1 / 2 by linarith) hα.le])
      calc
        _ ≤ ((p.α : ℝ) / 2) * (n : ℝ) := mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg _)
        _ = _ := by rw [hcount]; ring
  refine (measure_mono ?_).trans hbad
  intro Y hY hGood
  apply hY
  obtain ⟨I, hi₁, hi₂⟩ := hGood
  exact ⟨I, q, 2 * e', δ, stableTrim_of_card p I htrim hi₁, hq, by positivity, hi₂, hscale⟩

end ListDecoding
