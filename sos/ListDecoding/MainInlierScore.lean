module

public import ListDecoding.MainInlierGeometry
public import ListDecoding.MainInlierBounds

/-! The initial exact score witness for either contamination model. -/

@[expose] public section

namespace ListDecoding

open MvPolynomial SoS SoS.Solver Matrix Finset RawCertificate
open scoped BigOperators

noncomputable section

private theorem finiteCovariance_ge_two (p : Parameters) (hα : (0 : ℝ) < p.α)
    (hα₁ : (p.α : ℝ) ≤ 1) (ht : 2 ≤ p.t) : (2 : ℝ) ≤ finiteCovarianceBound p := by
  cases h : p.model
  · simp [finiteCovarianceBound, h]
  · have hh := (finiteCovarianceBound_limits hα hα₁ ht).2.2.2.1
    simpa [finiteUtilityVariance, h, show Model.strong ≠ Model.additive by decide] using hh

private theorem chooseFiniteGramScale_ge (c : FiniteConstants) (p : Parameters) (n d T ell : ℕ) :
    (finiteModelMomentPower p : ℝ) * ((d + p.t : ℕ) : ℝ) ^ (p.t / 2) ≤
      ((chooseFiniteParameters c p n d T ell).certificate.momentGramScale : ℝ) := by
  let W := (p.t : ℝ) ^ (p.t / 2) * ((d + p.t : ℕ) : ℝ) ^ (p.t / 2)
  have hScale : ((chooseFiniteParameters c p n d T ell).certificate.momentGramScale : ℝ) =
      W * (if p.model = .additive then 1 else (⌈p.α⁻¹⌉₊ : ℝ)) := by
    change (((((d + p.t : ℕ) : ℚ) ^ (p.t / 2) * (p.t : ℚ) ^ (p.t / 2) *
      ((if p.model = .additive then 1 else ⌈p.α⁻¹⌉₊ : ℕ) : ℚ)) : ℚ) : ℝ) = _
    unfold W
    by_cases h : p.model = .additive <;> simp only [h, ite_true, ite_false] <;> push_cast <;> ring
  have hExact : (finiteModelMomentPower p : ℝ) * ((d + p.t : ℕ) : ℝ) ^ (p.t / 2) =
      W * (if p.model = .additive then 1 else (p.α : ℝ)⁻¹) := by
    unfold W finiteModelMomentPower
    by_cases h : p.model = .additive <;> simp only [h, ite_true, ite_false] <;> push_cast <;> ring
  rw [hExact, hScale]
  apply mul_le_mul_of_nonneg_left _ (by unfold W; positivity)
  split
  · exact le_rfl
  · exact_mod_cast (Nat.le_ceil (p.α⁻¹))

private theorem dyadicPowerUpper_one_ge {x : ℚ} (hx : 0 < x) : x ≤ dyadicPowerUpper 1 x := by
  have hf := (rationalPowerFloor_spec (by decide : 0 < 1) hx).2.2
  unfold dyadicPowerUpper
  dsimp only
  split
  · rename_i h
    simpa only [pow_one] using h
  · simpa only [pow_one] using hf.le

private theorem chooseFiniteMomentRadius_sq_ge (c : FiniteConstants) (p : Parameters) (n d T ell : ℕ)
    (hn : 0 < n) (hd : 0 < d) (hR : 1 ≤ p.R) (hκ : 2 ≤ finiteCovarianceBound p) (hEven : Even p.t) :
    let a : Layout := ⟨n, d, p.t⟩
    let cfg := (chooseFiniteParameters c p n d T ell).certificate
    let B := 8 * (finiteCovarianceBound p : ℝ) * (d : ℝ) * (n : ℝ) * (p.R : ℝ) ^ 2
    (((a.size + 1 : ℕ) : ℝ) * B) ^ cfg.degree ≤ (cfg.momentRadius : ℝ) ^ 2 := by
  intro a cfg B
  let D := c.degreeMultiplier * p.t
  let q : ℚ := if p.model = .additive then 16 * (d : ℚ) * n * p.R ^ 2
    else 8 * finiteCovarianceBound p * (d : ℚ) * n * p.R ^ 2
  have hq : 0 < q := by unfold q; split <;> positivity
  have hEq : (q : ℝ) = B := by
    unfold q B
    cases h : p.model
    · simp only [h, ite_true, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat,
        finiteCovarianceBound]
      norm_num
    · simp only [show Model.strong ≠ Model.additive by decide, ite_false, Rat.cast_mul,
        Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat]
  let value : ℚ := ((a.size + 1 : ℕ) : ℚ) ^ (D / 2) * q ^ (D / 2)
  have hvalue : 0 < value := by unfold value; positivity
  have hRadius : (value : ℝ) ≤ (cfg.momentRadius : ℝ) := by
    exact_mod_cast (dyadicPowerUpper_one_ge hvalue)
  have hval : (value : ℝ) = ((((a.size + 1 : ℕ) : ℝ) * B) ^ (D / 2)) := by
    unfold value
    rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_pow, Rat.cast_natCast, hEq]
    exact (mul_pow _ _ _).symm
  have he : Even D := by obtain ⟨x, hx⟩ := hEven; exact ⟨c.degreeMultiplier * x, by unfold D; rw [hx, Nat.mul_add]⟩
  have hD : 2 * (D / 2) = D := by obtain ⟨x, hx⟩ := he; omega
  have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ value by exact_mod_cast hvalue.le) hRadius 2
  rw [hval, ← pow_mul, Nat.mul_comm (D / 2) 2, hD] at h
  exact h

/-- At the true mean's sketch, and throughout its tolerance neighborhood,
there is an exact inlier witness with and without numerical slack. -/
theorem chooseFiniteInitialScoreCertificate (c : FiniteConstants) (p : Parameters) (n d T ell : ℕ)
    (hv : p.Valid n d 1) (hMass : 1 ≤ (p.α : ℝ) * (n : ℝ))
    (X : QData n d) (μ : Vec d) (hμ : ‖μ‖ ≤ (p.R : ℝ))
    (hMoments : InputMoments p.model (inlierCount p.α n) p.t (fun i => ofRat (X i)) μ)
    {q r : ℕ} (Z : Fin q → ℕ → ℕ → ℚ)
    (hRIP : MaxCut.RIP (fun (l : Fin q) (i j : Fin d) => (Z l i j : ℝ)) r (1 / 10)) (hr : 1 ≤ r) :
    let cfg := (chooseFiniteParameters c p n d T ell).certificate
    let θ₀ := MaxCut.sketch (fun (l : Fin q) (i j : Fin d) => (Z l i j : ℝ))
      (vecMulVec (fun i => μ i) (fun i => μ i))
    ∃ (I : Finset (Fin n)) (L : SelectionPoly n cfg.layout.Auxiliary →ₗ[ℝ] ℝ),
      I.card = inlierCount p.α n ∧
      MomentBound (fun i => ofRat (X i)) I μ p.t (finiteModelMomentPower p) ∧
      (∀ i : Fin n, L (MvPolynomial.X (.inl i)) = decoderIndicator I i) ∧
      (rawCertificateSystem cfg Z).sketch L = θ₀ ∧
      ∀ (level threshold : ℝ) (θ : Vec q), level ≤ (cfg.inliers : ℝ) →
        (cfg.inliers : ℝ) / 16 ≤ threshold → ‖θ₀ - θ‖ ≤ (cfg.eta : ℝ) →
        ScoreCertificate (rawCertificateSystem cfg Z) X level threshold θ L ∧
        ScoreCertificate (rawCertificateSystem { cfg with nu := 0 } Z) X level threshold θ L := by
  intro cfg θ₀
  have hInliers := chooseFiniteInlierMoments p hv hMass (fun i => ofRat (X i)) μ hMoments
  have hν₀ : 0 < cfg.nu := by
    change 0 < rationalPowerFloor 1 _
    unfold rationalPowerFloor
    positivity
  have hRadius₀ := chooseFiniteMomentRadius_pos c p n d T ell hv
  obtain ⟨hn, hd, ht, he, hα, hα₁, _, _, _, _, hR, hmEq⟩ := hv
  obtain ⟨I, hI, hMoment, hSecond⟩ := hInliers
  have hIR : (I.card : ℝ) = (cfg.inliers : ℝ) := by
    change (I.card : ℝ) = (((inlierCount p.α n : ℕ) : ℚ) : ℝ)
    exact_mod_cast hI
  have hMass' : (1 : ℝ) ≤ I.card := by rw [hI]; exact ((by exact_mod_cast hmEq : (inlierCount p.α n : ℝ) = (p.α : ℝ) * (n : ℝ)).symm ▸ hMass)
  have hαR : (0 : ℝ) < p.α := by exact_mod_cast hα
  have hα₁R : (p.α : ℝ) ≤ 1 := by exact_mod_cast hα₁
  have hRR : (1 : ℝ) ≤ p.R := by exact_mod_cast hR
  have hκ := finiteCovariance_ge_two p hαR hα₁R ht
  have hκQ : (2 : ℚ) ≤ finiteCovarianceBound p := by exact_mod_cast hκ
  have hη := (finiteSketchTolerance_bounds hαR hα₁R ht hRR).2.2.1
  let a : Layout := ⟨n, d, p.t⟩
  let k := p.t / 2
  have htEq : 2 * k = p.t := by obtain ⟨j, hj⟩ := he; dsimp [k]; omega
  have ht₀ : 0 < p.t := by omega
  let Y : Data n d := fun i => if i ∈ I then ofRat (X i) else μ
  have hY (i : Fin n) (hi : i ∈ I) : Y i = ofRat (X i) := ite_eq_left hi
  have hYout (i : Fin n) (hi : i ∉ I) : Y i = μ := ite_eq_right hi
  have hYm : MomentBound Y I μ p.t (finiteModelMomentPower p) := by
    unfold MomentBound
    rw [empiricalMoment_eq_of_agreement hY]
    exact hMoment
  have hYk : MomentBound Y I μ (2 * k) (finiteModelMomentPower p) := htEq ▸ hYm
  have hCpos : (0 : ℝ) < finiteModelMomentPower p := by
    rw [(finiteMomentCaps hα ht₀ he).1]
    exact pow_pos ((by norm_num : (0 : ℝ) < 2).trans_le (utilityTraceCap_bounds hαR hα₁R ht).1) _
  have hG := chooseFiniteGramScale_ge c p n d T ell
  have hScale : (finiteModelMomentPower p : ℝ) * ((d + 2 * k : ℕ) : ℝ) ^ k ≤
      (cfg.momentGramScale : ℝ) := by rw [htEq]; exact hG
  have hGram : (0 : ℝ) < cfg.momentGramScale := (by positivity :
    (0 : ℝ) < (finiteModelMomentPower p : ℝ) * ((d + 2 * k : ℕ) : ℝ) ^ k).trans_le hScale
  obtain ⟨Q, hQeq, hQ⟩ := decoder_cleanMoment_gram_factor hCpos.le hGram hScale hYk
  have hYall : (∑ i : Fin n, direction (Y i - μ) ^ p.t) = ∑ i ∈ I, direction (Y i - μ) ^ p.t := by
    apply Eq.symm
    apply Finset.sum_subset (Finset.subset_univ I)
    intro i _ hi
    simp [hYout i hi, direction, zero_pow ht₀.ne']
  have hYeq : empiricalMoment Y I μ p.t =
      C ((1 / cfg.inliers : ℚ) : ℝ) * ∑ i : Fin n, direction (Y i - μ) ^ p.t := by
    rw [hYall, empiricalMoment, one_div, Rat.cast_inv, ← hIR]
  have hQeq' : C (cfg.momentUpper : ℝ) * normPower d p.t -
      C ((1 / cfg.inliers : ℚ) : ℝ) * ∑ i : Fin n, direction (Y i - μ) ^ p.t =
      C (cfg.momentGramScale : ℝ) * ∑ u : Fin (homogeneousExponents d k).length,
        (∑ i : Fin (homogeneousExponents d k).length, C (Q i u) *
          monomial (blockDirectionExponent d k i) 1) ^ 2 := by
    rw [← hYeq]
    rw [htEq] at hQeq
    exact hQeq
  have hYcov (v : Fin d → ℝ) : (I.card : ℝ)⁻¹ * ∑ i : Fin n, (∑ j, (Y i j - μ j) * v j) ^ 2 ≤
      (finiteCovarianceBound p : ℝ) * ∑ j, v j ^ 2 := by
    have hh : (∑ i : Fin n, (∑ j, (Y i j - μ j) * v j) ^ 2) =
        ∑ i ∈ I, (∑ j, ((ofRat (X i)) j - μ j) * v j) ^ 2 := by
      calc
        _ = ∑ i ∈ I, (∑ j, (Y i j - μ j) * v j) ^ 2 := by
          symm
          apply Finset.sum_subset (Finset.subset_univ I)
          intro i _ hi
          simp [hYout i hi]
        _ = _ := by apply Finset.sum_congr rfl; intro i hi; rw [hY i hi]
    rw [hh]
    exact hSecond v
  obtain ⟨U, hU, hTrace, hDev⟩ := mainCovarianceFactor Y μ (by linarith only [hMass'])
    hYcov
  let z := mainInlierPoint a I Y μ Q U
  let L := mainPointEvaluation a z
  have hQrows := eval_mainMomentEquations_inlier a I Y μ Q U cfg.inliers cfg.momentUpper cfg.momentGramScale he hQeq'
  have hUrows : ∀ g ∈ covarianceEquations a cfg.inliers cfg.covarianceUpper, eval z (g.toPoly a.size) = 0 := by
    apply eval_mainInlierPoint_covariance_rows
    intro i j
    rw [← hIR]
    exact hU i j
  have hWeight := mainInlierPoint_weight a I Y μ Q U
  have hAgree (i : Fin a.records) (hi : i ∈ I) (j : Fin a.dimension) :
      z ⟨a.y i j, a.latent_lt_size i j⟩ = (X i j : ℝ) := by
    calc
      _ = Y i j := mainInlierPoint_latent a I Y μ Q U i j
      _ = _ := congrArg (fun y : Vec d => y j) (hY i hi)
  have hRads := eval_mainInlierPoint_radii a I Y μ Q U cfg.R hμ hQ
  have hSk := mainInlierPoint_sketch cfg Z I Y μ Q U
  have hSk₀ := mainInlierPoint_sketch { cfg with nu := 0 } Z I Y μ Q U
  have hSkRad := rankOneSketch_radius hRIP hr hμ hη
  have hB := mainInlierPoint_coordinateBudget a I Y μ Q U hn hd hRR hκ hμ hQ hTrace hDev
  let B := 8 * (finiteCovarianceBound p : ℝ) * (d : ℝ) * (n : ℝ) * (p.R : ℝ) ^ 2
  have hB₁ : 1 ≤ B := by
    have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hh : (1 : ℝ) ≤ (p.R : ℝ) ^ 2 := one_le_pow₀ hRR
    unfold B
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) (by linarith only [hκ])) hD) hN) hh
  have hNorm := (pointMomentVector_normSq_add_one_of_ball (D := cfg.degree) z hB₁ hB).trans
    (chooseFiniteMomentRadius_sq_ge c p n d T ell hn hd hR hκQ he)
  refine ⟨I, L, hI, hMoment, ?_, hSk, ?_⟩
  · intro i
    change mainPointEvaluation a z (MvPolynomial.X (.inl i)) = _
    rw [mainPointEvaluation_apply, rename_X, a.selectionEquiv_weight, eval_X]
    exact hWeight i
  · intro level threshold θ hk hT hNear
    constructor
    · refine mainScoreCertificate_of_point cfg Z X z I hIR hk hT hν₀.le hRadius₀.le hWeight hAgree
        hRads.1 hRads.2 hQrows hUrows hNorm ?_ ?_
      · exact hSk.symm ▸ hNear
      · exact hSk.symm ▸ hSkRad
    · exact mainScoreCertificate_of_point { cfg with nu := 0 } Z X z I hIR hk hT le_rfl hRadius₀.le hWeight hAgree
        hRads.1 hRads.2 hQrows hUrows hNorm (hSk₀.symm ▸ hNear) (hSk₀.symm ▸ hSkRad)

end

end ListDecoding
