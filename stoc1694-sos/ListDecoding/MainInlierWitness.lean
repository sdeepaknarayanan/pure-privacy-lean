module

public import ListDecoding.RawScoreSystem
public import ListDecoding.BlockPointWitness

/-! Exact real point evaluation gives a certificate for the finite score system. -/

@[expose] public section

namespace ListDecoding

open MvPolynomial SoS SoS.Solver Finset RawCertificate

noncomputable section

/-- Evaluation of the raw inlier assignment in the selection indexing. -/
def mainPointEvaluation (a : Layout) (z : Fin a.size → ℝ) :
    SelectionPoly a.records a.Auxiliary →ₗ[ℝ] ℝ :=
  (aeval (z ∘ a.selectionEquiv)).toLinearMap

theorem mainPointEvaluation_apply (a : Layout) (z : Fin a.size → ℝ)
    (f : SelectionPoly a.records a.Auxiliary) :
    mainPointEvaluation a z f = eval z (rename a.selectionEquiv f) := by
  simp only [mainPointEvaluation, AlgHom.toLinearMap_apply, aeval_eq_eval, eval_rename]

theorem mainPointEvaluation_local (a : Layout) (z : Fin a.size → ℝ) (D : ℕ)
    {g : SelectionPoly a.records a.Auxiliary} {s : ℝ} (hs : 0 ≤ s)
    (hg : 0 ≤ mainPointEvaluation a z g) : LocalCertificate (mainPointEvaluation a z) D g s := by
  intro h _
  simp only [mainPointEvaluation_apply, map_mul, map_pow] at hg ⊢
  exact (neg_nonpos.mpr (mul_nonneg hs (sq_nonneg _))).trans (mul_nonneg hg (sq_nonneg _))

theorem mainPointEvaluation_equality (a : Layout) (z : Fin a.size → ℝ) (D : ℕ)
    {g : SelectionPoly a.records a.Auxiliary} {s : ℝ} (hs : 0 ≤ s)
    (hg : mainPointEvaluation a z g = 0) : EqualityCertificate (mainPointEvaluation a z) D g s :=
  ⟨mainPointEvaluation_local a z D hs hg.ge,
    mainPointEvaluation_local a z D hs (by rw [map_neg, hg, neg_zero])⟩

theorem mainPointEvaluation_auxiliary (a : Layout) (z : Fin a.size → ℝ) {g : RawPoly}
    (hg : AvoidPrefix a.records g) :
    mainPointEvaluation a z (rename Sum.inr (a.forgetSelection (g.toPoly a.size))) =
      eval z (g.toPoly a.size) := by
  rw [mainPointEvaluation_apply, a.rename_auxiliary hg]

theorem mainPointEvaluation_sketch {q : ℕ} (p : CertificateProgramParams)
    (Z : Fin q → ℕ → ℕ → ℚ) (z : Fin p.layout.size → ℝ) (i : Fin q) :
    (rawCertificateSystem p Z).sketch (mainPointEvaluation p.layout z) i =
      eval z ((rawSketch p.layout Z i).toPoly p.layout.size) :=
  mainPointEvaluation_auxiliary _ _ (avoidPrefix_rawSketch _ Z i)

theorem mainPointEvaluation_moment_normSq {q : ℕ} (p : CertificateProgramParams)
    (Z : Fin q → ℕ → ℕ → ℚ) (z : Fin p.layout.size → ℝ) :
    (∑ i ∈ (rawCertificateSystem p Z).momentIndices,
      mainPointEvaluation p.layout z (monomial i 1) ^ 2) =
      1 + ∑ r, pointMomentVector p.layout.size p.degree z r ^ 2 := by
  classical
  change (∑ i ∈ insert 0 (Finset.univ.image (certificateMomentIndex p)), _) = _
  rw [Finset.sum_insert (by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact certificateMomentIndex_nonzero p)]
  rw [Finset.sum_image (certificateMomentIndex_injective p).injOn]
  rw [monomial_zero', map_one, mainPointEvaluation_apply, map_one, map_one, one_pow]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  have hm : Finsupp.mapDomain p.layout.selectionEquiv (certificateMomentIndex p r) =
      momentIndex p.layout.size p.degree r := by
    simp only [certificateMomentIndex, ← Finsupp.mapDomain_comp, Equiv.self_comp_symm,
      Finsupp.mapDomain_id]
  rw [mainPointEvaluation_apply, rename_monomial, hm]
  rfl

/-- An exact inlier assignment is an A.52 score witness at every lower level
and each threshold at least one sixteenth of the number of selected records. -/
theorem mainScoreCertificate_of_point {q : ℕ} (p : CertificateProgramParams)
    (Z : Fin q → ℕ → ℕ → ℚ) (data : QData p.layout.records p.layout.dimension)
    (z : Fin p.layout.size → ℝ) (I : Finset (Fin p.layout.records))
    {level threshold : ℝ} {θ : Vec q}
    (hI : (I.card : ℝ) = (p.inliers : ℝ)) (hk : level ≤ (p.inliers : ℝ))
    (hT : (p.inliers : ℝ) / 16 ≤ threshold) (hν : 0 ≤ p.nu) (hRadius : 0 ≤ p.momentRadius)
    (hWeight : ∀ i : Fin p.layout.records,
      z ⟨i.val, p.layout.weight_lt_size i.isLt⟩ = decoderIndicator I i)
    (hAgreement : ∀ i ∈ I, ∀ j : Fin p.layout.dimension,
      z ⟨p.layout.y i j, p.layout.latent_lt_size i j⟩ = (data i j : ℝ))
    (hMean : 0 ≤ eval z ((meanRadius p.layout p.R).toPoly p.layout.size))
    (hGram : 0 ≤ eval z ((gramRadius p.layout).toPoly p.layout.size))
    (hMoment : ∀ g ∈ momentEquations p.layout p.inliers p.momentUpper p.momentGramScale,
      eval z (g.toPoly p.layout.size) = 0)
    (hCov : ∀ g ∈ covarianceEquations p.layout p.inliers p.covarianceUpper,
      eval z (g.toPoly p.layout.size) = 0)
    (hNorm : 1 + ∑ r, pointMomentVector p.layout.size p.degree z r ^ 2 ≤ (p.momentRadius : ℝ) ^ 2)
    (hNear : ‖(rawCertificateSystem p Z).sketch (mainPointEvaluation p.layout z) - θ‖ ≤ (p.eta : ℝ))
    (hSketch : ‖(rawCertificateSystem p Z).sketch (mainPointEvaluation p.layout z)‖ ≤
      2 * (p.R : ℝ) ^ 2 - (p.eta : ℝ) / 4) :
    ScoreCertificate (rawCertificateSystem p Z) data level threshold θ (mainPointEvaluation p.layout z) := by
  classical
  let a := p.layout
  let L := mainPointEvaluation a z
  let S := rawCertificateSystem p Z
  have hm : 0 ≤ (p.inliers : ℝ) := hI ▸ Nat.cast_nonneg I.card
  have ht : 0 ≤ threshold := (by positivity : 0 ≤ (p.inliers : ℝ) / 16).trans hT
  have hνR : (0 : ℝ) ≤ S.ν := by change (0 : ℝ) ≤ p.nu; exact_mod_cast hν
  have hz : (0 : ℝ) ≤ S.momentRadius := by change (0 : ℝ) ≤ p.momentRadius; exact_mod_cast hRadius
  have hs : 0 ≤ S.ν * threshold := mul_nonneg hνR ht
  have hkS : level ≤ S.inliers := hk
  have hc : 0 ≤ (1 + S.inliers - level) * (S.ν * threshold) := mul_nonneg (by linarith) hs
  have hW (i : Fin a.records) : L (X (.inl i)) = decoderIndicator I i := by
    rw [mainPointEvaluation_apply, rename_X, a.selectionEquiv_weight, eval_X]
    exact hWeight i
  have hSum : (∑ i : Fin a.records, decoderIndicator I i) = (I.card : ℝ) := by
    simp only [decoderIndicator, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  have hSquared : (∑ i : Fin a.records, decoderIndicator I i ^ 2) = (I.card : ℝ) := by
    simp only [decoderIndicator, ite_pow, one_pow, zero_pow two_ne_zero, sum_ite_mem,
      univ_inter, sum_const, nsmul_eq_mul, mul_one]
  have hSumL : L (selectionSum a.records a.Auxiliary) = (I.card : ℝ) := by
    rw [selectionSum, map_sum]
    simpa only [hW] using hSum
  have hlocal {g : SelectionPoly a.records a.Auxiliary} (h : 0 ≤ L g) :
      LocalCertificate L S.degree g (S.ν * threshold) := mainPointEvaluation_local _ _ _ hs h
  have heq {g : SelectionPoly a.records a.Auxiliary} (h : L g = 0) :
      EqualityCertificate L S.degree g (S.ν * threshold) := mainPointEvaluation_equality _ _ _ hs h
  have hLC (x : ℝ) : L (C x) = x := by rw [mainPointEvaluation_apply, rename_C, eval_C]
  refine ⟨by simp [mainPointEvaluation_apply], ?_, hlocal (by simp [L, mainPointEvaluation_apply]),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mainPointEvaluation_moment_normSq]
    exact hNorm.trans (pow_le_pow_left₀ hz (le_add_of_nonneg_right hs) 2)
  · intro i
    apply hlocal
    rw [hW]
    simp only [decoderIndicator]
    split <;> norm_num
  · intro i
    apply hlocal
    rw [map_sub]
    change 0 ≤ L 1 - L (X (.inl i))
    rw [hW]
    have hOne : L 1 = 1 := by simp [L, mainPointEvaluation_apply]
    rw [hOne, decoderIndicator]
    split <;> norm_num
  · intro i
    apply heq
    have hPow : L (X (.inl i) ^ 2) = (L (X (.inl i))) ^ 2 := by
      simp only [L, mainPointEvaluation_apply, map_pow]
    rw [map_sub, hPow, hW, decoderIndicator]
    split <;> norm_num
  · intro i j
    apply heq
    change L (agreementRow a.latentAux data i j) = 0
    simp only [L, agreementRow, mainPointEvaluation_apply, map_mul, map_sub, rename_X,
      rename_C, eval_C, eval_X, a.selectionEquiv_weight, a.selectionEquiv_latent, hWeight]
    by_cases hi : i ∈ I
    · rw [hAgreement i hi j, sub_self, mul_zero]
    · simp [decoderIndicator, hi]
  · intro f hf
    apply hlocal
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · rw [mainPointEvaluation_auxiliary _ _ (avoidPrefix_meanRadius _ _)]
      exact hMean
    · rw [mainPointEvaluation_auxiliary _ _ (avoidPrefix_gramRadius _)]
      exact hGram
  · intro f hf
    apply heq
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    rcases List.mem_append.mp hg with hm | hc
    · rw [mainPointEvaluation_auxiliary _ _ (avoidPrefix_momentEquation _ _ _ _ hm)]
      exact hMoment g hm
    · rw [mainPointEvaluation_auxiliary _ _ (avoidPrefix_covarianceEquation _ _ _ hc)]
      exact hCov g hc
  · apply mainPointEvaluation_local _ _ _ hc
    rw [map_sub, hSumL, hLC, hI]
    exact sub_nonneg.mpr hk
  · apply mainPointEvaluation_local _ _ _ hc
    rw [map_sub, hSumL, hLC, hI]
    change 0 ≤ (p.inliers : ℝ) - (p.inliers : ℝ)
    exact sub_nonneg.mpr le_rfl
  · change (∑ i, L (X (.inl i)) ^ 2) ≤ _
    simp only [hW, hSquared, hI]
    calc
      (p.inliers : ℝ) ≤ 16 * threshold := by linarith only [hT]
      _ ≤ (16 + S.ν) * threshold * (1 + S.ν * threshold) := by
        calc
          _ = 16 * threshold * 1 := by ring
          _ ≤ _ := by gcongr <;> linarith only [hs, hνR]
  · exact hNear.trans (le_add_of_nonneg_right hs)
  · exact hSketch.trans (le_add_of_nonneg_right hs)

end

end ListDecoding
