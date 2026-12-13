import Solutions.SBMPartialNoise
import Solutions.SBMPartialStatement

set_option autoImplicit false

/-!
# Empirical centering for arbitrary planted labels

The centered scores and comparisons of `sha:lem:empirical` in
`sections/sbm_high_accuracy/unknown_degree.tex`.
-/

open MeasureTheory
open scoped BigOperators Matrix
open PurePrivacy1694.KSMain

namespace PurePrivacy1694.SBMPartial

variable {n : ℕ}

/-- Number of unordered pairs, in the scalar field of the scores. -/
noncomputable def pairMass (n : ℕ) : ℝ := Fintype.card (Edge n)

theorem pairMass_eq_choose (n : ℕ) : pairMass n = n.choose 2 := by
  unfold pairMass
  rw [Fintype.card_congr (KS1694Graph.edgeIndex n).symm, Fintype.card_fin]

theorem pairMass_pos (hn : 2 ≤ n) : 0 < pairMass n := by
  rw [pairMass_eq_choose]
  exact_mod_cast Nat.choose_pos hn

/-- The edge count as a real number. -/
def edgeCount (G : Graph n) : ℝ := ∑ e : Edge n, edgeValue G e

/-- Average of a statistic over the unordered pairs. -/
noncomputable def edgeAverage (w : Edge n → ℝ) : ℝ := (∑ e, w e) / pairMass n

private theorem edgeAverage_sub (u v : Edge n → ℝ) :
    edgeAverage (fun e => u e - v e) = edgeAverage u - edgeAverage v := by
  simp [edgeAverage, Finset.sum_sub_distrib, sub_div]

private theorem abs_edgeAverage_le {w : Edge n → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hw : ∀ e, |w e| ≤ b) : |edgeAverage w| ≤ b := by
  have hmass : 0 ≤ pairMass n := by unfold pairMass; positivity
  by_cases h : pairMass n = 0
  · simpa [edgeAverage, h] using hb
  rw [edgeAverage, abs_div, abs_of_nonneg hmass]
  apply (div_le_iff₀ (lt_of_le_of_ne hmass (Ne.symm h))).mpr
  calc
    |∑ e : Edge n, w e| ≤ ∑ e : Edge n, |w e| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Edge n, b := Finset.sum_le_sum fun e _ => hw e
    _ = _ := by simp [pairMass, nsmul_eq_mul, mul_comm]

private noncomputable def centeredPairing (a v : Edge n → ℝ) : ℝ :=
  ∑ e, (a e - edgeAverage a) * v e

private theorem centeredPairing_eq (a v : Edge n → ℝ) :
    centeredPairing a v = (∑ e, a e * v e) - edgeAverage a * (∑ e, v e) := by
  simp_rw [centeredPairing, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]

private theorem centeredPairing_sub (a b v : Edge n → ℝ) :
    centeredPairing a v - centeredPairing b v = centeredPairing (fun e => a e - b e) v := by
  simp_rw [centeredPairing_eq, edgeAverage_sub, sub_mul, Finset.sum_sub_distrib]
  ring

/-- Empirically centered linear matrix score, with the observed edge density
subtracted from every off-diagonal adjacency entry. -/
noncomputable def empiricalScore (G : Graph n) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  centeredPairing (edgeValue G) (fun e => X e.val.1 e.val.2)

theorem empiricalScore_eq (G : Graph n) (X : Matrix (Fin n) (Fin n) ℝ) :
    empiricalScore G X = ∑ e : Edge n,
      (edgeValue G e - edgeCount G / (n.choose 2 : ℝ)) * X e.val.1 e.val.2 := by
  simp [empiricalScore, centeredPairing, edgeAverage, pairMass_eq_choose, edgeCount]

/-- The empirical SDP optimum over exactly the unit-diagonal PSD matrices. -/
noncomputable def empiricalOpt (G : Graph n) : ℝ :=
  sSup (empiricalScore G '' elliptope n)

theorem empiricalOpt_is_max (G : Graph n) :
    ∃ X ∈ elliptope n, empiricalOpt G = empiricalScore G X ∧
      ∀ Y ∈ elliptope n, empiricalScore G Y ≤ empiricalOpt G := by
  have hcont : Continuous (empiricalScore G) := by
    unfold empiricalScore centeredPairing
    fun_prop
  obtain ⟨X, hX, hmax⟩ := (elliptope_compact n).exists_isMaxOn
    (elliptope_nonempty n) hcont.continuousOn
  have hupper : ∀ y ∈ empiricalScore G '' elliptope n, y ≤ empiricalScore G X := by
    rintro _ ⟨Y, hY, rfl⟩
    exact hmax hY
  have hmem : empiricalScore G X ∈ empiricalScore G '' elliptope n := ⟨X, hX, rfl⟩
  have hle : empiricalOpt G ≤ empiricalScore G X := csSup_le ⟨_, hmem⟩ hupper
  have hge : empiricalScore G X ≤ empiricalOpt G := le_csSup ⟨_, hupper⟩ hmem
  exact ⟨X, hX, le_antisymm hle hge, fun Y hY => (hmax hY).trans hge⟩

private theorem edgeValue_mem (G : Graph n) (e : Edge n) :
    edgeValue G e ∈ Set.Icc (0 : ℝ) 1 := by
  cases he : G e <;> norm_num [edgeValue, he]

private theorem edgeAverage_edgeValue_mem (G : Graph n) :
    edgeAverage (edgeValue G) ∈ Set.Icc (0 : ℝ) 1 := by
  have hnonneg : 0 ≤ edgeAverage (edgeValue G) :=
    div_nonneg (Finset.sum_nonneg (fun e _ => (edgeValue_mem G e).1))
      (by unfold pairMass; positivity)
  have hle := abs_edgeAverage_le (w := edgeValue G) zero_le_one
    (fun e => by rw [abs_of_nonneg (edgeValue_mem G e).1]; exact (edgeValue_mem G e).2)
  exact ⟨hnonneg, (le_abs_self _).trans hle⟩

private theorem sum_adjacent_edgeDiff (G H : Graph n) {e : Edge n}
    (he : ∀ e', e' ≠ e → G e' = H e') (v : Edge n → ℝ) :
    (∑ e', (edgeValue G e' - edgeValue H e') * v e') =
      (edgeValue G e - edgeValue H e) * v e := by
  classical
  apply Finset.sum_eq_single e
  · intro e' _ hne
    simp [edgeValue, he e' hne]
  · simp

private theorem abs_edgeValue_sub_le_one (G H : Graph n) (e : Edge n) :
    |edgeValue G e - edgeValue H e| ≤ 1 := by
  have hG := edgeValue_mem G e
  have hH := edgeValue_mem H e
  exact abs_le.mpr ⟨by linarith [hG.1, hH.2], by linarith [hG.2, hH.1]⟩

/-- The true edge count has sensitivity one on every graph. -/
theorem edgeCount_sensitivity (G H : Graph n) (hGH : EdgeAdjacent G H) :
    |edgeCount G - edgeCount H| ≤ 1 := by
  obtain ⟨e, -, he⟩ := hGH
  have h := sum_adjacent_edgeDiff G H he (fun _ => 1)
  simp only [mul_one, Finset.sum_sub_distrib] at h
  simpa only [edgeCount, h] using abs_edgeValue_sub_le_one G H e

/-- The empirical matrix score has sensitivity two uniformly over the elliptope. -/
theorem empiricalScore_sensitivity (G H : Graph n) (hGH : EdgeAdjacent G H)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ elliptope n) :
    |empiricalScore G X - empiricalScore H X| ≤ 2 := by
  have hM := edgeCount_sensitivity G H hGH
  obtain ⟨e, -, he⟩ := hGH
  let v : Edge n → ℝ := fun e => X e.val.1 e.val.2
  have hV : ∀ e, |v e| ≤ 1 := fun e => elliptope_abs_entry hX e.val.1 e.val.2
  have h₁ : |(edgeValue G e - edgeValue H e) * v e| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (abs_edgeValue_sub_le_one G H e) (abs_nonneg _) (hV e)
  have h₂ : |edgeAverage (fun e => edgeValue G e - edgeValue H e) * (∑ e, v e)| ≤ 1 := by
    by_cases h : pairMass n = 0
    · simp [edgeAverage, h]
    have heq : edgeAverage (fun e => edgeValue G e - edgeValue H e) * (∑ e, v e) =
        (edgeCount G - edgeCount H) * edgeAverage v := by
      simp [edgeAverage, edgeCount, Finset.sum_sub_distrib, div_mul_eq_mul_div, mul_div_assoc]
    rw [heq, abs_mul]
    exact mul_le_one₀ hM (abs_nonneg _) (abs_edgeAverage_le zero_le_one hV)
  change |centeredPairing (edgeValue G) v - centeredPairing (edgeValue H) v| ≤ 2
  rw [centeredPairing_sub, centeredPairing_eq, sum_adjacent_edgeDiff G H he v]
  exact (abs_sub _ _).trans (by linarith)

/-- The optimum has the same sensitivity as the objective, since the feasible
set is common to both graphs. -/
theorem empiricalOpt_sensitivity (G H : Graph n) (hGH : EdgeAdjacent G H) :
    |empiricalOpt G - empiricalOpt H| ≤ 2 := by
  obtain ⟨X, hX, hG, hGmax⟩ := empiricalOpt_is_max G
  obtain ⟨Y, hY, hH, hHmax⟩ := empiricalOpt_is_max H
  have h₁ := abs_le.mp (empiricalScore_sensitivity G H hGH hX)
  have h₂ := abs_le.mp (empiricalScore_sensitivity G H hGH hY)
  exact abs_le.mpr ⟨by linarith [hGmax Y hY], by linarith [hHmax X hX]⟩

/-- Rank-one Gram matrix of a sign labelling. -/
def labelGram (x : Label n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => sign (x i) * sign (x j)

theorem labelGram_mem (x : Label n) : labelGram x ∈ elliptope n := by
  refine ⟨?_, ?_⟩
  · let v : Fin n → ℝ := fun i => sign (x i)
    have heq : Matrix.vecMulVec v (star v) = labelGram x := by
      ext i j
      simp [v, labelGram, Matrix.vecMulVec, star_trivial]
    rw [← heq]
    exact Matrix.posSemidef_vecMulVec_self_star v
  · intro i
    cases hi : x i <;> norm_num [labelGram, sign, hi]

/-- The scalar SDP value always lies between zero and the number of pairs. -/
theorem empiricalOpt_range (G : Graph n) :
    0 ≤ empiricalOpt G ∧ empiricalOpt G ≤ pairMass n := by
  obtain ⟨X, hX, hmax, hle⟩ := empiricalOpt_is_max G
  have hzero : empiricalScore G (labelGram (fun _ => true)) = 0 := by
    by_cases h : pairMass n = 0
    · unfold pairMass at h
      have hempty : Fintype.card (Edge n) = 0 := by exact_mod_cast h
      have hU : (Finset.univ : Finset (Edge n)) = ∅ :=
        Finset.card_eq_zero.mp (by simpa using hempty)
      simp [empiricalScore, centeredPairing, hU]
    · unfold empiricalScore
      rw [centeredPairing_eq]
      simp only [labelGram, sign, if_true, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change (∑ e : Edge n, edgeValue G e) - edgeAverage (edgeValue G) * pairMass n = 0
      rw [edgeAverage, div_mul_cancel₀ _ h, sub_self]
  refine ⟨hzero ▸ hle _ (labelGram_mem _), ?_⟩
  rw [hmax, empiricalScore, centeredPairing]
  calc
    _ ≤ ∑ _e : Edge n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro e _
      apply (le_abs_self _).trans
      rw [abs_mul]
      apply mul_le_one₀
      · have hA := edgeValue_mem G e
        have hB := edgeAverage_edgeValue_mem G
        exact abs_le.mpr ⟨by linarith [hA.1, hB.2], by linarith [hA.2, hB.1]⟩
      · exact abs_nonneg _
      · exact elliptope_abs_entry hX e.val.1 e.val.2
    _ = _ := by simp [pairMass]

/-- Population score obtained by replacing the adjacency entries by their
Bernoulli means and centering by their average. -/
noncomputable def populationScore (d γ : ℝ) (x : Label n)
    (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  centeredPairing (fun e => (edgeProb d γ x e : ℝ)) (fun e => X e.val.1 e.val.2)

theorem integral_empiricalScore (d γ : ℝ) (x : Label n) (X : Matrix (Fin n) (Fin n) ℝ) :
    (∫ G, empiricalScore G X ∂sbmMeasure d γ x) = populationScore d γ x X := by
  have h := fun e : Edge n => integral_edgeValue d γ x e
  simp_rw [empiricalScore, populationScore, centeredPairing_eq, edgeAverage]
  rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_mul_const,
    integral_div, integral_finsetSum Finset.univ (fun _ _ => Integrable.of_finite),
    integral_finsetSum Finset.univ (fun _ _ => Integrable.of_finite)]
  simp_rw [integral_mul_const, h]

/-- Average product of the planted signs over unordered pairs. -/
noncomputable def pairBias (x : Label n) : ℝ :=
  edgeAverage (fun e => labelGram x e.val.1 e.val.2)

/-- Population score of the planted matrix. Its maximizing property is proved below. -/
noncomputable def populationOpt (d γ : ℝ) (x : Label n) : ℝ :=
  populationScore d γ x (labelGram x)

/-- Minority fraction, equivalently the error of the all-one output. -/
noncomputable def communityFraction (x : Label n) : ℝ := error (fun _ => true) x

/-- The score's difference from its population value is controlled by the
uniform noise bound for every matrix in the elliptope. -/
theorem empiricalScore_noise (d γ : ℝ) (x : Label n) (G : Graph n)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ elliptope n) :
    |empiricalScore G X - populationScore d γ x X| ≤ 2 * noiseSup d γ x G := by
  let v : Edge n → ℝ := fun e => X e.val.1 e.val.2
  let w : Edge n → ℝ := edgeNoise d γ x G
  obtain ⟨_, _, _, hmax⟩ := noiseSup_is_max d γ x G
  have hno := hmax X hX
  have hsum : |∑ e, w e| ≤ noiseSup d γ x G := by
    simpa [w, noiseScore, labelGram, sign] using
      hmax (labelGram (fun _ => true)) (labelGram_mem _)
  have hprod : |edgeAverage w * (∑ e, v e)| ≤ noiseSup d γ x G := by
    rw [show edgeAverage w * (∑ e, v e) = (∑ e, w e) * edgeAverage v by
      simp [edgeAverage, div_mul_eq_mul_div, mul_div_assoc]]
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_edgeAverage_le zero_le_one
      (fun e => elliptope_abs_entry hX e.val.1 e.val.2))).trans hsum
  change |centeredPairing (edgeValue G) v -
    centeredPairing (fun e => (edgeProb d γ x e : ℝ)) v| ≤ _
  rw [centeredPairing_sub, centeredPairing_eq]
  change |noiseScore d γ x G X - edgeAverage w * (∑ e, v e)| ≤ _
  exact (abs_sub _ _).trans (by linarith)

private theorem sum_pairs_of_symmetric_unit_diagonal (f : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, f j i = f i j) (hdiag : ∀ i, f i i = 1) :
    2 * (∑ e : Edge n, f e.val.1 e.val.2) = (∑ i, ∑ j, f i j) - n := by
  classical
  let g : Fin n → Fin n → ℝ := fun i j => f i j - if i = j then 1 else 0
  have hg := sum_of_zero_diagonal g (by intro i; simp [g, hdiag])
  have hfull : (∑ i, ∑ j, g i j) = (∑ i, ∑ j, f i j) - n := by
    simp only [g, Finset.sum_sub_distrib]
    simp
  have hedge : (∑ e : Edge n, (g e.val.1 e.val.2 + g e.val.2 e.val.1)) =
      2 * ∑ e : Edge n, f e.val.1 e.val.2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    simp only [g, if_neg (ne_of_lt e.property), if_neg (ne_of_gt e.property), sub_zero, hsym]
    ring
  rw [hfull, hedge] at hg
  exact hg.symm

theorem two_mul_pairMass (n : ℕ) : 2 * pairMass n = (n : ℝ) * (n - 1) := by
  have h := sum_pairs_of_symmetric_unit_diagonal (n := n) (fun _ _ => 1)
    (fun _ _ => rfl) (fun _ => rfl)
  simpa [pairMass, mul_sub, nsmul_eq_mul, pow_two] using h

private theorem labelGram_flip (x : Label n) (i j : Fin n) :
    labelGram x j i = labelGram x i j := mul_comm _ _

private theorem labelGram_sq (x : Label n) (i j : Fin n) :
    labelGram x i j ^ 2 = 1 := by
  cases hi : x i <;> cases hj : x j <;> norm_num [labelGram, sign, hi, hj]

/-- Average of the individual planted signs. -/
noncomputable def labelMean (x : Label n) : ℝ := (∑ i, sign (x i)) / n

theorem communityFraction_eq (x : Label n) :
    communityFraction x = (1 - |labelMean x|) / 2 := by
  simp [communityFraction, error, absOverlap, labelMean, sign, div_eq_mul_inv, mul_comm]

theorem abs_pairBias_le (x : Label n) : |pairBias x| ≤ 1 :=
  abs_edgeAverage_le zero_le_one fun e => elliptope_abs_entry (labelGram_mem x) e.val.1 e.val.2

theorem pairBias_eq (hn : 2 ≤ n) (x : Label n) :
    pairBias x = ((n : ℝ) * labelMean x ^ 2 - 1) / (n - 1) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : (n : ℝ) ≠ 0 := by linarith
  have h₁ : (n : ℝ) - 1 ≠ 0 := by linarith
  have h₂ := (pairMass_pos hn).ne'
  have hmat : (∑ i, ∑ j, labelGram x i j) = (∑ i, sign (x i)) ^ 2 := by
    rw [pow_two, Finset.sum_mul_sum]
    rfl
  have hpair := sum_pairs_of_symmetric_unit_diagonal (labelGram x)
    (labelGram_flip x) (labelGram_mem x).2
  rw [hmat] at hpair
  have hmass := two_mul_pairMass n
  unfold pairBias edgeAverage labelMean
  apply (eq_div_iff h₁).2
  calc
    _ = (2 * (∑ e : Edge n, labelGram x e.val.1 e.val.2)) / n := by
      field_simp [h₂, h₀]
      linear_combination -(∑ e : Edge n, labelGram x e.val.1 e.val.2) * hmass
    _ = _ := by
      rw [hpair]
      field_simp [h₀]

theorem pairBias_lower (hn : 3 ≤ n) (x : Label n) : -(1 / 2 : ℝ) ≤ pairBias x := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₂ : 2 ≤ n := by omega
  have hn₁ : 0 < (n : ℝ) - 1 := by linarith
  rw [pairBias_eq hn₂ x]
  apply (le_div_iff₀ hn₁).mpr
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ n by positivity) (sq_nonneg (labelMean x))]

private theorem sum_canonical_pairProb (hn : 2 ≤ n) {d γ : ℝ} (hd : 0 < d)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (x : Label n) (hsize : d * (1 + γ) ≤ n) :
    edgeAverage (fun e => (edgeProb d γ x e : ℝ)) = d / n * (1 + γ * pairBias x) := by
  have hn' : 0 < n := by omega
  have hmass := pairMass_pos hn
  unfold edgeAverage
  have hp (e : Edge n) : (edgeProb d γ x e : ℝ) =
      d / n * (1 + γ * labelGram x e.val.1 e.val.2) := by
    rw [edgeProb_eq_formula hn' hd hγ x hsize]
    unfold labelGram
    ring
  simp_rw [hp]
  have hsum : (∑ e : Edge n, d / n * (1 + γ * labelGram x e.val.1 e.val.2)) =
      (d / n) * (pairMass n + γ * ∑ e : Edge n, labelGram x e.val.1 e.val.2) := calc
    _ = (d / n) * ∑ e : Edge n, (1 + γ * labelGram x e.val.1 e.val.2) :=
      (Finset.mul_sum ..).symm
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [pairMass]
  rw [hsum]
  unfold pairBias edgeAverage
  field_simp [hmass.ne']

/-- The expected empirical degree accounts for the mean planted pair product. -/
theorem integral_empirical_degree (hn : 2 ≤ n) {d γ : ℝ} (hd : 0 < d)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (x : Label n) (hsize : d * (1 + γ) ≤ n) :
    (∫ G, 2 * edgeCount G / ((n : ℝ) - 1) ∂sbmMeasure d γ x) =
      d * (1 + γ * pairBias x) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hmass := pairMass_pos hn
  have hmean := sum_canonical_pairProb hn hd hγ x hsize
  unfold edgeAverage at hmean
  have hsum := (div_eq_iff hmass.ne').mp hmean
  rw [integral_div, integral_const_mul]
  unfold edgeCount
  rw [integral_finsetSum Finset.univ (fun _ _ => Integrable.of_finite)]
  simp_rw [integral_edgeValue]
  rw [hsum]
  apply (div_eq_iff hn1).2
  calc
    _ = d / n * (1 + γ * pairBias x) * (2 * pairMass n) := by ring
    _ = _ := by
      rw [two_mul_pairMass]
      field_simp [hn0]

/-- Population score in the exact empirical-centering formula in the paper. -/
theorem populationScore_eq (hn : 2 ≤ n) {d γ : ℝ} (hd : 0 < d)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (x : Label n) (hsize : d * (1 + γ) ≤ n)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    populationScore d γ x X = (γ * d / n) *
      ∑ e : Edge n, (labelGram x e.val.1 e.val.2 - pairBias x) * X e.val.1 e.val.2 := by
  have hn' : 0 < n := by omega
  unfold populationScore centeredPairing
  rw [sum_canonical_pairProb hn hd hγ x hsize, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  dsimp only
  rw [edgeProb_eq_formula hn' hd hγ x hsize e]
  unfold labelGram
  ring

/-- The planting's quadratic form in an elliptope matrix. -/
def plantedQuadratic (x : Label n) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, labelGram x i j * X i j

theorem plantedQuadratic_eq_dotProduct (x : Label n) (X : Matrix (Fin n) (Fin n) ℝ) :
    plantedQuadratic x X =
      (fun i => sign (x i)) ⬝ᵥ (X *ᵥ fun i => sign (x i)) := by
  unfold plantedQuadratic labelGram Matrix.mulVec
  simp only [dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem twice_plantedLoss_sum (x : Label n) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X ∈ elliptope n) :
    2 * (∑ e : Edge n, (1 - labelGram x e.val.1 e.val.2 * X e.val.1 e.val.2)) =
      (n : ℝ) ^ 2 - plantedQuadratic x X := by
  have hsym (i j : Fin n) : X j i = X i j := by simpa using hX.1.isHermitian.apply i j
  have h := sum_pairs_of_symmetric_unit_diagonal (fun i j => labelGram x i j * X i j)
    (fun i j => by rw [labelGram_flip, hsym]) (fun i => by rw [(labelGram_mem x).2 i, hX.2 i]; norm_num)
  change 2 * (∑ e : Edge n, labelGram x e.val.1 e.val.2 * X e.val.1 e.val.2) =
      plantedQuadratic x X - n at h
  rw [Finset.sum_sub_distrib, show (∑ _ : Edge n, (1 : ℝ)) = pairMass n by simp [pairMass]]
  nlinarith [two_mul_pairMass n]

private theorem plantedLoss_nonneg (x : Label n) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X ∈ elliptope n) (e : Edge n) :
    0 ≤ 1 - labelGram x e.val.1 e.val.2 * X e.val.1 e.val.2 := by
  apply sub_nonneg.mpr
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_one₀ (elliptope_abs_entry (labelGram_mem x) _ _) (abs_nonneg _)
    (elliptope_abs_entry hX _ _)

theorem plantedQuadratic_le (x : Label n) {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ elliptope n) :
    plantedQuadratic x X ≤ (n : ℝ) ^ 2 := by
  have hsum := Finset.sum_nonneg (s := Finset.univ)
    (fun (e : Edge n) _ => plantedLoss_nonneg x hX e)
  linarith [twice_plantedLoss_sum x hX]

/-- Population optimal value equals the displayed scalar formula at the planting. -/
theorem populationOpt_eq (hn : 2 ≤ n) {d γ : ℝ} (hd : 0 < d)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (x : Label n) (hsize : d * (1 + γ) ≤ n) :
    populationOpt d γ x = γ * d * ((n : ℝ) - 1) / 2 * (1 - pairBias x ^ 2) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hb : (∑ e : Edge n, labelGram x e.val.1 e.val.2) = pairBias x * pairMass n := by
    simp [pairBias, edgeAverage, (pairMass_pos hn).ne']
  have hsum : (∑ e : Edge n, (labelGram x e.val.1 e.val.2 - pairBias x) *
        labelGram x e.val.1 e.val.2) = pairMass n * (1 - pairBias x ^ 2) := by
    simp_rw [sub_mul, ← pow_two, labelGram_sq, Finset.sum_sub_distrib, ← Finset.mul_sum, hb]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    change pairMass n - _ = _
    ring
  rw [populationOpt, populationScore_eq hn hd hγ x hsize, hsum]
  have hm : pairMass n = (n : ℝ) * (n - 1) / 2 := by linarith [two_mul_pairMass n]
  rw [hm]
  field_simp [hn0]

/-- The exact first population score-gap inequality; the planted matrix
maximizes the population score, even for unequal community sizes. -/
theorem populationScore_gap (hn : 2 ≤ n) {d γ : ℝ} (hd : 0 < d)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (x : Label n) (hsize : d * (1 + γ) ≤ n)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ elliptope n) :
    γ * d * n * (1 - |pairBias x|) / 2 *
      (1 - plantedQuadratic x X / (n : ℝ) ^ 2) ≤
        populationOpt d γ x - populationScore d γ x X := by
  let b := pairBias x
  let z : Edge n → ℝ := fun e => labelGram x e.val.1 e.val.2
  let v : Edge n → ℝ := fun e => X e.val.1 e.val.2
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hγ0 : 0 ≤ γ := hγ.1
  have hκ : 0 ≤ 1 - |b| := sub_nonneg.mpr (abs_pairBias_le x)
  have hfactor (e : Edge n) : 1 - |b| ≤ 1 - b * z e := by
    apply sub_le_sub_left _ 1
    calc
      b * z e ≤ |b * z e| := le_abs_self _
      _ ≤ |b| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (elliptope_abs_entry (labelGram_mem x) _ _)
  have hid (e : Edge n) : (z e - b) * (z e - v e) = (1 - b * z e) * (1 - z e * v e) := by
    have hz : z e ^ 2 = 1 := labelGram_sq x _ _
    have h₁ : z e - b = z e * (1 - b * z e) := by
      linear_combination b * hz
    have h₂ : z e - v e = z e * (1 - z e * v e) := by
      linear_combination v e * hz
    conv_lhs => rw [h₁, h₂]
    calc
      _ = z e ^ 2 * ((1 - b * z e) * (1 - z e * v e)) := by ring
      _ = _ := by rw [hz, one_mul]
  have hsum : (1 - |b|) * ∑ e, (1 - z e * v e) ≤ ∑ e, (z e - b) * (z e - v e) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    rw [hid]
    exact mul_le_mul_of_nonneg_right (hfactor e) (plantedLoss_nonneg x hX e)
  have hgap : populationOpt d γ x - populationScore d γ x X =
      (γ * d / n) * ∑ e, (z e - b) * (z e - v e) := by
    rw [populationOpt, populationScore_eq hn hd hγ x hsize,
      populationScore_eq hn hd hγ x hsize, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    dsimp [z, b, v]
    ring
  have hsumEq : (∑ e, (1 - z e * v e)) =
      ((n : ℝ) ^ 2 - plantedQuadratic x X) / 2 := by
    linarith [twice_plantedLoss_sum x hX]
  rw [hgap]
  calc
    _ = (γ * d / n) * ((1 - |b|) * ∑ e, (1 - z e * v e)) := by
      rw [hsumEq]
      dsimp [b]
      field_simp [hn0]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

theorem populationOpt_is_max (hn : 2 ≤ n) {d γ : ℝ} (hd : 0 < d)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (x : Label n) (hsize : d * (1 + γ) ≤ n)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ elliptope n) :
    populationScore d γ x X ≤ populationOpt d γ x := by
  have hq := plantedQuadratic_le x hX
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hcorr : 0 ≤ 1 - plantedQuadratic x X / (n : ℝ) ^ 2 := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by positivity)).mpr
    simpa using hq
  have hκ := sub_nonneg.mpr (abs_pairBias_le x)
  have hγ0 : 0 ≤ γ := hγ.1
  have hh : 0 ≤ γ * d * n * (1 - |pairBias x|) / 2 *
    (1 - plantedQuadratic x X / (n : ℝ) ^ 2) := by positivity
  linarith [populationScore_gap hn hd hγ x hsize hX]

theorem empiricalOpt_noise (hn : 2 ≤ n) {d γ : ℝ} (hd : 0 < d)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (x : Label n) (hsize : d * (1 + γ) ≤ n) (G : Graph n) :
    |empiricalOpt G - populationOpt d γ x| ≤ 2 * noiseSup d γ x G := by
  obtain ⟨X, hX, hmax, hle⟩ := empiricalOpt_is_max G
  have hlo := (abs_le.mp (empiricalScore_noise d γ x G (labelGram_mem x))).1
  change -(2 * noiseSup d γ x G) ≤ empiricalScore G (labelGram x) -
    populationOpt d γ x at hlo
  have hhi := (abs_le.mp (empiricalScore_noise d γ x G hX)).2
  have hpop := populationOpt_is_max hn hd hγ x hsize hX
  exact abs_le.mpr ⟨by linarith [hle _ (labelGram_mem x)], by linarith⟩

theorem communityFraction_mem (hn : 0 < n) (x : Label n) :
    communityFraction x ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hm : |labelMean x| ≤ 1 := by
    rw [labelMean, abs_div, abs_of_nonneg hnR.le]
    apply (div_le_iff₀ hnR).mpr
    calc
      |∑ i : Fin n, sign (x i)| ≤ ∑ i : Fin n, |sign (x i)| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := by
        have hs (i : Fin n) : |sign (x i)| = 1 := by cases x i <;> norm_num [sign, *]
        simp [hs]
  rw [communityFraction_eq]
  exact ⟨by linarith, by linarith [abs_nonneg (labelMean x)]⟩

/-- Population optimum bounds in terms of the minority fraction and the retained
signal `1 - |pairBias x|`. -/
theorem populationOpt_range (hn : 3 ≤ n) {d γ : ℝ} (hd : 0 < d)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (x : Label n) (hsize : d * (1 + γ) ≤ n) :
    γ * d * n * communityFraction x / 2 ≤ populationOpt d γ x ∧
    populationOpt d γ x ≤ min (γ * d * n * (1 - |pairBias x|))
      (4 * γ * d * n * communityFraction x) := by
  let q := communityFraction x
  let b := pairBias x
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < n := by omega
  have hn₂ : 2 ≤ n := by omega
  have hn₁ : 0 < (n : ℝ) - 1 := by linarith
  have hγ₀ : 0 ≤ γ := hγ.1
  have hq : q ∈ Set.Icc (0 : ℝ) (1 / 2) := communityFraction_mem hn₀ x
  have hb₀ : -(1 / 2 : ℝ) ≤ b := pairBias_lower hn x
  have hbabs : |b| ≤ 1 := abs_pairBias_le x
  have hb₁ : b ≤ 1 := (le_abs_self b).trans hbabs
  have hκ : 0 ≤ 1 - |b| := sub_nonneg.mpr hbabs
  have hqm : 1 - labelMean x ^ 2 = 4 * q * (1 - q) := by
    dsimp [q]
    rw [communityFraction_eq]
    nlinarith [sq_abs (labelMean x)]
  have hbm : ((n : ℝ) - 1) * (1 - b) = 4 * n * q * (1 - q) := calc
    _ = n * (1 - labelMean x ^ 2) := by
      dsimp [b]
      rw [pairBias_eq hn₂ x]
      field_simp [hn₁.ne']
      ring
    _ = _ := by rw [hqm]; ring
  have hval : populationOpt d γ x = γ * d * ((n : ℝ) - 1) / 2 * (1 - b ^ 2) :=
    populationOpt_eq hn₂ hd hγ x hsize
  have hminor : populationOpt d γ x = (2 * γ * d * n * q) * ((1 - q) * (1 + b)) := calc
    _ = (γ * d / 2) * (((n : ℝ) - 1) * (1 - b)) * (1 + b) := by rw [hval]; ring
    _ = _ := by rw [hbm]; ring
  have hcoef : 0 ≤ 2 * γ * d * n * q := by
    have := hq.1
    positivity
  have hlo : 1 / 4 ≤ (1 - q) * (1 + b) := by
    have h₁ : 1 / 2 ≤ 1 - q := by linarith [hq.2]
    have h₂ : 1 / 2 ≤ 1 + b := by linarith
    have hh := mul_le_mul h₁ h₂ (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by linarith : 0 ≤ 1 - q)
    nlinarith only [hh]
  have hhi : (1 - q) * (1 + b) ≤ 2 := by
    have h₁ : 1 - q ≤ 1 := by linarith [hq.1]
    have h₂ : 1 + b ≤ 2 := by linarith
    have hh := mul_le_mul h₁ h₂ (by linarith : 0 ≤ 1 + b) (show (0 : ℝ) ≤ 1 by norm_num)
    nlinarith only [hh]
  refine ⟨?_, le_min ?_ ?_⟩
  · rw [hminor]
    nlinarith only [mul_le_mul_of_nonneg_left hlo hcoef]
  · rw [hval, show 1 - b ^ 2 = (1 - |b|) * (1 + |b|) by nlinarith [sq_abs b]]
    calc
      _ = (γ * d * ((n : ℝ) - 1) * (1 - |b|)) * ((1 + |b|) / 2) := by ring
      _ ≤ γ * d * ((n : ℝ) - 1) * (1 - |b|) :=
        mul_le_of_le_one_right (by positivity) (by linarith)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hκ
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [hminor]
    nlinarith only [mul_le_mul_of_nonneg_left hhi hcoef]

/-- The second population score-gap bound, normalized by the population optimum. -/
theorem populationScore_gap_opt (hn : 3 ≤ n) {d γ : ℝ} (hd : 0 < d)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (x : Label n) (hsize : d * (1 + γ) ≤ n)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ elliptope n) :
    populationOpt d γ x / 2 * (1 - plantedQuadratic x X / (n : ℝ) ^ 2) ≤
      populationOpt d γ x - populationScore d γ x X := by
  have hn₂ : 2 ≤ n := by omega
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
  have hcorr : 0 ≤ 1 - plantedQuadratic x X / (n : ℝ) ^ 2 := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by positivity)).mpr
    simpa using plantedQuadratic_le x hX
  have hopt := (populationOpt_range hn hd hγ x hsize).2.trans (min_le_left _ _)
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hopt (by norm_num)) hcorr).trans
    (populationScore_gap hn₂ hd hγ x hsize hX)

/-- The all-one feasible matrix controls the edge-count fluctuation. -/
theorem edgeCount_noise (d γ : ℝ) (x : Label n) (G : Graph n) :
    |edgeCount G - (∫ H, edgeCount H ∂sbmMeasure d γ x)| ≤ noiseSup d γ x G := by
  obtain ⟨_, _, _, hmax⟩ := noiseSup_is_max d γ x G
  have h := hmax (labelGram (fun _ => true)) (labelGram_mem _)
  simp only [noiseScore, labelGram, sign, if_true, mul_one, edgeNoise,
    Finset.sum_sub_distrib] at h
  unfold edgeCount
  rw [integral_finsetSum Finset.univ (fun _ _ => Integrable.of_finite)]
  simpa only [integral_edgeValue] using h

/-- Score loss of an empirical witness bounds its planted quadratic deficit. -/
theorem witness_planted_deficit (hn : 3 ≤ n) {d γ : ℝ} (hd : 0 < d)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (x : Label n) (hsize : d * (1 + γ) ≤ n)
    (G : Graph n) {u : ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X ∈ elliptope n) (hpop : 0 < populationOpt d γ x)
    (hloss : empiricalOpt G - u ≤ empiricalScore G X) :
    1 - plantedQuadratic x X / (n : ℝ) ^ 2 ≤
      2 * (u + 4 * noiseSup d γ x G) / populationOpt d γ x := by
  have hn₂ : 2 ≤ n := by omega
  have hs := (abs_le.mp (empiricalOpt_noise hn₂ hd hγ x hsize G)).1
  have hx := (abs_le.mp (empiricalScore_noise d γ x G hX)).2
  have hgap := populationScore_gap_opt hn hd hγ x hsize hX
  apply (le_div_iff₀ hpop).mpr
  linarith

end PurePrivacy1694.SBMPartial
