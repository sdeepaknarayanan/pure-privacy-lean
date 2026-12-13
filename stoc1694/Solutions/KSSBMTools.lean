import Solutions.KSMainStatement
import Solutions.KSGraphModel

set_option autoImplicit false

/-!
# The stochastic block model on `Graph n`: probabilities and concentration

Source: STOC 2027 submission 1694, Lemma 8.4 (printed p.66).

`Solutions/KSMainStatement.lean` states the stochastic block model on
`Graph n = Edge n → Bool`. The concentration bound of
`Solutions/KSSparseConcentration.lean` is stated on `Fin (n.choose 2) → Bool`.
This file transports the bound along the edge enumeration
`KS1694Graph.edgeIndex n : Fin (n.choose 2) ≃ Edge n`.

* `eventProb_sbmLaw`, `eventProb_randomLabelSBM`: probabilities under the two
  discrete laws of the main statement, written with the product measure.
* `sbmMeasure_eq_map_law`: the product measure on `Graph n` is the image of the
  Bernoulli product on `Fin (n.choose 2) → Bool` under the reindexing.
* `sbm_lower_tail`, `sbm_upper_tail`: Lemma 8.4 and its mirror image for
  functions on `Graph n` that change by at most `Λ / n` when one pair changes.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators
open PurePrivacy1694.KSMain

namespace PurePrivacy1694.KSCert

variable {n : ℕ}

/-! ## Probabilities under the discrete laws -/

/-- Probabilities under the discrete law and under the product measure agree. -/
theorem eventProb_sbmLaw (d γ : ℝ) (x : Label n) (E : Set (Graph n)) :
    eventProb (sbmLaw d γ x) E = (sbmMeasure d γ x).real E := by
  unfold eventProb sbmLaw
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure, Measure.toPMF_toMeasure, measureReal_def]

/-- Under uniformly random labels, the probability of an event is the average
over labellings of its probability under the SBM with that labelling. -/
theorem eventProb_randomLabelSBM (d γ : ℝ) (n : ℕ) (E : Set (Label n × Graph n)) :
    eventProb (randomLabelSBM d γ n) E =
      (1 / (2 : ℝ) ^ n) * ∑ σ : Label n, (sbmMeasure d γ σ).real {G | (σ, G) ∈ E} := by
  have hcard : Fintype.card (Label n) = 2 ^ n := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hterm : ∀ σ : Label n,
      (PMF.uniformOfFintype (Label n) σ *
        ((sbmLaw d γ σ).map fun G => (σ, G)).toOuterMeasure E).toReal =
        (1 / (2 : ℝ) ^ n) * (sbmMeasure d γ σ).real {G | (σ, G) ∈ E} := by
    intro σ
    rw [ENNReal.toReal_mul, PMF.toOuterMeasure_map_apply, PMF.uniformOfFintype_apply, hcard,
      ← eventProb_sbmLaw]
    unfold eventProb
    congr 1
    simp
  unfold eventProb randomLabelSBM
  rw [PMF.toOuterMeasure_bind_apply, tsum_fintype, ENNReal.toReal_sum, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun σ _ => hterm σ
  · intro σ _
    refine ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ?_
    rw [PMF.toOuterMeasure_apply]
    exact PMF.tsum_coe_indicator_ne_top _ _

/-! ## Reindexing along the edge enumeration -/

/-- The SBM measure on `Graph n` is the image of the Bernoulli product law on
`Fin (n.choose 2) → Bool` under reindexing along `KS1694Graph.edgeIndex n`. -/
theorem sbmMeasure_eq_map_law (d γ : ℝ) (x : Label n) :
    sbmMeasure d γ x =
      (KS1694SparseConcentration.law fun k => edgeProb d γ x (KS1694Graph.edgeIndex n k)).map
        (fun ω => ω ∘ (KS1694Graph.edgeIndex n).symm) := by
  have h := Measure.pi_map_piCongrLeft (KS1694Graph.edgeIndex n) (β := fun _ : Edge n => Bool)
    (fun e => bernoulliMeasure true false (edgeProb d γ x e))
  unfold sbmMeasure KS1694SparseConcentration.law
  rw [← h]
  congr 1
  funext ω e
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]

/-! ## The edge probabilities -/

/-- When `d (1 + γ) ≤ n` and `γ ∈ [0, 1]`, the clipping in `edgeProb` is inactive. -/
private theorem edgeProb_coe (hn : 0 < n) {d γ : ℝ} (hd : 0 < d) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (x : Label n) (hsize : d * (1 + γ) ≤ n) (e : Edge n) :
    (edgeProb d γ x e : ℝ) = d / n * (1 + γ * sign (x e.val.1) * sign (x e.val.2)) ∧
      (edgeProb d γ x e : ℝ) ≤ d * (1 + γ) / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hγ0, hγ1⟩ := hγ
  have hs : sign (x e.val.1) * sign (x e.val.2) = 1 ∨
      sign (x e.val.1) * sign (x e.val.2) = -1 := by
    cases x e.val.1 <;> cases x e.val.2 <;> simp [sign]
  have hlo : 0 ≤ d / n * (1 + γ * sign (x e.val.1) * sign (x e.val.2)) := by
    apply mul_nonneg (div_pos hd hnR).le
    rw [mul_assoc]
    rcases hs with h | h <;> rw [h] <;> linarith
  have hle : d / n * (1 + γ * sign (x e.val.1) * sign (x e.val.2)) ≤ d * (1 + γ) / n := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hnR.le
    apply mul_le_mul_of_nonneg_left _ hd.le
    rw [mul_assoc]
    rcases hs with h | h <;> rw [h] <;> linarith
  have hhi : d / n * (1 + γ * sign (x e.val.1) * sign (x e.val.2)) ≤ 1 :=
    hle.trans ((div_le_one hnR).mpr hsize)
  have hval : (edgeProb d γ x e : ℝ) =
      d / n * (1 + γ * sign (x e.val.1) * sign (x e.val.2)) := by
    change max 0 (min 1 (d / n * (1 + γ * sign (x e.val.1) * sign (x e.val.2)))) = _
    rw [min_eq_right hhi, max_eq_right hlo]
  exact ⟨hval, hval.le.trans hle⟩

/-! ## Bounded differences -/

/-- A function on `Graph n` that changes by at most `Λ / n` between edge-adjacent
graphs has coordinate differences at most `Λ / n` after reindexing. -/
private theorem coordinateBound_reindex (f : Graph n → ℝ) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hf : ∀ G G' : Graph n, EdgeAdjacent G G' → |f G - f G'| ≤ Λ / n) :
    KS1694SparseConcentration.CoordinateBound
      (fun ω : Fin (n.choose 2) → Bool => f (ω ∘ (KS1694Graph.edgeIndex n).symm)) (Λ / n) := by
  intro i ω ω' h
  by_cases hi : ω i = ω' i
  · have hω : ω = ω' := by
      funext j
      by_cases hj : j = i
      · rw [hj]
        exact hi
      · exact h j hj
    rw [hω, sub_self, abs_zero]
    positivity
  · apply hf
    refine ⟨KS1694Graph.edgeIndex n i, ?_, ?_⟩
    · simpa using hi
    · intro e' he'
      apply h
      intro hcontra
      apply he'
      rw [← hcontra, Equiv.apply_symm_apply]

/-! ## Concentration -/

/-- Lower tail (Lemma 8.4) for the SBM on `Graph n`. -/
theorem sbm_lower_tail (hn : 0 < n) {d γ : ℝ} (hd : 0 < d) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (x : Label n) (hsize : d * (1 + γ) ≤ n) (f : Graph n → ℝ) {Λ t : ℝ} (hΛ : 0 < Λ)
    (ht : 0 < t) (hf : ∀ G G' : Graph n, EdgeAdjacent G G' → |f G - f G'| ≤ Λ / n) :
    (sbmMeasure d γ x).real {G | f G ≤ (∫ G', f G' ∂sbmMeasure d γ x) - t} ≤
      Real.exp (-(n : ℝ) * t ^ 2 / (2 * (d * Λ ^ 2 + Λ * t / 3))) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hφ : Measurable
      (fun ω : Fin (n.choose 2) → Bool => ω ∘ (KS1694Graph.edgeIndex n).symm) :=
    measurable_of_finite _
  have hp : ∀ k : Fin (n.choose 2),
      (edgeProb d γ x (KS1694Graph.edgeIndex n k) : ℝ) ≤ 2 * d / n := by
    intro k
    apply (edgeProb_coe hn hd hγ x hsize (KS1694Graph.edgeIndex n k)).2.trans
    apply div_le_div_of_nonneg_right _ hnR.le
    nlinarith [hγ.2]
  rw [sbmMeasure_eq_map_law,
    integral_map hφ.aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    map_measureReal_apply hφ (Set.toFinite _).measurableSet]
  exact KS1694SparseConcentration.lemma8_4 hn
    (fun k => edgeProb d γ x (KS1694Graph.edgeIndex n k))
    (fun ω => f (ω ∘ (KS1694Graph.edgeIndex n).symm)) hd hΛ ht hp
    (coordinateBound_reindex f hΛ.le hf)

/-- Upper tail for the SBM on `Graph n`. -/
theorem sbm_upper_tail (hn : 0 < n) {d γ : ℝ} (hd : 0 < d) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (x : Label n) (hsize : d * (1 + γ) ≤ n) (f : Graph n → ℝ) {Λ t : ℝ} (hΛ : 0 < Λ)
    (ht : 0 < t) (hf : ∀ G G' : Graph n, EdgeAdjacent G G' → |f G - f G'| ≤ Λ / n) :
    (sbmMeasure d γ x).real {G | (∫ G', f G' ∂sbmMeasure d γ x) + t ≤ f G} ≤
      Real.exp (-(n : ℝ) * t ^ 2 / (2 * (d * Λ ^ 2 + Λ * t / 3))) := by
  have h := sbm_lower_tail hn hd hγ x hsize (fun G => -f G) hΛ ht (fun G G' hGG' => by
    rw [neg_sub_neg, abs_sub_comm]
    exact hf G G' hGG')
  rw [integral_neg] at h
  have hset : {G | (∫ G', f G' ∂sbmMeasure d γ x) + t ≤ f G} =
      {G | -f G ≤ -(∫ G', f G' ∂sbmMeasure d γ x) - t} := by
    ext G
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro hG <;> linarith
  rw [hset]
  exact h

end PurePrivacy1694.KSCert
