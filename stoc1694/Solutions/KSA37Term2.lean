import Solutions.KSEnvelopeClose
import Solutions.KSA37UtilityRat

set_option autoImplicit false

/-!
# Term 2 of (A.62): the comparison family of Algorithm A.37 on useful graphs

Source: STOC 2027 submission 1694, the proof of Proposition A.23 and Theorem 8.1 (printed
pp.250–251), the paragraph from "On that event, Lemma A.26 preserves the latent-tail and
planted-signal bounds used in Lemma 8.18" to "Therefore, `P_G` has failure probability at most
`2e^{2ξ} C_u e^{-c_u n}`", which is term 2 of (A.62); the cached-density comparison (A.42) of
Lemma A.29 (printed p.239), the phase comparison (8.46) (Lemma 8.17), the localization comparison
(8.45) (Lemma 8.16) and Lemma 8.18 (printed pp.77–79).

1. **One graph, one RIP sketch** (`term2_sketch`). For a certified graph `G`, an RIP sketch `T`
   and valid, localized component data `D G T` whose chart has planted signal `√b/4` on the
   rational ball `B̂` of Lemma A.26, the rounded comparison law of `p̄_{G,T}`
   (`pbarMeasure`, the density `pbarSym` of `KSField` on `ℬ_R`, rounded with the kernel (A.46))
   gives absolute overlap below `a_*` with probability at most `2e^{2ξ} · 11 e^{-c_u n}`.
   The chain is pointwise on `ℬ_R` (`pbarSym_le_full`): (A.42) at `e^{ξ/8}`
   (`pbarSym_symDensity`), Lemma 8.17 (`lemma8_17_density`), Lemma 8.16 (`lemma8_16`), and the
   identification of `KSCompare.fullDensity` with the density of
   `KSUtility.comparisonBallLaw` for the latent Gibbs law (`fullDensity_eq_gibbs`,
   `comparisonBallLaw_eq`). Then `KSUtility.a62_term2` (Lemma 8.18 with
   `e^ξ 2^{1−α}(1+θ_n)^α ≤ 2e^{2ξ}`, `utility_envelope`) applies with the latent tail
   `≤ e^{-9n}` of `ComponentData.Localized` and the decoder `φ = u` on `B̂` (any fixed unit
   vector off `B̂`).
2. **The comparison family** (`hterm2_graph`, `hterm2_useful`). Averaging over the RIP law of
   the sketches with `KSField.Pbar_eq_density` gives term 2 for `P̄_G = Pbar …` on every
   certified graph with the planted-signal input, and, on the useful event (A.29), the
   hypothesis `hterm2` of `KSA37.A37UtilityClause` verbatim. The symmetrization is on labels;
   the failure event is invariant under the label flip, and `Pbar_eq_density` already writes
   `P̄_G` through the symmetric density `p̄_{G,T}`.
3. **Utility with (A.50) and term 2 discharged** (`certified_of_useful`,
   `A37UtilityClause_closed`, `a37Law_utility_rat_closed`, `a37Law_utility_rat_closed_LV07`).
   Useful graphs are certified (Lemma A.24 with the gap `2h` and `numericalDepth_deep_margin`),
   `hTVin` is `KSField.hTVin_A50`, and `hterm2` is item 2.

## Remaining hypotheses (all in `A37UtilityClosed`)

* Cited: `KSCached.WalkConstant C` (from `LV07Isoperimetry`, `LV07Mixing` by
  `KSCached.exists_walkConstant`), `PrekopaMarginal`.
* Public-parameter facts: `FieldParams`, `WalkParams`, `Term2Params` (the inputs carry
  `α, R, σ, M` of `prm`), `ParamsMatch`, `0 < C_σ`, `Z0` compact of positive volume
  (`Z0 = publicCube m`: `KS1694Latent.publicCube_compact`, `KSLocal.publicCube_volume_pos`).
* Oracle specifications: `A28Spec` (Lemma A.28), `A24Spec` (Lemma A.24), `A35Holds`
  (`KSA37.dyadicFinite_A35` for `dyadicFinite`).
* RIP probability `1 − e^{-12n}` (`KSField.rip_prob_of_RandomSignRIP`).
* Component data, for certified `G` and RIP `T`: `Valid` (Lemmas 8.13, A.26), `Localized`
  (`ComponentData.localized_of_lemmaA26` from `KSLocal.lemmaA26_params`); for useful `G` and
  RIP `T`: the planted signal `|⟪u(z), v*⟫| ≥ √b/4` on `B̂` (`KSEigen.lemma8_13_signal` on
  the ball of Lemma A.26, with `|⟪w_G, v*⟫| ≥ √(b−ν)` from the useful event, first step of
  (8.28), and `prm.signal_margin`).

## Deviations from the paper

* As recorded in `KSA37Utility`, term 2 is stated for the comparison family `P̄_G` (the paper
  writes `P_G`); (A.42) controls `P̄_G`.
* The comparison (A.42) is used at `e^{ξ/8}` (proved in `KSField`) and weakened to `e^{ξ}`
  in the constant `e^{ξ}2^{1−α}(1+θ_n)^α` of `a62_term2`.
* The decoder of the full powered law is any measurable unit vector field equal to `u` on
  `B̂`. Lemma 8.16 holds for every such decoder, so the bound does not depend on the
  tie-breaking of the top eigenvector off `B̂`.
-/

open MeasureTheory ProbabilityTheory Metric
open scoped ENNReal BigOperators RealInnerProductSpace

namespace PurePrivacy1694.KSField

open PurePrivacy1694.Cited PurePrivacy1694.KS.Powered PurePrivacy1694.KS.GaussianEnvelope
  PurePrivacy1694.KS.PoweredComparison PurePrivacy1694.KSCompare

noncomputable section

/-! ## 1. Glue between `KSCompare`, `KSUtility` and the algorithm's kernels -/

section Glue

variable {m n : ℕ}

/-- The Gibbs law is the normalized density measure. -/
private lemma gibbsLaw_coe' (ν : Measure (E m)) (s : E m → ℝ)
    (h0 : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))) ≠ 0)
    (htop : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))) ≠ ∞) :
    (gibbsLaw ν s h0 htop : Measure (E m)) =
      (densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))))⁻¹ •
        ν.withDensity (fun z => ENNReal.ofReal (Real.exp (s z))) := rfl

/-- The Gaussian mixture of the Gibbs law is the Gibbs-weighted mixture over the normalizer. -/
private lemma gaussianMixture_gibbs (ν : Measure (E m)) (s : E m → ℝ) (hs : Measurable s)
    (h0 : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))) ≠ 0)
    (htop : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))) ≠ ∞)
    (κ : ℝ) (φ : E m → E n) (y : E n) :
    gaussianMixture (gibbsLaw ν s h0 htop : Measure (E m)) κ φ y =
      (densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))))⁻¹ *
        weightedMixture ν s (pairKernel κ φ) y := by
  rw [gibbsLaw_coe', gaussianMixture, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hs.exp.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), smul_eq_mul]
  rfl

/-- Normalization removes a positive finite factor. -/
private lemma normalizedValue_smul {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ≥0∞) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ∞) (x : X) :
    normalizedValue μ (fun y => c * f y) x = normalizedValue μ f x := by
  unfold normalizedValue densityNormalizer
  rw [lintegral_const_mul' c f hct, ENNReal.mul_inv (Or.inl hc0) (Or.inl hct)]
  calc c⁻¹ * (∫⁻ y, f y ∂μ)⁻¹ * (c * f x) = (c⁻¹ * c) * ((∫⁻ y, f y ∂μ)⁻¹ * f x) := by ring
    _ = (∫⁻ y, f y ∂μ)⁻¹ * f x := by rw [ENNReal.inv_mul_cancel hc0 hct, one_mul]

/-- `KSCompare.fullDensity` (the density of `p_G^{B_R}` with Gibbs weights) is the density of
the powered Gaussian mixture of the normalized Gibbs law. -/
private lemma fullDensity_eq_gibbs (μ : Measure (E n)) (ν : Measure (E m)) (s : E m → ℝ)
    (hs : Measurable s)
    (h0 : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))) ≠ 0)
    (htop : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))) ≠ ∞)
    {α : ℝ} (hα : 0 ≤ α) (κ : ℝ) (φ : E m → E n) (y : E n) :
    fullDensity μ ν α κ s φ y =
      (normalizedValue μ (poweredMixtureDensity (gibbsLaw ν s h0 htop : Measure (E m)) α κ φ)
        y).toReal := by
  have hc0 : (densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))))⁻¹ ^ α ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.inv_pos.mpr htop) (ENNReal.inv_ne_top.mpr h0)).ne'
  have hct : (densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))))⁻¹ ^ α ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hα (ENNReal.inv_ne_top.mpr h0)
  have e : poweredMixtureDensity (gibbsLaw ν s h0 htop : Measure (E m)) α κ φ =
      fun y => (densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))))⁻¹ ^ α *
        poweredWeightedDensity ν α s (pairKernel κ φ) y := by
    funext y
    rw [poweredMixtureDensity, gaussianMixture_gibbs ν s hs h0 htop,
      ENNReal.mul_rpow_of_nonneg _ _ hα]
    rfl
  rw [e, normalizedValue_smul μ _ hc0 hct]
  rfl

/-- The comparison law `p_G^{B_R}` of Lemma 8.18 is a density measure on `ℬ_R`. -/
private lemma comparisonBallLaw_eq (ν : Measure (E m)) [IsProbabilityMeasure ν]
    (φ : E m → E n) (hφ1 : ∀ z, ‖φ z‖ = 1) (α σ R : ℝ) (hα : 0 ≤ α) (hR : 0 < R) :
    (KSUtility.comparisonBallLaw ν φ hφ1 α σ R hα hR : Measure (E n)) =
      (volume.restrict (closedBall (0 : E n) R)).withDensity
        (normalizedValue (volume.restrict (closedBall (0 : E n) R))
          (poweredMixtureDensity ν α ((n : ℝ) / σ ^ 2) φ)) := by
  unfold KSUtility.comparisonBallLaw poweredGaussianLaw
  exact normalizedDensity_eq_withDensity _ _ _ _

/-- The rounding kernel (8.34) of Lemma 8.18 is the algorithm's rounding kernel (A.46). -/
private lemma roundingKernel_eq {M : ℝ} (hM : 0 < M) :
    (KSUtility.roundingKernel (n := n) M) = fun y => KSWalkSim.roundKernel M y := by
  funext y
  rw [KSWalkSim.roundKernel_eq_sourceLaw hM]
  unfold KSUtility.roundingKernel KS1694BallRounding.ballRoundingLaw KS1694Rounding.sourceLaw
    KS1694Rounding.clippedLaw
  congr 1
  funext i
  unfold KS1694BallRounding.ballBiases KS1694Rounding.biases
  congr 1
  have := hM.ne'
  field_simp

/-- The failure event of Lemma 8.18 is the failure event of Theorem 8.1. -/
private lemma overlap_set_eq (x : KSMain.Label n) (c : ℝ) :
    {ω : Fin n → Bool | |KS1694Rounding.overlap (fun i => KSMain.sign (x i)) ω| < c} =
      {ω | KSMain.absOverlap ω x < c} := by
  ext ω
  simp only [Set.mem_ofPred_eq]
  have h : |KS1694Rounding.overlap (fun i => KSMain.sign (x i)) ω| = KSMain.absOverlap ω x := by
    unfold KS1694Rounding.overlap KSMain.absOverlap
    rw [Fintype.card_fin, abs_div, Nat.abs_cast]
    rfl
  rw [h]

/-- Planted signs are `±1`. -/
private lemma sign_cases (x : KSMain.Label n) (i : Fin n) :
    KSMain.sign (x i) = 1 ∨ KSMain.sign (x i) = -1 := by
  unfold KSMain.sign
  cases x i <;> simp

/-- The Gibbs law on `𝒵` gives `Bᶜ` the mass of `𝒵 \ B`. -/
private lemma gibbs_compl_eq' {Z0 B : Set (E m)} (hZ0 : MeasurableSet Z0) (hB : MeasurableSet B)
    (s : E m → ℝ)
    (h0 : densityNormalizer (volume.restrict Z0) (fun z => ENNReal.ofReal (Real.exp (s z))) ≠ 0)
    (htop : densityNormalizer (volume.restrict Z0) (fun z => ENNReal.ofReal (Real.exp (s z))) ≠ ∞) :
    (gibbsLaw (volume.restrict Z0) s h0 htop : Measure (E m)) Bᶜ =
      (gibbsLaw (volume.restrict Z0) s h0 htop : Measure (E m)) (Z0 \ B) := by
  unfold gibbsLaw
  rw [normalizedDensity_apply _ _ _ _ _ hB.compl, normalizedDensity_apply _ _ _ _ _ (hZ0.diff hB),
    Measure.restrict_restrict hB.compl, Measure.restrict_restrict (hZ0.diff hB)]
  have hset : Bᶜ ∩ Z0 = (Z0 \ B) ∩ Z0 := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]
    tauto
  rw [hset]

/-- The latent tail of Lemma A.26 for the Gibbs law: `μ_G(B̂ᶜ) ≤ e^{-9n}`. -/
private lemma gibbs_tail_le {D : ComponentData m n} {Z0 : Set (E m)} {β : ℝ}
    (hL : D.Localized Z0 β) (hZ0 : MeasurableSet Z0)
    (h0 : densityNormalizer (volume.restrict Z0)
      (fun z => ENNReal.ofReal (Real.exp ((n : ℝ) * β * D.F z))) ≠ 0)
    (htop : densityNormalizer (volume.restrict Z0)
      (fun z => ENNReal.ofReal (Real.exp ((n : ℝ) * β * D.F z))) ≠ ∞) :
    (gibbsLaw (volume.restrict Z0) (fun z => (n : ℝ) * β * D.F z) h0 htop : Measure (E m))
      (closedBall D.c D.ρ)ᶜ ≤ ENNReal.ofReal (Real.exp (-9 * n)) := by
  rw [gibbs_compl_eq' hZ0 measurableSet_closedBall]
  exact hL.tail h0 htop

/-- The latent tail in the real form used by `KSCompare`. -/
private lemma gibbs_tail_real {D : ComponentData m n} {Z0 : Set (E m)} {β : ℝ}
    (hL : D.Localized Z0 β) (hZ0 : MeasurableSet Z0)
    (h0 : densityNormalizer (volume.restrict Z0)
      (fun z => ENNReal.ofReal (Real.exp ((n : ℝ) * β * D.F z))) ≠ 0)
    (htop : densityNormalizer (volume.restrict Z0)
      (fun z => ENNReal.ofReal (Real.exp ((n : ℝ) * β * D.F z))) ≠ ∞) :
    (gibbsLaw (volume.restrict Z0) (fun z => (n : ℝ) * β * D.F z) h0 htop : Measure (E m)).real
      (closedBall D.c D.ρ)ᶜ ≤ Real.exp (-9 * n) := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (gibbs_tail_le hL hZ0 h0 htop)

/-- The RIP law of the sketches is carried by the RIP sketches. -/
private lemma ripLaw_ae' {Sk : Type} [Fintype Sk] [Nonempty Sk] [MeasurableSpace Sk]
    [MeasurableSingletonClass Sk] (rip : Sk → Prop) (hex : ∃ T, rip T) :
    ∀ᵐ t ∂(ripLaw rip).toMeasure, rip t := by
  classical
  rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff _ (Set.toFinite _).measurableSet,
    Set.disjoint_left]
  intro t ht hnt
  apply hnt
  unfold ripLaw at ht
  split_ifs at ht with h
  · rw [PMF.mem_support_uniformOfFinset_iff] at ht
    exact (Finset.mem_filter.mp ht).2
  · exfalso
    obtain ⟨T, hT⟩ := hex
    exact h ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩⟩

/-- The (A.50) RIP bound `P(rip) ≥ 1 - e^{-12n}` with `n ≥ 1` gives an RIP sketch. -/
private lemma exists_rip_of_prob' {Sk : Type} [Fintype Sk] [Nonempty Sk] {rip : Sk → Prop}
    (hn : 1 ≤ n)
    (hrip : 1 - Real.exp (-12 * n) ≤ KSMain.eventProb (KSA37.sketchLaw Sk) {T | rip T}) :
    ∃ T, rip T := by
  by_contra h
  push Not at h
  have hempty : {T | rip T} = (∅ : Set Sk) := by
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact h T
  rw [hempty] at hrip
  have h0 : KSMain.eventProb (KSA37.sketchLaw Sk) ∅ = 0 := by simp [KSMain.eventProb]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlt : Real.exp (-12 * n) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- `e^{-9n} ≤ 1/2` for `n ≥ 1`. -/
private lemma exp_neg_nine_le_half (hn : 1 ≤ n) : Real.exp (-9 * (n : ℝ)) ≤ 1 / 2 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := Real.add_one_le_exp (9 * (n : ℝ))
  rw [show -9 * (n : ℝ) = -(9 * n) by ring, Real.exp_neg, inv_eq_one_div,
    div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  linarith

/-- A finite sum commutes with integration over a countable discrete space. -/
private lemma sum_lintegral_swap {Θ X : Type*} [MeasurableSpace Θ] [Countable Θ]
    [MeasurableSingletonClass Θ] (π : Measure Θ) (s : Finset X) (F : X → Θ → ℝ≥0∞) :
    ∑ x ∈ s, ∫⁻ t, F x t ∂π = ∫⁻ t, ∑ x ∈ s, F x t ∂π :=
  (lintegral_finsetSum s fun _ _ => measurable_of_countable _).symm

end Glue

/-! ## 2. One graph and one RIP sketch -/

/-- **The public parameters of Lemma 8.18 inside the inputs of Algorithm A.37**: the flattening
power `α` (A.19), the output radius `R` and smoothing scale `σ` (A.20), and the rounding scale
`M` (A.21) carried by the inputs `I` (and the `σ` of `FieldParams`) are those of `prm`, which
holds by construction when `I` is built from `prm`. -/
structure Term2Params {d γ ε : ℝ} {K L η : ℚ} {RIPConst : ℚ → ℕ → Prop}
    (prm : KSParams.KSPublicParams d γ ε K L η RIPConst) {n : ℕ} {Sk Tp : Type}
    (I : KSA37.A37Inputs n Sk Tp) (σ : ℝ) : Prop where
  /-- (A.19): the flattening power. -/
  α_eq : I.α = (prm.α : ℝ)
  /-- (A.20): the output radius. -/
  R_eq : I.R = (prm.R : ℝ)
  /-- (A.20): the smoothing scale. -/
  σ_eq : σ = (prm.σ : ℝ)
  /-- (A.21): the rounding scale. -/
  Mr_eq : I.Mr = (prm.M : ℝ)

section Sketch

open PurePrivacy1694.KSA37

variable {n : ℕ} {Sk Tp : Type} [Fintype Sk] [Nonempty Sk] [Fintype Tp] [Nonempty Tp]
  (I : A37Inputs n Sk Tp)

/-- **The comparison law `p̄_{G,T}` of Lemma A.29** as a measure: density `pbarSym` on `ℬ_R`
(the symmetrization of the averaged cached law `p̄⁺_{G,T}`). -/
def pbarMeasure (logJ : KSMain.Graph n → Sk → E n → ℝ) (ζ : ℝ) (G : KSMain.Graph n) (T : Sk) :
    Measure (E n) :=
  (volume.restrict (closedBall (0 : E n) I.R)).withDensity
    fun y => ENNReal.ofReal (pbarSym I logJ ζ G T y)

/-- `p̄_{G,T}` is measurable on certified graphs and RIP sketches with valid data. -/
private lemma measurable_pbarSym (hPre : PrekopaMarginal) {m : ℕ} {β σ Cσ ζ ϑ Wout : ℝ}
    (D : KSMain.Graph n → Sk → ComponentData m n) (rip : Sk → Prop)
    (hP : FieldParams I β σ ζ ϑ) (hCσ : 0 < Cσ)
    (hA28 : I.A28Spec (logJOf β σ Cσ D) rip ζ ϑ Wout) {G : KSMain.Graph n}
    (hG : I.certified G) {T : Sk} (hT : rip T) (hD : (D G T).Valid β σ I.R) :
    Measurable (pbarSym I (logJOf β σ Cσ D) ζ G T) := by
  have hS := cachedSetting_A29 I hPre D rip hP hCσ hA28 hG hT hD
  have hav : Measurable (avgDensity (cacheMeasure I) (fieldW I G T)
      (accEvent I (logJOf β σ Cσ D) ζ G T)) := by
    unfold avgDensity
    exact Finset.measurable_sum _ fun ω _ =>
      ((hS.measurable_weight.comp measurable_prodMk_left).div_const _).const_mul _
  unfold pbarSym
  exact (hav.add (hav.comp measurable_neg)).div_const 2

/-- **The pointwise chain of term 2** on `ℬ_R`: (A.42) at `e^{ξ/8}`, Lemma 8.17 (`2^{1−α}`) and
Lemma 8.16 (`(1+θ_n)^α`) bound `p̄_{G,T}` by the density of the full powered law of the latent
Gibbs law with any unit decoder `φ = ±u` on `B̂`. -/
private lemma pbarSym_le_full (hPre : PrekopaMarginal) {m : ℕ} {β σ Cσ ζ ϑ Wout : ℝ}
    (D : KSMain.Graph n → Sk → ComponentData m n) (rip : Sk → Prop)
    (hP : FieldParams I β σ ζ ϑ) (hCσ : 0 < Cσ)
    (hA28 : I.A28Spec (logJOf β σ Cσ D) rip ζ ϑ Wout)
    {Z0 : Set (E m)} (hZc : IsCompact Z0)
    {G : KSMain.Graph n} (hG : I.certified G) {T : Sk} (hT : rip T)
    (hD : (D G T).Valid β σ I.R) (hL : (D G T).Localized Z0 β)
    (hscale : 2 * I.R / σ ^ 2 ≤ 9 / 2)
    (φ : E m → E n) (hφ1 : ∀ z, ‖φ z‖ = 1)
    (hφu : ∀ z ∈ closedBall (D G T).c (D G T).ρ, φ z = (D G T).u z ∨ φ z = -(D G T).u z)
    (h0 : densityNormalizer (volume.restrict Z0)
      (fun z => ENNReal.ofReal (Real.exp ((n : ℝ) * β * (D G T).F z))) ≠ 0)
    (htop : densityNormalizer (volume.restrict Z0)
      (fun z => ENNReal.ofReal (Real.exp ((n : ℝ) * β * (D G T).F z))) ≠ ∞)
    (y : E n) (hy : ‖y‖ ≤ I.R) :
    pbarSym I (logJOf β σ Cσ D) ζ G T y ≤
      Real.exp (I.ξ / 8) * (2 : ℝ) ^ (1 - I.α) * (1 + 2 * Real.exp (-9 * n / 2)) ^ I.α *
        (normalizedValue (volume.restrict (closedBall (0 : E n) I.R))
          (poweredMixtureDensity (gibbsLaw (volume.restrict Z0)
            (fun z => (n : ℝ) * β * (D G T).F z) h0 htop : Measure (E m)) I.α
            ((n : ℝ) / σ ^ 2) φ) y).toReal := by
  have hn := hP.one_le_n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ := hP.σ_pos
  have hR := I.R_pos
  have hα0 := hP.α_nonneg
  have hα1 : I.α ≤ 1 := by linarith [hP.α_le_half]
  have hs : Measurable (fun z => (n : ℝ) * β * (D G T).F z) :=
    (continuous_const.mul hL.contF).measurable
  have hκ : (0 : ℝ) ≤ (n : ℝ) / σ ^ 2 := by positivity
  have hfin : IsFiniteMeasure (volume.restrict (closedBall (0 : E n) I.R)) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hμ0 : volume.restrict (closedBall (0 : E n) I.R) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]; exact (measure_closedBall_pos volume 0 hR).ne'
  have hball : ∀ᵐ y ∂(volume.restrict (closedBall (0 : E n) I.R)), ‖y‖ ≤ I.R :=
    (ae_restrict_mem measurableSet_closedBall).mono fun y hy => mem_closedBall_zero_iff.mp hy
  have htail := gibbs_tail_real hL hZc.measurableSet h0 htop
  have hsmall := exp_neg_nine_le_half hn
  have h9 : 2 * ((n : ℝ) / σ ^ 2) * I.R ≤ 9 * n / 2 := by
    have e : 2 * ((n : ℝ) / σ ^ 2) * I.R = n * (2 * I.R / σ ^ 2) := by ring
    rw [e]
    nlinarith
  have hum : AEMeasurable (D G T).u
      ((volume.restrict Z0).restrict (closedBall (D G T).c (D G T).ρ)) :=
    (hD.contDiff.continuousOn.mono hD.ball_sub).aemeasurable measurableSet_closedBall
  -- (A.42)
  have h42 := (pbarSym_symDensity I hPre D rip hP hCσ hA28 hG hT hD
    (Measure.restrict_restrict_of_subset hL.ball_sub) hy).1
  -- Lemma 8.17
  obtain ⟨_, ⟨hl0, hltop⟩⟩ := component_normalizer (volume.restrict Z0) _ h0 htop
    measurableSet_closedBall hD.unit hκ hα0 htail (by linarith)
    (volume.restrict (closedBall (0 : E n) I.R)) hμ0 hball
  have h817 := (lemma8_17_density (volume.restrict (closedBall (0 : E n) I.R)) I.α
    (component (volume.restrict Z0) ((n : ℝ) / σ ^ 2) (fun z => (n : ℝ) * β * (D G T).F z)
      (closedBall (D G T).c (D G T).ρ) (D G T).u true)
    (component (volume.restrict Z0) ((n : ℝ) / σ ^ 2) (fun z => (n : ℝ) * β * (D G T).F z)
      (closedBall (D G T).c (D G T).ρ) (D G T).u false)
    (Filter.Eventually.of_forall fun _ => component_nonneg _ _ _ _ _ _ _)
    (Filter.Eventually.of_forall fun _ => component_nonneg _ _ _ _ _ _ _) hα0 hα1 hl0 hltop y
    (component_nonneg _ _ _ _ _ _ _) (component_nonneg _ _ _ _ _ _ _)).2
  rw [sumPoweredDensity_eq_poweredDensity] at h817
  change symDensity (volume.restrict (closedBall (0 : E n) I.R)) (volume.restrict Z0) I.α
      ((n : ℝ) / σ ^ 2) (fun z => (n : ℝ) * β * (D G T).F z) (closedBall (D G T).c (D G T).ρ)
      (D G T).u y ≤
    (2 : ℝ) ^ (1 - I.α) * locDensity (volume.restrict (closedBall (0 : E n) I.R))
      (volume.restrict Z0) I.α ((n : ℝ) / σ ^ 2) (fun z => (n : ℝ) * β * (D G T).F z)
      (closedBall (D G T).c (D G T).ρ) (D G T).u y at h817
  -- Lemma 8.16
  have h816 := (lemma8_16 (volume.restrict Z0) _ hs h0 htop measurableSet_closedBall (D G T).u φ
    hum hD.unit hφ1 hφu n hκ hα0 htail le_rfl hsmall h9
    (volume.restrict (closedBall (0 : E n) I.R)) hμ0 hball y hy).2
  rw [fullDensity_eq_gibbs _ _ _ hs h0 htop hα0] at h816
  have hp1 : 0 ≤ (2 : ℝ) ^ (1 - I.α) := Real.rpow_nonneg (by norm_num) _
  have he := (Real.exp_pos (I.ξ / 8)).le
  refine (h42.trans (mul_le_mul_of_nonneg_left
    (h817.trans (mul_le_mul_of_nonneg_left h816 hp1)) he)).trans (le_of_eq ?_)
  ring

/-- **The envelope of term 2** on events: `p̄_{G,T}(A) ≤ e^ξ 2^{1−α}(1+θ_n)^α p_G^{B_R}(A)`,
the hypothesis `henv` of `KSUtility.a62_term2` for the latent Gibbs law. -/
private lemma pbarMeasure_env {d γ ε : ℝ} {K L η : ℚ} {RIPConst : ℚ → ℕ → Prop}
    (prm : KSParams.KSPublicParams d γ ε K L η RIPConst)
    (hPre : PrekopaMarginal) {m : ℕ} {β σ Cσ ζ ϑ Wout : ℝ}
    (D : KSMain.Graph n → Sk → ComponentData m n) (rip : Sk → Prop)
    (hP : FieldParams I β σ ζ ϑ) (hT2 : Term2Params prm I σ) (hξ : I.ξ = (prm.ξ : ℝ))
    (hCσ : 0 < Cσ) (hA28 : I.A28Spec (logJOf β σ Cσ D) rip ζ ϑ Wout)
    {Z0 : Set (E m)} (hZc : IsCompact Z0)
    {G : KSMain.Graph n} (hG : I.certified G) {T : Sk} (hT : rip T)
    (hD : (D G T).Valid β σ I.R) (hL : (D G T).Localized Z0 β)
    (φ : E m → E n) (hφ1 : ∀ z, ‖φ z‖ = 1)
    (hφu : ∀ z ∈ closedBall (D G T).c (D G T).ρ, φ z = (D G T).u z ∨ φ z = -(D G T).u z)
    (h0 : densityNormalizer (volume.restrict Z0)
      (fun z => ENNReal.ofReal (Real.exp ((n : ℝ) * β * (D G T).F z))) ≠ 0)
    (htop : densityNormalizer (volume.restrict Z0)
      (fun z => ENNReal.ofReal (Real.exp ((n : ℝ) * β * (D G T).F z))) ≠ ∞) :
    ∀ A, MeasurableSet A → pbarMeasure I (logJOf β σ Cσ D) ζ G T A ≤
      ENNReal.ofReal (Real.exp prm.ξ * (2 : ℝ) ^ (1 - (prm.α : ℝ)) *
          (1 + KSParams.theta n) ^ (prm.α : ℝ)) *
        (KSUtility.comparisonBallLaw (gibbsLaw (volume.restrict Z0)
            (fun z => (n : ℝ) * β * (D G T).F z) h0 htop : Measure (E m)) φ hφ1
          prm.α prm.σ prm.R (KSUtility.params_α_nonneg prm) (KSUtility.params_R_pos prm) :
          Measure (E n)) A := by
  intro A hA
  have hαe := hT2.α_eq
  have hRe := hT2.R_eq
  have hσe := hT2.σ_eq
  have hscale : 2 * I.R / σ ^ 2 ≤ 9 / 2 := by
    rw [hRe, hσe]
    have h := (Rat.cast_le (K := ℝ)).mpr prm.scale_one
    push_cast at h
    exact h
  have hθ0 : 0 ≤ KSParams.theta n := by unfold KSParams.theta; positivity
  have hc0 : 0 ≤ Real.exp prm.ξ * (2 : ℝ) ^ (1 - (prm.α : ℝ)) *
      (1 + KSParams.theta n) ^ (prm.α : ℝ) := by positivity
  have hcc : Real.exp (I.ξ / 8) * (2 : ℝ) ^ (1 - I.α) *
      (1 + 2 * Real.exp (-9 * n / 2)) ^ I.α ≤
      Real.exp prm.ξ * (2 : ℝ) ^ (1 - (prm.α : ℝ)) * (1 + KSParams.theta n) ^ (prm.α : ℝ) := by
    rw [hαe, hξ]
    unfold KSParams.theta
    have hp1 : 0 ≤ (2 : ℝ) ^ (1 - (prm.α : ℝ)) := Real.rpow_nonneg (by norm_num) _
    have hp2 : 0 ≤ (1 + 2 * Real.exp (-9 * (n : ℝ) / 2)) ^ (prm.α : ℝ) :=
      Real.rpow_nonneg (by positivity) _
    have hξ0 : (0 : ℝ) ≤ prm.ξ := by exact_mod_cast prm.ξ_pos.le
    have hexp : Real.exp ((prm.ξ : ℝ) / 8) ≤ Real.exp prm.ξ := Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp hp1) hp2
  have hball : ∀ᵐ y ∂(volume.restrict (closedBall (0 : E n) I.R)), ‖y‖ ≤ I.R :=
    (ae_restrict_mem measurableSet_closedBall).mono fun y hy => mem_closedBall_zero_iff.mp hy
  rw [comparisonBallLaw_eq, withDensity_apply _ hA, pbarMeasure, withDensity_apply _ hA, ← hRe,
    ← hαe, ← hσe, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae hball] with y hy
  have h1 := pbarSym_le_full I hPre D rip hP hCσ hA28 hZc hG hT hD hL hscale φ hφ1 hφu h0 htop y hy
  rw [← hαe] at hcc
  calc ENNReal.ofReal (pbarSym I (logJOf β σ Cσ D) ζ G T y)
      ≤ ENNReal.ofReal ((Real.exp prm.ξ * (2 : ℝ) ^ (1 - I.α) * (1 + KSParams.theta n) ^ I.α) *
          (normalizedValue (volume.restrict (closedBall (0 : E n) I.R))
            (poweredMixtureDensity (gibbsLaw (volume.restrict Z0)
              (fun z => (n : ℝ) * β * (D G T).F z) h0 htop : Measure (E m)) I.α
              ((n : ℝ) / σ ^ 2) φ) y).toReal) :=
        ENNReal.ofReal_le_ofReal (h1.trans (mul_le_mul_of_nonneg_right hcc ENNReal.toReal_nonneg))
    _ = ENNReal.ofReal (Real.exp prm.ξ * (2 : ℝ) ^ (1 - I.α) * (1 + KSParams.theta n) ^ I.α) *
          ENNReal.ofReal (normalizedValue (volume.restrict (closedBall (0 : E n) I.R))
            (poweredMixtureDensity (gibbsLaw (volume.restrict Z0)
              (fun z => (n : ℝ) * β * (D G T).F z) h0 htop : Measure (E m)) I.α
              ((n : ℝ) / σ ^ 2) φ) y).toReal := by
        rw [hαe]
        exact ENNReal.ofReal_mul hc0
    _ ≤ _ := mul_le_mul' le_rfl ENNReal.ofReal_toReal_le

/-- **Term 2 of (A.62) for one certified graph and one RIP sketch**: if the component data
`D G T` are valid (Lemmas 8.13, A.26) and localized (latent tail `≤ e^{-9n}` outside the rational
ball `B̂`), and the chart has planted signal `|⟪u(z), v*⟫| ≥ √b/4` on `B̂`, then rounding a draw
from `p̄_{G,T}` with the kernel (A.46) gives absolute overlap below `a_*` with probability at most
`2e^{2ξ} · 11 e^{-c_u n}`. -/
theorem term2_sketch {d γ ε : ℝ} {K L η : ℚ} {RIPConst : ℚ → ℕ → Prop}
    (prm : KSParams.KSPublicParams d γ ε K L η RIPConst) (hn : prm.n0 ≤ n)
    (hPre : PrekopaMarginal) {m : ℕ} {β σ Cσ ζ ϑ Wout : ℝ}
    (D : KSMain.Graph n → Sk → ComponentData m n) (rip : Sk → Prop)
    (hP : FieldParams I β σ ζ ϑ) (hT2 : Term2Params prm I σ) (hξ : I.ξ = (prm.ξ : ℝ))
    (hCσ : 0 < Cσ) (hA28 : I.A28Spec (logJOf β σ Cσ D) rip ζ ϑ Wout)
    {Z0 : Set (E m)} (hZc : IsCompact Z0) (hZv : volume Z0 ≠ 0)
    {G : KSMain.Graph n} (hG : I.certified G) {T : Sk} (hT : rip T)
    (hD : (D G T).Valid β σ I.R) (hL : (D G T).Localized Z0 β) (x : KSMain.Label n)
    (hsig : ∀ z ∈ closedBall (D G T).c (D G T).ρ, Real.sqrt (prm.b : ℝ) / 4 ≤
      |⟪(D G T).u z, KS1694Rounding.normalizedPlanted (fun i => KSMain.sign (x i))⟫|) :
    ((pbarMeasure I (logJOf β σ Cσ D) ζ G T).bind (KSWalkSim.roundKernel I.Mr))
        {ω | KSMain.absOverlap ω x < prm.aStar} ≤
      ENNReal.ofReal (2 * Real.exp (2 * prm.ξ) *
        (11 * Real.exp (-KSUtility.utilityRate prm * n))) := by
  classical
  have hn1 := hP.one_le_n
  have hcs : Continuous (fun z => (n : ℝ) * β * (D G T).F z) := continuous_const.mul hL.contF
  have h0 := KSLocal.gibbs_normalizer_ne_zero Z0 hZc hZv _ hcs.continuousOn
  have htop := KSLocal.gibbs_normalizer_ne_top Z0 hZc _ hcs.continuousOn
  obtain ⟨e0, he0⟩ : ∃ e : E n, ‖e‖ = 1 := ⟨EuclideanSpace.single ⟨0, hn1⟩ 1, by simp⟩
  -- the decoder: `u` on the rational ball, a fixed unit vector off it
  obtain ⟨φ, hφdef⟩ : ∃ φ : E m → E n,
      φ = (closedBall (D G T).c (D G T).ρ).piecewise (D G T).u (fun _ => e0) := ⟨_, rfl⟩
  have hφin : ∀ z ∈ closedBall (D G T).c (D G T).ρ, φ z = (D G T).u z := fun z hz => by
    rw [hφdef, Set.piecewise_eq_of_mem _ _ _ hz]
  have hφ1 : ∀ z, ‖φ z‖ = 1 := by
    intro z
    by_cases hz : z ∈ closedBall (D G T).c (D G T).ρ
    · rw [hφin z hz]; exact hD.unit z hz
    · rw [hφdef, Set.piecewise_eq_of_notMem _ _ _ hz]; exact he0
  have hφm : Measurable φ := by
    rw [hφdef]
    exact ContinuousOn.measurable_piecewise (hD.contDiff.continuousOn.mono hD.ball_sub)
      continuousOn_const measurableSet_closedBall
  have hφu : ∀ z ∈ closedBall (D G T).c (D G T).ρ, φ z = (D G T).u z ∨ φ z = -(D G T).u z :=
    fun z hz => Or.inl (hφin z hz)
  have henv := pbarMeasure_env I prm hPre D rip hP hT2 hξ hCσ hA28 hZc hG hT hD hL φ hφ1 hφu
    h0 htop
  -- Lemma 8.18 for the latent Gibbs law
  have hBc := gibbs_tail_le hL hZc.measurableSet h0 htop
  have hsigB : ∀ z ∈ closedBall (D G T).c (D G T).ρ, Real.sqrt (prm.b : ℝ) / 4 ≤
      |⟪φ z, KS1694Rounding.normalizedPlanted (fun i => KSMain.sign (x i))⟫| := by
    intro z hz
    rw [hφin z hz]
    exact hsig z hz
  have h18 := KSUtility.a62_term2 prm hn (gibbsLaw (volume.restrict Z0)
      (fun z => (n : ℝ) * β * (D G T).F z) h0 htop : Measure (E m)) φ hφm hφ1
    (fun i => KSMain.sign (x i)) (sign_cases x) (closedBall (D G T).c (D G T).ρ)
    measurableSet_closedBall hBc hsigB (pbarMeasure I (logJOf β σ Cσ D) ζ G T) henv
  have hM : (0 : ℝ) < prm.M := by exact_mod_cast prm.M_pos
  rw [KSUtility.roundedLaw, roundingKernel_eq hM, ← hT2.Mr_eq, overlap_set_eq] at h18
  -- finiteness, from the envelope at `A = univ`
  have hfin : ((pbarMeasure I (logJOf β σ Cσ D) ζ G T).bind (KSWalkSim.roundKernel I.Mr))
      {ω | KSMain.absOverlap ω x < prm.aStar} ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (Set.subset_univ _))
    rw [Measure.bind_apply MeasurableSet.univ (KSWalkSim.roundKernel I.Mr).measurable.aemeasurable]
    simp only [measure_univ, lintegral_const, one_mul]
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (henv Set.univ MeasurableSet.univ)
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal h18

/-! ## 3. The comparison family `P̄_G` -/

/-- **Term 2 of (A.62) for the comparison family on one certified graph**: if every RIP sketch
has valid, localized component data with planted signal `√b/4` on the rational ball, then
`P̄_G = Pbar …` (the rounded comparison laws averaged over the RIP law of the sketches,
symmetrized on labels) gives absolute overlap below `a_*` with probability at most
`2e^{2ξ} · 11 e^{-c_u n}`. -/
theorem hterm2_graph {d γ ε : ℝ} {K L η : ℚ} {RIPConst : ℚ → ℕ → Prop}
    (prm : KSParams.KSPublicParams d γ ε K L η RIPConst) (hn : prm.n0 ≤ n)
    (hPre : PrekopaMarginal) {m : ℕ} {β σ Cσ ζ ϑ Wout : ℝ}
    (D : KSMain.Graph n → Sk → ComponentData m n) (rip : Sk → Prop)
    (hP : FieldParams I β σ ζ ϑ) (hT2 : Term2Params prm I σ) (hξ : I.ξ = (prm.ξ : ℝ))
    (hCσ : 0 < Cσ) (hA28 : I.A28Spec (logJOf β σ Cσ D) rip ζ ϑ Wout)
    {Z0 : Set (E m)} (hZc : IsCompact Z0) (hZv : volume Z0 ≠ 0)
    (hD : ∀ G, I.certified G → ∀ T, rip T → (D G T).Valid β σ I.R)
    (hrip : 1 - Real.exp (-12 * n) ≤ KSMain.eventProb (sketchLaw Sk) {T | rip T})
    (x : KSMain.Label n) {G : KSMain.Graph n} (hG : I.certified G)
    (hL : ∀ T, rip T → (D G T).Localized Z0 β)
    (hsig : ∀ T, rip T → ∀ z ∈ closedBall (D G T).c (D G T).ρ, Real.sqrt (prm.b : ℝ) / 4 ≤
      |⟪(D G T).u z, KS1694Rounding.normalizedPlanted (fun i => KSMain.sign (x i))⟫|) :
    KSMain.eventProb (Pbar I (logJOf β σ Cσ D) ζ rip G)
        {ω | KSMain.absOverlap ω x < prm.aStar} ≤
      2 * Real.exp (2 * prm.ξ) * (11 * Real.exp (-KSUtility.utilityRate prm * n)) := by
  classical
  let _ : MeasurableSpace Sk := ⊤
  have : MeasurableSingletonClass Sk := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hex := exists_rip_of_prob' hP.one_le_n hrip
  have hMr : 0 < I.Mr := by rw [hT2.Mr_eq]; exact_mod_cast prm.M_pos
  obtain ⟨S, hS⟩ : ∃ S : Set (Fin n → Bool), S = {ω | KSMain.absOverlap ω x < prm.aStar} :=
    ⟨_, rfl⟩
  rw [← hS]
  have hb0 : 0 ≤ 2 * Real.exp (2 * (prm.ξ : ℝ)) *
      (11 * Real.exp (-KSUtility.utilityRate prm * n)) := by positivity
  have hρ : ∀ (y : E n) (x' : Fin n → Bool),
      roundPMF I.Mr y x' = KSWalkSim.roundKernel I.Mr y {x'} :=
    fun y x' => by rw [roundPMF, Measure.toPMF_apply]
  have hmk : ∀ x' : Fin n → Bool, Measurable fun y : E n => KSWalkSim.roundKernel I.Mr y {x'} :=
    fun x' => (KSWalkSim.roundKernel I.Mr).measurable_coe (measurableSet_singleton x')
  -- one RIP sketch: the rounded `p̄_{G,T}` of `term2_sketch`
  have hTb : ∀ T, rip T → ∑ x' ∈ S.toFinset, ∫⁻ y,
      ENNReal.ofReal (pbarSym I (logJOf β σ Cσ D) ζ G T y) * roundPMF I.Mr y x'
        ∂(volume.restrict (closedBall (0 : E n) I.R)) ≤
      ENNReal.ofReal (2 * Real.exp (2 * (prm.ξ : ℝ)) *
        (11 * Real.exp (-KSUtility.utilityRate prm * n))) := by
    intro T hT
    have hf := (measurable_pbarSym I hPre D rip hP hCσ hA28 hG hT (hD G hG T hT)).ennreal_ofReal
    have h1 := term2_sketch I prm hn hPre D rip hP hT2 hξ hCσ hA28 hZc hZv hG hT (hD G hG T hT)
      (hL T hT) x (hsig T hT)
    rw [← hS, Measure.bind_apply (Set.toFinite S).measurableSet
      (KSWalkSim.roundKernel I.Mr).measurable.aemeasurable, pbarMeasure,
      lintegral_withDensity_eq_lintegral_mul _ hf
        ((KSWalkSim.roundKernel I.Mr).measurable_coe (Set.toFinite S).measurableSet)] at h1
    have hsw := lintegral_finsetSum (μ := volume.restrict (closedBall (0 : E n) I.R)) S.toFinset
      (f := fun x' y => ENNReal.ofReal (pbarSym I (logJOf β σ Cσ D) ζ G T y) *
        KSWalkSim.roundKernel I.Mr y {x'}) (fun x' _ => hf.mul (hmk x'))
    refine le_of_eq_of_le ?_ h1
    simp_rw [hρ]
    refine hsw.symm.trans (lintegral_congr fun y => ?_)
    simp only [Pi.mul_apply]
    rw [← Finset.mul_sum, sum_measure_singleton, Set.coe_toFinset]
  -- average over the RIP law of the sketches
  have hout : (Pbar I (logJOf β σ Cσ D) ζ rip G).toOuterMeasure S ≤
      ENNReal.ofReal (2 * Real.exp (2 * (prm.ξ : ℝ)) *
        (11 * Real.exp (-KSUtility.utilityRate prm * n))) := by
    rw [← Set.coe_toFinset S, PMF.toOuterMeasure_apply_finset]
    simp_rw [Pbar_eq_density I hPre D rip hP hCσ hMr hA28 hD hex hG]
    rw [sum_lintegral_swap]
    calc _ ≤ ∫⁻ _T, ENNReal.ofReal (2 * Real.exp (2 * (prm.ξ : ℝ)) *
            (11 * Real.exp (-KSUtility.utilityRate prm * n))) ∂(ripLaw rip).toMeasure := by
          apply lintegral_mono_ae
          filter_upwards [ripLaw_ae' rip hex] with T hT
          exact hTb T hT
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  unfold KSMain.eventProb
  exact ENNReal.toReal_le_of_le_ofReal hb0 hout

/-- **The hypothesis `hterm2` of `KSA37.A37UtilityClause`** for the comparison family
`Pbar I (logJOf β σ C_σ D) ζ rip`: on the useful event (A.29), provided useful graphs are
certified (`certified_of_useful`) and the planted-signal input holds on the rational balls. -/
theorem hterm2_useful {d γ ε : ℝ} {K L η : ℚ} {RIPConst : ℚ → ℕ → Prop}
    (prm : KSParams.KSPublicParams d γ ε K L η RIPConst) (hn : prm.n0 ≤ n)
    (hPre : PrekopaMarginal) {m : ℕ} {β σ Cσ ζ ϑ Wout : ℝ}
    (D : KSMain.Graph n → Sk → ComponentData m n) (rip : Sk → Prop)
    (hP : FieldParams I β σ ζ ϑ) (hT2 : Term2Params prm I σ) (hξ : I.ξ = (prm.ξ : ℝ))
    (hCσ : 0 < Cσ) (hA28 : I.A28Spec (logJOf β σ Cσ D) rip ζ ϑ Wout)
    {Z0 : Set (E m)} (hZc : IsCompact Z0) (hZv : volume Z0 ≠ 0)
    (hD : ∀ G, I.certified G → ∀ T, rip T → (D G T).Valid β σ I.R)
    (hL : ∀ G, I.certified G → ∀ T, rip T → (D G T).Localized Z0 β)
    (hrip : 1 - Real.exp (-12 * n) ≤ KSMain.eventProb (sketchLaw Sk) {T | rip T})
    (B ℓ k : ℕ) (t s₀ : ℝ) (x : KSMain.Label n)
    (hcert : ∀ G ∈ usefulEvent B ℓ k t s₀ K η prm.ν x, I.certified G)
    (hsig : ∀ G ∈ usefulEvent B ℓ k t s₀ K η prm.ν x, ∀ T, rip T →
      ∀ z ∈ closedBall (D G T).c (D G T).ρ, Real.sqrt (prm.b : ℝ) / 4 ≤
        |⟪(D G T).u z, KS1694Rounding.normalizedPlanted (fun i => KSMain.sign (x i))⟫|) :
    ∀ G ∈ usefulEvent B ℓ k t s₀ K η prm.ν x,
      KSMain.eventProb (Pbar I (logJOf β σ Cσ D) ζ rip G)
          {ω | KSMain.absOverlap ω x < prm.aStar} ≤
        2 * Real.exp (2 * prm.ξ) * (11 * Real.exp (-KSUtility.utilityRate prm * n)) :=
  fun G hG => hterm2_graph I prm hn hPre D rip hP hT2 hξ hCσ hA28 hZc hZv hD hrip x
    (hcert G hG) (hL G (hcert G hG)) (hsig G hG)

end Sketch

/-! ## 4. Utility of Algorithm A.37 with (A.50) and term 2 discharged -/

section Closure

open PurePrivacy1694.KSA37 PurePrivacy1694KSCertifiedDepth KS1694ActualUsefulGraph
  PurePrivacy1694KSScoreSensitivity

variable {d γ ε : ℝ}

/-- **Useful graphs are certified**: on the useful event (A.29), the gap `V − W ≥ 2h` of the
exact optima and the Lemma A.24 tolerance give the depth `d̃(G) ≥ hn/(8Δ) > 0` of (A.28), for
every input of Algorithm A.37 built from `prm` and `n ≥ n₀`. -/
theorem certified_of_useful {K L η : ℚ} {RIPConst : ℚ → ℕ → Prop}
    (prm : KSParams.KSPublicParams d γ ε K L η RIPConst) (B ℓ k : ℕ) (t s₀ : ℝ) {n : ℕ}
    (hn : prm.n0 ≤ n) {Sk Tp : Type} {I : A37Inputs n Sk Tp} (hm : ParamsMatch prm I)
    (hA24 : I.A24Spec
      (fun G => value (KSGlue.ksGamma K η : ℝ) η
        (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G))
      (fun G => cappedValue (KSGlue.ksGamma K η : ℝ) prm.ν η
        (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G)))
    (x : KSMain.Label n) {G : KSMain.Graph n}
    (hG : G ∈ usefulEvent B ℓ k t s₀ K η prm.ν x) : I.certified G := by
  have hn0 : 0 < n := lt_of_lt_of_le (by have := prm.four_le_n0; omega) hn
  have hcut4 : 4 * prm.Δ / prm.h ≤ (n : ℚ) := prm.depth_le_n0.trans (by exact_mod_cast hn)
  have hVc := (hA24 G).1
  have hWc := (hA24 G).2
  rw [hm.Δ_eq, hm.h_eq] at hVc hWc
  have hhh : KSGlue.ksMargin η prm.ν = prm.h := by
    rw [prm.h_eq]
    rfl
  have hgap := hG.1
  rw [hhh] at hgap
  have hdQ := numericalDepth_deep_margin n prm.Δ prm.h (I.lowerV G) (I.lowerW G) _ _ hn0
    prm.Δ_pos prm.h_pos hcut4 hVc hWc hgap
  show 0 < numericalDepth n I.Δ I.h (I.lowerV G) (I.lowerW G)
  rw [hm.Δ_eq, hm.h_eq]
  have hh := prm.h_pos
  have hΔ := prm.Δ_pos
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn0
  exact lt_of_lt_of_le (div_pos (mul_pos hh hnq) (mul_pos (by norm_num) hΔ)) hdQ

/-- **The utility clause of Theorem 8.1 for Algorithm A.37 with (A.50) and term 2 of (A.62)
discharged**: as `KSA37.A37UtilityClause`, with the comparison family fixed to
`Pbar I (logJOf β σ C_σ D) ζ rip` and its two hypotheses replaced by the public-parameter facts
(`FieldParams`, `WalkParams`, `Term2Params`, `0 < C_σ`, `Z0` compact of positive volume), the
Lemma A.28 specification, the component-data hypotheses (`Valid`, `Localized` on certified
graphs and RIP sketches, planted signal on useful graphs and RIP sketches) and the RIP
probability. -/
def A37UtilityClosed {K L η : ℚ} {RIPConst : ℚ → ℕ → Prop}
    (prm : KSParams.KSPublicParams d γ ε K L η RIPConst) (B ℓ k : ℕ) (t s₀ C : ℝ) : Prop :=
  ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ n₀ : ℕ, prm.n0 ≤ n₀ ∧
    ∀ n : ℕ, n₀ ≤ n → Even n → ∀ x : KSMain.Label n, KSMain.Balanced x →
    ∀ {Sk Tp : Type} [Fintype Sk] [Nonempty Sk] [Fintype Tp] [Nonempty Tp]
      (I : A37Inputs n Sk Tp) (F : A37Finite I) (cutoff : ℕ) {m : ℕ} {β σ Cσ ζ ϑ Wout : ℝ}
      (D : KSMain.Graph n → Sk → ComponentData m n) (rip : Sk → Prop) {Z0 : Set (E m)},
      FieldParams I β σ ζ ϑ → WalkParams I C σ → Term2Params prm I σ → 0 < Cσ →
      I.A28Spec (logJOf β σ Cσ D) rip ζ ϑ Wout →
      IsCompact Z0 → volume Z0 ≠ 0 →
      (∀ G, I.certified G → ∀ T, rip T → (D G T).Valid β σ I.R) →
      (∀ G, I.certified G → ∀ T, rip T → (D G T).Localized Z0 β) →
      (∀ G ∈ usefulEvent B ℓ k t s₀ K η prm.ν x, ∀ T, rip T →
        ∀ z ∈ closedBall (D G T).c (D G T).ρ, Real.sqrt (prm.b : ℝ) / 4 ≤
          |⟪(D G T).u z, KS1694Rounding.normalizedPlanted (fun i => KSMain.sign (x i))⟫|) →
      1 - Real.exp (-12 * n) ≤ KSMain.eventProb (sketchLaw Sk) {T | rip T} →
      ParamsMatch prm I →
      I.A24Spec
        (fun G => value (KSGlue.ksGamma K η : ℝ) η
          (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G))
        (fun G => cappedValue (KSGlue.ksGamma K η : ℝ) prm.ν η
          (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G)) →
      F.A35Holds →
      cutoff ≤ n →
      1 - Real.exp (-c₁ * n) ≤
        KSMain.eventProb ((KSMain.sbmLaw d γ x).bind (F.a37Law cutoff prm.q0))
          {y | (prm.aStar : ℝ) ≤ KSMain.absOverlap y x}

/-- **`A37UtilityClause` with `hTVin` and `hterm2` discharged**: (A.50) by
`KSField.hTVin_A50` and term 2 by `hterm2_useful`, useful graphs being certified by
`certified_of_useful`. -/
theorem A37UtilityClause_closed {K L η : ℚ} {RIPConst : ℚ → ℕ → Prop}
    {prm : KSParams.KSPublicParams d γ ε K L η RIPConst} {B ℓ k : ℕ} {t s₀ : ℝ}
    (hU : A37UtilityClause prm B ℓ k t s₀) {C : ℝ} (hC0 : 0 < C)
    (hC : KSCached.WalkConstant C) (hPre : PrekopaMarginal) :
    A37UtilityClosed prm B ℓ k t s₀ C := by
  obtain ⟨c₁, hc₁, n₀, hn₀, h⟩ := hU
  refine ⟨c₁, hc₁, n₀, hn₀, ?_⟩
  intro n hn hev x hx Sk Tp _ _ _ _ I F cutoff m β σ Cσ ζ ϑ Wout D rip Z0 hP hWk hT2 hCσ hA28
    hZc hZv hD hL hsig hrip hm hA24 hA35 hcut
  have hn0 : prm.n0 ≤ n := hn₀.trans hn
  exact h n hn hev x hx I F cutoff _ hm hA24 hA35 hcut
    (hTVin_A50 I hC0 hC hPre D rip hP hWk hCσ hA28 hD hrip)
    (hterm2_useful I prm hn0 hPre D rip hP hT2 hm.ξ_eq hCσ hA28 hZc hZv hD hL hrip B ℓ k t s₀ x
      (fun G hG => certified_of_useful prm B ℓ k t s₀ hn0 hm hA24 x hG) hsig)

/-- **Utility of Algorithm A.37 from the published inputs of Lemma 8.6, with (A.50) and term 2
discharged**: `KSA37.a37Law_utility_rat` followed by `A37UtilityClause_closed`, for a walk
constant `C` and Prékopa–Leindler. -/
theorem a37Law_utility_rat_closed (hd : 1 < d) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hW : KSMain.WalkWitness d γ) (hI : KSMain.BetheHessianInertia d γ)
    {C : ℝ} (hC0 : 0 < C) (hC : KSCached.WalkConstant C) (hPre : PrekopaMarginal) :
    ∃ (B ℓ k : ℕ) (t s₀ K L η : ℚ), 0 < η ∧ η ≤ K ∧ 0 < L ∧
      (∀ (n : ℕ) (G : KSMain.Graph n) (i : Fin n),
        ∑ j, |KSCert.certQ B ℓ k (t : ℝ) (KSCert.certK₀ B (t : ℝ)) (s₀ : ℝ) G i j| ≤ (K : ℝ)) ∧
      (∀ (n : ℕ) (G G' : KSMain.Graph n), KSMain.EdgeAdjacent G G' →
        entrywiseL1 (KSCert.certQ B ℓ k (t : ℝ) (KSCert.certK₀ B (t : ℝ)) (s₀ : ℝ) G -
          KSCert.certQ B ℓ k (t : ℝ) (KSCert.certK₀ B (t : ℝ)) (s₀ : ℝ) G') ≤ (L : ℝ)) ∧
      ∀ {RIPConst : ℚ → ℕ → Prop} (prm : KSParams.KSPublicParams d γ ε K L η RIPConst),
        A37UtilityClosed prm B ℓ k (t : ℝ) (s₀ : ℝ) C := by
  obtain ⟨B, ℓ, k, t, s₀, K, L, η, hη, hηK, hL, hrow, hedge, hU⟩ :=
    a37Law_utility_rat (ε := ε) hd hγ0 hγ1 hW hI
  exact ⟨B, ℓ, k, t, s₀, K, L, η, hη, hηK, hL, hrow, hedge,
    fun prm => A37UtilityClause_closed (hU prm) hC0 hC hPre⟩

/-- **Utility of Algorithm A.37 from cited results only**: the published inputs of Lemma 8.6,
[LV07, Theorem 2.5 and Lemma 9.1] for the walk constant (`KSCached.exists_walkConstant`) and
Prékopa–Leindler; the remaining hypotheses are those of `A37UtilityClosed`. -/
theorem a37Law_utility_rat_closed_LV07 (hd : 1 < d) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hW : KSMain.WalkWitness d γ) (hI : KSMain.BetheHessianInertia d γ)
    (hLV : LV07Isoperimetry) (hMix : LV07Mixing) (hPre : PrekopaMarginal) :
    ∃ C : ℝ, 0 < C ∧ ∃ (B ℓ k : ℕ) (t s₀ K L η : ℚ), 0 < η ∧ η ≤ K ∧ 0 < L ∧
      (∀ (n : ℕ) (G : KSMain.Graph n) (i : Fin n),
        ∑ j, |KSCert.certQ B ℓ k (t : ℝ) (KSCert.certK₀ B (t : ℝ)) (s₀ : ℝ) G i j| ≤ (K : ℝ)) ∧
      (∀ (n : ℕ) (G G' : KSMain.Graph n), KSMain.EdgeAdjacent G G' →
        entrywiseL1 (KSCert.certQ B ℓ k (t : ℝ) (KSCert.certK₀ B (t : ℝ)) (s₀ : ℝ) G -
          KSCert.certQ B ℓ k (t : ℝ) (KSCert.certK₀ B (t : ℝ)) (s₀ : ℝ) G') ≤ (L : ℝ)) ∧
      ∀ {RIPConst : ℚ → ℕ → Prop} (prm : KSParams.KSPublicParams d γ ε K L η RIPConst),
        A37UtilityClosed prm B ℓ k (t : ℝ) (s₀ : ℝ) C := by
  obtain ⟨C, hC0, hC⟩ := KSCached.exists_walkConstant hLV hMix
  exact ⟨C, hC0, a37Law_utility_rat_closed (ε := ε) hd hγ0 hγ1 hW hI hC0 hC hPre⟩

end Closure

end

end PurePrivacy1694.KSField
