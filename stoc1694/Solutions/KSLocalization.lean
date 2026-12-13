import Solutions.KSLatentScore
import Solutions.KSPoweredPrivacy
import Solutions.KSPublicParams

set_option autoImplicit false

/-!
# Latent localization: Lemma 8.12 and Lemma A.26 (work package WP-D)

Source: STOC 2027 submission 1694, Lemma 8.12 "Localization of the latent distribution"
(printed p.73, (8.23)–(8.26)) and Lemma A.26 "Rational localization" (printed p.231,
(A.30)–(A.33)), as in the submitted TeX at commit `eb5d2df`.

1. **Generic Gibbs tail** (`gibbs_tail_of_midpoint`, `gibbs_tail_of_concave`). The homothety
   `z ↦ (z + z*)/2` toward a maximizer has Jacobian `2^{-m}`, and midpoint concavity gives
   `f((z + z*)/2) ≥ (f z + max f)/2`. Comparing `∫ e^{κ(f + max f)/2}` with `2^m ∫ e^{κ f}`
   gives the mass bound `2^m e^{-κt/2}` on `{f ≤ max f - t}`. Normalizers of Gibbs laws on
   compact sets of positive volume are positive and finite.
2. **Lemma 8.12** (`latentLaw`, `latent_tail_small_ball`, `lemma8_12`, `lemma8_12_params`).
   The latent law `μ_G ∝ exp(nβ F_G)` on the public cube is a genuine probability measure
   (continuity of `F_G`, positive volume of the cube). The tail outside `B(z_G, r/100)` is at
   most `2^m e^{-nβh/200}`, and the margin `m log 2 - nβh/200 ≤ -10n` gives `e^{-9n}` (8.26).
3. **Lemma A.26** (`powerAnchor`, `rationalAnchor`, `powerAnchor_spec`, `lemmaA26_direction`,
   `lemmaA26`, `lemmaA26_params`). The anchor is computable over `ℚ`: the maximal-norm column of
   `X̄^k`, divided by an upper bound for its norm from rational bisection. Its accuracy
   `min_s ‖q - s v̄‖ < r/1000` is proved from the eigendecomposition of `X̄`. Then
   `‖𝒜(qqᵀ) - z_G‖ < r/50`, the inclusions (A.31) and the tail (A.32) follow.
   The paper's nuclear-norm estimates are replaced by rank-two RIP on rank-two differences.
   The smooth orientation `q_Gᵀ u_G(z) > 0` (last assertion of Lemma A.26) needs Lemma 8.13 and
   is not proved here.
-/

open MeasureTheory
open scoped BigOperators Matrix RealInnerProductSpace ENNReal

namespace PurePrivacy1694.KSLocal

open PurePrivacy1694.KS.Powered

noncomputable section

section GibbsTail

variable {m : ℕ}

/-- Change of variables under the midpoint homothety `z ↦ (z + c)/2`, Jacobian `2^{-m}`. -/
private theorem lintegral_midpoint_map (c : EuclideanSpace ℝ (Fin m))
    (H : EuclideanSpace ℝ (Fin m) → ℝ≥0∞) :
    ∫⁻ z, H ((1 / 2 : ℝ) • (z + c)) = 2 ^ m * ∫⁻ y, H y := by
  have h1 : (fun z : EuclideanSpace ℝ (Fin m) => H ((1 / 2 : ℝ) • (z + c))) =
      fun z => (fun y => H (y + (1 / 2 : ℝ) • c)) ((1 / 2 : ℝ) • z) := by
    funext z
    rw [smul_add]
  rw [h1]
  let e : EuclideanSpace ℝ (Fin m) ≃ᵐ EuclideanSpace ℝ (Fin m) :=
    (Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num)).toMeasurableEquiv
  have he : (⇑e : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) =
      fun x => (1 / 2 : ℝ) • x := rfl
  have h2 : (fun z => (fun y => H (y + (1 / 2 : ℝ) • c)) ((1 / 2 : ℝ) • z)) =
      fun z => (fun y => H (y + (1 / 2 : ℝ) • c)) (e z) := by
    rw [he]
  rw [h2, ← lintegral_map_equiv (μ := volume) (fun y => H (y + (1 / 2 : ℝ) • c)) e, he,
    Measure.map_addHaar_smul volume (by norm_num),
    lintegral_smul_measure, lintegral_add_right_eq_self H ((1 / 2 : ℝ) • c),
    finrank_euclideanSpace_fin]
  have h3 : |((1 / 2 : ℝ) ^ m)⁻¹| = 2 ^ m := by
    rw [abs_of_pos (by positivity), one_div, inv_pow, inv_inv]
  rw [h3, smul_eq_mul, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

/-- The core estimate behind Lemma 8.12: a midpoint contraction of the score gap toward one
point gives a Gibbs tail `2^m exp(-κt/2)` on every measurable set where the gap is at least `t`. -/
theorem gibbs_tail_of_midpoint (C T : Set (EuclideanSpace ℝ (Fin m)))
    (hC : MeasurableSet C) (hT : MeasurableSet T)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (κ M t : ℝ) (hκ : 0 ≤ κ)
    (zs : EuclideanSpace ℝ (Fin m))
    (hmid : ∀ z ∈ C, (1 / 2 : ℝ) • (z + zs) ∈ C ∧ (f z + M) / 2 ≤ f ((1 / 2 : ℝ) • (z + zs)))
    (hTf : ∀ z ∈ T ∩ C, f z ≤ M - t)
    (h0 : densityNormalizer (volume.restrict C)
      (fun z => ENNReal.ofReal (Real.exp (κ * f z))) ≠ 0)
    (htop : densityNormalizer (volume.restrict C)
      (fun z => ENNReal.ofReal (Real.exp (κ * f z))) ≠ ∞) :
    (gibbsLaw (volume.restrict C) (fun z => κ * f z) h0 htop : Measure _) T ≤
      ENNReal.ofReal (2 ^ m * Real.exp (-κ * t / 2)) := by
  set D : EuclideanSpace ℝ (Fin m) → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (κ * f z))
    with hD
  set Dh : EuclideanSpace ℝ (Fin m) → ℝ≥0∞ :=
    fun z => ENNReal.ofReal (Real.exp (κ * ((f z + M) / 2))) with hDh
  set Z := densityNormalizer (volume.restrict C) D with hZ
  -- the half-gap integral is at most `2^m Z`
  have hhalf : ∫⁻ z in C, Dh z ≤ 2 ^ m * Z := by
    calc
      ∫⁻ z in C, Dh z ≤ ∫⁻ z in C, C.indicator D ((1 / 2 : ℝ) • (z + zs)) := by
        apply setLIntegral_mono' hC
        intro z hz
        rw [Set.indicator_of_mem (hmid z hz).1]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left (hmid z hz).2 hκ
      _ ≤ ∫⁻ z, C.indicator D ((1 / 2 : ℝ) • (z + zs)) := setLIntegral_le_lintegral _ _
      _ = 2 ^ m * ∫⁻ y, C.indicator D y := lintegral_midpoint_map zs _
      _ = 2 ^ m * Z := by rw [lintegral_indicator hC]; rfl
  have hset : ∫⁻ z in T, D z ∂(volume.restrict C) ≤
      ENNReal.ofReal (Real.exp (-κ * t / 2)) * (2 ^ m * Z) := by
    rw [Measure.restrict_restrict' hC]
    calc
      ∫⁻ z in T ∩ C, D z ≤ ∫⁻ z in T ∩ C, ENNReal.ofReal (Real.exp (-κ * t / 2)) * Dh z := by
        apply setLIntegral_mono' (hT.inter hC)
        intro z hz
        rw [hD, hDh, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have := hTf z hz
        nlinarith
      _ = ENNReal.ofReal (Real.exp (-κ * t / 2)) * ∫⁻ z in T ∩ C, Dh z :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.exp (-κ * t / 2)) * ∫⁻ z in C, Dh z := by
        gcongr
        exact Set.inter_subset_right
      _ ≤ _ := by gcongr
  change (normalizedDensity (volume.restrict C) D h0 htop : Measure _) T ≤ _
  rw [normalizedDensity_apply _ _ h0 htop T hT]
  calc
    Z⁻¹ * ∫⁻ z in T, D z ∂(volume.restrict C) ≤
        Z⁻¹ * (ENNReal.ofReal (Real.exp (-κ * t / 2)) * (2 ^ m * Z)) := by gcongr
    _ = ENNReal.ofReal (Real.exp (-κ * t / 2)) * 2 ^ m := by
      rw [mul_comm, mul_assoc, mul_assoc, ENNReal.mul_inv_cancel h0 htop, mul_one]
    _ = _ := by
      rw [mul_comm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat]

/-- Positivity of the Gibbs normalizer on a compact set of positive volume. -/
theorem gibbs_normalizer_ne_zero (C : Set (EuclideanSpace ℝ (Fin m))) (hCc : IsCompact C)
    (hpos : volume C ≠ 0) (g : EuclideanSpace ℝ (Fin m) → ℝ) (hg : ContinuousOn g C) :
    densityNormalizer (volume.restrict C) (fun z => ENNReal.ofReal (Real.exp (g z))) ≠ 0 := by
  have hne : C.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simp [h] at hpos
  obtain ⟨z0, hz0, hmin⟩ := hCc.exists_isMinOn hne hg
  have hle : ∫⁻ z in C, ENNReal.ofReal (Real.exp (g z0)) ≤
      ∫⁻ z in C, ENNReal.ofReal (Real.exp (g z)) := by
    apply setLIntegral_mono' hCc.measurableSet
    intro z hz
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hmin hz))
  rw [setLIntegral_const] at hle
  have hp : 0 < ENNReal.ofReal (Real.exp (g z0)) * volume C :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hpos
  exact (lt_of_lt_of_le hp hle).ne'

/-- Finiteness of the Gibbs normalizer on a compact set. -/
theorem gibbs_normalizer_ne_top (C : Set (EuclideanSpace ℝ (Fin m))) (hCc : IsCompact C)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) (hg : ContinuousOn g C) :
    densityNormalizer (volume.restrict C) (fun z => ENNReal.ofReal (Real.exp (g z))) ≠ ∞ := by
  rcases C.eq_empty_or_nonempty with hC | hne
  · simp [densityNormalizer, hC]
  obtain ⟨z0, hz0, hmax⟩ := hCc.exists_isMaxOn hne hg
  have hle : ∫⁻ z in C, ENNReal.ofReal (Real.exp (g z)) ≤
      ∫⁻ z in C, ENNReal.ofReal (Real.exp (g z0)) := by
    apply setLIntegral_mono' hCc.measurableSet
    intro z hz
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hmax hz))
  rw [setLIntegral_const] at hle
  exact (lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (hCc.measure_lt_top))).ne

/-- The generic Gibbs tail of Lemma 8.12: for a concave continuous `f` on a compact convex
`C` of positive volume, the law `∝ exp(κ f)` on `C` gives mass at most `2^m exp(-κt/2)` to the
points of `C` whose value is below `max f - t`. -/
theorem gibbs_tail_of_concave (C : Set (EuclideanSpace ℝ (Fin m))) (hC : Convex ℝ C)
    (hCc : IsCompact C) (hpos : 0 < volume C) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hf : ConcaveOn ℝ C f) (hfc : ContinuousOn f C) (κ t : ℝ) (hκ : 0 ≤ κ)
    (S : Set (EuclideanSpace ℝ (Fin m)))
    (hS : ∀ z ∈ C, sSup (f '' C) - t ≤ f z → z ∈ S)
    (h0 : densityNormalizer (volume.restrict C)
      (fun z => ENNReal.ofReal (Real.exp (κ * f z))) ≠ 0)
    (htop : densityNormalizer (volume.restrict C)
      (fun z => ENNReal.ofReal (Real.exp (κ * f z))) ≠ ∞) :
    (gibbsLaw (volume.restrict C) (fun z => κ * f z) h0 htop : Measure _) (C \ S) ≤
      ENNReal.ofReal (2 ^ m * Real.exp (-κ * t / 2)) := by
  have hne : C.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simp [h] at hpos
  obtain ⟨zs, hzs, hmax⟩ := hCc.exists_isMaxOn hne hfc
  have hgreat : IsGreatest (f '' C) (f zs) := ⟨⟨zs, hzs, rfl⟩, by
    rintro _ ⟨z, hz, rfl⟩
    exact hmax hz⟩
  rw [hgreat.csSup_eq] at hS
  let T := C ∩ f ⁻¹' Set.Iic (f zs - t)
  have hTc : IsClosed T := hfc.preimage_isClosed_of_isClosed hCc.isClosed isClosed_Iic
  have hsub : C \ S ⊆ T := by
    rintro z ⟨hz, hzS⟩
    refine ⟨hz, ?_⟩
    by_contra hlt
    exact hzS (hS z hz (le_of_lt (not_le.mp hlt)))
  refine (measure_mono hsub).trans ?_
  apply gibbs_tail_of_midpoint C T hCc.measurableSet hTc.measurableSet f κ (f zs) t hκ zs
  · intro z hz
    refine ⟨?_, ?_⟩
    · have := hC hz hzs (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)
      simpa only [smul_add] using this
    · have := hf.2 hz hzs (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)
      simp only [smul_eq_mul] at this
      rw [smul_add]
      linarith
  · rintro z ⟨⟨_, hzT⟩, _⟩
    exact hzT

/-- Real-valued form of `gibbs_tail_of_concave`. -/
theorem gibbs_tail_of_concave_real (C : Set (EuclideanSpace ℝ (Fin m))) (hC : Convex ℝ C)
    (hCc : IsCompact C) (hpos : 0 < volume C) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hf : ConcaveOn ℝ C f) (hfc : ContinuousOn f C) (κ t : ℝ) (hκ : 0 ≤ κ)
    (S : Set (EuclideanSpace ℝ (Fin m)))
    (hS : ∀ z ∈ C, sSup (f '' C) - t ≤ f z → z ∈ S)
    (h0 : densityNormalizer (volume.restrict C)
      (fun z => ENNReal.ofReal (Real.exp (κ * f z))) ≠ 0)
    (htop : densityNormalizer (volume.restrict C)
      (fun z => ENNReal.ofReal (Real.exp (κ * f z))) ≠ ∞) :
    ((gibbsLaw (volume.restrict C) (fun z => κ * f z) h0 htop : Measure _) (C \ S)).toReal ≤
      2 ^ m * Real.exp (-κ * t / 2) :=
  ENNReal.toReal_le_of_le_ofReal (by positivity)
    (gibbs_tail_of_concave C hC hCc hpos f hf hfc κ t hκ S hS h0 htop)

end GibbsTail

section Latent

open KS1694Latent KS1694RIP PurePrivacy1694KSScoreSensitivity KS1694ActualUsefulGraph

variable {n m : ℕ}

/-- The latent score `F_G` of (8.24) is continuous in the sketch variable. -/
theorem latentScore_continuous {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] F) (Γ η a w : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (latentScore A Γ η a w Q) := by
  have hc0 := (latentObjective_joint_continuous A η a w Q).comp
    (continuous_swap (X := F) (Y := Matrix (Fin n) (Fin n) ℝ))
  have hc : Continuous (Function.uncurry
      (fun (z : F) (X : Matrix (Fin n) (Fin n) ℝ) => latentObjective A η a w Q X z)) := hc0
  exact IsCompact.continuous_sSup
    (f := fun (z : F) (X : Matrix (Fin n) (Fin n) ℝ) => latentObjective A η a w Q X z)
    (feasibleSet_compact (n := n) Γ) hc

/-- The public cube is measurable. -/
theorem publicCube_measurableSet (m : ℕ) : MeasurableSet (publicCube m) :=
  (publicCube_compact m).isClosed.measurableSet

/-- The public cube `[-3,3]^m` has positive volume. -/
theorem publicCube_volume_pos (m : ℕ) : 0 < volume (publicCube m) := by
  have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 3 ⊆ publicCube m := by
    intro z hz
    apply mem_publicCube_of_norm_le
    have := Metric.mem_ball.mp hz
    rw [dist_zero_right] at this
    exact this.le
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume 0 (by norm_num)) (measure_mono hball)

/-- The latent distribution `μ_G(dz) ∝ exp(nβ F_G(z)) dz` on the public cube, (8.24); its
normalizer is proved positive and finite. -/
def latentLaw (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Γ η a w : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin m)) :=
  gibbsLaw (volume.restrict (publicCube m)) (fun z => (n : ℝ) * β * latentScore A Γ η a w Q z)
    (gibbs_normalizer_ne_zero _ (publicCube_compact m) (publicCube_volume_pos m).ne' _
      (continuous_const.mul (latentScore_continuous A Γ η a w Q)).continuousOn)
    (gibbs_normalizer_ne_top _ (publicCube_compact m) _
      (continuous_const.mul (latentScore_continuous A Γ η a w Q)).continuousOn)

/-- The exponential-moment tail of Lemma 8.12 around the exact center `z_G`, at the
localization radius `r/100`: mass at most `2^m exp(-nβh/200)`. -/
theorem latent_tail_small_ball
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Γ η h r W β : ℝ) (hη : 0 ≤ η) (hh : 0 < h) (hr : 0 < r)
    (hrsmall : r ≤ 1 / 2000) (hβ : 0 ≤ β) (hRIP : RankTwoRIP A.toLinearMap r)
    (Q Y : Matrix (Fin n) (Fin n) ℝ) (hY : Y ∈ feasibleSet Γ)
    (hopt : ∀ X ∈ feasibleSet Γ, penalizedScore η Q X ≤ penalizedScore η Q Y)
    (hW : IsGreatest (penalizedScore η Q '' cappedFeasibleSet Γ (spectralTolerance r)) W)
    (hgap : h < penalizedScore η Q Y - W) (j : Fin n)
    (hmax : ∀ i, hY.1.isHermitian.eigenvalues i ≤ hY.1.isHermitian.eigenvalues j) :
    (latentLaw A Γ η (regularization h r) (residualWeight h r) Q β : Measure _)
      (publicCube m \
        Metric.closedBall (A (flat (projector (hY.1.isHermitian.eigenvectorBasis j)))) (r / 100))
      ≤ ENNReal.ofReal (2 ^ m * Real.exp (-((n : ℝ) * β * h) / 200)) := by
  set a := regularization h r with ha_def
  set w := residualWeight h r with hw_def
  set zG := A (flat (projector (hY.1.isHermitian.eigenvectorBasis j))) with hzG
  have ha : 0 ≤ a := by rw [ha_def]; unfold regularization; positivity
  have hw : 0 ≤ w := by rw [hw_def]; unfold residualWeight; positivity
  have hne : (feasibleSet Γ : Set (Matrix (Fin n) (Fin n) ℝ)).Nonempty := ⟨Y, hY⟩
  obtain ⟨zs, hzs, hzmax⟩ := exists_global_latent_maximum A Γ η a w Q hne
  have hκ : 0 ≤ (n : ℝ) * β := mul_nonneg (Nat.cast_nonneg n) hβ
  have hcont : ContinuousOn (fun z => (n : ℝ) * β * latentScore A Γ η a w Q z) (publicCube m) :=
    (continuous_const.mul (latentScore_continuous A Γ η a w Q)).continuousOn
  have core := gibbs_tail_of_midpoint (publicCube m) (Metric.closedBall zG (r / 100))ᶜ
    (publicCube_measurableSet m) Metric.isClosed_closedBall.measurableSet.compl
    (latentScore A Γ η a w Q) ((n : ℝ) * β) (latentScore A Γ η a w Q zs) (h / 100) hκ zs
    (by
      intro z hz
      refine ⟨publicCube_midpoint z zs hz hzs, ?_⟩
      have := latent_gap_midpoint A Γ η a w (latentScore A Γ η a w Q zs) hη ha hw Q hne z zs rfl
      linarith)
    (by
      rintro z ⟨hzB, hzC⟩
      by_contra hlt
      apply hzB
      rw [Metric.mem_closedBall, dist_eq_norm]
      apply near_global_latent_localization A Γ η h r W hη hh hr hrsmall hRIP Q Y hY hopt hW
        hgap j hmax z
      intro z' hz'
      have := hzmax z' hz'
      linarith)
    (gibbs_normalizer_ne_zero _ (publicCube_compact m) (publicCube_volume_pos m).ne' _ hcont)
    (gibbs_normalizer_ne_top _ (publicCube_compact m) _ hcont)
  have hsub : publicCube m \ Metric.closedBall zG (r / 100) ⊆ (Metric.closedBall zG (r / 100))ᶜ :=
    fun z hz => hz.2
  refine (measure_mono hsub).trans (le_of_le_of_eq core ?_)
  congr 2
  ring_nf

/-- The arithmetic of the last display of the proof of Lemma 8.12. -/
private theorem tail_arith (m n : ℕ) (β h : ℝ)
    (htail : (m : ℝ) * Real.log 2 - n * β * h / 200 ≤ -10 * n) :
    2 ^ m * Real.exp (-((n : ℝ) * β * h) / 200) ≤ Real.exp (-9 * n) := by
  have h2 : (2 : ℝ) ^ m = Real.exp (m * Real.log 2) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  rw [h2, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- Lemma 8.12 (Localization of the latent distribution): on a certified graph and a map with
rank-two RIP, the good ball lies in the cube, near-maximal points are `r/100`-close to `z_G`,
and `μ_G(𝒵 \ B_G) ≤ e^{-9n}` (8.26) under the margin `m log 2 - nβh/200 ≤ -10n`. -/
theorem lemma8_12
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Γ η h r W β : ℝ) (hη : 0 ≤ η) (hh : 0 < h) (hr : 0 < r)
    (hrsmall : r ≤ 1 / 2000) (hβ : 0 ≤ β) (hRIP : RankTwoRIP A.toLinearMap r)
    (Q Y : Matrix (Fin n) (Fin n) ℝ) (hY : Y ∈ feasibleSet Γ)
    (hopt : ∀ X ∈ feasibleSet Γ, penalizedScore η Q X ≤ penalizedScore η Q Y)
    (hW : IsGreatest (penalizedScore η Q '' cappedFeasibleSet Γ (spectralTolerance r)) W)
    (hgap : h < penalizedScore η Q Y - W) (j : Fin n)
    (hmax : ∀ i, hY.1.isHermitian.eigenvalues i ≤ hY.1.isHermitian.eigenvalues j)
    (htail : (m : ℝ) * Real.log 2 - n * β * h / 200 ≤ -10 * n) :
    Metric.closedBall (A (flat (projector (hY.1.isHermitian.eigenvectorBasis j)))) r ⊆
        publicCube m ∧
      (∀ z ∈ publicCube m, (∀ z' ∈ publicCube m,
          latentScore A Γ η (regularization h r) (residualWeight h r) Q z' - h / 100 ≤
            latentScore A Γ η (regularization h r) (residualWeight h r) Q z) →
        ‖z - A (flat (projector (hY.1.isHermitian.eigenvectorBasis j)))‖ ≤ r / 100) ∧
      (latentLaw A Γ η (regularization h r) (residualWeight h r) Q β : Measure _)
        (publicCube m \
          Metric.closedBall (A (flat (projector (hY.1.isHermitian.eigenvectorBasis j)))) r)
        ≤ ENNReal.ofReal (Real.exp (-9 * n)) := by
  refine ⟨good_ball_in_cube A r hr.le hrsmall hRIP _
      (hY.1.isHermitian.eigenvectorBasis.orthonormal.1 j), ?_, ?_⟩
  · intro z _ hnear
    exact near_global_latent_localization A Γ η h r W hη hh hr hrsmall hRIP Q Y hY hopt hW
      hgap j hmax z hnear
  · have hsub : publicCube m \
        Metric.closedBall (A (flat (projector (hY.1.isHermitian.eigenvectorBasis j)))) r ⊆
        publicCube m \
          Metric.closedBall (A (flat (projector (hY.1.isHermitian.eigenvectorBasis j))))
            (r / 100) :=
      Set.sdiff_subset_sdiff_right (Metric.closedBall_subset_closedBall (by linarith))
    refine (measure_mono hsub).trans ((latent_tail_small_ball A Γ η h r W β hη hh hr hrsmall hβ
      hRIP Q Y hY hopt hW hgap j hmax).trans ?_)
    exact ENNReal.ofReal_le_ofReal (tail_arith m n β h htail)

end Latent

section Params

open KS1694Latent KS1694RIP PurePrivacy1694KSScoreSensitivity PurePrivacy1694.KSParams

variable {d γ ε : ℝ} {K L η : ℚ} {RIPConst : ℚ → ℕ → Prop}

/-- The public constants `a, w, ν` of (A.16)–(A.18) are `regularization h r`,
`residualWeight h r` and `spectralTolerance r` at the public rationals `h, r`. -/
theorem publicParams_latent_constants (P : KSPublicParams d γ ε K L η RIPConst) :
    ((P.a : ℚ) : ℝ) = regularization (P.h : ℝ) (P.r : ℝ) ∧
      ((P.w : ℚ) : ℝ) = residualWeight (P.h : ℝ) (P.r : ℝ) ∧
      ((P.ν : ℚ) : ℝ) = spectralTolerance (P.r : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [P.a_eq]; unfold regularization; push_cast; ring
  · rw [P.w_eq]; unfold residualWeight; push_cast; ring
  · rw [P.ν_eq]; unfold spectralTolerance; push_cast; ring

/-- Lemma 8.12 with the public parameters of Appendix A.4 (`m = sketchDim C_T n`): the good
ball lies in the cube and `μ_G(𝒵 \ B_G) ≤ e^{-9n}`, the margin being
`KSPublicParams.latent_tail`. -/
theorem lemma8_12_params (P : KSPublicParams d γ ε K L η RIPConst) (n : ℕ)
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (sketchDim P.CT n)))
    (hRIP : RankTwoRIP A.toLinearMap (P.r : ℝ))
    (Q Y : Matrix (Fin n) (Fin n) ℝ) (hY : Y ∈ feasibleSet (P.Γ : ℝ))
    (hopt : ∀ X ∈ feasibleSet (P.Γ : ℝ),
      penalizedScore (η : ℝ) Q X ≤ penalizedScore (η : ℝ) Q Y)
    (W : ℝ)
    (hW : IsGreatest (penalizedScore (η : ℝ) Q '' cappedFeasibleSet (P.Γ : ℝ) (P.ν : ℝ)) W)
    (hgap : (P.h : ℝ) < penalizedScore (η : ℝ) Q Y - W) (j : Fin n)
    (hmax : ∀ i, hY.1.isHermitian.eigenvalues i ≤ hY.1.isHermitian.eigenvalues j) :
    Metric.closedBall (A (flat (projector (hY.1.isHermitian.eigenvectorBasis j)))) (P.r : ℝ) ⊆
        publicCube (sketchDim P.CT n) ∧
      (latentLaw A (P.Γ : ℝ) (η : ℝ) (P.a : ℝ) (P.w : ℝ) Q (P.β : ℝ) : Measure _)
        (publicCube (sketchDim P.CT n) \
          Metric.closedBall (A (flat (projector (hY.1.isHermitian.eigenvectorBasis j))))
            (P.r : ℝ))
        ≤ ENNReal.ofReal (Real.exp (-9 * n)) := by
  obtain ⟨ha, hw, hν⟩ := publicParams_latent_constants P
  rw [hν] at hW
  rw [ha, hw]
  have hr0 : (0 : ℝ) < P.r := by exact_mod_cast P.r_pos
  have hrs : (P.r : ℝ) ≤ 1 / 2000 := by
    have h1 := (Rat.cast_le (K := ℝ)).mpr P.r_le
    push_cast at h1
    linarith
  have hh0 : (0 : ℝ) < P.h := by exact_mod_cast P.h_pos
  have hβ0 : (0 : ℝ) ≤ P.β := by exact_mod_cast P.β_pos.le
  have hη0 : (0 : ℝ) ≤ η := by exact_mod_cast P.η_pos.le
  obtain ⟨h1, _, h3⟩ := lemma8_12 A P.Γ η P.h P.r W P.β hη0 hh0 hr0 hrs hβ0 hRIP Q Y hY hopt
    hW hgap j hmax (P.latent_tail n)
  exact ⟨h1, h3⟩

end Params

end

section Anchor

variable {n : ℕ}

/-- Squared Euclidean norm of the `j`th column of a rational matrix. -/
def colNormSq (P : Matrix (Fin n) (Fin n) ℚ) (j : Fin n) : ℚ := ∑ i, P i j ^ 2

/-- A column of maximal squared norm (the zero vector when `n = 0`). -/
def maxColumn (P : Matrix (Fin n) (Fin n) ℚ) : Fin n → ℚ :=
  match (List.finRange n).argmax (colNormSq P) with
  | some j => fun i => P i j
  | none => 0

/-- Rational bisection for `√s` on `[0,1]` by comparison of squares; returns `(lo, hi)`. -/
def sqrtBisect (s : ℚ) : ℕ → ℚ × ℚ
  | 0 => (0, 1)
  | N + 1 =>
    let p := sqrtBisect s N
    let c := (p.1 + p.2) / 2
    if c * c < s then (c, p.2) else (p.1, c)

/-- The power-method anchor of Lemma A.26: the maximal column `y` of `X^k`, divided by a
rational upper bound `D_y ≥ ‖y‖` from `2k` bisection steps. -/
def powerAnchor (X : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) : Fin n → ℚ :=
  let y := maxColumn (X ^ k)
  let D := (sqrtBisect (∑ i, y i ^ 2) (2 * k)).2
  fun i => y i / D

/-- Some `k` satisfies `2^{-k} · 32000 n ≤ r` when `r > 0`. -/
theorem exists_anchorExponent (r : ℚ) (hr : 0 < r) (n : ℕ) :
    ∃ k : ℕ, (1 / 2 : ℚ) ^ k * (32000 * n) ≤ r := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < r / (32000 * n + 1) by positivity)
    (show (1 / 2 : ℚ) < 1 by norm_num)
  refine ⟨k, ?_⟩
  have h1 : (1 / 2 : ℚ) ^ k * (32000 * n + 1) < r := by
    rwa [lt_div_iff₀ (by positivity)] at hk
  have h2 : (0 : ℚ) ≤ (1 / 2) ^ k := by positivity
  nlinarith

/-- The least `k` with `2^{-k} ≤ r/(32000n)` (Lemma A.26); `0` if `r ≤ 0`. -/
def anchorExponent (r : ℚ) (n : ℕ) : ℕ :=
  if h : 0 < r then Nat.find (exists_anchorExponent r h n) else 0


private theorem sqrtBisect_spec (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (N : ℕ) :
    0 ≤ (sqrtBisect s N).1 ∧ (sqrtBisect s N).1 * (sqrtBisect s N).1 ≤ s ∧
      s ≤ (sqrtBisect s N).2 * (sqrtBisect s N).2 ∧
      (sqrtBisect s N).2 - (sqrtBisect s N).1 = (1 / 2) ^ N := by
  induction N with
  | zero => simp [sqrtBisect, hs0, hs1]
  | succ N ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    simp only [sqrtBisect]
    split_ifs with hc
    · have hN : (0 : ℚ) ≤ (1 / 2) ^ N := by positivity
      refine ⟨?_, hc.le, h3, ?_⟩
      · dsimp only
        linarith
      · dsimp only
        rw [pow_succ]
        linarith
    · refine ⟨h1, h2, not_lt.mp hc, ?_⟩
      dsimp only
      rw [pow_succ]
      linarith


/-- The anchor exponent satisfies `2^{-k} · 32000 n ≤ r`. -/
theorem anchorExponent_spec (r : ℚ) (hr : 0 < r) (n : ℕ) :
    (1 / 2 : ℚ) ^ anchorExponent r n * (32000 * n) ≤ r := by
  unfold anchorExponent
  rw [dif_pos hr]
  exact Nat.find_spec (exists_anchorExponent r hr n)

/-- The rational anchor `q_G` of Lemma A.26 computed from the rational near optimizer `X̄_G`. -/
def rationalAnchor (X : Matrix (Fin n) (Fin n) ℚ) (r : ℚ) : Fin n → ℚ :=
  powerAnchor X (anchorExponent r n)

end Anchor

noncomputable section

section AnchorSpec

variable {n : ℕ}

/-- The upper bisection endpoint bounds `√s` within `2^{-N}`. -/
theorem sqrtBisect_upper (s : ℚ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (N : ℕ) :
    Real.sqrt s ≤ ((sqrtBisect s N).2 : ℝ) ∧
      ((sqrtBisect s N).2 : ℝ) - Real.sqrt s ≤ (1 / 2) ^ N := by
  obtain ⟨h1, h2, h3, h4⟩ := sqrtBisect_spec s hs0 hs1 N
  have h1' : (0 : ℝ) ≤ (sqrtBisect s N).1 := by exact_mod_cast h1
  have h2' : ((sqrtBisect s N).1 : ℝ) * (sqrtBisect s N).1 ≤ s := by exact_mod_cast h2
  have h3' : (s : ℝ) ≤ ((sqrtBisect s N).2 : ℝ) * (sqrtBisect s N).2 := by exact_mod_cast h3
  have h4' : ((sqrtBisect s N).2 : ℝ) - (sqrtBisect s N).1 = (1 / 2) ^ N := by
    have := congrArg (fun x : ℚ => (x : ℝ)) h4
    push_cast at this
    linarith
  have hhi : (0 : ℝ) ≤ (sqrtBisect s N).2 := by
    have : (0 : ℝ) ≤ (1 / 2) ^ N := by positivity
    linarith
  have hup : Real.sqrt s ≤ (sqrtBisect s N).2 := by
    calc Real.sqrt s ≤ Real.sqrt (((sqrtBisect s N).2 : ℝ) * (sqrtBisect s N).2) :=
          Real.sqrt_le_sqrt h3'
      _ = _ := Real.sqrt_mul_self hhi
  have hlo : ((sqrtBisect s N).1 : ℝ) ≤ Real.sqrt s := by
    calc ((sqrtBisect s N).1 : ℝ) = Real.sqrt (((sqrtBisect s N).1 : ℝ) * (sqrtBisect s N).1) :=
          (Real.sqrt_mul_self h1').symm
      _ ≤ _ := Real.sqrt_le_sqrt h2'
  exact ⟨hup, by linarith⟩

section Spectral

variable (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian)

private theorem pow_mulVec_eig (k : ℕ) (i : Fin n) :
    (M ^ k) *ᵥ (hM.eigenvectorBasis i).ofLp =
      hM.eigenvalues i ^ k • (hM.eigenvectorBasis i).ofLp := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, hM.mulVec_eigenvectorBasis, Matrix.mulVec_smul, ih,
      smul_smul, pow_succ, mul_comm]

private def colVec (P : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => P i j)

private theorem inner_eig_col (k : ℕ) (i j : Fin n) :
    ⟪hM.eigenvectorBasis i, colVec (M ^ k) j⟫ =
      hM.eigenvalues i ^ k * hM.eigenvectorBasis i j := by
  have hP := hM.pow k
  have hmv := congrFun (pow_mulVec_eig M hM k i) j
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hmv
  rw [← hmv]
  simp only [colVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  apply Finset.sum_congr rfl
  intro l _
  have := hP.apply j l
  simp only [star_trivial] at this
  rw [this]

private theorem col_norm_sq (k : ℕ) (j : Fin n) :
    ‖colVec (M ^ k) j‖ ^ 2 = ∑ i, (hM.eigenvalues i ^ k * hM.eigenvectorBasis i j) ^ 2 := by
  rw [← hM.eigenvectorBasis.sum_sq_inner_right]
  simp only [inner_eig_col M hM]

private theorem sum_eig_coord_sq (j : Fin n) : ∑ i, (hM.eigenvectorBasis i j) ^ 2 = 1 := by
  have h := hM.eigenvectorBasis.sum_sq_inner_right (EuclideanSpace.single j (1 : ℝ))
  simp only [EuclideanSpace.inner_single_right, one_mul, conj_trivial, PiLp.norm_single,
    norm_one, one_pow] at h
  exact h

private theorem sum_coord_sq_eig (i : Fin n) : ∑ j, (hM.eigenvectorBasis i j) ^ 2 = 1 := by
  have h := hM.eigenvectorBasis.orthonormal.1 i
  have h2 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => ℝ) (hM.eigenvectorBasis i)
  rw [h] at h2
  simpa only [Real.norm_eq_abs, sq_abs, one_pow] using h2.symm

end Spectral

section PSD

private theorem eig_sum_one (M : Matrix (Fin n) (Fin n) ℝ) (hP : M.PosSemidef) (htr : M.trace = 1) :
    ∑ i, hP.isHermitian.eigenvalues i = 1 :=
  hP.isHermitian.trace_eq_sum_eigenvalues.symm.trans htr

private theorem eig_le_one (M : Matrix (Fin n) (Fin n) ℝ) (hP : M.PosSemidef) (htr : M.trace = 1)
    (i : Fin n) : hP.isHermitian.eigenvalues i ≤ 1 := by
  rw [← eig_sum_one M hP htr]
  exact Finset.single_le_sum (fun l _ => hP.eigenvalues_nonneg l) (Finset.mem_univ i)

private theorem eig_other_lt (M : Matrix (Fin n) (Fin n) ℝ) (hP : M.PosSemidef) (htr : M.trace = 1)
    (ν : ℝ) (jb : Fin n) (hjb : 1 - ν < hP.isHermitian.eigenvalues jb)
    (i : Fin n) (hi : i ≠ jb) : hP.isHermitian.eigenvalues i < ν := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i, jb})
    (fun l _ _ => hP.eigenvalues_nonneg l)
  rw [Finset.sum_pair hi, eig_sum_one M hP htr] at h
  linarith

private theorem col_norm_sq_le_one (M : Matrix (Fin n) (Fin n) ℝ) (hP : M.PosSemidef)
    (htr : M.trace = 1) (k : ℕ) (j : Fin n) : ‖colVec (M ^ k) j‖ ^ 2 ≤ 1 := by
  rw [col_norm_sq M hP.isHermitian, ← sum_eig_coord_sq M hP.isHermitian j]
  apply Finset.sum_le_sum
  intro i _
  have h0 := hP.eigenvalues_nonneg i
  have h1 := eig_le_one M hP htr i
  have hk0 : 0 ≤ hP.isHermitian.eigenvalues i ^ k := pow_nonneg h0 k
  have hk1 : hP.isHermitian.eigenvalues i ^ k ≤ 1 := pow_le_one₀ h0 h1
  rw [mul_pow]
  have : (hP.isHermitian.eigenvalues i ^ k) ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (hP.isHermitian.eigenvectorBasis i j)]

private theorem col_perp_le (M : Matrix (Fin n) (Fin n) ℝ) (hP : M.PosSemidef) (htr : M.trace = 1)
    (ν : ℝ) (jb : Fin n)
    (hjb : 1 - ν < hP.isHermitian.eigenvalues jb) (k : ℕ) (j : Fin n) :
    ‖colVec (M ^ k) j‖ ^ 2 - ⟪hP.isHermitian.eigenvectorBasis jb, colVec (M ^ k) j⟫ ^ 2 ≤
      (ν ^ k) ^ 2 := by
  rw [← hP.isHermitian.eigenvectorBasis.sum_sq_inner_right,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ jb), add_sub_cancel_left]
  calc ∑ i ∈ Finset.univ.erase jb, ⟪hP.isHermitian.eigenvectorBasis i, colVec (M ^ k) j⟫ ^ 2
      ≤ ∑ i ∈ Finset.univ.erase jb, (ν ^ k) ^ 2 * (hP.isHermitian.eigenvectorBasis i j) ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        rw [inner_eig_col M hP.isHermitian, mul_pow]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have h0 := hP.eigenvalues_nonneg i
        have hlt := eig_other_lt M hP htr ν jb hjb i (Finset.ne_of_mem_erase hi)
        exact pow_le_pow_left₀ (pow_nonneg h0 k) (pow_le_pow_left₀ h0 hlt.le k) 2
    _ ≤ ∑ i, (ν ^ k) ^ 2 * (hP.isHermitian.eigenvectorBasis i j) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun i _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = (ν ^ k) ^ 2 := by rw [← Finset.mul_sum, sum_eig_coord_sq M hP.isHermitian j, mul_one]

private theorem exists_col_large (M : Matrix (Fin n) (Fin n) ℝ) (hP : M.PosSemidef) (hn : 0 < n) (jb : Fin n) (k : ℕ) :
    ∃ j, (hP.isHermitian.eigenvalues jb ^ k) ^ 2 / n ≤
      ⟪hP.isHermitian.eigenvectorBasis jb, colVec (M ^ k) j⟫ ^ 2 := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  have hsum : ∑ _j : Fin n, (1 / n : ℝ) ≤ ∑ j, (hP.isHermitian.eigenvectorBasis jb j) ^ 2 := by
    rw [sum_coord_sq_eig M hP.isHermitian jb]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
    rfl
  obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le hne hsum
  refine ⟨j, ?_⟩
  rw [inner_eig_col M hP.isHermitian, mul_pow]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn']
  have := mul_le_mul_of_nonneg_left hj (sq_nonneg (hP.isHermitian.eigenvalues jb ^ k))
  rw [show (hP.isHermitian.eigenvalues jb ^ k) ^ 2 * (1 / n) =
    (hP.isHermitian.eigenvalues jb ^ k) ^ 2 / n by ring] at this
  rw [div_le_iff₀ hn'] at this
  exact this

end PSD

private theorem maxColumn_spec (P : Matrix (Fin n) (Fin n) ℚ) (hn : 0 < n) :
    ∃ j, maxColumn P = (fun i => P i j) ∧ ∀ j', colNormSq P j' ≤ colNormSq P j := by
  cases h : (List.finRange n).argmax (colNormSq P) with
  | none =>
    rw [List.argmax_eq_none] at h
    have := congrArg List.length h
    simp at this
    omega
  | some j =>
    refine ⟨j, ?_, fun j' => List.le_of_mem_argmax (List.mem_finRange j') h⟩
    simp only [maxColumn, h]

/-- Normalization error for a vector with small component orthogonal to a unit vector. -/
private theorem normalize_close {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (y v : E) (hv : ‖v‖ = 1) (hy : 0 < ‖y‖) (ε : ℝ)
    (hperp : ‖y‖ ^ 2 - ⟪v, y⟫ ^ 2 ≤ ε ^ 2) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ‖‖y‖⁻¹ • y - s • v‖ ^ 2 ≤ 2 * ε ^ 2 / ‖y‖ ^ 2 := by
  set Y := ‖y‖ with hY
  set a := |⟪v, y⟫| with ha
  have haY : a ≤ Y := by
    have := abs_real_inner_le_norm v y
    rw [hv, one_mul] at this
    exact this
  have ha0 : 0 ≤ a := abs_nonneg _
  have hsq : a ^ 2 = ⟪v, y⟫ ^ 2 := sq_abs _
  have key : ∀ s : ℝ, (s = 1 ∨ s = -1) → s * ⟪v, y⟫ = a →
      ‖Y⁻¹ • y - s • v‖ ^ 2 ≤ 2 * ε ^ 2 / Y ^ 2 := by
    intro s hs hsa
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [norm_sub_sq_real, norm_smul, norm_smul, hv, inner_smul_left, inner_smul_right,
      real_inner_comm, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hy]
    have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [hsabs]
    simp only [conj_trivial]
    have hYne : Y ≠ 0 := hy.ne'
    have e1 : (Y⁻¹ * Y) ^ 2 = 1 := by rw [inv_mul_cancel₀ hYne, one_pow]
    rw [e1]
    have e2 : Y⁻¹ * (s * ⟪v, y⟫) = a / Y := by rw [hsa]; field_simp
    rw [show 2 * (Y⁻¹ * (s * ⟪v, y⟫)) = 2 * (a / Y) by rw [e2]]
    rw [le_div_iff₀ (by positivity)]
    have : (1 - 2 * (a / Y) + (1 * 1) ^ 2) * Y ^ 2 = 2 * Y ^ 2 - 2 * a * Y := by
      field_simp
      ring
    rw [this]
    nlinarith
  rcases le_or_gt 0 ⟪v, y⟫ with hpos | hneg
  · exact ⟨1, Or.inl rfl, key 1 (Or.inl rfl) (by rw [ha, abs_of_nonneg hpos, one_mul])⟩
  · exact ⟨-1, Or.inr rfl, key (-1) (Or.inr rfl) (by rw [ha, abs_of_neg hneg]; ring)⟩

/-- The real Euclidean vector of a rational vector. -/
def ratVec (v : Fin n → ℚ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => (v i : ℝ))

/-- Power-method accuracy in Lemma A.26: if `X̄` is PSD of trace one with an eigenvalue
`λ > 1 - ν`, `ν ≤ 1/3`, and `2^{-k} · 32000 n ≤ r`, then `‖q‖ ≤ 1` and
`‖q - s v̄‖ < r/1000` for a sign `s` and the corresponding unit eigenvector `v̄`. -/
theorem powerAnchor_spec (X : Matrix (Fin n) (Fin n) ℚ) (hn : 0 < n)
    (hX : (X.map (↑) : Matrix (Fin n) (Fin n) ℝ).PosSemidef)
    (htr : (X.map (↑) : Matrix (Fin n) (Fin n) ℝ).trace = 1)
    (ν : ℝ) (hν0 : 0 ≤ ν) (hν : ν ≤ 1 / 3) (jb : Fin n)
    (hlam : 1 - ν < hX.isHermitian.eigenvalues jb)
    (r : ℝ) (hr : 0 < r) (k : ℕ) (hk : (1 / 2 : ℝ) ^ k * (32000 * n) ≤ r) :
    ‖ratVec (powerAnchor X k)‖ ≤ 1 ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ‖ratVec (powerAnchor X k) - s • hX.isHermitian.eigenvectorBasis jb‖ < r / 1000 := by
  set M : Matrix (Fin n) (Fin n) ℝ := X.map (↑) with hMdef
  set lam := hX.isHermitian.eigenvalues jb with hlamdef
  set v := hX.isHermitian.eigenvectorBasis jb with hv
  have hvn : ‖v‖ = 1 := hX.isHermitian.eigenvectorBasis.orthonormal.1 jb
  obtain ⟨jstar, hcol, hbest⟩ := maxColumn_spec (X ^ k) hn
  set yq := maxColumn (X ^ k) with hyq
  set sq : ℚ := ∑ i, yq i ^ 2 with hsq
  set D : ℚ := (sqrtBisect sq (2 * k)).2 with hD
  have hpowcast : ∀ i j, (((X ^ k) i j : ℚ) : ℝ) = (M ^ k) i j := by
    intro i j
    have := congrFun (congrFun (Matrix.map_pow X (Rat.castHom ℝ) k) i) j
    simpa [hMdef] using this
  set y := colVec (M ^ k) jstar with hydef
  have hy : ratVec yq = y := by
    ext i
    simp [ratVec, hydef, colVec, hcol, hpowcast]
  have hcolnorm : ∀ j, ((colNormSq (X ^ k) j : ℚ) : ℝ) = ‖colVec (M ^ k) j‖ ^ 2 := by
    intro j
    rw [PiLp.norm_sq_eq_of_L2]
    simp [colNormSq, colVec, hpowcast]
  have hsqY : (sq : ℝ) = ‖y‖ ^ 2 := by
    have : sq = colNormSq (X ^ k) jstar := by
      simp only [hsq, colNormSq, hcol]
    rw [this, hcolnorm]
  -- spectral facts
  have hlam1 : lam ≤ 1 := eig_le_one M hX htr jb
  have hlamh : 1 / 2 ≤ lam := by linarith
  have hlam0 : 0 < lam := by linarith
  have hYle : ‖y‖ ^ 2 ≤ 1 := col_norm_sq_le_one M hX htr k jstar
  have hperp : ‖y‖ ^ 2 - ⟪v, y⟫ ^ 2 ≤ (ν ^ k) ^ 2 := col_perp_le M hX htr ν jb hlam k jstar
  obtain ⟨j0, hj0⟩ := exists_col_large M hX hn jb k
  have hYlow : (lam ^ k) ^ 2 / n ≤ ‖y‖ ^ 2 := by
    have h1 : ⟪v, colVec (M ^ k) j0⟫ ^ 2 ≤ ‖colVec (M ^ k) j0‖ ^ 2 := by
      rw [← hX.isHermitian.eigenvectorBasis.sum_sq_inner_right]
      exact Finset.single_le_sum (f := fun i => ⟪hX.isHermitian.eigenvectorBasis i,
        colVec (M ^ k) j0⟫ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ jb)
    have h2 : ‖colVec (M ^ k) j0‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [← hcolnorm, hydef, ← hcolnorm]
      exact_mod_cast hbest j0
    exact hj0.trans (h1.trans h2)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set p : ℝ := (1 / 2 : ℝ) ^ k with hp
  have hp0 : 0 < p := by positivity
  have hlamk : p ≤ lam ^ k := pow_le_pow_left₀ (by norm_num) hlamh k
  have hνk : ν ^ k ≤ lam ^ k * p := by
    rw [hp, ← mul_pow]
    exact pow_le_pow_left₀ hν0 (by linarith) k
  have hlk0 : 0 < lam ^ k := pow_pos hlam0 k
  -- lower bound on the column norm
  have hYlow' : p ^ 2 / n ≤ ‖y‖ ^ 2 := by
    refine le_trans ?_ hYlow
    apply div_le_div_of_nonneg_right _ hnR.le
    exact pow_le_pow_left₀ hp0.le hlamk 2
  have hYpos : 0 < ‖y‖ := by
    have : 0 < ‖y‖ ^ 2 := lt_of_lt_of_le (by positivity) hYlow'
    exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at this; norm_num at this)
  -- bisection
  have hsq0 : (0 : ℚ) ≤ sq := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hsq1 : sq ≤ 1 := by
    have : (sq : ℝ) ≤ 1 := by rw [hsqY]; exact hYle
    exact_mod_cast this
  obtain ⟨hDlow, hDup⟩ := sqrtBisect_upper sq hsq0 hsq1 (2 * k)
  have hsqrt : Real.sqrt (sq : ℝ) = ‖y‖ := by
    rw [hsqY, Real.sqrt_sq (norm_nonneg _)]
  rw [hsqrt] at hDlow hDup
  have hp2 : (1 / 2 : ℝ) ^ (2 * k) = p ^ 2 := by rw [hp, ← pow_mul, mul_comm]
  rw [hp2] at hDup
  have hDpos : (0 : ℝ) < D := lt_of_lt_of_le hYpos hDlow
  -- the anchor as a rescaling of the column
  have hq : ratVec (powerAnchor X k) = ((D : ℝ))⁻¹ • y := by
    rw [← hy]
    ext i
    simp [ratVec, powerAnchor, hyq, hD, hsq, div_eq_inv_mul]
  rw [hq]
  refine ⟨?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hDpos]
    rw [inv_mul_le_iff₀ hDpos, mul_one]
    exact hDlow
  · obtain ⟨s, hs, hclose⟩ := normalize_close y v hvn hYpos (ν ^ k) hperp
    refine ⟨s, hs, ?_⟩
    -- the normalization error
    have hrescale : ‖((D : ℝ))⁻¹ • y - ‖y‖⁻¹ • y‖ ≤ p ^ 2 / ‖y‖ := by
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      have hinv : ((D : ℝ))⁻¹ ≤ ‖y‖⁻¹ := inv_anti₀ hYpos hDlow
      rw [abs_of_nonpos (by linarith), neg_sub]
      rw [div_eq_mul_inv, ← sub_nonneg]
      have e : p ^ 2 * ‖y‖⁻¹ - (‖y‖⁻¹ - ((D : ℝ))⁻¹) * ‖y‖ =
          (p ^ 2 - (D - ‖y‖) * (‖y‖ / D)) * ‖y‖⁻¹ := by
        field_simp
      rw [e]
      apply mul_nonneg _ (inv_nonneg.mpr (norm_nonneg _))
      have hratio : ‖y‖ / D ≤ 1 := (div_le_one hDpos).mpr hDlow
      have hd0 : 0 ≤ (D : ℝ) - ‖y‖ := by linarith
      nlinarith [div_nonneg (norm_nonneg y) hDpos.le]
    have hpn : p * n ≤ r / 32000 := by
      rw [le_div_iff₀ (by norm_num)]
      linarith
    have hr32 : 0 ≤ r / 32000 := by positivity
    have h2 : p ^ 2 * n ≤ (r / 32000) ^ 2 := by
      have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      calc p ^ 2 * n ≤ p ^ 2 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hnn (sq_nonneg p)
        _ = (p * n) ^ 2 := by ring
        _ ≤ (r / 32000) ^ 2 := pow_le_pow_left₀ (by positivity) hpn 2
    have hp2n : p ^ 2 / ‖y‖ ≤ r / 32000 := by
      apply (sq_le_sq₀ (by positivity) hr32).mp
      rw [div_pow, div_le_iff₀ (by positivity)]
      have h1 : (p ^ 2) ^ 2 ≤ p ^ 2 * n * ‖y‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hYlow' (show 0 ≤ p ^ 2 * n by positivity)
        rw [show p ^ 2 * n * (p ^ 2 / n) = (p ^ 2) ^ 2 by field_simp] at this
        exact this
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
    have hnorm2 : ‖‖y‖⁻¹ • y - s • v‖ < r / 16000 := by
      apply (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
      refine lt_of_le_of_lt hclose ?_
      rw [div_lt_iff₀ (by positivity)]
      have hν2 : (ν ^ k) ^ 2 ≤ (lam ^ k) ^ 2 * p ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (pow_nonneg hν0 k) hνk 2
      have hl2 : (lam ^ k) ^ 2 ≤ n * ‖y‖ ^ 2 := by
        rw [div_le_iff₀ hnR] at hYlow
        linarith
      have h1 : (ν ^ k) ^ 2 ≤ p ^ 2 * n * ‖y‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_right hl2 (sq_nonneg p)
        linarith
      have h3 : (ν ^ k) ^ 2 ≤ (r / 32000) ^ 2 * ‖y‖ ^ 2 :=
        h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
      have h4 : 0 < (r / 32000) ^ 2 * ‖y‖ ^ 2 := by positivity
      have h5 : (r / 16000) ^ 2 = 4 * (r / 32000) ^ 2 := by ring
      rw [h5]
      linarith
    calc ‖((D : ℝ))⁻¹ • y - s • v‖
        ≤ ‖((D : ℝ))⁻¹ • y - ‖y‖⁻¹ • y‖ + ‖‖y‖⁻¹ • y - s • v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < r / 32000 + r / 16000 := by linarith
      _ < r / 1000 := by linarith

end AnchorSpec

section RationalLocalization

open KS1694Latent KS1694RIP KS1694Direction PurePrivacy1694KSScoreSensitivity

variable {n m : ℕ}

/-- Frobenius bound `‖qqᵀ - vvᵀ‖_F ≤ (‖q‖ + ‖v‖) ‖q - v‖` for `‖q‖ ≤ 1 = ‖v‖`, squared. -/
private theorem flat_projector_sub_sq_le (q v : EuclideanSpace ℝ (Fin n)) (hq : ‖q‖ ≤ 1)
    (hv : ‖v‖ = 1) : ‖flat (projector q - projector v)‖ ^ 2 ≤ 4 * ‖q - v‖ ^ 2 := by
  rw [flat_sub, norm_sub_sq_real, norm_sub_sq_real, flat_projector_inner]
  have hqq : ‖flat (projector q)‖ ^ 2 = ‖q‖ ^ 4 := by
    rw [← real_inner_self_eq_norm_sq, flat_projector_inner, real_inner_self_eq_norm_sq]
    ring
  have hvv : ‖flat (projector v)‖ ^ 2 = 1 := by rw [flat_projector_norm v hv]; norm_num
  rw [hqq, hvv, hv]
  have hc : |⟪q, v⟫| ≤ ‖q‖ := by
    have := abs_real_inner_le_norm q v
    rwa [hv, mul_one] at this
  have hρ0 : 0 ≤ ‖q‖ := norm_nonneg _
  obtain ⟨hc1, hc2⟩ := abs_le.mp hc
  have h1 : 0 ≤ (‖q‖ - ⟪q, v⟫) * (1 + ‖q‖ + ‖q‖ ^ 2 - ⟪q, v⟫) :=
    mul_nonneg (by linarith) (by nlinarith)
  have h2 : 0 ≤ (4 - (1 + ‖q‖) ^ 2) * (‖q‖ ^ 2 + 1 - 2 * ⟪q, v⟫) :=
    mul_nonneg (by nlinarith) (by nlinarith)
  nlinarith

/-- Rank-two RIP bounds the sketch of a difference of two rank-one projectors. -/
private theorem rip_projector_sub_sq_le
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) (r : ℝ)
    (hRIP : RankTwoRIP A.toLinearMap r) (q v : EuclideanSpace ℝ (Fin n)) :
    ‖A (flat (projector q - projector v))‖ ^ 2 ≤
      (1 + r) * ‖flat (projector q - projector v)‖ ^ 2 := by
  have hr := hRIP (projector q - projector v)
    ((projector_hermitian q).sub (projector_hermitian v))
    (by simpa [sub_eq_add_neg] using projector_add_smul_rank q v (-1))
  simp only [ContinuousLinearMap.coe_coe] at hr
  have := (abs_le.mp hr).2
  linarith

/-- The first two steps of the proof of Lemma A.26: the near optimizer `X̄_G` has an eigenvalue
`λ₁(X̄_G) > 1 - ν`, and its eigenvector satisfies `⟨v̄_G, w_G⟩² > 1 - 6ν` (A.33). -/
theorem lemmaA26_direction (Γ ν η h W : ℝ) (hη : 0 ≤ η) (hh : 0 < h) (hν0 : 0 ≤ ν)
    (hν1 : ν < 1) (Q Y : Matrix (Fin n) (Fin n) ℝ) (hY : Y ∈ feasibleSet Γ)
    (hW : IsGreatest (penalizedScore η Q '' cappedFeasibleSet Γ ν) W)
    (hgap : h < penalizedScore η Q Y - W) (j : Fin n)
    (hmax : ∀ i, hY.1.isHermitian.eigenvalues i ≤ hY.1.isHermitian.eigenvalues j)
    (Xb : Matrix (Fin n) (Fin n) ℝ) (hXb : Xb ∈ feasibleSet Γ)
    (hnear : penalizedScore η Q Y - h / 4 ≤ penalizedScore η Q Xb) :
    ∃ jb : Fin n, 1 - ν < hXb.1.isHermitian.eigenvalues jb ∧
      1 - 6 * ν < ⟪hXb.1.isHermitian.eigenvectorBasis jb, hY.1.isHermitian.eigenvectorBasis j⟫ ^ 2 := by
  have hnot := not_cap_of_score_gt Γ ν η W Q Xb hXb hW (by linarith)
  obtain ⟨jb, hjb⟩ := exists_eigenvalue_gt_of_not_cap Xb hXb.1.isHermitian (1 - ν) hnot
  refine ⟨jb, hjb, ?_⟩
  have h5 := certified_common_direction Γ ν η h W hη hh hν0 hν1 Q Y hY hW hgap j hmax Xb hXb
    (by linarith)
  have hup := near_rankOne_quadratic_upper Xb hXb.1 hXb.2.1 jb ν hν0 hjb
    (hY.1.isHermitian.eigenvectorBasis j) (hY.1.isHermitian.eigenvectorBasis.orthonormal.1 j)
  linarith

/-- Lemma A.26 (Rational localization), for the power-method anchor `q = powerAnchor X̄ k`:
`‖q‖ ≤ 1`, `‖z̄ - z_G‖ < r/50` for `z̄ = 𝒜(qqᵀ)`, the ball inclusions (A.31), the rational ball
lies in the cube, and `μ_G(𝒵 \ B(z̄, r/2)) ≤ e^{-9n}` (A.32). -/
theorem lemmaA26
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Γ η h r W β : ℝ) (hη : 0 ≤ η) (hh : 0 < h) (hr : 0 < r)
    (hrsmall : r ≤ 1 / 2000) (hβ : 0 ≤ β) (hRIP : RankTwoRIP A.toLinearMap r)
    (Q Y : Matrix (Fin n) (Fin n) ℝ) (hY : Y ∈ feasibleSet Γ)
    (hopt : ∀ X ∈ feasibleSet Γ, penalizedScore η Q X ≤ penalizedScore η Q Y)
    (hW : IsGreatest (penalizedScore η Q '' cappedFeasibleSet Γ (spectralTolerance r)) W)
    (hgap : h < penalizedScore η Q Y - W) (j : Fin n)
    (hmax : ∀ i, hY.1.isHermitian.eigenvalues i ≤ hY.1.isHermitian.eigenvalues j)
    (Xbar : Matrix (Fin n) (Fin n) ℚ)
    (hXbar : (Xbar.map (↑) : Matrix (Fin n) (Fin n) ℝ) ∈ feasibleSet Γ)
    (hnear : penalizedScore η Q Y - h / 4 ≤
      penalizedScore η Q (Xbar.map (↑) : Matrix (Fin n) (Fin n) ℝ))
    (k : ℕ) (hk : (1 / 2 : ℝ) ^ k * (32000 * n) ≤ r)
    (htail : (m : ℝ) * Real.log 2 - n * β * h / 200 ≤ -10 * n) :
    ‖ratVec (powerAnchor Xbar k)‖ ≤ 1 ∧
      ‖A (flat (projector (ratVec (powerAnchor Xbar k)))) -
          A (flat (projector (hY.1.isHermitian.eigenvectorBasis j)))‖ < r / 50 ∧
      Metric.closedBall (A (flat (projector (hY.1.isHermitian.eigenvectorBasis j)))) (r / 100) ⊆
          Metric.ball (A (flat (projector (ratVec (powerAnchor Xbar k))))) (r / 2) ∧
      Metric.closedBall (A (flat (projector (ratVec (powerAnchor Xbar k))))) (r / 2) ⊆
          Metric.ball (A (flat (projector (hY.1.isHermitian.eigenvectorBasis j)))) r ∧
      Metric.closedBall (A (flat (projector (ratVec (powerAnchor Xbar k))))) (r / 2) ⊆
          publicCube m ∧
      (latentLaw A Γ η (regularization h r) (residualWeight h r) Q β : Measure _)
        (publicCube m \
          Metric.closedBall (A (flat (projector (ratVec (powerAnchor Xbar k))))) (r / 2))
        ≤ ENNReal.ofReal (Real.exp (-9 * n)) := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      have := hY.2.1
      simp [Matrix.trace] at this
    · exact hpos
  set ν := spectralTolerance r with hνdef
  have hν0 : 0 ≤ ν := by rw [hνdef]; unfold spectralTolerance; positivity
  have hνr : ν = r ^ 2 / 1000000 := by rw [hνdef]; rfl
  have hr2 : r ^ 2 ≤ 1 / 4000000 := by nlinarith
  have hν13 : ν ≤ 1 / 3 := by rw [hνr]; nlinarith
  have hν1 : ν < 1 := by linarith
  set Xr : Matrix (Fin n) (Fin n) ℝ := Xbar.map (↑) with hXr
  set w := hY.1.isHermitian.eigenvectorBasis j with hwdef
  have hw : ‖w‖ = 1 := hY.1.isHermitian.eigenvectorBasis.orthonormal.1 j
  set zG := A (flat (projector w)) with hzG
  obtain ⟨jb, hjb, hcoh⟩ := lemmaA26_direction Γ ν η h W hη hh hν0 hν1 Q Y hY hW hgap j hmax
    Xr hXbar hnear
  obtain ⟨hq1, s, hs, hqs⟩ := powerAnchor_spec Xbar hn hXbar.1 hXbar.2.1 ν hν0 hν13 jb hjb r hr k hk
  set q := ratVec (powerAnchor Xbar k) with hqdef
  set vb := hXbar.1.isHermitian.eigenvectorBasis jb with hvb
  have hvbn : ‖vb‖ = 1 := hXbar.1.isHermitian.eigenvectorBasis.orthonormal.1 jb
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  set v' := s • vb with hv'
  have hv'n : ‖v'‖ = 1 := by rw [hv', norm_smul, Real.norm_eq_abs, hs1, hvbn, one_mul]
  -- the two sketch distances
  have hd1 : ‖A (flat (projector q - projector v'))‖ < 3 * r / 1000 := by
    have e1 := rip_projector_sub_sq_le A r hRIP q v'
    have e2 := flat_projector_sub_sq_le q v' hq1 hv'n
    have e3 : ‖q - v'‖ ^ 2 < (r / 1000) ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr hqs
    have e4 : ‖A (flat (projector q - projector v'))‖ ^ 2 < (3 * r / 1000) ^ 2 := by
      have hr1 : 0 ≤ 1 + r := by linarith
      calc ‖A (flat (projector q - projector v'))‖ ^ 2
          ≤ (1 + r) * ‖flat (projector q - projector v')‖ ^ 2 := e1
        _ ≤ (1 + r) * (4 * ‖q - v'‖ ^ 2) := mul_le_mul_of_nonneg_left e2 hr1
        _ < (1 + r) * (4 * (r / 1000) ^ 2) := by
          apply mul_lt_mul_of_pos_left _ (by linarith)
          linarith
        _ ≤ (3 * r / 1000) ^ 2 := by nlinarith
    exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp e4
  have hd2 : ‖A (flat (projector v' - projector w))‖ < 4 * r / 1000 := by
    have e1 := projector_difference_sketch_sq A.toLinearMap r hRIP v' w hv'n hw
    simp only [ContinuousLinearMap.coe_coe] at e1
    have hin : ⟪v', w⟫ ^ 2 = ⟪vb, w⟫ ^ 2 := by
      rw [hv', inner_smul_left, conj_trivial, mul_pow, hs2, one_mul]
    rw [hin] at e1
    have e4 : ‖A (flat (projector v' - projector w))‖ ^ 2 < (4 * r / 1000) ^ 2 := by
      calc ‖A (flat (projector v' - projector w))‖ ^ 2
          ≤ 2 * (1 + r) * (1 - ⟪vb, w⟫ ^ 2) := e1
        _ < 2 * (1 + r) * (6 * ν) := by
          apply mul_lt_mul_of_pos_left _ (by linarith)
          linarith
        _ ≤ (4 * r / 1000) ^ 2 := by rw [hνr]; nlinarith
    exact (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp e4
  have hsplit : A (flat (projector q)) - zG =
      A (flat (projector q - projector v')) + A (flat (projector v' - projector w)) := by
    rw [hzG, flat_sub, flat_sub, map_sub, map_sub]
    abel
  have hc : ‖A (flat (projector q)) - zG‖ < r / 50 := by
    rw [hsplit]
    calc _ ≤ ‖A (flat (projector q - projector v'))‖ + ‖A (flat (projector v' - projector w))‖ :=
          norm_add_le _ _
      _ < 3 * r / 1000 + 4 * r / 1000 := add_lt_add hd1 hd2
      _ < r / 50 := by linarith
  obtain ⟨hin1, hin2⟩ := approximating_center_ball_inclusions zG (A (flat (projector q))) r hr hc
  have hcube : Metric.closedBall (A (flat (projector q))) (r / 2) ⊆ publicCube m :=
    hin2.trans (Metric.ball_subset_closedBall.trans
      (good_ball_in_cube A r hr.le hrsmall hRIP w hw))
  refine ⟨hq1, hc, hin1, hin2, hcube, ?_⟩
  have hsub : publicCube m \ Metric.closedBall (A (flat (projector q))) (r / 2) ⊆
      publicCube m \ Metric.closedBall zG (r / 100) :=
    Set.sdiff_subset_sdiff_right (hin1.trans Metric.ball_subset_closedBall)
  refine (measure_mono hsub).trans ((latent_tail_small_ball A Γ η h r W β hη hh hr hrsmall hβ
    hRIP Q Y hY hopt hW hgap j hmax).trans ?_)
  exact ENNReal.ofReal_le_ofReal (tail_arith m n β h htail)

end RationalLocalization

section RationalLocalizationParams

open KS1694Latent KS1694RIP PurePrivacy1694KSScoreSensitivity PurePrivacy1694.KSParams
open PurePrivacy1694KSCertifiedDepth

variable {d γ ε : ℝ} {K L η : ℚ} {RIPConst : ℚ → ℕ → Prop}

/-- Lemma A.26 for a graph in `C̃` with the public parameters: certified lower optima
(Lemma A.24) with positive numerical depth (A.27) and a feasible rational `X̄` scoring at least
`ℓ_V` give all conclusions of `lemmaA26` for the computable anchor `rationalAnchor X̄ r`. -/
theorem lemmaA26_params (P : KSPublicParams d γ ε K L η RIPConst) (n : ℕ)
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (sketchDim P.CT n)))
    (hRIP : RankTwoRIP A.toLinearMap (P.r : ℝ))
    (Q Y : Matrix (Fin n) (Fin n) ℝ) (hY : Y ∈ feasibleSet (P.Γ : ℝ))
    (hopt : ∀ X ∈ feasibleSet (P.Γ : ℝ),
      penalizedScore (η : ℝ) Q X ≤ penalizedScore (η : ℝ) Q Y)
    (W : ℝ)
    (hW : IsGreatest (penalizedScore (η : ℝ) Q '' cappedFeasibleSet (P.Γ : ℝ) (P.ν : ℝ)) W)
    (j : Fin n)
    (hmax : ∀ i, hY.1.isHermitian.eigenvalues i ≤ hY.1.isHermitian.eigenvalues j)
    (lV lW : ℚ)
    (hV : CertifiedLower (penalizedScore (η : ℝ) Q Y) lV (certificateTolerance n P.Δ P.h))
    (hWc : CertifiedLower W lW (certificateTolerance n P.Δ P.h))
    (hdepth : 0 < numericalDepth n P.Δ P.h lV lW)
    (Xbar : Matrix (Fin n) (Fin n) ℚ)
    (hXbar : (Xbar.map (↑) : Matrix (Fin n) (Fin n) ℝ) ∈ feasibleSet (P.Γ : ℝ))
    (hXscore : (lV : ℝ) ≤ penalizedScore (η : ℝ) Q (Xbar.map (↑) : Matrix (Fin n) (Fin n) ℝ)) :
    ‖ratVec (rationalAnchor Xbar P.r)‖ ≤ 1 ∧
      ‖A (flat (projector (ratVec (rationalAnchor Xbar P.r)))) -
          A (flat (projector (hY.1.isHermitian.eigenvectorBasis j)))‖ < (P.r : ℝ) / 50 ∧
      Metric.closedBall (A (flat (projector (hY.1.isHermitian.eigenvectorBasis j))))
          ((P.r : ℝ) / 100) ⊆
        Metric.ball (A (flat (projector (ratVec (rationalAnchor Xbar P.r))))) ((P.r : ℝ) / 2) ∧
      Metric.closedBall (A (flat (projector (ratVec (rationalAnchor Xbar P.r))))) ((P.r : ℝ) / 2)
        ⊆ Metric.ball (A (flat (projector (hY.1.isHermitian.eigenvectorBasis j)))) (P.r : ℝ) ∧
      Metric.closedBall (A (flat (projector (ratVec (rationalAnchor Xbar P.r))))) ((P.r : ℝ) / 2)
        ⊆ publicCube (sketchDim P.CT n) ∧
      (latentLaw A (P.Γ : ℝ) (η : ℝ) (P.a : ℝ) (P.w : ℝ) Q (P.β : ℝ) : Measure _)
        (publicCube (sketchDim P.CT n) \
          Metric.closedBall (A (flat (projector (ratVec (rationalAnchor Xbar P.r)))))
            ((P.r : ℝ) / 2))
        ≤ ENNReal.ofReal (Real.exp (-9 * n)) := by
  obtain ⟨ha, hw, hν⟩ := publicParams_latent_constants P
  rw [hν] at hW
  rw [ha, hw]
  have hr0 : (0 : ℝ) < P.r := by exact_mod_cast P.r_pos
  have hrs : (P.r : ℝ) ≤ 1 / 2000 := by
    have h1 := (Rat.cast_le (K := ℝ)).mpr P.r_le
    push_cast at h1
    linarith
  have hh0 : (0 : ℝ) < P.h := by exact_mod_cast P.h_pos
  have hβ0 : (0 : ℝ) ≤ P.β := by exact_mod_cast P.β_pos.le
  have hη0 : (0 : ℝ) ≤ η := by exact_mod_cast P.η_pos.le
  have hgap : (P.h : ℝ) < penalizedScore (η : ℝ) Q Y - W :=
    numericalDepth_certifies n P.Δ P.h lV lW _ W hV hWc hdepth
  have htol : (certificateTolerance n P.Δ P.h : ℝ) ≤ (P.h : ℝ) / 4 := by
    have : certificateTolerance n P.Δ P.h ≤ P.h / 4 := min_le_right _ _
    exact_mod_cast this
  have hnear : penalizedScore (η : ℝ) Q Y - (P.h : ℝ) / 4 ≤
      penalizedScore (η : ℝ) Q (Xbar.map (↑) : Matrix (Fin n) (Fin n) ℝ) := by
    have := hV.1
    linarith
  have hk : (1 / 2 : ℝ) ^ anchorExponent P.r n * (32000 * n) ≤ P.r := by
    have h1 := (Rat.cast_le (K := ℝ)).mpr (anchorExponent_spec P.r P.r_pos n)
    push_cast at h1
    exact h1
  exact lemmaA26 A P.Γ η P.h P.r W P.β hη0 hh0 hr0 hrs hβ0 hRIP Q Y hY hopt hW hgap j hmax
    Xbar hXbar hnear (anchorExponent P.r n) hk (P.latent_tail n)

end RationalLocalizationParams

end

end PurePrivacy1694.KSLocal
