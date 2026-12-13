import Solutions.SBMPartialHatScore
import Solutions.KSLocalization
import Solutions.KSGlue

set_option autoImplicit false

/-! Score utility of the finite box sampler from its pointwise exponential envelope. -/

open MeasureTheory Set Filter SBM1694FiniteWalk PurePrivacy1694.KS.Powered
open scoped BigOperators ENNReal

namespace PurePrivacy1694.SBMPartial.Grid

noncomputable section

private theorem isCompact_closedMeshBox (k M : ℕ) : IsCompact (closedMeshBox k M) := by
  have heq : closedMeshBox k M =
      WithLp.toLp 2 '' Icc (fun _ : Fin k => (0 : ℝ)) (fun _ : Fin k => (M : ℝ)) := by
    ext x
    constructor
    · intro hx
      exact ⟨WithLp.ofLp x, ⟨fun i => (hx i).1, fun i => (hx i).2⟩, WithLp.toLp_ofLp 2 x⟩
    · rintro ⟨x, hx, rfl⟩ i
      exact ⟨hx.1 i, hx.2 i⟩
  rw [heq]
  exact isCompact_Icc.image (by fun_prop)

private theorem closedMeshBox_convex (k M : ℕ) : Convex ℝ (closedMeshBox k M) := by
  have heq : closedMeshBox k M = ⋂ i : Fin k, (EuclideanSpace.projₗ i) ⁻¹' Icc (0 : ℝ) M := by
    ext x
    simp [closedMeshBox]
  rw [heq]
  exact convex_iInter (fun i => (convex_Icc (0 : ℝ) (M : ℝ)).linear_preimage
    (EuclideanSpace.projₗ i))

private theorem closedMeshBox_ae_eq_meshBox (k M : ℕ) :
    closedMeshBox k M =ᵐ[volume] meshBox k M := by
  have hn (i : Fin k) (t : ℝ) : ∀ᵐ x : MeshSpace k ∂volume, x i ≠ t := by
    have hm : MeasurableSet {x : MeshSpace k | x i = t} :=
      measurableSet_eq_fun (EuclideanSpace.proj i).continuous.measurable measurable_const
    have hz : volume {x : MeshSpace k | x i = t} = 0 := by
      rw [← (PiLp.volume_preserving_toLp (Fin k)).measure_preimage hm.nullMeasurableSet]
      exact Measure.pi_hyperplane (fun _ : Fin k => (volume : Measure ℝ)) i t
    exact compl_mem_ae_iff.mpr hz
  filter_upwards [ae_all_iff.mpr fun i => (hn i 0).and (hn i M)] with x hx
  exact propext ⟨fun h i => ⟨lt_of_le_of_ne (h i).1 (hx i).1.symm,
      lt_of_le_of_ne (h i).2 (hx i).2⟩, fun h => meshBox_subset_closed k M h⟩

private theorem active_score_diff {k M : ℕ} {L : NNReal} {lam : ℝ} (hlam : 0 < lam)
    {F : MeshSpace k → ℝ} (hF : LipschitzOnWith L F (closedMeshBox k M))
    (hsmall : lam * (L : ℝ) * Real.sqrt (k : ℝ) ≤ 1 / 20)
    {x : MeshSpace k} (hx : x ∈ meshBox k M) {v : Vertex k M} (hv : 0 < meshHat v x) :
    |F (meshPoint v) - F x| ≤ (1 / 20) / lam := by
  have hl := hF.dist_le_mul _ (meshPoint_mem_closedBox v) _ (meshBox_subset_closed k M hx)
  rw [Real.dist_eq] at hl
  have hd : dist (meshPoint v) x ≤ Real.sqrt (k : ℝ) := by
    rw [dist_comm]
    exact dist_active_meshPoint_le hv
  apply (le_div_iff₀ hlam).2
  calc
    _ ≤ (L : ℝ) * Real.sqrt (k : ℝ) * lam := mul_le_mul_of_nonneg_right
      (hl.trans (mul_le_mul_of_nonneg_left hd (by positivity))) hlam.le
    _ = lam * (L : ℝ) * Real.sqrt (k : ℝ) := by ring
    _ ≤ _ := hsmall

private theorem exp_weight_bounds {k M : ℕ} {L : NNReal} {lam : ℝ} (hlam : 0 < lam)
    {F : MeshSpace k → ℝ} (hF : LipschitzOnWith L F (closedMeshBox k M))
    (hsmall : lam * (L : ℝ) * Real.sqrt (k : ℝ) ≤ 1 / 20)
    {x : MeshSpace k} (hx : x ∈ meshBox k M) {v : Vertex k M} (hv : 0 < meshHat v x) :
    Real.exp (lam * F (meshPoint v)) ≤ Real.exp (1 / 20) * Real.exp (lam * F x) ∧
      Real.exp (lam * F x) ≤ Real.exp (1 / 20) * Real.exp (lam * F (meshPoint v)) := by
  have ha := abs_le.mp (active_score_diff hlam hF hsmall hx hv)
  have hdiv : ((1 / 20 : ℝ) / lam) * lam = 1 / 20 := div_mul_cancel₀ _ hlam.ne'
  constructor
  · rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right ha.2 hlam.le, hdiv])
  · rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right ha.1 hlam.le, hdiv])

private theorem eventProb_le_of_atom_le {V : Type*} [Fintype V] (p q : PMF V)
    (a : ℝ) (h : ∀ v, mass p v ≤ Real.exp a * mass q v) (E : Set V) :
    KSMain.eventProb p E ≤ Real.exp a * KSMain.eventProb q E := by
  classical
  rw [KSGlue.eventProb_eq_eventMass, KSGlue.eventProb_eq_eventMass]
  unfold SBM.eventMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  by_cases hv : v ∈ E
  · simp only [if_pos hv]
    change mass p v ≤ Real.exp a * mass q v
    exact h v
  · simp [hv]

private def maskedWeight {V : Type*} (w : V → ℝ) (E : Set V) (v : V) : ℝ := by
  classical
  exact if v ∈ E then w v else 0

private theorem reference_event_eq_hatIntegral {k M : ℕ} (hM : 0 < M)
    (lam : ℝ) (F : Vertex k M → ℝ) (E : Set (Vertex k M)) :
    KSMain.eventProb (reference lam F) E =
      (∫ x in meshBox k M, meshInterpolant
        (maskedWeight (fun v => Real.exp (lam * F v)) E) x) /
        normalizer lam F := by
  classical
  rw [KSGlue.eventProb_eq_eventMass, integral_meshInterpolant hM, Finset.sum_div]
  unfold SBM.eventMass
  apply Finset.sum_congr rfl
  intro v _
  change (if v ∈ E then mass (reference lam F) v else 0) = _
  by_cases hv : v ∈ E
  · simp only [maskedWeight, hv, if_true, reference_mass, weight, one_div, inv_pow]
    ring
  · simp [maskedWeight, hv]

private theorem gibbs_event_to_integral {k : ℕ} (C B : Set (MeshSpace k)) (hB : MeasurableSet B)
    (hBC : B ⊆ C) (f : MeshSpace k → ℝ)
    (hI : IntegrableOn (fun x => Real.exp (f x)) C)
    (h0 : densityNormalizer (volume.restrict C)
      (fun z => ENNReal.ofReal (Real.exp (f z))) ≠ 0)
    (htop : densityNormalizer (volume.restrict C)
      (fun z => ENNReal.ofReal (Real.exp (f z))) ≠ ∞) :
    ((gibbsLaw (volume.restrict C) f h0 htop : Measure _) B).toReal =
      (∫ x in B, Real.exp (f x)) / (∫ x in C, Real.exp (f x)) := by
  have hIB := hI.mono_set hBC
  have hnonneg (A : Set (MeshSpace k)) : 0 ≤ ∫ x in A, Real.exp (f x) :=
    integral_nonneg (fun x => (Real.exp_pos _).le)
  rw [gibbsLaw, normalizedDensity_apply _ _ _ _ B hB, Measure.restrict_restrict hB,
    inter_eq_left.mpr hBC]
  unfold densityNormalizer
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ => (Real.exp_pos _).le),
    ← ofReal_integral_eq_lintegral_ofReal hIB (Eventually.of_forall fun _ => (Real.exp_pos _).le),
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (hnonneg C),
    ENNReal.toReal_ofReal (hnonneg B)]
  ring

/-- The exact finite sampler score tail in normalized mesh coordinates. -/
theorem finite_sampler_normalized_score_tail {k M : ℕ} (hM : 0 < M)
    (lam : ℝ) (hlam : 0 < lam) (L : NNReal) (F : MeshSpace k → ℝ)
    (hconcave : ConcaveOn ℝ (closedMeshBox k M) F)
    (hLip : LipschitzOnWith L F (closedMeshBox k M))
    (hsmall : lam * (L : ℝ) * Real.sqrt (k : ℝ) ≤ 1 / 20)
    (a t : ℝ) (ha : a ≤ 1 / 1000) (p : PMF (Vertex k M))
    (henv : ∀ v, mass p v ≤ Real.exp a * mass (reference lam (F ∘ meshPoint)) v) :
    KSMain.eventProb p {v | 2 * ((k : ℝ) * Real.log 2 + t + 1) / lam <
      sSup (F '' closedMeshBox k M) - F (meshPoint v)} ≤ Real.exp (-t) := by
  classical
  let C := closedMeshBox k M
  let Q := meshBox k M
  let c := Real.exp (1 / 20)
  let f := fun x => lam * F x
  let W := fun x => Real.exp (f x)
  let w := fun v : Vertex k M => W (meshPoint v)
  let π := reference lam (F ∘ (meshPoint : Vertex k M → MeshSpace k))
  let Z := normalizer lam (F ∘ (meshPoint : Vertex k M → MeshSpace k))
  let U := ∫ x in C, W x
  let S := meshInterpolant w
  let opt := sSup (F '' C)
  let u := 2 * ((k : ℝ) * Real.log 2 + t + 1) / lam
  let u' := u - (1 / 20) / lam
  let E : Set (Vertex k M) := {v | u < opt - F (meshPoint v)}
  let A : Set (MeshSpace k) := {x | opt - u' ≤ F x}
  let B := C \ A
  let wE := maskedWeight w E
  have hrestrict : volume.restrict C = (volume : Measure (MeshSpace k)).restrict Q :=
    Measure.restrict_congr_set (closedMeshBox_ae_eq_meshBox k M)
  have hQsub : Q ⊆ C := meshBox_subset_closed k M
  have hC : IsCompact C := isCompact_closedMeshBox k M
  have hCpos : 0 < volume C :=
    ((isOpen_meshBox k M).measure_pos volume (meshBox_nonempty hM)).trans_le (measure_mono hQsub)
  have hf : ContinuousOn f C := continuousOn_const.mul hLip.continuousOn
  have hWC : IntegrableOn W C := hf.rexp.integrableOn_compact hC
  have hWQ : IntegrableOn W Q := hWC.mono_set hQsub
  have hBC : B ⊆ C := Set.sdiff_subset
  have hB : MeasurableSet B := by
    have hCA : IsClosed (C ∩ A) := hLip.continuousOn.preimage_isClosed_of_isClosed
      hC.isClosed isClosed_Ici
    have hBA : B = C \ (C ∩ A) := by
      ext x
      simp [B]
    rw [hBA]
    exact hC.measurableSet.diff hCA.measurableSet
  have hWB : IntegrableOn W B := hWC.mono_set hBC
  have hZ : 0 < Z := normalizer_pos _ _
  have hc : 0 ≤ c := (Real.exp_pos _).le
  have h0 := KSLocal.gibbs_normalizer_ne_zero C hC hCpos.ne' f hf
  have htop := KSLocal.gibbs_normalizer_ne_top C hC f hf
  have hU : 0 < U := by
    have hn : ENNReal.ofReal U = densityNormalizer (volume.restrict C)
        (fun z => ENNReal.ofReal (Real.exp (f z))) :=
      ofReal_integral_eq_lintegral_ofReal hWC (Eventually.of_forall fun _ => (Real.exp_pos _).le)
    by_contra h
    exact h0 (hn.symm.trans (ENNReal.ofReal_eq_zero.mpr (le_of_not_gt h)))
  have hnorm : (∫ x in Q, S x) = Z := by
    rw [integral_meshInterpolant hM]
    unfold Z normalizer
    apply Finset.sum_congr rfl
    intro v _
    rw [weight, one_div, inv_pow]
    change _ = w v / _
    rw [div_eq_mul_inv]
    ring
  have hwlow (x : MeshSpace k) (hx : x ∈ Q) : W x ≤ c * S x := by
    calc
      _ = ∑ v : Vertex k M, meshHat v x * W x := by
        rw [← Finset.sum_mul, sum_meshHats hM hx, one_mul]
      _ ≤ ∑ v : Vertex k M, meshHat v x * (c * w v) := by
        apply Finset.sum_le_sum
        intro v _
        by_cases hv : 0 < meshHat v x
        · exact mul_le_mul_of_nonneg_left (exp_weight_bounds hlam hLip hsmall hx hv).2 hv.le
        · have hz := le_antisymm (le_of_not_gt hv) (meshHat_nonneg v x)
          simp [hz]
      _ = _ := by
        unfold S meshInterpolant
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        ring
  have hDenom : U ≤ c * Z := by
    change (∫ x in C, W x) ≤ _
    rw [hrestrict, ← hnorm, ← integral_const_mul]
    apply integral_mono_ae hWQ ((integrableOn_meshInterpolant w).const_mul c)
    filter_upwards [ae_restrict_mem (isOpen_meshBox k M).measurableSet] with x hx
    exact hwlow x hx
  have active_in_bad (x : MeshSpace k) (hx : x ∈ Q) (v : Vertex k M)
      (he : v ∈ E) (hv : 0 < meshHat v x) : x ∈ B := by
    refine ⟨hQsub hx, ?_⟩
    have hd := (abs_le.mp (active_score_diff hlam hLip hsmall hx hv)).1
    change u < opt - F (meshPoint v) at he
    change ¬ opt - u' ≤ F x
    dsimp [u']
    linarith only [he, hd]
  have hPoint (x : MeshSpace k) (hx : x ∈ Q) :
      meshInterpolant wE x ≤ c * B.indicator W x := by
    by_cases hxb : x ∈ B
    · rw [Set.indicator_of_mem hxb]
      unfold meshInterpolant
      calc
        _ ≤ ∑ v : Vertex k M, meshHat v x * (c * W x) := by
          apply Finset.sum_le_sum
          intro v _
          by_cases hv : 0 < meshHat v x
          · apply mul_le_mul_of_nonneg_left _ hv.le
            by_cases he : v ∈ E
            · simpa only [wE, maskedWeight, if_pos he] using (exp_weight_bounds hlam hLip hsmall hx hv).1
            · simp only [wE, maskedWeight, if_neg he]
              exact mul_nonneg hc (Real.exp_pos _).le
          · have hz := le_antisymm (le_of_not_gt hv) (meshHat_nonneg v x)
            simp [hz]
        _ = _ := by rw [← Finset.sum_mul, sum_meshHats hM hx, one_mul]
    · rw [Set.indicator_of_notMem hxb, mul_zero]
      unfold meshInterpolant
      apply Finset.sum_nonpos
      intro v _
      by_cases hv : 0 < meshHat v x
      · have he : v ∉ E := fun he => hxb (active_in_bad x hx v he hv)
        simp [wE, maskedWeight, he]
      · have hz := le_antisymm (le_of_not_gt hv) (meshHat_nonneg v x)
        simp [hz]
  have hNum : (∫ x in Q, meshInterpolant wE x) ≤ c * ∫ x in B, W x := by
    calc
      _ ≤ ∫ x in Q, c * B.indicator W x := by
        apply integral_mono_ae (integrableOn_meshInterpolant wE)
          ((hWQ.indicator hB).const_mul c)
        filter_upwards [ae_restrict_mem (isOpen_meshBox k M).measurableSet] with x hx
        exact hPoint x hx
      _ = _ := by
        rw [← hrestrict, integral_const_mul, integral_indicator hB, Measure.restrict_restrict hB,
          inter_eq_left.mpr hBC]
  have hTail := KSLocal.gibbs_tail_of_concave_real C (closedMeshBox_convex k M) hC hCpos
    F hconcave hLip.continuousOn lam u' hlam.le A (fun _ _ h => h) h0 htop
  have hTail' : (∫ x in B, W x) / U ≤ (2 : ℝ) ^ k * Real.exp (-lam * u' / 2) :=
    (gibbs_event_to_integral C B hB hBC f hWC h0 htop).symm.le.trans hTail
  have hPos : 0 ≤ ∫ x in B, W x := integral_nonneg (fun _ => (Real.exp_pos _).le)
  have hRatio : U / Z ≤ c := (div_le_iff₀ hZ).mpr hDenom
  have hGrid : KSMain.eventProb π E ≤ c ^ 2 * ((2 : ℝ) ^ k * Real.exp (-lam * u' / 2)) := by
    change KSMain.eventProb (reference lam (F ∘ meshPoint)) E ≤ _
    rw [reference_event_eq_hatIntegral hM]
    change (∫ x in Q, meshInterpolant wE x) / Z ≤ _
    calc
      _ ≤ (c * ∫ x in B, W x) / Z := div_le_div_of_nonneg_right hNum hZ.le
      _ = c * ((∫ x in B, W x) / U) * (U / Z) := by field_simp [hU.ne', hZ.ne']
      _ ≤ c * ((∫ x in B, W x) / U) * c :=
        mul_le_mul_of_nonneg_left hRatio (mul_nonneg hc (div_nonneg hPos hU.le))
      _ = c ^ 2 * ((∫ x in B, W x) / U) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hTail' (sq_nonneg _)
  have hE : (2 : ℝ) ^ k * Real.exp (-lam * u' / 2) = Real.exp (-t + 1 / 40 - 1) := by
    have hExp : -lam * u' / 2 = -((k : ℝ) * Real.log 2) + (-t + 1 / 40 - 1) := by
      unfold u' u
      field_simp [hlam.ne']
      ring
    rw [hExp, Real.exp_add, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
  change KSMain.eventProb p E ≤ _
  calc
    _ ≤ Real.exp a * KSMain.eventProb π E := eventProb_le_of_atom_le p π a henv E
    _ ≤ Real.exp a * (c ^ 2 * ((2 : ℝ) ^ k * Real.exp (-lam * u' / 2))) :=
      mul_le_mul_of_nonneg_left hGrid (Real.exp_pos _).le
    _ = Real.exp (a + 1 / 20 + 1 / 20 + (-t + 1 / 40 - 1)) := by
      rw [hE, pow_two]
      simp only [c, Real.exp_add]
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

private theorem physicalMeshPoint_coordinate {k M : ℕ} (R : ℝ) (x : MeshSpace k) (i : Fin k) :
    physicalMeshPoint k M R x i = -R + (2 * R / (M : ℝ)) * x i := rfl

private theorem image_physicalMeshPoint {k M : ℕ} (hM : 0 < M) {R : ℝ} (hR : 0 < R) :
    physicalMeshPoint k M R '' closedMeshBox k M = scoringBox k R := by
  let ℓ := 2 * R / (M : ℝ)
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  have hℓM : ℓ * (M : ℝ) = 2 * R := by
    dsimp [ℓ]
    field_simp
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    rw [physicalMeshPoint_coordinate, abs_le]
    change -R ≤ -R + ℓ * x i ∧ -R + ℓ * x i ≤ R
    exact ⟨by linarith [mul_nonneg hℓ.le (hx i).1],
      by linarith [mul_le_mul_of_nonneg_left (hx i).2 hℓ.le]⟩
  · intro hy
    let x := WithLp.toLp 2 (fun i : Fin k => (y i + R) / ℓ)
    refine ⟨x, ?_, ?_⟩
    · intro i
      change 0 ≤ (y i + R) / ℓ ∧ (y i + R) / ℓ ≤ (M : ℝ)
      have hi := abs_le.mp (hy i)
      exact ⟨div_nonneg (by linarith) hℓ.le,
        (div_le_iff₀ hℓ).2 (by rw [mul_comm, hℓM]; linarith)⟩
    · ext i
      rw [physicalMeshPoint_coordinate]
      change -R + ℓ * ((y i + R) / ℓ) = y i
      rw [mul_div_cancel₀ _ hℓ.ne']
      ring

/-- The score utility conclusion of the finite box sampler. The pointwise
upper exponential envelope is enough for the tail event. -/
theorem finite_sampler_score_tail_of_exp_envelope {k M : ℕ} (hM : 0 < M)
    {R : ℝ} (hR : 0 < R) (lam : ℝ) (hlam : 0 < lam) (L : NNReal) (F : MeshSpace k → ℝ)
    (hconcave : ConcaveOn ℝ (scoringBox k R) F)
    (hLip : LipschitzOnWith L F (scoringBox k R))
    (hsmall : lam * (L : ℝ) * (2 * R / (M : ℝ)) * Real.sqrt (k : ℝ) ≤ 1 / 20)
    (a t : ℝ) (ha : a ≤ 1 / 1000) (p : PMF (Vertex k M))
    (henv : ∀ v, mass p v ≤ Real.exp a * mass (reference lam (F ∘ point R)) v) :
    KSMain.eventProb p {v | 2 * ((k : ℝ) * Real.log 2 + t + 1) / lam <
      sSup (F '' scoringBox k R) - F (point R v)} ≤ Real.exp (-t) := by
  let T := physicalMeshPoint k M R
  let ℓ : NNReal := ⟨2 * R / (M : ℝ), by positivity⟩
  have hImg : T '' closedMeshBox k M = scoringBox k R := image_physicalMeshPoint hM hR
  have hmaps : MapsTo T (closedMeshBox k M) (scoringBox k R) := by
    intro x hx
    rw [← hImg]
    exact ⟨x, hx, rfl⟩
  have hc : ConcaveOn ℝ (closedMeshBox k M) (F ∘ T) :=
    (hconcave.comp_affineMap T).subset hmaps (closedMeshBox_convex k M)
  have hl : LipschitzOnWith (L * ℓ) (F ∘ T) (closedMeshBox k M) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    calc
      _ ≤ (L : ℝ) * dist (T x) (T y) := hLip.dist_le_mul _ (hmaps hx) _ (hmaps hy)
      _ = _ := by
        have hxy : T x - T y = (ℓ : ℝ) • (x - y) := by
          ext i
          simp only [PiLp.sub_apply, PiLp.smul_apply, T, physicalMeshPoint_coordinate, smul_eq_mul]
          change -R + (ℓ : ℝ) * x i - (-R + (ℓ : ℝ) * y i) =
            (ℓ : ℝ) * (x i - y i)
          ring
        rw [dist_eq_norm, dist_eq_norm, hxy, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg ℓ.coe_nonneg, NNReal.coe_mul]
        ring
  have hb : lam * ((L * ℓ : NNReal) : ℝ) * Real.sqrt (k : ℝ) ≤ 1 / 20 := by
    change lam * ((L : ℝ) * (2 * R / (M : ℝ))) * Real.sqrt (k : ℝ) ≤ _
    rw [← mul_assoc lam]
    exact hsmall
  have hv (v : Vertex k M) : T (meshPoint v) = point R v := by
    ext i
    rw [show T (meshPoint v) i = -R + (2 * R / (M : ℝ)) * (meshPoint v) i from
      physicalMeshPoint_coordinate R (meshPoint v) i]
    change -R + (2 * R / (M : ℝ)) * (v i).val = -R + (v i).val * (2 * R / (M : ℝ))
    ring
  have hFv : (F ∘ T) ∘ (meshPoint : Vertex k M → MeshSpace k) = F ∘ point R := by
    funext v
    simp only [Function.comp_apply, hv]
  have hOpt : (F ∘ T) '' closedMeshBox k M = F '' scoringBox k R := by
    calc
      _ = F '' (T '' closedMeshBox k M) := (Set.image_image F T (closedMeshBox k M)).symm
      _ = _ := by rw [hImg]
  have h := finite_sampler_normalized_score_tail hM lam hlam (L * ℓ) (F ∘ T) hc hl hb a t ha p
  rw [hFv] at h
  have ht := h henv
  rw [hOpt] at ht
  simpa only [Function.comp_apply, hv] using ht

end

end PurePrivacy1694.SBMPartial.Grid
