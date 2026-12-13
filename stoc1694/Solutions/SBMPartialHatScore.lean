import Solutions.SBMPartialHatGap

set_option autoImplicit false

/-! Instantiate the interpolation estimates for a Lipschitz concave score. -/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal

namespace PurePrivacy1694.SBMPartial.Grid

noncomputable section

/-- The closed normalized mesh box contains the points where the score is evaluated. -/
def closedMeshBox (k M : ℕ) : Set (MeshSpace k) := {x | ∀ i, x i ∈ Icc (0 : ℝ) M}

theorem meshBox_subset_closed (k M : ℕ) : meshBox k M ⊆ closedMeshBox k M :=
  fun _ hx i => ⟨(hx i).1.le, (hx i).2.le⟩

theorem meshPoint_mem_closedBox {k M : ℕ} (v : Vertex k M) :
    meshPoint v ∈ closedMeshBox k M := by
  intro i
  change 0 ≤ ((v i).val : ℝ) ∧ ((v i).val : ℝ) ≤ M
  exact ⟨by positivity, by exact_mod_cast (show (v i).val ≤ M by omega)⟩

private theorem score_weight_compare {k M : ℕ} {L : NNReal} {lam : ℝ}
    {F : MeshSpace k → ℝ} (hF : LipschitzOnWith L F (closedMeshBox k M))
    (hlam : 0 ≤ lam) (hsmall : lam * (L : ℝ) * Real.sqrt (k : ℝ) ≤ 1 / 20)
    {x y : MeshSpace k} (hx : x ∈ closedMeshBox k M) (hy : y ∈ closedMeshBox k M)
    (hd : dist x y ≤ Real.sqrt (k : ℝ)) :
    Real.exp (lam * F x) ≤ Real.exp (1 / 20) * Real.exp (lam * F y) := by
  have hFx : F x - F y ≤ (L : ℝ) * dist x y := by
    exact (le_abs_self _).trans (by simpa only [Real.dist_eq] using hF.dist_le_mul x hx y hy)
  have hb := mul_le_mul_of_nonneg_left (hFx.trans (mul_le_mul_of_nonneg_left hd (by positivity))) hlam
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have heq : lam * ((L : ℝ) * Real.sqrt (k : ℝ)) = lam * (L : ℝ) * Real.sqrt (k : ℝ) := by ring
  rw [heq] at hb
  linarith

private theorem integrableOn_exp_score {k M : ℕ} {L : NNReal} {lam : ℝ}
    {F : MeshSpace k → ℝ} (hF : LipschitzOnWith L F (closedMeshBox k M)) (hlam : 0 ≤ lam) :
    IntegrableOn (fun x => Real.exp (lam * F x)) (meshBox k M) := by
  have hz : (0 : MeshSpace k) ∈ closedMeshBox k M := by
    intro i
    simp [PiLp.zero_apply]
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : MeshSpace k)).1
    (isBounded_meshBox k M)
  let f (x : MeshSpace k) := Real.exp (lam * F x)
  have hcont : ContinuousOn f (meshBox k M) :=
    (continuousOn_const.mul (hF.continuousOn.mono (meshBox_subset_closed k M))).rexp
  apply IntegrableOn.of_bound ((isBounded_meshBox k M).measure_lt_top (μ := volume))
    (hcont.aemeasurable (isOpen_meshBox k M).measurableSet).aestronglyMeasurable
    (Real.exp (lam * (F 0 + (L : ℝ) * r)))
  filter_upwards [ae_restrict_mem (isOpen_meshBox k M).measurableSet] with x hx
  have hdist : dist x 0 ≤ r := hr hx
  have hL := hF.dist_le_mul x (meshBox_subset_closed k M hx) 0 hz
  rw [Real.dist_eq] at hL
  have hb := (le_abs_self (F x - F 0)).trans (hL.trans (mul_le_mul_of_nonneg_left hdist
    (by positivity : 0 ≤ (L : ℝ))))
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hlam)

private theorem integral_exp_score_pos {k M : ℕ} (hM : 0 < M) {L : NNReal}
    {lam : ℝ} {F : MeshSpace k → ℝ} (hF : LipschitzOnWith L F (closedMeshBox k M)) (hlam : 0 ≤ lam) :
    0 < ∫ x in meshBox k M, Real.exp (lam * F x) := by
  have hz : (0 : MeshSpace k) ∈ closedMeshBox k M := by
    intro i
    simp [PiLp.zero_apply]
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : MeshSpace k)).1
    (isBounded_meshBox k M)
  let c := Real.exp (lam * (F 0 - (L : ℝ) * r))
  have hfin := (isBounded_meshBox k M).measure_lt_top (μ := volume)
  have hvol : 0 < (volume : Measure (MeshSpace k)) (meshBox k M) :=
    (isOpen_meshBox k M).measure_pos volume (meshBox_nonempty hM)
  have hcreal : 0 < (volume : Measure (MeshSpace k)).real (meshBox k M) :=
    ENNReal.toReal_pos hvol.ne' hfin.ne
  have hi : IntegrableOn (fun _ : MeshSpace k => c) (meshBox k M) :=
    integrableOn_const (hs := hfin.ne)
  calc
    _ < (∫ _x in meshBox k M, c) := by
      rw [setIntegral_const, smul_eq_mul]
      exact mul_pos hcreal (Real.exp_pos _)
    _ ≤ _ := by
      apply integral_mono_ae hi (integrableOn_exp_score hF hlam)
      filter_upwards [ae_restrict_mem (isOpen_meshBox k M).measurableSet] with x hx
      have hdist : dist x 0 ≤ r := hr hx
      have hL := hF.dist_le_mul x (meshBox_subset_closed k M hx) 0 hz
      rw [Real.dist_eq, abs_sub_comm] at hL
      have hb := (le_abs_self (F 0 - F x)).trans (hL.trans (mul_le_mul_of_nonneg_left hdist
        (by positivity : 0 ≤ (L : ℝ))))
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hlam)

private theorem exp_concave_score_logconcave {k M : ℕ} {lam : ℝ} {F : MeshSpace k → ℝ}
    (hF : ConcaveOn ℝ (closedMeshBox k M) F) (hlam : 0 ≤ lam)
    {x y : MeshSpace k} (hx : x ∈ meshBox k M) (hy : y ∈ meshBox k M)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    Real.exp (lam * F x) ^ a * Real.exp (lam * F y) ^ (1 - a) ≤
      Real.exp (lam * F (a • x + (1 - a) • y)) := by
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := hF.2 (meshBox_subset_closed k M hx) (meshBox_subset_closed k M hy) ha
    (sub_nonneg.mpr ha1) (by ring : a + (1 - a) = 1)
  have hm := mul_le_mul_of_nonneg_left h hlam
  simp only [smul_eq_mul] at hm
  calc
    _ = lam * (a * F x + (1 - a) * F y) := by ring
    _ ≤ _ := hm

/-- The grid interpolation bound specialized to a normalized concave Lipschitz score. -/
theorem normSq_reference_le_forwardEdges_of_score {k M : ℕ} (hk : 0 < k) (hM : 0 < M)
    (hP : SBMPartial.Cited.WeightedPoincare) (lam : ℝ) (hlam : 0 ≤ lam) (L : NNReal)
    (F : MeshSpace k → ℝ) (hF : ConcaveOn ℝ (closedMeshBox k M) F)
    (hLip : LipschitzOnWith L F (closedMeshBox k M))
    (hsmall : lam * (L : ℝ) * Real.sqrt (k : ℝ) ≤ 1 / 20) (g : Vertex k M → ℝ)
    (hg : Mixing.mean (reference lam (F ∘ meshPoint)) g = 0) :
    Mixing.normSq (reference lam (F ∘ meshPoint)) g ≤
      4 * (k : ℝ) * (M : ℝ) ^ 2 * forwardEdgeEnergy (reference lam (F ∘ meshPoint)) g := by
  apply normSq_reference_le_forwardEdges hk hM hP lam (F ∘ meshPoint) g
    (fun x => Real.exp (lam * F x)) (integrableOn_exp_score hLip hlam)
    (integral_exp_score_pos hM hLip hlam) (fun x _ => (Real.exp_pos _).le)
    (fun _ hx _ hy _ ha ha1 => exp_concave_score_logconcave hF hlam hx hy ha ha1) _ _ hg
  · intro x _ v u hv hu
    exact score_weight_compare hLip hlam hsmall (meshPoint_mem_closedBox v) (meshPoint_mem_closedBox u)
      (dist_active_meshPoint_pair hv hu)
  · intro x hx v hv
    have hx' := meshBox_subset_closed k M hx
    have hv' := meshPoint_mem_closedBox v
    have hd := dist_active_meshPoint_le hv
    refine ⟨score_weight_compare hLip hlam hsmall hv' hx' ?_,
      score_weight_compare hLip hlam hsmall hx' hv' hd⟩
    rwa [dist_comm]

/-- The physical scoring box in the original coordinates. -/
def scoringBox (k : ℕ) (R : ℝ) : Set (MeshSpace k) := {x | ∀ i, |x i| ≤ R}

private theorem convex_closedMeshBox (k M : ℕ) : Convex ℝ (closedMeshBox k M) := by
  have h : closedMeshBox k M = ⋂ i : Fin k, (EuclideanSpace.projₗ i) ⁻¹' Icc (0 : ℝ) M := by
    ext x
    simp [closedMeshBox]
  rw [h]
  exact convex_iInter (fun i => (convex_Icc (0 : ℝ) (M : ℝ)).linear_preimage
    (EuclideanSpace.projₗ i))

/-- The affine rescaling of the normalized mesh to the box of radius `R`. -/
def physicalMeshPoint (k M : ℕ) (R : ℝ) : MeshSpace k →ᵃ[ℝ] MeshSpace k :=
  AffineMap.const ℝ (MeshSpace k) (WithLp.toLp 2 fun _ : Fin k => -R) +
    (((2 * R / (M : ℝ)) • LinearMap.id : MeshSpace k →ₗ[ℝ] MeshSpace k).toAffineMap)

private theorem physicalMeshPoint_apply (k M : ℕ) (R : ℝ) (x : MeshSpace k) :
    physicalMeshPoint k M R x =
      WithLp.toLp 2 (fun _ : Fin k => -R) + (2 * R / (M : ℝ)) • x := rfl

private theorem physicalMeshPoint_on_vertex {k M : ℕ} (R : ℝ) (v : Vertex k M) :
    physicalMeshPoint k M R (meshPoint v) = point R v := by
  rw [physicalMeshPoint_apply]
  ext i
  change -R + (2 * R / (M : ℝ)) * (v i).val = -R + (v i).val * (2 * R / (M : ℝ))
  ring

private theorem physicalMeshPoint_mapsTo {k M : ℕ} (hM : 0 < M) {R : ℝ} (hR : 0 < R) :
    Set.MapsTo (physicalMeshPoint k M R) (closedMeshBox k M) (scoringBox k R) := by
  intro x hx i
  rw [physicalMeshPoint_apply]
  change |-R + (2 * R / (M : ℝ)) * x i| ≤ R
  have hm : 2 * R / (M : ℝ) * (M : ℝ) = 2 * R := by field_simp
  have hℓ : 0 ≤ 2 * R / (M : ℝ) := by positivity
  rw [abs_le]
  exact ⟨by linarith [mul_nonneg hℓ (hx i).1],
    by linarith [mul_le_mul_of_nonneg_left (hx i).2 hℓ]⟩

private theorem physicalMeshPoint_dist {k M : ℕ} (hM : 0 < M) {R : ℝ} (hR : 0 < R)
    (x y : MeshSpace k) :
    dist (physicalMeshPoint k M R x) (physicalMeshPoint k M R y) =
      (2 * R / (M : ℝ)) * dist x y := by
  rw [physicalMeshPoint_apply, physicalMeshPoint_apply, dist_eq_norm, dist_eq_norm]
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]

/-- The interpolation bound for the physical mesh used by the box sampler. -/
theorem normSq_reference_le_forwardEdges_of_boxScore {k M : ℕ} (hk : 0 < k) (hM : 0 < M)
    (hP : SBMPartial.Cited.WeightedPoincare) {R : ℝ} (hR : 0 < R)
    (lam : ℝ) (hlam : 0 ≤ lam) (L : NNReal)
    (F : MeshSpace k → ℝ) (hF : ConcaveOn ℝ (scoringBox k R) F)
    (hLip : LipschitzOnWith L F (scoringBox k R))
    (hsmall : lam * (L : ℝ) * (2 * R / (M : ℝ)) * Real.sqrt (k : ℝ) ≤ 1 / 20)
    (g : Vertex k M → ℝ) (hg : Mixing.mean (reference lam (F ∘ point R)) g = 0) :
    Mixing.normSq (reference lam (F ∘ point R)) g ≤
      4 * (k : ℝ) * (M : ℝ) ^ 2 * forwardEdgeEnergy (reference lam (F ∘ point R)) g := by
  let A := physicalMeshPoint k M R
  let ℓ : NNReal := ⟨2 * R / (M : ℝ), by positivity⟩
  have hmaps := physicalMeshPoint_mapsTo (k := k) hM hR
  have hC : ConcaveOn ℝ (closedMeshBox k M) (F ∘ A) :=
    (hF.comp_affineMap A).subset hmaps (convex_closedMeshBox k M)
  have hL : LipschitzOnWith (L * ℓ) (F ∘ A) (closedMeshBox k M) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    calc
      _ ≤ (L : ℝ) * dist (A x) (A y) := hLip.dist_le_mul _ (hmaps hx) _ (hmaps hy)
      _ = _ := by
        rw [physicalMeshPoint_dist hM hR]
        change (L : ℝ) * ((ℓ : ℝ) * dist x y) = ((L * ℓ : NNReal) : ℝ) * dist x y
        push_cast
        ring
  have hsmall' : lam * ((L * ℓ : NNReal) : ℝ) * Real.sqrt (k : ℝ) ≤ 1 / 20 := by
    change lam * ((L : ℝ) * (2 * R / (M : ℝ))) * Real.sqrt (k : ℝ) ≤ _
    rw [← mul_assoc lam]
    exact hsmall
  have hEq : (F ∘ A) ∘ (meshPoint : Vertex k M → MeshSpace k) = F ∘ point R := by
    funext v
    simp only [Function.comp_apply, A, physicalMeshPoint_on_vertex]
  have h := normSq_reference_le_forwardEdges_of_score hk hM hP lam hlam (L * ℓ) (F ∘ A)
    hC hL hsmall' g
  rw [hEq] at h
  exact h hg

private theorem dist_meshPoint_adjacent {k M : ℕ} {v w : Vertex k M} (h : Adjacent v w) :
    dist (meshPoint v) (meshPoint w) = 1 := by
  obtain ⟨i, hstep, hrest⟩ := h
  rw [PiLp.dist_eq_of_L2, Finset.sum_eq_single i]
  · change Real.sqrt (dist ((v i).val : ℝ) ((w i).val : ℝ) ^ 2) = 1
    have hd : dist ((v i).val : ℝ) ((w i).val : ℝ) = 1 := by
      rw [Real.dist_eq]
      rcases hstep with hstep | hstep
      · have hcast : ((v i).val : ℝ) + 1 = ((w i).val : ℝ) := by exact_mod_cast hstep
        rw [← hcast]
        simp
      · have hcast : ((w i).val : ℝ) + 1 = ((v i).val : ℝ) := by exact_mod_cast hstep
        rw [← hcast]
        simp
    rw [hd]
    norm_num
  · intro j _ hj
    change dist ((v j).val : ℝ) ((w j).val : ℝ) ^ 2 = 0
    rw [hrest j hj, dist_self, zero_pow (by norm_num)]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- The exact grid gap of the Metropolis walk for the physical box of a
Lipschitz concave score. -/
theorem gridGap_of_boxScore {k M : ℕ} (hk : 0 < k) (hM : 0 < M)
    (hP : SBMPartial.Cited.WeightedPoincare) {R : ℝ} (hR : 0 < R)
    (lam : ℝ) (hlam : 0 ≤ lam) (L : NNReal)
    (F : MeshSpace k → ℝ) (hF : ConcaveOn ℝ (scoringBox k R) F)
    (hLip : LipschitzOnWith L F (scoringBox k R))
    (hsmall : lam * (L : ℝ) * (2 * R / (M : ℝ)) * Real.sqrt (k : ℝ) ≤ 1 / 20) :
    Mixing.HasGap (walk (M := M) hk lam (F ∘ point R)) (reference lam (F ∘ point R))
      (1 / (64 * (k : ℝ) ^ 2 * (M : ℝ) ^ 2)) := by
  refine gap_of_interpolation hk hM lam (F ∘ point R) ?_ ?_
  · intro v w h
    have hrv : point R v ∈ scoringBox k R := by
      rw [← physicalMeshPoint_on_vertex]
      exact physicalMeshPoint_mapsTo hM hR (meshPoint_mem_closedBox v)
    have hrw : point R w ∈ scoringBox k R := by
      rw [← physicalMeshPoint_on_vertex]
      exact physicalMeshPoint_mapsTo hM hR (meshPoint_mem_closedBox w)
    have hd : dist (point R v) (point R w) = 2 * R / (M : ℝ) := by
      rw [← physicalMeshPoint_on_vertex, ← physicalMeshPoint_on_vertex,
        physicalMeshPoint_dist hM hR, dist_meshPoint_adjacent h, mul_one]
    have hb := hLip.dist_le_mul _ hrv _ hrw
    rw [Real.dist_eq, hd] at hb
    have hc := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb) hlam
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hs : 1 ≤ Real.sqrt (k : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hk'
    have hnorm : lam * (L : ℝ) * (2 * R / (M : ℝ)) ≤ 1 / 20 :=
      (le_mul_of_one_le_right (by positivity) hs).trans hsmall
    change lam * F (point R v) ≤ lam * F (point R w) + 1 / 20
    rw [← mul_assoc lam] at hc
    linarith only [hc, hnorm]
  · intro g hg
    rw [edgeEnergy_eq_forward]
    exact normSq_reference_le_forwardEdges_of_boxScore hk hM hP hR lam hlam L F hF hLip hsmall g hg

/-- The size choice in the grid schedule implies the within-cell density bound. -/
theorem mesh_b0_le {k M : ℕ} (hk : 0 < k) (hM : 0 < M) {R lam : ℝ}
    (hR : 0 ≤ R) (hlam : 0 ≤ lam) (L : NNReal)
    (hsize : 40 * lam * (L : ℝ) * R * (k : ℝ) ≤ (M : ℝ)) :
    lam * (L : ℝ) * (2 * R / (M : ℝ)) * Real.sqrt (k : ℝ) ≤ 1 / 20 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hs : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
    apply (Real.sqrt_le_left (by positivity)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hk') (show (0 : ℝ) ≤ k by positivity)]
  have hbound := mul_le_mul_of_nonneg_left hs
    (show (0 : ℝ) ≤ 40 * lam * (L : ℝ) * R by positivity)
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have h := (div_le_iff₀ hM').2 (show
    40 * lam * (L : ℝ) * R * Real.sqrt (k : ℝ) ≤ (1 : ℝ) * (M : ℝ) by
      simpa only [one_mul] using hbound.trans hsize)
  calc
    _ = (40 * lam * (L : ℝ) * R * Real.sqrt (k : ℝ) / (M : ℝ)) / 20 := by ring
    _ ≤ _ := by linarith

end

end PurePrivacy1694.SBMPartial.Grid
