import Solutions.SBMPartialHatGradient
import Solutions.SBMPartialHatGeometry
import Solutions.SBMPartialHatVariance

set_option autoImplicit false

/-! Compare the continuous interpolation energy to the sum over forward grid edges. -/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal

namespace PurePrivacy1694.SBMPartial.Grid

noncomputable section

private theorem product_hat_mass {k M : ℕ} (v : Vertex k M) :
    ∏ j, marginalHatMass (v j) = (1 / 2 : ℝ) ^ boundaryCount v := by
  unfold marginalHatMass boundaryCount
  rw [← Finset.prod_filter]
  simp

private theorem marginalHatMass_pos {M : ℕ} (v : Fin (M + 1)) :
    0 < marginalHatMass v := by
  unfold marginalHatMass
  split <;> norm_num

private theorem marginalHatMass_ge_half {M : ℕ} (v : Fin (M + 1)) :
    1 / 2 ≤ marginalHatMass v := by
  unfold marginalHatMass
  split <;> norm_num

private theorem perpendicularMass_pos {k M : ℕ} (e : ForwardEdge k M) :
    0 < perpendicularMass e := by
  unfold perpendicularMass
  apply Finset.prod_pos
  intro j _
  split
  · exact zero_lt_one
  · apply marginalHatMass_pos

private theorem vertex_mass_factor {k M : ℕ} (e : ForwardEdge k M) (b : Bool) :
    (1 / 2 : ℝ) ^ boundaryCount (if b then upperVertex e else lowerVertex e) =
      perpendicularMass e * marginalHatMass (if b then e.2.1.succ else e.2.1.castSucc) := by
  let v := if b then upperVertex e else lowerVertex e
  change (1 / 2 : ℝ) ^ boundaryCount v = _
  classical
  rw [← product_hat_mass v, ← Finset.prod_erase_mul _ _ (Finset.mem_univ e.1)]
  have hdir : v e.1 = if b then e.2.1.succ else e.2.1.castSucc := by
    cases b <;> simp [v, upperVertex, lowerVertex]
  rw [hdir]
  congr 1
  unfold perpendicularMass
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ e.1)]
  simp only [dite_true, mul_one]
  apply Finset.prod_congr rfl
  intro j hj
  have hne := (Finset.mem_erase.mp hj).1
  cases b <;> simp [v, upperVertex, lowerVertex, hne]

private theorem half_perpendicularMass_le_vertex_mass {k M : ℕ} (e : ForwardEdge k M) (b : Bool) :
    perpendicularMass e / 2 ≤
      (1 / 2 : ℝ) ^ boundaryCount (if b then upperVertex e else lowerVertex e) := by
  rw [vertex_mass_factor e b, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (marginalHatMass_ge_half _) (perpendicularMass_pos e).le

private theorem edgeProfile_nonneg {k M : ℕ} (e : ForwardEdge k M) (f : ℝ → ℝ)
    (hf : ∀ t, 0 ≤ f t) (x : MeshSpace k) : 0 ≤ edgeProfile e f x := by
  unfold edgeProfile
  apply Finset.prod_nonneg
  intro j _
  split
  · exact hf _
  · exact hat_nonneg _ _

private theorem edgeProfile_le_one {k M : ℕ} (e : ForwardEdge k M) (f : ℝ → ℝ)
    (hf : ∀ t, 0 ≤ f t) (hF : ∀ t, f t ≤ 1) (x : MeshSpace k) : edgeProfile e f x ≤ 1 := by
  unfold edgeProfile
  refine Finset.prod_le_one (fun j _ => ?_) (fun j _ => ?_)
  · split
    · exact hf _
    · exact hat_nonneg _ _
  · split
    · exact hF _
    · exact hat_le_one _ _

private theorem measurable_edgeProfile {k M : ℕ} (e : ForwardEdge k M) (f : ℝ → ℝ)
    (hf : Measurable f) : Measurable (edgeProfile e f) := by
  unfold edgeProfile
  apply Finset.measurable_prod
  intro j _
  split
  · exact hf.comp (EuclideanSpace.proj j).continuous.measurable
  · exact ((hat_lipschitz _).continuous.measurable).comp (EuclideanSpace.proj j).continuous.measurable

private theorem indicator_nonneg_one {k M : ℕ} (e : ForwardEdge k M) (t : ℝ) :
    0 ≤ (edgeInterval e).indicator (fun _ => (1 : ℝ)) t := by
  by_cases h : t ∈ edgeInterval e <;> simp [h]

private theorem indicator_le_one {k M : ℕ} (e : ForwardEdge k M) (t : ℝ) :
    (edgeInterval e).indicator (fun _ => (1 : ℝ)) t ≤ 1 := by
  by_cases h : t ∈ edgeInterval e <;> simp [h]

private theorem integrableOn_edgeProfile {k M : ℕ} (e : ForwardEdge k M)
    (f : ℝ → ℝ) (hf : Measurable f) (hn : ∀ t, 0 ≤ f t) (hF : ∀ t, f t ≤ 1) :
    IntegrableOn (edgeProfile e f) (meshBox k M) := by
  refine IntegrableOn.of_bound ((isBounded_meshBox k M).measure_lt_top (μ := volume))
    (measurable_edgeProfile e f hf).aestronglyMeasurable 1 ?_
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (edgeProfile_nonneg e f hn x)]
    exact edgeProfile_le_one e f hn hF x

private theorem integrableOn_edgeIndicator {k M : ℕ} (e : ForwardEdge k M) :
    IntegrableOn (edgeProfile e ((edgeInterval e).indicator (fun _ => 1))) (meshBox k M) :=
  integrableOn_edgeProfile e _ (measurable_const.indicator measurableSet_Ioo)
    (indicator_nonneg_one e) (indicator_le_one e)

private theorem hat_endpoints_active {k M : ℕ} (e : ForwardEdge k M) (x : MeshSpace k)
    (hc : 0 < edgeProfile e ((edgeInterval e).indicator (fun _ => 1)) x) :
    0 < meshHat (lowerVertex e) x ∧ 0 < meshHat (upperVertex e) x := by
  have hpos (j : Fin k) : 0 < if h : j = e.1 then
      (edgeInterval e).indicator (fun _ => 1) (x j) else hat (e.2.2 ⟨j, h⟩).val (x j) := by
    by_contra hn
    have hn0 : 0 ≤ if h : j = e.1 then
        (edgeInterval e).indicator (fun _ => 1) (x j) else hat (e.2.2 ⟨j, h⟩).val (x j) := by
      split
      · exact indicator_nonneg_one e _
      · exact hat_nonneg _ _
    have hz := le_antisymm (le_of_not_gt hn) hn0
    unfold edgeProfile at hc
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hz] at hc
    exact lt_irrefl 0 hc
  have hwin : x e.1 ∈ edgeInterval e := by
    have hp := hpos e.1
    simp only [dite_true] at hp
    by_contra hn
    simp [Set.indicator_of_notMem hn] at hp
  have hlo : 0 < hat (e.2.1.castSucc.val) (x e.1) := by
    rw [hat_cell_left e.2.1 ⟨hwin.1.le, hwin.2.le⟩]
    linarith [hwin.2]
  have hhi : 0 < hat (e.2.1.succ.val) (x e.1) := by
    rw [hat_cell_right e.2.1 ⟨hwin.1.le, hwin.2.le⟩]
    linarith [hwin.1]
  constructor
  · unfold meshHat
    apply Finset.prod_pos
    intro j _
    by_cases hji : j = e.1
    · subst j
      simpa [lowerVertex] using hlo
    · simpa [lowerVertex, hji] using hpos j
  · unfold meshHat
    apply Finset.prod_pos
    intro j _
    by_cases hji : j = e.1
    · subst j
      simpa [upperVertex] using hhi
    · simpa [upperVertex, hji] using hpos j

private theorem meshInterpolant_nonneg {k M : ℕ} (w : Vertex k M → ℝ) (hw : ∀ v, 0 ≤ w v)
    (x : MeshSpace k) : 0 ≤ meshInterpolant w x :=
  Finset.sum_nonneg (fun v _ => mul_nonneg (meshHat_nonneg v x) (hw v))

private theorem meshInterpolant_le_active {k M : ℕ} (hM : 0 < M) {w : Vertex k M → ℝ}
    {C : ℝ} {x : MeshSpace k} (hx : x ∈ meshBox k M) {u : Vertex k M}
    (hcomp : ∀ v, 0 < meshHat v x → w v ≤ C * w u) :
    meshInterpolant w x ≤ C * w u := by
  unfold meshInterpolant
  calc
    _ ≤ ∑ v, meshHat v x * (C * w u) := by
      apply Finset.sum_le_sum
      intro v _
      by_cases hv : 0 < meshHat v x
      · exact mul_le_mul_of_nonneg_left (hcomp v hv) hv.le
      · have hz := le_antisymm (le_of_not_gt hv) (meshHat_nonneg v x)
        simp [hz]
    _ = _ := by rw [← Finset.sum_mul, sum_meshHats hM hx, one_mul]

private theorem integral_weighted_edges_le {k M : ℕ} (hM : 0 < M) (w g : Vertex k M → ℝ)
    (hw : ∀ v, 0 ≤ w v) {C : ℝ} (hC : 0 ≤ C)
    (hcomp : ∀ x ∈ meshBox k M, ∀ v u : Vertex k M,
      0 < meshHat v x → 0 < meshHat u x → w v ≤ C * w u)
    (T : MeshSpace k → ℝ) (hT : ∀ x, 0 ≤ T x)
    (p : ForwardEdge k M → MeshSpace k → ℝ)
    (hp : ∀ e, IntegrableOn (p e) (meshBox k M)) (hp0 : ∀ e x, 0 ≤ p e x)
    (hact : ∀ e x, 0 < p e x → 0 < meshHat (lowerVertex e) x ∧ 0 < meshHat (upperVertex e) x)
    (factor : ℝ) (hfactor : 0 ≤ factor)
    (hpint : ∀ e, (∫ x in meshBox k M, p e x) = factor * perpendicularMass e)
    (hpoint : ∀ᵐ x : MeshSpace k ∂volume.restrict (meshBox k M),
      T x ≤ ∑ e : ForwardEdge k M, p e x * (g (upperVertex e) - g (lowerVertex e)) ^ 2) :
    (∫ x in meshBox k M, T x * meshInterpolant w x) ≤
      C * factor * ∑ e : ForwardEdge k M,
        (w (lowerVertex e) * (1 / 2 : ℝ) ^ boundaryCount (lowerVertex e) +
          w (upperVertex e) * (1 / 2 : ℝ) ^ boundaryCount (upperVertex e)) *
          (g (upperVertex e) - g (lowerVertex e)) ^ 2 := by
  let coeff (e : ForwardEdge k M) :=
    C * (w (lowerVertex e) + w (upperVertex e)) / 2 *
      (g (upperVertex e) - g (lowerVertex e)) ^ 2
  let upper (x : MeshSpace k) := ∑ e : ForwardEdge k M, p e x * coeff e
  calc
    _ ≤ ∫ x in meshBox k M, upper x := by
      apply integral_mono_of_nonneg
      · exact Eventually.of_forall fun x => mul_nonneg (hT x) (meshInterpolant_nonneg w hw x)
      · exact integrable_finsetSum _ (fun e _ => (hp e).mul_const (coeff e))
      · filter_upwards [hpoint,
          ae_restrict_mem (isOpen_meshBox k M).measurableSet] with x hx hmem
        refine (mul_le_mul_of_nonneg_right hx (meshInterpolant_nonneg w hw x)).trans ?_
        unfold upper
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro e _
        change p e x * _ * meshInterpolant w x ≤ p e x * coeff e
        by_cases hpos : 0 < p e x
        · obtain ⟨hl, hu⟩ := hact e x hpos
          have hl' := meshInterpolant_le_active hM hmem (fun v hv => hcomp x hmem v _ hv hl)
          have hu' := meshInterpolant_le_active hM hmem (fun v hv => hcomp x hmem v _ hv hu)
          have hmid : meshInterpolant w x ≤ C * (w (lowerVertex e) + w (upperVertex e)) / 2 := by
            linarith only [hl', hu']
          unfold coeff
          calc
            _ ≤ p e x * _ * (C * (w (lowerVertex e) + w (upperVertex e)) / 2) :=
              mul_le_mul_of_nonneg_left hmid (mul_nonneg hpos.le (sq_nonneg _))
            _ = _ := by ring
        · have hz := le_antisymm (le_of_not_gt hpos) (hp0 e x)
          simp [hz]
    _ = ∑ e : ForwardEdge k M, (factor * perpendicularMass e) * coeff e := by
      unfold upper
      rw [integral_finsetSum _ (fun e _ => (hp e).mul_const (coeff e))]
      simp_rw [integral_mul_const, hpint]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro e _
      have hlo := mul_le_mul_of_nonneg_left (half_perpendicularMass_le_vertex_mass e false)
        (hw (lowerVertex e))
      have hhi := mul_le_mul_of_nonneg_left (half_perpendicularMass_le_vertex_mass e true)
        (hw (upperVertex e))
      simp only [Bool.false_eq_true, if_false, if_true] at hlo hhi
      have hmid : perpendicularMass e / 2 * (w (lowerVertex e) + w (upperVertex e)) ≤
          w (lowerVertex e) * (1 / 2 : ℝ) ^ boundaryCount (lowerVertex e) +
          w (upperVertex e) * (1 / 2 : ℝ) ^ boundaryCount (upperVertex e) := by
        rw [mul_add, mul_comm (perpendicularMass e / 2) (w (lowerVertex e)),
          mul_comm (perpendicularMass e / 2) (w (upperVertex e))]
        exact add_le_add hlo hhi
      unfold coeff
      calc
        _ = C * factor * (perpendicularMass e / 2 * (w (lowerVertex e) + w (upperVertex e))) *
            (g (upperVertex e) - g (lowerVertex e)) ^ 2 := by ring
        _ ≤ C * factor *
            (w (lowerVertex e) * (1 / 2 : ℝ) ^ boundaryCount (lowerVertex e) +
              w (upperVertex e) * (1 / 2 : ℝ) ^ boundaryCount (upperVertex e)) *
            (g (upperVertex e) - g (lowerVertex e)) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmid (mul_nonneg hC hfactor)) (sq_nonneg _)
        _ = _ := by ring

/-- Weighted squared gradient bound from the interpolation. The edge sum is
unnormalized, with the exact boundary factors. -/
theorem integral_weighted_gradient_le {k M : ℕ} (hM : 0 < M) (w g : Vertex k M → ℝ)
    (hw : ∀ v, 0 ≤ w v) {C : ℝ} (hC : 0 ≤ C)
    (hcomp : ∀ x ∈ meshBox k M, ∀ v u : Vertex k M,
      0 < meshHat v x → 0 < meshHat u x → w v ≤ C * w u) :
    (∫ x in meshBox k M, ‖gradientWithin (meshInterpolant g) (meshBox k M) x‖ ^ 2 *
      meshInterpolant w x) ≤
      C * ∑ e : ForwardEdge k M,
        (w (lowerVertex e) * (1 / 2 : ℝ) ^ boundaryCount (lowerVertex e) +
          w (upperVertex e) * (1 / 2 : ℝ) ^ boundaryCount (upperVertex e)) *
          (g (upperVertex e) - g (lowerVertex e)) ^ 2 := by
  simpa only [mul_one] using integral_weighted_edges_le hM w g hw hC hcomp
    (fun x => ‖gradientWithin (meshInterpolant g) (meshBox k M) x‖ ^ 2) (fun _ => sq_nonneg _)
    (fun e => edgeProfile e ((edgeInterval e).indicator (fun _ => 1)))
    integrableOn_edgeIndicator (fun e x => edgeProfile_nonneg e _ (indicator_nonneg_one e) x)
    hat_endpoints_active 1 zero_le_one (fun e => by rw [integral_edgeIndicator hM, one_mul])
    (gradientWithin_sq_le_edges hM g)

private theorem varianceFactor_nonneg_le_one {k M : ℕ} (e : ForwardEdge k M) (t : ℝ) :
    (edgeInterval e).indicator (fun y => (y - e.2.1.val) * (1 - (y - e.2.1.val))) t ∈
      Icc (0 : ℝ) 1 := by
  by_cases ht : t ∈ edgeInterval e
  · rw [Set.indicator_of_mem ht]
    have hlo : 0 ≤ t - (e.2.1.val : ℝ) := by linarith [ht.1]
    have hhi : t - (e.2.1.val : ℝ) ≤ 1 := by linarith [ht.2]
    exact ⟨mul_nonneg hlo (sub_nonneg.mpr hhi),
      mul_le_one₀ hhi (sub_nonneg.mpr hhi) (sub_le_self _ hlo)⟩
  · rw [Set.indicator_of_notMem ht]
    exact ⟨le_rfl, zero_le_one⟩

private theorem integrableOn_edgeVariance {k M : ℕ} (e : ForwardEdge k M) :
    IntegrableOn (edgeVarianceProfile e) (meshBox k M) := by
  unfold edgeVarianceProfile
  apply integrableOn_edgeProfile
  · have hf : Measurable (fun y : ℝ => (y - e.2.1.val) * (1 - (y - e.2.1.val))) := by
      fun_prop
    exact hf.indicator measurableSet_Ioo
  · exact fun t => (varianceFactor_nonneg_le_one e t).1
  · exact fun t => (varianceFactor_nonneg_le_one e t).2

private theorem meshHat_active_of_edgeVariance {k M : ℕ} (e : ForwardEdge k M) (x : MeshSpace k)
    (hx : 0 < edgeVarianceProfile e x) :
    0 < meshHat (lowerVertex e) x ∧ 0 < meshHat (upperVertex e) x := by
  apply hat_endpoints_active e x
  refine hx.trans_le ?_
  unfold edgeVarianceProfile
  rw [edgeProfile_eq_perpendicularHat, edgeProfile_eq_perpendicularHat]
  apply mul_le_mul_of_nonneg_right _ (perpendicularHat_nonneg _ _)
  by_cases ht : x e.1 ∈ edgeInterval e
  · simpa only [Set.indicator_of_mem ht] using (varianceFactor_nonneg_le_one e (x e.1)).2
  · simp [Set.indicator_of_notMem ht]

/-- Weighted conditional variance bound from tensorization on the cells.
The factor one sixth is the exact Bernoulli variance moment along each edge. -/
theorem integral_weighted_variance_le {k M : ℕ} (hM : 0 < M) (w g : Vertex k M → ℝ)
    (hw : ∀ v, 0 ≤ w v) {C : ℝ} (hC : 0 ≤ C)
    (hcomp : ∀ x ∈ meshBox k M, ∀ v u : Vertex k M,
      0 < meshHat v x → 0 < meshHat u x → w v ≤ C * w u) :
    (∫ x in meshBox k M, meshVariance g x * meshInterpolant w x) ≤
      C * (1 / 6) * ∑ e : ForwardEdge k M,
        (w (lowerVertex e) * (1 / 2 : ℝ) ^ boundaryCount (lowerVertex e) +
          w (upperVertex e) * (1 / 2 : ℝ) ^ boundaryCount (upperVertex e)) *
          (g (upperVertex e) - g (lowerVertex e)) ^ 2 := by
  apply integral_weighted_edges_le hM w g hw hC hcomp (meshVariance g) (meshVariance_nonneg g)
    edgeVarianceProfile integrableOn_edgeVariance edgeVarianceProfile_nonneg meshHat_active_of_edgeVariance
    (1 / 6) (by norm_num) _ (meshVariance_le_edges hM g)
  intro e
  unfold edgeVarianceProfile
  rw [integral_edgeVariance hM]
  ring

end

end PurePrivacy1694.SBMPartial.Grid
