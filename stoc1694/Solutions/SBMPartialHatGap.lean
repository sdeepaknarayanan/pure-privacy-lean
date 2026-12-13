import Solutions.SBMPartialHatEnergy
import Solutions.SBMPartialHatPoincare
import Solutions.SBMPartialGridEnergy

set_option autoImplicit false

/-! The joint law of a point in the box and its mesh vertex, and the variance transfer. -/

open MeasureTheory Set Filter SBM1694FiniteWalk
open scoped BigOperators

namespace PurePrivacy1694.SBMPartial.Grid

noncomputable section

private theorem integrableOn_meshHat {k M : ℕ} (v : Vertex k M) :
    IntegrableOn (meshHat v) (meshBox k M) := by
  have hc := (exists_lipschitzWith_meshHat v).choose_spec.continuous
  refine IntegrableOn.of_bound ((isBounded_meshBox k M).measure_lt_top (μ := volume))
    hc.measurable.aestronglyMeasurable 1 ?_
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (meshHat_nonneg v x)]
    exact meshHat_le_one v x

/-- The exact marginal weight of each vertex in the joint interpolation law. -/
theorem integral_meshInterpolant {k M : ℕ} (hM : 0 < M) (a : Vertex k M → ℝ) :
    (∫ x in meshBox k M, meshInterpolant a x) =
      ∑ v, (1 / 2 : ℝ) ^ boundaryCount v * a v := by
  unfold meshInterpolant
  rw [integral_finsetSum _ (fun v _ => (integrableOn_meshHat v).mul_const (a v))]
  simp_rw [integral_mul_const, integral_meshHat hM]

private theorem forwardEdgeEnergy_nonneg {k M : ℕ} (π : PMF (Vertex k M))
    (g : Vertex k M → ℝ) : 0 ≤ forwardEdgeEnergy π g :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (add_nonneg (mass_nonneg _ _) (mass_nonneg _ _))
    (sq_nonneg _))

private theorem normSq_le_centered_sum {k M : ℕ} (π : PMF (Vertex k M))
    (g : Vertex k M → ℝ) (hg : Mixing.mean π g = 0) (c : ℝ) :
    Mixing.normSq π g ≤ ∑ v, mass π v * (g v - c) ^ 2 := by
  have h (v : Vertex k M) :
      mass π v * (g v - c) ^ 2 =
        mass π v * g v ^ 2 - (mass π v * g v) * (2 * c) + mass π v * c ^ 2 := by ring
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, mass_sum]
  change Mixing.normSq π g ≤ Mixing.normSq π g - Mixing.mean π g * (2 * c) + 1 * c ^ 2
  rw [hg]
  nlinarith [sq_nonneg c]

private theorem vertex_weight_le_interpolant {k M : ℕ} (hM : 0 < M)
    {w : Vertex k M → ℝ} {C : ℝ} {x : MeshSpace k} (hx : x ∈ meshBox k M)
    {v : Vertex k M} (hcomp : ∀ u, 0 < meshHat u x → w v ≤ C * w u) :
    w v ≤ C * meshInterpolant w x := by
  calc
    _ = ∑ u : Vertex k M, meshHat u x * w v := by
      rw [← Finset.sum_mul, sum_meshHats hM hx, one_mul]
    _ ≤ ∑ u : Vertex k M, meshHat u x * (C * w u) := by
      apply Finset.sum_le_sum
      intro u _
      by_cases hu : 0 < meshHat u x
      · exact mul_le_mul_of_nonneg_left (hcomp u hu) hu.le
      · have hz := le_antisymm (le_of_not_gt hu) (meshHat_nonneg u x)
        simp [hz]
    _ = _ := by
      unfold meshInterpolant
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      ring

private theorem pointwise_coupling_le {k M : ℕ} (hM : 0 < M)
    (w g : Vertex k M → ℝ) (hw : ∀ v, 0 ≤ w v) {C : ℝ} {x : MeshSpace k} (hx : x ∈ meshBox k M)
    (hcomp : ∀ v u : Vertex k M, 0 < meshHat v x → 0 < meshHat u x → w v ≤ C * w u)
    (c : ℝ) :
    meshInterpolant (fun v => w v * (g v - c) ^ 2) x ≤
      2 * ((meshInterpolant g x - c) ^ 2 * meshInterpolant w x +
        C * (meshVariance g x * meshInterpolant w x)) := by
  let H := meshInterpolant g x
  let S := meshInterpolant w x
  change _ ≤ 2 * ((H - c) ^ 2 * S + C * (meshVariance g x * S))
  unfold meshInterpolant
  calc
    _ ≤ ∑ v, meshHat v x *
        (w v * (2 * ((H - c) ^ 2 + (g v - H) ^ 2))) := by
      apply Finset.sum_le_sum
      intro v _
      apply mul_le_mul_of_nonneg_left _ (meshHat_nonneg v x)
      apply mul_le_mul_of_nonneg_left _ (hw v)
      nlinarith [sq_nonneg ((H - c) - (g v - H))]
    _ = 2 * ((H - c) ^ 2 * S + ∑ v, meshHat v x * w v * (g v - H) ^ 2) := by
      dsimp [S, meshInterpolant]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply add_le_add le_rfl
      unfold meshVariance
      change _ ≤ C * ((∑ v, meshHat v x * (g v - H) ^ 2) * S)
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro v _
      by_cases hv : 0 < meshHat v x
      · have h := vertex_weight_le_interpolant hM hx (fun u hu => hcomp v u hv hu)
        calc
          _ = (meshHat v x * (g v - H) ^ 2) * w v := by ring
          _ ≤ (meshHat v x * (g v - H) ^ 2) * (C * S) :=
            mul_le_mul_of_nonneg_left h (mul_nonneg hv.le (sq_nonneg _))
          _ = _ := by ring
      · have hz := le_antisymm (le_of_not_gt hv) (meshHat_nonneg v x)
        simp [hz]

private theorem integrableOn_meshVariance_mul {k M : ℕ} (g w : Vertex k M → ℝ) :
    IntegrableOn (fun x => meshVariance g x * meshInterpolant w x) (meshBox k M) := by
  unfold meshVariance
  simp_rw [Finset.sum_mul]
  apply integrable_finsetSum
  intro v _
  have hhat := (exists_lipschitzWith_meshHat v).choose_spec.continuous
  have hdiff : Continuous (fun x : MeshSpace k => (g v - meshInterpolant g x) ^ 2) :=
    (continuous_const.sub (continuous_meshInterpolant g)).pow 2
  apply IntegrableOn.of_bound ((isBounded_meshBox k M).measure_lt_top (μ := volume))
    ((hhat.mul hdiff).mul (continuous_meshInterpolant w)).measurable.aestronglyMeasurable
    ((|g v| + ∑ u, |g u|) ^ 2 * ∑ u, |w u|)
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs]
  change |meshHat v x * (g v - meshInterpolant g x) ^ 2 * meshInterpolant w x| ≤ _
  rw [abs_mul, abs_mul, abs_of_nonneg (meshHat_nonneg v x), abs_of_nonneg (sq_nonneg _)]
  apply mul_le_mul _ (abs_meshInterpolant_le w x) (abs_nonneg _) (by positivity)
  calc
    _ ≤ (g v - meshInterpolant g x) ^ 2 := mul_le_of_le_one_left (sq_nonneg _) (meshHat_le_one _ _)
    _ ≤ _ := by
      rw [← sq_abs (g v - meshInterpolant g x)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (add_le_add le_rfl (abs_meshInterpolant_le g x))) 2

private theorem reference_mass_eq_hat_mass {k M : ℕ} (lam : ℝ) (F : Vertex k M → ℝ)
    (v : Vertex k M) :
    mass (reference lam F) v =
      Real.exp (lam * F v) * (1 / 2 : ℝ) ^ boundaryCount v / normalizer lam F := by
  rw [reference_mass, weight]
  rw [one_div, inv_pow, div_eq_mul_inv (Real.exp (lam * F v))]

/-- The normalized weighted box inequality gives the paper's variance bound
with the same constant, in the forward-edge enumeration. -/
theorem normSq_reference_le_forwardEdges {k M : ℕ} (hk : 0 < k) (hM : 0 < M)
    (hP : SBMPartial.Cited.WeightedPoincare) (lam : ℝ) (F g : Vertex k M → ℝ)
    (W : MeshSpace k → ℝ) (hW : IntegrableOn W (meshBox k M))
    (hWpos : 0 < ∫ x in meshBox k M, W x)
    (hWnonneg : ∀ x ∈ meshBox k M, 0 ≤ W x)
    (hWlog : ∀ x ∈ meshBox k M, ∀ y ∈ meshBox k M, ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      W x ^ a * W y ^ (1 - a) ≤ W (a • x + (1 - a) • y))
    (hcomp : ∀ x ∈ meshBox k M, ∀ v u : Vertex k M,
      0 < meshHat v x → 0 < meshHat u x →
      Real.exp (lam * F v) ≤ Real.exp (1 / 20) * Real.exp (lam * F u))
    (hWcompare : ∀ x ∈ meshBox k M, ∀ v : Vertex k M, 0 < meshHat v x →
      Real.exp (lam * F v) ≤ Real.exp (1 / 20) * W x ∧
      W x ≤ Real.exp (1 / 20) * Real.exp (lam * F v))
    (hg : Mixing.mean (reference lam F) g = 0) :
    Mixing.normSq (reference lam F) g ≤
      4 * (k : ℝ) * (M : ℝ) ^ 2 * forwardEdgeEnergy (reference lam F) g := by
  let C := Real.exp (1 / 20)
  let w := fun v => Real.exp (lam * F v)
  let S := meshInterpolant w
  let π := reference lam F
  let Z := normalizer lam F
  let E := forwardEdgeEnergy π g
  let K : ℝ := (k : ℝ) * (M : ℝ) ^ 2
  have hC : 0 < C := Real.exp_pos _
  have hw (v : Vertex k M) : 0 ≤ w v := (Real.exp_pos _).le
  have hZ : 0 < Z := normalizer_pos lam F
  have hK : 1 ≤ K := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hM' : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
    exact one_le_mul_of_one_le_of_one_le hk' (one_le_pow₀ hM')
  have hupper (x) (hx : x ∈ meshBox k M) : S x ≤ C * W x := by
    calc
      _ ≤ ∑ v : Vertex k M, meshHat v x * (C * W x) := by
        apply Finset.sum_le_sum
        intro v _
        by_cases hv : 0 < meshHat v x
        · exact mul_le_mul_of_nonneg_left (hWcompare x hx v hv).1 hv.le
        · have hz := le_antisymm (le_of_not_gt hv) (meshHat_nonneg v x)
          simp [hz]
      _ = _ := by rw [← Finset.sum_mul, sum_meshHats hM hx, one_mul]
  have hlower (x) (hx : x ∈ meshBox k M) : W x ≤ C * S x := by
    calc
      _ = ∑ v : Vertex k M, meshHat v x * W x := by
        rw [← Finset.sum_mul, sum_meshHats hM hx, one_mul]
      _ ≤ ∑ v : Vertex k M, meshHat v x * (C * w v) := by
        apply Finset.sum_le_sum
        intro v _
        by_cases hv : 0 < meshHat v x
        · exact mul_le_mul_of_nonneg_left (hWcompare x hx v hv).2 hv.le
        · have hz := le_antisymm (le_of_not_gt hv) (meshHat_nonneg v x)
          simp [hz]
      _ = _ := by
        unfold S meshInterpolant
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        ring
  obtain ⟨c, hPoincare⟩ := interpolated_poincare hk hM hP g w W hW hWpos hWnonneg hWlog
    hC.le hupper hlower
  have hEdge :
      (∑ e : ForwardEdge k M,
        (w (lowerVertex e) * (1 / 2 : ℝ) ^ boundaryCount (lowerVertex e) +
          w (upperVertex e) * (1 / 2 : ℝ) ^ boundaryCount (upperVertex e)) *
          (g (upperVertex e) - g (lowerVertex e)) ^ 2) = Z * E := by
    unfold E forwardEdgeEnergy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    simp only [π, reference_mass_eq_hat_mass]
    dsimp only [w, Z]
    rw [← add_div, ← mul_assoc, mul_div_cancel₀ _ (normalizer_pos lam F).ne']
  have hgrad := integral_weighted_gradient_le hM w g hw hC.le hcomp
  have hvar := integral_weighted_variance_le hM w g hw hC.le hcomp
  rw [hEdge] at hgrad hvar
  have hCbound := Real.exp_bound_div_one_sub_of_interval
    (show (0 : ℝ) ≤ 1 / 20 by norm_num) (show (1 / 20 : ℝ) < 1 by norm_num)
  have hC' : C ≤ 20 / 19 := by norm_num [C] at hCbound ⊢; exact hCbound
  have hC2 : C ^ 2 ≤ 4 / 3 := (pow_le_pow_left₀ hC.le hC' 2).trans (by norm_num)
  have hC3 : C ^ 3 ≤ 4 / 3 := (pow_le_pow_left₀ hC.le hC' 3).trans (by norm_num)
  let A (x : MeshSpace k) := (meshInterpolant g x - c) ^ 2 * S x
  let B (x : MeshSpace k) := meshVariance g x * S x
  have hAI : IntegrableOn A (meshBox k M) :=
    integrableOn_centered_square_mul g c (integrableOn_meshInterpolant w)
  have hBI : IntegrableOn B (meshBox k M) := integrableOn_meshVariance_mul g w
  have hcouple : (∫ x in meshBox k M, meshInterpolant (fun v => w v * (g v - c) ^ 2) x) ≤
      2 * ((∫ x in meshBox k M, A x) + C * ∫ x in meshBox k M, B x) := by
    rw [← integral_const_mul, ← integral_add hAI (hBI.const_mul C), ← integral_const_mul]
    apply integral_mono_ae (integrableOn_meshInterpolant _) ((hAI.add (hBI.const_mul C)).const_mul 2)
    filter_upwards [ae_restrict_mem (isOpen_meshBox k M).measurableSet] with x hx
    exact pointwise_coupling_le hM w g hw hx (hcomp x hx) c
  have hmass :
      Z * (∑ v, mass π v * (g v - c) ^ 2) =
        ∫ x in meshBox k M, meshInterpolant (fun v => w v * (g v - c) ^ 2) x := by
    rw [integral_meshInterpolant hM, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    simp only [π, reference_mass_eq_hat_mass]
    dsimp only [Z, w]
    rw [← mul_assoc, mul_div_cancel₀ _ (normalizer_pos lam F).ne']
    ring
  apply le_of_mul_le_mul_left _ hZ
  have hZE : 0 ≤ Z * E := mul_nonneg hZ.le (forwardEdgeEnergy_nonneg π g)
  have hcoeff : 2 * (C ^ 3 * K + C ^ 2 / 6) ≤ 4 * K := by
    have hterm := mul_le_mul_of_nonneg_right hC3 (by linarith : 0 ≤ K)
    linarith only [hC2, hterm, hK]
  calc
    Z * Mixing.normSq π g ≤ Z * (∑ v, mass π v * (g v - c) ^ 2) :=
      mul_le_mul_of_nonneg_left (normSq_le_centered_sum π g hg c) hZ.le
    _ ≤ 2 * ((∫ x in meshBox k M, A x) + C * ∫ x in meshBox k M, B x) :=
      hmass.le.trans hcouple
    _ ≤ 2 * (C ^ 2 * K * (C * (Z * E)) + C * (C * (1 / 6) * (Z * E))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add (hPoincare.trans (mul_le_mul_of_nonneg_left hgrad (by positivity)))
        (mul_le_mul_of_nonneg_left hvar hC.le)
    _ = (2 * (C ^ 3 * K + C ^ 2 / 6)) * (Z * E) := by ring
    _ ≤ 4 * K * (Z * E) := mul_le_mul_of_nonneg_right hcoeff hZE
    _ = _ := by dsimp only [K, E, π, Z]; ring

end

end PurePrivacy1694.SBMPartial.Grid
