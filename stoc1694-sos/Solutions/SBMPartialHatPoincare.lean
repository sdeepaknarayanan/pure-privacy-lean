module

public import Solutions.SBMPartialHatGeometry
public import Solutions.SBMPartialCited
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section

set_option autoImplicit false

/-! Transfer the cited weighted Poincaré inequality to the interpolated density. -/

open MeasureTheory Set Filter
open scoped BigOperators

namespace PurePrivacy1694.SBMPartial.Grid

noncomputable section

theorem abs_meshInterpolant_le {k M : ℕ} (g : Vertex k M → ℝ) (x : MeshSpace k) :
    |meshInterpolant g x| ≤ ∑ v, |g v| := by
  unfold meshInterpolant
  calc
    _ ≤ ∑ v, |meshHat v x * g v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro v _
      rw [abs_mul, abs_of_nonneg (meshHat_nonneg v x)]
      exact mul_le_of_le_one_left (abs_nonneg _) (meshHat_le_one v x)

theorem continuous_meshInterpolant {k M : ℕ} (g : Vertex k M → ℝ) :
    Continuous (meshInterpolant g) :=
  (exists_lipschitzWith_meshInterpolant g).choose_spec.continuous

theorem integrableOn_meshInterpolant {k M : ℕ} (g : Vertex k M → ℝ) :
    IntegrableOn (meshInterpolant g) (meshBox k M) := by
  apply IntegrableOn.of_bound ((isBounded_meshBox k M).measure_lt_top (μ := volume))
    (continuous_meshInterpolant g).measurable.aestronglyMeasurable (∑ v, |g v|)
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact abs_meshInterpolant_le g x

theorem integrableOn_centered_square_mul {k M : ℕ} (g : Vertex k M → ℝ) (c : ℝ)
    {W : MeshSpace k → ℝ} (hW : IntegrableOn W (meshBox k M)) :
    IntegrableOn (fun x => (meshInterpolant g x - c) ^ 2 * W x) (meshBox k M) := by
  apply hW.bdd_mul
    (((continuous_meshInterpolant g).sub continuous_const).pow 2).measurable.aestronglyMeasurable
    (c := ((∑ v, |g v|) + |c|) ^ 2)
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change (meshInterpolant g x - c) ^ 2 ≤ _
  have h : |meshInterpolant g x - c| ≤ (∑ v, |g v|) + |c| :=
    (abs_sub (meshInterpolant g x) c).trans (add_le_add (abs_meshInterpolant_le g x) le_rfl)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

theorem integrableOn_grad_square_mul {k M : ℕ} (g : Vertex k M → ℝ)
    {W : MeshSpace k → ℝ} (hW : IntegrableOn W (meshBox k M)) :
    IntegrableOn (fun x => ‖gradientWithin (meshInterpolant g) (meshBox k M) x‖ ^ 2 * W x)
      (meshBox k M) := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_meshInterpolant g
  have hEq : (fun x => ‖gradientWithin (meshInterpolant g) (meshBox k M) x‖ ^ 2) =ᵐ[
      volume.restrict (meshBox k M)] fun x => ‖fderiv ℝ (meshInterpolant g) x‖ ^ 2 := by
    filter_upwards [ae_restrict_mem (isOpen_meshBox k M).measurableSet] with x hx
    rw [gradientWithin, fderivWithin_of_isOpen (isOpen_meshBox k M) hx,
      LinearIsometryEquiv.norm_map]
  have hmeas : AEStronglyMeasurable
      (fun x => ‖fderiv ℝ (meshInterpolant g) x‖ ^ 2) (volume.restrict (meshBox k M)) :=
    ((measurable_fderiv ℝ (meshInterpolant g)).norm.pow_const 2).aestronglyMeasurable
  apply hW.bdd_mul (hmeas.congr hEq.symm) (c := (K : ℝ) ^ 2)
  filter_upwards [hEq] with x hx
  rw [hx, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hK) _

theorem integral_mono_weight {k M : ℕ} {A B T : MeshSpace k → ℝ} {C : ℝ}
    (hT : ∀ x, 0 ≤ T x)
    (hA : IntegrableOn (fun x => T x * A x) (meshBox k M))
    (hB : IntegrableOn (fun x => T x * B x) (meshBox k M))
    (hcomp : ∀ x ∈ meshBox k M, A x ≤ C * B x) :
    (∫ x in meshBox k M, T x * A x) ≤ C * ∫ x in meshBox k M, T x * B x := by
  rw [← integral_const_mul]
  apply integral_mono_ae hA (hB.const_mul C)
  filter_upwards [ae_restrict_mem (isOpen_meshBox k M).measurableSet] with x hx
  calc
    _ ≤ T x * (C * B x) := mul_le_mul_of_nonneg_left (hcomp x hx) (hT x)
    _ = _ := by ring

/-- The centered mean with respect to the continuous weight bounds the
interpolated second moment. The two weight comparisons incur a factor `C^2`. -/
theorem interpolated_poincare {k M : ℕ} (hk : 0 < k) (hM : 0 < M)
    (hP : SBMPartial.Cited.WeightedPoincare) (g w : Vertex k M → ℝ)
    (W : MeshSpace k → ℝ) (hW : IntegrableOn W (meshBox k M))
    (hWpos : 0 < ∫ x in meshBox k M, W x)
    (hWnonneg : ∀ x ∈ meshBox k M, 0 ≤ W x)
    (hWlog : ∀ x ∈ meshBox k M, ∀ y ∈ meshBox k M, ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      W x ^ a * W y ^ (1 - a) ≤ W (a • x + (1 - a) • y))
    {C : ℝ} (hC : 0 ≤ C)
    (hupper : ∀ x ∈ meshBox k M, meshInterpolant w x ≤ C * W x)
    (hlower : ∀ x ∈ meshBox k M, W x ≤ C * meshInterpolant w x) :
    ∃ c : ℝ, (∫ x in meshBox k M, (meshInterpolant g x - c) ^ 2 * meshInterpolant w x) ≤
      C ^ 2 * ((k : ℝ) * (M : ℝ) ^ 2) *
        ∫ x in meshBox k M, ‖gradientWithin (meshInterpolant g) (meshBox k M) x‖ ^ 2 *
          meshInterpolant w x := by
  let S := meshInterpolant w
  let H := meshInterpolant g
  let c := (∫ x in meshBox k M, H x * W x) / (∫ x in meshBox k M, W x)
  have hWfirst : IntegrableOn (fun x => H x * W x) (meshBox k M) := by
    apply hW.bdd_mul (continuous_meshInterpolant g).measurable.aestronglyMeasurable
      (c := ∑ v, |g v|)
    exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact abs_meshInterpolant_le g x
  have hcenter : (∫ x in meshBox k M, (H x - c) * W x) = 0 := by
    simp_rw [sub_mul]
    rw [integral_sub hWfirst (hW.const_mul c), integral_const_mul]
    dsimp [c]
    rw [div_mul_cancel₀ _ hWpos.ne', sub_self]
  obtain ⟨K, hK⟩ := exists_lipschitzWith_meshInterpolant g
  have hL : ∃ L : NNReal, LipschitzOnWith L (fun x => H x - c) (meshBox k M) :=
    ⟨K + 0, (hK.sub (LipschitzWith.const c)).lipschitzOnWith⟩
  have hp := hP k (meshBox k M) W (fun x => H x - c) hk (meshBox_nonempty hM)
    (isOpen_meshBox k M) (convex_meshBox k M) (isBounded_meshBox k M) hW hWpos
    hWnonneg hWlog hL hcenter
  simp only [gradientWithin, fderivWithin_sub_const] at hp
  let T (x : MeshSpace k) := ‖gradientWithin H (meshBox k M) x‖ ^ 2
  have hD : Metric.diam (meshBox k M) / Real.pi ≤ (M : ℝ) * Real.sqrt (k : ℝ) :=
    (div_le_self Metric.diam_nonneg (by linarith [Real.pi_gt_three])).trans (diam_meshBox_le k M)
  have hsD : (Metric.diam (meshBox k M) / Real.pi) ^ 2 ≤ (k : ℝ) * (M : ℝ) ^ 2 := by
    have hh := pow_le_pow_left₀ (div_nonneg Metric.diam_nonneg Real.pi_pos.le) hD 2
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm] at hh
    exact hh
  have hTW0 : 0 ≤ ∫ x in meshBox k M, T x * W x := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (isOpen_meshBox k M).measurableSet] with x hx
    exact mul_nonneg (sq_nonneg _) (hWnonneg x hx)
  have hS : IntegrableOn S (meshBox k M) := integrableOn_meshInterpolant w
  refine ⟨c, ?_⟩
  calc
    _ ≤ C * ∫ x in meshBox k M, (H x - c) ^ 2 * W x :=
      integral_mono_weight (fun _ => sq_nonneg _) (integrableOn_centered_square_mul g c hS)
        (integrableOn_centered_square_mul g c hW) hupper
    _ ≤ C * ((Metric.diam (meshBox k M) / Real.pi) ^ 2 *
        ∫ x in meshBox k M, T x * W x) := mul_le_mul_of_nonneg_left hp hC
    _ ≤ C * (((k : ℝ) * (M : ℝ) ^ 2) * ∫ x in meshBox k M, T x * W x) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsD hTW0) hC
    _ ≤ C * (((k : ℝ) * (M : ℝ) ^ 2) * (C * ∫ x in meshBox k M, T x * S x)) := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact integral_mono_weight (fun _ => sq_nonneg _) (integrableOn_grad_square_mul g hW)
        (integrableOn_grad_square_mul g hS) hlower
    _ = _ := by ring

end

end PurePrivacy1694.SBMPartial.Grid
