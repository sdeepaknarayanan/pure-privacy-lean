module

public import Solutions.SBMPartialHatProduct

@[expose] public section

set_option autoImplicit false

/-! Geometry of the normalized mesh and Lipschitz continuity of the interpolation. -/

open MeasureTheory Set
open scoped BigOperators

namespace PurePrivacy1694.SBMPartial.Grid

noncomputable section

theorem meshBox_nonempty {k M : ℕ} (hM : 0 < M) : (meshBox k M).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun _ : Fin k => (M : ℝ) / 2), fun i => ?_⟩
  change 0 < (M : ℝ) / 2 ∧ (M : ℝ) / 2 < (M : ℝ)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  constructor <;> linarith

theorem convex_meshBox (k M : ℕ) : Convex ℝ (meshBox k M) := by
  have h : meshBox k M = ⋂ i : Fin k, (EuclideanSpace.projₗ i) ⁻¹' Ioo (0 : ℝ) M := by
    ext x
    simp [meshBox]
  rw [h]
  exact convex_iInter fun i => (convex_Ioo (0 : ℝ) (M : ℝ)).linear_preimage
    (EuclideanSpace.projₗ i)

theorem euclidean_dist_le_of_coord_dist_le {k : ℕ} (x y : MeshSpace k) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ i : Fin k, dist (x i) (y i) ≤ r) :
    dist x y ≤ r * Real.sqrt (k : ℝ) := by
  rw [PiLp.dist_eq_of_L2, Real.sqrt_le_left (by positivity)]
  calc
    ∑ i, dist (x i) (y i) ^ 2 ≤ ∑ _i : Fin k, r ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (h i) _
    _ = (r * Real.sqrt (k : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      simp [mul_comm]

theorem dist_meshBox_le {k M : ℕ} {x y : MeshSpace k}
    (hx : x ∈ meshBox k M) (hy : y ∈ meshBox k M) :
    dist x y ≤ (M : ℝ) * Real.sqrt (k : ℝ) := by
  apply euclidean_dist_le_of_coord_dist_le x y (by positivity)
  intro i
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2]

theorem isBounded_meshBox (k M : ℕ) : Bornology.IsBounded (meshBox k M) := by
  refine (Metric.isBounded_iff_subset_closedBall (0 : MeshSpace k)).2
    ⟨(M : ℝ) * Real.sqrt (k : ℝ), fun x hx => ?_⟩
  apply euclidean_dist_le_of_coord_dist_le x 0 (by positivity)
  intro i
  rw [PiLp.zero_apply, Real.dist_eq, sub_zero, abs_of_pos (hx i).1]
  exact (hx i).2.le

theorem diam_meshBox_le (k M : ℕ) :
    Metric.diam (meshBox k M) ≤ (M : ℝ) * Real.sqrt (k : ℝ) :=
  Metric.diam_le_of_forall_dist_le (by positivity) fun _ hx _ hy => dist_meshBox_le hx hy

theorem coordinate_hat_active {v : ℕ} {x : ℝ} (h : 0 < hat v x) :
    |x - (v : ℝ)| < 1 := by
  unfold hat at h
  have h' := (lt_max_iff.mp h).resolve_left (lt_irrefl 0)
  linarith

theorem coordinate_hat_active_pair {v w : ℕ} {x : ℝ}
    (hv : 0 < hat v x) (hw : 0 < hat w x) : dist (v : ℝ) (w : ℝ) ≤ 1 := by
  have hv' := abs_lt.mp (coordinate_hat_active hv)
  have hw' := abs_lt.mp (coordinate_hat_active hw)
  have hvw : (v : ℝ) < (w : ℝ) + 2 := by linarith
  have hwv : (w : ℝ) < (v : ℝ) + 2 := by linarith
  have hvw' : v < w + 2 := by exact_mod_cast hvw
  have hwv' : w < v + 2 := by exact_mod_cast hwv
  have hvw'' : (v : ℝ) ≤ (w : ℝ) + 1 := by exact_mod_cast (show v ≤ w + 1 by omega)
  have hwv'' : (w : ℝ) ≤ (v : ℝ) + 1 := by exact_mod_cast (show w ≤ v + 1 by omega)
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

theorem hats_active {k M : ℕ} {v : Vertex k M} {x : MeshSpace k} (h : 0 < meshHat v x)
    (i : Fin k) : 0 < hat (v i).val (x i) := by
  by_contra hn
  have hz : hat (v i).val (x i) = 0 := le_antisymm (le_of_not_gt hn) (hat_nonneg _ _)
  unfold meshHat at h
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hz] at h
  exact (lt_irrefl 0) h

theorem dist_active_meshPoint_le {k M : ℕ} {v : Vertex k M} {x : MeshSpace k}
    (h : 0 < meshHat v x) : dist x (meshPoint v) ≤ Real.sqrt (k : ℝ) := by
  rw [← one_mul (Real.sqrt (k : ℝ))]
  refine euclidean_dist_le_of_coord_dist_le _ _ zero_le_one fun i => ?_
  change dist (x i) ((v i).val : ℝ) ≤ 1
  rw [Real.dist_eq]
  exact (coordinate_hat_active (hats_active h i)).le

theorem dist_active_meshPoint_pair {k M : ℕ} {v w : Vertex k M} {x : MeshSpace k}
    (hv : 0 < meshHat v x) (hw : 0 < meshHat w x) :
    dist (meshPoint v) (meshPoint w) ≤ Real.sqrt (k : ℝ) := by
  rw [← one_mul (Real.sqrt (k : ℝ))]
  refine euclidean_dist_le_of_coord_dist_le _ _ zero_le_one fun i => ?_
  change dist ((v i).val : ℝ) ((w i).val : ℝ) ≤ 1
  exact coordinate_hat_active_pair (hats_active hv i) (hats_active hw i)

theorem lipschitzWith_mul_of_bounds {X : Type*} [PseudoMetricSpace X]
    {f g : X → ℝ} {Kf Kg bf bg : NNReal} (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (hbf : ∀ x, |f x| ≤ (bf : ℝ)) (hbg : ∀ x, |g x| ≤ (bg : ℝ)) :
    LipschitzWith (bf * Kg + Kf * bg) (fun x => f x * g x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hdiff : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by ring
  rw [Real.dist_eq, hdiff]
  calc
    _ ≤ |f x * (g x - g y)| + |(f x - f y) * g y| := abs_add_le _ _
    _ ≤ (bf : ℝ) * ((Kg : ℝ) * dist x y) + ((Kf : ℝ) * dist x y) * (bg : ℝ) := by
      rw [abs_mul, abs_mul]
      apply add_le_add
      · exact mul_le_mul (hbf x) (by simpa only [Real.dist_eq] using hg.dist_le_mul x y)
          (abs_nonneg _) (by positivity)
      · exact mul_le_mul (by simpa only [Real.dist_eq] using hf.dist_le_mul x y) (hbg y)
          (abs_nonneg _) (by positivity)
    _ = _ := by push_cast; ring

theorem exists_lipschitzWith_meshHat {k M : ℕ} (v : Vertex k M) :
    ∃ K : NNReal, LipschitzWith K (meshHat v) := by
  classical
  unfold meshHat
  let f (i : Fin k) (x : MeshSpace k) := hat (v i).val (x i)
  change ∃ K : NNReal, LipschitzWith K (fun x => ∏ i, f i x)
  generalize hs : (Finset.univ : Finset (Fin k)) = s
  clear hs
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simpa only [Finset.prod_empty] using (LipschitzWith.const (1 : ℝ))⟩
  | insert i s hi ih =>
    obtain ⟨K, hK⟩ := ih
    let proj : MeshSpace k →L[ℝ] ℝ := EuclideanSpace.proj i
    have hp := proj.lipschitz
    have hf : LipschitzWith (1 * ‖proj‖₊) (f i) := (hat_lipschitz (v i).val).comp hp
    have hf1 : ∀ x, |f i x| ≤ (1 : ℝ) := fun x =>
      (abs_of_nonneg (hat_nonneg _ _)).trans_le (hat_le_one _ _)
    have hp1 : ∀ x, |∏ j ∈ s, f j x| ≤ (1 : ℝ) := by
      intro x
      rw [abs_of_nonneg (Finset.prod_nonneg (fun j _ => hat_nonneg _ _))]
      exact Finset.prod_le_one₀ (fun j _ => hat_nonneg _ _) (fun j _ => hat_le_one _ _)
    refine ⟨1 * K + (1 * ‖proj‖₊) * 1, ?_⟩
    simpa only [Finset.prod_insert hi] using
      lipschitzWith_mul_of_bounds (bf := 1) (bg := 1) hf hK hf1 hp1

theorem exists_lipschitzWith_meshInterpolant {k M : ℕ} (g : Vertex k M → ℝ) :
    ∃ K : NNReal, LipschitzWith K (meshInterpolant g) := by
  classical
  unfold meshInterpolant
  generalize hs : (Finset.univ : Finset (Vertex k M)) = s
  clear hs
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simpa only [Finset.sum_empty] using (LipschitzWith.const (0 : ℝ))⟩
  | insert i s hi ih =>
    obtain ⟨Ki, hKi⟩ := exists_lipschitzWith_meshHat i
    obtain ⟨K, hK⟩ := ih
    have hterm := lipschitzWith_mul_of_bounds (f := meshHat i) (g := fun _ => g i)
      (bf := 1) (bg := ‖g i‖₊) hKi (LipschitzWith.const _) (fun x => by
        rw [abs_of_nonneg (meshHat_nonneg i x)]
        exact meshHat_le_one i x) (by simp [Real.norm_eq_abs])
    refine ⟨1 * 0 + Ki * ‖g i‖₊ + K, ?_⟩
    simpa only [Finset.sum_insert hi] using hterm.add hK

end

end PurePrivacy1694.SBMPartial.Grid
