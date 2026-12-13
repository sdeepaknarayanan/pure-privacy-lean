import Solutions.SBMPartialHatProduct
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option autoImplicit false

/-! The directional derivatives of tensor-product hats on the cell interiors. -/

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

namespace PurePrivacy1694.SBMPartial.Grid

noncomputable section

private def hatSlope {M : ℕ} (j : Fin M) (v : Fin (M + 1)) : ℝ :=
  if v = j.castSucc then -1 else if v = j.succ then 1 else 0

private theorem hasDerivAt_hat {M : ℕ} (j : Fin M) (v : Fin (M + 1)) {x : ℝ}
    (hx : x ∈ Ioo (j.val : ℝ) ((j.val : ℝ) + 1)) :
    HasDerivAt (hat v.val) (hatSlope j v) x := by
  have hcell := Ioo_mem_nhds hx.1 hx.2
  by_cases hlo : v = j.castSucc
  · subst v
    simp only [hatSlope, if_true]
    have hmain : HasDerivAt (fun t : ℝ => 1 - (t - j.val)) (-1) x := by
      have ha := ((hasDerivAt_id x).neg).const_add (1 + (j.val : ℝ))
      have hf : (fun t : ℝ => (1 + (j.val : ℝ)) + (-id) t) = (fun t : ℝ => 1 - (t - j.val)) := by
        ext t
        change 1 + (j.val : ℝ) + -t = _
        ring
      rw [hf] at ha
      exact ha
    apply hmain.congr_of_eventuallyEq
    filter_upwards [hcell] with t ht
    exact hat_cell_left j ⟨ht.1.le, ht.2.le⟩
  by_cases hhi : v = j.succ
  · subst v
    simp only [hatSlope, if_neg hlo, if_true]
    apply ((hasDerivAt_id x).sub_const (j.val : ℝ)).congr_of_eventuallyEq
    filter_upwards [hcell] with t ht
    exact hat_cell_right j ⟨ht.1.le, ht.2.le⟩
  simp only [hatSlope, if_neg hlo, if_neg hhi]
  apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
  filter_upwards [hcell] with t ht
  exact hat_cell_other j v ⟨ht.1.le, ht.2.le⟩ hlo hhi

/-- The value of every coordinate except the selected one. -/
abbrev PerpendicularVertex (k M : ℕ) (i : Fin k) :=
  {j : Fin k // j ≠ i} → Fin (M + 1)

private def extendVertex {k M : ℕ} {i : Fin k} (a : Fin (M + 1))
    (v : PerpendicularVertex k M i) : Vertex k M :=
  fun j => if h : j = i then a else v ⟨j, h⟩

private def splitVertex {k M : ℕ} (i : Fin k) :
    Vertex k M ≃ ((Fin (M + 1)) × PerpendicularVertex k M i) where
  toFun v := (v i, fun j => v j.1)
  invFun p := extendVertex p.1 p.2
  left_inv v := by
    ext j
    by_cases h : j = i
    · subst j
      simp [extendVertex]
    · simp [extendVertex, h]
  right_inv p := by
    rcases p with ⟨a, v⟩
    apply Prod.ext
    · simp [extendVertex]
    · funext j
      simp only [extendVertex, dif_neg j.2]

/-- The product of hats in all directions perpendicular to the selected coordinate. -/
def perpendicularHat {k M : ℕ} {i : Fin k} (v : PerpendicularVertex k M i) (x : MeshSpace k) : ℝ :=
  ∏ j : {j : Fin k // j ≠ i}, hat (v j).val (x j.1)

theorem perpendicularHat_nonneg {k M : ℕ} {i : Fin k}
    (v : PerpendicularVertex k M i) (x : MeshSpace k) : 0 ≤ perpendicularHat v x :=
  Finset.prod_nonneg fun _ _ => hat_nonneg _ _

theorem sum_perpendicularHats {k M : ℕ} {i : Fin k} (hM : 0 < M) {x : MeshSpace k}
    (hx : x ∈ meshBox k M) :
    ∑ v : PerpendicularVertex k M i, perpendicularHat v x = 1 := by
  unfold perpendicularHat
  rw [← Fintype.prod_sum
    (fun j : {j : Fin k // j ≠ i} => fun v : Fin (M + 1) => hat v.val (x j))]
  simp_rw [fun j : {j : Fin k // j ≠ i} => sum_hats_eq_one hM ⟨(hx j).1.le, (hx j).2.le⟩]
  simp

private theorem meshHat_along {k M : ℕ} (i : Fin k) (v : Vertex k M) (x : MeshSpace k) (t : ℝ) :
    meshHat v (x + t • EuclideanSpace.single i 1) =
      hat (v i).val (x i + t) * perpendicularHat (i := i) (fun j => v j.1) x := by
  unfold meshHat perpendicularHat
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul, mul_one]
  rw [mul_comm]
  congr 1
  rw [Finset.prod_subtype _ (p := (· ≠ i)) (by simp)
    (fun j => hat (v j).val (x j + t * (if j = i then 1 else 0)))]
  apply Finset.prod_congr rfl
  intro j _
  simp [j.2]

private theorem hasDerivAt_interpolant_along {k M : ℕ} (g : Vertex k M → ℝ) (i : Fin k)
    (x : MeshSpace k) (j : Fin M) (hx : x i ∈ Ioo (j.val : ℝ) ((j.val : ℝ) + 1)) :
    HasDerivAt (fun t : ℝ => meshInterpolant g (x + t • EuclideanSpace.single i 1))
      (∑ v, hatSlope j (v i) * perpendicularHat (i := i) (fun l => v l.1) x * g v) 0 := by
  unfold meshInterpolant
  apply HasDerivAt.fun_sum
  intro v _
  simp_rw [meshHat_along i v x]
  have h := (hasDerivAt_hat j (v i) hx).comp_of_eq 0
    ((hasDerivAt_id (0 : ℝ)).const_add (x i)) (by simp)
  simp only [mul_one, Function.comp_def, id_eq] at h
  exact (h.mul_const _).mul_const _

private theorem differentiableAt_interpolant {k M : ℕ} (g : Vertex k M → ℝ) {x : MeshSpace k}
    (hx : ∀ i : Fin k, ∃ j : Fin M, x i ∈ Ioo (j.val : ℝ) ((j.val : ℝ) + 1)) :
    DifferentiableAt ℝ (meshInterpolant g) x := by
  unfold meshInterpolant meshHat
  apply DifferentiableAt.fun_sum
  intro v _
  apply DifferentiableAt.mul _ (differentiableAt_const _)
  have h (i : Fin k) : DifferentiableAt ℝ (fun y : MeshSpace k => hat (v i).val (y i)) x := by
    obtain ⟨j, hj⟩ := hx i
    let proj : MeshSpace k →L[ℝ] ℝ := EuclideanSpace.proj i
    have hp := proj.differentiableAt (x := x)
    have hh : DifferentiableAt ℝ (hat (v i).val) (proj x) :=
      (hasDerivAt_hat j (v i) hj).differentiableAt
    have hc := hh.comp x hp
    exact hc
  exact (HasFDerivAt.finsetProd (u := Finset.univ) (fun i _ => (h i).hasFDerivAt)).differentiableAt

private theorem gradient_coord {k M : ℕ} (g : Vertex k M → ℝ) {x : MeshSpace k}
    (hx : ∀ i : Fin k, ∃ j : Fin M, x i ∈ Ioo (j.val : ℝ) ((j.val : ℝ) + 1))
    (i : Fin k) (j : Fin M) (hi : x i ∈ Ioo (j.val : ℝ) ((j.val : ℝ) + 1)) :
    (gradient (meshInterpolant g) x) i =
      ∑ v, hatSlope j (v i) * perpendicularHat (i := i) (fun l => v l.1) x * g v := by
  let e := EuclideanSpace.single i (1 : ℝ)
  have he : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have h := (differentiableAt_interpolant g hx).hasFDerivAt.comp_hasDerivAt_of_eq 0 he (by simp)
  have hf := h.deriv.symm.trans (hasDerivAt_interpolant_along g i x j hi).deriv
  calc
    _ = ⟪gradient (meshInterpolant g) x, e⟫ := by
      change _ = inner ℝ (gradient (meshInterpolant g) x) (EuclideanSpace.single i 1)
      rw [EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul]
    _ = fderiv ℝ (meshInterpolant g) x e := inner_gradient_left
    _ = _ := hf

private theorem sum_hatSlope {k M : ℕ} (g : Vertex k M → ℝ) (x : MeshSpace k)
    (i : Fin k) (j : Fin M) :
    (∑ v, hatSlope j (v i) * perpendicularHat (i := i) (fun l => v l.1) x * g v) =
      ∑ u : PerpendicularVertex k M i, perpendicularHat u x *
        (g (upperVertex ⟨i, j, u⟩) - g (lowerVertex ⟨i, j, u⟩)) := by
  classical
  calc
    _ = ∑ p : ((Fin (M + 1)) × PerpendicularVertex k M i),
        hatSlope j p.1 * perpendicularHat p.2 x * g (extendVertex p.1 p.2) := by
      refine Fintype.sum_equiv (splitVertex i) _ _ ?_
      intro v
      change _ = hatSlope j (v i) * perpendicularHat (i := i) (fun l => v l.1) x *
        g ((splitVertex i).symm ((splitVertex i) v))
      rw [Equiv.symm_apply_apply]
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      have hne : j.castSucc ≠ j.succ := by
        intro h
        have hv := congrArg Fin.val h
        simp [Fin.val_succ] at hv
      calc
        _ = ∑ a ∈ ({j.castSucc, j.succ} : Finset (Fin (M + 1))),
            hatSlope j a * perpendicularHat u x * g (extendVertex a u) := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro a _ ha
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
          simp [hatSlope, ha.1, ha.2]
        _ = _ := by
          rw [Finset.sum_pair hne]
          rw [show lowerVertex ⟨i, j, u⟩ = extendVertex j.castSucc u from rfl,
            show upperVertex ⟨i, j, u⟩ = extendVertex j.succ u from rfl]
          simp [hatSlope, hne.symm]
          ring

/-- Jensen's inequality for averaging the edge differences in one direction. -/
theorem gradient_coordinate_sq_le {k M : ℕ} (hM : 0 < M) (g : Vertex k M → ℝ)
    {x : MeshSpace k} (hx : x ∈ meshBox k M)
    (hint : ∀ i : Fin k, ∃ j : Fin M, x i ∈ Ioo (j.val : ℝ) ((j.val : ℝ) + 1))
    (i : Fin k) (j : Fin M) (hi : x i ∈ Ioo (j.val : ℝ) ((j.val : ℝ) + 1)) :
    ((gradient (meshInterpolant g) x) i) ^ 2 ≤
      ∑ u : PerpendicularVertex k M i, perpendicularHat u x *
        (g (upperVertex ⟨i, j, u⟩) - g (lowerVertex ⟨i, j, u⟩)) ^ 2 := by
  rw [gradient_coord g hint i j hi, sum_hatSlope]
  let Δ : PerpendicularVertex k M i → ℝ :=
    fun u => g (upperVertex ⟨i, j, u⟩) - g (lowerVertex ⟨i, j, u⟩)
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (f := fun u : PerpendicularVertex k M i => perpendicularHat u x)
    (g := fun u => perpendicularHat u x * Δ u ^ 2)
    (r := fun u => perpendicularHat u x * Δ u)
    (fun u _ => perpendicularHat_nonneg u x)
    (fun u _ => mul_nonneg (perpendicularHat_nonneg u x) (sq_nonneg _))
    (fun u _ => le_of_eq (by ring))
  rw [sum_perpendicularHats hM hx, one_mul] at h
  exact h

private theorem ae_not_on_mesh_hyperplane (k : ℕ) :
    ∀ᵐ x : MeshSpace k ∂volume, ∀ (i : Fin k) (j : ℕ), x i ≠ (j : ℝ) := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  have hm : MeasurableSet {x : MeshSpace k | x i = (j : ℝ)} :=
    measurableSet_eq_fun (EuclideanSpace.proj i).continuous.measurable measurable_const
  have hz : volume {x : MeshSpace k | x i = (j : ℝ)} = 0 := by
    rw [← (PiLp.volume_preserving_toLp (Fin k)).measure_preimage hm.nullMeasurableSet]
    exact Measure.pi_hyperplane (fun _ : Fin k => (volume : Measure ℝ)) i (j : ℝ)
  exact compl_mem_ae_iff.mpr hz

theorem ae_in_open_cells {k M : ℕ} (hM : 0 < M) :
    ∀ᵐ x : MeshSpace k ∂volume.restrict (meshBox k M),
      ∀ i : Fin k, ∃ j : Fin M, x i ∈ Ioo (j.val : ℝ) ((j.val : ℝ) + 1) := by
  filter_upwards [ae_restrict_mem (isOpen_meshBox k M).measurableSet,
    ae_restrict_of_ae (ae_not_on_mesh_hyperplane k)] with x hx hne
  intro i
  obtain ⟨j, hcl⟩ := exists_cell hM ⟨(hx i).1.le, (hx i).2.le⟩
  refine ⟨j, lt_of_le_of_ne hcl.1 (hne i j.val).symm, lt_of_le_of_ne hcl.2 ?_⟩
  simpa [Nat.cast_add] using hne i (j.val + 1)

/-- Removing one coordinate from the tensor-product hat distribution leaves the
perpendicular hat product. -/
theorem sum_meshHat_perpendicular {k M : ℕ} {i : Fin k} (hM : 0 < M) {x : MeshSpace k}
    (hx : x ∈ meshBox k M) (F : PerpendicularVertex k M i → ℝ) :
    (∑ v : Vertex k M, meshHat v x * F (fun j => v j.1)) =
      ∑ u : PerpendicularVertex k M i, perpendicularHat u x * F u := by
  classical
  have hv (v : Vertex k M) :
      meshHat v x = hat (v i).val (x i) * perpendicularHat (i := i) (fun j => v j.1) x := by
    simpa only [zero_smul, add_zero] using meshHat_along i v x 0
  simp_rw [hv]
  calc
    _ = ∑ p : Fin (M + 1) × PerpendicularVertex k M i,
        hat p.1.val (x i) * perpendicularHat p.2 x * F p.2 :=
      Fintype.sum_equiv (splitVertex i) _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      change (∑ a : Fin (M + 1), hat a.val (x i) * perpendicularHat u x * F u) = _
      rw [← Finset.sum_mul, ← Finset.sum_mul,
        sum_hats_eq_one hM ⟨(hx i).1.le, (hx i).2.le⟩, one_mul]

/-- Factor an edge coefficient into its own coordinate and its perpendicular hats. -/
theorem edgeProfile_eq_perpendicularHat {k M : ℕ} (e : ForwardEdge k M) (f : ℝ → ℝ)
    (x : MeshSpace k) : edgeProfile e f x = f (x e.1) * perpendicularHat e.2.2 x := by
  unfold edgeProfile perpendicularHat
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ e.1)]
  simp only [dite_true]
  rw [mul_comm]
  congr 1
  rw [Finset.prod_subtype _ (p := (· ≠ e.1)) (by simp)
    (fun j => if h : j = e.1 then f (x j) else hat (e.2.2 ⟨j, h⟩).val (x j))]
  apply Finset.prod_congr rfl
  intro j _
  simp [j.2]

private theorem edgeProfile_indicator_eq_perpendicularHat {k M : ℕ} (e : ForwardEdge k M)
    (x : MeshSpace k) (hx : x e.1 ∈ edgeInterval e) :
    edgeProfile e ((edgeInterval e).indicator (fun _ => 1)) x = perpendicularHat e.2.2 x := by
  rw [edgeProfile_eq_perpendicularHat, Set.indicator_of_mem hx, one_mul]

private theorem edgeProfile_indicator_nonneg {k M : ℕ} (e : ForwardEdge k M)
    (x : MeshSpace k) : 0 ≤ edgeProfile e ((edgeInterval e).indicator (fun _ => 1)) x := by
  unfold edgeProfile
  apply Finset.prod_nonneg
  intro j _
  split
  · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  · exact hat_nonneg _ _

/-- Squared gradient of the multilinear interpolation, bounded by forward edge coefficients. -/
theorem gradientWithin_sq_le_edges {k M : ℕ} (hM : 0 < M) (g : Vertex k M → ℝ) :
    ∀ᵐ x : MeshSpace k ∂volume.restrict (meshBox k M),
      ‖gradientWithin (meshInterpolant g) (meshBox k M) x‖ ^ 2 ≤
        ∑ e : ForwardEdge k M,
          edgeProfile e ((edgeInterval e).indicator (fun _ => 1)) x *
            (g (upperVertex e) - g (lowerVertex e)) ^ 2 := by
  filter_upwards [ae_restrict_mem (isOpen_meshBox k M).measurableSet, ae_in_open_cells hM] with x hx hint
  rw [gradientWithin, fderivWithin_of_isOpen (isOpen_meshBox k M) hx, ← gradient,
    PiLp.norm_sq_eq_of_L2]
  simp_rw [Real.norm_eq_abs, sq_abs]
  rw [Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨j, hj⟩ := hint i
  refine (gradient_coordinate_sq_le hM g hx hint i j hj).trans ?_
  rw [Fintype.sum_prod_type]
  have hge := Finset.single_le_sum
    (f := fun j : Fin M => ∑ v : PerpendicularVertex k M i,
      edgeProfile ⟨i, j, v⟩ ((edgeInterval ⟨i, j, v⟩).indicator (fun _ => 1)) x *
        (g (upperVertex ⟨i, j, v⟩) - g (lowerVertex ⟨i, j, v⟩)) ^ 2)
    (fun a _ => Finset.sum_nonneg (fun v _ =>
      mul_nonneg (edgeProfile_indicator_nonneg ⟨i, a, v⟩ x) (sq_nonneg _)))
    (Finset.mem_univ j)
  refine le_trans (le_of_eq ?_) hge
  apply Finset.sum_congr rfl
  intro v _
  rw [edgeProfile_indicator_eq_perpendicularHat ⟨i, j, v⟩ x hj]

end

end PurePrivacy1694.SBMPartial.Grid
