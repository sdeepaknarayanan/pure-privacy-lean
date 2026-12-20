import Solutions.SBMPartialHatGradient
import Solutions.SBMPartialHatGeometry
import Solutions.SBMPartialProductVariance

set_option autoImplicit false

/-! Product conditional variance of the values at the vertices of a cell. -/

open MeasureTheory Set
open scoped BigOperators

namespace PurePrivacy1694.SBMPartial.Grid

noncomputable section

private def cellCorner {k M : ℕ} (j : Fin k → Fin M) (b : Fin k → Bool) : Vertex k M :=
  fun i => if b i then (j i).succ else (j i).castSucc

private theorem cellCorner_injective {k M : ℕ} (j : Fin k → Fin M) :
    Function.Injective (cellCorner j) := by
  intro b c hbc
  funext i
  have h := congrArg Fin.val (congrFun hbc i)
  cases hb : b i <;> cases hc : c i <;> simp [cellCorner, hb, hc, Fin.val_succ] at h ⊢

private theorem meshHat_eq_cornerMass {k M : ℕ} (j : Fin k → Fin M) {x : MeshSpace k}
    (hx : ∀ i, x i ∈ Ioo ((j i).val : ℝ) (((j i).val : ℝ) + 1))
    (b : Fin k → Bool) :
    meshHat (cellCorner j b) x = ProductVariance.mass (fun i => x i - (j i).val) b := by
  unfold meshHat ProductVariance.mass
  apply Finset.prod_congr rfl
  intro i _
  cases hb : b i
  · simpa [cellCorner, ProductVariance.bitMass, hb] using
      hat_cell_left (j i) ⟨(hx i).1.le, (hx i).2.le⟩
  · simpa [cellCorner, ProductVariance.bitMass, hb] using
      hat_cell_right (j i) ⟨(hx i).1.le, (hx i).2.le⟩

private theorem sum_meshHat_eq_cell_expect {k M : ℕ} (j : Fin k → Fin M) {x : MeshSpace k}
    (hx : ∀ i, x i ∈ Ioo ((j i).val : ℝ) (((j i).val : ℝ) + 1))
    (f : Vertex k M → ℝ) :
    (∑ v, meshHat v x * f v) =
      ProductVariance.expect (fun i => x i - (j i).val) (fun b => f (cellCorner j b)) := by
  classical
  unfold ProductVariance.expect
  simp_rw [← meshHat_eq_cornerMass j hx]
  let F (v : Vertex k M) := meshHat v x * f v
  change (∑ v, F v) = ∑ b, F (cellCorner j b)
  rw [← Finset.sum_image (f := F) (cellCorner_injective j).injOn]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro v _ hv
  suffices hz : meshHat v x = 0 by simp [F, hz]
  by_contra hnz
  have hpos := lt_of_le_of_ne (meshHat_nonneg v x) (Ne.symm hnz)
  have hend (i : Fin k) : v i = (j i).castSucc ∨ v i = (j i).succ := by
    by_contra hn
    obtain ⟨h₁, h₂⟩ := not_or.mp hn
    have hz := hat_cell_other (j i) (v i) ⟨(hx i).1.le, (hx i).2.le⟩ h₁ h₂
    exact (hats_active hpos i).ne' hz
  let b (i : Fin k) := decide (v i = (j i).succ)
  have hb : cellCorner j b = v := by
    funext i
    by_cases h : v i = (j i).succ
    · simp [cellCorner, b, h]
    · have h' := (hend i).resolve_right h
      simpa [cellCorner, b, h] using h'.symm
  exact hv (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hb⟩)

/-- Variance for the tensor-product interpolation weights at a point. -/
def meshVariance {k M : ℕ} (g : Vertex k M → ℝ) (x : MeshSpace k) : ℝ :=
  ∑ v, meshHat v x * (g v - meshInterpolant g x) ^ 2

theorem meshVariance_nonneg {k M : ℕ} (g : Vertex k M → ℝ) (x : MeshSpace k) :
    0 ≤ meshVariance g x :=
  Finset.sum_nonneg (fun v _ => mul_nonneg (meshHat_nonneg v x) (sq_nonneg _))

private theorem meshVariance_eq_cell {k M : ℕ} (hM : 0 < M) (j : Fin k → Fin M)
    {x : MeshSpace k} (hx : x ∈ meshBox k M)
    (hj : ∀ i, x i ∈ Ioo ((j i).val : ℝ) (((j i).val : ℝ) + 1)) (g : Vertex k M → ℝ) :
    meshVariance g x =
      ProductVariance.variance (fun i => x i - (j i).val) (fun b => g (cellCorner j b)) := by
  unfold ProductVariance.variance
  rw [← sum_meshHat_eq_cell_expect j hj g, ← sum_meshHat_eq_cell_expect j hj (fun v => g v ^ 2)]
  let H := meshInterpolant g x
  change (∑ v, meshHat v x * (g v - H) ^ 2) = (∑ v, meshHat v x * g v ^ 2) - H ^ 2
  have hterm (v : Vertex k M) :
      meshHat v x * (g v - H) ^ 2 =
        meshHat v x * g v ^ 2 - (meshHat v x * g v) * (2 * H) + meshHat v x * H ^ 2 := by ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_meshHats hM hx]
  change _ - H * (2 * H) + 1 * H ^ 2 = _
  ring

private theorem cellCorner_update {k M : ℕ} (j : Fin k → Fin M) (i : Fin k) (b : Fin k → Bool)
    (c : Bool) :
    cellCorner j (Function.update b i c) =
      if c then upperVertex ⟨i, j i, fun l => cellCorner j b l.1⟩
      else lowerVertex ⟨i, j i, fun l => cellCorner j b l.1⟩ := by
  funext l
  by_cases hl : l = i
  · subst l
    cases c <;> simp [cellCorner, upperVertex, lowerVertex]
  · cases c <;> simp [cellCorner, upperVertex, lowerVertex, hl]

private theorem expect_cell_edge_diff {k M : ℕ} (hM : 0 < M) (j : Fin k → Fin M)
    {x : MeshSpace k} (hx : x ∈ meshBox k M)
    (hj : ∀ i, x i ∈ Ioo ((j i).val : ℝ) (((j i).val : ℝ) + 1)) (g : Vertex k M → ℝ) (i : Fin k) :
    ProductVariance.expect (fun l => x l - (j l).val)
      (fun b => ProductVariance.diff (fun z => g (cellCorner j z)) i b ^ 2) =
      ∑ u : PerpendicularVertex k M i, perpendicularHat u x *
        (g (upperVertex ⟨i, j i, u⟩) - g (lowerVertex ⟨i, j i, u⟩)) ^ 2 := by
  let F (u : PerpendicularVertex k M i) :=
    (g (upperVertex ⟨i, j i, u⟩) - g (lowerVertex ⟨i, j i, u⟩)) ^ 2
  have heq (b : Fin k → Bool) :
      ProductVariance.diff (fun z => g (cellCorner j z)) i b ^ 2 =
        F (fun l => (cellCorner j b) l.1) := by
    unfold ProductVariance.diff F
    change (g (cellCorner j (Function.update b i true)) -
      g (cellCorner j (Function.update b i false))) ^ 2 = _
    rw [cellCorner_update j i b true, cellCorner_update j i b false]
    rfl
  simp_rw [heq]
  rw [← sum_meshHat_eq_cell_expect j hj (fun v => F (fun l => v l.1))]
  exact sum_meshHat_perpendicular hM hx F

/-- Coefficient of the forward edge in the product variance bound. -/
def edgeVarianceProfile {k M : ℕ} (e : ForwardEdge k M) (x : MeshSpace k) : ℝ :=
  edgeProfile e ((edgeInterval e).indicator (fun t => (t - e.2.1.val) * (1 - (t - e.2.1.val)))) x

theorem edgeVarianceProfile_nonneg {k M : ℕ} (e : ForwardEdge k M) (x : MeshSpace k) :
    0 ≤ edgeVarianceProfile e x := by
  unfold edgeVarianceProfile
  rw [edgeProfile_eq_perpendicularHat]
  apply mul_nonneg _ (perpendicularHat_nonneg _ x)
  by_cases h : x e.1 ∈ edgeInterval e
  · rw [Set.indicator_of_mem h]
    exact mul_nonneg (by linarith [h.1]) (by linarith [h.2])
  · rw [Set.indicator_of_notMem h]

/-- A pointwise variance bound away from the grid hyperplanes. -/
theorem meshVariance_le_edges {k M : ℕ} (hM : 0 < M) (g : Vertex k M → ℝ) :
    ∀ᵐ x : MeshSpace k ∂volume.restrict (meshBox k M),
      meshVariance g x ≤ ∑ e : ForwardEdge k M, edgeVarianceProfile e x *
        (g (upperVertex e) - g (lowerVertex e)) ^ 2 := by
  filter_upwards [ae_restrict_mem (isOpen_meshBox k M).measurableSet, ae_in_open_cells hM] with x hx hc
  choose j hj using hc
  have hs (i : Fin k) : x i - (j i).val ∈ Icc (0 : ℝ) 1 := by
    exact ⟨by linarith [(hj i).1], by linarith [(hj i).2]⟩
  rw [meshVariance_eq_cell hM j hx hj]
  refine (ProductVariance.variance_le _ hs _).trans ?_
  simp_rw [expect_cell_edge_diff hM j hx hj]
  rw [Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro i _
  rw [Fintype.sum_prod_type]
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum
    (f := fun a : Fin M => ∑ v : PerpendicularVertex k M i, edgeVarianceProfile ⟨i, a, v⟩ x *
      (g (upperVertex ⟨i, a, v⟩) - g (lowerVertex ⟨i, a, v⟩)) ^ 2)
    (fun a _ => Finset.sum_nonneg (fun v _ => mul_nonneg (edgeVarianceProfile_nonneg ⟨i, a, v⟩ x)
      (sq_nonneg _))) (Finset.mem_univ (j i)))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  have hm : x (⟨i, j i, v⟩ : ForwardEdge k M).1 ∈
      edgeInterval (⟨i, j i, v⟩ : ForwardEdge k M) := hj i
  rw [edgeVarianceProfile, edgeProfile_eq_perpendicularHat, Set.indicator_of_mem hm]
  dsimp only
  ring

end

end PurePrivacy1694.SBMPartial.Grid
