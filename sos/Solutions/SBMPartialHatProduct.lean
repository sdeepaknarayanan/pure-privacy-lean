module

public import Solutions.SBMPartialGrid
public import Solutions.SBMPartialHat1D
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

set_option autoImplicit false

/-! Tensor-product hats and their exact volume integrals on the normalized grid. -/

open MeasureTheory Set
open scoped BigOperators Interval

namespace PurePrivacy1694.SBMPartial.Grid

noncomputable section

abbrev MeshSpace (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- The open box in normalized units, with adjacent grid vertices distance one. -/
def meshBox (k M : ℕ) : Set (MeshSpace k) := {x | ∀ i, x i ∈ Ioo (0 : ℝ) M}

theorem isOpen_meshBox (k M : ℕ) : IsOpen (meshBox k M) := by
  have h : meshBox k M = ⋂ i : Fin k, (EuclideanSpace.proj i) ⁻¹' Ioo (0 : ℝ) M := by
    ext x
    simp [meshBox]
  rw [h]
  exact isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous)

/-- The normalized Euclidean coordinates of a mesh vertex. -/
def meshPoint {k M : ℕ} (v : Vertex k M) : MeshSpace k :=
  WithLp.toLp 2 (fun i => (v i).val : Fin k → ℝ)

/-- The tensor product hat for a mesh vertex. -/
def meshHat {k M : ℕ} (v : Vertex k M) (x : MeshSpace k) : ℝ :=
  ∏ i, hat (v i).val (x i)

theorem meshHat_nonneg {k M : ℕ} (v : Vertex k M) (x : MeshSpace k) :
    0 ≤ meshHat v x :=
  Finset.prod_nonneg (fun i _ => hat_nonneg (v i).val (x i))

theorem meshHat_le_one {k M : ℕ} (v : Vertex k M) (x : MeshSpace k) :
    meshHat v x ≤ 1 :=
  Finset.prod_le_one₀ (fun i _ => hat_nonneg (v i).val (x i))
    (fun i _ => hat_le_one (v i).val (x i))

theorem sum_meshHats {k M : ℕ} (hM : 0 < M) {x : MeshSpace k} (hx : x ∈ meshBox k M) :
    ∑ v : Vertex k M, meshHat v x = 1 := by
  unfold meshHat
  rw [← Fintype.prod_sum (fun i : Fin k => fun v : Fin (M + 1) => hat v.val (x i))]
  simp_rw [fun i => sum_hats_eq_one hM ⟨(hx i).1.le, (hx i).2.le⟩]
  simp

/-- The multilinear interpolant with the given values at the mesh vertices. -/
def meshInterpolant {k M : ℕ} (g : Vertex k M → ℝ) (x : MeshSpace k) : ℝ :=
  ∑ v, meshHat v x * g v

/-- Fubini for a product of coordinate functions, restricted to the open box. -/
theorem integral_meshBox_prod {k M : ℕ} (f : Fin k → ℝ → ℝ) :
    (∫ x in meshBox k M, ∏ i, f i (x i)) = ∏ i, ∫ t in Ioo (0 : ℝ) M, f i t := by
  let e := MeasurableEquiv.toLp 2 (Fin k → ℝ)
  rw [← (PiLp.volume_preserving_toLp (Fin k)).setIntegral_preimage_emb e.measurableEmbedding]
  have hpre : WithLp.toLp 2 ⁻¹' meshBox k M =
      univ.pi (fun _ : Fin k => Ioo (0 : ℝ) M) := by
    ext x
    simp [meshBox, Set.mem_pi]
  rw [hpre]
  change (∫ x : Fin k → ℝ, (∏ i, f i (x i)) ∂
    (Measure.pi fun _ : Fin k => (volume : Measure ℝ)).restrict
      (univ.pi fun _ : Fin k => Ioo (0 : ℝ) M)) = _
  rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]

/-- A one-dimensional integration weight, including boundary halving. -/
def marginalHatMass {M : ℕ} (v : Fin (M + 1)) : ℝ :=
  if v.val = 0 ∨ v.val = M then 1 / 2 else 1

theorem integral_hat_Ioo {M : ℕ} (hM : 0 < M) (v : Fin (M + 1)) :
    (∫ t in Ioo (0 : ℝ) M, hat v.val t) = marginalHatMass v := by
  rw [← integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity)]
  exact integral_hat hM v

theorem integral_meshHat {k M : ℕ} (hM : 0 < M) (v : Vertex k M) :
    (∫ x in meshBox k M, meshHat v x) = (1 / 2 : ℝ) ^ boundaryCount v := by
  unfold meshHat
  rw [integral_meshBox_prod]
  simp_rw [integral_hat_Ioo hM]
  unfold marginalHatMass boundaryCount
  rw [← Finset.prod_filter]
  simp

/-- A forward edge consists of a direction, a unit interval in that direction,
and values in the other coordinates. -/
abbrev ForwardEdge (k M : ℕ) :=
  Σ i : Fin k, Fin M × ({j : Fin k // j ≠ i} → Fin (M + 1))

def lowerVertex {k M : ℕ} (e : ForwardEdge k M) : Vertex k M :=
  fun j => if h : j = e.1 then e.2.1.castSucc else e.2.2 ⟨j, h⟩

def upperVertex {k M : ℕ} (e : ForwardEdge k M) : Vertex k M :=
  fun j => if h : j = e.1 then e.2.1.succ else e.2.2 ⟨j, h⟩

def edgeInterval {k M : ℕ} (e : ForwardEdge k M) : Set ℝ :=
  Ioo (e.2.1.val : ℝ) ((e.2.1.val : ℝ) + 1)

theorem edgeInterval_subset {k M : ℕ} (e : ForwardEdge k M) :
    edgeInterval e ⊆ Ioo (0 : ℝ) M := by
  have htop : (e.2.1.val : ℝ) + 1 ≤ M := by exact_mod_cast (Nat.succ_le_of_lt e.2.1.isLt)
  exact Ioo_subset_Ioo (by positivity) htop

/-- The product of the one-dimensional hat masses perpendicular to the edge. -/
def perpendicularMass {k M : ℕ} (e : ForwardEdge k M) : ℝ :=
  ∏ j : Fin k, if h : j = e.1 then 1 else marginalHatMass (e.2.2 ⟨j, h⟩)

/-- The edge profile has a prescribed coordinate factor along the edge,
and ordinary hats in the perpendicular directions. -/
def edgeProfile {k M : ℕ} (e : ForwardEdge k M) (f : ℝ → ℝ) (x : MeshSpace k) : ℝ :=
  ∏ j : Fin k, if h : j = e.1 then f (x j) else hat (e.2.2 ⟨j, h⟩).val (x j)

theorem integral_edgeProfile {k M : ℕ} (hM : 0 < M) (e : ForwardEdge k M) (f : ℝ → ℝ) :
    (∫ x in meshBox k M, edgeProfile e f x) =
      (∫ t in Ioo (0 : ℝ) M, f t) * perpendicularMass e := by
  let fcoord (j : Fin k) (t : ℝ) :=
    if h : j = e.1 then f t else hat (e.2.2 ⟨j, h⟩).val t
  let mcoord (j : Fin k) :=
    if h : j = e.1 then 1 else marginalHatMass (e.2.2 ⟨j, h⟩)
  change (∫ x in meshBox k M, ∏ j, fcoord j (x j)) =
    (∫ t in Ioo (0 : ℝ) M, f t) * ∏ j, mcoord j
  rw [integral_meshBox_prod fcoord]
  classical
  have he : e.1 ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
  rw [← Finset.prod_erase_mul _ (fun j => ∫ t in Ioo (0 : ℝ) M, fcoord j t) he,
    ← Finset.prod_erase_mul _ mcoord he]
  simp only [fcoord, mcoord, dif_pos rfl, mul_one]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl (fun j hj => ?_)
  have hne := (Finset.mem_erase.mp hj).1
  simp only [dif_neg hne, integral_hat_Ioo hM]

/-- Exact first moment of the edge coefficient in the coordinate derivative bound. -/
theorem integral_edgeIndicator {k M : ℕ} (hM : 0 < M) (e : ForwardEdge k M) :
    (∫ x in meshBox k M, edgeProfile e ((edgeInterval e).indicator (fun _ => 1)) x) =
      perpendicularMass e := by
  have he : MeasurableSet (edgeInterval e) := measurableSet_Ioo
  rw [integral_edgeProfile hM, integral_indicator he, Measure.restrict_restrict he,
    inter_eq_left.mpr (edgeInterval_subset e)]
  unfold edgeInterval
  simp

/-- Exact second moment of the edge coefficient in the product variance bound. -/
theorem integral_edgeVariance {k M : ℕ} (hM : 0 < M) (e : ForwardEdge k M) :
    (∫ x in meshBox k M, edgeProfile e ((edgeInterval e).indicator
      (fun t => (t - e.2.1.val) * (1 - (t - e.2.1.val)))) x) =
      perpendicularMass e / 6 := by
  have he : MeasurableSet (edgeInterval e) := measurableSet_Ioo
  rw [integral_edgeProfile hM, integral_indicator he, Measure.restrict_restrict he,
    inter_eq_left.mpr (edgeInterval_subset e)]
  unfold edgeInterval
  rw [← integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_sub_right (f := fun t => t * (1 - t))]
  simp [integral_bernoulli_variance]
  ring

end

end PurePrivacy1694.SBMPartial.Grid
