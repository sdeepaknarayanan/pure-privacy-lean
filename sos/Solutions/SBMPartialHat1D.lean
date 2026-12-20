module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

set_option autoImplicit false

/-! Linear hats on the integer mesh, before rescaling to the physical box. -/

open MeasureTheory Set
open scoped BigOperators Interval

namespace PurePrivacy1694.SBMPartial.Grid

noncomputable section

/-- The piecewise linear hat centered at a mesh point in units of the step length. -/
def hat (v : ℕ) (x : ℝ) : ℝ := max 0 (1 - |x - v|)

theorem hat_nonneg (v : ℕ) (x : ℝ) : 0 ≤ hat v x := le_max_left _ _

theorem hat_le_one (v : ℕ) (x : ℝ) : hat v x ≤ 1 :=
  max_le (by norm_num) (sub_le_self _ (abs_nonneg _))

theorem hat_eq_zero_of_le_left (v : ℕ) {x : ℝ} (hx : x ≤ (v : ℝ) - 1) :
    hat v x = 0 := by
  unfold hat
  apply max_eq_left
  rw [abs_of_nonpos (by linarith : x - (v : ℝ) ≤ 0)]
  linarith

theorem hat_eq_zero_of_le_right (v : ℕ) {x : ℝ} (hx : (v : ℝ) + 1 ≤ x) :
    hat v x = 0 := by
  unfold hat
  apply max_eq_left
  rw [abs_of_nonneg (by linarith : 0 ≤ x - (v : ℝ))]
  linarith

theorem hat_eq_on_left (v : ℕ) {x : ℝ} (hx : x ∈ Icc ((v : ℝ) - 1) (v : ℝ)) :
    hat v x = 1 + (x - v) := by
  unfold hat
  rw [abs_of_nonpos (sub_nonpos.mpr hx.2), sub_neg_eq_add, max_eq_right]
  linarith [hx.1]

theorem hat_eq_on_right (v : ℕ) {x : ℝ} (hx : x ∈ Icc (v : ℝ) ((v : ℝ) + 1)) :
    hat v x = 1 - (x - v) := by
  unfold hat
  rw [abs_of_nonneg (sub_nonneg.mpr hx.1), max_eq_right]
  linarith [hx.2]

theorem hat_lipschitz (v : ℕ) : LipschitzWith 1 (hat v) := by
  refine LipschitzWith.const_max ?_ 0
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have hsub : x - (v : ℝ) - (y - v) = x - y := by ring
  have hneg : 1 - |x - (v : ℝ)| - (1 - |y - v|) = -(|x - v| - |y - v|) := by ring
  rw [hneg, abs_neg, ← hsub]
  exact abs_abs_sub_abs_le_abs_sub _ _

/-- Every mesh point in the box lies in a closed cell, including the upper endpoint. -/
theorem exists_cell {M : ℕ} (hM : 0 < M) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) M) :
    ∃ j : Fin M, x ∈ Icc (j.val : ℝ) ((j.val : ℝ) + 1) := by
  by_cases h : ⌊x⌋₊ < M
  · exact ⟨⟨⌊x⌋₊, h⟩, Nat.floor_le hx.1, (Nat.lt_floor_add_one x).le⟩
  · have h1 : (M : ℝ) ≤ x := by
      exact (Nat.cast_le.mpr (le_of_not_gt h)).trans (Nat.floor_le hx.1)
    have h2 : (M - 1 : ℕ) + 1 = M := by omega
    refine ⟨⟨M - 1, by omega⟩, ?_⟩
    change ((M - 1 : ℕ) : ℝ) ≤ x ∧ x ≤ ((M - 1 : ℕ) : ℝ) + 1
    have h3 : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast h2
    constructor <;> linarith [hx.2]

theorem hat_cell_left {M : ℕ} (j : Fin M) {x : ℝ}
    (hx : x ∈ Icc (j.val : ℝ) ((j.val : ℝ) + 1)) :
    hat j.castSucc.val x = 1 - (x - j.val) :=
  hat_eq_on_right _ hx

theorem hat_cell_right {M : ℕ} (j : Fin M) {x : ℝ}
    (hx : x ∈ Icc (j.val : ℝ) ((j.val : ℝ) + 1)) :
    hat j.succ.val x = x - j.val := by
  have hval : (j.succ.val : ℝ) = (j.val : ℝ) + 1 := by simp [Fin.val_succ]
  rw [hat_eq_on_left _ (by rw [hval]; exact ⟨by linarith [hx.1], hx.2⟩), hval]
  ring

theorem hat_cell_other {M : ℕ} (j : Fin M) (v : Fin (M + 1)) {x : ℝ}
    (hx : x ∈ Icc (j.val : ℝ) ((j.val : ℝ) + 1))
    (hleft : v ≠ j.castSucc) (hright : v ≠ j.succ) :
    hat v.val x = 0 := by
  have h1 : v.val ≠ j.val := by
    intro h
    exact hleft (Fin.ext h)
  have h2 : v.val ≠ j.val + 1 := by
    intro h
    exact hright (Fin.ext h)
  by_cases hv : v.val < j.val
  · have h : (v.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (Nat.succ_le_of_lt hv)
    exact hat_eq_zero_of_le_right _ (h.trans hx.1)
  · have h : (j.val : ℝ) + 2 ≤ v.val := by
      exact_mod_cast (show j.val + 2 ≤ v.val by omega)
    exact hat_eq_zero_of_le_left _ (by linarith [hx.2])

theorem sum_hats_eq_one {M : ℕ} (hM : 0 < M) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) M) :
    ∑ v : Fin (M + 1), hat v.val x = 1 := by
  obtain ⟨j, hj⟩ := exists_cell hM hx
  classical
  have hjne : j.castSucc ≠ j.succ := by
    intro h
    have hv := congrArg Fin.val h
    simp [Fin.val_succ] at hv
  calc
    _ = ∑ v ∈ ({j.castSucc, j.succ} : Finset (Fin (M + 1))), hat v.val x := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro v _ hv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      exact hat_cell_other j v hj hv.1 hv.2
    _ = 1 := by
      rw [Finset.sum_pair hjne, hat_cell_left _ hj, hat_cell_right _ hj]
      ring

theorem integral_hat_left (v : ℕ) (hv : 0 < v) :
    (∫ x in (0 : ℝ)..(v : ℝ), hat v x) = 1 / 2 := by
  have hv' : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (show 1 ≤ v by omega)
  have hleft : (0 : ℝ) ≤ (v : ℝ) - 1 := sub_nonneg.mpr hv'
  have hcont := (hat_lipschitz v).continuous
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (v : ℝ) - 1)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hz : (∫ x in (0 : ℝ)..((v : ℝ) - 1), hat v x) = 0 := by
    calc
      _ = ∫ _x in (0 : ℝ)..((v : ℝ) - 1), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hleft]
        exact fun _ hx => hat_eq_zero_of_le_left _ hx.2
      _ = 0 := by simp
  rw [hz, zero_add]
  have hlin :
      (∫ x in ((v : ℝ) - 1)..(v : ℝ), hat v x) =
        ∫ x in ((v : ℝ) - 1)..(v : ℝ), (x - ((v : ℝ) - 1)) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith)]
    intro x hx
    rw [hat_eq_on_left v hx]
    ring
  rw [hlin, intervalIntegral.integral_sub (f := fun x : ℝ => x)
    (by exact continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)]
  simp [integral_id, intervalIntegral.integral_const]
  ring

theorem integral_hat_right (M v : ℕ) (hv : v < M) :
    (∫ x in (v : ℝ)..(M : ℝ), hat v x) = 1 / 2 := by
  have hright : (v : ℝ) + 1 ≤ M := by exact_mod_cast (Nat.succ_le_of_lt hv)
  have hcont := (hat_lipschitz v).continuous
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (v : ℝ) + 1)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hz : (∫ x in ((v : ℝ) + 1)..(M : ℝ), hat v x) = 0 := by
    calc
      _ = ∫ _x in ((v : ℝ) + 1)..(M : ℝ), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hright]
        exact fun _ hx => hat_eq_zero_of_le_right _ hx.1
      _ = 0 := by simp
  rw [hz, add_zero]
  have hlin :
      (∫ x in (v : ℝ)..((v : ℝ) + 1), hat v x) =
        ∫ x in (v : ℝ)..((v : ℝ) + 1), (((v : ℝ) + 1) - x) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith)]
    intro x hx
    rw [hat_eq_on_right v hx]
    ring
  rw [hlin, intervalIntegral.integral_sub (g := fun x : ℝ => x)
    (continuous_const.intervalIntegrable _ _) (by exact continuous_id.intervalIntegrable _ _)]
  simp [integral_id, intervalIntegral.integral_const]
  ring

/-- Boundary mesh points receive half the mass of interior mesh points. -/
theorem integral_hat {M : ℕ} (hM : 0 < M) (v : Fin (M + 1)) :
    (∫ x in (0 : ℝ)..(M : ℝ), hat v.val x) =
      if v.val = 0 ∨ v.val = M then 1 / 2 else 1 := by
  by_cases h0 : v.val = 0
  · simpa [h0] using integral_hat_right M v.val (by simpa [h0] using hM)
  by_cases h1 : v.val = M
  · simpa [h1] using integral_hat_left M hM
  have hcont := (hat_lipschitz v.val).continuous
  have hv1 : v.val < M := by omega
  rw [if_neg (not_or.mpr ⟨h0, h1⟩), ← intervalIntegral.integral_add_adjacent_intervals
    (b := (v.val : ℝ)) (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
    integral_hat_left _ (Nat.pos_of_ne_zero h0), integral_hat_right _ _ hv1]
  norm_num

/-- A Bernoulli factor in the multilinear interpolant on a cell. -/
def cornerWeight (b : Bool) (s : ℝ) : ℝ := if b then s else 1 - s

theorem cornerWeight_nonneg (b : Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ cornerWeight b s := by
  cases b
  · exact sub_nonneg.mpr hs.2
  · exact hs.1

theorem integral_cornerWeight (b : Bool) :
    (∫ s in (0 : ℝ)..1, cornerWeight b s) = 1 / 2 := by
  cases b
  · simp only [cornerWeight, Bool.false_eq_true, if_false]
    rw [intervalIntegral.integral_sub (g := fun x : ℝ => x)
      (continuous_const.intervalIntegrable _ _) (by exact continuous_id.intervalIntegrable _ _)]
    norm_num [integral_id, intervalIntegral.integral_const]
  · norm_num [cornerWeight, integral_id]

theorem integral_bernoulli_variance :
    (∫ s in (0 : ℝ)..1, s * (1 - s)) = 1 / 6 := by
  simp_rw [show ∀ s : ℝ, s * (1 - s) = s - s ^ 2 by intro s; ring]
  rw [intervalIntegral.integral_sub (f := fun x : ℝ => x) (g := fun x : ℝ => x ^ 2)
    (by exact continuous_id.intervalIntegrable _ _)
    (by exact (continuous_id.pow 2).intervalIntegrable _ _)]
  norm_num [integral_id, integral_pow]

end

end PurePrivacy1694.SBMPartial.Grid
