module

public import Solutions.SBMPartialGridNeighbors

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open SBM1694FiniteWalk

namespace PurePrivacy1694.SBMPartial.Mixing

variable {S : Type*} [Fintype S]

/-- Exact Dirichlet form for a reversible finite kernel. The sum counts both
directions of a move, hence the factor one half. -/
theorem dirichlet_eq {P : S → PMF S} {π : PMF S} (hP : Reversible P π)
    (f : S → ℝ) :
    normSq π f - form P π f f =
      (∑ x, ∑ y, mass π x * mass (P x) y * (f x - f y) ^ 2) / 2 := by
  have hleft :
      (∑ x, ∑ y, mass π x * mass (P x) y * f x ^ 2) = normSq π f := by
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, mass_sum, mul_one]
    rfl
  have hright :
      (∑ x, ∑ y, mass π x * mass (P x) y * f y ^ 2) = normSq π f := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ y, ∑ x, mass π y * mass (P y) x * f y ^ 2 := by
        apply Finset.sum_congr rfl
        intro y _
        apply Finset.sum_congr rfl
        intro x _
        rw [hP x y]
      _ = _ := hleft
  have hcross :
      (∑ x, ∑ y, mass π x * mass (P x) y * (2 * f x * f y)) = 2 * form P π f f := by
    unfold form
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  simp only [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    hleft, hright, hcross]
  ring

end PurePrivacy1694.SBMPartial.Mixing

namespace PurePrivacy1694.SBMPartial.Grid

noncomputable def edgeEnergy {k M : ℕ} (π : PMF (Vertex k M)) (f : Vertex k M → ℝ) : ℝ :=
  (∑ v, ∑ w, if Adjacent v w then (mass π v + mass π w) * (f v - f w) ^ 2 else 0) / 2

theorem flow_of_adjacent {k M : ℕ} (hk : 0 < k) (lam : ℝ)
    (F : Vertex k M → ℝ) {v w : Vertex k M} (h : Adjacent v w) :
    mass (reference lam F) v * mass (walk hk lam F v) w =
      (1 / (4 * (k : ℝ))) * min (mass (reference lam F) v) (mass (reference lam F) w) := by
  have hne : w ≠ v := fun e => adjacent_irrefl v (e ▸ h)
  have hv : 0 < mass (reference lam F) v := by
    rw [reference_mass]
    exact div_pos (weight_pos lam F v) (normalizer_pos lam F)
  unfold walk
  rw [Metropolis.mass_row, if_neg hne, add_zero, Metropolis.offDiag, if_pos h,
    mul_left_comm (mass (reference lam F) v), mul_min_of_nonneg _ _ hv.le, mul_one,
    mul_div_cancel₀ _ hv.ne']

theorem edgeEnergy_le_dirichlet {k M : ℕ} (hk : 0 < k) (lam : ℝ)
    (F f : Vertex k M → ℝ)
    (hscore : ∀ v w, Adjacent v w → lam * F v ≤ lam * F w + 1 / 20) :
    edgeEnergy (reference lam F) f ≤
      16 * (k : ℝ) * (Mixing.normSq (reference lam F) f -
        Mixing.form (walk hk lam F) (reference lam F) f f) := by
  let π := reference lam F
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hexp : 2 * Real.exp (1 / 20) ≤ 3 := by
    have := Real.exp_bound_div_one_sub_of_interval
      (show (0 : ℝ) ≤ 1 / 20 by norm_num) (show (1 / 20 : ℝ) < 1 by norm_num)
    norm_num at this
    linarith only [this]
  have hcompare (v w : Vertex k M) (h : Adjacent v w) :
      mass π v + mass π w ≤ 4 * min (mass π v) (mass π w) := by
    have hvw := reference_mass_adjacent_le F h (hscore v w h)
    have hwv := reference_mass_adjacent_le F (adjacent_symm.symm _ _ h)
      (hscore w v (adjacent_symm.symm _ _ h))
    rcases le_total (mass π v) (mass π w) with hle | hle
    · rw [min_eq_left hle]
      calc
        _ ≤ mass π v + 3 * mass π v :=
          add_le_add_right (hwv.trans (mul_le_mul_of_nonneg_right hexp (mass_nonneg π v))) _
        _ = 4 * mass π v := by ring
    · rw [min_eq_right hle]
      calc
        _ ≤ 3 * mass π w + mass π w :=
          add_le_add_left (hvw.trans (mul_le_mul_of_nonneg_right hexp (mass_nonneg π w))) _
        _ = 4 * mass π w := by ring
  rw [Mixing.dirichlet_eq (walk_reversible hk lam F)]
  unfold edgeEnergy
  rw [mul_div_assoc']
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  apply Finset.sum_le_sum
  intro w _
  by_cases h : Adjacent v w
  · rw [if_pos h, flow_of_adjacent hk lam F h]
    have hfactor : (16 : ℝ) * k * (1 / (4 * k)) = 4 := by
      field_simp
      norm_num
    rw [← mul_assoc, ← mul_assoc, hfactor]
    exact mul_le_mul_of_nonneg_right (hcompare v w h) (sq_nonneg _)
  · rw [if_neg h]
    exact mul_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (mass_nonneg _ _) (mass_nonneg _ _)) (sq_nonneg _))

/-- The interpolation variance bound implies the paper's exact finite-grid
spectral gap. -/
theorem gap_of_interpolation {k M : ℕ} (hk : 0 < k) (hM : 0 < M) (lam : ℝ)
    (F : Vertex k M → ℝ)
    (hscore : ∀ v w, Adjacent v w → lam * F v ≤ lam * F w + 1 / 20)
    (hinterp : ∀ f, Mixing.mean (reference lam F) f = 0 →
      Mixing.normSq (reference lam F) f ≤
        4 * (k : ℝ) * (M : ℝ) ^ 2 * edgeEnergy (reference lam F) f) :
    Mixing.HasGap (walk hk lam F) (reference lam F)
      (1 / (64 * (k : ℝ) ^ 2 * (M : ℝ) ^ 2)) := by
  intro f hf
  rw [one_div_mul_eq_div]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    Mixing.normSq (reference lam F) f ≤ 4 * (k : ℝ) * (M : ℝ) ^ 2 *
        edgeEnergy (reference lam F) f := hinterp f hf
    _ ≤ 4 * (k : ℝ) * (M : ℝ) ^ 2 * (16 * (k : ℝ) *
        (Mixing.normSq (reference lam F) f - Mixing.form (walk hk lam F) (reference lam F) f f)) :=
      mul_le_mul_of_nonneg_left (edgeEnergy_le_dirichlet hk lam F f hscore) (by positivity)
    _ = _ := by ring

end PurePrivacy1694.SBMPartial.Grid
