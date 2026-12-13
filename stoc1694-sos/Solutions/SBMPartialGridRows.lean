module

public import Solutions.SBMPartialGridDirections
public import Solutions.SBMFiniteSampler

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open SBM1694FiniteWalk

namespace PurePrivacy1694.SBMPartial.Grid

/-- The ideal probability of accepting the direction at a numerical table
index. An unavailable direction has probability zero. -/
noncomputable def directionProbability {k M : ℕ} (lam : ℝ) (F : Vertex k M → ℝ)
    (v : Vertex k M) (i : Fin (2 * k)) : ℝ :=
  Metropolis.offDiag (reference lam F) Adjacent (1 / (4 * (k : ℝ))) v (next v (direction i))

/-- Decoding available and unavailable directions uses the same total state
update, with the residual option interpreted separately as a self-loop. -/
def directionNext {k M : ℕ} (v : Vertex k M) (i : Fin (2 * k)) : Vertex k M :=
  next v (direction i)

theorem directionProbability_nonneg {k M : ℕ} (lam : ℝ) (F : Vertex k M → ℝ)
    (v : Vertex k M) (i : Fin (2 * k)) : 0 ≤ directionProbability lam F v i :=
  Metropolis.offDiag_nonneg _ _ (by positivity) _ _

theorem direction_fiber_sum {k M : ℕ} (lam : ℝ) (F : Vertex k M → ℝ)
    (v w : Vertex k M) :
    (∑ i : Fin (2 * k), if w = directionNext v i then directionProbability lam F v i else 0) =
      Metropolis.offDiag (reference lam F) Adjacent (1 / (4 * (k : ℝ))) v w := by
  classical
  by_cases h : Adjacent v w
  · obtain ⟨i, hi, huniq⟩ := directionIndex_unique h
    rw [Finset.sum_eq_single i]
    · rw [if_pos (show w = directionNext v i from hi.symm)]
      unfold directionProbability
      rw [hi]
    · intro j _ hj
      have he : w ≠ directionNext v j := fun he => hj (huniq j he.symm)
      rw [if_neg he]
    · simp
  · have hzero : Metropolis.offDiag (reference lam F) Adjacent (1 / (4 * (k : ℝ))) v w = 0 := by
      simp [Metropolis.offDiag, h]
    rw [hzero]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : w = directionNext v i
    · rw [if_pos hi]
      unfold directionProbability
      rw [hi] at hzero
      exact hzero
    · rw [if_neg hi]

/-- Summing over the (2k) table entries accounts for precisely the accepted
part of the full ideal row. -/
theorem directionProbability_sum {k M : ℕ} (lam : ℝ) (F : Vertex k M → ℝ)
    (v : Vertex k M) :
    (∑ i, directionProbability lam F v i) =
      ∑ w, Metropolis.offDiag (reference lam F) Adjacent (1 / (4 * (k : ℝ))) v w := by
  classical
  calc
    (∑ i, directionProbability lam F v i) =
        ∑ i, ∑ w : Vertex k M,
          if w = directionNext v i then directionProbability lam F v i else 0 := by simp
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [direction_fiber_sum]

theorem directionProbability_sum_le {k M : ℕ} (hk : 0 < k) (lam : ℝ)
    (F : Vertex k M → ℝ) (v : Vertex k M) : (∑ i, directionProbability lam F v i) ≤ 1 := by
  rw [directionProbability_sum]
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hcard : ((Finset.univ.filter (Adjacent v)).card : ℝ) ≤ 2 * (k : ℝ) := by
    exact_mod_cast card_neighbors_le v
  calc
    _ ≤ ((Finset.univ.filter (Adjacent v)).card : ℝ) * (1 / (4 * (k : ℝ))) :=
      Metropolis.offDiag_sum_le _ _ (by positivity) _
    _ ≤ (2 * (k : ℝ)) * (1 / (4 * (k : ℝ))) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ 1 := by
      rw [mul_one_div]
      apply (div_le_one (by positivity)).mpr
      linarith

/-- The small option table, including the exact residual atom, implements the
same ideal kernel analyzed by detailed balance and the spectral gap. -/
theorem directionProbability_walk {k M : ℕ} (hk : 0 < k) (lam : ℝ)
    (F : Vertex k M → ℝ) (v : Vertex k M) :
    (SBM.remainderPMF (directionProbability lam F v) (directionProbability_nonneg lam F v)
      (directionProbability_sum_le hk lam F v)).map (SBM.neighborDecode directionNext v) =
      walk hk lam F v := by
  classical
  ext w
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ w) (PMF.apply_ne_top _ w)).mp
  change mass ((SBM.remainderPMF _ _ _).map _) w = mass (walk hk lam F v) w
  rw [SBM.mass_map, Fintype.sum_option]
  simp only [SBM.remainderPMF_mass, SBM.neighborDecode, SBM.withRemainder]
  rw [direction_fiber_sum, directionProbability_sum, walk, Metropolis.mass_row]
  ring

end PurePrivacy1694.SBMPartial.Grid
