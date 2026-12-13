module

public import Solutions.SBMPartialGrid
public import Solutions.SBMPartialMixing

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open SBM1694FiniteWalk

namespace PurePrivacy1694.SBMPartial.Metropolis

variable {S : Type*} [Fintype S]

/-- The accepted off-diagonal part of a symmetric-proposal Metropolis kernel. -/
noncomputable def offDiag (π : PMF S) (adj : S → S → Prop)
    [DecidableRel adj] (proposal : ℝ) (x y : S) : ℝ :=
  if adj x y then proposal * min 1 (mass π y / mass π x) else 0

omit [Fintype S] in
theorem offDiag_nonneg (π : PMF S) (adj : S → S → Prop) [DecidableRel adj]
    {proposal : ℝ} (hp : 0 ≤ proposal) (x y : S) : 0 ≤ offDiag π adj proposal x y := by
  unfold offDiag
  split_ifs
  · exact mul_nonneg hp (le_min zero_le_one (div_nonneg (mass_nonneg _ _) (mass_nonneg _ _)))
  · exact le_rfl

theorem offDiag_sum_le (π : PMF S) (adj : S → S → Prop) [DecidableRel adj]
    {proposal : ℝ} (hp : 0 ≤ proposal) (x : S) :
    (∑ y, offDiag π adj proposal x y) ≤
      ((Finset.univ.filter (adj x)).card : ℝ) * proposal := by
  unfold offDiag
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ _y ∈ Finset.univ.filter (adj x), proposal :=
      Finset.sum_le_sum (fun _ _ => mul_le_of_le_one_right hp (min_le_left _ _))
    _ = _ := by simp [nsmul_eq_mul]

omit [Fintype S] in
theorem offDiag_balance (π : PMF S) (adj : S → S → Prop) [DecidableRel adj]
    (symm : Std.Symm adj) (hπ : ∀ x, 0 < mass π x)
    (proposal : ℝ) (x y : S) :
    mass π x * offDiag π adj proposal x y = mass π y * offDiag π adj proposal y x := by
  have hscaled (u v : S) :
      mass π u * min 1 (mass π v / mass π u) = min (mass π u) (mass π v) := by
    rw [mul_min_of_nonneg _ _ (hπ u).le, mul_one]
    rw [mul_div_cancel₀ _ (hπ u).ne']
  by_cases hadj : adj x y
  · rw [offDiag, if_pos hadj, offDiag, if_pos (symm.symm _ _ hadj),
      mul_left_comm (mass π x), mul_left_comm (mass π y), hscaled, hscaled, min_comm]
  · have hrev : ¬ adj y x := fun hyx => hadj (symm.symm _ _ hyx)
    simp [offDiag, hadj, hrev]

/-- The ideal finite kernel assigns the whole unused row probability to staying. -/
noncomputable def row (π : PMF S) (adj : S → S → Prop) [DecidableRel adj]
    {proposal : ℝ} (hp : 0 ≤ proposal)
    (hrows : ∀ x, (∑ y, offDiag π adj proposal x y) ≤ 1) (x : S) : PMF S := by
  classical
  let r : S → ℝ := fun y =>
    offDiag π adj proposal x y +
      if y = x then 1 - ∑ z, offDiag π adj proposal x z else 0
  have hr (y : S) : 0 ≤ r y := by
    unfold r
    split_ifs
    · exact add_nonneg (offDiag_nonneg π adj hp _ _) (sub_nonneg.mpr (hrows x))
    · simpa only [add_zero] using offDiag_nonneg π adj hp x y
  have hsum : ∑ y, r y = 1 := by
    simp only [r, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  refine PMF.ofFintype (fun y => ENNReal.ofReal (r y)) ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => hr y), hsum]
  norm_num

theorem mass_row (π : PMF S) (adj : S → S → Prop) [DecidableRel adj]
    {proposal : ℝ} (hp : 0 ≤ proposal)
    (hrows : ∀ x, (∑ y, offDiag π adj proposal x y) ≤ 1) (x y : S)
    [DecidableEq S] :
    mass (row π adj hp hrows x) y =
      offDiag π adj proposal x y +
        if y = x then 1 - ∑ z, offDiag π adj proposal x z else 0 := by
  classical
  unfold mass row
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  · by_cases h : y = x <;> simp [h]
  · by_cases h : y = x
    · simpa only [if_pos h] using
        add_nonneg (offDiag_nonneg π adj hp x y) (sub_nonneg.mpr (hrows x))
    · simpa only [if_neg h, add_zero] using offDiag_nonneg π adj hp x y

/-- The Metropolis-Hastings correction satisfies detailed balance exactly. -/
theorem row_reversible (π : PMF S) (adj : S → S → Prop) [DecidableRel adj]
    (hsym : Std.Symm adj) (hπ : ∀ x, 0 < mass π x)
    {proposal : ℝ} (hp : 0 ≤ proposal)
    (hrows : ∀ x, (∑ y, offDiag π adj proposal x y) ≤ 1) :
    Mixing.Reversible (row π adj hp hrows) π := by
  classical
  intro x y
  by_cases h : x = y
  · subst y
    rfl
  · simp only [mass_row, h, Ne.symm h, if_false, add_zero]
    exact offDiag_balance π adj hsym hπ proposal x y

/-- Leaving at most one half proposal mass yields a lazy walk. -/
theorem row_lazy (π : PMF S) (adj : S → S → Prop) [DecidableRel adj]
    {proposal : ℝ} (hp : 0 ≤ proposal)
    (hhalf : ∀ x, (∑ y, offDiag π adj proposal x y) ≤ 1 / 2) :
    Mixing.Lazy (row π adj hp (fun x => (hhalf x).trans (by norm_num))) := by
  classical
  intro x
  rw [mass_row, if_pos rfl]
  linarith [offDiag_nonneg π adj hp x x, hhalf x]

end PurePrivacy1694.SBMPartial.Metropolis
