module

public import ListDecoding.Categorical
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

/-!
# The finite categorical approximation in total variation
-/

@[expose] public section

open SBM1694FiniteWalk PurePrivacy1694.SBM Cslib.Probability

open scoped ENNReal

namespace ListDecoding

private theorem categoricalIdeal_nonneg {m : ℕ} {baseline : ℚ} {weights : Fin m → ℚ}
    (hb : 0 < baseline) (hw : ∀ i, 0 ≤ weights i) (i : Option (Fin m)) :
    0 ≤ MaxCut.idealAtom (categoricalLower baseline weights) i := by
  cases i with
  | none =>
    rw [categorical_ideal_baseline hb hw]
    exact div_nonneg (by exact_mod_cast hb.le) (by exact_mod_cast (categoricalTotal_pos hb hw).le)
  | some i =>
    change (0 : ℝ) ≤ (categoricalLower baseline weights i : ℚ)
    exact_mod_cast categoricalLower_nonneg hb hw i

/-- The ideal rational-weight draw on the same indices as the finite implementation. -/
noncomputable def categoricalIdealLaw {m : ℕ} {baseline : ℚ} {weights : Fin m → ℚ}
    (hb : 0 < baseline) (hw : ∀ i, 0 ≤ weights i) : PMF (Option (Fin m)) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (MaxCut.idealAtom (categoricalLower baseline weights) i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => categoricalIdeal_nonneg hb hw i]
    simp [Fintype.sum_option, MaxCut.idealAtom, withRemainder])

theorem categoricalIdealLaw_mass {m : ℕ} {baseline : ℚ} {weights : Fin m → ℚ}
    (hb : 0 < baseline) (hw : ∀ i, 0 ≤ weights i) (i : Option (Fin m)) :
    ((categoricalIdealLaw hb hw) i).toReal = MaxCut.idealAtom (categoricalLower baseline weights) i :=
  ENNReal.toReal_ofReal (categoricalIdeal_nonneg hb hw i)

/-- Integer floor rounding of a table's masses gives a uniform absolute bound. -/
theorem finiteCategorical_mass_sub_le {m : ℕ} (width : ℕ) {baseline : ℚ} {weights : Fin m → ℚ}
    (hb : 0 < baseline) (hw : ∀ i, 0 ≤ weights i) (i : Option (Fin m)) :
    |(((MaxCut.coins width).map (finiteCategorical width baseline weights)) i).toReal -
        (categoricalIdealLaw hb hw i).toReal| ≤ (m + 1) * (2 ^ width : ℝ)⁻¹ := by
  let lower := categoricalLower baseline weights
  have hl : ∀ i, 0 ≤ lower i := categoricalLower_nonneg hb hw
  have hs : ∑ i, (lower i : ℝ) ≤ 1 := categoricalLower_sum_le hb hw
  have hc := MaxCut.transitionCounts_sum_of width lower hl hs
  rw [categoricalIdealLaw_mass]
  change |(((MaxCut.coins width).map (MaxCut.pick width lower ∘ MaxCut.blockOf width)) i).toReal -
    MaxCut.idealAtom lower i| ≤ _
  rw [← PMF.map_comp, MaxCut.coins_map_blockOf, MaxCut.blockLaw_map_pick width lower hc]
  exact MaxCut.abs_mass_sub_idealAtom_le width lower hl hs hc i

theorem finiteCategorical_close {m : ℕ} (width : ℕ) {baseline : ℚ} {weights : Fin m → ℚ}
    (hb : 0 < baseline) (hw : ∀ i, 0 ≤ weights i) :
    CloseTo ((MaxCut.coins width).map (finiteCategorical width baseline weights))
      (categoricalIdealLaw hb hw) (ENNReal.ofReal ((m + 1 : ℝ) ^ 2 * (2 ^ width : ℝ)⁻¹)) := by
  let P := (MaxCut.coins width).map (finiteCategorical width baseline weights)
  let Q := categoricalIdealLaw hb hw
  let e := (m + 1 : ℝ) * (2 ^ width : ℝ)⁻¹
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hc (i : Option (Fin m)) : P i - Q i ≤ ENNReal.ofReal e := by
    apply tsub_le_iff_right.mpr
    have h := finiteCategorical_mass_sub_le width hb hw i
    have h' : (P i).toReal ≤ (Q i).toReal + e := by
      change |(P i).toReal - (Q i).toReal| ≤ e at h
      linarith [(abs_le.mp h).2]
    have hR := ENNReal.ofReal_le_ofReal h'
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg he, ENNReal.ofReal_toReal (P.apply_ne_top _),
      ENNReal.ofReal_toReal (Q.apply_ne_top _), add_comm] at hR
    exact hR
  apply closeTo_iff_tsum_tsub_le.mpr
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _i : Option (Fin m), ENNReal.ofReal e := Finset.sum_le_sum fun i _ => hc i
    _ = (m + 1 : ℝ≥0∞) * ENNReal.ofReal e := by simp [Fintype.card_option, nsmul_eq_mul]
    _ = _ := by
      have hm : (m + 1 : ℝ≥0∞) = ENNReal.ofReal (m + 1 : ℝ) := by
        simp [ENNReal.ofReal_add (Nat.cast_nonneg m) zero_le_one]
      rw [hm, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (m + 1 : ℝ))]
      push_cast
      congr 1
      dsimp [e]
      ring

end ListDecoding
