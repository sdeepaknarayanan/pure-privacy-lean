module

public import MaxCut.DyadicCat

/-!
# Rational weights on a finite coin tape

The distinguished baseline receives the dyadic remainder, as in step 5 of A.69. The
input is the rational weight table produced by step 4, including the baseline weight.
-/

@[expose] public section

open scoped ENNReal
open SBM1694FiniteWalk PurePrivacy1694.SBM

namespace ListDecoding

/-- Total weight, including the distinguished baseline. -/
def categoricalTotal {m : ℕ} (baseline : ℚ) (weights : Fin m → ℚ) : ℚ :=
  baseline + (List.ofFn weights).sum

/-- The probabilities of the nondistinguished indices. The baseline is the remainder. -/
def categoricalLower {m : ℕ} (baseline : ℚ) (weights : Fin m → ℚ) (i : Fin m) : ℚ :=
  weights i / categoricalTotal baseline weights

/-- Draw a table index from a supplied bit string. The value `none` denotes the baseline. -/
def finiteCategorical {m : ℕ} (q : ℕ) (baseline : ℚ) (weights : Fin m → ℚ)
    (bits : List Bool) : Option (Fin m) :=
  MaxCut.pick q (categoricalLower baseline weights) (MaxCut.blockOf q bits)

theorem categoricalTotal_eq {m : ℕ} (baseline : ℚ) (weights : Fin m → ℚ) :
    categoricalTotal baseline weights = baseline + ∑ i, weights i := by
  simp [categoricalTotal, List.sum_ofFn]

theorem categoricalTotal_pos {m : ℕ} {baseline : ℚ} {weights : Fin m → ℚ}
    (hbase : 0 < baseline) (hw : ∀ i, 0 ≤ weights i) :
    0 < categoricalTotal baseline weights := by
  rw [categoricalTotal_eq]
  exact add_pos_of_pos_of_nonneg hbase (Finset.sum_nonneg fun i _ => hw i)

theorem categoricalLower_nonneg {m : ℕ} {baseline : ℚ} {weights : Fin m → ℚ}
    (hbase : 0 < baseline) (hw : ∀ i, 0 ≤ weights i) (i : Fin m) :
    0 ≤ categoricalLower baseline weights i :=
  div_nonneg (hw i) (categoricalTotal_pos hbase hw).le

theorem categoricalLower_sum {m : ℕ} (baseline : ℚ) (weights : Fin m → ℚ) :
    ∑ i, (categoricalLower baseline weights i : ℝ) =
      (∑ i, (weights i : ℝ)) / (categoricalTotal baseline weights : ℝ) := by
  simp_rw [categoricalLower, Rat.cast_div]
  rw [Finset.sum_div]

theorem categoricalLower_sum_le {m : ℕ} {baseline : ℚ} {weights : Fin m → ℚ}
    (hbase : 0 < baseline) (hw : ∀ i, 0 ≤ weights i) :
    ∑ i, (categoricalLower baseline weights i : ℝ) ≤ 1 := by
  have htot : 0 < categoricalTotal baseline weights := categoricalTotal_pos hbase hw
  rw [categoricalLower_sum, div_le_one (by exact_mod_cast htot)]
  simp only [categoricalTotal_eq, Rat.cast_add, Rat.cast_sum]
  have hb : (0 : ℝ) ≤ baseline := by exact_mod_cast hbase.le
  linarith

/-- The baseline has its advertised ideal share of the total weight. -/
theorem categorical_ideal_baseline {m : ℕ} {baseline : ℚ} {weights : Fin m → ℚ}
    (hbase : 0 < baseline) (hw : ∀ i, 0 ≤ weights i) :
    MaxCut.idealAtom (categoricalLower baseline weights) none =
      (baseline : ℝ) / (categoricalTotal baseline weights : ℝ) := by
  have htot : (0 : ℝ) < categoricalTotal baseline weights := by
    exact_mod_cast categoricalTotal_pos hbase hw
  simp only [MaxCut.idealAtom, withRemainder, categoricalLower_sum]
  apply (eq_div_iff htot.ne').2
  calc
    (1 - (∑ i, (weights i : ℝ)) / (categoricalTotal baseline weights : ℝ)) *
        (categoricalTotal baseline weights : ℝ) =
      (categoricalTotal baseline weights : ℝ) - ∑ i, (weights i : ℝ) := by
        field_simp
    _ = baseline := by simp [categoricalTotal_eq]

/-- Reuse the relative error envelope for the exact fair-coin categorical sampler. -/
theorem finiteCategorical_envelope {m : ℕ} (q : ℕ) {baseline : ℚ} {weights : Fin m → ℚ}
    (hbase : 0 < baseline) (hw : ∀ i, 0 ≤ weights i) {p₀ a : ℝ}
    (hp₀ : 0 ≤ p₀)
    (hatom : ∀ o, p₀ ≤ MaxCut.idealAtom (categoricalLower baseline weights) o)
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hq : (m + 1) * (2 ^ q : ℝ)⁻¹ ≤ a * p₀ / 16)
    (o : Option (Fin m)) :
    let law := (MaxCut.coins q).map (finiteCategorical q baseline weights)
    let ideal := MaxCut.idealAtom (categoricalLower baseline weights) o
    Real.exp (-a) * ideal ≤ mass law o ∧ mass law o ≤ Real.exp a * ideal := by
  let lower := categoricalLower baseline weights
  have hlo : ∀ i, 0 ≤ lower i := categoricalLower_nonneg hbase hw
  have hsum₁ : ∑ i, (lower i : ℝ) ≤ 1 := categoricalLower_sum_le hbase hw
  have hsum := MaxCut.transitionCounts_sum_of q lower hlo hsum₁
  change Real.exp (-a) * MaxCut.idealAtom lower o ≤
      mass ((MaxCut.coins q).map (MaxCut.pick q lower ∘ MaxCut.blockOf q)) o ∧
    mass ((MaxCut.coins q).map (MaxCut.pick q lower ∘ MaxCut.blockOf q)) o ≤
      Real.exp a * MaxCut.idealAtom lower o
  rw [← PMF.map_comp, MaxCut.coins_map_blockOf, MaxCut.blockLaw_map_pick q lower hsum]
  exact MaxCut.pick_envelope q lower hlo hsum₁ hsum hp₀ hatom ha ha₁ hq o

end ListDecoding
