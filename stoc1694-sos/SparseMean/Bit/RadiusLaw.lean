import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CslibFrontier.Privacy.DifferentialPrivacy.Basic

/-!
# The level-set implementation of the radius exponential mechanism

This file formalizes the paragraph of `sections/sparse_mean/numerical_implementation.tex`,
lines 363–386 (the remark `rem:sparse-crossing-implementation` and the paragraph after it).
There, the exponential mechanism `P(j) ∝ e^{-a Γ(j)}` over a finite index set is implemented
when the score `Γ` is only known approximately. The weight `e^{-a Γ(j)}` is written as a sum
over levels, and every sublevel set `{j | Γ(j) ≤ s}` is replaced by an approximate set returned
by binary search.

The paper takes the levels in `(1/8)ℤ`, evaluates the profile with error `γ ≤ 1/64`, computes
the level weights as rationals within a factor `e^{±ε/16}` (here `τ = ε/16`), and states the
result as "`O(ε)`-differentially private" and "pointwise within a factor of `e^{±O(ε)}`" of the
exact mechanism. This file makes the constants explicit.

## Setting

* Levels are `l : Fin (L+1)`, standing for the threshold `l/8`. The level weights are
  `c l = e^{-a l/8} (1 - e^{-a/8})` for `l < L` and `c L = e^{-a L/8}` (`levelWeight`), so that
  `∑_{l ≥ m} c l = e^{-a m/8}` (`sum_tail_levelWeight`).
* The implemented weights `ĉ x l` are within `e^{±τ}` of `c l`.
* The approximate sublevel sets satisfy
  `{j | Γ x j ≤ l/8 - 2γ} ⊆ I x l ⊆ {j | Γ x j ≤ l/8 + 2γ}` and `I x L = univ`.
* The implemented weight is `w x j = ∑_{l : j ∈ I x l} ĉ x l` (`implWeight`), and the law is
  `P x j = w x j / ∑_{j'} w x j'` (`implProb`, `implLaw`). It is the mixture "pick a level `l`
  with probability `∝ ĉ x l · |I x l|`, then a uniform index of `I x l`" (`implProb_eq_mixture`).

## Main results

* `implLaw_dp`: with `r = ⌈8 (Δ + 4γ)⌉₊`, the law is `(a r/4 + 4τ, 0)`-differentially private.
* `implProb_le_exact`, `exact_le_implProb`: with `κ = 2τ + a (4γ + 1/8)`, the law is pointwise
  within `e^{±κ}` of the exact exponential mechanism `e^{-a Γ x j} / ∑_{j'} e^{-a Γ x j'}`.
-/

open Finset

namespace SparseMean.Bit

/-! ### Level weights and their telescoping -/

/-- The level weights `c l = e^{-a l/8}(1 - e^{-a/8})` for `l < L` and `c L = e^{-a L/8}`
(the value for `l > L` is never used). -/
noncomputable def levelWeight (a : ℝ) (L l : ℕ) : ℝ :=
  if l < L then Real.exp (-(a * l / 8)) * (1 - Real.exp (-(a / 8))) else Real.exp (-(a * L / 8))

lemma levelWeight_nonneg {a : ℝ} (ha : 0 ≤ a) (L l : ℕ) : 0 ≤ levelWeight a L l := by
  unfold levelWeight
  split_ifs
  · refine mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr ?_)
    exact Real.exp_le_one_iff.mpr (by linarith)
  · exact (Real.exp_pos _).le

lemma exp_level_succ (a : ℝ) (l : ℕ) :
    Real.exp (-(a * ((l + 1 : ℕ) : ℝ) / 8)) = Real.exp (-(a * l / 8)) * Real.exp (-(a / 8)) := by
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

/-- The geometric part telescopes. -/
lemma sum_range_geom_tail (a : ℝ) (m : ℕ) :
    ∀ L : ℕ, m ≤ L →
      ∑ l ∈ range L, (if m ≤ l then Real.exp (-(a * l / 8)) * (1 - Real.exp (-(a / 8))) else 0)
        = Real.exp (-(a * m / 8)) - Real.exp (-(a * L / 8)) := by
  intro L
  induction L with
  | zero =>
    intro hm
    have : m = 0 := by omega
    subst this
    simp
  | succ L ih =>
    intro hm
    rcases Nat.lt_or_ge L m with hLm | hmL
    · have hm' : m = L + 1 := by omega
      subst hm'
      rw [sub_self]
      refine sum_eq_zero fun l hl => ?_
      have : l < L + 1 := mem_range.mp hl
      rw [ite_eq_right (by omega)]
    · rw [sum_range_succ, ih hmL, ite_eq_left hmL, exp_level_succ]
      ring

/-- The levels at least `m`. -/
def tailLevels (L m : ℕ) : Finset (Fin (L + 1)) :=
  univ.filter fun l => m ≤ (l : ℕ)

/-- Telescoping: `∑_{l ≥ m} c l = e^{-a m/8}` for `m ≤ L`. -/
theorem sum_tail_levelWeight (a : ℝ) {L m : ℕ} (hm : m ≤ L) :
    ∑ l ∈ tailLevels L m, levelWeight a L l = Real.exp (-(a * m / 8)) := by
  rw [tailLevels, sum_filter,
    Fin.sum_univ_eq_sum_range (fun l => if m ≤ l then levelWeight a L l else 0) (L + 1),
    sum_range_succ, ite_eq_left hm]
  have hcongr : ∑ l ∈ range L, (if m ≤ l then levelWeight a L l else 0)
      = ∑ l ∈ range L,
          (if m ≤ l then Real.exp (-(a * l / 8)) * (1 - Real.exp (-(a / 8))) else 0) := by
    refine sum_congr rfl fun l hl => ?_
    rw [levelWeight, ite_eq_left (mem_range.mp hl)]
  rw [hcongr, sum_range_geom_tail a m L hm, levelWeight, ite_eq_right (lt_irrefl L)]
  ring

/-! ### Hypotheses -/

section Setting

variable {ι D : Type*} [Fintype ι] [DecidableEq ι]

/-- The hypotheses of the paragraph (tex lines 377–384), with explicit parameters:
`L` levels of width `1/8`, inverse temperature `a`, profile error `γ`, weight error `τ` and
sensitivity `Δ`. -/
structure LevelHyp (Adj : D → D → Prop) (L : ℕ) (a γ τ Δ : ℝ) (Γ : D → ι → ℝ)
    (ĉ : D → Fin (L + 1) → ℝ) (I : D → Fin (L + 1) → Finset ι) : Prop where
  a_pos : 0 < a
  γ_nonneg : 0 ≤ γ
  τ_nonneg : 0 ≤ τ
  score_nonneg : ∀ x j, 0 ≤ Γ x j
  score_le : ∀ x j, Γ x j ≤ (L : ℝ) / 8
  sens : ∀ x x', Adj x x' → ∀ j, |Γ x j - Γ x' j| ≤ Δ
  weight_lo : ∀ x (l : Fin (L + 1)), Real.exp (-τ) * levelWeight a L l ≤ ĉ x l
  weight_hi : ∀ x (l : Fin (L + 1)), ĉ x l ≤ Real.exp τ * levelWeight a L l
  sub_lo : ∀ x (l : Fin (L + 1)) j, Γ x j ≤ ((l : ℕ) : ℝ) / 8 - 2 * γ → j ∈ I x l
  sub_hi : ∀ x (l : Fin (L + 1)) j, j ∈ I x l → Γ x j ≤ ((l : ℕ) : ℝ) / 8 + 2 * γ
  top : ∀ x, I x (Fin.last L) = univ

variable {L : ℕ}

/-- The levels whose approximate sublevel set contains `j`. -/
def levelsOf (I : D → Fin (L + 1) → Finset ι) (x : D) (j : ι) : Finset (Fin (L + 1)) :=
  univ.filter fun l => j ∈ I x l

/-- The implemented weight `w x j = ∑_l ĉ x l [j ∈ I x l]`. -/
noncomputable def implWeight (ĉ : D → Fin (L + 1) → ℝ) (I : D → Fin (L + 1) → Finset ι)
    (x : D) (j : ι) : ℝ :=
  ∑ l ∈ levelsOf I x j, ĉ x l

omit [Fintype ι] in
lemma implWeight_eq_sum_indicator (ĉ : D → Fin (L + 1) → ℝ) (I : D → Fin (L + 1) → Finset ι)
    (x : D) (j : ι) :
    implWeight ĉ I x j = ∑ l, ĉ x l * (if j ∈ I x l then 1 else 0) := by
  simp [implWeight, levelsOf, sum_filter]

/-- The implemented probability `P x j = w x j / ∑_{j'} w x j'`. -/
noncomputable def implProb (ĉ : D → Fin (L + 1) → ℝ) (I : D → Fin (L + 1) → Finset ι)
    (x : D) (j : ι) : ℝ :=
  implWeight ĉ I x j / ∑ j', implWeight ĉ I x j'

/-- The exact exponential mechanism `e^{-a Γ x j} / ∑_{j'} e^{-a Γ x j'}`. -/
noncomputable def exactProb (a : ℝ) (Γ : D → ι → ℝ) (x : D) (j : ι) : ℝ :=
  Real.exp (-(a * Γ x j)) / ∑ j', Real.exp (-(a * Γ x j'))

variable {Adj : D → D → Prop} {a γ τ Δ : ℝ} {Γ : D → ι → ℝ}
  {ĉ : D → Fin (L + 1) → ℝ} {I : D → Fin (L + 1) → Finset ι}

/-- The upper index `⌈8 (Γ x j - 2γ)⌉₊`: every level containing `j` is at least this. -/
noncomputable def upIdx (γ : ℝ) (Γ : D → ι → ℝ) (x : D) (j : ι) : ℕ := ⌈8 * (Γ x j - 2 * γ)⌉₊

/-- The lower index `⌈8 (Γ x j + 2γ)⌉₊`: every level at least this contains `j`. -/
noncomputable def loIdx (γ : ℝ) (Γ : D → ι → ℝ) (x : D) (j : ι) : ℕ := ⌈8 * (Γ x j + 2 * γ)⌉₊

namespace LevelHyp

variable (h : LevelHyp Adj L a γ τ Δ Γ ĉ I)
include h

omit [DecidableEq ι] in
lemma upIdx_le (x : D) (j : ι) : upIdx γ Γ x j ≤ L := by
  refine Nat.ceil_le.mpr ?_
  have := h.score_le x j
  have := h.γ_nonneg
  linarith

lemma levelsOf_subset_tail (x : D) (j : ι) :
    levelsOf I x j ⊆ tailLevels L (upIdx γ Γ x j) := by
  intro l hl
  simp only [levelsOf, tailLevels, mem_filter, mem_univ, true_and] at hl ⊢
  refine Nat.ceil_le.mpr ?_
  have := h.sub_hi x l j hl
  linarith

lemma tail_subset_levelsOf (x : D) (j : ι) :
    tailLevels L (min (loIdx γ Γ x j) L) ⊆ levelsOf I x j := by
  intro l hl
  simp only [levelsOf, tailLevels, mem_filter, mem_univ, true_and] at hl ⊢
  by_cases hlo : loIdx γ Γ x j ≤ L
  · rw [min_eq_left hlo] at hl
    refine h.sub_lo x l j ?_
    have := Nat.ceil_le.mp hl
    linarith
  · rw [min_eq_right (by omega)] at hl
    have hlast : l = Fin.last L := Fin.ext (by have := l.isLt; simp; omega)
    rw [hlast, h.top x]
    exact mem_univ j

omit [DecidableEq ι] in
lemma levelWeight_nonneg' (l : ℕ) : 0 ≤ levelWeight a L l :=
  levelWeight_nonneg h.a_pos.le L l

/-- The exact level sum over the levels containing `j` is at most `e^{-a ⌈8(Γ - 2γ)⌉₊/8}`. -/
lemma sum_levels_le (x : D) (j : ι) :
    ∑ l ∈ levelsOf I x j, levelWeight a L l ≤ Real.exp (-(a * (upIdx γ Γ x j : ℕ) / 8)) := by
  rw [← sum_tail_levelWeight a (h.upIdx_le x j)]
  exact sum_le_sum_of_subset_of_nonneg (h.levelsOf_subset_tail x j)
    fun l _ _ => h.levelWeight_nonneg' l

/-- The exact level sum over the levels containing `j` is at least
`e^{-a min(⌈8(Γ + 2γ)⌉₊, L)/8}`. -/
lemma le_sum_levels (x : D) (j : ι) :
    Real.exp (-(a * (min (loIdx γ Γ x j) L : ℕ) / 8)) ≤
      ∑ l ∈ levelsOf I x j, levelWeight a L l := by
  rw [← sum_tail_levelWeight a (min_le_right _ L)]
  exact sum_le_sum_of_subset_of_nonneg (h.tail_subset_levelsOf x j)
    fun l _ _ => h.levelWeight_nonneg' l

lemma implWeight_le_sum (x : D) (j : ι) :
    implWeight ĉ I x j ≤ Real.exp τ * ∑ l ∈ levelsOf I x j, levelWeight a L l := by
  rw [implWeight, mul_sum]
  exact sum_le_sum fun l _ => h.weight_hi x l

lemma sum_le_implWeight (x : D) (j : ι) :
    Real.exp (-τ) * ∑ l ∈ levelsOf I x j, levelWeight a L l ≤ implWeight ĉ I x j := by
  rw [implWeight, mul_sum]
  exact sum_le_sum fun l _ => h.weight_lo x l

/-- Upper bound with a natural exponent. -/
lemma implWeight_le_nat (x : D) (j : ι) :
    implWeight ĉ I x j ≤ Real.exp τ * Real.exp (-(a * (upIdx γ Γ x j : ℕ) / 8)) :=
  (h.implWeight_le_sum x j).trans
    (mul_le_mul_of_nonneg_left (h.sum_levels_le x j) (Real.exp_pos τ).le)

/-- Lower bound with a natural exponent. -/
lemma nat_le_implWeight (x : D) (j : ι) :
    Real.exp (-τ) * Real.exp (-(a * (min (loIdx γ Γ x j) L : ℕ) / 8)) ≤ implWeight ĉ I x j :=
  (mul_le_mul_of_nonneg_left (h.le_sum_levels x j) (Real.exp_pos _).le).trans
    (h.sum_le_implWeight x j)

/-- Positivity of the implemented weight (the top level contains every index). -/
theorem implWeight_pos (x : D) (j : ι) : 0 < implWeight ĉ I x j :=
  lt_of_lt_of_le (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (h.nat_le_implWeight x j)

/-- `w x j ≤ e^{τ + 2aγ} e^{-a Γ x j}`. -/
theorem implWeight_le_exp (x : D) (j : ι) :
    implWeight ĉ I x j ≤ Real.exp (τ + 2 * a * γ) * Real.exp (-(a * Γ x j)) := by
  refine (h.implWeight_le_nat x j).trans ?_
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hc : 8 * (Γ x j - 2 * γ) ≤ ((upIdx γ Γ x j : ℕ) : ℝ) := Nat.le_ceil _
  have := mul_le_mul_of_nonneg_left hc h.a_pos.le
  linarith

/-- `e^{-(τ + a(2γ + 1/8))} e^{-a Γ x j} ≤ w x j`. -/
theorem exp_le_implWeight (x : D) (j : ι) :
    Real.exp (-(τ + a * (2 * γ + 1 / 8))) * Real.exp (-(a * Γ x j)) ≤ implWeight ĉ I x j := by
  refine le_trans ?_ (h.nat_le_implWeight x j)
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h0 : 0 ≤ 8 * (Γ x j + 2 * γ) := by
    have := h.score_nonneg x j
    have := h.γ_nonneg
    linarith
  have hc : ((loIdx γ Γ x j : ℕ) : ℝ) < 8 * (Γ x j + 2 * γ) + 1 := Nat.ceil_lt_add_one h0
  have hmin : ((min (loIdx γ Γ x j) L : ℕ) : ℝ) ≤ ((loIdx γ Γ x j : ℕ) : ℝ) := by
    exact_mod_cast min_le_left _ _
  have := mul_le_mul_of_nonneg_left (hmin.trans hc.le) h.a_pos.le
  linarith

omit [Fintype ι] [DecidableEq ι] h in
/-- The key step of the privacy proof: `⌈8(Γ' + 2γ)⌉₊ ≤ ⌈8(Γ - 2γ)⌉₊ + ⌈8(Δ + 4γ)⌉₊`
when `Γ' ≤ Γ + Δ`. -/
lemma loIdx_le_upIdx_add (x y : D) (j : ι) (hxy : |Γ x j - Γ y j| ≤ Δ) :
    loIdx γ Γ y j ≤ upIdx γ Γ x j + ⌈8 * (Δ + 4 * γ)⌉₊ := by
  refine Nat.ceil_le.mpr ?_
  have h1 : 8 * (Γ x j - 2 * γ) ≤ ((upIdx γ Γ x j : ℕ) : ℝ) := Nat.le_ceil _
  have h2 : 8 * (Δ + 4 * γ) ≤ ((⌈8 * (Δ + 4 * γ)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have h3 := (abs_le.mp hxy).1
  push_cast
  linarith

/-- Pointwise weight ratio: if the scores of `x` and `y` differ by at most `Δ` at every index,
then `w x j ≤ e^{2τ + a r/8} w y j` with `r = ⌈8(Δ + 4γ)⌉₊`. -/
theorem implWeight_le_of_close (x y : D) (hxy : ∀ j, |Γ x j - Γ y j| ≤ Δ) (j : ι) :
    implWeight ĉ I x j ≤
      Real.exp (2 * τ + a * (⌈8 * (Δ + 4 * γ)⌉₊ : ℕ) / 8) * implWeight ĉ I y j := by
  set r : ℕ := ⌈8 * (Δ + 4 * γ)⌉₊
  set m : ℕ := min (loIdx γ Γ y j) L
  have hm : (m : ℝ) ≤ (upIdx γ Γ x j : ℕ) + (r : ℝ) := by
    have : m ≤ upIdx γ Γ x j + r :=
      (min_le_left _ _).trans (loIdx_le_upIdx_add x y j (hxy j))
    exact_mod_cast this
  have key : Real.exp τ * Real.exp (-(a * (upIdx γ Γ x j : ℕ) / 8)) ≤
      Real.exp (2 * τ + a * r / 8) * (Real.exp (-τ) * Real.exp (-(a * m / 8))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left hm h.a_pos.le
    linarith
  exact (h.implWeight_le_nat x j).trans (key.trans
    (mul_le_mul_of_nonneg_left (h.nat_le_implWeight y j) (Real.exp_pos _).le))

end LevelHyp

/-! ### Normalization -/

omit [DecidableEq ι] in
/-- If `A e ≤ u ≤ B e` pointwise with `A > 0` and `e > 0`, then the normalized `u` is at most
`B/A` times the normalized `e`. -/
lemma normalize_le_of_sandwich [Nonempty ι] (u e : ι → ℝ) {A B : ℝ} (hA : 0 < A)
    (he : ∀ j, 0 < e j) (hlo : ∀ j, A * e j ≤ u j) (hhi : ∀ j, u j ≤ B * e j) (j : ι) :
    u j / ∑ j', u j' ≤ B / A * (e j / ∑ j', e j') := by
  have hE : 0 < ∑ j', e j' := sum_pos (fun j _ => he j) univ_nonempty
  have hU : A * ∑ j', e j' ≤ ∑ j', u j' := by
    rw [mul_sum]
    exact sum_le_sum fun j _ => hlo j
  have hUpos : 0 < ∑ j', u j' := lt_of_lt_of_le (mul_pos hA hE) hU
  rw [div_le_iff₀ hUpos]
  calc u j ≤ B * e j := hhi j
    _ = B / A * (e j / ∑ j', e j') * (A * ∑ j', e j') := by
      field_simp
    _ ≤ B / A * (e j / ∑ j', e j') * ∑ j', u j' := by
      refine mul_le_mul_of_nonneg_left hU ?_
      have hB : 0 ≤ B := by
        have := (hlo j).trans (hhi j)
        have := he j
        nlinarith [mul_pos hA (he j)]
      exact mul_nonneg (div_nonneg hB hA.le) (div_nonneg (he j).le hE.le)

omit [DecidableEq ι] in
/-- If `A e ≤ u ≤ B e` pointwise with `A > 0` and `e > 0`, then the normalized `u` is at least
`A/B` times the normalized `e`. -/
lemma le_normalize_of_sandwich [Nonempty ι] (u e : ι → ℝ) {A B : ℝ} (hA : 0 < A)
    (he : ∀ j, 0 < e j) (hlo : ∀ j, A * e j ≤ u j) (hhi : ∀ j, u j ≤ B * e j) (j : ι) :
    A / B * (e j / ∑ j', e j') ≤ u j / ∑ j', u j' := by
  have hE : 0 < ∑ j', e j' := sum_pos (fun j _ => he j) univ_nonempty
  have hB : 0 < B := by
    have := (hlo j).trans (hhi j)
    have h1 := he j
    nlinarith [mul_pos hA (he j)]
  have hU : ∑ j', u j' ≤ B * ∑ j', e j' := by
    rw [mul_sum]
    exact sum_le_sum fun j _ => hhi j
  have hUpos : 0 < ∑ j', u j' := lt_of_lt_of_le (mul_pos hA (he j))
    ((hlo j).trans (single_le_sum (fun i _ => (mul_pos hA (he i)).le.trans (hlo i))
      (mem_univ j)))
  rw [le_div_iff₀ hUpos]
  calc A / B * (e j / ∑ j', e j') * ∑ j', u j'
      ≤ A / B * (e j / ∑ j', e j') * (B * ∑ j', e j') := by
        refine mul_le_mul_of_nonneg_left hU ?_
        exact mul_nonneg (div_nonneg hA.le hB.le) (div_nonneg (he j).le hE.le)
    _ = A * e j := by
      field_simp
    _ ≤ u j := hlo j

/-! ### The law -/

namespace LevelHyp

variable (h : LevelHyp Adj L a γ τ Δ Γ ĉ I)
include h

theorem implProb_nonneg (x : D) (j : ι) : 0 ≤ implProb ĉ I x j :=
  div_nonneg (h.implWeight_pos x j).le (sum_nonneg fun j _ => (h.implWeight_pos x j).le)

theorem sum_implProb [Nonempty ι] (x : D) : ∑ j, implProb ĉ I x j = 1 := by
  have hpos : 0 < ∑ j', implWeight ĉ I x j' :=
    sum_pos (fun j _ => h.implWeight_pos x j) univ_nonempty
  simp only [implProb]
  rw [← sum_div, div_self hpos.ne']

omit h in
/-- The normalizer is `∑_l ĉ x l |I x l|`. -/
theorem sum_implWeight (x : D) :
    ∑ j, implWeight ĉ I x j = ∑ l, ĉ x l * (I x l).card := by
  simp only [implWeight, levelsOf, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_comm]

omit h in
/-- The implemented law is the mixture: level `l` with probability `ĉ x l |I x l| / Z`, then a
uniform index of `I x l`. -/
theorem implProb_eq_mixture (x : D) (j : ι) :
    implProb ĉ I x j =
      ∑ l, (ĉ x l * (I x l).card / ∑ j', implWeight ĉ I x j') *
        (if j ∈ I x l then ((I x l).card : ℝ)⁻¹ else 0) := by
  rw [implProb, implWeight, levelsOf, sum_filter, sum_div]
  refine sum_congr rfl fun l _ => ?_
  split_ifs with hj
  · have hc : ((I x l).card : ℝ) ≠ 0 := by
      exact_mod_cast (card_pos.mpr ⟨j, hj⟩).ne'
    field_simp
  · simp

end LevelHyp

/-- The implemented law as a `PMF`. -/
noncomputable def implLaw [Nonempty ι] {Adj : D → D → Prop} {a γ τ Δ : ℝ} {Γ : D → ι → ℝ}
    {ĉ : D → Fin (L + 1) → ℝ} {I : D → Fin (L + 1) → Finset ι}
    (h : LevelHyp Adj L a γ τ Δ Γ ĉ I) (x : D) : PMF ι :=
  PMF.ofFintype (fun j => ENNReal.ofReal (implProb ĉ I x j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => h.implProb_nonneg x j, h.sum_implProb x,
      ENNReal.ofReal_one])

lemma implLaw_apply [Nonempty ι] (h : LevelHyp Adj L a γ τ Δ Γ ĉ I) (x : D) (j : ι) :
    implLaw h x j = ENNReal.ofReal (implProb ĉ I x j) := rfl

namespace LevelHyp

variable [Nonempty ι] (h : LevelHyp Adj L a γ τ Δ Γ ĉ I)
include h

/-- Pointwise privacy: with `r = ⌈8(Δ + 4γ)⌉₊`, `P x j ≤ e^{a r/4 + 4τ} P x' j` when
`Adj x x'`. -/
theorem implProb_le_of_adj {x x' : D} (hadj : Adj x x') (j : ι) :
    implProb ĉ I x j ≤
      Real.exp (a * (⌈8 * (Δ + 4 * γ)⌉₊ : ℕ) / 4 + 4 * τ) * implProb ĉ I x' j := by
  set r : ℕ := ⌈8 * (Δ + 4 * γ)⌉₊
  set c : ℝ := 2 * τ + a * r / 8
  have hxy : ∀ j, |Γ x j - Γ x' j| ≤ Δ := h.sens x x' hadj
  have hyx : ∀ j, |Γ x' j - Γ x j| ≤ Δ := fun j => by rw [abs_sub_comm]; exact hxy j
  have hlo : ∀ j, Real.exp (-c) * implWeight ĉ I x' j ≤ implWeight ĉ I x j := by
    intro j
    have := h.implWeight_le_of_close x' x hyx j
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    exact this
  have hhi : ∀ j, implWeight ĉ I x j ≤ Real.exp c * implWeight ĉ I x' j :=
    h.implWeight_le_of_close x x' hxy
  have := normalize_le_of_sandwich (implWeight ĉ I x) (implWeight ĉ I x') (Real.exp_pos (-c))
    (h.implWeight_pos x') hlo hhi j
  rw [← Real.exp_sub] at this
  have hexp : c - -c = a * r / 4 + 4 * τ := by
    simp only [c]
    ring
  rw [hexp] at this
  exact this

/-- **Privacy.** With `r = ⌈8(Δ + 4γ)⌉₊`, the implemented law is
`(a r/4 + 4τ, 0)`-differentially private. -/
theorem implLaw_dp :
    Cslib.Privacy.DifferentiallyPrivate Adj (fun x => implLaw h x)
      (a * (⌈8 * (Δ + 4 * γ)⌉₊ : ℕ) / 4 + 4 * τ) 0 := by
  rw [Cslib.Privacy.DifferentiallyPrivate.iff_apply_le]
  intro x x' hadj j
  rw [implLaw_apply, implLaw_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (h.implProb_le_of_adj hadj j)

/-- **Accuracy, upper bound.** With `κ = 2τ + a(4γ + 1/8)`,
`P x j ≤ e^{κ} e^{-a Γ x j} / ∑_{j'} e^{-a Γ x j'}`. -/
theorem implProb_le_exact (x : D) (j : ι) :
    implProb ĉ I x j ≤ Real.exp (2 * τ + a * (4 * γ + 1 / 8)) * exactProb a Γ x j := by
  have := normalize_le_of_sandwich (implWeight ĉ I x) (fun j => Real.exp (-(a * Γ x j)))
    (Real.exp_pos (-(τ + a * (2 * γ + 1 / 8)))) (fun j => Real.exp_pos _)
    (h.exp_le_implWeight x) (h.implWeight_le_exp x) j
  rw [← Real.exp_sub] at this
  have hexp : τ + 2 * a * γ - -(τ + a * (2 * γ + 1 / 8)) = 2 * τ + a * (4 * γ + 1 / 8) := by
    ring
  rw [hexp] at this
  exact this

/-- **Accuracy, lower bound.** With `κ = 2τ + a(4γ + 1/8)`,
`e^{-κ} e^{-a Γ x j} / ∑_{j'} e^{-a Γ x j'} ≤ P x j`. -/
theorem exact_le_implProb (x : D) (j : ι) :
    Real.exp (-(2 * τ + a * (4 * γ + 1 / 8))) * exactProb a Γ x j ≤ implProb ĉ I x j := by
  have := le_normalize_of_sandwich (implWeight ĉ I x) (fun j => Real.exp (-(a * Γ x j)))
    (Real.exp_pos (-(τ + a * (2 * γ + 1 / 8)))) (fun j => Real.exp_pos _)
    (h.exp_le_implWeight x) (h.implWeight_le_exp x) j
  rw [← Real.exp_sub] at this
  have hexp : -(τ + a * (2 * γ + 1 / 8)) - (τ + 2 * a * γ) = -(2 * τ + a * (4 * γ + 1 / 8)) := by
    ring
  rw [hexp] at this
  exact this

end LevelHyp

end Setting

end SparseMean.Bit
