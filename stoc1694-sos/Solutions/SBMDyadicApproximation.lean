module

public import Solutions.SBMFiniteWalk
public import Mathlib

@[expose] public section

set_option autoImplicit false

/-!
The downward dyadic rounding and self-loop remainder used in submitted Lemma A.16
(printed p.213). The input is a certified rational lower endpoint. Constructing
that endpoint by the score oracle and rational exponential evaluation is a separate
obligation. These theorems do not assign a machine cost to rational arithmetic.
-/

namespace PurePrivacy1694.SBM

/-- Executable integer numerator of the clipped, downward-rounded probability. -/
def dyadicCount (q : ℕ) (lower : ℚ) : ℕ :=
  ⌊(2 ^ q : ℚ) * max 0 lower⌋₊

/-- Rational probability represented by `dyadicCount`. -/
def dyadicProbability (q : ℕ) (lower : ℚ) : ℚ :=
  (dyadicCount q lower : ℚ) / (2 ^ q : ℚ)

theorem dyadicProbability_nonneg (q : ℕ) (lower : ℚ) :
    0 ≤ dyadicProbability q lower := by
  unfold dyadicProbability
  positivity

/-- A lower interval endpoint incurs at most its interval error plus one mesh unit. -/
theorem dyadicProbability_bounds (q : ℕ) (lower : ℚ) (p ζ : ℝ)
    (hp : 0 ≤ p) (hlower : (lower : ℝ) ≤ p) (hwidth : p - lower ≤ ζ) :
    (dyadicProbability q lower : ℝ) ≤ p ∧
      p - (dyadicProbability q lower : ℝ) ≤ ζ + (2 ^ q : ℝ)⁻¹ := by
  have hQ : (0 : ℝ) < 2 ^ q := by positivity
  have hlo := Nat.floor_le (show (0 : ℚ) ≤ (2 ^ q : ℚ) * max 0 lower by positivity)
  have hhi := Nat.lt_floor_add_one ((2 ^ q : ℚ) * max 0 lower)
  have hloR : (dyadicCount q lower : ℝ) ≤ (2 ^ q : ℝ) * max 0 (lower : ℝ) := by
    unfold dyadicCount
    exact_mod_cast hlo
  have hhiR : (2 ^ q : ℝ) * max 0 (lower : ℝ) < (dyadicCount q lower : ℝ) + 1 := by
    unfold dyadicCount
    exact_mod_cast hhi
  have hclip : max 0 (lower : ℝ) ≤ p := max_le hp hlower
  have hround : (dyadicCount q lower : ℝ) / (2 ^ q : ℝ) ≤ p := by
    apply (div_le_iff₀ hQ).mpr
    exact hloR.trans (by nlinarith)
  have hmesh : max 0 (lower : ℝ) -
      (dyadicCount q lower : ℝ) / (2 ^ q : ℝ) ≤ (2 ^ q : ℝ)⁻¹ := by
    apply (mul_le_mul_iff_left₀ hQ).mp
    field_simp
    linarith
  have hleft : (lower : ℝ) ≤ max 0 (lower : ℝ) := le_max_right _ _
  simp only [dyadicProbability, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow,
    Rat.cast_ofNat]
  exact ⟨hround, by linarith⟩

/-- Integer residual mass, assigned to the stay-put option. -/
def transitionCounts {m : ℕ} (q : ℕ) (lower : Fin m → ℚ) : List ℕ :=
  let counts := List.ofFn (fun i => dyadicCount q (lower i))
  counts ++ [2 ^ q - counts.sum]

theorem dyadicCount_sum_le {m : ℕ} (q : ℕ) (lower : Fin m → ℚ)
    (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hlower : ∀ i, (lower i : ℝ) ≤ p i) (hsum : ∑ i, p i ≤ 1) :
    (∑ i, dyadicCount q (lower i)) ≤ 2 ^ q := by
  have hQ : (0 : ℝ) < 2 ^ q := by positivity
  have hpoint (i : Fin m) : (dyadicCount q (lower i) : ℝ) ≤ (2 ^ q : ℝ) * p i := by
    have h := (dyadicProbability_bounds q (lower i) (p i)
      (p i - lower i) (hp i) (hlower i) le_rfl).1
    simp only [dyadicProbability, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow,
      Rat.cast_ofNat] at h
    have := (div_le_iff₀ hQ).mp h
    nlinarith
  have htotal : (∑ i, (dyadicCount q (lower i) : ℝ)) ≤ (2 ^ q : ℝ) := by
    calc
      _ ≤ ∑ i, (2 ^ q : ℝ) * p i := Finset.sum_le_sum fun i _ => hpoint i
      _ = (2 ^ q : ℝ) * ∑ i, p i := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := by nlinarith
  exact_mod_cast htotal

/-- The executable table has exactly the mass required by the fixed-q-bit sampler. -/
theorem transitionCounts_sum {m : ℕ} (q : ℕ) (lower : Fin m → ℚ)
    (p : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hlower : ∀ i, (lower i : ℝ) ≤ p i) (hsum : ∑ i, p i ≤ 1) :
    (transitionCounts q lower).sum = 2 ^ q := by
  have h := dyadicCount_sum_le q lower p hp hlower hsum
  simp only [transitionCounts, List.sum_append, List.sum_cons, List.sum_nil,
    add_zero, List.sum_ofFn]
  omega

/-- The self-loop receives precisely the omitted probability mass. -/
noncomputable def withRemainder {ι : Type*} [Fintype ι] (p : ι → ℝ) : Option ι → ℝ
  | none => 1 - ∑ i, p i
  | some i => p i

theorem withRemainder_sum {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    ∑ i, withRemainder p i = 1 := by
  simp [withRemainder, Fintype.sum_option]

/-- Downward rounding of non-self-loop probabilities makes TV exactly the lost mass. -/
theorem withRemainder_halfL1 {ι : Type*} [Fintype ι] (p r : ι → ℝ)
    (hdown : ∀ i, r i ≤ p i) :
    (∑ i, |withRemainder r i - withRemainder p i|) / 2 = ∑ i, (p i - r i) := by
  have hsum : ∑ i, r i ≤ ∑ i, p i := Finset.sum_le_sum fun i _ => hdown i
  rw [Fintype.sum_option]
  simp only [withRemainder]
  rw [abs_of_nonneg (by linarith : 0 ≤ (1 - ∑ i, r i) - (1 - ∑ i, p i))]
  simp_rw [abs_of_nonpos (sub_nonpos.mpr (hdown _))]
  rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  ring

/-- The exact transition-error estimate in A.16, before substituting its public schedule. -/
theorem rounded_row_halfL1_le {m : ℕ} (q : ℕ) (lower : Fin m → ℚ)
    (p : Fin m → ℝ) (ζ : ℝ) (hp : ∀ i, 0 ≤ p i)
    (hlower : ∀ i, (lower i : ℝ) ≤ p i) (hwidth : ∀ i, p i - lower i ≤ ζ) :
    (∑ i, |withRemainder (fun j => (dyadicProbability q (lower j) : ℝ)) i -
      withRemainder p i|) / 2 ≤ m * (ζ + (2 ^ q : ℝ)⁻¹) := by
  have hb (i : Fin m) := dyadicProbability_bounds q (lower i) (p i) ζ
    (hp i) (hlower i) (hwidth i)
  rw [withRemainder_halfL1 _ _ (fun i => (hb i).1)]
  calc
    _ ≤ ∑ _ : Fin m, (ζ + (2 ^ q : ℝ)⁻¹) :=
      Finset.sum_le_sum fun i _ => (hb i).2
    _ = _ := by simp [mul_add]

end PurePrivacy1694.SBM
