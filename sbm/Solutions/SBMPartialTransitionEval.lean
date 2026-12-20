import Solutions.PolyEvalExpCost

set_option autoImplicit false

open PurePrivacy1694.PolyEval PurePrivacy1694.PolyRational PurePrivacy1694.PolyComputable

namespace PurePrivacy1694.SBMPartial

private def scaleProbability (proposal ratio e : ℚ) : ℚ :=
  proposal * min 1 (max 0 (ratio * e))

/-- A certified lower approximation to `proposal * min(1, ratio * exp x)`.
The input `x₀` is a rational lower enclosure for the exponent. -/
def transitionLower (precision : ℕ) (proposal ratio x₀ : ℚ) : ℚ :=
  scaleProbability proposal ratio (expBounds 1 precision x₀).1

private theorem exp_error_le {x y : ℝ} (hxy : y ≤ x) (hx : x ≤ 1) :
    Real.exp x - Real.exp y ≤ 3 * (x - y) := by
  calc
    Real.exp x - Real.exp y = Real.exp x * (1 - Real.exp (y - x)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, show x + (y - x) = y by ring]
    _ ≤ Real.exp x * (x - y) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      linarith only [Real.add_one_le_exp (y - x)]
    _ ≤ 3 * (x - y) :=
      mul_le_mul_of_nonneg_right
        ((Real.exp_le_exp.mpr hx).trans Real.exp_one_lt_three.le) (sub_nonneg.mpr hxy)

private theorem min_sub_min_le {a b : ℝ} (h : a ≤ b) :
    min 1 b - min 1 a ≤ b - a := by
  rcases le_total 1 a with ha | ha
  · rw [min_eq_left ha, min_eq_left (ha.trans h), sub_self]
    exact sub_nonneg.mpr h
  · rw [min_eq_right ha]
    exact sub_le_sub_right (min_le_right _ _) _

/-- The loss comes only from the lower score enclosure and the rational
Taylor precision. The clipping cannot increase either loss. -/
theorem transitionLower_bounds (precision : ℕ) (proposal ratio x₀ : ℚ) (x : ℝ)
    (hp : 0 ≤ proposal) (hr : 0 ≤ ratio) (hx₀ : |(x₀ : ℝ)| ≤ 1)
    (hlo : (x₀ : ℝ) ≤ x) (hx : x ≤ 1) :
    let p := (proposal : ℝ) * min 1 ((ratio : ℝ) * Real.exp x)
    let u := (transitionLower precision proposal ratio x₀ : ℝ)
    0 ≤ u ∧ u ≤ p ∧
      p - u ≤ (proposal : ℝ) * (ratio : ℝ) *
        (3 * (x - (x₀ : ℝ)) + 1 / (2 : ℝ) ^ precision) := by
  have hpR : (0 : ℝ) ≤ proposal := by exact_mod_cast hp
  have hrR : (0 : ℝ) ≤ ratio := by exact_mod_cast hr
  let e₀ : ℝ := (expBounds 1 precision x₀).1
  have hE := expBounds_correct 1 precision (x := x₀) (by simpa using hx₀)
  have hElo : e₀ ≤ Real.exp (x₀ : ℝ) := hE.1
  have hEerr : Real.exp (x₀ : ℝ) - e₀ ≤ 1 / (2 : ℝ) ^ precision := by
    linarith only [hE.2.1, hE.2.2]
  let b : ℝ := (ratio : ℝ) * Real.exp x
  let a : ℝ := (ratio : ℝ) * e₀
  have ha : a ≤ b := mul_le_mul_of_nonneg_left (hElo.trans (Real.exp_le_exp.mpr hlo)) hrR
  have hb : 0 ≤ b := mul_nonneg hrR (Real.exp_pos _).le
  have hab : max 0 a ≤ b := max_le hb ha
  change 0 ≤ (transitionLower precision proposal ratio x₀ : ℝ) ∧ _
  unfold transitionLower scaleProbability
  push_cast
  change (0 ≤ (proposal : ℝ) * min 1 (max 0 a)) ∧
    ((proposal : ℝ) * min 1 (max 0 a)) ≤ ((proposal : ℝ) * min 1 b) ∧ _
  refine ⟨mul_nonneg hpR (le_min zero_le_one (le_max_left _ _)),
    mul_le_mul_of_nonneg_left (min_le_min_left _ hab) hpR, ?_⟩
  change (proposal : ℝ) * min 1 b - (proposal : ℝ) * min 1 (max 0 a) ≤ _
  have hv :=
    (min_sub_min_le hab).trans (sub_le_sub_left (le_max_right (0 : ℝ) a) b)
  have herr : Real.exp x - e₀ ≤
      3 * (x - (x₀ : ℝ)) + 1 / (2 : ℝ) ^ precision := by
    linarith only [exp_error_le hlo hx, hEerr]
  calc
    _ = (proposal : ℝ) * (min 1 b - min 1 (max 0 a)) := by ring
    _ ≤ (proposal : ℝ) * (b - a) := mul_le_mul_of_nonneg_left hv hpR
    _ = (proposal : ℝ) * (ratio : ℝ) * (Real.exp x - e₀) := by dsimp [b, a]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left herr (mul_nonneg hpR hrR)

abbrev TransitionEvalInput := List Bool × ℚ × ℚ × ℚ

abbrev transitionEvalCodec :=
  Codec.bits.prod (citedCodec.prod (citedCodec.prod citedCodec))

private theorem poly_min :
    PolyComputable (citedCodec.prod citedCodec) citedCodec
      (fun p : ℚ × ℚ => min p.1 p.2) := by
  refine (cond poly_rat_le fst snd).congr ?_
  intro p
  by_cases h : p.1 ≤ p.2
  · simp [h, min_eq_left h]
  · simp [h, min_eq_right (le_of_not_ge h)]

private theorem poly_max :
    PolyComputable (citedCodec.prod citedCodec) citedCodec
      (fun p : ℚ × ℚ => max p.1 p.2) := by
  refine (cond poly_rat_le snd fst).congr ?_
  intro p
  by_cases h : p.1 ≤ p.2
  · simp [h, max_eq_right h]
  · simp [h, max_eq_left (le_of_not_ge h)]

private abbrev scalingCodec := citedCodec.prod (citedCodec.prod citedCodec)

private def clampUnit (x : ℚ) : ℚ := min 1 (max 0 x)

private theorem poly_clampUnit : PolyComputable citedCodec citedCodec clampUnit := by
  have zero : PolyComputable citedCodec citedCodec (fun _ => 0) := const 0
  have one : PolyComputable citedCodec citedCodec (fun _ => 1) := const 1
  have same : PolyComputable citedCodec citedCodec (fun x => x) := PolyComputable.id
  have hmax := poly_max.comp (zero.pair same)
  exact (poly_min.comp (one.pair hmax)).congr fun _ => rfl

private theorem poly_scaleProduct : PolyComputable scalingCodec citedCodec
    (fun p : ℚ × ℚ × ℚ => p.2.1 * p.2.2) := poly_rat_mul.comp snd

private theorem poly_scalePair : PolyComputable scalingCodec (citedCodec.prod citedCodec)
    (fun p : ℚ × ℚ × ℚ => (p.1, clampUnit (p.2.1 * p.2.2))) :=
  fst.pair (poly_clampUnit.comp poly_scaleProduct)

private theorem poly_scaleProbability :
    PolyComputable scalingCodec citedCodec
      (fun p : ℚ × ℚ × ℚ => scaleProbability p.1 p.2.1 p.2.2) := by
  exact (poly_rat_mul.comp poly_scalePair).congr (fun _ => rfl)

private theorem poly_transitionArguments :
    PolyComputable transitionEvalCodec expInputCodec
      (fun p : TransitionEvalInput => ([true], p.1, p.2.2.2)) := by
  have prec : PolyComputable transitionEvalCodec Codec.bits (fun p => p.1) := fst
  have hx : PolyComputable transitionEvalCodec citedCodec (fun p => p.2.2.2) := snd.comp (snd.comp snd)
  exact (const [true]).pair (prec.pair hx)

private theorem poly_transitionExp :
    PolyComputable transitionEvalCodec citedCodec
      (fun p : TransitionEvalInput => (expBounds 1 p.1.length p.2.2.2).1) := by
  exact (fst.comp (poly_expBounds.comp poly_transitionArguments)).congr (fun _ => rfl)

/-- Certified transition lower endpoints can be produced in polynomial bit time. -/
theorem poly_transitionLower :
    PolyComputable transitionEvalCodec citedCodec (fun p : TransitionEvalInput =>
      transitionLower p.1.length p.2.1 p.2.2.1 p.2.2.2) := by
  have hp : PolyComputable transitionEvalCodec citedCodec (fun p => p.2.1) := fst.comp snd
  have hr : PolyComputable transitionEvalCodec citedCodec (fun p => p.2.2.1) := fst.comp (snd.comp snd)
  exact (poly_scaleProbability.comp (hp.pair (hr.pair poly_transitionExp))).congr (fun _ => rfl)

end PurePrivacy1694.SBMPartial
