import Solutions.PolyEvalArithmetic
import Solutions.KSAlgorithmLaw

set_option autoImplicit false

/-! Arithmetic and absolute-error bounds for the A.30 coin parameters. -/

namespace PurePrivacy1694.PolyEval

open PolyComputable PolyRational

/-- Error propagation through the probability quotient, using a positive lower
bound on its computed denominator and the fact that the target is at most one. -/
theorem probability_div_error {a d A D : ℝ} (hd : 0 < d) (hD : D ≠ 0)
    (hprob : A / D ∈ Set.Icc (0 : ℝ) 1) :
    |a / d - A / D| ≤ (|a - A| + |d - D|) / d := by
  rw [show a / d - A / D = ((a - A) - (A / D) * (d - D)) / d by field_simp [hd.ne', hD]; ring]
  rw [abs_div, abs_of_pos hd]
  apply div_le_div_of_nonneg_right _ hd.le
  refine (abs_sub_le (a - A) 0 ((A / D) * (d - D))).trans ?_
  rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg hprob.1]
  exact add_le_add (le_refl _) (mul_le_of_le_one_left (abs_nonneg _) hprob.2)

/-- Evaluate equation (A.46) using a rational approximation to `√n`. -/
def roundingCenter (x : ℚ × ℚ × ℚ) : ℚ :=
  (1 + max (-1) (min 1 (x.1 * x.2.1 / x.2.2))) / 2

private abbrev roundCodec := citedCodec.prod (citedCodec.prod citedCodec)

/-- The rational part of a rounding coin uses only a bounded number of rational operations. -/
theorem poly_roundingCenter : PolyComputable roundCodec citedCodec roundingCenter := by
  have h1 : PolyComputable roundCodec citedCodec Prod.fst := fst
  have h2 : PolyComputable roundCodec citedCodec (fun p => p.2.1) := fst.comp snd
  have h3 : PolyComputable roundCodec citedCodec (fun p => p.2.2) := snd.comp snd
  have hp := poly_rat_mul.comp (h1.pair h2)
  have hx := poly_rat_div.comp (hp.pair h3)
  have hc : PolyComputable roundCodec citedCodec (fun p => max (-1) (min 1 (p.1 * p.2.1 / p.2.2))) :=
    (poly_ratClamp (-1) 1).comp hx
  have hone : PolyComputable roundCodec citedCodec (fun _ => (1 : ℚ)) := const 1
  have htwo : PolyComputable roundCodec citedCodec (fun _ => (2 : ℚ)) := const 2
  have hs := poly_rat_add.comp (hone.pair hc)
  exact poly_rat_div.comp (hs.pair htwo)

/-- Absolute error of the rational rounding center against the original probability in
the `rProbW` and `rProbRef` hypotheses. -/
theorem roundingCenter_error {n : ℕ} (y : Cited.E n) (i : Fin n) (r x M : ℚ)
    (hx : (x : ℝ) = y i) :
    |(roundingCenter (r, x, M) : ℝ) - KSWalkSim.roundProb (M : ℝ) y i| ≤
      |(r : ℝ) - √(n : ℝ)| * |(x : ℝ) / (M : ℝ)| / 2 := by
  simp only [roundingCenter, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat, Rat.cast_one,
    Rat.cast_max, Rat.cast_min, Rat.cast_neg, Rat.cast_mul, KSWalkSim.roundProb, KS1694Rounding.clip, ← hx]
  change |(1 + KS1694Rounding.clip ((r : ℝ) * (x : ℝ) / (M : ℝ))) / 2 -
    (1 + KS1694Rounding.clip (√(n : ℝ) * (x : ℝ) / (M : ℝ))) / 2| ≤ _
  rw [← sub_div, add_sub_add_left_eq_sub, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (KSWalkSim.clip_sub_le _ _).trans
  rw [show (r : ℝ) * (x : ℝ) / (M : ℝ) - √(n : ℝ) * (x : ℝ) / (M : ℝ) =
    ((r : ℝ) - √(n : ℝ)) * ((x : ℝ) / (M : ℝ)) by ring, abs_mul]

end PurePrivacy1694.PolyEval
