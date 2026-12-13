import Solutions.PolyEvalLogPi

set_option autoImplicit false

/-! The Gaussian log normalizer in the paper's A.28 estimate. -/

namespace PurePrivacy1694.PolyEval

open PolyComputable PolyRational

/-- Evaluate the log normalizer for positive dimension and rational Gaussian scale. -/
def gaussianLogCenter (k n : ℕ) (σ : ℚ) : ℚ :=
  let g := k + n
  (n : ℚ) / 2 * ((logBounds g ((n : ℚ) / (2 * σ ^ 2))).1 - logPiCenter g)

theorem gaussianLogCenter_error (k n : ℕ) (hn : 0 < n) (σ : ℚ) (hσ : 0 < σ) :
    |(gaussianLogCenter k n σ : ℝ) -
      (n : ℝ) / 2 * Real.log ((n : ℝ) / (2 * Real.pi * (σ : ℝ) ^ 2))| ≤
      1 / (2 : ℝ) ^ k := by
  let g := k + n
  let u : ℚ := (n : ℚ) / (2 * σ ^ 2)
  have hu : 0 < u := by unfold u; positivity
  have he := logBounds_lower_error g hu
  have hp := logPiCenter_error g
  have hlog : Real.log (u : ℝ) - Real.log Real.pi =
      Real.log ((n : ℝ) / (2 * Real.pi * (σ : ℝ) ^ 2)) := by
    rw [← Real.log_div (by exact_mod_cast hu.ne') Real.pi_pos.ne']
    congr 1
    simp only [u, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_pow]
    rw [div_div, mul_right_comm]
  rw [← hlog]
  change |(((n : ℚ) / 2 * ((logBounds g u).1 - logPiCenter g) : ℚ) : ℝ) -
      (n : ℝ) / 2 * (Real.log (u : ℝ) - Real.log Real.pi)| ≤ _
  push_cast
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) / 2)]
  have hinner : |((logBounds g u).1 : ℝ) - (logPiCenter g : ℝ) -
      (Real.log (u : ℝ) - Real.log Real.pi)| ≤ 2 * (1 / (2 : ℝ) ^ g) := by
    let x := ((logBounds g u).1 : ℝ) - Real.log (u : ℝ)
    let y := (logPiCenter g : ℝ) - Real.log Real.pi
    rw [show ((logBounds g u).1 : ℝ) - (logPiCenter g : ℝ) -
      (Real.log (u : ℝ) - Real.log Real.pi) = x - y by unfold x y; ring]
    have h := (abs_sub_le x 0 y).trans
      (show |x - 0| + |0 - y| ≤ 1 / (2 : ℝ) ^ g + 1 / (2 : ℝ) ^ g by
        simpa only [sub_zero, zero_sub, abs_neg] using add_le_add he hp)
    linarith
  calc
    _ ≤ (n : ℝ) / 2 * (2 * (1 / (2 : ℝ) ^ g)) :=
      mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = (n : ℝ) / (2 : ℝ) ^ g := by ring
    _ ≤ (2 : ℝ) ^ n / (2 : ℝ) ^ g := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (show n < 2 ^ n from Nat.lt_two_pow_self).le
    _ = _ := by
      rw [show g = k + n by rfl, pow_add]
      field_simp

private abbrev gaussianCodec := Codec.bits.prod (Codec.bits.prod citedCodec)

theorem poly_gaussianLogCenter : PolyComputable gaussianCodec citedCodec
    (fun p => gaussianLogCenter p.1.length p.2.1.length p.2.2) := by
  have k : PolyComputable gaussianCodec Codec.bits (fun p => p.1) := fst
  have n : PolyComputable gaussianCodec Codec.bits (fun p => p.2.1) := fst.comp snd
  have σ : PolyComputable gaussianCodec citedCodec (fun p => p.2.2) := snd.comp snd
  have g := poly_concatUnary.comp (k.pair n)
  have m := poly_natRat.comp (poly_unaryLength.comp n)
  have σ₂ := poly_rat_mul.comp (σ.pair σ)
  have two : PolyComputable gaussianCodec citedCodec (fun _ => (2 : ℚ)) := const 2
  have den := poly_rat_mul.comp (two.pair σ₂)
  have v := poly_rat_div.comp (m.pair den)
  have e := fst.comp (poly_logBounds.comp (g.pair v))
  have d := poly_rat_sub.comp (e.pair (poly_logPiCenter.comp g))
  have scale := poly_rat_div.comp (m.pair two)
  exact (poly_rat_mul.comp (scale.pair d)).congr fun p => by simp [gaussianLogCenter, pow_two]

end PurePrivacy1694.PolyEval
