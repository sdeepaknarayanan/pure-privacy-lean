import Solutions.PolyEvalRootCost
import Solutions.PolyEvalUnary

set_option autoImplicit false

namespace PurePrivacy1694.PolyEvalRoot

open PolyComputable PolyRational

/-- An automatically scaled interval for the nonnegative rational-input nth root. -/
def nthRootRat (d bits : ℕ) (x : ℚ) : ℚ × ℚ :=
  let e := 2 * sqrtExponent x
  rootInterval d (bits + e) x ((2 : ℚ) ^ e)

/-- Enclose the nth root of every nonnegative rational at width `2^{-bits}`. -/
theorem nthRootRat_spec (d bits : ℕ) (hd : 1 ≤ d) {x : ℚ} (hx : 0 ≤ x) :
    let lu := nthRootRat d bits x
    let ρ := (x : ℝ) ^ (1 / (d : ℝ))
    0 ≤ (lu.1 : ℝ) ∧ (lu.1 : ℝ) ≤ ρ ∧ ρ ≤ (lu.2 : ℝ) ∧
      (lu.2 : ℝ) - (lu.1 : ℝ) = 1 / (2 : ℝ) ^ bits := by
  let e := 2 * sqrtExponent x
  let U := (2 : ℝ) ^ e
  let ρ := (x : ℝ) ^ (1 / (d : ℝ))
  have hx0 : 0 ≤ (x : ℝ) := by exact_mod_cast hx
  have hρ : 0 ≤ ρ := Real.rpow_nonneg hx0 _
  have hd0 : d ≠ 0 := by omega
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
  have hρx : ρ ^ d = (x : ℝ) := by
    dsimp only [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0, div_mul_cancel₀ _ hdR, Real.rpow_one]
  have hU1 : 1 ≤ U := one_le_pow₀ (by norm_num)
  have hxU : (x : ℝ) ≤ U := by
    have hs := (Real.sqrt_le_iff.mp (sqrt_le_two_pow_exponent x)).2
    change (x : ℝ) ≤ (2 : ℝ) ^ (2 * sqrtExponent x)
    rw [mul_comm 2 (sqrtExponent x), pow_mul]
    exact hs
  have hρU : ρ ≤ U := by
    by_contra! h
    have hu := pow_le_pow_right₀ hU1 hd
    rw [pow_one] at hu
    have hl := pow_lt_pow_left₀ h (zero_le_one.trans hU1) hd0
    rw [hρx] at hl
    exact not_lt_of_ge hxU (hu.trans_lt hl)
  have hcast : ρ ≤ (((2 : ℚ) ^ e : ℚ) : ℝ) := by
    simpa only [Rat.cast_pow, Rat.cast_ofNat] using hρU
  have h := rootInterval_spec (d := d) hd0 (bits + e) x ((2 : ℚ) ^ e) hρ hcast hρx
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans ?_⟩
  push_cast
  rw [pow_add]
  have hp : (2 : ℝ) ^ e ≠ 0 := by positivity
  field_simp [hp]

/-- The precision and degree are unary, and the rational encoding supplies the magnitude. -/
theorem poly_nthRootRat :
    PolyComputable (Codec.bits.prod (Codec.bits.prod citedCodec)) intervalCodec
      (fun p : List Bool × List Bool × ℚ => nthRootRat p.2.1.length p.1.length p.2.2) := by
  let c := Codec.bits.prod (Codec.bits.prod citedCodec)
  have x : PolyComputable c citedCodec (fun p => p.2.2) := snd.comp snd
  have raw : PolyComputable citedCodec Codec.bits (fun r => citedCodec.encode r) :=
    ⟨_, PolyBit.id, fun _ => rfl⟩
  have e := (PolyEval.poly_precisionWord 2 0).comp (raw.comp x)
  have width := PolyEval.poly_concatUnary.comp (fst.pair e)
  have upper := PolyEval.poly_twoPowUnary.comp e
  have init := width.pair ((fst.comp snd).pair (x.pair upper))
  exact (poly_rootInterval.comp init).congr fun p => by
    simp [nthRootRat, sqrtExponent]

end PurePrivacy1694.PolyEvalRoot
