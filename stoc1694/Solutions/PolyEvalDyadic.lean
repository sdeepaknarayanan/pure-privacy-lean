import Solutions.PolyEvalArithmetic
import Solutions.KSAlgorithmLaw

set_option autoImplicit false

/-! Dyadic rounding of rational approximations to probabilities. -/

namespace PurePrivacy1694.PolyEval

open PolyComputable PolyRational KSA37

/-- Clip a rational approximation to the range of a probability. -/
def clipUnit (x : ℚ) : ℚ := max 0 (min 1 x)

/-- Clipping uses two rational comparisons. -/
theorem poly_clipUnit : PolyComputable citedCodec citedCodec clipUnit :=
  poly_ratClamp 0 1

private abbrev approxCodec := Codec.bits.prod citedCodec

private def scaleApprox (p : List Bool × ℚ) : ℚ :=
  (pow2Unary p.1 : ℚ) * clipUnit p.2

private theorem poly_scaleApprox : PolyComputable approxCodec citedCodec scaleApprox := by
  have grid : PolyComputable approxCodec citedCodec (fun p => (pow2Unary p.1 : ℚ)) :=
    poly_natRat.comp (poly_pow2Unary.comp fst)
  exact poly_rat_mul.comp (grid.pair (poly_clipUnit.comp snd))

private def quotient (f : Fraction) : ℕ := f.num / f.den

private theorem poly_quotient : PolyComputable codec Codec.nat quotient := by
  have num : PolyComputable codec Codec.nat Fraction.num := fst.comp snd
  have den : PolyComputable codec Codec.nat Fraction.den := nat_succ.comp (snd.comp snd)
  exact nat_div.comp (num.pair den)

/-- Given a rational probability estimate, clip it and round down on the dyadic grid. -/
def coinNum (p : List Bool × ℚ) : ℕ := quotient (ofRat (scaleApprox p))

/-- Computing the dyadic numerator takes polynomial bit work in the rational input length
and the length of the precision word. -/
theorem poly_coinNum : PolyComputable approxCodec Codec.nat coinNum :=
  poly_quotient.comp (poly_ofRat.comp poly_scaleApprox)

private theorem clipUnit_mem (x : ℚ) : clipUnit x ∈ Set.Icc (0 : ℚ) 1 := by
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem ofRat_positiveValue (q : ℚ) (hq : 0 ≤ q) :
    ((ofRat q).num : ℚ) / (ofRat q).den = q := by
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have h := value_ofRat q
  change (bif decide (q.num < 0) then -((ofRat q).num : ℚ) else ((ofRat q).num : ℚ)) /
    (ofRat q).den = q at h
  simpa [not_lt.mpr hn] using h

private theorem quotient_bounds (q : ℚ) (hq : 0 ≤ q) :
    ((quotient (ofRat q)) : ℚ) ≤ q ∧ q < (quotient (ofRat q) : ℚ) + 1 := by
  let f := ofRat q
  have hden : 0 < f.den := Nat.succ_pos _
  have hval : (f.num : ℚ) / f.den = q := ofRat_positiveValue q hq
  have hd : (0 : ℚ) < (f.den : ℚ) := by exact_mod_cast hden
  change ((f.num / f.den : ℕ) : ℚ) ≤ q ∧ q < ((f.num / f.den : ℕ) : ℚ) + 1
  rw [← hval]
  constructor
  · apply (le_div_iff₀ hd).2
    exact_mod_cast Nat.div_mul_le_self f.num f.den
  · apply (div_lt_iff₀ hd).2
    have h : f.num < (f.num / f.den + 1) * f.den := by
      rw [Nat.add_mul, Nat.one_mul]
      have hmod := Nat.mod_lt f.num hden
      have hsum := Nat.mod_add_div f.num f.den
      rw [Nat.mul_comm f.den (f.num / f.den)] at hsum
      omega
    exact_mod_cast h

/-- The rounded numerator is valid on the grid of width `2^b`. -/
theorem coinNum_le (p : List Bool × ℚ) : coinNum p ≤ 2 ^ p.1.length := by
  have h0 : 0 ≤ scaleApprox p := mul_nonneg (by positivity) (clipUnit_mem p.2).1
  have h := (quotient_bounds (scaleApprox p) h0).1
  have h' : scaleApprox p ≤ (pow2Unary p.1 : ℚ) := by
    unfold scaleApprox
    exact mul_le_of_le_one_right (by positivity) (clipUnit_mem p.2).2
  have hc : (coinNum p : ℚ) ≤ (pow2Unary p.1 : ℚ) := h.trans h'
  exact_mod_cast hc

theorem clipUnit_error (x : ℚ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    |(clipUnit x : ℝ) - p| ≤ |(x : ℝ) - p| := by
  simp only [clipUnit, Rat.cast_max, Rat.cast_min, Rat.cast_zero, Rat.cast_one]
  rcases le_or_gt (x : ℝ) 0 with hx | hx
  · rw [min_eq_right (hx.trans zero_le_one), max_eq_left hx, abs_of_nonpos (sub_nonpos.mpr hp.1),
      abs_of_nonpos (sub_nonpos.mpr (hx.trans hp.1))]
    linarith
  · rcases le_or_gt (x : ℝ) 1 with hx' | hx'
    · rw [min_eq_right hx', max_eq_right hx.le]
    · rw [min_eq_left hx'.le, max_eq_right zero_le_one, abs_of_nonneg (sub_nonneg.mpr hp.2),
        abs_of_nonneg (sub_nonneg.mpr (hp.2.trans hx'.le))]
      linarith

private theorem coin_grid_bounds (b : List Bool) (x : ℚ) :
    dyadicProb b.length (coinNum (b, x)) ≤ (clipUnit x : ℝ) ∧
    (clipUnit x : ℝ) < dyadicProb b.length (coinNum (b, x)) + 1 / (2 : ℝ) ^ b.length := by
  have h0 : 0 ≤ scaleApprox (b, x) := mul_nonneg (by positivity) (clipUnit_mem x).1
  obtain ⟨hlo, hhi⟩ := quotient_bounds (scaleApprox (b, x)) h0
  have hpow : 0 < (2 : ℝ) ^ b.length := by positivity
  have hl : (coinNum (b, x) : ℝ) ≤ (2 : ℝ) ^ b.length * (clipUnit x : ℝ) := by
    exact_mod_cast (show (coinNum (b, x) : ℚ) ≤ (2 : ℚ) ^ b.length * clipUnit x by
      simpa only [coinNum, scaleApprox, pow2Unary, Nat.cast_pow, Nat.cast_ofNat] using hlo)
  have hh : (2 : ℝ) ^ b.length * (clipUnit x : ℝ) < (coinNum (b, x) : ℝ) + 1 := by
    exact_mod_cast (show (2 : ℚ) ^ b.length * clipUnit x < (coinNum (b, x) : ℚ) + 1 by
      simpa only [coinNum, scaleApprox, pow2Unary, Nat.cast_pow, Nat.cast_ofNat] using hhi)
  unfold dyadicProb
  rw [min_eq_left (coinNum_le (b, x))]
  refine ⟨(div_le_iff₀ hpow).2 (by simpa [mul_comm] using hl), ?_⟩
  rw [← add_div, lt_div_iff₀ hpow]
  simpa [mul_comm] using hh

/-- Clipping and flooring add at most one dyadic grid spacing to the input error. -/
theorem dyadicProb_coinNum_error (b : List Bool) (x : ℚ) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    |dyadicProb b.length (coinNum (b, x)) - p| ≤
      |(x : ℝ) - p| + 1 / (2 : ℝ) ^ b.length := by
  obtain ⟨hlo, hhi⟩ := coin_grid_bounds b x
  have hround : |dyadicProb b.length (coinNum (b, x)) - (clipUnit x : ℝ)| ≤
      1 / (2 : ℝ) ^ b.length := by
    rw [abs_of_nonpos (sub_nonpos.mpr hlo)]
    linarith
  have hclip := clipUnit_error x hp
  have h := (abs_sub_le (dyadicProb b.length (coinNum (b, x))) (clipUnit x : ℝ) p).trans
    (add_le_add hround hclip)
  linarith

/-- At one guard bit, the dyadic probability satisfies the requested error bound. -/
theorem dyadicProb_coinNum_spec (b : List Bool) (x : ℚ) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hx : |(x : ℝ) - p| ≤ 1 / (2 : ℝ) ^ (b.length + 1)) :
    |dyadicProb (b.length + 1) (coinNum (false :: b, x)) - p| ≤ 1 / (2 : ℝ) ^ b.length := by
  have h := dyadicProb_coinNum_error (false :: b) x hp
  rw [List.length_cons] at h
  have he : 1 / (2 : ℝ) ^ (b.length + 1) + 1 / (2 : ℝ) ^ (b.length + 1) =
      1 / (2 : ℝ) ^ b.length := by rw [pow_succ]; ring
  linarith

private def halfGrid (b : List Bool) : ℚ := 1 / (2 * (pow2Unary b : ℚ))

private theorem poly_halfGrid : PolyComputable Codec.bits citedCodec halfGrid := by
  have hp : PolyComputable Codec.bits citedCodec (fun b => (pow2Unary b : ℚ)) :=
    poly_natRat.comp poly_pow2Unary
  have h2 : PolyComputable Codec.bits citedCodec (fun _ => (2 : ℚ)) := const 2
  have h1 : PolyComputable Codec.bits citedCodec (fun _ => (1 : ℚ)) := const 1
  have hm : PolyComputable Codec.bits citedCodec (fun b => 2 * (pow2Unary b : ℚ)) :=
    poly_rat_mul.comp (h2.pair hp)
  exact poly_rat_div.comp (h1.pair hm)

/-- Clip and round a rational estimate to the nearest dyadic on the given grid. -/
def nearCoinNum (b : List Bool) (x : ℚ) : ℕ := coinNum (b, x + halfGrid b)

theorem nearCoinNum_le (b : List Bool) (x : ℚ) : nearCoinNum b x ≤ 2 ^ b.length :=
  coinNum_le (b, x + halfGrid b)

/-- Nearest dyadic rounding of a rational estimate uses polynomial bit work. -/
theorem poly_nearCoinNum : PolyComputable approxCodec Codec.nat (fun p => nearCoinNum p.1 p.2) := by
  have hd : PolyComputable approxCodec citedCodec (fun p => halfGrid p.1) :=
    poly_halfGrid.comp fst
  have hsum : PolyComputable approxCodec citedCodec (fun p => p.2 + halfGrid p.1) :=
    poly_rat_add.comp (snd.pair hd)
  exact poly_coinNum.comp (fst.pair hsum)

private theorem halfGrid_real (b : List Bool) :
    (halfGrid b : ℝ) = (1 / (2 : ℝ) ^ (b.length + 1)) := by
  simp [halfGrid, pow2Unary, pow_succ, mul_comm]

private theorem exact_top (b : List Bool) (x : ℚ) (hx : clipUnit x = 1) :
    dyadicProb b.length (coinNum (b, x)) = 1 := by
  have hm : (0 : ℝ) < (2 : ℝ) ^ b.length := by positivity
  have h := (coin_grid_bounds b x).2
  rw [hx, Rat.cast_one, dyadicProb, min_eq_left (coinNum_le (b, x)), ← add_div,
    lt_div_iff₀ hm, one_mul] at h
  have h' : 2 ^ b.length < coinNum (b, x) + 1 := by exact_mod_cast h
  have he := le_antisymm (coinNum_le (b, x)) (Nat.le_of_lt_succ h')
  simp [dyadicProb, he, hm.ne']

/-- Nearest dyadic rounding adds at most half a grid spacing to the input error. -/
theorem dyadicProb_nearCoinNum_error (b : List Bool) (x : ℚ) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    |dyadicProb b.length (nearCoinNum b x) - p| ≤
      |(x : ℝ) - p| + 1 / (2 : ℝ) ^ (b.length + 1) := by
  let d : ℝ := 1 / (2 : ℝ) ^ (b.length + 1)
  let z : ℚ := x + halfGrid b
  have hd : 0 ≤ d := by positivity
  have hgrid : 1 / (2 : ℝ) ^ b.length = d + d := by
    dsimp [d]
    rw [pow_succ]
    ring
  have hz : (z : ℝ) = (x : ℝ) + d := by simp [z, d, halfGrid_real]
  have hlo := neg_abs_le ((x : ℝ) - p)
  have hhi := le_abs_self ((x : ℝ) - p)
  change |dyadicProb b.length (coinNum (b, z)) - p| ≤ |(x : ℝ) - p| + d
  obtain ⟨hdown, hup⟩ := coin_grid_bounds b z
  rcases le_or_gt (z : ℝ) 0 with hz0 | hz0
  · have h : (clipUnit z : ℝ) = 0 := by
      simp [clipUnit, Rat.cast_min, Rat.cast_max, min_eq_right (hz0.trans zero_le_one),
        max_eq_left hz0]
    rw [h] at hdown
    have hd0 := (dyadicProb_mem b.length (coinNum (b, z))).1
    rw [le_antisymm hdown hd0, zero_sub, abs_neg, abs_of_nonneg hp.1]
    linarith
  · rcases le_or_gt (z : ℝ) 1 with hz1 | hz1
    · have h : (clipUnit z : ℝ) = (z : ℝ) := by
        simp [clipUnit, Rat.cast_min, Rat.cast_max, min_eq_right hz1, max_eq_right hz0.le]
      rw [h, hz] at hdown hup
      rw [hgrid] at hup
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have h : clipUnit z = 1 := by
        have hq : (1 : ℚ) ≤ z := by exact_mod_cast hz1.le
        simp [clipUnit, min_eq_left hq]
      rw [exact_top b z h, abs_of_nonneg (sub_nonneg.mpr hp.2)]
      linarith

/-- A half-spacing input enclosure suffices on the requested dyadic grid. -/
theorem dyadicProb_nearCoinNum_spec (b : List Bool) (x : ℚ) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hx : |(x : ℝ) - p| ≤ 1 / (2 : ℝ) ^ (b.length + 1)) :
    |dyadicProb b.length (nearCoinNum b x) - p| ≤ 1 / (2 : ℝ) ^ b.length := by
  have h := dyadicProb_nearCoinNum_error b x hp
  have he : 1 / (2 : ℝ) ^ (b.length + 1) + 1 / (2 : ℝ) ^ (b.length + 1) =
      1 / (2 : ℝ) ^ b.length := by rw [pow_succ]; ring
  linarith

end PurePrivacy1694.PolyEval
