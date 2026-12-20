import Solutions.PolyEvalLog
import Solutions.PolyEvalSeries
import Solutions.PolyEvalUnary

open scoped BigOperators

set_option autoImplicit false

namespace PurePrivacy1694.PolyEval

open Polynomial PolyComputable PolyRational

abbrev logInputCodec := Codec.bits.prod citedCodec
private abbrev logIndexCodec := logInputCodec.prod Codec.nat

private theorem poly_logTermRatio :
    PolyComputable logIndexCodec citedCodec (fun p => p.1.2 ^ 2) := by
  have t : PolyComputable logIndexCodec citedCodec (fun p => p.1.2) := snd.comp fst
  exact (poly_rat_mul.comp (t.pair t)).congr fun p => by rw [pow_two]

private theorem poly_logTermCoeff :
    PolyComputable logIndexCodec citedCodec (fun p => 1 / ((2 * p.2 + 1 : ℕ) : ℚ)) := by
  have twice : PolyComputable logIndexCodec Codec.nat (fun p => 2 * p.2) :=
    nat_mul.comp ((const 2).pair snd)
  have d := poly_natRat.comp (nat_succ.comp twice)
  exact poly_rat_div.comp ((const 1).pair d)

private theorem poly_logUnitCore :
    PolyComputable logInputCodec citedCodec
      (fun p : List Bool × ℚ =>
        ∑ i ∈ Finset.range (p.1.length + 1), p.2 ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℚ)) := by
  have k : PolyComputable logInputCodec Codec.nat (fun p => p.1.length + 1) :=
    nat_succ.comp (poly_unaryLength.comp fst)
  have h := poly_ratioSeries logInputCodec k snd poly_logTermRatio poly_logTermCoeff
    (X + 1) (fun p => by
      simp only [logInputCodec, eval_add, eval_one, eval_X, Codec.prod_encode_length, Codec.bits_encode]
      omega)
  refine h.congr (fun p => ?_)
  rw [ratioSeries_eq _ _ p p.2 _ (fun i => p.2 ^ (2 * i + 1)) (by simp)]
  · apply Finset.sum_congr rfl
    intro i _
    simp [div_eq_mul_inv]
  · intro i
    rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega, pow_add]

/-- The normalized logarithm Taylor polynomial uses polynomial bit time in
the input rational encoding and unary precision. -/
theorem poly_logUnitSeries :
    PolyComputable logInputCodec citedCodec (fun p : List Bool × ℚ => logUnitSeries p.1.length p.2) := by
  have x : PolyComputable logInputCodec citedCodec (fun p => p.2) := snd
  have t := poly_rat_div.comp ((poly_rat_sub.comp (x.pair (const 1))).pair
    (poly_rat_add.comp (x.pair (const 1))))
  have h := poly_logUnitCore.comp (fst.pair t)
  exact poly_rat_mul.comp ((const 2).pair h)

private theorem poly_scaleWord :
    PolyComputable Codec.nat Codec.bits (fun n => n.bits.tail) := bits_tail.comp nat_toBits

private abbrev naturalLogCodec := Codec.bits.prod Codec.nat

private theorem poly_logNatCenter :
    PolyComputable naturalLogCodec citedCodec
      (fun p : List Bool × ℕ => logNatCenter p.1.length p.2) := by
  have w : PolyComputable naturalLogCodec Codec.bits (fun p => p.1) := fst
  have n : PolyComputable naturalLogCodec Codec.nat (fun p => p.2) := snd
  have exponent := poly_scaleWord.comp n
  have numerator := poly_natRat.comp n
  have denominator := poly_twoPowUnary.comp exponent
  have r := poly_rat_div.comp (numerator.pair denominator)
  have hR := poly_logUnitSeries.comp (w.pair r)
  have h₂ := poly_logUnitSeries.comp (w.pair (const 2))
  have e := poly_natRat.comp (poly_unaryLength.comp exponent)
  have hScale := poly_rat_mul.comp (e.pair h₂)
  exact (poly_rat_add.comp (hR.pair hScale)).congr fun p => by
    simp [logNatCenter, binaryScale, Nat.size_eq_bits_len]

private theorem natRatDen : PolyComputable citedCodec Codec.nat Rat.den := by
  have rawDen : PolyComputable codec Codec.nat (fun p : Fraction => p.2.2) := snd.comp snd
  exact (nat_succ.comp (rawDen.comp poly_ofRat)).congr fun q => by
    change q.den - 1 + 1 = q.den
    exact Nat.sub_add_cancel (Nat.succ_le_of_lt q.den_pos)

private theorem natRatNum : PolyComputable citedCodec Codec.nat (fun q => q.num.natAbs) :=
  (fst.comp snd).comp poly_ofRat

private theorem poly_eWord :
    PolyComputable Codec.nat Codec.bits (fun n => true :: n.bits.tail) :=
  (bits_consConst true).comp poly_scaleWord

/-- Exact polynomial bit computation of the logarithm enclosure endpoints for
a rational argument and a unary precision word. -/
theorem poly_logBounds :
    PolyComputable logInputCodec (citedCodec.prod citedCodec)
      (fun p : List Bool × ℚ => logBounds p.1.length p.2) := by
  have w : PolyComputable logInputCodec Codec.bits (fun p => p.1) := fst
  have a := natRatNum.comp (snd : PolyComputable logInputCodec citedCodec Prod.snd)
  have b := natRatDen.comp (snd : PolyComputable logInputCodec citedCodec Prod.snd)
  have u := poly_eWord.comp a
  have v := poly_eWord.comp b
  have precision := poly_concatUnary.comp ((poly_concatUnary.comp (w.pair u)).pair v)
  have den := poly_twoPowUnary.comp precision
  have ha := poly_logNatCenter.comp (precision.pair a)
  have hb := poly_logNatCenter.comp (precision.pair b)
  have center := poly_rat_sub.comp (ha.pair hb)
  have errorA := poly_rat_div.comp ((poly_natRat.comp (poly_unaryLength.comp u)).pair den)
  have errorB := poly_rat_div.comp ((poly_natRat.comp (poly_unaryLength.comp v)).pair den)
  have lo := poly_rat_sub.comp (center.pair errorB)
  have hi := poly_rat_add.comp (center.pair errorA)
  exact (lo.pair hi).congr fun p => by
    simp [logBounds, binaryScale, Nat.size_eq_bits_len, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

end PurePrivacy1694.PolyEval
