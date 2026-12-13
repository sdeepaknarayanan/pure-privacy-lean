import Solutions.SBMPartialScalarLower
import Solutions.KSA24Codecs
import Solutions.KSRunWalk

set_option autoImplicit false

namespace PurePrivacy1694.SBMPartial.Scalar

open SBM1694FiniteWalk PolyComputable PolyRational KST81

set_option maxHeartbeats 1500000

abbrev LowerParams := ℕ × List Bool × List Bool × ℚ × ℚ × ℚ
abbrev lowerParamsCodec := Codec.nat.prod (Codec.bits.prod (Codec.bits.prod
  (citedCodec.prod (citedCodec.prod citedCodec))))
abbrev lowerInputCodec := lowerParamsCodec.prod Codec.nat

private theorem poly_cutRat : PolyComputable (Codec.nat.prod Codec.nat) citedCodec
    (fun p : ℕ × ℕ => cutRat p.1 p.2) := by
  have hj : PolyComputable (Codec.nat.prod Codec.nat) citedCodec (fun p => (p.1 : ℚ)) :=
    pc_runNatRat.comp fst
  have hi : PolyComputable (Codec.nat.prod Codec.nat) citedCodec (fun p => (p.2 : ℚ)) :=
    pc_runNatRat.comp snd
  have numerator := poly_rat_add.comp (hi.pair (const (1 / 2)))
  exact (poly_rat_div.comp (numerator.pair hj)).congr fun _ => rfl

private theorem poly_centeredCut : PolyComputable lowerInputCodec citedCodec
    (fun p : LowerParams × ℕ => cutRat p.1.1 p.2 - p.1.2.2.2.2.1) := by
  have hj : PolyComputable lowerInputCodec Codec.nat (fun p => p.1.1) := fst.comp fst
  have ht : PolyComputable lowerInputCodec citedCodec (fun p => p.1.2.2.2.2.1) :=
    fst.comp (snd.comp (snd.comp (snd.comp (snd.comp fst))))
  exact poly_rat_sub.comp ((poly_cutRat.comp (hj.pair snd)).pair ht)

private def cdfArguments (p : LowerParams × ℕ) : Laplace.CdfInput :=
  (p.1.2.1, p.1.2.2.1, p.1.2.2.2.1, cutRat p.1.1 p.2 - p.1.2.2.2.2.1)

private theorem poly_cdfArguments : PolyComputable lowerInputCodec Laplace.cdfCodec cdfArguments := by
  have hb : PolyComputable lowerInputCodec Codec.bits (fun p => p.1.2.1) := fst.comp (snd.comp fst)
  have hk : PolyComputable lowerInputCodec Codec.bits (fun p => p.1.2.2.1) :=
    fst.comp (snd.comp (snd.comp fst))
  have hr : PolyComputable lowerInputCodec citedCodec (fun p => p.1.2.2.2.1) :=
    fst.comp (snd.comp (snd.comp (snd.comp fst)))
  exact (hb.pair (hk.pair (hr.pair poly_centeredCut))).congr fun _ => rfl

private theorem poly_cdfCut : PolyComputable lowerInputCodec (citedCodec.prod citedCodec)
    (fun p : LowerParams × ℕ => Laplace.cdfBounds p.1.2.1.length p.1.2.2.1.length
      p.1.2.2.2.1 (cutRat p.1.1 p.2 - p.1.2.2.2.2.1)) :=
  (Laplace.poly_cdfBounds.comp poly_cdfArguments).congr fun _ => rfl

/-- Compute one lower atom estimate from the rounded scalar release. Both
parameters of the exponential evaluator are supplied as unary words. -/
theorem poly_scalarLower : PolyComputable lowerInputCodec citedCodec
    (fun p : LowerParams × ℕ => scalarLower p.1.1 p.1.2.1.length p.1.2.2.1.length
      p.1.2.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2 p.2) := by
  have hi : PolyComputable lowerInputCodec Codec.nat (fun p => p.2) := snd
  have hr : PolyComputable lowerInputCodec citedCodec (fun p => p.1.2.2.2.1) :=
    fst.comp (snd.comp (snd.comp (snd.comp fst)))
  have heta : PolyComputable lowerInputCodec citedCodec (fun p => p.1.2.2.2.2.2) :=
    snd.comp (snd.comp (snd.comp (snd.comp (snd.comp fst))))
  have hzero := nat_le.comp (hi.pair (const 0))
  have hpast := fst.pair (nat_sub.comp (hi.pair (const 1)))
  have hlo := cond hzero (const 0) (snd.comp (poly_cdfCut.comp hpast))
  have hdelta := poly_rat_sub.comp ((fst.comp poly_cdfCut).pair hlo)
  refine (poly_rat_sub.comp (hdelta.pair (poly_rat_mul.comp (hr.pair heta)))).congr ?_
  intro p
  by_cases h : p.2 = 0 <;> simp [scalarLower, Nat.le_zero, h]

/-- All nonresidual scalar bins, in numerical order. The number of bins is
supplied in unary because the table contains one entry for each bin. -/
theorem poly_scalarTable : PolyComputable (lowerParamsCodec.prod unaryCodec) (Codec.list citedCodec)
    (fun p : LowerParams × ℕ => (List.range p.2).map fun i =>
      scalarLower p.1.1 p.1.2.1.length p.1.2.2.1.length
        p.1.2.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2 i) := by
  have src : PolyComputable (lowerParamsCodec.prod (Codec.nat.prod Codec.nat)) lowerInputCodec
      (fun p : LowerParams × ℕ × ℕ => (p.1, p.2.2)) := fst.pair (snd.comp snd)
  have atom : PolyComputable (lowerParamsCodec.prod (Codec.nat.prod Codec.nat)) citedCodec
      (fun p : LowerParams × ℕ × ℕ => scalarLower p.1.1 p.1.2.1.length p.1.2.2.1.length
        p.1.2.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2 p.2.2) :=
    (poly_scalarLower.comp src).congr fun _ => rfl
  refine ((list_mapWithIndex atom).comp (fst.pair (A24.pc_a24Indices.comp snd))).congr ?_
  intro p
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

end PurePrivacy1694.SBMPartial.Scalar
