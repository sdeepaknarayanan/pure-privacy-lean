import Solutions.PolyEvalBallLog
import Solutions.PolyEvalLogPi

set_option autoImplicit false

namespace PurePrivacy1694.PolyEval

open MeasureTheory Metric
open PolyComputable PolyRational

private def ballLogGuard (bits k : ℕ) : ℕ := bits + (4 * k + 3)

/-- The even-dimensional ball log, using the rational evaluations of π and log. -/
def logBallEvenRat (bits k : ℕ) : ℚ :=
  let p := ballLogGuard bits k
  logBallEvenOfCenters (logPiCenter p)
    (List.ofFn (fun i : Fin k => (logBounds p ((i : ℚ) + 1)).1))

theorem logBallEvenRat_error (bits k : ℕ) (hk : 0 < k) :
    |(logBallEvenRat bits k : ℝ) -
        Real.log (volume (closedBall (0 : Cited.E (2 * k)) 1)).toReal| ≤
      1 / (2 : ℝ) ^ bits := by
  let p := ballLogGuard bits k
  let e : ℝ := 1 / (2 : ℝ) ^ p
  have hh : ∀ i : Fin k, |((logBounds p ((i : ℚ) + 1)).1 : ℝ) -
      Real.log ((i : ℝ) + 1)| ≤ e := by
    intro i
    simpa only [Rat.cast_add, Rat.cast_natCast, Rat.cast_one] using
      logBounds_lower_error p (show 0 < ((i : ℚ) + 1) by positivity)
  have hkn : k ≤ (2 : ℕ) ^ (4 * k) := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hk' : (k : ℝ) ≤ (2 : ℝ) ^ (4 * k) := by exact_mod_cast hkn
  have hmul : 2 * (k : ℝ) ≤ (2 : ℝ) ^ (4 * k + 3) := by
    rw [pow_add]
    norm_num
    linarith [show 0 ≤ (k : ℝ) by positivity]
  calc
    _ ≤ (k : ℝ) * (e + e) := logBallEvenOfCenters_error k hk _ _ (logPiCenter_error p) hh
    _ = (2 * (k : ℝ)) * e := by ring
    _ ≤ (2 : ℝ) ^ (4 * k + 3) * e := mul_le_mul_of_nonneg_right hmul (by positivity)
    _ = _ := by
      dsimp [e, p, ballLogGuard]
      rw [pow_add (2 : ℝ) bits]
      field_simp

private abbrev unaryList := Codec.list Codec.bool
private abbrev ballLogCodec := Codec.bits.prod unaryList

private theorem unaryList_length (u : List Bool) :
    (unaryList.encode u).length = 4 * u.length + 1 := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    simp only [unaryList, Codec.list_encode_cons, List.length_cons, List.length_nil,
      bitPair_length, Codec.bool_encode] at *
    omega

attribute [local irreducible] logPiCenter logBounds logBallEvenOfCenters

private def ballPrecWord (p : List Bool × List Bool) : List Bool :=
  List.replicate p.1.length true ++ List.replicate ((unaryList.encode p.2).length + 2) true

private theorem ballPrecWord_length (p : List Bool × List Bool) :
    (ballPrecWord p).length = ballLogGuard p.1.length p.2.length := by
  simp [ballPrecWord, ballLogGuard, unaryList_length, Nat.add_assoc]

private theorem poly_ballPrecWord : PolyComputable ballLogCodec Codec.bits ballPrecWord := by
  obtain ⟨f, hf, ef⟩ := poly_precisionWord 1 2
  refine ⟨fun w => List.replicate (bitFst w).length true ++ f (bitSnd w),
    PolyBit.unaryAppend PolyBit.fst (hf.comp PolyBit.snd), ?_⟩
  intro p
  have e := ef (unaryList.encode p.2)
  simp only [Codec.bits_encode, one_mul] at e
  simp [ballLogCodec, ballPrecWord, e]

private abbrev termInput := Codec.bits.prod (Codec.nat.prod Codec.bool)

private theorem poly_logAtIndex :
    PolyComputable termInput citedCodec
      (fun t : List Bool × ℕ × Bool => (logBounds t.1.length ((t.2.1 + 1 : ℕ) : ℚ)).1) := by
  have n : PolyComputable termInput citedCodec (fun t => ((t.2.1 + 1 : ℕ) : ℚ)) :=
    (poly_natRat.comp nat_succ).comp (fst.comp snd)
  obtain ⟨f, hf, ef⟩ := n
  obtain ⟨g, hg, eg⟩ := poly_logBounds
  refine ⟨fun w => bitFst (g (bitPair (bitFst w) (f w))),
    PolyBit.comp PolyBit.fst (hg.comp (PolyBit.fst.pair hf)), ?_⟩
  intro t
  have e := eg (t.1, ((t.2.1 + 1 : ℕ) : ℚ))
  simp only [termInput, logInputCodec, Codec.prod_encode, Codec.bits_encode, bitFst_bitPair] at *
  rw [ef, e, bitFst_bitPair]

private def factorTerms (p : List Bool × List Bool) : List ℚ :=
  p.2.mapIdx (fun i _ => (logBounds p.1.length ((i + 1 : ℕ) : ℚ)).1)

private theorem poly_factorTerms : PolyComputable ballLogCodec (Codec.list citedCodec) factorTerms :=
  list_mapWithIndex poly_logAtIndex

private theorem factorTerms_eq (p : List Bool × List Bool) :
    factorTerms p = List.ofFn (fun i : Fin p.2.length => (logBounds p.1.length ((i : ℚ) + 1)).1) := by
  apply List.ext_getElem
  · simp [factorTerms]
  · simp [factorTerms]

/-- Polynomial bit time for an even-dimensional ball-volume log.
The first argument supplies the precision and the second supplies the half dimension. -/
theorem poly_logBallEvenRat :
    PolyComputable ballLogCodec citedCodec
      (fun p : List Bool × List Bool => logBallEvenRat p.1.length p.2.length) := by
  obtain ⟨prep, hp, ep⟩ := poly_ballPrecWord
  obtain ⟨pi, hπ, eπ⟩ := poly_logPiCenter
  obtain ⟨terms, ht, et⟩ := poly_factorTerms
  obtain ⟨out, ho, eo⟩ := poly_logBallEvenOfCenters
  refine ⟨fun w => out (bitPair (pi (prep w)) (terms (bitPair (prep w) (bitSnd w)))),
    ho.comp ((hπ.comp hp).pair (ht.comp (hp.pair PolyBit.snd))), ?_⟩
  intro p
  have eprep := ep p
  have epi := eπ (ballPrecWord p)
  have eterms := et (ballPrecWord p, p.2)
  simp only [ballLogCodec, Codec.prod_encode, Codec.bits_encode, bitSnd_bitPair] at *
  rw [eprep, epi, eterms]
  have eout := eo (logPiCenter (ballPrecWord p).length, factorTerms (ballPrecWord p, p.2))
  dsimp only at eout
  rw [eout]
  apply congrArg citedCodec.encode
  rw [factorTerms_eq]
  simp only [ballPrecWord_length]
  rfl

end PurePrivacy1694.PolyEval
