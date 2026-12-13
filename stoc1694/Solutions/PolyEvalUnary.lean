import Solutions.PolyEvalArithmetic

set_option autoImplicit false

namespace PurePrivacy1694.PolyEval

open Polynomial PolyComputable

private abbrev countCodec := Codec.bits.prod Codec.nat

private def countStep (s : List Bool × ℕ) : List Bool × ℕ :=
  bif s.1.isEmpty then s else (s.1.tail, s.2 + 1)

private theorem poly_countStep : PolyComputable countCodec countCodec countStep :=
  cond (bits_isEmpty.comp fst) id ((bits_tail.comp fst).pair (nat_succ.comp snd))

private theorem countStep_length (s : List Bool × ℕ) :
    (countCodec.encode (countStep s)).length ≤ (countCodec.encode s).length := by
  rcases s with ⟨_ | ⟨b, l⟩, n⟩
  · exact le_rfl
  · have hn : (n + 1).size ≤ n.size + 1 := by
      apply Nat.size_le.mpr
      rw [pow_succ]
      have hp : n < 2 ^ n.size := Nat.lt_size_self n
      omega
    simp only [countCodec, countStep, List.isEmpty_cons, cond_false, List.tail_cons,
      Codec.prod_encode_length, Codec.bits_encode, Codec.nat_encode_length, List.length_cons]
    omega

private theorem countStep_iterate (w : List Bool) (n : ℕ) :
    countStep^[w.length] (w, n) = ([], n + w.length) := by
  induction w generalizing n with
  | nil => simp
  | cons b w ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    simp only [countStep, List.isEmpty_cons, cond_false, List.tail_cons, ih]
    congr 1
    omega

/-- Convert the length of a unary word into its binary natural encoding. -/
theorem poly_unaryLength : PolyComputable Codec.bits Codec.nat List.length := by
  have run : PolyComputable countCodec countCodec (fun s => ([], s.2 + s.1.length)) :=
    poly_countStep.iterate_fixed_of_le X countStep_length (fun s => by
      refine ⟨s.1.length, ?_, countStep_iterate s.1 s.2, rfl⟩
      simp only [eval_X, countCodec, Codec.prod_encode_length, Codec.bits_encode]
      omega)
  exact (snd.comp (run.comp (id.pair (const 0)))).congr fun w => zero_add w.length

/-- Append two unary words. Only their lengths enter the numerical evaluator. -/
theorem poly_concatUnary :
    PolyComputable (Codec.bits.prod Codec.bits) Codec.bits (fun p : List Bool × List Bool => List.replicate p.1.length true ++ p.2) :=
  ⟨_, PolyBit.unaryAppend PolyBit.fst PolyBit.snd, fun p => by
    simp⟩

/-- Dyadic denominator in rational form. -/
theorem poly_twoPowUnary :
    PolyComputable Codec.bits PolyRational.citedCodec (fun w => (2 : ℚ) ^ w.length) :=
  (poly_natRat.comp poly_pow2Unary).congr (fun w => by
    simp [pow2Unary, Nat.cast_pow])

end PurePrivacy1694.PolyEval
