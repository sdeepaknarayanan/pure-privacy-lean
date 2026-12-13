import Solutions.PolyRationalEncoding

set_option autoImplicit false

/-! Shared rational and precision-word operations used by the elementary evaluators. -/

namespace PurePrivacy1694.PolyEval

open PolyComputable PolyRational Polynomial

/-- A word of length `k` supplies a unary precision parameter `k`. -/
def pow2Unary (w : List Bool) : ℕ := 2 ^ w.length

private theorem ofBits_ones_succ (k : ℕ) : ofBits (List.replicate k true) + 1 = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, ofBits_cons, Bool.toNat_true, pow_succ]
    omega

/-- Construct the binary denominator for a unary precision parameter. -/
theorem poly_pow2Unary : PolyComputable Codec.bits Codec.nat pow2Unary := by
  have h : PolyComputable Codec.bits Codec.bits (fun w => List.replicate w.length true) := by
    refine ⟨fun w => List.replicate w.length true,
      (PolyBit.unaryAppend PolyBit.id (PolyBit.const [])).congr ?_, fun _ => rfl⟩
    intro w
    simp
  exact (nat_succ.comp (nat_ofBits.comp h)).congr fun w => ofBits_ones_succ w.length

/-- The natural-to-rational conversion uses the canonical rational codec. -/
theorem poly_natRat : PolyComputable Codec.nat citedCodec (fun n => (n : ℚ)) := by
  have h : PolyComputable Codec.nat codec (fun n => (false, n, 0)) :=
    (const false).pair (id.pair (const 0))
  exact (poly_value.comp h).congr fun n => by
    change (n : ℚ) / 1 = n
    rw [div_one]

private theorem poly_ratMin : PolyComputable (citedCodec.prod citedCodec) citedCodec
    (fun p => min p.1 p.2) :=
  (cond poly_rat_le fst snd).congr fun p => by by_cases h : p.1 ≤ p.2 <;> simp [h, min_def]

private theorem poly_ratMax : PolyComputable (citedCodec.prod citedCodec) citedCodec
    (fun p => max p.1 p.2) :=
  (cond poly_rat_le snd fst).congr fun p => by by_cases h : p.1 ≤ p.2 <;> simp [h, max_def]

/-- Rational clipping with fixed endpoints is polynomial bit work. -/
theorem poly_ratClamp (l u : ℚ) : PolyComputable citedCodec citedCodec
    (fun x => max l (min u x)) := by
  obtain ⟨lo, hlo, elo⟩ := poly_ratMin
  obtain ⟨hi, hhi, ehi⟩ := poly_ratMax
  refine ⟨fun w => hi (bitPair (citedCodec.encode l) (lo (bitPair (citedCodec.encode u) w))),
    PolyBit.comp hhi (PolyBit.pair (PolyBit.const _)
      (PolyBit.comp hlo (PolyBit.pair (PolyBit.const _) PolyBit.id))), ?_⟩
  intro x
  have h := elo (u, x)
  change lo (bitPair (citedCodec.encode u) (citedCodec.encode x)) =
    citedCodec.encode (min u x) at h
  change hi (bitPair (citedCodec.encode l)
    (lo (bitPair (citedCodec.encode u) (citedCodec.encode x)))) = _
  rw [h]
  exact ehi (l, min u x)

/-- Allocate a precision word of affine length from an input precision word. -/
theorem poly_precisionWord (a b : ℕ) : PolyComputable Codec.bits Codec.bits
    (fun w => List.replicate (a * w.length + b) true) := by
  refine ⟨_, PolyBit.unaryPoly (C a * X + C b), ?_⟩
  intro w
  simp

end PurePrivacy1694.PolyEval
