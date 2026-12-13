import Solutions.PolyRationalArithmetic
import Solutions.CitedAlgorithms

set_option autoImplicit false

/-!
# The exact fraction encoding and the cited-oracle encoding

The cited-oracle encoding is a sign bit followed by two length-delimited binary
naturals. Each delimiter has the same format as the prefix of `bitPair`, so
the bridge uses the existing pair constructor and projections.
-/

namespace PurePrivacy1694.PolyRational

/-- The fraction with the sign, reduced numerator magnitude, and denominator of
a Lean rational. -/
def ofRat (q : ℚ) : Fraction :=
  (decide (q.num < 0), q.num.natAbs, q.den - 1)

private theorem den_ofRat (q : ℚ) : (ofRat q).den = q.den :=
  Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.pos_of_ne_zero q.den_ne_zero))

private def intNum (x : Fraction) : ℤ :=
  bif x.negative then -(x.num : ℤ) else (x.num : ℤ)

private theorem intNum_natAbs (x : Fraction) : (intNum x).natAbs = x.num := by
  cases h : x.negative <;> simp [intNum, h]

private theorem intNum_sign (x : Fraction) :
    decide (intNum x < 0) = (x.negative && !decide (x.num = 0)) := by
  cases hs : x.negative
  · simp [intNum, hs]
  · by_cases hn : x.num = 0
    · simp [intNum, hs, hn]
    · have hp : 0 < x.num := Nat.pos_of_ne_zero hn
      simp [intNum, hs, hn, hp]

private theorem value_eq_int_div (x : Fraction) :
    x.value = (intNum x : ℚ) / (x.den : ℤ) := by
  change (bif x.negative then -(x.num : ℚ) else (x.num : ℚ)) / (x.den : ℚ) = _
  cases h : x.negative <;> simp [intNum, h]

/-- The fraction imported from a Lean rational represents that rational. -/
theorem value_ofRat (q : ℚ) : (ofRat q).value = q := by
  have hn : intNum (ofRat q) = q.num := by
    change (bif decide (q.num < 0) then -(q.num.natAbs : ℤ) else (q.num.natAbs : ℤ)) = q.num
    by_cases h : q.num < 0
    · simpa only [h, decide_true, Bool.cond_true] using (Int.eq_neg_natAbs_of_nonpos h.le).symm
    · simpa only [h, decide_false, Bool.cond_false] using Int.natAbs_of_nonneg (le_of_not_gt h)
  rw [value_eq_int_div, hn, den_ofRat]
  simpa only [Int.cast_natCast] using q.num_div_den

private theorem ofRat_value_of_coprime (x : Fraction) (h : x.num.Coprime x.den) :
    ofRat x.value = x.clearZeroSign := by
  have hp : (0 : ℤ) < x.den := by
    exact_mod_cast Nat.succ_pos x.2.2
  have hc : (intNum x).natAbs.Coprime (x.den : ℤ).natAbs := by
    simpa [intNum_natAbs] using h
  have hn : x.value.num = intNum x := by
    rw [value_eq_int_div]
    exact Rat.num_div_eq_of_coprime hp hc
  have hd : x.value.den = x.den := by
    rw [value_eq_int_div]
    exact_mod_cast Rat.den_div_eq_of_coprime hp hc
  rw [ofRat, hn, hd, intNum_natAbs, intNum_sign]
  simp only [Fraction.clearZeroSign, Fraction.den, Nat.add_sub_cancel]

/-- Converting the value of a fraction back into a fraction gives the
coprime representation with the canonical sign for zero. -/
theorem ofRat_value (x : Fraction) : ofRat x.value = x.normalize := by
  rw [← Fraction.value_reduce x]
  exact ofRat_value_of_coprime x.reduce (Fraction.reduce_coprime x)

private def pack (x : Fraction) : List Bool :=
  x.negative :: bitPair x.num.bits (bitPair x.den.bits [])

/-- Export a fraction in the canonical rational format used by the cited
oracle contracts. -/
def toCited (x : Fraction) : List Bool := pack x.normalize

/-- Read a sign and two length-delimited binary naturals in the cited format.
The total parser defaults to a positive denominator even on invalid inputs. -/
def fromCited (w : List Bool) : Fraction :=
  let t := w.tail
  (w.headD false, ofBits (bitFst t), ofBits (bitFst (bitSnd t)) - 1)

private theorem encRat_eq_pack (q : ℚ) : Cited.encRat q = pack (ofRat q) := by
  change Cited.encRat q =
    decide (q.num < 0) :: bitPair q.num.natAbs.bits (bitPair (ofRat q).den.bits [])
  rw [den_ofRat]
  simp [Cited.encRat, Cited.encNat, bitPair, List.append_assoc]

/-- The exported bit string equals the cited encoding of the represented rational. -/
theorem toCited_eq_encRat (x : Fraction) : toCited x = Cited.encRat x.value := by
  rw [toCited, encRat_eq_pack, ofRat_value]

private theorem fromCited_pack (x : Fraction) : fromCited (pack x) = x := by
  simp [fromCited, pack, ofBits_bits, Fraction.negative, Fraction.num, Fraction.den]

/-- Reading the cited encoding of a rational gives its canonical fraction. -/
theorem fromCited_encRat (q : ℚ) : fromCited (Cited.encRat q) = ofRat q := by
  rw [encRat_eq_pack, fromCited_pack]

/-- Exporting and then importing a fraction returns its normalized representation. -/
theorem fromCited_toCited (x : Fraction) : fromCited (toCited x) = x.normalize := by
  rw [toCited_eq_encRat, fromCited_encRat, ofRat_value]

/-- Export always uses a false sign bit for zero. -/
theorem toCited_zero_sign (x : Fraction) (h : x.value = 0) :
    (toCited x).headD true = false := by
  rw [toCited_eq_encRat, h]
  rfl

/-- The codec for Lean rationals whose encoder is exactly `Cited.encRat`. -/
def citedCodec : Codec ℚ where
  encode := Cited.encRat
  decode := fun w => (fromCited w).value
  decode_encode := fun q => by rw [fromCited_encRat, value_ofRat]

/-- The cited format uses one sign bit and a length delimiter for each
magnitude. -/
theorem citedCodec_length (q : ℚ) :
    (citedCodec.encode q).length = 3 + 2 * (q.num.natAbs.size + q.den.size) := by
  simp only [citedCodec, Cited.encRat, Cited.encNat, List.length_cons, List.length_append,
    List.length_replicate, Nat.size_eq_bits_len]
  omega

open PolyComputable

private theorem storedSign : PolyComputable codec Codec.bool Fraction.negative := fst

private theorem storedNum : PolyComputable codec Codec.nat Fraction.num := fst.comp snd

private theorem storedDen : PolyComputable codec Codec.nat Fraction.den :=
  nat_succ.comp (snd.comp snd)

private theorem poly_bitPair {α : Type*} {c : Codec α} {f g : α → List Bool}
    (hf : PolyComputable c Codec.bits f) (hg : PolyComputable c Codec.bits g) :
    PolyComputable c Codec.bits (fun a => bitPair (f a) (g a)) :=
  (hf.pair hg).encode_congr (fun x => x) (fun _ => rfl) (fun _ => rfl)

private theorem poly_pack : PolyComputable codec Codec.bits pack :=
  bits_cons storedSign
    (poly_bitPair (nat_toBits.comp storedNum)
      (poly_bitPair (nat_toBits.comp storedDen) (const [])))

/-- The exporter to bit strings has a polynomial bit-time implementation. -/
theorem poly_toCited : PolyComputable codec Codec.bits toCited :=
  poly_pack.comp Fraction.poly_normalize

/-- Reading the cited bit format into the fraction codec takes polynomial bit
time. Its correctness on cited encodings is `fromCited_encRat`. -/
theorem poly_fromCited : PolyComputable Codec.bits codec fromCited := by
  have hf : PolyComputable Codec.bits Codec.bits bitFst := ⟨bitFst, PolyBit.fst, fun _ => rfl⟩
  have hs : PolyComputable Codec.bits Codec.bits bitSnd := ⟨bitSnd, PolyBit.snd, fun _ => rfl⟩
  have hn := nat_ofBits.comp (hf.comp bits_tail)
  have hd := nat_ofBits.comp (hf.comp (hs.comp bits_tail))
  exact (bits_headD false).pair (hn.pair (nat_sub.comp (hd.pair (const 1))))

/-- Fraction value is a polynomial bit-time conversion to the exact cited
rational codec. -/
theorem poly_value : PolyComputable codec citedCodec Fraction.value :=
  poly_toCited.encode_congr (fun x => x) (fun _ => rfl) toCited_eq_encRat

/-- Importing a rational from its exact cited encoding takes polynomial bit
time. -/
theorem poly_ofRat : PolyComputable citedCodec codec ofRat :=
  poly_fromCited.encode_congr Cited.encRat (fun _ => rfl)
    (fun q => congrArg codec.encode (fromCited_encRat q))

private theorem poly_ofRat_pair :
    PolyComputable (citedCodec.prod citedCodec) (codec.prod codec)
      (fun q : ℚ × ℚ => (ofRat q.1, ofRat q.2)) :=
  (poly_ofRat.comp fst).pair (poly_ofRat.comp snd)

/-- Rational addition on the exact cited codec. -/
theorem poly_rat_add : PolyComputable (citedCodec.prod citedCodec) citedCodec
    (fun q : ℚ × ℚ => q.1 + q.2) :=
  (poly_value.comp (Fraction.poly_add.comp poly_ofRat_pair)).congr
    (fun q => by simp only [Fraction.value_add, value_ofRat])

/-- Rational subtraction on the exact cited codec. -/
theorem poly_rat_sub : PolyComputable (citedCodec.prod citedCodec) citedCodec
    (fun q : ℚ × ℚ => q.1 - q.2) :=
  (poly_value.comp (Fraction.poly_sub.comp poly_ofRat_pair)).congr
    (fun q => by simp only [Fraction.value_sub, value_ofRat])

/-- Rational multiplication on the exact cited codec. -/
theorem poly_rat_mul : PolyComputable (citedCodec.prod citedCodec) citedCodec
    (fun q : ℚ × ℚ => q.1 * q.2) :=
  (poly_value.comp (Fraction.poly_mul.comp poly_ofRat_pair)).congr
    (fun q => by simp only [Fraction.value_mul, value_ofRat])

/-- Rational division on the exact cited codec, with Lean's value at zero. -/
theorem poly_rat_div : PolyComputable (citedCodec.prod citedCodec) citedCodec
    (fun q : ℚ × ℚ => q.1 / q.2) :=
  (poly_value.comp (Fraction.poly_div.comp poly_ofRat_pair)).congr
    (fun q => by simp only [Fraction.value_div, value_ofRat])

/-- The rational order test on the exact cited codec. -/
theorem poly_rat_le : PolyComputable (citedCodec.prod citedCodec) Codec.bool
    (fun q : ℚ × ℚ => decide (q.1 ≤ q.2)) := by
  refine (Fraction.poly_le.comp poly_ofRat_pair).congr ?_
  intro q
  apply Bool.eq_iff_iff.mpr
  change ((ofRat q.1).le (ofRat q.2) = true) ↔ decide (q.1 ≤ q.2) = true
  simp only [Fraction.le_eq_true_iff, value_ofRat, decide_eq_true_eq]

end PurePrivacy1694.PolyRational
