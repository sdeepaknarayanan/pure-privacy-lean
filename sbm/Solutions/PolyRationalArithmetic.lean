import Solutions.PolyRational
import Solutions.PolyNatDivision
import Solutions.PolyNatGCD

set_option autoImplicit false

/-!
# Signed arithmetic on exact fractions

Addition combines signed cross products. Reduced operations then divide both
magnitudes by their GCD and clear the sign bit at zero. The cost lemmas refer
to the precise encodings in `PolyRational.codec`.
-/

namespace PurePrivacy1694.PolyRational.Fraction

open PolyComputable

private abbrev inputCodec := codec.prod codec

private theorem den_pos (x : Fraction) : 0 < x.den := Nat.zero_lt_succ _

private def signedRat (negative : Bool) (r : ℚ) : ℚ :=
  bif negative then -r else r

private theorem value_def (x : Fraction) :
    x.value = signedRat x.negative (x.num : ℚ) / (x.den : ℚ) := rfl

private theorem negativePC : PolyComputable codec Codec.bool negative := fst
private theorem numPC : PolyComputable codec Codec.nat num := fst.comp snd
private theorem predDenPC : PolyComputable codec Codec.nat (fun x => x.2.2) :=
  snd.comp snd
private theorem denPC : PolyComputable codec Codec.nat den := nat_succ.comp predDenPC

/-- Clear the sign bit exactly when the numerator is zero. -/
def clearZeroSign (x : Fraction) : Fraction :=
  (x.negative && !decide (x.num = 0), x.num, x.2.2)

theorem value_clearZeroSign (x : Fraction) : x.clearZeroSign.value = x.value := by
  rcases x with ⟨s, n, d⟩
  by_cases h : n = 0
  · subst n
    cases s <;> simp [clearZeroSign, value_def, signedRat, negative, num]
  · simp [clearZeroSign, negative, num, den, h, value_def]

/-- Canonicalize a fraction by reducing its magnitudes and clearing the zero sign. -/
def normalize (x : Fraction) : Fraction := x.reduce.clearZeroSign

theorem value_normalize (x : Fraction) : x.normalize.value = x.value :=
  (value_clearZeroSign x.reduce).trans (value_reduce x)

theorem normalize_coprime (x : Fraction) : x.normalize.num.Coprime x.normalize.den :=
  reduce_coprime x

theorem normalize_zero_sign (x : Fraction) (h : x.normalize.num = 0) :
    x.normalize.negative = false := by
  change x.reduce.num = 0 at h
  change (x.reduce.negative && !decide (x.reduce.num = 0)) = false
  simp [h]

theorem poly_clearZeroSign : PolyComputable codec codec clearZeroSign :=
  ((bool_fun₂ fun s z => s && !z).comp (negativePC.pair (nat_isZero.comp numPC))).pair
    (numPC.pair predDenPC)

theorem poly_normalize : PolyComputable codec codec normalize :=
  poly_clearZeroSign.comp
    (poly_reduce (Euclid.polyComputable_gcd_of_mod nat_mod) nat_div)

private theorem codec_length (x : Fraction) :
    (codec.encode x).length = 4 + 2 * x.num.size + x.2.2.size := by
  simp only [codec, Codec.prod_encode_length, Codec.bool_encode, List.length_cons,
    List.length_nil, Codec.nat_encode_length, num]
  omega

/-- Normalization cannot increase the length of the fraction encoding. -/
theorem normalize_length_le (x : Fraction) :
    (codec.encode x.normalize).length ≤ (codec.encode x).length := by
  have hn : x.normalize.num ≤ x.num := Nat.div_le_self _ _
  have hd : x.normalize.2.2 ≤ x.2.2 := by
    change x.den / x.num.gcd x.den - 1 ≤ x.2.2
    have h := Nat.sub_le_sub_right (Nat.div_le_self x.den (x.num.gcd x.den)) 1
    simpa [den] using h
  rw [codec_length, codec_length]
  have hns := Nat.size_le_size hn
  have hds := Nat.size_le_size hd
  omega

/-- Negation by flipping the sign bit. Normalize if a canonical zero is needed. -/
def neg (x : Fraction) : Fraction := (!x.negative, x.num, x.2.2)

theorem value_neg (x : Fraction) : x.neg.value = -x.value := by
  rcases x with ⟨s, n, d⟩
  cases s <;> simp [neg, value_def, signedRat, negative, num, den, neg_div]

theorem poly_neg : PolyComputable codec codec neg :=
  ((bool_fun Bool.not).comp negativePC).pair (numPC.pair predDenPC)

private def signedAdd (sx sy : Bool) (a b : ℕ) : Bool × ℕ :=
  let difference := bif decide (a ≤ b) then (sy, b - a) else (sx, a - b)
  bif sx then
    bif sy then (true, a + b) else difference
  else
    bif sy then difference else (false, a + b)

private theorem signedAdd_value (sx sy : Bool) (a b : ℕ) :
    let z := signedAdd sx sy a b
    signedRat z.1 (z.2 : ℚ) = signedRat sx (a : ℚ) + signedRat sy (b : ℚ) := by
  cases sx <;> cases sy
  · simp [signedAdd, signedRat]
  · by_cases h : a ≤ b
    · simp [signedAdd, signedRat, h, Nat.cast_sub h]
      ring
    · have h' : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_ge h)
      simp [signedAdd, signedRat, h, Nat.cast_sub h']
      ring
  · by_cases h : a ≤ b
    · simp [signedAdd, signedRat, h, Nat.cast_sub h]
      ring
    · have h' : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_ge h)
      simp [signedAdd, signedRat, h, Nat.cast_sub h']
      ring
  · simp [signedAdd, signedRat]
    ring

private theorem signedAdd_num_le (sx sy : Bool) (a b : ℕ) :
    (signedAdd sx sy a b).2 ≤ a + b := by
  cases sx <;> cases sy <;> by_cases h : a ≤ b <;> simp [signedAdd, h] <;> omega

/-- Signed addition over the common denominator, before reduction. -/
def addRaw (x y : Fraction) : Fraction :=
  let s := signedAdd x.negative y.negative (x.num * y.den) (y.num * x.den)
  (s.1, s.2, x.den * y.den - 1)

private theorem addRaw_den (x y : Fraction) : (x.addRaw y).den = x.den * y.den :=
  Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.mul_pos x.den_pos y.den_pos))

theorem value_addRaw (x y : Fraction) : (x.addRaw y).value = x.value + y.value := by
  have hx : (x.den : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt x.den_pos)
  have hy : (y.den : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt y.den_pos)
  let z := signedAdd x.negative y.negative (x.num * y.den) (y.num * x.den)
  have hz : signedRat z.1 (z.2 : ℚ) =
      signedRat x.negative (x.num : ℚ) * y.den + signedRat y.negative (y.num : ℚ) * x.den := by
    dsimp only [z]
    rw [signedAdd_value]
    push_cast
    cases x.negative <;> cases y.negative <;> simp [signedRat, neg_mul]
  simp only [value_def, addRaw_den, Nat.cast_mul]
  change signedRat z.1 (z.2 : ℚ) / ((x.den : ℚ) * y.den) = _
  rw [hz, div_add_div _ _ hx hy]
  ring

private theorem poly_addRaw :
    PolyComputable inputCodec codec (fun xy : Fraction × Fraction => xy.1.addRaw xy.2) := by
  have sx : PolyComputable inputCodec Codec.bool (fun xy => xy.1.negative) :=
    negativePC.comp fst
  have sy : PolyComputable inputCodec Codec.bool (fun xy => xy.2.negative) :=
    negativePC.comp snd
  have a : PolyComputable inputCodec Codec.nat (fun xy => xy.1.num * xy.2.den) :=
    nat_mul.comp ((numPC.comp fst).pair (denPC.comp snd))
  have b : PolyComputable inputCodec Codec.nat (fun xy => xy.2.num * xy.1.den) :=
    nat_mul.comp ((numPC.comp snd).pair (denPC.comp fst))
  have d : PolyComputable inputCodec Codec.nat (fun xy => xy.1.den * xy.2.den) :=
    nat_mul.comp ((denPC.comp fst).pair (denPC.comp snd))
  let resultCodec := Codec.bool.prod Codec.nat
  have difference : PolyComputable inputCodec resultCodec (fun xy =>
      let a := xy.1.num * xy.2.den
      let b := xy.2.num * xy.1.den
      bif decide (a ≤ b) then (xy.2.negative, b - a) else (xy.1.negative, a - b)) :=
    cond (nat_le.comp (a.pair b)) (sy.pair (nat_sub.comp (b.pair a)))
      (sx.pair (nat_sub.comp (a.pair b)))
  have result : PolyComputable inputCodec resultCodec (fun xy =>
      signedAdd xy.1.negative xy.2.negative (xy.1.num * xy.2.den) (xy.2.num * xy.1.den)) := by
    have hsum := nat_add.comp (a.pair b)
    exact cond sx (cond sy ((const true).pair hsum) difference)
      (cond sy difference ((const false).pair hsum))
  exact (fst.comp result).pair ((snd.comp result).pair (nat_sub.comp (d.pair (const 1))))

/-- Canonical exact addition. -/
def add (x y : Fraction) : Fraction := (x.addRaw y).normalize

/-- Canonical exact subtraction. -/
def sub (x y : Fraction) : Fraction := x.add y.neg

/-- Canonical exact multiplication. -/
def mulNormalized (x y : Fraction) : Fraction := (x.mul y).normalize

theorem value_add (x y : Fraction) : (x.add y).value = x.value + y.value :=
  (value_normalize (x.addRaw y)).trans (value_addRaw x y)

theorem value_sub (x y : Fraction) : (x.sub y).value = x.value - y.value := by
  rw [sub, value_add, value_neg, sub_eq_add_neg]

theorem value_mulNormalized (x y : Fraction) :
    (x.mulNormalized y).value = x.value * y.value :=
  (value_normalize (x.mul y)).trans (value_mul x y)

theorem poly_add : PolyComputable (codec.prod codec) codec
    (fun xy : Fraction × Fraction => xy.1.add xy.2) :=
  poly_normalize.comp poly_addRaw

theorem poly_sub : PolyComputable (codec.prod codec) codec
    (fun xy : Fraction × Fraction => xy.1.sub xy.2) :=
  poly_add.comp (fst.pair (poly_neg.comp snd))

theorem poly_mulNormalized : PolyComputable (codec.prod codec) codec
    (fun xy : Fraction × Fraction => xy.1.mulNormalized xy.2) :=
  poly_normalize.comp poly_mul

/-! ### Division -/

/-- Exact reciprocal. The reciprocal of zero follows the convention on `ℚ`. -/
def invRaw (x : Fraction) : Fraction :=
  bif decide (x.num = 0) then (false, 0, 0) else (x.negative, x.den, x.num - 1)

theorem value_invRaw (x : Fraction) : x.invRaw.value = x.value⁻¹ := by
  rcases x with ⟨s, n, d⟩
  by_cases hn : n = 0
  · subst n
    cases s <;> simp [invRaw, value_def, signedRat, negative, num, den]
  · have h : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
    cases s <;> simp [invRaw, value_def, signedRat, negative, num, den, hn, h, inv_div]
    simp [div_eq_mul_inv]
    ring

theorem poly_invRaw : PolyComputable codec codec invRaw :=
  cond (nat_isZero.comp numPC) (const (false, 0, 0))
    (negativePC.pair (denPC.pair (nat_sub.comp (numPC.pair (const 1)))))

/-- Canonical exact division, with zero divisor mapped to zero. -/
def div (x y : Fraction) : Fraction := (x.mul y.invRaw).normalize

theorem value_div (x y : Fraction) : (x.div y).value = x.value / y.value := by
  rw [div, value_normalize, value_mul, value_invRaw, div_eq_mul_inv]

theorem poly_div : PolyComputable (codec.prod codec) codec
    (fun xy : Fraction × Fraction => xy.1.div xy.2) :=
  poly_normalize.comp (poly_mul.comp (fst.pair (poly_invRaw.comp snd)))

/-! ### Bounds on intermediate encoding lengths -/

private theorem size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  calc
    a * b ≤ 2 ^ a.size * b := Nat.mul_le_mul_right b (Nat.lt_size_self a).le
    _ < 2 ^ a.size * 2 ^ b.size :=
      Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self b) (by positivity)

private theorem size_add_le_max (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  apply Nat.size_le.mpr
  rw [pow_succ]
  have ha : a < 2 ^ max a.size b.size := Nat.size_le.mp (le_max_left _ _)
  have hb : b < 2 ^ max a.size b.size := Nat.size_le.mp (le_max_right _ _)
  omega

private theorem size_den_le (x : Fraction) : x.den.size ≤ x.2.2.size + 1 := by
  change (x.2.2 + 1).size ≤ x.2.2.size + 1
  apply Nat.size_le.mpr
  rw [pow_succ]
  have h := Nat.lt_size_self x.2.2
  have hpos : 0 < 2 ^ x.2.2.size := by positivity
  omega

private def fieldsSize (x y : Fraction) : ℕ :=
  x.num.size + y.num.size + x.den.size + y.den.size

private theorem length_le_of_sizes (x y r : Fraction)
    (hn : r.num.size ≤ fieldsSize x y + 1) (hd : r.2.2.size ≤ fieldsSize x y) :
    (codec.encode r).length ≤ 3 * ((codec.encode x).length + (codec.encode y).length) := by
  have hx := size_den_le x
  have hy := size_den_le y
  unfold fieldsSize at hn hd
  rw [codec_length, codec_length, codec_length]
  omega

private theorem addRaw_length_le (x y : Fraction) :
    (codec.encode (x.addRaw y)).length ≤
      3 * ((codec.encode x).length + (codec.encode y).length) := by
  apply length_le_of_sizes
  · have h := Nat.size_le_size (signedAdd_num_le x.negative y.negative
      (x.num * y.den) (y.num * x.den))
    have hs := size_add_le_max (x.num * y.den) (y.num * x.den)
    have h₁ := size_mul_le x.num y.den
    have h₂ := size_mul_le y.num x.den
    change (signedAdd x.negative y.negative (x.num * y.den) (y.num * x.den)).2.size ≤ _
    unfold fieldsSize
    omega
  · change (x.den * y.den - 1).size ≤ _
    have h := (Nat.size_le_size (Nat.sub_le (x.den * y.den) 1)).trans (size_mul_le x.den y.den)
    unfold fieldsSize
    omega

private theorem mul_length_le (x y : Fraction) :
    (codec.encode (x.mul y)).length ≤
      3 * ((codec.encode x).length + (codec.encode y).length) := by
  apply length_le_of_sizes
  · change (x.num * y.num).size ≤ _
    have h := size_mul_le x.num y.num
    unfold fieldsSize
    omega
  · change (x.den * y.den - 1).size ≤ _
    have h := (Nat.size_le_size (Nat.sub_le (x.den * y.den) 1)).trans (size_mul_le x.den y.den)
    unfold fieldsSize
    omega

/-- The reduced sum has a linear bound in the combined input encoding length. -/
theorem add_length_le (x y : Fraction) :
    (codec.encode (x.add y)).length ≤
      3 * ((codec.encode x).length + (codec.encode y).length) :=
  (normalize_length_le (x.addRaw y)).trans (addRaw_length_le x y)

/-- Negation preserves the length of the fraction encoding. -/
theorem neg_length (x : Fraction) : (codec.encode x.neg).length = (codec.encode x).length := by
  rw [codec_length, codec_length]
  rfl

theorem sub_length_le (x y : Fraction) :
    (codec.encode (x.sub y)).length ≤
      3 * ((codec.encode x).length + (codec.encode y).length) := by
  simpa only [sub, neg_length] using add_length_le x y.neg

theorem mulNormalized_length_le (x y : Fraction) :
    (codec.encode (x.mulNormalized y)).length ≤
      3 * ((codec.encode x).length + (codec.encode y).length) :=
  (normalize_length_le (x.mul y)).trans (mul_length_le x y)

private theorem invRaw_length_le (x : Fraction) :
    (codec.encode x.invRaw).length ≤ 2 * (codec.encode x).length := by
  by_cases h : x.num = 0
  · rw [show x.invRaw = (false, 0, 0) by simp [invRaw, h], codec_length, codec_length]
    simp [num]
    omega
  · rw [show x.invRaw = (x.negative, x.den, x.num - 1) by simp [invRaw, h],
      codec_length, codec_length]
    have hd := size_den_le x
    have hn := Nat.size_le_size (Nat.sub_le x.num 1)
    change 4 + 2 * x.den.size + (x.num - 1).size ≤ 2 * (4 + 2 * x.num.size + x.2.2.size)
    omega

theorem div_length_le (x y : Fraction) :
    (codec.encode (x.div y)).length ≤
      6 * ((codec.encode x).length + (codec.encode y).length) := by
  have h := (normalize_length_le (x.mul y.invRaw)).trans (mul_length_le x y.invRaw)
  have hy := invRaw_length_le y
  change (codec.encode (x.mul y.invRaw).normalize).length ≤ _
  omega

end PurePrivacy1694.PolyRational.Fraction
