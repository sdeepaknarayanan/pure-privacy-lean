import Solutions.PolyNat

set_option autoImplicit false

/-!
# Exact fractions in the PolyBit model

This module provides multiplication and comparison for exact fractions using
the existing binary natural-number routines. A fraction stores a sign, a
numerator magnitude, and the predecessor of its positive denominator.
-/

namespace PurePrivacy1694.PolyRational

/-- The sign bit is true for a negative numerator. The final field stores the
denominator minus one. Both signs are permitted for zero. -/
abbrev Fraction := Bool × ℕ × ℕ

/-- The product of the project's Boolean codec and two binary natural codecs. -/
def codec : Codec Fraction := Codec.bool.prod (Codec.nat.prod Codec.nat)

namespace Fraction

/-- True indicates a negative numerator. -/
def negative (x : Fraction) : Bool := x.1

/-- The unsigned numerator. -/
def num (x : Fraction) : ℕ := x.2.1

/-- The strictly positive denominator. -/
def den (x : Fraction) : ℕ := x.2.2 + 1

private theorem den_pos (x : Fraction) : 0 < x.den := Nat.zero_lt_succ _

private def signed (negative : Bool) (r : ℚ) : ℚ :=
  bif negative then -r else r

/-- The rational represented by the fraction. -/
def value (x : Fraction) : ℚ := signed x.negative (x.num : ℚ) / (x.den : ℚ)

/-- Exact multiplication, leaving the numerator and denominator unreduced. -/
def mul (x y : Fraction) : Fraction :=
  (bif x.negative then !y.negative else y.negative, x.num * y.num, x.den * y.den - 1)

private theorem den_mul (x y : Fraction) : (x.mul y).den = x.den * y.den :=
  Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.mul_pos x.den_pos y.den_pos))

/-- Multiplication of the representations agrees with rational multiplication. -/
theorem value_mul (x y : Fraction) : (x.mul y).value = x.value * y.value := by
  simp only [value]
  rw [den_mul]
  simp only [mul, negative, num, Nat.cast_mul, div_mul_div_comm]
  cases x.1 <;> cases y.1 <;> simp [signed, neg_mul, mul_neg]

private def signedLE (sx sy : Bool) (a b : ℕ) : Bool :=
  bif sx then
    bif sy then decide (b ≤ a) else true
  else
    bif sy then decide (a + b = 0) else decide (a ≤ b)

/-- Compare fractions by cross multiplication of the numerator magnitudes. -/
def le (x y : Fraction) : Bool :=
  signedLE x.negative y.negative (x.num * y.den) (y.num * x.den)

private theorem signedLE_correct (sx sy : Bool) (a b : ℕ) :
    signedLE sx sy a b = true ↔ signed sx (a : ℚ) ≤ signed sy (b : ℚ) := by
  cases sx <;> cases sy
  · simp [signedLE, signed]
  · simp only [signedLE, signed, Bool.cond_false, Bool.cond_true, decide_eq_true_eq]
    constructor
    · intro h
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      simp [ha, hb]
    · intro h
      have ha : (0 : ℚ) ≤ a := Nat.cast_nonneg a
      have hb : (0 : ℚ) ≤ b := Nat.cast_nonneg b
      have hz : (a : ℚ) + (b : ℚ) = 0 := by linarith
      exact_mod_cast hz
  · have ha : -(a : ℚ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg a)
    have hb : (0 : ℚ) ≤ b := Nat.cast_nonneg b
    simp [signedLE, signed, ha.trans hb]
  · simp [signedLE, signed]

/-- Comparison is exact, even when the two fractions use different encodings
of the same rational. -/
theorem le_eq_true_iff (x y : Fraction) : x.le y = true ↔ x.value ≤ y.value := by
  rw [le, signedLE_correct, value, value,
    div_le_div_iff₀ (by exact_mod_cast x.den_pos) (by exact_mod_cast y.den_pos)]
  push_cast
  cases x.negative <;> cases y.negative <;> simp [signed, neg_mul]

open PolyComputable

private theorem poly_negative : PolyComputable codec Codec.bool negative := fst

private theorem poly_num : PolyComputable codec Codec.nat num := fst.comp snd

private theorem poly_den : PolyComputable codec Codec.nat den :=
  nat_succ.comp (snd.comp snd)

/-- Exact fraction multiplication has a PolyBit implementation on `codec`. -/
theorem poly_mul : PolyComputable (codec.prod codec) codec
    (fun xy : Fraction × Fraction => xy.1.mul xy.2) := by
  have sx : PolyComputable (codec.prod codec) Codec.bool
      (fun xy => xy.1.negative) := poly_negative.comp fst
  have sy : PolyComputable (codec.prod codec) Codec.bool
      (fun xy => xy.2.negative) := poly_negative.comp snd
  have hn : PolyComputable (codec.prod codec) Codec.nat
      (fun xy => xy.1.num * xy.2.num) :=
    nat_mul.comp ((poly_num.comp fst).pair (poly_num.comp snd))
  have hd : PolyComputable (codec.prod codec) Codec.nat
      (fun xy => xy.1.den * xy.2.den) :=
    nat_mul.comp ((poly_den.comp fst).pair (poly_den.comp snd))
  exact (cond sx ((bool_fun Bool.not).comp sy) sy).pair (hn.pair (nat_sub.comp (hd.pair (const 1))))

/-- Exact fraction comparison has a PolyBit implementation on `codec`. -/
theorem poly_le : PolyComputable (codec.prod codec) Codec.bool
    (fun xy : Fraction × Fraction => xy.1.le xy.2) := by
  have sx : PolyComputable (codec.prod codec) Codec.bool
      (fun xy => xy.1.negative) := poly_negative.comp fst
  have sy : PolyComputable (codec.prod codec) Codec.bool
      (fun xy => xy.2.negative) := poly_negative.comp snd
  have left : PolyComputable (codec.prod codec) Codec.nat
      (fun xy => xy.1.num * xy.2.den) :=
    nat_mul.comp ((poly_num.comp fst).pair (poly_den.comp snd))
  have right : PolyComputable (codec.prod codec) Codec.nat
      (fun xy => xy.2.num * xy.1.den) :=
    nat_mul.comp ((poly_num.comp snd).pair (poly_den.comp fst))
  exact cond sx
    (cond sy (nat_le.comp (right.pair left)) (const true))
    (cond sy (nat_isZero.comp (nat_add.comp (left.pair right)))
      (nat_le.comp (left.pair right)))


/-- Reduce the magnitude and denominator by their GCD. The input sign is kept. -/
def reduce (x : Fraction) : Fraction :=
  let g := x.num.gcd x.den
  (x.negative, x.num / g, x.den / g - 1)

private theorem reduce_den (x : Fraction) : x.reduce.den = x.den / x.num.gcd x.den :=
  Nat.sub_add_cancel <| Nat.succ_le_of_lt <|
    Nat.div_pos (Nat.gcd_le_right _ x.den_pos) (Nat.gcd_pos_of_pos_right _ x.den_pos)

/-- Reduction preserves the value represented by the fraction. -/
theorem value_reduce (x : Fraction) : x.reduce.value = x.value := by
  let g := x.num.gcd x.den
  have hg : (g : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.gcd_pos_of_pos_right x.num x.den_pos) : g ≠ 0)
  have hn : ((x.num / g : ℕ) : ℚ) * (g : ℚ) = x.num := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left x.num x.den)
  have hd : ((x.den / g : ℕ) : ℚ) * (g : ℚ) = x.den := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right x.num x.den)
  have h : ((x.num / g : ℕ) : ℚ) / ((x.den / g : ℕ) : ℚ) =
      (x.num : ℚ) / (x.den : ℚ) := by
    calc
      _ = (((x.num / g : ℕ) : ℚ) * (g : ℚ)) /
          (((x.den / g : ℕ) : ℚ) * (g : ℚ)) :=
        (mul_div_mul_right _ _ hg).symm
      _ = _ := by rw [hn, hd]
  simp only [value, reduce_den]
  change signed x.negative ((x.num / g : ℕ) : ℚ) / ((x.den / g : ℕ) : ℚ) =
    signed x.negative (x.num : ℚ) / (x.den : ℚ)
  cases x.negative <;> simp [signed, neg_div, h]

/-- The reduced numerator magnitude and denominator are coprime. -/
theorem reduce_coprime (x : Fraction) : x.reduce.num.Coprime x.reduce.den := by
  rw [reduce_den]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right x.num x.den_pos)

/-- Fraction reduction has a PolyBit implementation given polynomial bit-time
implementations of natural GCD and quotient. -/
theorem poly_reduce
    (hgcd : PolyComputable (Codec.nat.prod Codec.nat) Codec.nat (fun p => p.1.gcd p.2))
    (hdiv : PolyComputable (Codec.nat.prod Codec.nat) Codec.nat (fun p => p.1 / p.2)) :
    PolyComputable codec codec reduce := by
  have g := hgcd.comp (poly_num.pair poly_den)
  have n := hdiv.comp (poly_num.pair g)
  have d := hdiv.comp (poly_den.pair g)
  exact poly_negative.pair (n.pair (nat_sub.comp (d.pair (const 1))))

end Fraction
end PurePrivacy1694.PolyRational
