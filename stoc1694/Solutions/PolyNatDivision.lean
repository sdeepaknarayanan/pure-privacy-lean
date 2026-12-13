import Solutions.PolyNat

set_option autoImplicit false

/-!
# Natural quotient and remainder in PolyBit

Binary long division processes the dividend from its most significant bit.
Every step doubles the current remainder and adds the incoming bit, then
performs at most one subtraction of the divisor. The quotient bits are
accumulated in the little-endian order used by the existing binary codec.
-/

namespace PurePrivacy1694

open Polynomial

/-- Unread dividend bits in most-significant-first order, accumulated quotient bits in
least-significant-first order, remainder, and divisor. -/
private abbrev DivisionState := List Bool × List Bool × ℕ × ℕ

private abbrev divisionCodec : Codec DivisionState :=
  Codec.bits.prod (Codec.bits.prod (Codec.nat.prod Codec.nat))

private def trial (b : Bool) (r : ℕ) : ℕ := b.toNat + 2 * r

private def quotientBit (b : Bool) (r d : ℕ) : Bool := decide (d ≤ trial b r)

private def nextRemainder (b : Bool) (r d : ℕ) : ℕ :=
  bif quotientBit b r d then trial b r - d else trial b r

private def divisionStep (s : DivisionState) : DivisionState :=
  bif s.1.isEmpty then s else
    (s.1.tail, quotientBit (s.1.headD false) s.2.2.1 s.2.2.2 :: s.2.1,
      nextRemainder (s.1.headD false) s.2.2.1 s.2.2.2, s.2.2.2)

open PolyComputable in
private theorem divisionStep_pc : PolyComputable divisionCodec divisionCodec divisionStep := by
  have bits : PolyComputable divisionCodec Codec.bits (fun s => s.1) := fst
  have quot : PolyComputable divisionCodec Codec.bits (fun s => s.2.1) := fst.comp snd
  have rem : PolyComputable divisionCodec Codec.nat (fun s => s.2.2.1) := fst.comp (snd.comp snd)
  have divisor : PolyComputable divisionCodec Codec.nat (fun s => s.2.2.2) := snd.comp (snd.comp snd)
  have incoming := (bits_headD false).comp bits
  have double : PolyComputable divisionCodec Codec.nat (fun s => 2 * s.2.2.1) :=
    nat_mul.comp ((const 2).pair rem)
  have next : PolyComputable divisionCodec Codec.nat (fun s => trial (s.1.headD false) s.2.2.1) :=
    nat_add.comp (((bool_fun Bool.toNat).comp incoming).pair double)
  have take : PolyComputable divisionCodec Codec.bool
      (fun s => quotientBit (s.1.headD false) s.2.2.1 s.2.2.2) :=
    nat_le.comp (divisor.pair next)
  have remainder : PolyComputable divisionCodec Codec.nat
      (fun s => nextRemainder (s.1.headD false) s.2.2.1 s.2.2.2) :=
    cond take (nat_sub.comp (next.pair divisor)) next
  exact cond (bits_isEmpty.comp bits) id
    ((bits_tail.comp bits).pair ((bits_cons take quot).pair (remainder.pair divisor)))

private theorem size_trial (b : Bool) (r : ℕ) : (trial b r).size ≤ r.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have h := Nat.lt_size_self r
  have hb := b.toNat_le
  unfold trial
  omega

private theorem size_nextRemainder (b : Bool) (r d : ℕ) :
    (nextRemainder b r d).size ≤ r.size + 1 := by
  apply le_trans _ (size_trial b r)
  apply Nat.size_le_size
  cases h : quotientBit b r d <;> simp [nextRemainder, h]

/-- Processing a bit uses one incoming bit and grows the stored quotient and remainder
by at most one bit each. -/
private def divisionPotential (s : DivisionState) : ℕ :=
  2 * s.1.length + s.2.1.length + s.2.2.1.size + s.2.2.2.size

private theorem divisionStep_potential (s : DivisionState) :
    divisionPotential (divisionStep s) ≤ divisionPotential s := by
  rcases s with ⟨_ | ⟨b, l⟩, q, r, d⟩
  · exact le_rfl
  · have h := size_nextRemainder b r d
    simp only [divisionStep, List.isEmpty_cons, cond_false, List.tail_cons, List.headD_cons,
      divisionPotential, List.length_cons]
    omega

/-- The quotient/remainder invariant after processing one binary digit. -/
private theorem round_correct (b : Bool) (q : List Bool) {r d : ℕ} (hr : r < d) :
    let r' := nextRemainder b r d
    r' < d ∧ ofBits (quotientBit b r d :: q) * d + r' =
      b.toNat + 2 * (ofBits q * d + r) := by
  by_cases h : d ≤ trial b r
  · have ht : trial b r < 2 * d := by
      have hb := b.toNat_le
      unfold trial
      omega
    simp only [nextRemainder, quotientBit, h, decide_true, cond_true, ofBits_cons,
      Bool.toNat_true]
    constructor
    · omega
    · have hs := Nat.sub_add_cancel h
      rw [Nat.add_mul, Nat.mul_assoc, one_mul]
      unfold trial at hs ⊢
      omega
  · simp only [nextRemainder, quotientBit, h, decide_false, cond_false, ofBits_cons,
      Bool.toNat_false, zero_add]
    constructor
    · omega
    · unfold trial
      ring

private def divisionFinish (s : DivisionState) : DivisionState :=
  divisionStep^[s.1.length] s

private theorem divisionFinish_cons (b : Bool) (l q : List Bool) (r d : ℕ) :
    divisionFinish (b :: l, q, r, d) =
      divisionFinish (l, quotientBit b r d :: q, nextRemainder b r d, d) := by
  unfold divisionFinish
  rw [show (b :: l).length = l.length + 1 from rfl, Function.iterate_succ_apply]
  rfl

private theorem divisionFinish_empty (l q : List Bool) (r d : ℕ) :
    (divisionFinish (l, q, r, d)).1 = [] := by
  induction l generalizing q r with
  | nil => rfl
  | cons b l ih =>
    rw [divisionFinish_cons]
    exact ih _ _

private theorem divisionFinish_correct (l q : List Bool) {r d : ℕ} (hr : r < d) :
    let out := divisionFinish (l, q, r, d)
    out.2.2.1 < d ∧ ofBits out.2.1 * d + out.2.2.1 =
      ofBits l.reverse + 2 ^ l.length * (ofBits q * d + r) := by
  induction l generalizing q r with
  | nil => simpa [divisionFinish] using hr
  | cons b l ih =>
    have h := round_correct b q hr
    dsimp only at h
    have hs := ih (quotientBit b r d :: q) h.1
    dsimp only at hs ⊢
    rw [divisionFinish_cons]
    refine ⟨hs.1, hs.2.trans ?_⟩
    rw [h.2, List.reverse_cons, ofBits_append, List.length_reverse,
      List.length_cons, pow_succ]
    simp only [ofBits_cons, ofBits_nil, mul_zero, add_zero]
    ring

private theorem divisionFinish_pc : PolyComputable divisionCodec divisionCodec divisionFinish :=
  divisionStep_pc.iterate_fixed_of_potential X (2 * X + 3) divisionPotential divisionStep_potential
    (fun s => by
      rcases s with ⟨l, q, r, d⟩
      simp only [divisionCodec, Codec.prod_encode, Codec.bits_encode,
        Codec.nat_encode_length, bitPair_length, divisionPotential,
        eval_add, eval_mul, eval_X, eval_ofNat]
      omega)
    (fun s => by
      rcases s with ⟨l, q, r, d⟩
      simp only [divisionCodec, Codec.prod_encode, Codec.bits_encode,
        Codec.nat_encode_length, bitPair_length, divisionPotential]
      omega)
    (fun s => by
      rcases s with ⟨l, q, r, d⟩
      refine ⟨l.length, ?_, rfl, ?_⟩
      · simp only [divisionCodec, Codec.prod_encode, Codec.bits_encode, bitPair_length, eval_X]
        omega
      · unfold divisionStep
        rw [divisionFinish_empty]
        rfl)

private def divMod (n d : ℕ) : ℕ × ℕ :=
  bif decide (d = 0) then (0, n) else
    let out := divisionFinish (n.bits.reverse, [], 0, d)
    (ofBits out.2.1, out.2.2.1)

private theorem divMod_eq (n d : ℕ) : divMod n d = (n / d, n % d) := by
  by_cases hd : d = 0
  · simp [divMod, hd]
  · have h := divisionFinish_correct n.bits.reverse [] (Nat.pos_of_ne_zero hd)
    simp only [List.reverse_reverse, ofBits_bits, ofBits_nil, zero_mul, mul_zero, add_zero] at h
    simp only [divMod, hd, decide_false, cond_false]
    let out := divisionFinish (n.bits.reverse, [], 0, d)
    change (ofBits out.2.1, out.2.2.1) = (n / d, n % d)
    change out.2.2.1 < d ∧ ofBits out.2.1 * d + out.2.2.1 = n at h
    have hq : n / d = ofBits out.2.1 :=
      Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul]; omega)
    have hr : n % d = out.2.2.1 := by
      rw [Nat.mod_eq_sub_div_mul, hq]
      omega
    rw [hq, hr]

namespace PolyComputable

/-- Natural quotient and remainder are jointly computable in polynomial bit time.
The zero-divisor case follows Lean's convention `(n / 0, n % 0) = (0, n)`. -/
theorem nat_divMod : PolyComputable (Codec.nat.prod Codec.nat) (Codec.nat.prod Codec.nat)
    (fun n => (n.1 / n.2, n.1 % n.2)) := by
  have start : PolyComputable (Codec.nat.prod Codec.nat) divisionCodec
      (fun s => (s.1.bits.reverse, [], 0, s.2)) :=
    (bits_reverse.comp (nat_toBits.comp fst)).pair
      ((const []).pair ((const 0).pair snd))
  have output : PolyComputable divisionCodec (Codec.nat.prod Codec.nat)
      (fun s => (ofBits s.2.1, s.2.2.1)) :=
    (nat_ofBits.comp (fst.comp snd)).pair (fst.comp (snd.comp snd))
  exact (cond (nat_isZero.comp snd) ((const 0).pair fst)
    (output.comp (divisionFinish_pc.comp start))).congr (fun t => divMod_eq t.1 t.2)

/-- Natural quotient is computable in polynomial bit time. -/
theorem nat_div : PolyComputable (Codec.nat.prod Codec.nat) Codec.nat
    (fun n => n.1 / n.2) := fst.comp nat_divMod

/-- Natural remainder is computable in polynomial bit time. -/
theorem nat_mod : PolyComputable (Codec.nat.prod Codec.nat) Codec.nat
    (fun n => n.1 % n.2) := snd.comp nat_divMod

end PolyComputable
end PurePrivacy1694
