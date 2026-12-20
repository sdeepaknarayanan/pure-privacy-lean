import Solutions.PolyNat

set_option autoImplicit false

/-! # The polynomial bit cost of Euclid's algorithm on binary naturals

Two remainder steps reduce the second argument by at least a factor of two.
The fixed-point loop therefore needs at most the binary length of that argument
many pairs of steps. -/

namespace PurePrivacy1694

open Polynomial

namespace Euclid

private abbrev code := Codec.nat.prod Codec.nat

private def step (s : ℕ × ℕ) : ℕ × ℕ :=
  if s.2 = 0 then s else (s.2, s.1 % s.2)

private def twoSteps (s : ℕ × ℕ) : ℕ × ℕ := step (step s)

private theorem gcd_step (s : ℕ × ℕ) :
    (step s).1.gcd (step s).2 = s.1.gcd s.2 := by
  rcases s with ⟨a, b⟩
  by_cases h : b = 0
  · simp [step, h]
  · simp only [step, h, if_false]
    calc
      b.gcd (a % b) = (a % b).gcd b := Nat.gcd_comm _ _
      _ = b.gcd a := (Nat.gcd_rec b a).symm
      _ = a.gcd b := Nat.gcd_comm _ _

private theorem gcd_twoSteps (s : ℕ × ℕ) :
    (twoSteps s).1.gcd (twoSteps s).2 = s.1.gcd s.2 :=
  (gcd_step (step s)).trans (gcd_step s)

private theorem twoSteps_halves (s : ℕ × ℕ) : 2 * (twoSteps s).2 ≤ s.2 := by
  rcases s with ⟨a, b⟩
  by_cases hb : b = 0
  · simp [twoSteps, step, hb]
  by_cases hr : a % b = 0
  · simp [twoSteps, step, hb, hr]
  simp only [twoSteps, step, hb, hr, if_false]
  have hrb : a % b < b := Nat.mod_lt _ (by omega)
  by_cases h : 2 * (a % b) ≤ b
  · have hlt : b % (a % b) < a % b := Nat.mod_lt _ (by omega)
    omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_lt hrb), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem finishes (k : ℕ) (s : ℕ × ℕ) (h : s.2 < 2 ^ k) :
    twoSteps^[k] s = (s.1.gcd s.2, 0) := by
  induction k generalizing s with
  | zero =>
    obtain ⟨a, b⟩ := s
    have hz : b = 0 := by simpa using h
    simp [hz]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hh := twoSteps_halves s
    rw [pow_succ] at h
    rw [ih (twoSteps s) (by omega), gcd_twoSteps]

private def maxSize (s : ℕ × ℕ) := max s.1.size s.2.size

private theorem maxSize_step (s : ℕ × ℕ) : maxSize (step s) ≤ maxSize s := by
  rcases s with ⟨a, b⟩
  by_cases h : b = 0
  · simp [step, h]
  · have hr := Nat.size_le_size (Nat.le_of_lt (Nat.mod_lt a (Nat.pos_of_ne_zero h)))
    simp only [step, h, if_false, maxSize]
    omega

private theorem encode_length (s : ℕ × ℕ) :
    (code.encode s).length = 2 * s.1.size + 1 + s.2.size := by
  rw [Codec.prod_encode_length, Codec.nat_encode_length, Codec.nat_encode_length]

/-- The gcd of two binary naturals is polynomial-time whenever binary remainder is. -/
theorem polyComputable_gcd_of_mod
    (hm : PolyComputable (Codec.nat.prod Codec.nat) Codec.nat (fun x => x.1 % x.2)) :
    PolyComputable (Codec.nat.prod Codec.nat) Codec.nat (fun x => x.1.gcd x.2) := by
  have hs : PolyComputable code code step :=
    (PolyComputable.cond (PolyComputable.nat_isZero.comp PolyComputable.snd)
      PolyComputable.id (PolyComputable.pair PolyComputable.snd hm)).congr
        (fun s => by by_cases h : s.2 = 0 <;> simp [step, h])
  have ht : PolyComputable code code twoSteps := hs.comp hs
  have hw : PolyComputable code code (fun s => (s.1.gcd s.2, 0)) :=
    ht.iterate_fixed_of_potential X (3 * X + 1) maxSize
      (fun s => (maxSize_step (step s)).trans (maxSize_step s))
      (fun s => by rw [encode_length]; simp only [maxSize, eval_add, eval_mul, eval_X,
        eval_ofNat, eval_one]; omega)
      (fun s => by rw [encode_length]; unfold maxSize; omega)
      (fun s => ⟨s.2.size, by rw [encode_length, eval_X]; omega, finishes _ s (Nat.lt_size_self _), by
        simp [twoSteps, step]⟩)
  exact PolyComputable.fst.comp hw

end Euclid
end PurePrivacy1694
