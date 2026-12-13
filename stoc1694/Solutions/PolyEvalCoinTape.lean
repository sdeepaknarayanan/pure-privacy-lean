import Solutions.KSDyadicCoins
import Solutions.PolyNatDivision

set_option autoImplicit false

/-! An A.30 dyadic coin reads exactly its supplied number of fair bits. -/

namespace PurePrivacy1694.PolyEval

open PolyComputable

/-- The hardware-independent comparison on a binary numerator and a fair-bit word. -/
def dyadicCoinRun (p : ℕ × List Bool) : Bool := decide (ofBits p.2 < p.1)

theorem poly_dyadicCoinRun : PolyComputable (Codec.nat.prod Codec.bits) Codec.bool dyadicCoinRun := by
  have ht : PolyComputable (Codec.nat.prod Codec.bits) Codec.nat (fun p => ofBits p.2) :=
    nat_ofBits.comp snd
  exact (nat_le.comp ((nat_succ.comp ht).pair fst)).congr fun p => by
    simp only [dyadicCoinRun, Nat.succ_le_iff]

private theorem bitNat (a : Fin 2) : (decide ((a : ℕ) = 1)).toNat = (a : ℕ) := by
  fin_cases a <;> rfl

private theorem ofBits_fin {b : ℕ} (t : Fin b → Fin 2) :
    ofBits (List.ofFn (fun i => decide ((t i : ℕ) = 1))) =
      ∑ i : Fin b, (t i : ℕ) * 2 ^ (i : ℕ) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [List.ofFn_succ, ofBits_cons, bitNat, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- The Boolean-bit implementation agrees with the canonical finite coin on every tape. -/
theorem dyadicCoinRun_encode {b : ℕ} (a : ℕ) (t : Fin b → Fin 2) :
    dyadicCoinRun (a, List.ofFn (fun i => decide ((t i : ℕ) = 1))) =
      KSFinite.dyadicCoinOfBits a b t := by
  simp only [dyadicCoinRun, KSFinite.dyadicCoinOfBits, SBM.ticketOfBits,
    finFunctionFinEquiv_apply, ofBits_fin]
  exact decide_eq_decide.mpr Iff.rfl

/-- Uniform fair bits give the specified A.30 dyadic coin law. -/
theorem dyadicCoinRun_law (b a : ℕ) :
    (PMF.uniformOfFintype (Fin b → Fin 2)).map
      (fun t => dyadicCoinRun (a, List.ofFn (fun i => decide ((t i : ℕ) = 1)))) =
      KSFinite.dyadicCoin a b := by
  simp only [dyadicCoinRun_encode, KSFinite.dyadicCoinOfBits_law]

end PurePrivacy1694.PolyEval
