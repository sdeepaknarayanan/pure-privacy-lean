module

public import ListDecoding.PublicRootsRuntime
public import CslibFrontier.Computability.PolyTime.Int.ExactDiv

/-! Exact bit-machine certificates for the dyadic public parameter rounding. -/

@[expose] public section

open Turing.MultiTapeTM

namespace ListDecoding

theorem rationalBinaryFloor_polyTime {A : Type} {encA : A ↪ List Bool} {value : A → ℚ}
    (hx : ComputableInPolyTime value encA encRat) :
    ComputableInPolyTime (fun a => rationalBinaryFloor (value a)) encA encIntBin := by
  have hi := MaxCut.TM.clogQ_polyTime'
    (ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1) hx)
  have hj := MaxCut.TM.clogQ_polyTime' hx
  have hNeg := ComputableInPolyTime.intBin_neg.comp (ComputableInPolyTime.intBin_natCast_unary.comp hi)
  have hJ := ComputableInPolyTime.intBin_natCast_unary.comp hj
  have hSub := ComputableInPolyTime.intBin_sub' hJ (ComputableInPolyTime.const 1)
  have hTest := ComputableInPolyTime.rat_eq' hx
    (ComputableInPolyTime.rat_pow' (ComputableInPolyTime.const 2) hj)
  have hLt := ComputableInPolyTime.rat_lt' hx (ComputableInPolyTime.const 1)
  exact (ComputableInPolyTime.ite hLt hNeg (ComputableInPolyTime.ite hTest hJ hSub)).of_enc_eq
    fun a => by simp only [rationalBinaryFloor, Function.comp_def, one_div, decide_eq_true_eq]

private theorem rationalBinaryFloor_natAbs_le (x : ℚ) :
    (rationalBinaryFloor x).natAbs ≤ MaxCut.clogQ x + MaxCut.clogQ x⁻¹ + 1 := by
  unfold rationalBinaryFloor
  split
  · simp only [Int.natAbs_neg, Int.natAbs_natCast]
    omega
  · dsimp only
    split
    · simp only [Int.natAbs_natCast]
      omega
    · have h := Int.natAbs_sub_le (MaxCut.clogQ x : ℤ) 1
      simpa only [Int.natAbs_natCast, Int.natAbs_one] using
        h.trans (show (MaxCut.clogQ x : ℤ).natAbs + (1 : ℤ).natAbs ≤
          MaxCut.clogQ x + MaxCut.clogQ x⁻¹ + 1 by simp)

private theorem two_zpow_eq (z : ℤ) :
    (2 : ℚ) ^ z = if z < 0 then (1 : ℚ) / (2 : ℚ) ^ z.natAbs else (2 : ℚ) ^ z.natAbs := by
  cases z with
  | ofNat n =>
    change (2 : ℚ) ^ (n : ℤ) = if (n : ℤ) < 0 then (1 : ℚ) / (2 : ℚ) ^ n else (2 : ℚ) ^ n
    rw [zpow_natCast, ite_eq_right (by omega)]
  | negSucc n =>
    change (2 : ℚ) ^ (-((n + 1 : ℕ) : ℤ)) =
      if (-((n + 1 : ℕ) : ℤ)) < 0 then (1 : ℚ) / (2 : ℚ) ^ (n + 1) else (2 : ℚ) ^ (n + 1)
    rw [zpow_neg, zpow_natCast, one_div, ite_eq_left (by omega)]

theorem rationalPowerFloor_polyTime {A : Type} {encA : A ↪ List Bool} {power : A → ℕ} {value : A → ℚ}
    (hp : ComputableInPolyTime power encA encUnary) (hx : ComputableInPolyTime value encA encRat) :
    ComputableInPolyTime (fun a => rationalPowerFloor (power a) (value a)) encA encRat := by
  let e (a : A) := rationalBinaryFloor (value a) / (power a : ℤ)
  have he : ComputableInPolyTime e encA encIntBin :=
    ComputableInPolyTime.intBin_div' (rationalBinaryFloor_polyTime hx)
      (ComputableInPolyTime.intBin_natCast_unary.comp hp)
  have hLog' := MaxCut.TM.clogQ_polyTime'
    (ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1) hx)
  have hLog := MaxCut.TM.clogQ_polyTime' hx
  have hB := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hLog hLog')
    (ComputableInPolyTime.const 1)
  have hNat : ComputableInPolyTime (fun a => (e a).natAbs) encA encUnary := by
    refine (ComputableInPolyTime.binary_min_unary' hB (ComputableInPolyTime.intBin_natAbs.comp he)).of_enc_eq
      fun a => ?_
    have h := (Int.natAbs_ediv_le_natAbs (rationalBinaryFloor (value a)) (power a : ℤ)).trans
      (rationalBinaryFloor_natAbs_le (value a))
    simpa only [one_div, e, Function.comp_def] using congrArg encUnary (Nat.min_eq_right h).symm
  have hpow := ComputableInPolyTime.rat_pow' (ComputableInPolyTime.const 2) hNat
  have hinv := ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1) hpow
  exact (ComputableInPolyTime.ite (ComputableInPolyTime.intBin_lt' he (ComputableInPolyTime.const 0))
    hinv hpow).of_enc_eq fun a => by
      simpa only [Function.comp_def, decide_eq_true_eq, rationalPowerFloor, e] using
        congrArg encRat (two_zpow_eq (e a))

theorem dyadicPowerUpper_polyTime {A : Type} {encA : A ↪ List Bool} {power : A → ℕ} {value : A → ℚ}
    (hp : ComputableInPolyTime power encA encUnary) (hx : ComputableInPolyTime value encA encRat) :
    ComputableInPolyTime (fun a => dyadicPowerUpper (power a) (value a)) encA encRat := by
  have hroot := rationalPowerFloor_polyTime hp hx
  have htest := ComputableInPolyTime.rat_le' hx (ComputableInPolyTime.rat_pow' hroot hp)
  exact (ComputableInPolyTime.ite htest hroot
    (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 2) hroot)).of_enc_eq
      fun a => by simp only [dyadicPowerUpper, decide_eq_true_eq]

end ListDecoding
