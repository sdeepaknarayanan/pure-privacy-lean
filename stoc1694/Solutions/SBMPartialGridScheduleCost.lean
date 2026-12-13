import Solutions.SBMPartialGridSampler
import Solutions.KSA27VectorCost
import Solutions.PolyEvalArithmetic

set_option autoImplicit false

namespace PurePrivacy1694.SBMPartial.Grid

open PolyComputable KST81 PolyRational

set_option maxHeartbeats 2200000

abbrev ScheduleInput := ℕ × ℕ × ℕ × ℚ
abbrev scheduleInputCodec := unaryCodec.prod (unaryCodec.prod (unaryCodec.prod ratCodec))
abbrev scheduleOutputCodec := unaryCodec.prod (unaryCodec.prod ratCodec)

private theorem poly_unaryPow2 : PolyComputable unaryCodec ratCodec (fun n => (2 : ℚ) ^ n) := by
  have bits : PolyComputable unaryCodec Codec.bits unary := ⟨id, PolyBit.id, fun _ => rfl⟩
  exact (pc_runNatRat.comp (PolyEval.poly_pow2Unary.comp bits)).congr fun n => by simp [unary, PolyEval.pow2Unary]

private def publicExponent (p : ScheduleInput) : ℕ := p.2.2.1 + p.1 + p.1 * p.2.1.size + 2

private theorem poly_publicExponent : PolyComputable scheduleInputCodec unaryCodec publicExponent := by
  have k : PolyComputable scheduleInputCodec unaryCodec (fun p => p.1) := fst
  have m : PolyComputable scheduleInputCodec unaryCodec (fun p => p.2.1) := fst.comp snd
  have b : PolyComputable scheduleInputCodec unaryCodec (fun p => p.2.2.1) := fst.comp (snd.comp snd)
  have hsize : PolyComputable Codec.nat unaryCodec Nat.size :=
    (pc_runBitsToUnary.comp nat_toBits).congr Nat.size_eq_bits_len
  have s := hsize.comp (pc_unaryToNat.comp m)
  have km := pc_unaryMul.comp (k.pair s)
  have first := pc_unaryAdd.comp (b.pair k)
  have both := pc_unaryAdd.comp (first.pair km)
  exact (pc_unaryAdd.comp (both.pair (const 2))).congr fun _ => rfl

private def tvError (p : ScheduleInput) : ℚ :=
  logError p.2.2.2 * (1 / (2 : ℚ) ^ publicExponent p) / 16

private theorem poly_tvError : PolyComputable scheduleInputCodec ratCodec tvError := by
  have lam : PolyComputable scheduleInputCodec ratCodec (fun p => p.2.2.2) := snd.comp (snd.comp snd)
  have fourth := poly_rat_div.comp (lam.pair (const 4))
  have hlog := A27.pc_ratMin.comp (fourth.pair (const (1 / 1000)))
  have pow := poly_unaryPow2.comp poly_publicExponent
  have inv := poly_rat_div.comp ((const 1).pair pow)
  have product := poly_rat_mul.comp (hlog.pair inv)
  exact (poly_rat_div.comp (product.pair (const 16))).congr fun _ => rfl

private def publicSteps (p : ScheduleInput) : ℕ :=
  walkSteps p.1 p.2.1 (publicExponent p) (ceilLog₂ (1 / tvError p))

private theorem poly_publicSteps : PolyComputable scheduleInputCodec unaryCodec publicSteps := by
  have k : PolyComputable scheduleInputCodec unaryCodec (fun p => p.1) := fst
  have m : PolyComputable scheduleInputCodec unaryCodec (fun p => p.2.1) := fst.comp snd
  have k2 := A27.pc_natSquare.comp k
  have m2 := A27.pc_natSquare.comp m
  have inv := poly_rat_div.comp ((const 1).pair poly_tvError)
  have j := poly_ceilLog₂.comp inv
  have b := pc_unaryAdd.comp (poly_publicExponent.pair j)
  have htail := pc_unaryAdd.comp (b.pair (const 2))
  have first := pc_unaryMul.comp ((const 64).pair k2)
  have front := pc_unaryMul.comp (first.pair m2)
  exact (pc_unaryMul.comp (front.pair htail)).congr fun p => by simp [publicSteps, walkSteps, pow_two]

private def publicRowWidth (p : ScheduleInput) : ℚ :=
  tvError p / (8 * (p.1 : ℚ) * (publicSteps p : ℚ))

private theorem poly_publicRowWidth : PolyComputable scheduleInputCodec ratCodec publicRowWidth := by
  have k : PolyComputable scheduleInputCodec ratCodec (fun p => (p.1 : ℚ)) :=
    pc_runNatRat.comp (pc_unaryToNat.comp fst)
  have steps := pc_runNatRat.comp (pc_unaryToNat.comp poly_publicSteps)
  have x := poly_rat_mul.comp ((const 8).pair k)
  have den := poly_rat_mul.comp (x.pair steps)
  exact (poly_rat_div.comp (poly_tvError.pair den)).congr fun _ => rfl

/-- A uniformly polynomial-bit schedule from unary dimension and mesh, a
unary upper oscillation exponent, and the rational inverse temperature. -/
def publicSchedule (p : ScheduleInput) : ℕ × ℕ × ℚ :=
  (publicSteps p, ceilLog₂ (1 / publicRowWidth p), publicRowWidth p)

theorem poly_publicSchedule : PolyComputable scheduleInputCodec scheduleOutputCodec publicSchedule :=
  (poly_publicSteps.pair ((poly_ceilLog₂.comp (poly_rat_div.comp ((const 1).pair poly_publicRowWidth))).pair
    poly_publicRowWidth)).congr fun _ => rfl

theorem publicSchedule_eq (k M : ℕ) (lam W : ℚ) :
    publicSchedule (k, M, ⌈2 * (lam * W)⌉₊, lam) =
      (steps k M lam W, rowBits k M lam W, rowWidth k M lam W) := rfl

end PurePrivacy1694.SBMPartial.Grid
