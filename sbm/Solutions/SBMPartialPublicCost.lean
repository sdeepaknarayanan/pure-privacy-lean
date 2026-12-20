import Solutions.SBMPartialSketchLaw
import Solutions.SBMPartialGridScheduleCost
import Solutions.SBMPartialInitialization
import Solutions.SBMPartialScalarCost
import Solutions.SBMPartialParameters

set_option autoImplicit false

namespace PurePrivacy1694.SBMPartial

open KST81 PolyComputable PolyRational Polynomial

set_option maxHeartbeats 2400000

/-- The public map is represented by the canonical row-major array of bits. -/
def signCodec (n C₀ : ℕ) : KSA37.BitCodec (SketchSignMap n C₀) :=
  ⟨C₀ * n * (n * n), sketchEquiv (C₀ * n) n⟩

private theorem poly_unaryPowerThree : PolyComputable unaryCodec unaryCodec (fun n => n ^ 3) := by
  have square : PolyComputable unaryCodec unaryCodec (fun n => n * n) := A27.pc_natSquare
  have n : PolyComputable unaryCodec unaryCodec (fun n => n) := id
  exact (pc_unaryMul.comp (square.pair n)).congr fun v => by simp [pow_succ]

private theorem poly_scaleNat (c : ℕ) : PolyComputable unaryCodec unaryCodec (fun n => c * n) :=
  pc_unaryMul.comp ((const c).pair id)

theorem poly_signBits (C₀ : ℕ) : PolyComputable unaryCodec unaryCodec (fun n => (signCodec n C₀).bits) :=
  (pc_unaryMul.comp ((poly_scaleNat C₀).pair A27.pc_natSquare)).congr fun _ => rfl

theorem poly_sketchMesh (C₀ : ℕ) : PolyComputable unaryCodec unaryCodec (fun n => sketchMesh n C₀) := by
  have h₁ := poly_scaleNat (640 * (C₀ + 1))
  have h₂ := pc_unaryMul.comp (h₁.pair poly_unaryPowerThree)
  exact (pc_unaryMul.comp (h₂.pair (poly_scaleNat C₀))).congr fun _ => rfl

theorem poly_sketchRadius : PolyComputable unaryCodec ratCodec sketchRadius := by
  have h := pc_runNatRat.comp (pc_unaryToNat.comp poly_unaryPowerThree)
  exact h.congr fun n => by norm_cast

theorem poly_sketchPenalty (C₀ : ℕ) (ε₀ : ℚ) :
    PolyComputable unaryCodec ratCodec (fun n => sketchPenaltyQ n C₀ ε₀) := by
  have n := pc_runNatRat.comp pc_unaryToNat
  have top := poly_rat_mul.comp ((const (128 * ((C₀ : ℚ) + 1))).pair n)
  exact (poly_rat_div.comp (top.pair (const ε₀))).congr fun _ => rfl

theorem poly_sketchWidth (C₀ : ℕ) (ε₀ : ℚ) :
    PolyComputable unaryCodec ratCodec (fun n => sketchWidth n C₀ ε₀) := by
  have h := poly_rat_mul.comp ((const 2).pair (poly_sketchPenalty C₀ ε₀))
  exact (poly_rat_mul.comp (h.pair poly_sketchRadius)).congr fun _ => rfl

private theorem publicOscillationExponent_eq (n C₀ : ℕ) {ε₀ : ℚ} (hε₀ : 0 < ε₀) :
    ⌈2 * (sketchLambda ε₀ * sketchWidth n C₀ ε₀)⌉₊ = 64 * (C₀ + 1) * n * n ^ 3 := by
  have h : 2 * (sketchLambda ε₀ * sketchWidth n C₀ ε₀) =
      ((64 * (C₀ + 1) * n * n ^ 3 : ℕ) : ℚ) := by
    unfold sketchLambda sketchWidth sketchPenaltyQ sketchRadius
    push_cast
    field_simp
    ring
  rw [h, Nat.ceil_natCast]

/-- The grid mesh, bit precision, and step count all have unary polynomial
size in the sole public size parameter. -/
theorem poly_sketchSchedule (C₀ : ℕ) {ε₀ : ℚ} (hε₀ : 0 < ε₀) :
    PolyComputable unaryCodec Grid.scheduleOutputCodec (fun n =>
      (Grid.steps (C₀ * n) (sketchMesh n C₀) (sketchLambda ε₀) (sketchWidth n C₀ ε₀),
        Grid.rowBits (C₀ * n) (sketchMesh n C₀) (sketchLambda ε₀) (sketchWidth n C₀ ε₀),
        Grid.rowWidth (C₀ * n) (sketchMesh n C₀) (sketchLambda ε₀) (sketchWidth n C₀ ε₀))) := by
  have hexponent := pc_unaryMul.comp ((poly_scaleNat (64 * (C₀ + 1))).pair poly_unaryPowerThree)
  have harg : PolyComputable unaryCodec Grid.scheduleInputCodec
      (fun n => (C₀ * n, sketchMesh n C₀, 64 * (C₀ + 1) * n * n ^ 3, sketchLambda ε₀)) :=
    (poly_scaleNat C₀).pair ((poly_sketchMesh C₀).pair (hexponent.pair (const _)))
  refine (Grid.poly_publicSchedule.comp harg).congr ?_
  intro n
  rw [← publicOscillationExponent_eq n C₀ hε₀, Grid.publicSchedule_eq]

def walkBudget (n C₀ : ℕ) (ε₀ : ℚ) : ℕ :=
  Grid.rowBits (C₀ * n) (sketchMesh n C₀) (sketchLambda ε₀) (sketchWidth n C₀ ε₀) *
    Grid.steps (C₀ * n) (sketchMesh n C₀) (sketchLambda ε₀) (sketchWidth n C₀ ε₀)

def publicBits (n C₀ : ℕ) (ε₀ : ℚ) : ℕ :=
  Scalar.budget n ε₀ 1 + (Scalar.budget n ε₀ 2 + ((signCodec n C₀).bits + walkBudget n C₀ ε₀))

theorem poly_scalarBudget {ε₀ : ℚ} (hε₀ : 0 < ε₀) (Δ : ℕ) :
    PolyComputable unaryCodec unaryCodec (fun n => Scalar.budget n ε₀ Δ) :=
  Scalar.poly_scalarTicketBits (Scalar.mesh ε₀) (Scalar.rate ε₀ Δ) (Scalar.omega ε₀)
    (by unfold Scalar.rate; positivity)

theorem poly_publicBits (C₀ : ℕ) {ε₀ : ℚ} (hε₀ : 0 < ε₀) :
    PolyComputable unaryCodec unaryCodec (fun n => publicBits n C₀ ε₀) := by
  have hs := poly_sketchSchedule C₀ hε₀
  have ht := fst.comp hs
  have hq := fst.comp (snd.comp hs)
  have hw := pc_unaryMul.comp (hq.pair ht)
  have hmap := pc_unaryAdd.comp ((poly_signBits C₀).pair hw)
  have hs₂ := pc_unaryAdd.comp ((poly_scalarBudget hε₀ 2).pair hmap)
  exact (pc_unaryAdd.comp ((poly_scalarBudget hε₀ 1).pair hs₂)).congr fun _ => rfl

theorem publicBits_bound (C₀ : ℕ) {ε₀ : ℚ} (hε₀ : 0 < ε₀) :
    ∃ P : Polynomial ℕ, ∀ n m (G : KSMain.Graph n), publicBits n C₀ ε₀ ≤ P.eval (input m G).length := by
  obtain ⟨machine, hm, he⟩ := poly_publicBits C₀ hε₀
  obtain ⟨P, hP⟩ := hm.length_le
  refine ⟨P, fun n m G => ?_⟩
  have h := hP (unaryCodec.encode n)
  rw [he n, unaryCodec_length, unaryCodec_length] at h
  apply h.trans
  apply polyEval_mono
  rw [input_length]
  omega

end PurePrivacy1694.SBMPartial
