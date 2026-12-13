module

public import ListDecoding.PublicDyadicRuntime
public import ListDecoding.FiniteScoreResources
public import ListDecoding.ScorePublicRuntime

/-! Exact public field readers for the first stage of the chosen finite parameters. -/

@[expose] public section

open Turing.MultiTapeTM

set_option maxHeartbeats 1000000

namespace ListDecoding

private theorem unary_ratCast {A : Type} {encA : A ↪ List Bool} {x : A → ℕ}
    (hx : ComputableInPolyTime x encA encUnary) :
    ComputableInPolyTime (fun a => (x a : ℚ)) encA encRat :=
  ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hx)

theorem finiteRecoveryRank_binary_polyTime {A : Type} {encA : A ↪ List Bool} {p : A → Parameters}
    (hAdd : ComputableInPolyTime (fun a => decide ((p a).model = .additive)) encA encBool)
    (ht : ComputableInPolyTime (fun a => (p a).t) encA encUnary)
    (hα : ComputableInPolyTime (fun a => (p a).α) encA encRat) :
    ComputableInPolyTime (fun a => finiteRecoveryRank (p a)) encA encNat := by
  have hbase := ComputableInPolyTime.ite hAdd (ComputableInPolyTime.const (encOut := encRat) 324)
    (ComputableInPolyTime.const 784)
  have hExp : ComputableInPolyTime (fun a => 4 * (p a).t - 4) encA encUnary := by polytime
  have harg := ComputableInPolyTime.rat_div'
    (ComputableInPolyTime.rat_pow' hbase ht) (ComputableInPolyTime.rat_pow' hα hExp)
  exact (ceilPowerRoot_binary_polyTime ht harg).of_enc_eq fun a => by
    simp only [finiteRecoveryRank, decide_eq_true_eq]

theorem finiteSketchRank_binary_polyTime {A : Type} {encA : A ↪ List Bool} {p : A → Parameters}
    (hAdd : ComputableInPolyTime (fun a => decide ((p a).model = .additive)) encA encBool)
    (ht : ComputableInPolyTime (fun a => (p a).t) encA encUnary)
    (hα : ComputableInPolyTime (fun a => (p a).α) encA encRat) :
    ComputableInPolyTime (fun a => finiteSketchRank (p a)) encA encNat := by
  have hbase := ComputableInPolyTime.ite hAdd (ComputableInPolyTime.const (encOut := encRat) 12)
    (ComputableInPolyTime.const 17)
  have hExp : ComputableInPolyTime (fun a => 2 * (p a).t - 2) encA encUnary := by polytime
  have harg := ComputableInPolyTime.rat_div'
    (ComputableInPolyTime.rat_pow' hbase ht) (ComputableInPolyTime.rat_pow' hα hExp)
  exact (ceilPowerRoot_binary_polyTime ht harg).of_enc_eq fun a => by
    cases hm : (p a).model <;> simp [finiteSketchRank, rankCoefficient, hm]

theorem finiteSketchSide_polyTime {A : Type} {encA : A ↪ List Bool} {p : A → Parameters} {n d : A → ℕ}
    (c : FiniteConstants) (hc : 0 < c.C_RIP) (hc' : 0 < c.c_RIP) (hValid : ∀ a, (p a).Valid (n a) (d a) 1)
    (hAdd : ComputableInPolyTime (fun a => decide ((p a).model = .additive)) encA encBool)
    (ht : ComputableInPolyTime (fun a => (p a).t) encA encUnary)
    (hα : ComputableInPolyTime (fun a => (p a).α) encA encRat)
    (hβ : ComputableInPolyTime (fun a => (p a).β) encA encRat)
    (hβInv : ComputableInPolyTime (fun a => ⌈1 / (p a).β⌉₊) encA encUnary)
    (hn : ComputableInPolyTime n encA encUnary) (hd : ComputableInPolyTime d encA encUnary) :
    ComputableInPolyTime (fun a => finiteSketchSide c.C_RIP c.c_RIP (p a) (d a)) encA encUnary := by
  have hRank := ComputableInPolyTime.rat_natCast.comp (finiteRecoveryRank_binary_polyTime hAdd ht hα)
  have hLog := unary_ratCast (MaxCut.TM.clogQ_polyTime'
    (ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 16) hβ))
  have hNumeric := ComputableInPolyTime.rat_add'
    (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.rat_mul'
      (ComputableInPolyTime.const (4 * c.C_RIP)) (unary_ratCast hd)) hRank)
    (ComputableInPolyTime.rat_div' hLog (ComputableInPolyTime.const c.c_RIP))
  let bound (a : A) := ⌈4 * c.C_RIP⌉₊ * d a * (784 * (n a) ^ 4) +
    ⌈1 / c.c_RIP⌉₊ * (16 * ⌈1 / (p a).β⌉₊) + 1
  have hBound : ComputableInPolyTime bound encA encUnary := by dsimp [bound]; polytime
  exact ceilPowerRoot_polyTime (ComputableInPolyTime.const 2) hNumeric hBound
    (fun a => finiteSketchSide_upper c (hValid a) hc hc')

theorem finiteSketchTolerance_polyTime {A : Type} {encA : A ↪ List Bool} {p : A → Parameters}
    (hAdd : ComputableInPolyTime (fun a => decide ((p a).model = .additive)) encA encBool)
    (ht : ComputableInPolyTime (fun a => (p a).t) encA encUnary)
    (hα : ComputableInPolyTime (fun a => (p a).α) encA encRat)
    (hR : ComputableInPolyTime (fun a => (p a).R) encA encRat) :
    ComputableInPolyTime (fun a => finiteSketchTolerance (p a)) encA encRat := by
  have hT := unary_ratCast ht
  have ht6 := ComputableInPolyTime.rat_div' hT (ComputableInPolyTime.const 6)
  have hk := ComputableInPolyTime.ite hAdd (ComputableInPolyTime.const (encOut := encUnary) 2)
    (ComputableInPolyTime.const 4)
  have h₁ := ComputableInPolyTime.rat_div'
    (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.rat_pow' ht6 ht)
      (ComputableInPolyTime.rat_pow' hα ht)) (ComputableInPolyTime.rat_pow' hα hk)
  have h₂ := ComputableInPolyTime.rat_pow' (ComputableInPolyTime.rat_pow' hR (ComputableInPolyTime.const 2)) ht
  have hMin := ComputableInPolyTime.ite (ComputableInPolyTime.rat_le' h₁ h₂) h₁ h₂
  refine (rationalPowerFloor_polyTime ht hMin).of_enc_eq fun a => ?_
  cases hm : (p a).model <;> simp [finiteSketchTolerance, hm, min_def]

theorem finiteFarBound_polyTime {A : Type} {encA : A ↪ List Bool} {p : A → Parameters} {n : A → ℕ}
    (ht : ComputableInPolyTime (fun a => (p a).t) encA encUnary)
    (hR : ComputableInPolyTime (fun a => (p a).R) encA encRat)
    (hn : ComputableInPolyTime n encA encUnary) :
    ComputableInPolyTime (fun a => finiteFarBound (p a) (n a)) encA encRat := by
  have hT := ComputableInPolyTime.rat_natCast.comp
    (ceilPowerRoot_binary_polyTime (ComputableInPolyTime.const 2) (unary_ratCast ht))
  have hN := ComputableInPolyTime.rat_natCast.comp (ceilPowerRoot_binary_polyTime ht (unary_ratCast hn))
  exact ComputableInPolyTime.rat_add' hR (ComputableInPolyTime.rat_mul' hT hN)

theorem inlierCount_polyTime {A : Type} {encA : A ↪ List Bool} {α : A → ℚ} {n : A → ℕ}
    (hα : ComputableInPolyTime α encA encRat) (hn : ComputableInPolyTime n encA encUnary)
    (hle : ∀ a, α a ≤ 1) :
    ComputableInPolyTime (fun a => inlierCount (α a) (n a)) encA encUnary := by
  have harg := ComputableInPolyTime.rat_mul' hα (unary_ratCast hn)
  have hFloor := ComputableInPolyTime.intBin_toNat.comp (ComputableInPolyTime.rat_floor.comp harg)
  have hbin : ComputableInPolyTime (fun a => inlierCount (α a) (n a)) encA encNat :=
    hFloor.of_enc_eq fun a => congrArg encNat (Int.floor_toNat _).symm
  refine (ComputableInPolyTime.binary_min_unary' hn hbin).of_enc_eq fun a => ?_
  have hh : inlierCount (α a) (n a) ≤ n a := by
    unfold inlierCount
    exact (Nat.floor_mono (mul_le_of_le_one_left (Nat.cast_nonneg _) (hle a))).trans
      (Nat.floor_natCast (n a)).le
  exact congrArg encUnary (Nat.min_eq_right hh).symm

/-- Packed score parameters, with the two real iteration dimensions in unary. -/
def scoreFields : ScoreSamplerParameters ↪ ℕ × (ℕ × (ℚ × (ℚ × (ℚ × ℚ)))) where
  toFun p := (p.dimension, p.levels, p.epsilon, p.radius, p.tolerance, p.slack)
  inj' := by intro x y h; cases x; cases y; simpa using h

abbrev encScoreSamplerParameters : ScoreSamplerParameters ↪ List Bool :=
  scoreFields.trans (encPair encUnary (encPair encUnary
    (encPair encRat (encPair encRat (encPair encRat encRat)))))

/-- The score configuration uses exact, polynomial-time public field readers. -/
theorem chooseFiniteScoreFields_polyTime {A : Type} {encA : A ↪ List Bool}
    {p : A → Parameters} {n d T ell : A → ℕ}
    (c : FiniteConstants) (hc : 0 < c.C_RIP) (hc' : 0 < c.c_RIP) (hValid : ∀ a, (p a).Valid (n a) (d a) 1)
    (hAdd : ComputableInPolyTime (fun a => decide ((p a).model = .additive)) encA encBool)
    (ht : ComputableInPolyTime (fun a => (p a).t) encA encUnary)
    (hα : ComputableInPolyTime (fun a => (p a).α) encA encRat)
    (hε : ComputableInPolyTime (fun a => (p a).ε) encA encRat)
    (hβ : ComputableInPolyTime (fun a => (p a).β) encA encRat)
    (hR : ComputableInPolyTime (fun a => (p a).R) encA encRat)
    (hβInv : ComputableInPolyTime (fun a => ⌈1 / (p a).β⌉₊) encA encUnary)
    (hn : ComputableInPolyTime n encA encUnary) (hd : ComputableInPolyTime d encA encUnary) :
    ComputableInPolyTime (fun a => (chooseFiniteParameters c (p a) (n a) (d a) (T a) (ell a)).score)
      encA encScoreSamplerParameters := by
  have hSide := finiteSketchSide_polyTime c hc hc' hValid hAdd ht hα hβ hβInv hn hd
  have hD := (ComputableInPolyTime.unary_pow 2).comp hSide
  have hη := finiteSketchTolerance_polyTime hAdd ht hα hR
  have hFar := finiteFarBound_polyTime ht hR hn
  have hE := ComputableInPolyTime.rat_div' hε (ComputableInPolyTime.const 2)
  have hρ := ComputableInPolyTime.rat_add' (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 2)
    (ComputableInPolyTime.rat_pow' hR (ComputableInPolyTime.const 2))) hη
  have hLevels := inlierCount_polyTime hα hn (fun a => (hValid a).2.2.2.2.2.1)
  have hMin := ComputableInPolyTime.ite
    (ComputableInPolyTime.rat_le' hη (ComputableInPolyTime.const 1)) hη (ComputableInPolyTime.const 1)
  have hBase := ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_mul' hE hMin)
    (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.rat_mul' (unary_ratCast hn) (unary_ratCast hd)) hFar)
  have hPow := ComputableInPolyTime.rat_pow' hBase
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const c.precisionMultiplier) ht)
  have hν := rationalPowerFloor_polyTime (ComputableInPolyTime.const 1) hPow
  refine (hD.prod (hLevels.prod (hE.prod (hρ.prod (hη.prod hν))))).of_enc_eq fun a => ?_
  change (encPair encUnary (encPair encUnary
    (encPair encRat (encPair encRat (encPair encRat encRat))))) _ = _
  congr 1
  simp only [chooseFiniteParameters, scoreFields, Function.Embedding.coeFn_mk, Function.comp_apply, decide_eq_true_eq, min_def]

end ListDecoding
