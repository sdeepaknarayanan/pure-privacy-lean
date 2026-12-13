module

public import ListDecoding.MainWrapper
public import MaxCut.TM.ParamsCert
public import MaxCut.TM.Prim

/-!
# Bit complexity of the main rational gate and block count

The dataset length, dimension and moment order are presented in unary. The two searches
examine at most (n^2+1) and (70n^2+1) positions, respectively, using the exact rational tests.
-/

@[expose] public section

open Turing.MultiTapeTM MaxCut.TM

set_option maxHeartbeats 800000

namespace ListDecoding

abbrev MainPublicFields := Bool × (ℕ × (ℚ × (ℚ × (ℚ × ℚ))))

abbrev encMainPublicFields : MainPublicFields ↪ List Bool :=
  encPair encBool (encPair encUnary (encPair encRat (encPair encRat (encPair encRat encRat))))

def mainPublicParams (p : MainPublicFields) : Parameters :=
  ⟨if p.1 then .strong else .additive, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩

abbrev encMainGateInput : (MainPublicFields × (ℕ × ℕ)) ↪ List Bool :=
  encPair encMainPublicFields (encPair encUnary encUnary)

private theorem inversePowerCeil_polyTime :
    ComputableInPolyTime (fun p : MainPublicFields × ℕ =>
      inversePowerCeil (mainPublicParams p.1) p.2)
      (encPair encMainPublicFields encUnary) encUnary := by
  unfold inversePowerCeil inversePowerTest mainPublicParams encMainPublicFields
  dsimp only
  refine ComputableInPolyTime.optionGetDWithInput ?_ (ComputableInPolyTime.const 1)
  apply ComputableInPolyTime.findWithInput
  · polytime
  · polytime

private theorem rationalPowerUpper_polyTime' {A : Type} {encA : A ↪ List Bool}
    {fields : A → MainPublicFields} {n : A → ℕ}
    (hf : ComputableInPolyTime fields encA encMainPublicFields)
    (hn : ComputableInPolyTime n encA encUnary) :
    ComputableInPolyTime (fun a => rationalPowerUpper (mainPublicParams (fields a)) (n a))
      encA encRat := by
  have h : ComputableInPolyTime
      (fun a => inversePowerCeil (mainPublicParams (fields a)) (n a)) encA encUnary :=
    inversePowerCeil_polyTime.comp (g := fun a => (fields a, n a)) (hf.prod hn)
  exact ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 2)
    (ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp h))

private theorem rankCoefficient_mainPublic (p : MainPublicFields) :
    rankCoefficient (mainPublicParams p).model = if p.1 then 17 else 12 := by
  cases h : p.1 <;> simp [mainPublicParams, h, rankCoefficient]

private theorem rationalHalfRank_polyTime :
    ComputableInPolyTime (fun p : MainPublicFields × ℕ =>
      rationalHalfRank (mainPublicParams p.1) p.2)
      (encPair encMainPublicFields encUnary) encUnary := by
  unfold rationalHalfRank halfRankTest
  simp only [rankCoefficient_mainPublic]
  unfold mainPublicParams encMainPublicFields
  dsimp only
  refine ComputableInPolyTime.optionGetDWithInput ?_ (ComputableInPolyTime.const 0)
  apply ComputableInPolyTime.findWithInput
  · polytime
  · apply ComputableInPolyTime.rat_le'
    · apply ComputableInPolyTime.rat_pow'
      · exact ComputableInPolyTime.ite (by fun_prop)
          (ComputableInPolyTime.const 17) (ComputableInPolyTime.const 12)
      · fun_prop
    · apply ComputableInPolyTime.rat_mul'
      · exact ComputableInPolyTime.rat_pow'
          (ComputableInPolyTime.rat_natCast.comp
            (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))) (by fun_prop)
      · apply ComputableInPolyTime.rat_pow'
        · exact ComputableInPolyTime.rat_div' (by fun_prop) (ComputableInPolyTime.const 2)
        · polytime

private theorem rationalHalfRank_polyTime' {A : Type} {encA : A ↪ List Bool}
    {fields : A → MainPublicFields} {n : A → ℕ}
    (hf : ComputableInPolyTime fields encA encMainPublicFields)
    (hn : ComputableInPolyTime n encA encUnary) :
    ComputableInPolyTime (fun a => rationalHalfRank (mainPublicParams (fields a)) (n a))
      encA encUnary :=
  rationalHalfRank_polyTime.comp (g := fun a => (fields a, n a)) (hf.prod hn)

private theorem rationalLogUpper_polyTime' {A : Type} {encA : A ↪ List Bool}
    {q : A → ℚ} (hq : ComputableInPolyTime q encA encRat) :
    ComputableInPolyTime (fun a => rationalLogUpper (q a)) encA encUnary :=
  MaxCut.TM.clogQ_polyTime' hq

private theorem castUnaryRat {A : Type} {encA : A ↪ List Bool} {n : A → ℕ}
    (hn : ComputableInPolyTime n encA encUnary) :
    ComputableInPolyTime (fun x => (n x : ℚ)) encA encRat :=
  ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hn)

attribute [local fun_prop] castUnaryRat rationalLogUpper_polyTime'

private theorem rationalPublicLog_polyTime :
    ComputableInPolyTime
      (fun p : MainPublicFields × ℕ => rationalPublicLog (mainPublicParams p.1) p.2)
      (encPair encMainPublicFields encUnary) encUnary := by
  unfold rationalPublicLog mainPublicParams encMainPublicFields
  dsimp only
  apply ComputableInPolyTime.unary_add'
  · apply ComputableInPolyTime.unary_add'
    · apply ComputableInPolyTime.unary_add'
      · apply ComputableInPolyTime.unary_add'
        · apply ComputableInPolyTime.unary_add'
          · exact ComputableInPolyTime.const 1
          · exact rationalLogUpper_polyTime'
              (ComputableInPolyTime.rat_add' (castUnaryRat (by fun_prop)) (ComputableInPolyTime.const 1))
        · exact rationalLogUpper_polyTime'
            (ComputableInPolyTime.rat_add' (ComputableInPolyTime.const 1)
              (castUnaryRat (rationalLogUpper_polyTime' (by fun_prop))))
      · exact rationalLogUpper_polyTime'
          (ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1) (by fun_prop))
    · exact rationalLogUpper_polyTime'
        (ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1) (by fun_prop))
  · exact rationalLogUpper_polyTime'
      (ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1) (by fun_prop))

private theorem rationalMainScale_polyTime :
    ComputableInPolyTime (fun p : MainPublicFields × (ℕ × ℕ) =>
      rationalMainScale (mainPublicParams p.1) p.2.1 p.2.2)
      encMainGateInput encRat := by
  have hP : ComputableInPolyTime
      (fun p : MainPublicFields × (ℕ × ℕ) => rationalPowerUpper (mainPublicParams p.1) p.2.1)
      encMainGateInput encRat :=
    rationalPowerUpper_polyTime'
      (ComputableInPolyTime.fst encMainPublicFields (encPair encUnary encUnary))
      (by unfold encMainGateInput; fun_prop)
  have hL : ComputableInPolyTime
      (fun p : MainPublicFields × (ℕ × ℕ) => rationalPublicLog (mainPublicParams p.1) 1)
      encMainGateInput encUnary :=
    rationalPublicLog_polyTime.comp
      (g := fun (p : MainPublicFields × (ℕ × ℕ)) => (p.1, 1))
      (encIn := encMainGateInput) (by unfold encMainGateInput; fun_prop)
  have ho : ComputableInPolyTime (fun p : MainPublicFields × (ℕ × ℕ) => p.1.2.1)
      encMainGateInput encUnary := by unfold encMainGateInput encMainPublicFields; fun_prop
  have hα : ComputableInPolyTime (fun p : MainPublicFields × (ℕ × ℕ) => p.1.2.2.1)
      encMainGateInput encRat := by unfold encMainGateInput encMainPublicFields; fun_prop
  unfold rationalMainScale rationalDimensionMass rationalBlockTerm mainPublicParams
  dsimp only
  apply ComputableInPolyTime.rat_mul'
  · apply ComputableInPolyTime.rat_div'
    · apply ComputableInPolyTime.rat_mul'
      · apply ComputableInPolyTime.rat_mul'
        · exact ComputableInPolyTime.rat_pow'
            (ComputableInPolyTime.rat_add' (castUnaryRat ho) (ComputableInPolyTime.const 1))
            (ComputableInPolyTime.const 2)
        · exact castUnaryRat (rationalLogUpper_polyTime'
            (by unfold encMainGateInput encMainPublicFields; fun_prop))
      · exact ComputableInPolyTime.rat_pow' (castUnaryRat hL) (ComputableInPolyTime.const 2)
    · unfold encMainGateInput encMainPublicFields
      fun_prop
  · apply ComputableInPolyTime.rat_add'
    · apply ComputableInPolyTime.rat_div'
      · exact ComputableInPolyTime.rat_mul'
          (castUnaryRat (by unfold encMainGateInput; fun_prop))
          (ComputableInPolyTime.rat_pow' hP (ComputableInPolyTime.const 2))
      · exact ComputableInPolyTime.rat_pow' hα (ComputableInPolyTime.const 7)
    · apply ComputableInPolyTime.ite_decide
      · exact ComputableInPolyTime.unary_eq' ho (ComputableInPolyTime.const 2)
      · exact ComputableInPolyTime.rat_div' (ComputableInPolyTime.const (70 ^ 2))
          (ComputableInPolyTime.rat_pow' hα (ComputableInPolyTime.const 5))
      · apply ComputableInPolyTime.rat_div'
        · exact ComputableInPolyTime.rat_mul'
            (ComputableInPolyTime.rat_pow' (ComputableInPolyTime.const 70)
              (ComputableInPolyTime.unary_add' ho (ComputableInPolyTime.const 1))) hP
        · exact ComputableInPolyTime.rat_pow' hα
            (ComputableInPolyTime.unary_add'
              (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) ho)
              (ComputableInPolyTime.const 3))

/-- The exact rational sample gate is polynomial on the padded public fields. -/
theorem mainSampleGate_polyTime (K : ℕ) :
    ComputableInPolyTime (fun p : MainPublicFields × (ℕ × ℕ) =>
      mainSampleGate K (mainPublicParams p.1) p.2.1 p.2.2)
      encMainGateInput encBool := by
  unfold mainSampleGate
  exact ComputableInPolyTime.rat_le'
    (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (K : ℚ)) rationalMainScale_polyTime)
    (ComputableInPolyTime.rat_natCast.comp
      (ComputableInPolyTime.unary_to_binary.comp (by unfold encMainGateInput; fun_prop)))

/-- The exact public count of blocks is polynomial with its result written in binary. -/
theorem rationalMainBlockCount_polyTime (C : ℚ) :
    ComputableInPolyTime (fun p : MainPublicFields × (ℕ × ℕ) =>
      rationalMainBlockCount C (mainPublicParams p.1) p.2.1 p.2.2)
      encMainGateInput encNat := by
  have hhalf : ComputableInPolyTime
      (fun p : MainPublicFields × (ℕ × ℕ) => rationalHalfRank (mainPublicParams p.1) p.2.1)
      encMainGateInput encUnary :=
    rationalHalfRank_polyTime' (by unfold encMainGateInput; fun_prop)
      (by unfold encMainGateInput; fun_prop)
  have hlog : ComputableInPolyTime
      (fun p : MainPublicFields × (ℕ × ℕ) => mainLogUpper (mainPublicParams p.1) p.2.1 p.2.2)
      encMainGateInput encUnary := by
    unfold mainLogUpper mainPublicParams encMainGateInput encMainPublicFields
    dsimp only
    apply MaxCut.TM.clogQ_polyTime'
    polytime
  unfold rationalMainBlockCount
  apply natCeil_polyTime'
  apply ComputableInPolyTime.rat_div'
  · apply ComputableInPolyTime.rat_mul'
    · exact ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (max 1 (8 * C)))
        (ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hhalf))
    · exact ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hlog)
  · unfold mainPublicParams encMainGateInput encMainPublicFields
    dsimp only
    polytime

end ListDecoding
