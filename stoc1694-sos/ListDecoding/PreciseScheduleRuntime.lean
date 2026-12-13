module

public import ListDecoding.PreciseFieldBounds
public import ListDecoding.OracleClockRuntime

/-! Compile the exact bounded count, sample, and categorical tape schedule. -/

@[expose] public section

open Turing.MultiTapeTM

namespace ListDecoding.PaddedPreciseInput

variable {B : PreciseBackend} {K a b : ℕ}

structure ScoreReaders (B : PreciseBackend) (K a b : ℕ) : Prop where
  side : ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => x.cfg.signsSide)
    (enc B K a b) encUnary
  dim : ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => x.cfg.score.dimension)
    (enc B K a b) encUnary
  levels : ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => x.cfg.score.levels)
    (enc B K a b) encUnary
  epsilon : ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => x.cfg.score.epsilon)
    (enc B K a b) encRat
  radius : ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => x.cfg.score.radius)
    (enc B K a b) encRat
  tolerance : ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => x.cfg.score.tolerance)
    (enc B K a b) encRat
  slack : ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => x.cfg.score.slack)
    (enc B K a b) encRat
  offset : ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => x.cfg.offsetWidth)
    (enc B K a b) encUnary
  calls : ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => x.cfg.countCalls)
    (enc B K a b) encUnary
  count : ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => x.cfg.countWidth)
    (enc B K a b) encUnary
  sample : ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => x.cfg.sampleWidth)
    (enc B K a b) encUnary
  pad : ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => x.cfg.scoreDrawWidth)
    (enc B K a b) encUnary

theorem scoreEpsilon_valid (x : PaddedPreciseInput B K a b) :
    0 < x.cfg.score.epsilon ∧ x.cfg.score.epsilon ≤ 1 := by
  change 0 < x.parameters.ε / 2 ∧ x.parameters.ε / 2 ≤ 1
  have h := x.valid.2.2.2.2.2.2.1
  have h' := x.valid.2.2.2.2.2.2.2.1
  constructor <;> linarith

def scoreInverseBound (x : PaddedPreciseInput B K a b) : ℕ := 8 * x.n

theorem scoreInverseBound_polyTime :
    ComputableInPolyTime (scoreInverseBound (B := B) (K := K) (a := a) (b := b))
      (enc B K a b) encUnary := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 8) n_polyTime

theorem scoreInverseBound_spec (x : PaddedPreciseInput B K a b) :
    1 / x.cfg.score.lambda ≤ (x.scoreInverseBound : ℚ) := by
  have h := precise_inverse_epsilon_le x.valid x.samples
  have hε : x.parameters.ε ≠ 0 := x.valid.2.2.2.2.2.2.1.ne'
  change 1 / (x.parameters.ε / 2 / 4) ≤ ((8 * x.n : ℕ) : ℚ)
  push_cast
  rw [show (1 : ℚ) / (x.parameters.ε / 2 / 4) = 8 * (1 / x.parameters.ε) by
    field_simp [hε]; ring]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem scoreCountCalls_bound (x : PaddedPreciseInput B K a b) :
    x.cfg.countCalls ≤ 1 + x.cfg.score.levels *
      (8 * (x.cfg.score.levels + x.scoreInverseBound) + 3) := by
  let p := x.cfg.score
  change ⌈p.maxCalls⌉₊ ≤ 1 + p.levels * (8 * (p.levels + x.scoreInverseBound) + 3)
  apply Nat.ceil_le.2
  push_cast
  change 1 + (p.levels : ℚ) * (8 * (p.levels + 1 / p.lambda) + 3) ≤ _
  have h := add_le_add_left x.scoreInverseBound_spec (p.levels : ℚ)
  have h8 := mul_le_mul_of_nonneg_left h (show (0 : ℚ) ≤ 8 by norm_num)
  have h3 := add_le_add_right h8 (3 : ℚ)
  simpa only [add_comm] using add_le_add_left (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg p.levels)) 1

theorem scoreReaders (hK : 1 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b) : ScoreReaders B K a b := by
  let C := B.constants
  let A := PaddedPreciseInput B K a b
  let en := enc B K a b
  let p (x : A) := x.cfg.score
  have hSide := finiteSketchSide_polyTime C (zero_lt_one.trans_le B.ripConstant_one) B.ripRate_pos
    (fun x : A => x.valid) additive_polyTime (t_polyTime hK ha hb) alpha_polyTime beta_polyTime
    (inverseBeta_polyTime hK ha hb) n_polyTime (d_polyTime hK ha hb)
  have hFields : ComputableInPolyTime p en encScoreSamplerParameters :=
    chooseFiniteScoreFields_polyTime C (zero_lt_one.trans_le B.ripConstant_one) B.ripRate_pos
      (fun x : A => x.valid) additive_polyTime (t_polyTime hK ha hb) alpha_polyTime epsilon_polyTime
      beta_polyTime radius_polyTime (inverseBeta_polyTime hK ha hb) n_polyTime (d_polyTime hK ha hb)
  have hP := (ComputableInPolyTime.of_eq (f := scoreFields) (encIn := encScoreSamplerParameters)
    (encOut := encPair encUnary (encPair encUnary (encPair encRat (encPair encRat (encPair encRat encRat)))))
    fun _ => rfl).comp hFields
  have hd := hP.fst'
  have hk := hP.snd'.fst'
  have he := hP.snd'.snd'.fst'
  have hr := hP.snd'.snd'.snd'.fst'
  have hη := hP.snd'.snd'.snd'.snd'.fst'
  have hν := hP.snd'.snd'.snd'.snd'.snd'
  have hGrid := scoreGridParams_polyTime hd he hr hη
  have hβ := scoreFailureBudget_polyTime (p := p) hGrid he (fun x => x.scoreEpsilon_valid.2) hr hd hk
  have hM := scoreMaxCalls_polyTime (p := p) he hk
  have hMB := MaxCut.TM.natCeil_polyTime' hM
  have hCallBound : ComputableInPolyTime
      (fun x : A => 1 + x.cfg.score.levels * (8 * (x.cfg.score.levels + x.scoreInverseBound) + 3))
      en encUnary := by
    exact ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.unary_mul' hk
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 8)
          (ComputableInPolyTime.unary_add' hk scoreInverseBound_polyTime)) (ComputableInPolyTime.const 3)))
  have hCountCalls := ComputableInPolyTime.binary_to_unary_bounded hMB hCallBound scoreCountCalls_bound
  have hζ : ComputableInPolyTime (fun x : A => (p x).zeta / 2) en encRat :=
    ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_div' he (ComputableInPolyTime.const 32))
      (ComputableInPolyTime.const 2)
  have hFrac := ComputableInPolyTime.rat_div' hβ (ComputableInPolyTime.rat_mul'
    (ComputableInPolyTime.const 2) hM)
  have hCountB := (countClock_polyTime C.counterConstant C.counterExponent).comp
    (hGrid.prod (hζ.prod hFrac))
  have hCountW : ∀ x : A, x.cfg.countWidth ≤ x.tape.length := by
    intro x
    have h1 : 0 < x.cfg.countCalls :=
      Nat.ceil_pos.mpr (zero_lt_one.trans_le (scoreSampler_maxCalls_ge_one (p x) x.scoreEpsilon_valid.1))
    rw [x.property.2.1]
    change _ ≤ finiteStageBudget x.cfg x.n x.d x.blocks x.parameters.β
    have hh := Nat.le_mul_of_pos_left x.cfg.countWidth h1
    unfold finiteStageBudget projectionDrawBudget
    omega
  have hCountW' := ComputableInPolyTime.binary_to_unary_bounded hCountB
    (ComputableInPolyTime.length_bits.comp tape_polyTime) hCountW
  have hOffset := scoreOffsetWidth_polyTime C.samplerConstant C.samplerExponent C.counterConstant C.counterExponent
    (p := p) hGrid he (fun x => x.scoreEpsilon_valid.2) hr hd hk
  exact ⟨hSide, hd, hk, he, hr, hη, hν, hOffset, hCountCalls, hCountW',
    (sampleClock_polyTime C.samplerConstant C.samplerExponent).comp hGrid,
    chosenPadding_polyTime hK ha hb⟩

theorem projectionBudget_polyTime (hK : 1 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => projectionDrawBudget x.cfg x.d)
      (enc B K a b) encNat := by
  have s := scoreReaders (B := B) hK ha hb
  have hd := d_polyTime (B := B) hK ha hb
  have h : ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => projectionDrawBudget x.cfg x.d)
      (enc B K a b) encUnary := by
    have hSignDim : ComputableInPolyTime
        (fun x : PaddedPreciseInput B K a b => x.cfg.signsSide ^ 2) (enc B K a b) encUnary :=
      s.dim.of_enc_eq fun _ => rfl
    unfold projectionDrawBudget
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_mul' hSignDim (ComputableInPolyTime.unary_mul' hd hd))
            (ComputableInPolyTime.unary_mul' s.levels s.offset))
          (ComputableInPolyTime.unary_mul' s.calls s.count))
        s.pad)
      s.sample
  exact ComputableInPolyTime.unary_to_binary.comp h

end ListDecoding.PaddedPreciseInput
