module

public import ListDecoding.ConfiguredPrecise

/-! A fixed exponent bounds the complete fair-coin tape on the precise sample domain. -/

@[expose] public section

open Turing.MultiTapeTM

namespace ListDecoding

theorem valid_aggregationSlots_le {p : Parameters} {n d : ℕ} (hv : p.Valid n d 1) :
    aggregationSlots p.α ≤ 80 * n := by
  unfold aggregationSlots
  apply Nat.ceil_le.2
  rw [Nat.cast_mul, Nat.cast_ofNat, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (valid_inv_alpha_le hv) (by norm_num)


namespace ValidScoreInput

variable {c : FiniteConstants}

def workSize (x : ValidScoreInput c) : ℕ := preciseTailWorkSize x.p x.n x.d x.bits

theorem workSize_headers (x : ValidScoreInput c) :
    x.n ≤ x.workSize ∧ x.d ≤ x.workSize ∧ x.p.t ≤ x.workSize ∧ x.bits ≤ x.workSize ∧
      ⌈1 / x.p.β⌉₊ ≤ x.workSize := by
  let H := x.n + x.d ^ x.p.t + 1
  let L := x.bits + 1
  let V := ⌈(1 : ℚ) / x.p.β⌉₊ + 1
  change x.n ≤ H ^ x.p.t * L * V ∧ x.d ≤ H ^ x.p.t * L * V ∧
    x.p.t ≤ H ^ x.p.t * L * V ∧ x.bits ≤ H ^ x.p.t * L * V ∧
      ⌈1 / x.p.β⌉₊ ≤ H ^ x.p.t * L * V
  have hH : 2 ≤ H := by have := x.valid.1; unfold H; omega
  have ht : x.p.t ≠ 0 := by have := x.valid.2.2.1; omega
  have hHP := Nat.le_self_pow ht H
  have hpos : 0 < H ^ x.p.t := Nat.pow_pos (by omega)
  have hPow : H ^ x.p.t ≤ H ^ x.p.t * L * V :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hn : x.n ≤ H := by unfold H; omega
  have hd : x.d ^ x.p.t ≤ H := by unfold H; omega
  exact ⟨hn.trans (hHP.trans hPow), (Nat.le_self_pow ht _).trans (hd.trans (hHP.trans hPow)),
    (Nat.lt_two_pow_self : x.p.t < 2 ^ x.p.t).le.trans
      ((Nat.pow_le_pow_left hH _).trans hPow),
    (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ hpos).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))),
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hpos (Nat.succ_pos _)))⟩

theorem workSize_positive (x : ValidScoreInput c) : 0 < x.workSize :=
  x.valid.1.trans_le x.workSize_headers.1

theorem config_padding_le (x : ValidScoreInput c) :
    x.config.scoreDrawWidth ≤ c.paddingConstant * x.workSize ^ c.paddingExponent := by
  unfold config chooseFiniteParameters
  change bitBound c.paddingConstant c.paddingExponent c.paddingExponent
    x.n x.d x.p.t x.p.β x.bits ≤ _
  unfold bitBound
  rw [Nat.mul_assoc c.paddingConstant, Nat.mul_assoc c.paddingConstant]
  apply Nat.mul_le_mul_left
  simpa only [workSize, max_self, blockPublicBase] using
    preciseTailWorkSize_absorbs x.p x.n x.d x.bits x.bits c.paddingExponent
      c.paddingExponent le_rfl

end ValidScoreInput

theorem preciseTailCoinFields_polyBounded (c : FiniteConstants) :
    PolyBounded (ValidScoreInput.workSize (c := c)) (fun x =>
      x.n * partitionKeyWidth x.n x.p.β + x.n * blockDrawBudget x.config +
        x.config.aggregation.rounds * x.config.aggregationWidth) := by
  let A := ValidScoreInput c
  let size := ValidScoreInput.workSize (c := c)
  have hn : PolyBounded size (fun x => x.n) :=
    PolyBounded.self.mono (fun x => x.workSize_headers.1)
  have ht : PolyBounded size (fun x => x.p.t) :=
    PolyBounded.self.mono (fun x => x.workSize_headers.2.2.1)
  have hHalf : PolyBounded size (fun x : A => x.p.t / 2) := ht.mono (fun _ => Nat.div_le_self _ _)
  have hα : RatBits size (fun x => x.p.α) :=
    PolyBounded.self.mono (fun x => (preciseInput_ratFieldBits x.p x.blocks x.data).1.trans
      x.workSize_headers.2.2.2.1)
  have hβ : RatBits size (fun x => x.p.β) :=
    PolyBounded.self.mono (fun x => (preciseInput_ratFieldBits x.p x.blocks x.data).2.2.1.trans
      x.workSize_headers.2.2.2.1)
  have hR : RatBits size (fun x => x.p.R) :=
    PolyBounded.self.mono (fun x => (preciseInput_ratFieldBits x.p x.blocks x.data).2.2.2.1.trans
      x.workSize_headers.2.2.2.1)
  have hPart : PolyBounded size (fun x => partitionKeyWidth x.n x.p.β) :=
    rat_clog (rat_div (rat_mul (rat_const 8) (rat_pow (rat_nat hn) (PolyBounded.const 2))) hβ)
  have hSlots : PolyBounded size (fun x => x.config.aggregation.candidatesPerBlock) :=
    ((PolyBounded.const 80).mul hn).mono (fun x => valid_aggregationSlots_le x.valid)
  have hRootBits {power : A → ℕ} {value : A → ℚ} (hpower : ∀ x, 0 < power x)
      (hvalue : RatBits size value) :
      RatBits size (fun x => (ceilPowerRoot (power x) (value x) : ℚ)) :=
    (((PolyBounded.const 2).mul hvalue).add (PolyBounded.const 6)).mono
      (fun x => ceilPowerRoot_castBits _ _ (hpower x))
  have htPos (x : A) : 0 < x.p.t := by have := x.valid.2.2.1; omega
  have hFar : RatBits size (fun x => x.config.Rbar) :=
    rat_add hR (rat_mul (hRootBits (fun _ => by decide : ∀ _ : A, 0 < (2 : ℕ)) (rat_nat ht))
      (hRootBits htPos (rat_nat hn)))
  have hCoef : RatBits size (fun x => rankCoefficient x.p.model) := by
    apply ((rat_const (size := size) 12).add (rat_const 17)).mono
    intro x
    dsimp only [rankCoefficient]
    split <;> omega
  have hRank : RatBits size (fun x => (finiteSketchRank x.p : ℚ)) :=
    hRootBits htPos (rat_div (rat_pow hCoef ht)
      (rat_pow hα (((PolyBounded.const 2).mul ht).mono (fun _ => Nat.sub_le _ _))))
  have hRadial : RatBits size (fun x => x.config.radialAccuracy) := by
    apply ((PolyBounded.const 2).mul ((PolyBounded.const 6).add
      ((hn.add (PolyBounded.const 20)).mul
        (PolyBounded.const (scoreRatBits 2))))).mono
    intro x
    change scoreRatBits ((2 : ℚ) ^ (-((x.n + 20 : ℕ) : ℤ))) ≤ _
    simpa only [Int.natAbs_neg, Int.natAbs_natCast] using scoreRatBits_dyadic_le (-((x.n + 20 : ℕ) : ℤ))
  have hThreshold : RatBits size (fun x => x.config.threshold) :=
    rat_div hRadial (rat_pow (rat_mul (rat_mul (rat_nat hn) hRank) hFar)
      ((PolyBounded.const c.precisionMultiplier).mul hHalf))
  have hWidth : PolyBounded size (fun x => x.config.candidateDrawWidth) :=
    (rat_clog (rat_div (rat_nat ((((PolyBounded.const 8).mul hn).mul hn).mul hSlots))
      (rat_mul hThreshold hRadial))).add (PolyBounded.const 1)
  have hAgg : PolyBounded size (fun x => x.config.aggregationWidth) :=
    ((PolyBounded.const c.paddingConstant).mul (PolyBounded.self.pow c.paddingExponent)).mono
      (fun x => x.config_padding_le)
  exact ((hn.mul hPart).add (hn.mul (hSlots.mul hWidth))).add
    (((PolyBounded.const 2).mul hSlots).mul hAgg)

theorem exists_preciseCoinBound {ks kc : ℕ} {S CS : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool CS Unit)
    (solve : SoS.Solver.Input → SoS.Solver.Output)
    (choose : Cited.DensestBallInput × List Bool → List ℚ) (coins : Cited.DensestBallInput → ℕ)
    (c : FiniteConstants) (Csize : ℚ)
    (hScore : ∀ x : PreciseScoreInput c Csize,
      let f := x.config
      f.score.dimension * x.d ^ 2 + scorePublicBudget f ≤ f.scoreDrawWidth) :
    ∃ K e : ℕ, 0 < K ∧ 0 < e ∧
      ∀ x, PreciseMachineInput c.C_RIP c.c_RIP Csize x →
        (finitePreciseProgram sample count solve choose coins c).coinCount x ≤ inputBitBudget K e e x := by
  have hPad : PolyBounded (ValidScoreInput.workSize (c := c)) (fun x => x.config.scoreDrawWidth) :=
    ((PolyBounded.const c.paddingConstant).mul (PolyBounded.self.pow c.paddingExponent)).mono
      (fun x => x.config_padding_le)
  obtain ⟨K, D, hBound⟩ := (hPad.add (hPad.add (preciseTailCoinFields_polyBounded c))).exists_le
  refine ⟨K * 2 ^ D + 1, D + 1, by omega, by omega, ?_⟩
  rintro word ⟨p, n, d, T, X, hv, hs, hSample, rfl⟩
  let x : ValidScoreInput c := ⟨p, n, d, T, X, hv⟩
  let y : PreciseScoreInput c Csize := ⟨x, hSample⟩
  have hT : T ≤ n := Nat.le_of_dvd hv.1 hs.2.1
  have hConfig : finiteInputParameters c (mkInput p T X) = x.config := by
    rw [finiteInputParameters, inputParameters_mkInput, inputRecords_mkInput]
    rfl
  have hProjection : projectionDrawBudget x.config d ≤
      x.config.scoreDrawWidth + x.config.scoreDrawWidth := by
    have hh := hScore y
    dsimp only [y, x, PreciseScoreInput.config] at hh
    change x.config.score.dimension * d ^ 2 + scorePublicBudget x.config ≤ x.config.scoreDrawWidth at hh
    unfold scorePublicBudget at hh
    unfold projectionDrawBudget
    have hdim : x.config.score.dimension = x.config.signsSide ^ 2 := rfl
    rw [hdim, pow_two d] at hh
    omega
  have hCoin : (finitePreciseProgram sample count solve choose coins c).coinCount (mkInput p T X) ≤
      K * (x.workSize + 1) ^ D := by
    change finiteStageBudget (finiteInputParameters c (mkInput p T X))
      (inputRecords (mkInput p T X)).length d T (inputParameters (mkInput p T X)).β ≤ _
    rw [hConfig, inputRecords_mkInput, inputParameters_mkInput]
    unfold finiteStageBudget
    have hn := Nat.mul_le_mul_right (blockDrawBudget x.config) hT
    have hb := hBound x
    change x.config.scoreDrawWidth + (x.config.scoreDrawWidth +
        (n * partitionKeyWidth n p.β + n * blockDrawBudget x.config +
          x.config.aggregation.rounds * x.config.aggregationWidth)) ≤ _ at hb
    omega
  refine hCoin.trans ?_
  rw [inputBitBudget_mkInput]
  let w := x.workSize
  have hsize : w + 1 ≤ 2 * w := by have := x.workSize_positive; omega
  calc
    _ ≤ K * (2 * w) ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsize _)
    _ = (K * 2 ^ D) * w ^ D := by rw [mul_pow, mul_assoc]
    _ ≤ _ := by
      unfold w ValidScoreInput.workSize preciseTailWorkSize blockPublicBase bitBound
      dsimp only [x, ValidScoreInput.bits]
      simp only [mul_pow, ← pow_mul, ← Nat.mul_assoc]
      have hExp : p.t * D ≤ (D + 1) * p.t := by rw [Nat.mul_comm p.t D]; gcongr; omega
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _)
        (Nat.pow_le_pow_right (Nat.succ_pos _) hExp))
        (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)))
        (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _))

end ListDecoding
