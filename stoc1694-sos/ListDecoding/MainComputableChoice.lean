module

public import ListDecoding.MainSampleReduction

@[expose] public section

namespace ListDecoding

def rankCoefficient (m : Model) : ℚ :=
  if m = .additive then 12 else 17

def halfRankTest (p : Parameters) (k : ℕ) : Bool :=
  decide ((rankCoefficient p.model) ^ p.t ≤
    (k : ℚ) ^ p.t * (p.α / 2) ^ (2 * p.t - 2))

/-- The precise half-fraction rank, obtained by bounded rational comparisons. -/
def rationalHalfRank (p : Parameters) (n : ℕ) : ℕ :=
  ((List.range (70 * n ^ 2 + 1)).find? (halfRankTest p)).getD 0

private theorem halfRankTest_iff {p : Parameters} {n d : ℕ} (hv : p.Valid n d 2) (k : ℕ) :
    halfRankTest p k = true ↔ rank p.model ((p.α : ℝ) / 2) p.t ≤ k := by
  let a : ℝ := (p.α : ℝ) / 2
  let c : ℝ := rankCoefficient p.model
  let z : ℝ := -2 + 2 / (p.t : ℝ)
  let s : ℕ := 2 * p.t - 2
  have ha0 : (0 : ℝ) < p.α := by exact_mod_cast hv.2.2.2.2.1
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 ≤ c := by dsimp [c, rankCoefficient]; split <;> norm_num
  have htn := hv.2.2.1
  have ht : 0 < p.t := by omega
  have htR : (0 : ℝ) < p.t := by exact_mod_cast ht
  have hzs : z * (p.t : ℝ) = -(s : ℝ) := by
    dsimp [z, s]
    rw [Nat.cast_sub (show 2 ≤ 2 * p.t by omega)]
    push_cast
    field_simp
    ring
  have hpow : (c * a ^ z) ^ p.t = c ^ p.t / a ^ s := calc
    _ = c ^ p.t * a ^ (z * (p.t : ℝ)) := by
      rw [mul_pow, Real.rpow_mul ha.le, Real.rpow_natCast]
    _ = _ := by rw [hzs, Real.rpow_neg ha.le, Real.rpow_natCast, div_eq_mul_inv]
  have htest : halfRankTest p k = true ↔ (c : ℝ) ^ p.t ≤ (k : ℝ) ^ p.t * a ^ s := by
    rw [halfRankTest, decide_eq_true_eq, ← Rat.cast_le (K := ℝ)]
    dsimp only [a, c, s]
    push_cast
    rfl
  rw [htest, ← div_le_iff₀ (show 0 < a ^ s by positivity), ← hpow]
  rw [pow_le_pow_iff_left₀ (mul_nonneg hc (by positivity)) (Nat.cast_nonneg _) ht.ne']
  unfold rank
  rw [Nat.ceil_le]
  dsimp [c, rankCoefficient, a, z]
  split <;> norm_num

theorem rationalHalfRank_eq {p : Parameters} {n d : ℕ} (hv : p.Valid n d 2) :
    rationalHalfRank p n = rank p.model ((p.α : ℝ) / 2) p.t := by
  let a : ℝ := p.α
  let r := rank p.model (a / 2) p.t
  have ha : 0 < a := by dsimp [a]; exact_mod_cast hv.2.2.2.2.1
  have ha1 : a ≤ 1 := by dsimp [a]; exact_mod_cast hv.2.2.2.2.2.1
  have hn : (0 : ℝ) < n := by exact_mod_cast hv.1
  have ht' := hv.2.2.1
  have ht : (0 : ℝ) < p.t := by exact_mod_cast (show 0 < p.t by omega)
  have hCount : (inlierCount p.α n : ℝ) = a * n := hv.2.2.2.2.2.2.2.2.2.2.2
  have hcount : 0 < inlierCount p.α n := by
    have hh : (0 : ℝ) < inlierCount p.α n := hCount.symm ▸ mul_pos ha hn
    exact_mod_cast hh
  have hnα : a⁻¹ ≤ (n : ℝ) := by
    rw [← one_div, div_le_iff₀ ha, mul_comm]
    have hh : (1 : ℝ) ≤ inlierCount p.α n := by exact_mod_cast hcount
    exact hCount ▸ hh
  have hhi : (r : ℝ) ≤ 70 * (n : ℝ) ^ 2 := calc
    _ ≤ 70 * a ^ (-2 + 2 / (p.t : ℝ)) := halfFraction_rank_le hv
    _ ≤ 70 * a ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge ha ha1 (by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht.le]))
      (by norm_num)
    _ = 70 * (a⁻¹) ^ 2 := by
      rw [Real.rpow_neg ha.le, Real.rpow_two, inv_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnα _) (by norm_num)
  have hr : r ≤ 70 * n ^ 2 := by exact_mod_cast hhi
  have hfind : (List.range (70 * n ^ 2 + 1)).find? (halfRankTest p) = some r := by
    apply List.find?_eq_some_iff_getElem.mpr
    refine ⟨(halfRankTest_iff hv r).mpr le_rfl, r, ?_, List.getElem_range _, ?_⟩
    · rw [List.length_range]
      omega
    · intro j hj
      rw [List.getElem_range]
      have hno : ¬ halfRankTest p j = true :=
        fun h ↦ (not_le_of_gt hj) ((halfRankTest_iff hv j).mp h)
      simpa using hno
  unfold rationalHalfRank
  rw [hfind, Option.getD_some]

/-- Computable block selection on the rational input. -/
def rationalMainBlockCount (C : ℚ) (p : Parameters) (n d : ℕ) : ℕ :=
  ⌈max 1 (8 * C) * rationalHalfRank p n * mainLogUpper p n d / (p.ε * p.α ^ 2)⌉₊

theorem rationalMainBlockCount_eq (C : ℚ) {p : Parameters} {n d : ℕ}
    (hv : p.Valid n d 2) :
    rationalMainBlockCount C p n d = mainPublicBlockCount C p n d := by
  unfold rationalMainBlockCount mainPublicBlockCount
  rw [rationalHalfRank_eq hv, ← Int.ceil_toNat, ← Int.ceil_toNat, ← Rat.ceil_cast (α := ℝ)]
  push_cast
  rfl

/-- The full sample reduction using a public block count computed with rational arithmetic. -/
theorem exists_rational_main_sample_reduction (C_RIP c_RIP C : ℚ)
    (hCRIP : 0 ≤ C_RIP) (hcRIP : 0 < c_RIP) (hC : 0 ≤ C) :
    ∃ K : ℕ, (4 : ℝ) ≤ K ∧ ∀ (p : Parameters) (n d : ℕ), p.Valid n d 2 →
      mainThreshold K p d ≤ n →
      let T := rationalMainBlockCount C p n d
      let n' := T * (n / T)
      let p' : Parameters := {p with α := preprocessedAlpha p.α n'}
      n' ≤ n ∧ (7 : ℝ) * n / 8 ≤ n' ∧ (n : ℝ) - n' ≤ (p.α : ℝ) * n / 8 ∧
      16 ≤ (p.α : ℝ) * n ∧ (p.α : ℝ) / 2 ≤ p'.α ∧
      p'.Valid n' d 1 ∧ BlockShape p' n' T ∧ PreciseSamples C_RIP c_RIP C p' n' d T := by
  obtain ⟨K, hK, h⟩ := exists_main_sample_reduction C_RIP c_RIP C
    (by exact_mod_cast hCRIP) (by exact_mod_cast hcRIP) (by exact_mod_cast hC)
  refine ⟨K, hK, fun p n d hp hs ↦ ?_⟩
  simpa only [rationalMainBlockCount_eq C hp] using h p n d hp hs

end ListDecoding
