module

public import ListDecoding.ScoreOptimizers
public import ListDecoding.ScoreSchedule

/-!
# Checked endpoint invariants for the two score searches
-/

@[expose] public section

namespace ListDecoding

theorem scoreInterval_upper_success (test : ℚ → Bool) (cap : ℚ) (steps : ℕ)
    (htest : test cap = true) : test (scoreInterval test cap steps).2 = true := by
  induction steps with
  | zero => exact htest
  | succ i ih =>
    rw [scoreInterval, scoreStep]
    dsimp only
    split <;> assumption

theorem scoreInterval_lower_zero_or_rejected (test : ℚ → Bool) (cap : ℚ) (steps : ℕ) :
    (scoreInterval test cap steps).1 = 0 ∨ test (scoreInterval test cap steps).1 = false := by
  induction steps with
  | zero => exact Or.inl rfl
  | succ i ih =>
    rw [scoreInterval, scoreStep]
    dsimp only
    split
    · exact ih
    · exact Or.inr (Bool.eq_false_iff.mpr ‹_›)

theorem scoreInterval_bracket (test : ℚ → Bool) {cap : ℚ} (hcap : 0 ≤ cap) (k : ℕ)
    {σ δ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ cap) (hδ : 0 ≤ δ)
    (yes : ∀ q : ℚ, 0 ≤ q → q ≤ cap → test q = true → σ ≤ (q : ℝ) + δ)
    (no : ∀ q : ℚ, 0 ≤ q → q ≤ cap → test q = false → (q : ℝ) ≤ σ) :
    ((scoreInterval test cap k).1 : ℝ) ≤ σ ∧ σ ≤ ((scoreInterval test cap k).2 : ℝ) + δ := by
  induction k with
  | zero =>
    simp only [scoreInterval, Rat.cast_zero]
    exact ⟨hσ₀, hσ₁.trans (le_add_of_nonneg_right hδ)⟩
  | succ j ih =>
    obtain ⟨hl, hm, hr⟩ := scoreInterval_bounds test hcap j
    have hnonneg : 0 ≤ ((scoreInterval test cap j).1 + (scoreInterval test cap j).2) / 2 := by linarith
    have hle : ((scoreInterval test cap j).1 + (scoreInterval test cap j).2) / 2 ≤ cap := by linarith
    rw [scoreInterval, scoreStep]
    dsimp only
    split
    · exact ⟨ih.1, yes _ hnonneg hle ‹_›⟩
    · exact ⟨no _ hnonneg hle (Bool.eq_false_iff.mpr ‹_›), ih.2⟩

theorem searchDeficit_abs_sub_le_of_bracket (test : ℚ → Bool) (cap : ℚ) (k : ℕ)
    {σ δ : ℝ} (hδ : 0 ≤ δ)
    (hbracket : ((scoreInterval test cap k).1 : ℝ) ≤ σ ∧
      σ ≤ ((scoreInterval test cap k).2 : ℝ) + δ) :
    |(searchDeficit test cap k : ℝ) - σ| ≤ δ + (cap : ℝ) / 2 ^ (k + 1) := by
  have hw : ((scoreInterval test cap k).2 : ℝ) - ((scoreInterval test cap k).1 : ℝ) =
      (cap : ℝ) / 2 ^ k := by exact_mod_cast scoreInterval_width test cap k
  rw [abs_le]
  simp only [searchDeficit, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat, pow_succ]
  rw [← div_div, ← hw]
  constructor <;> linarith [hbracket.1, hbracket.2]

/-- The search width has the accuracy requested by the public dyadic schedule. -/
theorem scoreBisectionSteps_width (test : ℚ → Bool) {cap a : ℚ} (hc : 0 ≤ cap) (ha : 0 < a) :
    (scoreInterval test cap (scoreBisectionSteps cap a)).2 -
      (scoreInterval test cap (scoreBisectionSteps cap a)).1 ≤ a := by
  rw [scoreInterval_width]
  have hpow : (2 : ℚ) ^ MaxCut.clogQ (cap / a) ≤ (2 : ℚ) ^ scoreBisectionSteps cap a := by
    apply pow_le_pow_right₀ (by norm_num)
    unfold scoreBisectionSteps
    omega
  have h := (MaxCut.le_two_pow_clogQ (cap / a)).trans hpow
  apply (div_le_iff₀ (by positivity)).mpr
  rw [mul_comm]
  exact (div_le_iff₀ ha).mp h

end ListDecoding
