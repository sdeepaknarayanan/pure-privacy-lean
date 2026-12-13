module

public import ListDecoding.Statement

/-!
# Bisection for the certificate deficit

A successful search can tolerate positive slack between the tested threshold and the
least feasible threshold. The fixed number of steps depends only on the public cap and
target accuracy.
-/

@[expose] public section

namespace ListDecoding

/-- The next bisection interval using a rational feasibility test. -/
def scoreStep (test : ℚ → Bool) (interval : ℚ × ℚ) : ℚ × ℚ :=
  let m := (interval.1 + interval.2) / 2
  if test m then (interval.1, m) else (m, interval.2)

/-- The number of feasibility calls is exactly the public number of steps. -/
def scoreInterval (test : ℚ → Bool) (cap : ℚ) : ℕ → ℚ × ℚ
  | 0 => (0, cap)
  | k + 1 => scoreStep test (scoreInterval test cap k)

/-- The midpoint of the final interval approximates the capped deficit. -/
def searchDeficit (test : ℚ → Bool) (cap : ℚ) (k : ℕ) : ℚ :=
  ((scoreInterval test cap k).1 + (scoreInterval test cap k).2) / 2

theorem scoreInterval_width (test : ℚ → Bool) (cap : ℚ) (k : ℕ) :
    (scoreInterval test cap k).2 - (scoreInterval test cap k).1 = cap / 2 ^ k := by
  induction k with
  | zero => simp [scoreInterval]
  | succ k ih =>
    rw [scoreInterval]
    unfold scoreStep
    dsimp only
    split <;> rename_i h
    all_goals
      rw [pow_succ, ← div_div, ← ih]
      ring

/-- A noisy monotone feasibility decision gives a certified interval up to the test slack.
No monotonicity of the Boolean answers in the uncertain band is required. -/
theorem searchDeficit_abs_sub_le (test : ℚ → Bool) (cap : ℚ) (k : ℕ)
    {σ δ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ cap) (hδ : 0 ≤ δ)
    (yes : ∀ q : ℚ, test q = true → σ ≤ (q : ℝ) + δ)
    (no : ∀ q : ℚ, test q = false → (q : ℝ) ≤ σ + δ) :
    |(searchDeficit test cap k : ℝ) - σ| ≤ δ + (cap : ℝ) / 2 ^ (k + 1) := by
  have hbracket (j : ℕ) : ((scoreInterval test cap j).1 : ℝ) ≤ σ + δ ∧
      σ ≤ ((scoreInterval test cap j).2 : ℝ) + δ := by
    induction j with
    | zero =>
      simp only [scoreInterval, Rat.cast_zero]
      constructor <;> linarith
    | succ j ih =>
      rw [scoreInterval, scoreStep]
      simp only
      generalize hm : ((scoreInterval test cap j).1 + (scoreInterval test cap j).2) / 2 = m
      cases hf : test m
      · simp [no m hf, ih.2]
      · simp [ih.1, yes m hf]
  have hw : ((scoreInterval test cap k).2 : ℝ) - ((scoreInterval test cap k).1 : ℝ) =
      (cap : ℝ) / 2 ^ k := by
    exact_mod_cast scoreInterval_width test cap k
  obtain ⟨hl, hr⟩ := hbracket k
  rw [abs_le]
  simp only [searchDeficit, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat, pow_succ]
  rw [← div_div, ← hw]
  constructor <;> linarith


/-- The feasible thresholds clipped to the public bound. The bound itself is always included. -/
def feasibleThresholds (cap : ℝ) (Feasible : ℝ → Prop) : Set ℝ :=
  {T | T = cap ∨ 0 ≤ T ∧ T ≤ cap ∧ Feasible T}

noncomputable def cappedDeficit (cap : ℝ) (Feasible : ℝ → Prop) : ℝ :=
  sInf (feasibleThresholds cap Feasible)

private theorem feasibleThresholds_nonneg {cap : ℝ} (hc : 0 ≤ cap) {Feasible : ℝ → Prop}
    {T : ℝ} (h : T ∈ feasibleThresholds cap Feasible) : 0 ≤ T :=
  h.elim (fun h => h.symm ▸ hc) (fun h => h.1)

theorem cappedDeficit_bounds {cap : ℝ} (hc : 0 ≤ cap) (Feasible : ℝ → Prop) :
    0 ≤ cappedDeficit cap Feasible ∧ cappedDeficit cap Feasible ≤ cap := by
  have hcap : cap ∈ feasibleThresholds cap Feasible := Or.inl rfl
  exact ⟨le_csInf ⟨cap, hcap⟩ (fun _ => feasibleThresholds_nonneg hc),
    csInf_le ⟨0, fun _ => feasibleThresholds_nonneg hc⟩ hcap⟩

theorem cappedDeficit_le {cap T : ℝ} (hc : 0 ≤ cap) (hT : 0 ≤ T)
    {Feasible : ℝ → Prop} (hf : Feasible T) :
    cappedDeficit cap Feasible ≤ T := by
  by_cases hle : T ≤ cap
  · exact csInf_le ⟨0, fun _ => feasibleThresholds_nonneg hc⟩ (Or.inr ⟨hT, hle, hf⟩)
  · exact (cappedDeficit_bounds hc Feasible).2.trans (le_of_not_ge hle)

/-- Certificates transferred to a lower level decrease the deficit, including the clipped case. -/
theorem cappedDeficit_shift {cap lo : ℝ} (hl : 0 ≤ lo) (hc : lo ≤ cap)
    {Old New : ℝ → Prop} (transfer : ∀ T : ℝ, 0 ≤ T → T ≤ cap → Old T → New T) :
    cappedDeficit lo New ≤ cappedDeficit cap Old := by
  apply le_csInf ⟨cap, Or.inl rfl⟩
  intro T hT
  rcases hT with rfl | ⟨h₀, hc', hf⟩
  · exact (cappedDeficit_bounds hl New).2.trans hc
  · exact cappedDeficit_le hl h₀ (transfer T h₀ hc' hf)

/-- A uniform additive slack on transferred certificates gives the same deficit slack. -/
theorem cappedDeficit_slack {cap δ : ℝ} (hc : 0 ≤ cap) (hδ : 0 ≤ δ)
    {Old New : ℝ → Prop} (transfer : ∀ T : ℝ, 0 ≤ T → T ≤ cap → Old T → New (T + δ)) :
    cappedDeficit cap New ≤ cappedDeficit cap Old + δ := by
  rw [← sub_le_iff_le_add]
  apply le_csInf ⟨cap, Or.inl rfl⟩
  intro T hT
  rw [sub_le_iff_le_add]
  rcases hT with rfl | ⟨h₀, hc', hf⟩
  · exact (cappedDeficit_bounds hc New).2.trans (le_add_of_nonneg_right hδ)
  · exact cappedDeficit_le hc (add_nonneg h₀ hδ) (transfer T h₀ hc' hf)

end ListDecoding
