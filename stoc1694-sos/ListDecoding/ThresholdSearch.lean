module

public import ListDecoding.ScoreBisection

/-!
# Exact feasible thresholds and bounded rational queries
-/

@[expose] public section

namespace ListDecoding

/-- Rejection at a rational threshold excludes every strictly smaller feasible threshold. -/
theorem cappedDeficit_ge_of_not_accepted {cap q : ℚ} {Feasible : ℝ → Prop}
    (hcap : 0 ≤ cap) (hq : q ≤ cap)
    (hr : ∀ T : ℝ, 0 ≤ T → Feasible T → T < (q : ℝ) → False) :
    (q : ℝ) ≤ cappedDeficit (cap : ℝ) Feasible := by
  have hc : (q : ℝ) ≤ (cap : ℝ) := by exact_mod_cast hq
  unfold cappedDeficit
  apply le_csInf ⟨(cap : ℝ), Or.inl rfl⟩
  intro T hT
  rcases hT with rfl | ⟨hT, _, hF⟩
  · exact hc
  · exact le_of_not_gt (hr T hT hF)

/-- An accepting exact test with certified residual and a monotone feasibility region
gives all conclusions used in the rational searches. -/
theorem estimateDeficit_of_certified_test (test : ℚ → Bool) {cap accuracy : ℚ}
    (hcap : 0 ≤ cap) (hacc : 0 < accuracy) (Feasible : ℝ → Prop)
    (hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → Feasible a → Feasible b)
    (hac : ∀ q : ℚ, 0 ≤ q → q ≤ cap → test q = true → Feasible ((q : ℝ) + accuracy / 4))
    (hrej : ∀ q : ℚ, 0 ≤ q → q ≤ cap → Feasible (q : ℝ) → test q = true) :
    let steps := scoreBisectionSteps cap (accuracy / 2)
    |(searchDeficit test cap steps : ℝ) - cappedDeficit (cap : ℝ) Feasible| ≤ (accuracy : ℝ) / 2 := by
  let k := scoreBisectionSteps cap (accuracy / 2)
  let σ := cappedDeficit (cap : ℝ) Feasible
  change |(searchDeficit test cap k : ℝ) - σ| ≤ (accuracy : ℝ) / 2
  have hc : (0 : ℝ) ≤ cap := by exact_mod_cast hcap
  have ha : (0 : ℝ) < accuracy := by exact_mod_cast hacc
  have hσ := cappedDeficit_bounds hc Feasible
  have hy (q : ℚ) (hq : 0 ≤ q) (hqc : q ≤ cap) (h : test q = true) :
      σ ≤ (q : ℝ) + accuracy / 4 :=
    cappedDeficit_le hc (add_nonneg (by exact_mod_cast hq) (by positivity)) (hac q hq hqc h)
  have hn (q : ℚ) (hq : 0 ≤ q) (hqc : q ≤ cap) (h : test q = false) :
      (q : ℝ) ≤ σ := by
    apply cappedDeficit_ge_of_not_accepted hcap hqc
    intro T hT hf hq'
    rw [hrej q hq hqc (hmono T q hT hq'.le hf)] at h
    contradiction
  have hh := scoreInterval_bracket test hcap k hσ.1 hσ.2 (by positivity : 0 ≤ (accuracy : ℝ) / 4) hy hn
  have hw := scoreBisectionSteps_width test hcap (show 0 < accuracy / 2 by positivity)
  change (scoreInterval test cap k).2 - (scoreInterval test cap k).1 ≤ accuracy / 2 at hw
  rw [scoreInterval_width] at hw
  have hw' : (cap : ℝ) / 2 ^ k ≤ (accuracy : ℝ) / 2 := by exact_mod_cast hw
  refine (searchDeficit_abs_sub_le_of_bracket _ _ _ (by positivity) hh).trans ?_
  rw [pow_succ, ← div_div]
  linarith only [hw']

end ListDecoding
