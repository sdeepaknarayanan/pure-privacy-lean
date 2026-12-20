import Solutions.SBMPartialCited

set_option autoImplicit false

namespace PurePrivacy1694.SBMPartial

private theorem eventProb_mono {Ω : Type*} (p : PMF Ω) {E F : Set Ω}
    (h : E ⊆ F) : KSMain.eventProb p E ≤ KSMain.eventProb p F := by
  have h1 : p.toOuterMeasure Set.univ = 1 :=
    (p.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)
  have hF : p.toOuterMeasure F ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((MeasureTheory.measure_mono (Set.subset_univ F)).trans h1.le)
  exact ENNReal.toReal_mono hF (MeasureTheory.measure_mono h)

/-- The fixed linear sketch dimension giving rank-four distortion (1/10)
and failure probability at most `exp (-n)` in (7.3). The prefactor in the
cited RIP theorem is absorbed into the absolute sketch-dimension constant. -/
theorem rank_four_rip (hRIP : Cited.RandomSignRIP) :
    ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∀ n : ℕ, 1 ≤ n →
      1 - Real.exp (-(n : ℝ)) ≤
        KSMain.eventProb (PMF.uniformOfFintype (Fin (C₀ * n) → Fin n → Fin n → Bool))
          {ξ | Cited.RankRIP 4 (1 / 10) ξ} := by
  obtain ⟨A, D, c, hA, hD, hc, hcip⟩ :=
    hRIP (1 / 10) (by norm_num) (by norm_num)
  obtain ⟨C₀, hC₀⟩ := exists_nat_gt (max 1 (max (4 * D) ((A + 1) / c)))
  have hC : (1 : ℝ) ≤ (C₀ : ℝ) := (le_max_left _ _).trans hC₀.le
  refine ⟨C₀, by exact_mod_cast hC, ?_⟩
  intro n hn
  let r := min 4 n
  have hr : 1 ≤ r := le_min (by norm_num) hn
  have hrn : r ≤ n := min_le_right _ _
  have hr4 : r ≤ 4 := min_le_left _ _
  have hr4R : (r : ℝ) ≤ 4 := by exact_mod_cast hr4
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hCD : 4 * D ≤ (C₀ : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hC₀.le)
  have hCc : A + 1 ≤ c * (C₀ : ℝ) := by
    have h : (A + 1) / c ≤ (C₀ : ℝ) :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hC₀.le)
    simpa only [mul_comm] using (div_le_iff₀ hc).mp h
  have hsamples : D * n * r ≤ ((C₀ * n : ℕ) : ℝ) := by
    push_cast
    calc
      D * (n : ℝ) * (r : ℝ) ≤ D * (n : ℝ) * 4 :=
        mul_le_mul_of_nonneg_left hr4R (by positivity)
      _ = (4 * D) * (n : ℝ) := by ring
      _ ≤ (C₀ : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hCD (by positivity)
  have hfailure : A * Real.exp (-c * ((C₀ * n : ℕ) : ℝ)) ≤ Real.exp (-(n : ℝ)) := by
    have hAexp : A ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
    have hrate : A + (n : ℝ) ≤ c * (C₀ : ℝ) * (n : ℝ) := by
      calc
        A + (n : ℝ) ≤ (A + 1) * (n : ℝ) := by nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hnR)]
        _ ≤ _ := mul_le_mul_of_nonneg_right hCc (by positivity)
    calc
      _ ≤ Real.exp A * Real.exp (-c * ((C₀ * n : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hAexp (Real.exp_pos _).le
      _ = Real.exp (A + -c * ((C₀ * n : ℕ) : ℝ)) := (Real.exp_add _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        push_cast
        nlinarith only [hrate]
  have htail := hcip n (C₀ * n) r hn hr hrn hsamples
  refine (sub_le_sub_left hfailure 1).trans (htail.trans (eventProb_mono _ ?_))
  intro ξ hξ X hX hXrank
  exact hξ X hX (le_min hXrank X.rank_le_width)

end PurePrivacy1694.SBMPartial
