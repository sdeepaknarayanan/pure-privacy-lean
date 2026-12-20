import Solutions.SBMPartialEmpirical

set_option autoImplicit false

open scoped BigOperators
open PurePrivacy1694.KSMain

namespace PurePrivacy1694.SBMPartial

abbrev SketchSpace (p : ℕ) := EuclideanSpace ℝ (Fin p)

variable {n p : ℕ}

/-- The unnormalized sign sketch whose coefficients are exactly integers. -/
noncomputable def rawSketch (ξ : Fin p → Fin n → Fin n → Bool)
    (X : Matrix (Fin n) (Fin n) ℝ) : SketchSpace p :=
  WithLp.toLp 2 (fun l => ∑ i, ∑ j, sign (ξ l i j) * X i j)

theorem rawSketch_combo (ξ : Fin p → Fin n → Fin n → Bool)
    (a b : ℝ) (X Y : Matrix (Fin n) (Fin n) ℝ) :
    rawSketch ξ (a • X + b • Y) = a • rawSketch ξ X + b • rawSketch ξ Y := by
  ext l
  change (∑ i, ∑ j, sign (ξ l i j) * (a * X i j + b * Y i j)) =
    a * (∑ i, ∑ j, sign (ξ l i j) * X i j) + b * (∑ i, ∑ j, sign (ξ l i j) * Y i j)
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem rawSketch_continuous (ξ : Fin p → Fin n → Fin n → Bool) : Continuous (rawSketch ξ) := by
  unfold rawSketch
  fun_prop

/-- The residual used by the finite implementation. The common square root is
used only in the analysis of the rational block constraint. -/
noncomputable def residual (ξ : Fin p → Fin n → Fin n → Bool)
    (X : Matrix (Fin n) (Fin n) ℝ) (w : SketchSpace p) : ℝ :=
  ‖rawSketch ξ X - w‖ / Real.sqrt p

noncomputable def penalizedObjective (G : Graph n) (ξ : Fin p → Fin n → Fin n → Bool)
    (Λ : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) (w : SketchSpace p) : ℝ :=
  empiricalScore G X - Λ * max 0 (residual ξ X w - 1 / 2)

/-- The score on real sketch coordinates from the exact finite construction. -/
noncomputable def penalizedScore (G : Graph n) (ξ : Fin p → Fin n → Fin n → Bool)
    (Λ : ℝ) (w : SketchSpace p) : ℝ :=
  sSup ((fun X => penalizedObjective G ξ Λ X w) '' elliptope n)

theorem penalizedScore_is_max (G : Graph n) (ξ : Fin p → Fin n → Fin n → Bool)
    (Λ : ℝ) (w : SketchSpace p) :
    ∃ X ∈ elliptope n, penalizedScore G ξ Λ w = penalizedObjective G ξ Λ X w ∧
      ∀ Y ∈ elliptope n, penalizedObjective G ξ Λ Y w ≤ penalizedScore G ξ Λ w := by
  let f := fun X => penalizedObjective G ξ Λ X w
  have hf : Continuous f := by
    have hsk := rawSketch_continuous ξ
    dsimp [f, penalizedObjective, residual]
    simp_rw [empiricalScore_eq]
    fun_prop
  obtain ⟨X, hX, hmax⟩ := (elliptope_compact n).exists_isMaxOn
    (elliptope_nonempty n) hf.continuousOn
  have hupper : ∀ y ∈ f '' elliptope n, y ≤ f X := by
    rintro y ⟨Y, hY, rfl⟩
    exact hmax hY
  have he : penalizedScore G ξ Λ w = f X := by
    change sSup (f '' elliptope n) = f X
    exact le_antisymm (csSup_le ⟨f X, X, hX, rfl⟩ hupper)
      (le_csSup ⟨f X, hupper⟩ ⟨X, hX, rfl⟩)
  refine ⟨X, hX, he, ?_⟩
  intro Y hY
  rw [he]
  exact hmax hY

theorem elliptope_convex (n : ℕ) : Convex ℝ (elliptope n) := by
  intro X hX Y hY a b ha hb hab
  refine ⟨(hX.1.smul ha).add (hY.1.smul hb), ?_⟩
  intro i
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hX.2 i, hY.2 i, mul_one]
  exact hab

private theorem empiricalScore_combo (G : Graph n) (a b : ℝ)
    (X Y : Matrix (Fin n) (Fin n) ℝ) :
    empiricalScore G (a • X + b • Y) = a * empiricalScore G X + b * empiricalScore G Y := by
  simp_rw [empiricalScore_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

private theorem residual_combo_le (ξ : Fin p → Fin n → Fin n → Bool)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (X Y : Matrix (Fin n) (Fin n) ℝ)
    (w z : SketchSpace p) :
    residual ξ (a • X + b • Y) (a • w + b • z) ≤
      a * residual ξ X w + b * residual ξ Y z := by
  unfold residual
  rw [rawSketch_combo, show a • rawSketch ξ X + b • rawSketch ξ Y - (a • w + b • z) =
    a • (rawSketch ξ X - w) + b • (rawSketch ξ Y - z) by simp [smul_sub]; abel]
  calc
    _ ≤ (‖a • (rawSketch ξ X - w)‖ + ‖b • (rawSketch ξ Y - z)‖) / Real.sqrt p :=
      div_le_div_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ha, abs_of_nonneg hb]
      ring

/-- Concavity of the envelope follows by mixing maximizing witnesses. -/
theorem penalizedScore_concave (G : Graph n) (ξ : Fin p → Fin n → Fin n → Bool)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) : ConcaveOn ℝ Set.univ (penalizedScore G ξ Λ) := by
  refine ⟨convex_univ, ?_⟩
  intro w _ z _ a b ha hb hab
  obtain ⟨X, hX, hXeq, _⟩ := penalizedScore_is_max G ξ Λ w
  obtain ⟨Y, hY, hYeq, _⟩ := penalizedScore_is_max G ξ Λ z
  obtain ⟨_, _, _, hbound⟩ := penalizedScore_is_max G ξ Λ (a • w + b • z)
  have hmix := elliptope_convex n hX hY ha hb hab
  have hpenalty :
      max 0 (residual ξ (a • X + b • Y) (a • w + b • z) - 1 / 2) ≤
        a * max 0 (residual ξ X w - 1 / 2) + b * max 0 (residual ξ Y z - 1 / 2) := by
    apply max_le
    · exact add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _))
    · calc
        _ ≤ a * (residual ξ X w - 1 / 2) + b * (residual ξ Y z - 1 / 2) := by
          linarith only [residual_combo_le ξ ha hb X Y w z, hab]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
  calc
    _ ≤ penalizedObjective G ξ Λ (a • X + b • Y) (a • w + b • z) := by
      rw [hXeq, hYeq]
      simp only [penalizedObjective, empiricalScore_combo, smul_eq_mul]
      nlinarith only [mul_le_mul_of_nonneg_left hpenalty hΛ]
    _ ≤ _ := hbound _ hmix

private theorem max_zero_sub_le_abs (s t : ℝ) : max 0 s - max 0 t ≤ |s - t| := by
  rcases le_total s t with h | h
  · exact (sub_nonpos.mpr (max_le_max (le_rfl : (0 : ℝ) ≤ 0) h)).trans (abs_nonneg _)
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    rcases le_total 0 s with hs | hs
    · rw [max_eq_right hs]
      exact sub_le_sub_left (le_max_right _ _) _
    · rw [max_eq_left hs, max_eq_left (h.trans hs), sub_self]
      exact sub_nonneg.mpr h

private theorem objective_lipschitz (G : Graph n) (ξ : Fin p → Fin n → Fin n → Bool)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (X : Matrix (Fin n) (Fin n) ℝ) (w z : SketchSpace p) :
    penalizedObjective G ξ Λ X w - penalizedObjective G ξ Λ X z ≤
      (Λ / Real.sqrt p) * ‖w - z‖ := by
  have hr : |residual ξ X w - residual ξ X z| ≤ ‖w - z‖ / Real.sqrt p := by
    unfold residual
    rw [← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have h := abs_norm_sub_norm_le (rawSketch ξ X - w) (rawSketch ξ X - z)
    rwa [show rawSketch ξ X - w - (rawSketch ξ X - z) = -(w - z) by abel, norm_neg] at h
  have hpen := max_zero_sub_le_abs (residual ξ X z - 1 / 2) (residual ξ X w - 1 / 2)
  rw [show residual ξ X z - 1 / 2 - (residual ξ X w - 1 / 2) =
      -(residual ξ X w - residual ξ X z) by ring, abs_neg] at hpen
  have h := mul_le_mul_of_nonneg_left (hpen.trans hr) hΛ
  unfold penalizedObjective
  calc
    _ = Λ * (max 0 (residual ξ X z - 1 / 2) - max 0 (residual ξ X w - 1 / 2)) := by ring
    _ ≤ Λ * (‖w - z‖ / Real.sqrt p) := h
    _ = _ := by ring

theorem penalizedScore_lipschitz (G : Graph n) (ξ : Fin p → Fin n → Fin n → Bool)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (w z : SketchSpace p) :
    |penalizedScore G ξ Λ w - penalizedScore G ξ Λ z| ≤ (Λ / Real.sqrt p) * ‖w - z‖ := by
  obtain ⟨X, hX, hXeq, hw⟩ := penalizedScore_is_max G ξ Λ w
  obtain ⟨Y, hY, hYeq, hz⟩ := penalizedScore_is_max G ξ Λ z
  have hlo := objective_lipschitz G ξ hΛ Y z w
  have hhi := objective_lipschitz G ξ hΛ X w z
  rw [norm_sub_rev z w, ← hYeq] at hlo
  rw [← hXeq] at hhi
  exact abs_le.mpr ⟨by linarith only [hlo, hw Y hY], by linarith only [hhi, hz X hX]⟩

/-- Every map and sketch point have the same edge sensitivity. -/
theorem penalizedScore_sensitivity (G H : Graph n) (h : EdgeAdjacent G H)
    (ξ : Fin p → Fin n → Fin n → Bool) (Λ : ℝ) (w : SketchSpace p) :
    |penalizedScore G ξ Λ w - penalizedScore H ξ Λ w| ≤ 2 := by
  obtain ⟨X, hX, hXeq, hG⟩ := penalizedScore_is_max G ξ Λ w
  obtain ⟨Y, hY, hYeq, hH⟩ := penalizedScore_is_max H ξ Λ w
  have h₁ := abs_le.mp (empiricalScore_sensitivity G H h hX)
  have h₂ := abs_le.mp (empiricalScore_sensitivity G H h hY)
  have hlo := hG Y hY
  have hhi := hH X hX
  rw [hXeq] at hlo
  rw [hYeq] at hhi
  rw [hXeq, hYeq]
  unfold penalizedObjective at hlo hhi ⊢
  exact abs_le.mpr ⟨by linarith only [h₂.1, hlo], by linarith only [h₁.2, hhi]⟩

theorem penalizedScore_le_opt (G : Graph n) (ξ : Fin p → Fin n → Fin n → Bool)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (w : SketchSpace p) :
    penalizedScore G ξ Λ w ≤ empiricalOpt G := by
  obtain ⟨X, hX, he, _⟩ := penalizedScore_is_max G ξ Λ w
  obtain ⟨_, _, _, hopt⟩ := empiricalOpt_is_max G
  rw [he, penalizedObjective]
  exact (sub_le_self _ (mul_nonneg hΛ (le_max_left _ _))).trans (hopt X hX)

/-- A maximizing witness at a near-optimal sketch has the two bounds needed
by the graph-independent decoder. -/
theorem penalized_witness (G : Graph n) (ξ : Fin p → Fin n → Fin n → Bool)
    {Λ : ℝ} (hΛ : 0 < Λ) (w : SketchSpace p) (u : ℝ)
    (hscore : empiricalOpt G - u ≤ penalizedScore G ξ Λ w)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ elliptope n)
    (he : penalizedScore G ξ Λ w = penalizedObjective G ξ Λ X w) :
    empiricalOpt G - u ≤ empiricalScore G X ∧ residual ξ X w ≤ 1 / 2 + u / Λ := by
  obtain ⟨_, _, _, hopt⟩ := empiricalOpt_is_max G
  rw [he, penalizedObjective] at hscore
  constructor
  · exact hscore.trans (sub_le_self _ (mul_nonneg hΛ.le (le_max_left _ _)))
  · have hmul : Λ * (residual ξ X w - 1 / 2) ≤ u := by
      have hp := mul_le_mul_of_nonneg_left (le_max_right 0 (residual ξ X w - 1 / 2)) hΛ.le
      linarith only [hscore, hopt X hX, hp]
    have h := (le_div_iff₀ hΛ).mpr (by simpa only [mul_comm] using hmul)
    linarith only [h]


theorem rawSketch_abs_le (ξ : Fin p → Fin n → Fin n → Bool)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X ∈ elliptope n) (l : Fin p) :
    |rawSketch ξ X l| ≤ (n : ℝ) ^ 2 := by
  change |∑ i, ∑ j, sign (ξ l i j) * X i j| ≤ _
  calc
    _ ≤ ∑ i, |∑ j, sign (ξ l i j) * X i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |sign (ξ l i j) * X i j| :=
      Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have hs : |sign (ξ l i j)| = 1 := by cases ξ l i j <;> norm_num [sign]
      rw [abs_mul, hs, one_mul]
      exact elliptope_abs_entry hX i j
    _ = _ := by simp [pow_two]

/-- A box of radius `n³` contains an unpenalized empirical optimizer. -/
theorem penalizedScore_reaches_opt (hn : 0 < n) (G : Graph n)
    (ξ : Fin p → Fin n → Fin n → Bool) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ w : SketchSpace p, (∀ l, |w l| ≤ (n : ℝ) ^ 3) ∧
      penalizedScore G ξ Λ w = empiricalOpt G := by
  obtain ⟨X, hX, hopt, _⟩ := empiricalOpt_is_max G
  let w := rawSketch ξ X
  refine ⟨w, ?_, ?_⟩
  · intro l
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hn)
    exact (rawSketch_abs_le ξ hX l).trans (pow_le_pow_right₀ hnR (by norm_num))
  · obtain ⟨_, _, _, hbound⟩ := penalizedScore_is_max G ξ Λ w
    apply le_antisymm (penalizedScore_le_opt G ξ hΛ w)
    have h := hbound X hX
    unfold penalizedObjective residual at h
    simp [w, sub_self] at h
    rw [hopt]
    exact h

/-- On the sketch box, the oscillation removes the common square root. -/
theorem penalizedScore_oscillation (hp : 0 < p) (G : Graph n)
    (ξ : Fin p → Fin n → Fin n → Bool) {Λ R : ℝ} (hΛ : 0 ≤ Λ) (hR : 0 ≤ R)
    (w z : SketchSpace p) (hw : ∀ i, |w i| ≤ R) (hz : ∀ i, |z i| ≤ R) :
    |penalizedScore G ξ Λ w - penalizedScore G ξ Λ z| ≤ 2 * Λ * R := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hs : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hpR
  have hterm (i : Fin p) : ((w - z) i) ^ 2 ≤ (2 * R) ^ 2 := by
    have hc : |(w - z) i| ≤ 2 * R := by
      change |w i - z i| ≤ 2 * R
      have hh : |w i - z i| ≤ |w i| + |z i| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (w i) (-z i)
      exact hh.trans (by linarith only [hw i, hz i])
    rw [← sq_abs ((w - z) i)]
    exact pow_le_pow_left₀ (abs_nonneg _) hc 2
  have hnorm : ‖w - z‖ ≤ 2 * R * Real.sqrt p := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt hpR.le]
    calc
      _ ≤ ∑ _i : Fin p, (2 * R) ^ 2 := Finset.sum_le_sum (fun i _ => hterm i)
      _ = _ := by simp [mul_comm]
  calc
    _ ≤ (Λ / Real.sqrt p) * ‖w - z‖ := penalizedScore_lipschitz G ξ hΛ w z
    _ ≤ (Λ / Real.sqrt p) * (2 * R * Real.sqrt p) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = _ := by field_simp

end PurePrivacy1694.SBMPartial
