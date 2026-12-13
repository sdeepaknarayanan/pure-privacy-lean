import Solutions.KSEquivariance
import Solutions.KSSBMSymmetry
import Solutions.KSSBMTools

set_option autoImplicit false

/-!
# Lemma 8.8, second part: the cross term has mean zero and concentrates

Source: STOC 2027 submission 1694, Lemma 8.8 and equation (8.16) (printed
pp.68-69).

For a balanced labelling `x` and `G ∼ SBM(d, γ, x)` the normalized cross term
`⟨x, W_G H_G h_G⟩ / n` has mean zero, because a permutation of the vertices
that exchanges the two communities preserves the law of `G` and negates the
cross term. By Lemma 8.7 the cross term changes by at most `Λ / n` under one
edge edit, with `Λ` independent of `n`. Lemma 8.4 then gives concentration
around zero.

* `integral_cross_term_eq_zero`: the mean is zero.
* `cross_term_small`: the cross term is at most `δ` in absolute value with
  probability at least `1 - ε` for all large `n`, uniformly over balanced
  labellings.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators
open PurePrivacy1694.KSMain

namespace PurePrivacy1694.KSCert

private theorem crossSign_not (b : Bool) : sign (!b) = -sign b := by
  cases b <;> simp [sign]

private theorem crossSign_abs (b : Bool) : |sign b| = 1 := by
  cases b <;> simp [sign]

/-- Lemma 8.7 for `F_G = W_G H_G U_G^k`, with constants independent of `n`. -/
private theorem certF_localBounds_exists (B ℓ k : ℕ) (t K₀ : ℝ) :
    ∃ CF LF : ℝ, ∀ n : ℕ, LocalBounds (fun G : Graph n => certF B ℓ k t K₀ G) CF LF :=
  ⟨_, _, fun _ =>
    ((walkMatrix_localBounds B ℓ (truncAdjMatrix_localBounds B)).mul
      (filteredBetheHessian_localBounds B t)).mul
      ((LocalBounds.one.add ((filteredBetheHessian_localBounds B t).smul (1 / K₀))).pow k)⟩

/-- One edge edit changes the normalized cross term by at most `(L + 1) / n`. -/
private theorem cross_term_sens {CF LF : ℝ} (B ℓ k : ℕ) (t K₀ : ℝ) {n : ℕ}
    (hF : LocalBounds (fun G : Graph n => certF B ℓ k t K₀ G) CF LF) (x : Label n)
    (G G' : Graph n) (h : EdgeAdjacent G G') :
    |(1 / (n : ℝ)) * ∑ i, sign (x i) * certVec B ℓ k t K₀ G i -
        (1 / (n : ℝ)) * ∑ i, sign (x i) * certVec B ℓ k t K₀ G' i| ≤ (LF + 1) / n := by
  have hn0 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have hsum : |∑ i, sign (x i) * certVec B ℓ k t K₀ G i -
      ∑ i, sign (x i) * certVec B ℓ k t K₀ G' i| ≤ LF := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |sign (x i) * certVec B ℓ k t K₀ G i - sign (x i) * certVec B ℓ k t K₀ G' i|
        = ∑ i, |rowSums (certF B ℓ k t K₀ G) i - rowSums (certF B ℓ k t K₀ G') i| := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_sub, abs_mul, crossSign_abs, one_mul, certVec_eq, certVec_eq]
      _ ≤ l1 (certF B ℓ k t K₀ G - certF B ℓ k t K₀ G') := sum_abs_rowSums_sub_le _ _
      _ ≤ LF := hF.sens G G' h
  rw [← mul_sub, abs_mul, abs_of_nonneg hn0]
  calc 1 / (n : ℝ) * |∑ i, sign (x i) * certVec B ℓ k t K₀ G i -
        ∑ i, sign (x i) * certVec B ℓ k t K₀ G' i|
      ≤ 1 / (n : ℝ) * (LF + 1) := mul_le_mul_of_nonneg_left (hsum.trans (by linarith)) hn0
    _ = (LF + 1) / n := one_div_mul_eq_div _ _

/-- (8.16), first part: under a balanced SBM the normalized cross term has mean zero. -/
theorem integral_cross_term_eq_zero (d γ : ℝ) (B ℓ k : ℕ) (t K₀ : ℝ) {n : ℕ} (x : Label n)
    (hx : PurePrivacy1694.KSMain.Balanced x) :
    ∫ G, (1 / (n : ℝ)) * ∑ i, sign (x i) * certVec B ℓ k t K₀ G i ∂sbmMeasure d γ x = 0 := by
  obtain ⟨π, hπ⟩ := exists_perm_compl_of_balanced hx
  -- the inverse permutation exchanges the two communities as well
  have hπ' : x ∘ π.symm = fun i => !x i := by
    funext j
    have h := congrFun hπ (π.symm j)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
    simp only [Function.comp_apply]
    rw [h, Bool.not_not]
  obtain ⟨φ, hφ⟩ : ∃ φ : Graph n → ℝ,
      φ = fun G => (1 / (n : ℝ)) * ∑ i, sign (x i) * certVec B ℓ k t K₀ G i := ⟨_, rfl⟩
  -- relabelling by `π` negates the cross term
  have hneg : ∀ G, φ (relabel π G) = -φ G := by
    intro G
    have hs : ∀ i, sign (x (π i)) = -sign (x i) := by
      intro i
      have h := congrFun hπ i
      simp only [Function.comp_apply] at h
      rw [h, crossSign_not]
    rw [hφ]
    simp only [cross_relabel, hs, neg_mul, Finset.sum_neg_distrib, mul_neg]
  -- relabelling by `π` preserves the law
  have hmap : ∫ G, φ (relabel π G) ∂sbmMeasure d γ x = ∫ G, φ G ∂sbmMeasure d γ x := by
    have h1 : ∫ G, φ G ∂((sbmMeasure d γ x).map (relabel π)) =
        ∫ G, φ (relabel π G) ∂sbmMeasure d γ x :=
      integral_map (measurable_of_finite _).aemeasurable
        (measurable_of_finite _).aestronglyMeasurable
    rw [← h1, sbmMeasure_map_relabel, hπ', sbmMeasure_compl]
  have hint : ∫ G, φ G ∂sbmMeasure d γ x = -∫ G, φ G ∂sbmMeasure d γ x := by
    conv_lhs => rw [← hmap]
    simp only [hneg]
    exact integral_neg _
  have h0 : ∫ G, φ G ∂sbmMeasure d γ x = 0 := by linarith
  rw [hφ] at h0
  exact h0

/-- A function on graphs with mean zero and edge sensitivity `Λ / n` is at most `t` in
absolute value except with probability `2 exp (-n t² / (2 (d Λ² + Λ t / 3)))`. -/
private theorem sbm_two_sided_of_mean_zero {n : ℕ} (hn : 0 < n) {d γ : ℝ} (hd : 0 < d)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (x : Label n) (hsize : d * (1 + γ) ≤ n) (f : Graph n → ℝ)
    {Λ t : ℝ} (hΛ : 0 < Λ) (ht : 0 < t)
    (hf : ∀ G G' : Graph n, EdgeAdjacent G G' → |f G - f G'| ≤ Λ / n)
    (hmean : ∫ G, f G ∂sbmMeasure d γ x = 0) :
    1 - 2 * Real.exp (-(n : ℝ) * t ^ 2 / (2 * (d * Λ ^ 2 + Λ * t / 3))) ≤
      (sbmMeasure d γ x).real {G | |f G| ≤ t} := by
  have hlow := sbm_lower_tail hn hd hγ x hsize f hΛ ht hf
  have hup := sbm_upper_tail hn hd hγ x hsize f hΛ ht hf
  rw [hmean] at hlow hup
  have hcompl : {G | |f G| ≤ t}ᶜ ⊆ {G | f G ≤ 0 - t} ∪ {G | 0 + t ≤ f G} := by
    intro G hG
    have hG' : ¬ |f G| ≤ t := hG
    rcases lt_abs.mp (not_le.mp hG') with h | h
    · exact Or.inr (show 0 + t ≤ f G by linarith)
    · exact Or.inl (show f G ≤ 0 - t by linarith)
  have hbad : (sbmMeasure d γ x).real {G | |f G| ≤ t}ᶜ ≤
      2 * Real.exp (-(n : ℝ) * t ^ 2 / (2 * (d * Λ ^ 2 + Λ * t / 3))) := by
    calc (sbmMeasure d γ x).real {G | |f G| ≤ t}ᶜ
        ≤ (sbmMeasure d γ x).real ({G | f G ≤ 0 - t} ∪ {G | 0 + t ≤ f G}) :=
          measureReal_mono hcompl
      _ ≤ (sbmMeasure d γ x).real {G | f G ≤ 0 - t} +
            (sbmMeasure d γ x).real {G | 0 + t ≤ f G} := measureReal_union_le _ _
      _ ≤ 2 * Real.exp (-(n : ℝ) * t ^ 2 / (2 * (d * Λ ^ 2 + Λ * t / 3))) := by linarith
  have hprob : (sbmMeasure d γ x).real {G | |f G| ≤ t}ᶜ =
      1 - (sbmMeasure d γ x).real {G | |f G| ≤ t} :=
    probReal_compl_eq_one_sub (Set.toFinite _).measurableSet
  linarith

/-- Lemma 8.8, second part: the normalized cross term is at most `δ` in absolute
value with probability at least `1 - ε`, for all large `n`, uniformly over
balanced labellings. -/
theorem cross_term_small {d γ : ℝ} (hd : 0 < d) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (B ℓ k : ℕ) (t K₀ : ℝ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x : Label n, PurePrivacy1694.KSMain.Balanced x →
      1 - ε ≤ (sbmMeasure d γ x).real
        {G | |(1 / (n : ℝ)) * ∑ i, sign (x i) * certVec B ℓ k t K₀ G i| ≤ δ} := by
  obtain ⟨CF, LF, hF⟩ := certF_localBounds_exists B ℓ k t K₀
  have hLF0 : 0 ≤ LF := (hF 0).L_nonneg
  have hΛ : 0 < LF + 1 := by linarith
  -- the rate of the exponential tail
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = δ ^ 2 / (2 * (d * (LF + 1) ^ 2 + (LF + 1) * δ / 3)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    positivity
  refine ⟨max (max 1 ⌈d * (1 + γ)⌉₊) ⌈Real.log (2 / ε) / c⌉₊, fun n hn x hx => ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : ⌈d * (1 + γ)⌉₊ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hn3 : ⌈Real.log (2 / ε) / c⌉₊ ≤ n := (le_max_right _ _).trans hn
  have hsize : d * (1 + γ) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn2)
  have hlog : Real.log (2 / ε) ≤ c * n := by
    have h1 : Real.log (2 / ε) / c ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn3)
    rw [div_le_iff₀ hc0] at h1
    linarith
  -- the tail is at most `ε / 2`
  have hexp : Real.exp (-(n : ℝ) * δ ^ 2 / (2 * (d * (LF + 1) ^ 2 + (LF + 1) * δ / 3))) ≤
      ε / 2 := by
    have e : -(n : ℝ) * δ ^ 2 / (2 * (d * (LF + 1) ^ 2 + (LF + 1) * δ / 3)) = -(c * n) := by
      rw [hc]
      ring
    rw [e]
    calc Real.exp (-(c * n)) ≤ Real.exp (-Real.log (2 / ε)) :=
          Real.exp_le_exp.mpr (neg_le_neg hlog)
      _ = ε / 2 := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hmain := sbm_two_sided_of_mean_zero (Nat.lt_of_lt_of_le Nat.zero_lt_one hn1) hd hγ x hsize
    (fun G => (1 / (n : ℝ)) * ∑ i, sign (x i) * certVec B ℓ k t K₀ G i) hΛ hδ
    (fun G G' h => cross_term_sens B ℓ k t K₀ (hF n) x G G' h)
    (integral_cross_term_eq_zero d γ B ℓ k t K₀ x hx)
  refine le_trans ?_ hmain
  linarith

end PurePrivacy1694.KSCert
