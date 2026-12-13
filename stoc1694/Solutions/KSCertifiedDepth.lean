import Mathlib.Tactic
import Mathlib.Algebra.Order.Group.MinMax

/-!
# Certified rational KS depth (submitted paper 1694, Lemma A.25)

The executable rational definition is exactly equations (A.26)–(A.27), printed
p. 230. The deterministic assertions of Lemma A.25 (printed pp. 230–231) are
proved from the one-sided lower optimum certificates of Lemma A.24 and the
pointwise score sensitivity on common feasible sets. No sensitivity of the
numerical oracle is assumed. No SDP oracle implementation, running-time claim,
or SBM concentration theorem is supplied by this file.
-/

namespace PurePrivacy1694KSCertifiedDepth

/-- The exact rational guard `ζₙ = Δ/n`. -/
def guard (n : ℕ) (Δ : ℚ) : ℚ := Δ / n

/-- The requested tolerance of the two lower optimum computations. -/
def certificateTolerance (n : ℕ) (Δ h : ℚ) : ℚ := min (guard n Δ) (h / 4)

/-- Exact rational implementation of equation (A.27). -/
def numericalDepth (n : ℕ) (Δ h lowerV lowerW : ℚ) : ℚ :=
  (n : ℚ) * max (lowerV - lowerW - h - guard n Δ) 0 / (4 * Δ)

/-- The algorithm's exact rational test for membership in `C̃`. -/
def certifiedTest (n : ℕ) (Δ h lowerV lowerW : ℚ) : Bool :=
  decide (0 < numericalDepth n Δ h lowerV lowerW)

/-- The one-sided error guarantee returned by Lemma A.24. This is a mathematical
certificate for the returned rational value, not an implementation of the SDP oracle. -/
def CertifiedLower (value : ℝ) (lower tolerance : ℚ) : Prop :=
  value - (tolerance : ℝ) ≤ (lower : ℝ) ∧ (lower : ℝ) ≤ value

/-- Optimum sensitivity follows from pointwise sensitivity over one common
feasible set. The values are actual attained maxima of the specified scores. -/
theorem optimum_sensitivity_of_common_feasible {α : Type*}
    (S : Set α) (f g : α → ℝ) (V W c : ℝ)
    (hV : IsGreatest (f '' S) V) (hW : IsGreatest (g '' S) W)
    (hscore : ∀ x ∈ S, |f x - g x| ≤ c) : |V - W| ≤ c := by
  obtain ⟨x, hx, hfx⟩ := hV.1
  obtain ⟨y, hy, hgy⟩ := hW.1
  have hgx : g x ≤ W := hW.2 ⟨x, hx, rfl⟩
  have hfy : f y ≤ V := hV.2 ⟨y, hy, rfl⟩
  have hsx := (abs_le.mp (hscore x hx)).2
  have hsy := (abs_le.mp (hscore y hy)).1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Two one-sided errors in `[0,τ]` give gap error at most `τ`, not `2τ`. -/
theorem certified_gap_error (V W : ℝ) (lowerV lowerW τ : ℚ)
    (hV : CertifiedLower V lowerV τ) (hW : CertifiedLower W lowerW τ) :
    |((lowerV - lowerW : ℚ) : ℝ) - (V - W)| ≤ (τ : ℝ) := by
  rcases hV with ⟨hVlo, hVhi⟩
  rcases hW with ⟨hWlo, hWhi⟩
  push_cast
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem certified_gap_error_le_guard (n : ℕ) (Δ h lowerV lowerW : ℚ) (V W : ℝ)
    (hV : CertifiedLower V lowerV (certificateTolerance n Δ h))
    (hW : CertifiedLower W lowerW (certificateTolerance n Δ h)) :
    |((lowerV - lowerW : ℚ) : ℝ) - (V - W)| ≤ (guard n Δ : ℚ) := by
  apply (certified_gap_error V W lowerV lowerW _ hV hW).trans
  exact_mod_cast (min_le_left (guard n Δ) (h / 4))

/-- The positive part and normalization yield sensitivity one from the derived
`4Δ/n` bound on the numerical gap. -/
theorem numericalDepth_sensitive_of_gap (n : ℕ) (Δ h a b c d : ℚ)
    (hn : 0 < n) (hΔ : 0 < Δ)
    (hgap : |(a - b) - (c - d)| ≤ 4 * Δ / n) :
    |numericalDepth n Δ h a b - numericalDepth n Δ h c d| ≤ 1 := by
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hpp : |max (a - b - h - guard n Δ) 0 - max (c - d - h - guard n Δ) 0|
      ≤ 4 * Δ / n := by
    calc
      _ ≤ |(a - b - h - guard n Δ) - (c - d - h - guard n Δ)| :=
        abs_max_sub_max_le_abs _ _ _
      _ = |(a - b) - (c - d)| := by congr 1; ring
      _ ≤ _ := hgap
  calc
    _ = (n : ℚ) * |max (a - b - h - guard n Δ) 0 - max (c - d - h - guard n Δ) 0| / (4 * Δ) := by
      simp only [numericalDepth, ← sub_div, ← mul_sub, abs_div, abs_mul,
        abs_of_pos hnQ, abs_of_pos (show 0 < 4 * Δ by positivity)]
    _ ≤ (n : ℚ) * (4 * Δ / n) / (4 * Δ) := by gcongr
    _ = 1 := by field_simp

/-- The numerical gap sensitivity is derived from certificates and sensitivity
of the exact optima. The numerical lower-value algorithm need not be Lipschitz. -/
theorem certified_numerical_gap_sensitivity
    (n : ℕ) (Δ h a b c d : ℚ) (V W V' W' : ℝ)
    (ha : CertifiedLower V a (certificateTolerance n Δ h))
    (hb : CertifiedLower W b (certificateTolerance n Δ h))
    (hc : CertifiedLower V' c (certificateTolerance n Δ h))
    (hd : CertifiedLower W' d (certificateTolerance n Δ h))
    (hV : |V - V'| ≤ (guard n Δ : ℚ))
    (hW : |W - W'| ≤ (guard n Δ : ℚ)) :
    |(a - b) - (c - d)| ≤ 4 * Δ / n := by
  have hab := abs_le.mp (certified_gap_error_le_guard n Δ h a b V W ha hb)
  have hcd := abs_le.mp (certified_gap_error_le_guard n Δ h c d V' W' hc hd)
  have hv := abs_le.mp hV
  have hw := abs_le.mp hW
  have hr : |(((a - b) - (c - d) : ℚ) : ℝ)| ≤ 4 * (guard n Δ : ℚ) := by
    push_cast at hab hcd ⊢
    exact abs_le.mpr ⟨by linarith [hab.1, hcd.2, hv.1, hw.2],
      by linarith [hab.2, hcd.1, hv.2, hw.1]⟩
  have hq : |(a - b) - (c - d)| ≤ 4 * guard n Δ := by exact_mod_cast hr
  simpa [guard, mul_div_assoc] using hq

/-- The every-neighbor sensitivity conclusion of Lemma A.25. -/
theorem numericalDepth_sensitivity
    (n : ℕ) (Δ h a b c d : ℚ) (V W V' W' : ℝ)
    (hn : 0 < n) (hΔ : 0 < Δ)
    (ha : CertifiedLower V a (certificateTolerance n Δ h))
    (hb : CertifiedLower W b (certificateTolerance n Δ h))
    (hc : CertifiedLower V' c (certificateTolerance n Δ h))
    (hd : CertifiedLower W' d (certificateTolerance n Δ h))
    (hV : |V - V'| ≤ (guard n Δ : ℚ))
    (hW : |W - W'| ≤ (guard n Δ : ℚ)) :
    |numericalDepth n Δ h a b - numericalDepth n Δ h c d| ≤ 1 :=
  numericalDepth_sensitive_of_gap n Δ h a b c d hn hΔ
    (certified_numerical_gap_sensitivity n Δ h a b c d V W V' W' ha hb hc hd hV hW)

/-- The rational routine always returns a nonnegative depth for positive Δ. -/
theorem numericalDepth_nonnegative (n : ℕ) (Δ h a b : ℚ) (hΔ : 0 < Δ) :
    0 ≤ numericalDepth n Δ h a b := by
  unfold numericalDepth
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg n) (le_max_right _ _)) (by positivity)

/-- The comparison that implements the certified-class membership test is exact. -/
theorem certifiedTest_iff (n : ℕ) (Δ h a b : ℚ) :
    certifiedTest n Δ h a b = true ↔ 0 < numericalDepth n Δ h a b := by
  simp [certifiedTest]

/-- Exact rational positivity is equivalent to clearing the robust guard. -/
theorem numericalDepth_pos_iff (n : ℕ) (Δ h a b : ℚ)
    (hn : 0 < n) (hΔ : 0 < Δ) :
    0 < numericalDepth n Δ h a b ↔ h + guard n Δ < a - b := by
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  constructor
  · intro hd
    by_contra hnot
    have hmargin : a - b - h - guard n Δ ≤ 0 := by linarith [le_of_not_gt hnot]
    simp [numericalDepth, max_eq_right hmargin] at hd
  · intro hm
    have hmargin : 0 < a - b - h - guard n Δ := by linarith
    unfold numericalDepth
    rw [max_eq_left hmargin.le]
    positivity

/-- Outside the exact certified class, the rational depth is exactly zero. -/
theorem numericalDepth_vanishes (n : ℕ) (Δ h a b : ℚ) (V W : ℝ)
    (ha : CertifiedLower V a (certificateTolerance n Δ h))
    (hb : CertifiedLower W b (certificateTolerance n Δ h))
    (houtside : V - W ≤ (h : ℝ)) : numericalDepth n Δ h a b = 0 := by
  have herr := (abs_le.mp (certified_gap_error_le_guard n Δ h a b V W ha hb)).2
  have hmarginR : ((a - b - h - guard n Δ : ℚ) : ℝ) ≤ 0 := by
    push_cast at herr ⊢
    linarith
  have hmargin : a - b - h - guard n Δ ≤ 0 := by exact_mod_cast hmarginR
  simp [numericalDepth, max_eq_right hmargin]

/-- `C̃ ⊆ C`: passing the rational membership test certifies the exact score gap. -/
theorem numericalDepth_certifies (n : ℕ) (Δ h a b : ℚ) (V W : ℝ)
    (ha : CertifiedLower V a (certificateTolerance n Δ h))
    (hb : CertifiedLower W b (certificateTolerance n Δ h))
    (hd : 0 < numericalDepth n Δ h a b) : (h : ℝ) < V - W := by
  by_contra hnot
  have hz := numericalDepth_vanishes n Δ h a b V W ha hb (le_of_not_gt hnot)
  simp [hz] at hd

/-- The public size cutoff makes the numerical guard at most `h/4`. -/
theorem guard_le_quarter (n : ℕ) (Δ h : ℚ) (hn : 0 < n) (hh : 0 < h)
    (hcutoff : 4 * Δ / h ≤ (n : ℚ)) : guard n Δ ≤ h / 4 := by
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hc := (div_le_iff₀ hh).mp hcutoff
  unfold guard
  apply (div_le_iff₀ hnQ).mpr
  nlinarith

/-- Equation (A.28), with the exact constants of the submitted appendix. -/
theorem numericalDepth_deep_margin (n : ℕ) (Δ h a b : ℚ) (V W : ℝ)
    (hn : 0 < n) (hΔ : 0 < Δ) (hh : 0 < h)
    (hcutoff : 4 * Δ / h ≤ (n : ℚ))
    (ha : CertifiedLower V a (certificateTolerance n Δ h))
    (hb : CertifiedLower W b (certificateTolerance n Δ h))
    (hdeep : 2 * (h : ℝ) ≤ V - W) :
    h * n / (8 * Δ) ≤ numericalDepth n Δ h a b := by
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hguard := guard_le_quarter n Δ h hn hh hcutoff
  have hguardR : (guard n Δ : ℚ) ≤ (h : ℝ) / 4 := by exact_mod_cast hguard
  have herr := (abs_le.mp (certified_gap_error_le_guard n Δ h a b V W ha hb)).1
  have hmarginR : (h : ℝ) / 2 ≤ ((a - b - h - guard n Δ : ℚ) : ℝ) := by
    push_cast at herr ⊢
    linarith
  have hmargin : h / 2 ≤ a - b - h - guard n Δ := by exact_mod_cast hmarginR
  calc
    _ = (n : ℚ) * (h / 2) / (4 * Δ) := by ring
    _ ≤ (n : ℚ) * max (a - b - h - guard n Δ) 0 / (4 * Δ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (hmargin.trans (le_max_left _ _)) hnQ.le
    _ = _ := rfl

/-- In particular the deep-margin event guarantees a positive computed depth. -/
theorem numericalDepth_positive_of_deep_margin
    (n : ℕ) (Δ h a b : ℚ) (V W : ℝ)
    (hn : 0 < n) (hΔ : 0 < Δ) (hh : 0 < h)
    (hcutoff : 4 * Δ / h ≤ (n : ℚ))
    (ha : CertifiedLower V a (certificateTolerance n Δ h))
    (hb : CertifiedLower W b (certificateTolerance n Δ h))
    (hdeep : 2 * (h : ℝ) ≤ V - W) : 0 < numericalDepth n Δ h a b := by
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hl : (0 : ℚ) < h * n / (8 * Δ) := by positivity
  exact hl.trans_le (numericalDepth_deep_margin n Δ h a b V W hn hΔ hh hcutoff ha hb hdeep)

/-- Full sensitivity derivation beginning with scores on the two common SDP
feasible sets. There is no assumption about sensitivity of either rational output. -/
theorem numericalDepth_sensitivity_of_scores {α : Type*}
    (S T : Set α) (f g : α → ℝ) (n : ℕ) (Δ h a b c d : ℚ)
    (V W V' W' : ℝ) (hn : 0 < n) (hΔ : 0 < Δ)
    (hVmax : IsGreatest (f '' S) V) (hWmax : IsGreatest (f '' T) W)
    (hV'max : IsGreatest (g '' S) V') (hW'max : IsGreatest (g '' T) W')
    (hscoreS : ∀ x ∈ S, |f x - g x| ≤ (guard n Δ : ℚ))
    (hscoreT : ∀ x ∈ T, |f x - g x| ≤ (guard n Δ : ℚ))
    (ha : CertifiedLower V a (certificateTolerance n Δ h))
    (hb : CertifiedLower W b (certificateTolerance n Δ h))
    (hc : CertifiedLower V' c (certificateTolerance n Δ h))
    (hd : CertifiedLower W' d (certificateTolerance n Δ h)) :
    |numericalDepth n Δ h a b - numericalDepth n Δ h c d| ≤ 1 :=
  numericalDepth_sensitivity n Δ h a b c d V W V' W' hn hΔ ha hb hc hd
    (optimum_sensitivity_of_common_feasible S f g V V' _ hVmax hV'max hscoreS)
    (optimum_sensitivity_of_common_feasible T f g W W' _ hWmax hW'max hscoreT)

/-- Cast form used by the real-valued privacy-extension construction. -/
theorem numericalDepth_sensitivity_real
    (n : ℕ) (Δ h a b c d : ℚ) (V W V' W' : ℝ)
    (hn : 0 < n) (hΔ : 0 < Δ)
    (ha : CertifiedLower V a (certificateTolerance n Δ h))
    (hb : CertifiedLower W b (certificateTolerance n Δ h))
    (hc : CertifiedLower V' c (certificateTolerance n Δ h))
    (hd : CertifiedLower W' d (certificateTolerance n Δ h))
    (hV : |V - V'| ≤ (guard n Δ : ℚ))
    (hW : |W - W'| ≤ (guard n Δ : ℚ)) :
    |(numericalDepth n Δ h a b : ℝ) - (numericalDepth n Δ h c d : ℝ)| ≤ 1 := by
  exact_mod_cast numericalDepth_sensitivity n Δ h a b c d V W V' W' hn hΔ ha hb hc hd hV hW

end PurePrivacy1694KSCertifiedDepth
