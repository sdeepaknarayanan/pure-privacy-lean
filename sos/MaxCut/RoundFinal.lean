module

public import MaxCut.RoundAttempt
public import MaxCut.Enclosure

@[expose] public section

/-!
# One executed rounding attempt against Lemma 9.13

`attempt_deficit_le`: for a table `T₀` valid in degree `6 + 2ℓ`, `ℓ = 2^t`, rational nonnegative
weights `b` with `W = ∑ bᵢ² > 0`, and the seed probabilities `bᵢ²/W`, the expected deficit
`OPT - c_G(x)` of one executed attempt is at most

`OPT - q_G(X(T₀)) + W/4 (√(r/ℓ) + τ) + (√(2m) + √W) √a / 4 + 2m 2^{-q} + ℓ (4 + n²) 2^{-q} m`.
-/

set_option autoImplicit false

open scoped ENNReal
open SBM1694FiniteWalk PurePrivacy1694.SBM

namespace MaxCut

open Classical

variable {n : ℕ}

/-- The rational seed probabilities `bᵢ² / ∑ bⱼ²`. -/
def seedQ (b : Fin n → ℚ) : Fin n → ℚ := fun i ↦ b i ^ 2 / ∑ j, b j ^ 2

theorem seedQ_cast (b : Fin n → ℚ) (i : Fin n) : (seedQ b i : ℝ) = seedProb (br b) i := by
  simp [seedQ, seedProb, weightSum, br]

theorem seedQ_nonneg (b : Fin n → ℚ) (i : Fin n) : 0 ≤ seedQ b i := by
  unfold seedQ; exact div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem sum_seedQ {b : Fin n → ℚ} (hW : 0 < ∑ j, b j ^ 2) : ∑ i, seedQ b i = 1 := by
  unfold seedQ; rw [← Finset.sum_div]; exact div_self hW.ne'

/-- The errors of one attempt. -/
noncomputable def attemptErr (G : SimpleGraph (Fin n)) (b : Fin n → ℚ) (q t : ℕ) (r τ : ℝ) : ℝ :=
  weightSum (br b) / 4 * (Real.sqrt (r / (2 ^ t : ℕ)) + τ) +
    (Real.sqrt (2 * numEdges G) + Real.sqrt (weightSum (br b))) *
      Real.sqrt (degreeError G (br b)) / 4 +
    2 * numEdges G * (2 ^ q : ℝ)⁻¹ + (2 ^ t : ℕ) * ((4 + n * n) * (2 ^ q : ℝ)⁻¹) * numEdges G

/-- **One executed attempt, in expectation.** -/
theorem attempt_deficit_le (hn : 0 < n) (q t : ℕ) (G : SimpleGraph (Fin n)) {b : Fin n → ℚ}
    (hb : ∀ i, 0 ≤ b i) (hW : 0 < ∑ j, b j ^ 2) (T₀ : Tab n)
    (hT₀ : Valid (ofTab T₀) (6 + 2 * 2 ^ t)) {τ r : ℝ} (hτ : 0 ≤ τ) (hr0 : 0 ≤ r)
    (hr : (thresholdRank τ G : ℝ) ≤ r) :
    ex (coins (attemptCoins n q t))
        (fun l ↦ ((opt G - cutSize G (roundAttempt hn q t (seedQ b) T₀ l) : ℕ) : ℝ≥0∞)) ≤
      ENNReal.ofReal (opt G - objective G (pmom (ofTab T₀)) + attemptErr G b q t r τ) := by
  set ℓ : ℕ := 2 ^ t
  have hℓ : 1 ≤ ℓ := Nat.one_le_two_pow
  set pw := seedQ b
  have hpw := seedQ_nonneg b
  have hpw1 := sum_seedQ hW
  have hpwR : (fun j ↦ (pw j : ℝ)) = seedProb (br b) := funext (seedQ_cast b)
  have hWR : 0 < weightSum (br b) := by
    have : ((∑ j, b j ^ 2 : ℚ) : ℝ) = weightSum (br b) := by simp [weightSum, br]
    rw [← this]; exact_mod_cast hW
  have hbR : ∀ i, 0 ≤ br b i := fun i ↦ by simp only [br]; exact_mod_cast hb i
  -- each depth
  have hdepth : ∀ h : ℕ, h < ℓ →
      expAfterT (fun j ↦ (pw j : ℝ)) h (defT G q) T₀ ≤
        (opt G : ℝ) + 2 * numEdges G * (2 ^ q : ℝ)⁻¹ -
          expAfter (seedProb (br b)) h (fun L ↦ ecut G (mean L)) (ofTab T₀) := by
    intro h hh
    have hle : ∀ T : Tab n, Valid (ofTab T) 2 → defT G q T ≤
        (opt G : ℝ) + 2 * numEdges G * (2 ^ q : ℝ)⁻¹ - ecut G (mean (ofTab T)) := by
      intro T hT
      have hge := ecut_muT_ge G q hT le_rfl
      have hv := fun i ↦ vtxProb_mem hT le_rfl i
      have hE := sum_cutLaw_mul_cutSize G q T hv
      have hle' : ecut G (muT q T) ≤ opt G := by
        rw [← hE]
        calc ∑ x, (cutLaw q T x).toReal * (cutSize G x : ℝ)
            ≤ ∑ x, (cutLaw q T x).toReal * (opt G : ℝ) :=
              Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
                (by exact_mod_cast cutSize_le_opt G x) ENNReal.toReal_nonneg
          _ = opt G := by
              rw [← Finset.sum_mul, show ∑ x, ((cutLaw q T) x).toReal = 1 from mass_sum _, one_mul]
      unfold defT
      refine (min_le_right _ _).trans (max_le ?_ ?_) <;> linarith
    have hmono := expAfterT_mono pw hpw hle h T₀ (hT₀.mono (by omega))
    refine hmono.trans (le_of_eq ?_)
    rw [expAfterT_const_sub pw hpw hpw1 _ _ h T₀ (hT₀.mono (by omega))]
    congr 1
    have := expAfterT_ofTab (fun j ↦ (pw j : ℝ)) h (fun L ↦ ecut G (mean L)) T₀
    rw [hpwR] at this ⊢
    exact this
  have hE0 : ∀ h : ℕ, h < ℓ → 0 ≤ expAfterT (fun j ↦ (pw j : ℝ)) h (defT G q) T₀ :=
    fun h hh ↦ expAfterT_nonneg pw hpw (defT_nonneg G q) h T₀ (hT₀.mono (by omega))
  set B : ℕ → ℝ := fun h ↦ (opt G : ℝ) + 2 * numEdges G * (2 ^ q : ℝ)⁻¹ -
    expAfter (seedProb (br b)) h (fun L ↦ ecut G (mean L)) (ofTab T₀)
  set c : ℝ := (ℓ : ℝ) * ((4 + n * n) * (2 ^ q : ℝ)⁻¹) * numEdges G
  have hc0 : 0 ≤ c := by positivity
  have hmain := ex_roundAttempt_deficit hn q t pw hpw hpw1 G T₀ (hT₀.mono (by omega))
  refine hmain.trans ?_
  have hinv : ((2 : ℝ≥0∞) ^ t)⁻¹ = ENNReal.ofReal ((ℓ : ℝ))⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity)]
    simp [ℓ]
  have hterm : ∀ h : Fin ℓ, ((2 : ℝ≥0∞) ^ t)⁻¹ *
      (ENNReal.ofReal (expAfterT (fun j ↦ (pw j : ℝ)) h (defT G q) T₀) +
        h * (ENNReal.ofReal ((4 + n * n) * (2 ^ q : ℝ)⁻¹) * ENNReal.ofReal (numEdges G))) ≤
      ENNReal.ofReal ((ℓ : ℝ)⁻¹ * (B h + c)) := by
    intro h
    have hB : expAfterT (fun j ↦ (pw j : ℝ)) h (defT G q) T₀ ≤ B h := hdepth h h.isLt
    have hB0 : 0 ≤ B h := (hE0 h h.isLt).trans hB
    have hh : (h : ℝ≥0∞) * (ENNReal.ofReal ((4 + n * n) * (2 ^ q : ℝ)⁻¹) *
        ENNReal.ofReal (numEdges G)) ≤ ENNReal.ofReal c := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [c]
      have : ((h : ℕ) : ℝ) ≤ ℓ := by exact_mod_cast h.isLt.le
      have : (0 : ℝ) ≤ (4 + n * n) * (2 ^ q : ℝ)⁻¹ * numEdges G := by positivity
      nlinarith
    rw [hinv, ENNReal.ofReal_mul (p := (ℓ : ℝ)⁻¹) (q := B h + c) (by positivity),
      ENNReal.ofReal_add hB0 hc0]
    gcongr
  refine (Finset.sum_le_sum fun h _ ↦ hterm h).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun h _ ↦ by
    have := (hE0 h h.isLt).trans (hdepth h h.isLt); positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- Lemma 9.13
  have hround := rounding_bound (G := G) (b := br b) (ℓ := ℓ) hℓ hT₀ hbR hWR hτ hr0 hr
  have hsum : ∑ h : Fin ℓ, (ℓ : ℝ)⁻¹ * (B h + c) =
      (opt G : ℝ) + 2 * numEdges G * (2 ^ q : ℝ)⁻¹ + c -
        (∑ h ∈ Finset.range ℓ, expAfter (seedProb (br b)) h (fun L ↦ ecut G (mean L)) (ofTab T₀)) /
          ℓ := by
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun h ↦ B h + c) ℓ]
    simp only [B, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    field_simp
    ring
  rw [hsum]
  unfold attemptErr
  have hℓeq : ((2 ^ t : ℕ) : ℝ) = ℓ := rfl
  rw [hℓeq]
  linarith [hround]

end MaxCut
