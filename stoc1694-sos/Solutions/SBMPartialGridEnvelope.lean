module

public import Solutions.SBMPartialGridSampler
public import Solutions.GridShim

@[expose] public section

set_option autoImplicit false

/-! Pointwise and event accuracy of the scheduled finite grid sampler. -/

open SBM1694FiniteWalk
open scoped BigOperators

namespace PurePrivacy1694.SBMPartial.Grid

noncomputable section

/-- The executed finite-tape grid law with the public sampler schedule. -/
abbrev finiteGridLaw {k M : ℕ} (lam W : ℚ)
    (lower : Vertex k M → Fin (2 * k) → ℚ) (start : Vertex k M) : PMF (Vertex k M) :=
  (tapeLaw (rowBits k M lam W) (steps k M lam W)).map
    (run (SBM.roundedNeighborStep (q := rowBits k M lam W) lower directionNext) start)

theorem logError_le_one_thousandth (lam : ℚ) : (logError lam : ℝ) ≤ 1 / 1000 := by
  have h : (logError lam : ℝ) ≤ ((1 / 1000 : ℚ) : ℝ) := by
    exact_mod_cast (min_le_right (lam / 4) (1 / 1000))
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h

/-- The two-sided pointwise envelope of Lemma A.16 for the actual dyadic sampler.
The row interval hypotheses are for the same executable rounding and schedule
as in `finiteGrid_private`. -/
theorem finiteGrid_exp_envelope {k M : ℕ} (hk : 0 < k) (hM : 0 < M)
    (lam W : ℚ) (hlam : 0 < lam) (F : Vertex k M → ℝ)
    (hosc : ∀ v w, F v - F w ≤ (W : ℝ))
    (hgap : Mixing.HasGap (walk hk (lam : ℝ) F) (reference (lam : ℝ) F)
      (1 / (64 * (k : ℝ) ^ 2 * (M : ℝ) ^ 2)))
    (lower : Vertex k M → Fin (2 * k) → ℚ) (start : Vertex k M)
    (hlo : ∀ v i, (lower v i : ℝ) ≤ directionProbability (lam : ℝ) F v i)
    (hwidth : ∀ v i,
      directionProbability (lam : ℝ) F v i - lower v i ≤ (rowWidth k M lam W : ℝ))
    (v : Vertex k M) :
    Real.exp (-(logError lam : ℝ)) * mass (reference (lam : ℝ) F) v ≤
      mass (finiteGridLaw lam W lower start) v ∧
    mass (finiteGridLaw lam W lower start) v ≤
      Real.exp (logError lam : ℝ) * mass (reference (lam : ℝ) F) v := by
  let B := atomExponent k M (lam * W)
  let p₀ : ℝ := 1 / (2 : ℝ) ^ B
  let a : ℝ := logError lam
  let δ : ℝ := walkError k M lam W
  let T := steps k M lam W
  let q := rowBits k M lam W
  let ζ : ℝ := rowWidth k M lam W
  let η : ℝ := (2 * k : ℕ) * (ζ + (2 ^ q : ℝ)⁻¹)
  let step := SBM.roundedNeighborStep (q := q) lower directionNext
  have haQ : 0 < logError lam := by
    unfold logError
    exact lt_min (by positivity) (by norm_num)
  have hδQ : 0 < walkError k M lam W := by unfold walkError; positivity
  have hT : 0 < T := by unfold T steps walkSteps; positivity
  have hζQ : 0 < rowWidth k M lam W := by
    unfold rowWidth
    have hTQ : (0 : ℚ) < (steps k M lam W : ℚ) := by
      exact_mod_cast (show 0 < steps k M lam W from hT)
    positivity
  have ha : 0 ≤ a := by
    change (0 : ℝ) ≤ (logError lam : ℝ)
    exact_mod_cast haQ.le
  have ha1 : a ≤ 1 := (logError_le_one_thousandth lam).trans (by norm_num)
  have hδ : δ ≤ a * p₀ / 16 := by
    unfold δ walkError p₀ a B
    push_cast
    exact le_rfl
  have hq : (2 ^ q : ℝ)⁻¹ ≤ ζ := by
    dsimp [q, rowBits, ζ]
    have h := dyadic_ceilLog₂_le (one_div_pos.mpr hζQ)
    simpa only [one_div, Rat.cast_inv, inv_inv] using h
  have hζ : 0 < ζ := by
    change (0 : ℝ) < (rowWidth k M lam W : ℝ)
    exact_mod_cast hζQ
  have hn : (T : ℝ) * η ≤ δ / 2 := by
    unfold η
    calc
      _ ≤ (T : ℝ) * ((2 * k : ℕ) * (ζ + ζ)) := by gcongr
      _ = _ := by
        have hTR : (0 : ℝ) < T := by exact_mod_cast hT
        have hkR : (0 : ℝ) < k := by exact_mod_cast hk
        unfold ζ rowWidth
        push_cast
        change (T : ℝ) * (2 * (k : ℝ) * (δ / (8 * (k : ℝ) * T) +
          δ / (8 * (k : ℝ) * T))) = δ / 2
        field_simp; ring
  have hJ : 1 / (2 : ℝ) ^ ceilLog₂ (1 / walkError k M lam W) ≤ δ := by
    have h := dyadic_ceilLog₂_le (x := 1 / walkError k M lam W) (one_div_pos.mpr hδQ)
    simpa only [δ, one_div, Rat.cast_inv, inv_inv] using h
  have hrow (s : Vertex k M) : totalVariation (kernel step s) (walk hk (lam : ℝ) F s) ≤ η := by
    simpa only [step, directionProbability_walk hk (lam : ℝ) F] using
      SBM.roundedNeighborStep_totalVariation_le (q := q) lower directionNext
        (directionProbability (lam : ℝ) F) ζ
        (directionProbability_nonneg _ F) hlo hwidth (directionProbability_sum_le hk _ F) s
  have hfloor : ∀ v, p₀ ≤ mass (reference (lam : ℝ) F) v :=
    grid_reference_floor lam W hlam.le F hosc
  have hmix : totalVariation (walkLaw (walk hk (lam : ℝ) F) T start) (reference (lam : ℝ) F) ≤ δ / 2 :=
    ideal_mixing_budget hk hM B _ (walk_reversible hk _ F) (walk_lazy hk _ F) hgap hfloor hJ start
  exact SBM.run_exp_envelope_of_error_budget step (walk hk (lam : ℝ) F) (reference (lam : ℝ) F)
    T start η (δ / 2) a p₀ hrow hmix (by positivity) hfloor ha ha1 (by linarith) v

/-- The pointwise upper envelope also bounds every event under the finite sampler. -/
theorem finiteGrid_event_le {k M : ℕ} (hk : 0 < k) (hM : 0 < M)
    (lam W : ℚ) (hlam : 0 < lam) (F : Vertex k M → ℝ)
    (hosc : ∀ v w, F v - F w ≤ (W : ℝ))
    (hgap : Mixing.HasGap (walk hk (lam : ℝ) F) (reference (lam : ℝ) F)
      (1 / (64 * (k : ℝ) ^ 2 * (M : ℝ) ^ 2)))
    (lower : Vertex k M → Fin (2 * k) → ℚ) (start : Vertex k M)
    (hlo : ∀ v i, (lower v i : ℝ) ≤ directionProbability (lam : ℝ) F v i)
    (hwidth : ∀ v i,
      directionProbability (lam : ℝ) F v i - lower v i ≤ (rowWidth k M lam W : ℝ))
    (E : Set (Vertex k M)) :
    KSMain.eventProb (finiteGridLaw lam W lower start) E ≤
      Real.exp (logError lam : ℝ) * KSMain.eventProb (reference (lam : ℝ) F) E := by
  classical
  rw [KSGlue.eventProb_eq_eventMass, KSGlue.eventProb_eq_eventMass]
  unfold SBM.eventMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  by_cases hv : v ∈ E
  · simp only [if_pos hv]
    change mass (finiteGridLaw lam W lower start) v ≤ Real.exp (logError lam : ℝ) *
      mass (reference (lam : ℝ) F) v
    exact (finiteGrid_exp_envelope hk hM lam W hlam F hosc hgap lower start hlo hwidth v).2
  · simp [hv]

end

end PurePrivacy1694.SBMPartial.Grid
