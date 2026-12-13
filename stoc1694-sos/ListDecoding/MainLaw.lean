module

public import ListDecoding.MainSampleGate

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ListDecoding

theorem retainedSampleCount_le (n T : ℕ) : T * (n / T) ≤ n := by
  have h := Nat.div_add_mod n T
  omega

/-- The encoded precise input is obtained by halving the retained rational records. -/
def rationalMainCall {n d : ℕ} (C : ℚ) (p : Parameters) (X : QData n d) : Input :=
  let T := rationalMainBlockCount C p n d
  let n' := T * (n / T)
  let p' : Parameters := {p with α := preprocessedAlpha p.α n'}
  mkInput p' T (halfQPrefix (retainedSampleCount_le n T) X)

/-- The main law uses the public rational gate before calling the precise program. -/
noncomputable def rationalMainLaw {n d : ℕ} (A : Program) (K : ℕ) (C : ℚ)
    (p : Parameters) (X : QData n d) : PMF Output :=
  if mainSampleGate K p n d = true then
    (lawOf A (rationalMainCall C p X)).map doubleOutput
  else
    PMF.pure [List.replicate d 0]

private theorem fallback_private {p : Parameters} {n d : ℕ} (hp : p.Valid n d 2) :
    PrivateLists (fun _ : QData n d ↦ PMF.pure [List.replicate d 0])
      d p.ε (324 / (p.α : ℝ)) := by
  have hε : (0 : ℝ) ≤ p.ε := by exact_mod_cast hp.2.2.2.2.2.2.1.le
  have hα : (0 : ℝ) < p.α := by exact_mod_cast hp.2.2.2.2.1
  have hαOne : (p.α : ℝ) ≤ 1 := by exact_mod_cast hp.2.2.2.2.2.1
  refine ⟨?_, ?_⟩
  · intro X X' _ S
    simp only [add_zero]
    have hfactor : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (p.ε : ℝ)) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr hε)
    calc
      _ = 1 * (PMF.pure [List.replicate d 0]).toOuterMeasure S := (one_mul _).symm
      _ ≤ _ := by gcongr
  · intro _ L hL
    obtain rfl : L = [List.replicate d 0] := (PMF.mem_support_pure_iff _ _).mp hL
    refine ⟨?_, by simp⟩
    norm_num only [List.length_singleton, Nat.cast_one]
    exact (le_div_iff₀ hα).mpr (by simpa using hαOne.trans (by norm_num : (1 : ℝ) ≤ 324))

/-- The precise algorithm contract implies the main law's privacy, list size, and utility.
The gate also supplies the precise program's public runtime precondition on every accepted call. -/
theorem exists_rationalMainLaw_spec (C_RIP c_RIP C : ℚ) (A : Program)
    (hCRIP : 0 ≤ C_RIP) (hcRIP : 0 < c_RIP) (hC : 0 ≤ C)
    (hPrecise : ∀ (p : Parameters) (n d T : ℕ), p.Valid n d 1 → BlockShape p n T →
      PrivateLists (fun X : QData n d ↦ lawOf A (mkInput p T X)) d p.ε (162 / (p.α : ℝ)) ∧
      ∀ (X : QData n d) (μ : Vec d), ‖μ‖ ≤ (p.R : ℝ) →
        PreciseSamples C_RIP c_RIP C p n d T →
        InputMoments p.model (inlierCount p.α n) p.t (fun i ↦ ofRat (X i)) μ →
        (lawOf A (mkInput p T X)).toOuterMeasure
          {L | ¬ Hits L μ (91 * errorFactor p.model p.t p.α)} ≤ ENNReal.ofReal p.β) :
    ∃ K : ℕ, (4 : ℝ) ≤ K ∧
      (∀ (p : Parameters) (n d : ℕ) (X : QData n d), p.Valid n d 2 →
        mainSampleGate K p n d = true →
        ∃ (p' : Parameters) (n' T : ℕ) (X' : QData n' d),
          p'.Valid n' d 1 ∧ BlockShape p' n' T ∧ PreciseSamples C_RIP c_RIP C p' n' d T ∧
            rationalMainCall C p X = mkInput p' T X') ∧
      (∀ (p : Parameters) (n d : ℕ), p.Valid n d 2 →
        PrivateLists (fun X : QData n d ↦ rationalMainLaw A K C p X) d p.ε (324 / (p.α : ℝ)) ∧
        ∀ (X : QData n d) (μ : Vec d), ‖μ‖ ≤ (p.R : ℝ) →
          mainThreshold (1600 * (K : ℝ)) p d ≤ n →
          InputMoments p.model (inlierCount p.α n) p.t (fun i ↦ ofRat (X i)) μ →
          (rationalMainLaw A K C p X).toOuterMeasure
            {L | ¬ Hits L μ (mainErrorConstant p.model * errorFactor p.model p.t p.α)} ≤
              ENNReal.ofReal p.β) := by
  obtain ⟨K, hK, hReduce⟩ := exists_rational_main_sample_reduction C_RIP c_RIP C hCRIP hcRIP hC
  refine ⟨K, hK, ?_, ?_⟩
  · intro p n d X hp hpass
    let T := rationalMainBlockCount C p n d
    let n' := T * (n / T)
    let p' : Parameters := {p with α := preprocessedAlpha p.α n'}
    let X' := halfQPrefix (retainedSampleCount_le n T) X
    obtain ⟨_, _, _, _, _, hValid, hShape, hSize⟩ := hReduce p n d hp (mainSampleGate_sound hp hpass)
    exact ⟨p', n', T, X', hValid, hShape, hSize, rfl⟩
  intro p n d hp
  let T := rationalMainBlockCount C p n d
  let n' := T * (n / T)
  let p' : Parameters := {p with α := preprocessedAlpha p.α n'}
  let P : QData n' d → PMF Output := fun X ↦ lawOf A (mkInput p' T X)
  have hn' : n' ≤ n := retainedSampleCount_le n T
  have hα : (0 : ℝ) < p.α := by exact_mod_cast hp.2.2.2.2.1
  have hε : (0 : ℝ) ≤ p.ε := by exact_mod_cast hp.2.2.2.2.2.2.1.le
  by_cases hGate : mainSampleGate K p n d = true
  · obtain ⟨_, hratio, hdrop, hmin, hαlo, hValid, hShape, hPreciseSize⟩ :=
      hReduce p n d hp (mainSampleGate_sound hp hGate)
    obtain ⟨hPriv, hUtil⟩ := hPrecise p' n' d T hValid hShape
    have hEq (X : QData n d) : rationalMainLaw A K C p X = preprocessedLaw hn' P X := by
      simp only [rationalMainLaw, ite_eq_left hGate]
      rfl
    simp only [hEq]
    refine ⟨preprocessedLaw_privateLists hn' hα hαlo hε hPriv, ?_⟩
    intro X μ hμ _ hMom
    have hM := inputMoments_halfQPrefix hn' hp.2.2.2.2.1 hp.2.2.1 hp.2.2.2.1
      hp.2.2.2.2.2.2.2.2.2.2.2 hmin hratio hdrop hMom
    have hResult := hUtil (halfQPrefix hn' X) ((1 / 2 : ℝ) • μ)
      (halfCenter_norm_le hμ) hPreciseSize hM
    exact preprocessedLaw_failure_le hn' hα hαlo hp.2.2.1 hResult
  · have hEq (X : QData n d) : rationalMainLaw A K C p X = PMF.pure [List.replicate d 0] := by
      simp only [rationalMainLaw, ite_eq_right hGate]
    refine ⟨?_, ?_⟩
    · simpa only [hEq] using fallback_private hp
    · intro X μ hμ hSize hMom
      exact False.elim (hGate (mainSampleGate_complete hp hSize))

end ListDecoding
