import Solutions.SBMPartialScalarAtoms
import Solutions.SBMPartialScalarTape
import Solutions.KSGlue

set_option autoImplicit false

open MeasureTheory Set SBM1694FiniteWalk
open scoped BigOperators

namespace PurePrivacy1694.SBMPartial.Scalar

/-- Decode the residual atom as the last mesh index. -/
def meshIndex {m : ℕ} : Option (Fin m) → Fin (m + 1)
  | none => Fin.last m
  | some j => j.castSucc

private theorem optionIndex_meshIndex {m : ℕ} (o : Option (Fin m)) :
    SBM.optionIndex m (meshIndex o).val = o := by
  cases o with
  | none => simp [meshIndex, SBM.optionIndex]
  | some j => exact (SBM.optionIndex_eq_some m j.val j).2 rfl

private theorem meshIndex_optionIndex {m : ℕ} (j : Fin (m + 1)) :
    meshIndex (SBM.optionIndex m j.val) = j := by
  unfold SBM.optionIndex
  split
  · rfl
  · apply Fin.ext
    have := j.isLt
    change m = j.val
    omega

/-- The ideal rounded scalar law in the residual-atom format of the ticket sampler. -/
noncomputable def referenceOption (N J : ℕ) (ρ t : ℝ) (hρ : 0 < ρ) :
    PMF (Option (Fin (N * J))) :=
  ((roundedLaw N J ρ t hρ : Measure (Fin (N * J + 1))).toPMF).map
    (fun j => SBM.optionIndex (N * J) j.val)

theorem referenceOption_event (N J : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ)
    (E : Set (Option (Fin (N * J)))) :
    SBM.eventMass (mass (referenceOption N J ρ t hρ)) E =
      (roundedLaw N J ρ t hρ : Measure (Fin (N * J + 1))).real
        ((fun j => SBM.optionIndex (N * J) j.val) ⁻¹' E) := by
  change SBM.eventMass (SBM.Gated.atom (referenceOption N J ρ t hρ)) E = _
  rw [← KSGlue.eventProb_eq_eventMass]
  let μ := (roundedLaw N J ρ t hρ : Measure (Fin (N * J + 1)))
  let P := (fun j : Fin (N * J + 1) => SBM.optionIndex (N * J) j.val) ⁻¹' E
  change ((μ.toPMF.map (fun j => SBM.optionIndex (N * J) j.val)).toOuterMeasure E).toReal =
    (μ P).toReal
  rw [PMF.toOuterMeasure_map_apply]
  change (μ.toPMF.toOuterMeasure P).toReal = (μ P).toReal
  rw [← μ.toPMF.toMeasure_apply_eq_toOuterMeasure P, Measure.toPMF_toMeasure]

theorem referenceOption_mass (N J : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ)
    (o : Option (Fin (N * J))) :
    mass (referenceOption N J ρ t hρ) o =
      (roundedLaw N J ρ t hρ : Measure (Fin (N * J + 1))).real {meshIndex o} := by
  rw [← SBM.eventMass_singleton (mass (referenceOption N J ρ t hρ)) o, referenceOption_event]
  congr 1
  ext j
  constructor
  · intro hj
    have h : SBM.optionIndex (N * J) j.val = o := hj
    change j = meshIndex o
    exact (meshIndex_optionIndex j).symm.trans (congrArg meshIndex h)
  · intro hj
    have h : j = meshIndex o := hj
    change SBM.optionIndex (N * J) j.val = o
    rw [h]
    exact optionIndex_meshIndex o

theorem tapeScalar_private {D : Type*} {N J : ℕ} (hN : 0 < N) (hJ : 0 < J)
    {ρ : ℝ} (hρ : 0 < ρ) (hρJ : ρ ≤ J) (adj : D → D → Prop) (T : D → ℝ) (Δ : ℝ)
    (hrange : ∀ d, T d ∈ Icc 0 (N : ℝ))
    (hsens : ∀ d d', adj d d' → |T d - T d'| ≤ Δ)
    (q : ℕ) (lower : D → Fin (N * J) → ℚ)
    {a p₀ : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hfloor : p₀ ≤ (ρ / (2 * (J : ℝ))) * Real.exp (-ρ * ((N : ℝ) + 1)))
    (hlo : ∀ d j, (lower d j : ℝ) ≤ mass (referenceOption N J ρ (T d) hρ) (some j))
    (hwidth : ∀ d j, mass (referenceOption N J ρ (T d) hρ) (some j) -
      lower d j ≤ (2 ^ q : ℝ)⁻¹)
    (hq : (2 ^ q : ℝ)⁻¹ ≤ a * p₀ / (8 * (((N * J : ℕ) : ℝ) + 1))) :
    SBM.FinitePureDP adj (fun d => mass (tapeSampleLaw q (lower d))) (ρ * Δ + 2 * a) := by
  have env (d : D) (o : Option (Fin (N * J))) := tapeSampleLaw_exp_envelope q (lower d)
    (referenceOption N J ρ (T d) hρ) a p₀ ha ha1
    (fun j => by
      rw [referenceOption_mass]
      exact hfloor.trans (roundedAtom_floor hN hJ hρ hρJ (hrange d) (meshIndex j)))
    (hlo d) (hwidth d) hq o
  apply SBM.finite_pureDP_of_exp_envelope adj
    (fun d => mass (referenceOption N J ρ (T d) hρ)) _ (ρ * Δ) a
  · intro d d' hadj j
    rw [referenceOption_mass, referenceOption_mass]
    exact (roundedLaw_private_event N J hρ (T d) (T d') {meshIndex j}).trans
      (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hsens d d' hadj) hρ.le))
        measureReal_nonneg)
  · exact fun d o => (env d o).1
  · exact fun d o => (env d o).2


theorem tapeScalar_tail {N J : ℕ} (hN : 0 < N) (hJ : 0 < J) {ρ t : ℝ}
    (hρ : 0 < ρ) (hρJ : ρ / (J : ℝ) ≤ 1 / 4) (ht : t ∈ Icc 0 (N : ℝ))
    (n : ℕ) (hn : 2 ≤ n) (q : ℕ) (lower : Fin (N * J) → ℚ)
    {a p₀ : ℝ} (ha : 0 ≤ a) (haSmall : a ≤ 1 / 1000)
    (hfloor : p₀ ≤ (ρ / (2 * (J : ℝ))) * Real.exp (-ρ * ((N : ℝ) + 1)))
    (hlo : ∀ j, (lower j : ℝ) ≤ mass (referenceOption N J ρ t hρ) (some j))
    (hwidth : ∀ j, mass (referenceOption N J ρ t hρ) (some j) - lower j ≤ (2 ^ q : ℝ)⁻¹)
    (hq : (2 ^ q : ℝ)⁻¹ ≤ a * p₀ / (8 * (((N * J : ℕ) : ℝ) + 1))) :
    SBM.eventMass (mass (tapeSampleLaw q lower))
      {o : Option (Fin (N * J)) | (n : ℝ) / ρ < |((meshIndex o).val : ℝ) / J - t|} ≤
      2 * Real.exp (-(n : ℝ)) := by
  let E : Set (Option (Fin (N * J))) :=
    {o | (n : ℝ) / ρ < |((meshIndex o).val : ℝ) / J - t|}
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have hρLe : ρ ≤ J := by
    have h := (div_le_iff₀ hJR).mp hρJ
    linarith
  have hrad : 1 / (2 * (J : ℝ)) ≤ (n : ℝ) / ρ := by
    apply (le_div_iff₀ hρ).mpr
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h := (div_le_iff₀ hJR).mp hρJ
    calc
      _ ≤ (1 / (2 * (J : ℝ))) * ((1 / 4) * (J : ℝ)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = 1 / 8 := by field_simp <;> norm_num
      _ ≤ _ := by linarith
  have hE :
      ((fun j : Fin (N * J + 1) => SBM.optionIndex (N * J) j.val) ⁻¹' E) =
        {j | (n : ℝ) / ρ < |(j.val : ℝ) / J - t|} := by
    ext j
    simp only [E, mem_preimage, mem_ofPred_eq, meshIndex_optionIndex]
  have hexp : Real.exp a * Real.exp (-ρ * ((n : ℝ) / ρ - 1 / (2 * (J : ℝ)))) ≤
      2 * Real.exp (-(n : ℝ)) := by
    have he : a + ρ / (2 * (J : ℝ)) ≤ 1 / 2 := by
      calc
        _ = a + (ρ / (J : ℝ)) / 2 := by ring
        _ ≤ _ := by linarith only [haSmall, hρJ]
    have hb : Real.exp (1 / 2) ≤ 2 := by
      have h := Real.exp_bound_div_one_sub_of_interval
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
      norm_num at h
      exact h
    rw [← Real.exp_add, show a + -ρ * ((n : ℝ) / ρ - 1 / (2 * (J : ℝ))) =
        (a + ρ / (2 * (J : ℝ))) + -(n : ℝ) by field_simp <;> ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr he).trans hb) (Real.exp_pos _).le
  change SBM.eventMass (mass (tapeSampleLaw q lower)) E ≤ _
  calc
    _ ≤ Real.exp a * SBM.eventMass (mass (referenceOption N J ρ t hρ)) E := by
      classical
      unfold SBM.eventMass
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro o _
      by_cases h : o ∈ E
      · simp only [h, if_true]
        exact (tapeSampleLaw_exp_envelope q lower _ a p₀ ha (by linarith)
          (fun j => by
            rw [referenceOption_mass]
            exact hfloor.trans (roundedAtom_floor hN hJ hρ hρLe ht (meshIndex j)))
          hlo hwidth hq o).2
      · simp [h]
    _ ≤ Real.exp a * Real.exp (-ρ * ((n : ℝ) / ρ - 1 / (2 * (J : ℝ)))) := by
      rw [referenceOption_event, hE]
      exact mul_le_mul_of_nonneg_left (roundedLaw_tail hJ hρ ht hrad) (Real.exp_pos _).le
    _ ≤ _ := hexp

end PurePrivacy1694.SBMPartial.Scalar
