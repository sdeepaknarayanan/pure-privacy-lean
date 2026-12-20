import Solutions.CitedAnalysis

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PurePrivacy1694.Cited

variable {n : ℕ}

lemma mixing_bind_real (P : Kernel (E n) (E n)) [IsMarkovKernel P]
    (μ : Measure (E n)) {A : Set (E n)} (hA : MeasurableSet A) :
    (μ.bind P).real A = ∫ x, (P x).real A ∂μ := by
  rw [Measure.real, Measure.bind_apply hA P.aemeasurable,
    ← integral_toReal (P.measurable_coe hA).aemeasurable
      (ae_of_all _ fun x => measure_lt_top (P x) A)]
  rfl

lemma mixing_step_succ (P : Kernel (E n) (E n)) (σ : Measure (E n)) (m : ℕ) :
    stepLaw P σ (m+1) = (stepLaw P σ m).bind P := by
  exact Function.iterate_succ_apply' _ _ _

lemma mixing_step_probability (P : Kernel (E n) (E n)) [IsMarkovKernel P]
    (σ : Measure (E n)) [IsProbabilityMeasure σ] (m : ℕ) :
    IsProbabilityMeasure (stepLaw P σ m) := by
  induction m with
  | zero => exact ‹IsProbabilityMeasure σ›
  | succ m ih =>
    rw [mixing_step_succ]
    infer_instance


lemma mixing_unit_integrable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (hf0 x)] using hf1 x)

/-- At stationarity the two directions of a cut carry equal flow. -/
lemma mixing_flow_compl (P : Kernel (E n) (E n)) [IsMarkovKernel P]
    (π : Measure (E n)) [IsProbabilityMeasure π] (hstat : π.bind P = π)
    {A : Set (E n)} (hA : MeasurableSet A) : ergodicFlow P π Aᶜ = ergodicFlow P π A := by
  let p := fun x => (P x).real A
  have hp : Measurable p := (P.measurable_coe hA).ennreal_toReal
  have hp0 (x) : 0 ≤ p x := measureReal_nonneg
  have hp1 (x) : p x ≤ 1 := measureReal_le_one
  have hpπ : ∫ x, p x ∂π = π.real A := (mixing_bind_real P π hA).symm.trans (by rw [hstat])
  have hpc (x) : (P x).real Aᶜ = 1 - p x := probReal_compl_eq_one_sub hA
  have hflow : ergodicFlow P π A = π.real A - ∫ x in A, p x ∂π := by
    change (∫ x in A, (P x).real Aᶜ ∂π) = _
    simp_rw [hpc]
    rw [integral_sub (integrable_const 1) (mixing_unit_integrable π hp hp0 hp1).integrableOn]
    simp [smul_eq_mul]
  change (∫ x in Aᶜ, (P x).real Aᶜᶜ ∂π) = _
  simp only [compl_compl]
  rw [hflow]
  have hh := integral_add_compl hA (mixing_unit_integrable π hp hp0 hp1)
  rw [hpπ] at hh
  change (∫ x in Aᶜ, p x ∂π) = _
  linarith

/-- A measurable test taking values in the unit interval. -/
private structure UnitTest (α : Type*) [MeasurableSpace α] where
  f : α → ℝ
  meas : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  le_one : ∀ x, f x ≤ 1

private def UnitTest.blend {α : Type*} [MeasurableSpace α] (u v : UnitTest α)
    (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : UnitTest α where
  f := fun x => w * u.f x + (1-w) * v.f x
  meas := (measurable_const.mul u.meas).add (measurable_const.mul v.meas)
  nonneg x := add_nonneg (mul_nonneg hw0 (u.nonneg x)) (mul_nonneg (sub_nonneg.mpr hw1) (v.nonneg x))
  le_one x := by
    have h := mul_le_mul_of_nonneg_left (u.le_one x) hw0
    have h' := mul_le_mul_of_nonneg_left (v.le_one x) (sub_nonneg.mpr hw1)
    linarith

private lemma UnitTest.blend_integral {α : Type*} [MeasurableSpace α] (u v : UnitTest α)
    (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (μ : Measure α) [IsFiniteMeasure μ] :
    (∫ x, (u.blend v w hw0 hw1).f x ∂μ) = w * (∫ x, u.f x ∂μ) + (1-w) * ∫ x, v.f x ∂μ := by
  change (∫ x, w * u.f x + (1-w) * v.f x ∂μ) = _
  rw [integral_add ((mixing_unit_integrable μ u.meas u.nonneg u.le_one).const_mul _)
      ((mixing_unit_integrable μ v.meas v.nonneg v.le_one).const_mul _),
    integral_const_mul, integral_const_mul]

/-- Split the transition probability of an event into two unit tests whose stationary
masses are shifted by any amount up to twice its ergodic flow. -/
lemma mixing_cut_step (P : Kernel (E n) (E n)) [IsMarkovKernel P]
    (π σ : Measure (E n)) [IsProbabilityMeasure π] [IsProbabilityMeasure σ]
    (hstat : π.bind P = π) (hlazy : ∀ x, (1/2 : ℝ≥0∞) ≤ P x {x})
    (g : ℝ → ℝ) (htest : ∀ (f : E n → ℝ), Measurable f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
      |(∫ x, f x ∂σ) - ∫ x, f x ∂π| ≤ g (∫ x, f x ∂π))
    (A : Set (E n)) (hA : MeasurableSet A) (a : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ ergodicFlow P π A) :
    |(σ.bind P).real A - π.real A| ≤ (g (π.real A - 2*a) + g (π.real A + 2*a)) / 2 := by
  classical
  let p := fun x => (P x).real A
  have hp : Measurable p := (P.measurable_coe hA).ennreal_toReal
  have hp0 (x) : 0 ≤ p x := measureReal_nonneg
  have hp1 (x) : p x ≤ 1 := measureReal_le_one
  have hpπ : ∫ x, p x ∂π = π.real A := (mixing_bind_real P π hA).symm.trans (by rw [hstat])
  have hpc (x) : (P x).real Aᶜ = 1 - p x := probReal_compl_eq_one_sub hA
  have hold (x : E n) {S : Set (E n)} (hx : x ∈ S) : (1/2 : ℝ) ≤ (P x).real S := by
    have hh := (hlazy x).trans (measure_mono (singleton_subset_iff.mpr hx))
    have := ENNReal.toReal_mono (measure_ne_top (P x) S) hh
    norm_num [Measure.real] at this ⊢
    exact this
  have hpcπ : Integrable (fun x => (P x).real Aᶜ) π :=
    mixing_unit_integrable π (P.measurable_coe hA.compl).ennreal_toReal
      (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one)
  let lo := A.indicator (fun x => 1 - 2 * (P x).real Aᶜ)
  let hi := fun x => 2 * p x - lo x
  have hlo : Measurable lo :=
    (measurable_const.sub (measurable_const.mul (P.measurable_coe hA.compl).ennreal_toReal)).indicator hA
  have hhi : Measurable hi := (measurable_const.mul hp).sub hlo
  have hloIn (x) (hx : x ∈ A) : lo x = 2 * p x - 1 := by
    simp only [lo, indicator_of_mem hx, hpc]; ring
  have hloOut (x) (hx : x ∉ A) : lo x = 0 := indicator_of_notMem hx _
  have hhilo (x) : 0 ≤ lo x ∧ lo x ≤ 1 ∧ 0 ≤ hi x ∧ hi x ≤ 1 := by
    by_cases hx : x ∈ A
    · have hh := hold x hx
      change (1/2 : ℝ) ≤ p x at hh
      simp only [hi, hloIn x hx]
      exact ⟨by linarith, by linarith [hp1 x], by linarith, by linarith⟩
    · have hh := hold x (show x ∈ Aᶜ from hx)
      rw [hpc] at hh
      simp [hi, hloOut x hx, hp0 x]
      linarith [hp0 x]
  have hlo0 := fun x => (hhilo x).1
  have hlo1 := fun x => (hhilo x).2.1
  have hhi0 := fun x => (hhilo x).2.2.1
  have hhi1 := fun x => (hhilo x).2.2.2
  have hloπ : (∫ x, lo x ∂π) = π.real A - 2 * ergodicFlow P π A := by
    rw [show (∫ x, lo x ∂π) = ∫ x in A, 1 - 2 * (P x).real Aᶜ ∂π from integral_indicator hA,
      integral_sub (integrable_const 1) (hpcπ.const_mul 2).integrableOn,
      integral_const_mul, setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have hhiμ (μ : Measure (E n)) [IsFiniteMeasure μ] :
      (∫ x, hi x ∂μ) = 2 * (∫ x, p x ∂μ) - ∫ x, lo x ∂μ := by
    dsimp only [hi]
    rw [integral_sub ((mixing_unit_integrable μ hp hp0 hp1).const_mul _) (mixing_unit_integrable μ hlo hlo0 hlo1),
      integral_const_mul]
  have hhiπ : (∫ x, hi x ∂π) = π.real A + 2 * ergodicFlow P π A := by
    rw [hhiμ, hpπ, hloπ]
    ring

  let w := a / ergodicFlow P π A
  have hF : 0 ≤ ergodicFlow P π A := ha0.trans ha
  have hw0 : 0 ≤ w := div_nonneg ha0 hF
  have hw1 : w ≤ 1 := div_le_one_of_le₀ ha hF
  have hwF : w * ergodicFlow P π A = a := by
    by_cases hz : ergodicFlow P π A = 0
    · have ha' : a = 0 := le_antisymm (ha.trans_eq hz) ha0
      simp [w, hz, ha']
    · exact div_mul_cancel₀ _ hz
  let l : UnitTest (E n) := ⟨lo, hlo, hlo0, hlo1⟩
  let u : UnitTest (E n) := ⟨hi, hhi, hhi0, hhi1⟩
  let center : UnitTest (E n) := ⟨p, hp, hp0, hp1⟩
  let lower := l.blend center w hw0 hw1
  let upper := u.blend center w hw0 hw1
  have hlow (μ : Measure (E n)) [IsFiniteMeasure μ] :
      (∫ x, lower.f x ∂μ) = w * (∫ x, lo x ∂μ) + (1-w) * ∫ x, p x ∂μ :=
    l.blend_integral center w hw0 hw1 μ
  have hupp (μ : Measure (E n)) [IsFiniteMeasure μ] :
      (∫ x, upper.f x ∂μ) = w * (∫ x, hi x ∂μ) + (1-w) * ∫ x, p x ∂μ :=
    u.blend_integral center w hw0 hw1 μ
  have hlπ : (∫ x, lower.f x ∂π) = π.real A - 2*a := by
    rw [hlow, hloπ, hpπ]
    linarith
  have huπ : (∫ x, upper.f x ∂π) = π.real A + 2*a := by
    rw [hupp, hhiπ, hpπ]
    linarith
  have hsum : ((∫ x, lower.f x ∂σ) - (π.real A - 2*a)) +
      ((∫ x, upper.f x ∂σ) - (π.real A + 2*a)) = 2 * ((σ.bind P).real A - π.real A) := by
    rw [hlow, hupp, hhiμ, mixing_bind_real P σ hA]
    change _ = 2 * ((∫ x, p x ∂σ) - π.real A)
    ring
  have hl := htest _ lower.meas lower.nonneg lower.le_one
  have hu := htest _ upper.meas upper.nonneg upper.le_one
  rw [hlπ] at hl
  rw [huπ] at hu
  have habs := abs_add_le ((∫ x, lower.f x ∂σ) - (π.real A - 2*a))
    ((∫ x, upper.f x ∂σ) - (π.real A + 2*a))
  rw [hsum, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at habs
  linarith

end PurePrivacy1694.Cited
