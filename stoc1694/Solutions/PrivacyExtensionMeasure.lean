import Mathlib

set_option autoImplicit false

/-!
Measure-theoretic helpers for Lemma 5.1 of the authoritative submitted paper
"Pure privacy for structured problems in polynomial time", paper 1694,
stoc27-paper1694-2.pdf, PDF pages 29--30 (printed pages 28--29).

These definitions use an arbitrary measurable output space. No discreteness,
topology, or density assumptions are imposed. Total variation follows the
paper's probability convention: the supremum of absolute event differences.
-/

open MeasureTheory Set
open scoped NNReal ENNReal

namespace PurePrivacy1694Measure

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def mixtureMeasure (U P : ProbabilityMeasure Ω) (w : ℝ) : Measure Ω :=
  (Real.toNNReal (1 - w)) • (U : Measure Ω) + (Real.toNNReal w) • (P : Measure Ω)

theorem mixtureMeasure_isProbability
    (U P : ProbabilityMeasure Ω) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    IsProbabilityMeasure (mixtureMeasure U P w) := by
  have hweights : Real.toNNReal (1 - w) + Real.toNNReal w = 1 := by
    rw [← Real.toNNReal_add (sub_nonneg.mpr hw1) hw0]
    simp
  constructor
  simp [mixtureMeasure, Measure.add_apply, Measure.smul_apply,
    ← ENNReal.coe_add, hweights]

noncomputable def mixture (U P : ProbabilityMeasure Ω) (w : ℝ)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : ProbabilityMeasure Ω :=
  ⟨mixtureMeasure U P w, mixtureMeasure_isProbability U P w hw0 hw1⟩

@[simp] theorem mixture_toMeasure
    (U P : ProbabilityMeasure Ω) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (mixture U P w hw0 hw1 : Measure Ω) = mixtureMeasure U P w := rfl

theorem mixture_real
    (U P : ProbabilityMeasure Ω) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (A : Set Ω) :
    (mixture U P w hw0 hw1 : Measure Ω).real A =
      (1 - w) * (U : Measure Ω).real A + w * (P : Measure Ω).real A := by
  rw [mixture_toMeasure, mixtureMeasure, measureReal_add_apply]
  simp only [measureReal_nnreal_smul_apply,
    Real.coe_toNNReal (1 - w) (sub_nonneg.mpr hw1), Real.coe_toNNReal w hw0]

/-- The supremum-over-events convention for total variation of probability laws. -/
noncomputable def totalVariation (μ ν : ProbabilityMeasure Ω) : ℝ :=
  sSup (Set.range fun A : {A : Set Ω // MeasurableSet A} =>
    |(μ : Measure Ω).real A.val - (ν : Measure Ω).real A.val|)

theorem totalVariation_le_of_event_bound
    (μ ν : ProbabilityMeasure Ω) (C : ℝ)
    (h : ∀ A : Set Ω, MeasurableSet A →
      |(μ : Measure Ω).real A - (ν : Measure Ω).real A| ≤ C) :
    totalVariation μ ν ≤ C := by
  unfold totalVariation
  apply csSup_le
  · exact ⟨0, ⟨⟨∅, MeasurableSet.empty⟩, by simp⟩⟩
  · rintro r ⟨A, rfl⟩
    exact h A.val A.prop

theorem probability_event_difference_le_one
    (μ ν : ProbabilityMeasure Ω) (A : Set Ω) :
    |(μ : Measure Ω).real A - (ν : Measure Ω).real A| ≤ 1 := by
  have hμ0 : 0 ≤ (μ : Measure Ω).real A := measureReal_nonneg
  have hν0 : 0 ≤ (ν : Measure Ω).real A := measureReal_nonneg
  have hμ1 : (μ : Measure Ω).real A ≤ 1 := measureReal_le_one
  have hν1 : (ν : Measure Ω).real A ≤ 1 := measureReal_le_one
  rw [abs_le]
  constructor <;> linarith

/-- The measure-theoretic part of the submitted proof of equation (5.2). -/
theorem mixture_totalVariation_le
    (U P : ProbabilityMeasure Ω) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    totalVariation (mixture U P w hw0 hw1) P ≤ 1 - w := by
  apply totalVariation_le_of_event_bound
  intro A _
  rw [mixture_real]
  have hid : (1 - w) * (U : Measure Ω).real A + w * (P : Measure Ω).real A -
      (P : Measure Ω).real A =
      (1 - w) * ((U : Measure Ω).real A - (P : Measure Ω).real A) := by ring
  rw [hid, abs_mul, abs_of_nonneg (sub_nonneg.mpr hw1)]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (probability_event_difference_le_one U P A)
      (sub_nonneg.mpr hw1)

end PurePrivacy1694Measure
