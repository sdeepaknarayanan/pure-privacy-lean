module

public import MaxCut.Tab
public import MaxCut.RoundingBound
public import CslibFrontier.Probability.PMF.Markov

@[expose] public section

/-!
# The rounding process on tables, and expectations

* `ex p f = ∑' x, p x * f x`: expectations of `ℝ≥0∞`-valued functions, with `ex_bind`, `ex_map`.
* `stepAvgT`, `expAfterT`: the conditioning process of `MaxCut.Rounding` on tables;
  `expAfterT_ofTab`: it is `expAfter` on the functionals of the tables.
-/

set_option autoImplicit false

open scoped ENNReal

namespace MaxCut

/-! ### Expectations -/

/-- The expectation of a nonnegative extended function. -/
noncomputable def ex {α : Type*} (p : PMF α) (f : α → ℝ≥0∞) : ℝ≥0∞ := ∑' x, p x * f x

theorem ex_bind {α β : Type*} (p : PMF α) (K : α → PMF β) (f : β → ℝ≥0∞) :
    ex (p.bind K) f = ex p fun x ↦ ex (K x) f := by
  simp only [ex, PMF.bind_apply]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x ↦ ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun y ↦ by ring

theorem ex_map {α β : Type*} (p : PMF α) (g : α → β) (f : β → ℝ≥0∞) :
    ex (p.map g) f = ex p (f ∘ g) := by
  rw [PMF.map, ex_bind]
  simp [ex, PMF.pure_apply, Function.comp]

theorem ex_pure {α : Type*} (a : α) (f : α → ℝ≥0∞) : ex (PMF.pure a) f = f a := by
  classical
  simp only [ex, PMF.pure_apply]
  rw [tsum_eq_single a (fun b hb ↦ by simp [hb])]
  simp

theorem ex_mono {α : Type*} (p : PMF α) {f g : α → ℝ≥0∞} (h : ∀ x, f x ≤ g x) :
    ex p f ≤ ex p g :=
  ENNReal.tsum_le_tsum fun x ↦ by gcongr; exact h x

theorem ex_mono_on {α : Type*} (p : PMF α) {f g : α → ℝ≥0∞} (h : ∀ x ∈ p.support, f x ≤ g x) :
    ex p f ≤ ex p g :=
  ENNReal.tsum_le_tsum fun x ↦ by
    by_cases hx : x ∈ p.support
    · gcongr; exact h x hx
    · rw [PMF.mem_support_iff, not_not] at hx; simp [hx]

theorem ex_add {α : Type*} (p : PMF α) (f g : α → ℝ≥0∞) :
    ex p (fun x ↦ f x + g x) = ex p f + ex p g := by
  simp only [ex, mul_add]
  exact ENNReal.tsum_add

theorem ex_const {α : Type*} (p : PMF α) (c : ℝ≥0∞) : ex p (fun _ ↦ c) = c := by
  simp [ex, ENNReal.tsum_mul_right, PMF.tsum_coe]

theorem ex_fintype {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ≥0∞) :
    ex p f = ∑ x, p x * f x := tsum_fintype _

/-- **Markov's inequality.** -/
theorem toOuterMeasure_le_ex_div {α : Type*} (p : PMF α) (f : α → ℝ≥0∞) {t : ℝ≥0∞}
    (ht : t ≠ 0) (ht' : t ≠ ∞) :
    p.toOuterMeasure {x | t ≤ f x} ≤ ex p f / t := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl ht) (Or.inl ht'), mul_comm]
  exact Cslib.Probability.PMF.mul_toOuterMeasure_le_tsum p f t

/-! ### The process on tables -/

variable {n : ℕ} (pw : Fin n → ℝ)

/-- One step in expectation, on tables. -/
noncomputable def stepAvgT (F : Tab n → ℝ) (T : Tab n) : ℝ :=
  ∑ j, pw j * (probTab T j true * F (condTab T j true) + probTab T j false * F (condTab T j false))

/-- `g` steps in expectation, on tables. -/
noncomputable def expAfterT (g : ℕ) (F : Tab n → ℝ) : Tab n → ℝ := (stepAvgT pw)^[g] F

theorem expAfterT_succ (g : ℕ) (F : Tab n → ℝ) (T : Tab n) :
    expAfterT pw (g + 1) F T = stepAvgT pw (expAfterT pw g F) T := by
  simp only [expAfterT, Function.iterate_succ_apply']

theorem expAfter_succ (g : ℕ) (F : Fnl n → ℝ) (L : Fnl n) :
    expAfter pw (g + 1) F L = stepAvg pw (expAfter pw g F) L := by
  simp only [expAfter, Function.iterate_succ_apply']

/-- **The process on tables is the process on their functionals.** -/
theorem expAfterT_ofTab (g : ℕ) (F : Fnl n → ℝ) (T : Tab n) :
    expAfterT pw g (F ∘ ofTab) T = expAfter pw g F (ofTab T) := by
  induction g generalizing T with
  | zero => rfl
  | succ g ih =>
    rw [expAfterT_succ, expAfter_succ, stepAvgT, stepAvg]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ih, ih, prob_ofTab, prob_ofTab, cond_ofTab, cond_ofTab]

end MaxCut
