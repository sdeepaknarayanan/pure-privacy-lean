import Solutions.KSA35
import Solutions.PolyRationalEncoding

set_option autoImplicit false

/-! Extensions from encoded rational coordinates to the real types of the law
specification. The executable restriction is the supplied rational map. -/

namespace PurePrivacy1694.PolyEval

open MeasureTheory

/-- Use the rational evaluator exactly on rational inputs. -/
noncomputable def rationalExtension (f : ℚ → ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ q : ℚ, (q : ℝ) = x then f h.choose else g x

@[simp]
theorem rationalExtension_cast (f : ℚ → ℝ) (g : ℝ → ℝ) (q : ℚ) :
    rationalExtension f g (q : ℝ) = f q := by
  classical
  have h : ∃ r : ℚ, (r : ℝ) = (q : ℝ) := ⟨q, rfl⟩
  have hc : h.choose = q := by exact_mod_cast h.choose_spec
  simp only [rationalExtension, dif_pos h, hc]

/-- A countable modification of the ideal real evaluator preserves measurability. -/
theorem measurable_rationalExtension (f : ℚ → ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (rationalExtension f g) := by
  classical
  intro s hs
  let R : Set ℝ := Set.range (fun q : ℚ => (q : ℝ))
  let P := R ∩ rationalExtension f g ⁻¹' s
  have hR : R.Countable := Set.countable_range _
  have hP : MeasurableSet P := (hR.mono Set.inter_subset_left).measurableSet
  have hsplit : rationalExtension f g ⁻¹' s = P ∪ (Rᶜ ∩ g ⁻¹' s) := by
    ext x
    by_cases h : x ∈ R
    · simp [P, h]
    · have hx : ¬ ∃ q : ℚ, (q : ℝ) = x := h
      simp only [P, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, h, not_false_eq_true,
        false_and, true_and, false_or, Set.mem_preimage, rationalExtension, dif_neg hx]
  rw [hsplit]
  exact hP.union (hR.measurableSet.compl.inter (hg hs))

/-- Extend the acceptance approximation to the exact real arity in `FiniteSpec`.
The existing dyadic evaluator supplies the value away from rational inputs. -/
noncomputable def accExtension (k : ℕ) (f : ℚ → ℚ → ℝ) (L L' : ℝ) : ℝ :=
  rationalExtension (fun q => rationalExtension (f q) (KSA37.accEvalDyadic k (q : ℝ)) L')
    (fun L => KSA37.accEvalDyadic k L L') L

theorem accExtension_cast (k : ℕ) (f : ℚ → ℚ → ℝ) (L L' : ℚ) :
    accExtension k f L L' = f L L' := by
  simp [accExtension]

/-- This is the acceptance-evaluator hypothesis of `A37Finite.FiniteSpec`. -/
theorem accExtension_spec (k : ℕ) (f : ℚ → ℚ → ℝ)
    (hf : ∀ L L' : ℚ, |min 1 (Real.exp ((L' : ℝ) - (L : ℝ))) - f L L'| ≤
      2 * (1 / (2 : ℝ) ^ k)) :
    ∀ L L', |min 1 (Real.exp (L' - L)) - accExtension k f L L'| ≤ 2 * (1 / (2 : ℝ) ^ k) := by
  classical
  intro L L'
  by_cases hL : ∃ q : ℚ, (q : ℝ) = L
  · obtain ⟨q, rfl⟩ := hL
    by_cases hL' : ∃ q' : ℚ, (q' : ℝ) = L'
    · obtain ⟨q', rfl⟩ := hL'
      rw [accExtension_cast]
      exact hf q q'
    · rw [accExtension, rationalExtension_cast, rationalExtension, dif_neg hL']
      exact KSA37.accEvalDyadic_spec k q L'
  · simpa [accExtension, rationalExtension, dif_neg hL] using KSA37.accEvalDyadic_spec k L L'

/-- Extend a rational rounding coin coordinatewise, as required by the law. -/
noncomputable def roundingExtension {n : ℕ} (k : ℕ) (M : ℝ) (f : ℚ → ℝ)
    (y : Cited.E n) (i : Fin n) : ℝ :=
  rationalExtension f
    (fun t => KSA37.roundEvalDyadic n M k (WithLp.toLp 2 (fun _ : Fin n => t)) i)
    (y i)

theorem roundingExtension_cast {n : ℕ} (k : ℕ) (M : ℝ) (f : ℚ → ℝ)
    (y : Cited.E n) (i : Fin n) (x : ℚ) (hx : (x : ℝ) = y i) :
    roundingExtension k M f y i = f x := by
  simp [roundingExtension, ← hx]

/-- The total rounding extension preserves the kernel measurability hypothesis. -/
theorem measurable_roundingExtension {n : ℕ} (k : ℕ) (M : ℝ) (f : ℚ → ℝ) :
    Measurable (roundingExtension (n := n) k M f) := by
  refine measurable_pi_lambda _ fun i => ?_
  have hcoord : Measurable (fun y : Cited.E n => y i) :=
    (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)
  have hvec : Measurable (fun t : ℝ => WithLp.toLp 2 (fun _ : Fin n => t)) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_lambda _ fun _ => measurable_id)
  have hround := (measurable_pi_apply i).comp (KSA37.measurable_roundEvalDyadic M k)
  exact (measurable_rationalExtension f (hround.comp hvec)).comp hcoord

/-- This is the rounding-evaluator hypothesis of `A37Finite.FiniteSpec`. -/
theorem roundingExtension_spec {n : ℕ} (k : ℕ) (M : ℝ) (f : ℚ → ℝ)
    (hf : ∀ x : ℚ, |(1 + KS1694Rounding.clip (√(n : ℝ) * (x : ℝ) / M)) / 2 - f x| ≤
      1 / (2 : ℝ) ^ k) :
    ∀ (y : Cited.E n) (i : Fin n),
      |KSWalkSim.roundProb M y i - roundingExtension k M f y i| ≤ 1 / (2 : ℝ) ^ k := by
  classical
  intro y i
  by_cases h : ∃ q : ℚ, (q : ℝ) = y i
  · obtain ⟨q, hq⟩ := h
    rw [roundingExtension_cast k M f y i q hq]
    simpa [KSWalkSim.roundProb, hq] using hf q
  · rw [roundingExtension, rationalExtension, dif_neg h]
    simpa [KSWalkSim.roundProb] using
      KSA37.roundEvalDyadic_spec M k (WithLp.toLp 2 (fun _ : Fin n => y i)) i

end PurePrivacy1694.PolyEval
