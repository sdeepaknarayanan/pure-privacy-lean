module

public import Solutions.SBMFiniteSampler

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace PurePrivacy1694.SBMPartial.Grid

/-- Each coordinate is the index of one of the `M+1` mesh points. -/
abbrev Vertex (k M : ℕ) := Fin k → Fin (M + 1)

/-- The coordinates at either end of the mesh have half the reference weight. -/
def boundaryCount {k M : ℕ} (v : Vertex k M) : ℕ :=
  (Finset.univ.filter fun i => (v i).val = 0 ∨ (v i).val = M).card

theorem boundaryCount_le {k M : ℕ} (v : Vertex k M) : boundaryCount v ≤ k :=
  (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin k)

/-- Grid coordinates in the box of radius `R` in each coordinate. -/
noncomputable def point {k M : ℕ} (R : ℝ) (v : Vertex k M) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i => -R + (v i).val * (2 * R / (M : ℝ))

/-- Unnormalized atom, after cancelling the common cell volume. -/
noncomputable def weight {k M : ℕ} (lam : ℝ) (F : Vertex k M → ℝ) (v : Vertex k M) : ℝ :=
  Real.exp (lam * F v) / (2 : ℝ) ^ boundaryCount v

theorem weight_pos {k M : ℕ} (lam : ℝ) (F : Vertex k M → ℝ) (v : Vertex k M) :
    0 < weight lam F v := by
  unfold weight
  positivity

/-- Finite normalizing sum for the grid law. -/
noncomputable def normalizer {k M : ℕ} (lam : ℝ) (F : Vertex k M → ℝ) : ℝ :=
  ∑ v, weight lam F v

theorem normalizer_pos {k M : ℕ} (lam : ℝ) (F : Vertex k M → ℝ) :
    0 < normalizer lam F := by
  let v : Vertex k M := fun _ => 0
  exact (weight_pos lam F v).trans_le
    (Finset.single_le_sum (fun u _ => (weight_pos lam F u).le) (Finset.mem_univ v))

/-- The reference distribution of the grid sampler. -/
noncomputable def reference {k M : ℕ} (lam : ℝ) (F : Vertex k M → ℝ) : PMF (Vertex k M) :=
  PMF.ofFintype (fun v => ENNReal.ofReal (weight lam F v / normalizer lam F)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · rw [← Finset.sum_div, ← normalizer, div_self (normalizer_pos lam F).ne']
      norm_num
    · intro v _
      exact div_nonneg (weight_pos lam F v).le (normalizer_pos lam F).le)

@[simp] theorem reference_mass {k M : ℕ} (lam : ℝ) (F : Vertex k M → ℝ) (v : Vertex k M) :
    SBM1694FiniteWalk.mass (reference lam F) v = weight lam F v / normalizer lam F := by
  rw [SBM1694FiniteWalk.mass, reference, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (div_nonneg (weight_pos lam F v).le (normalizer_pos lam F).le)]

/-- Sensitivity of the score controls the unnormalized atom at a fixed vertex. -/
theorem weight_le_of_score_le {k M : ℕ} {lam Δ : ℝ} (hlam : 0 ≤ lam)
    (F H : Vertex k M → ℝ) (v : Vertex k M) (h : F v ≤ H v + Δ) :
    weight lam F v ≤ Real.exp (lam * Δ) * weight lam H v := by
  have hscore : lam * F v ≤ lam * H v + lam * Δ := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h hlam
  unfold weight
  rw [mul_div_assoc', ← Real.exp_add, add_comm (lam * Δ)]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hscore) (by positivity)

/-- The reference grid law obeys the pure exponential-mechanism comparison
when scores change by at most `Δ` pointwise. -/
theorem reference_mass_private {k M : ℕ} {lam Δ : ℝ} (hlam : 0 ≤ lam)
    (F H : Vertex k M → ℝ) (h : ∀ v, |F v - H v| ≤ Δ) (v : Vertex k M) :
    SBM1694FiniteWalk.mass (reference lam F) v ≤
      Real.exp (2 * lam * Δ) * SBM1694FiniteWalk.mass (reference lam H) v := by
  have hw : weight lam F v ≤ Real.exp (lam * Δ) * weight lam H v := by
    apply weight_le_of_score_le hlam
    have := (abs_le.mp (h v)).2
    linarith
  have hz : normalizer lam H ≤ Real.exp (lam * Δ) * normalizer lam F := by
    unfold normalizer
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro u _
    apply weight_le_of_score_le hlam
    have := (abs_le.mp (h u)).1
    linarith
  have hc := Real.exp_pos (lam * Δ)
  have hz' : normalizer lam H / Real.exp (lam * Δ) ≤ normalizer lam F :=
    (div_le_iff₀ hc).mpr (by simpa [mul_comm] using hz)
  rw [reference_mass, reference_mass]
  calc
    weight lam F v / normalizer lam F ≤
        (Real.exp (lam * Δ) * weight lam H v) / normalizer lam F :=
      div_le_div_of_nonneg_right hw (normalizer_pos lam F).le
    _ ≤ (Real.exp (lam * Δ) * weight lam H v) /
          (normalizer lam H / Real.exp (lam * Δ)) :=
      div_le_div_of_nonneg_left (mul_nonneg hc.le (weight_pos lam H v).le)
        (div_pos (normalizer_pos lam H) hc) hz'
    _ = Real.exp (2 * lam * Δ) * (weight lam H v / normalizer lam H) := by
      rw [show 2 * lam * Δ = lam * Δ + lam * Δ by ring, Real.exp_add]
      rw [div_div_eq_mul_div]
      ring

/-- Every reference atom has a public lower bound using the oscillation of the score. -/
theorem reference_atom_floor {k M : ℕ} {lam W : ℝ} (hlam : 0 ≤ lam)
    (F : Vertex k M → ℝ) (hW : ∀ u v, F u - F v ≤ W) (v : Vertex k M) :
    Real.exp (-lam * W) / ((2 : ℝ) ^ k * ((M : ℝ) + 1) ^ k) ≤
      SBM1694FiniteWalk.mass (reference lam F) v := by
  have htwo (u : Vertex k M) : (1 : ℝ) ≤ (2 : ℝ) ^ boundaryCount u :=
    one_le_pow₀ (by norm_num)
  have hwv : Real.exp (lam * F v) / (2 : ℝ) ^ k ≤ weight lam F v := by
    unfold weight
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (boundaryCount_le v))
  have hzu (u : Vertex k M) : weight lam F u ≤ Real.exp (lam * F v + lam * W) := by
    calc
      weight lam F u ≤ Real.exp (lam * F u) := by
        unfold weight
        exact div_le_self (Real.exp_pos _).le (htwo u)
      _ ≤ Real.exp (lam * F v + lam * W) := by
        apply Real.exp_le_exp.mpr
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ hlam
        linarith [hW u v]
  have hnorm : normalizer lam F ≤ ((M : ℝ) + 1) ^ k * Real.exp (lam * F v + lam * W) := by
    unfold normalizer
    calc
      (∑ u, weight lam F u) ≤ ∑ _ : Vertex k M, Real.exp (lam * F v + lam * W) :=
        Finset.sum_le_sum (fun u _ => hzu u)
      _ = _ := by simp [Nat.cast_pow, Nat.cast_add]
  rw [reference_mass]
  calc
    Real.exp (-lam * W) / ((2 : ℝ) ^ k * ((M : ℝ) + 1) ^ k) =
        (Real.exp (lam * F v) / (2 : ℝ) ^ k) /
          (((M : ℝ) + 1) ^ k * Real.exp (lam * F v + lam * W)) := by
      rw [neg_mul, Real.exp_neg, Real.exp_add]
      field_simp
    _ ≤ (Real.exp (lam * F v) / (2 : ℝ) ^ k) / normalizer lam F :=
      div_le_div_of_nonneg_left (by positivity) (normalizer_pos lam F) hnorm
    _ ≤ weight lam F v / normalizer lam F :=
      div_le_div_of_nonneg_right hwv (normalizer_pos lam F).le

end PurePrivacy1694.SBMPartial.Grid
