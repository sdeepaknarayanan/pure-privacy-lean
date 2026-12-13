import SparseMean.Statement

/-!
# Coordinate tails of the Gaussian samples

These bounds give the event `‖X⋆ᵢ‖_∞ ≤ R̄` (for every sample `i`) used by the record map of
`def:sparse-record-map` (`numerical_implementation.tex`, lines 54–64), for every admissible
`R̄ ≥ R + 2√d + √(2 log(8n/β))`, outside a set of samples of probability at most `β/8`.

* `gaussianReal_abs_sub_tail`: for `X ~ N(m, 1)` and `t ≥ 0`, `P(|X - m| ≥ t) ≤ 2 e^{-t²/2}`
  (Chernoff with the moment generating function, on both sides).
* `sampleLaw_coord_tail`: a union bound over the `n d` coordinates of `n` samples from
  `N(μ⋆, I_d)` gives `P(∃ i j, |X i j - μ⋆ j| > √(2 log(16 n d/β))) ≤ β/8`.
* `sqrt_log_coord_le`: `√(2 log(16 n d/β)) ≤ 2√d + √(2 log(8n/β))`.
* `sampleLaw_coord_bound`: if `‖μ⋆‖₂ ≤ R`, then
  `P(∃ i j, |X i j| > R + 2√d + √(2 log(8n/β))) ≤ β/8`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace SparseMean.Bit

/-- Upper Chernoff tail of `N(m, 1)`: `P(X - m ≥ t) ≤ e^{-t²/2}` for `t ≥ 0`. -/
lemma gaussianReal_upper_tail (m t : ℝ) (ht : 0 ≤ t) :
    (gaussianReal m 1).real {x | m + t ≤ x} ≤ Real.exp (-(t ^ 2 / 2)) := by
  have h := measure_ge_le_exp_mul_mgf (μ := gaussianReal m 1) (X := id) (m + t) ht
    (integrable_exp_mul_gaussianReal (μ := m) (v := 1) t)
  rw [mgf_gaussianReal (HasLaw.id) t, ← Real.exp_add] at h
  refine le_of_le_of_eq h ?_
  congr 1
  push_cast
  ring

/-- Lower Chernoff tail of `N(m, 1)`: `P(X - m ≤ -t) ≤ e^{-t²/2}` for `t ≥ 0`. -/
lemma gaussianReal_lower_tail (m t : ℝ) (ht : 0 ≤ t) :
    (gaussianReal m 1).real {x | x ≤ m - t} ≤ Real.exp (-(t ^ 2 / 2)) := by
  have h := measure_le_le_exp_mul_mgf (μ := gaussianReal m 1) (X := id) (t := -t) (m - t)
    (neg_nonpos.mpr ht) (integrable_exp_mul_gaussianReal (μ := m) (v := 1) (-t))
  rw [mgf_gaussianReal (HasLaw.id) (-t), ← Real.exp_add] at h
  refine le_of_le_of_eq h ?_
  congr 1
  push_cast
  ring

/-- Two-sided tail of `N(m, 1)`: for `t ≥ 0`, `P(|X - m| ≥ t) ≤ 2 e^{-t²/2}`. -/
theorem gaussianReal_abs_sub_tail (m t : ℝ) (ht : 0 ≤ t) :
    gaussianReal m 1 {x | t ≤ |x - m|} ≤ ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / 2))) := by
  have hsub : {x : ℝ | t ≤ |x - m|} ⊆ {x | m + t ≤ x} ∪ {x | x ≤ m - t} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    rcases le_abs'.mp hx with h | h
    · right; simp only [Set.mem_ofPred_eq]; linarith
    · left; simp only [Set.mem_ofPred_eq]; linarith
  have hreal : (gaussianReal m 1).real {x | t ≤ |x - m|} ≤ 2 * Real.exp (-(t ^ 2 / 2)) := by
    calc (gaussianReal m 1).real {x | t ≤ |x - m|}
        ≤ (gaussianReal m 1).real ({x | m + t ≤ x} ∪ {x | x ≤ m - t}) :=
          measureReal_mono hsub
      _ ≤ (gaussianReal m 1).real {x | m + t ≤ x} + (gaussianReal m 1).real {x | x ≤ m - t} :=
          measureReal_union_le _ _
      _ ≤ Real.exp (-(t ^ 2 / 2)) + Real.exp (-(t ^ 2 / 2)) :=
          add_le_add (gaussianReal_upper_tail m t ht) (gaussianReal_lower_tail m t ht)
      _ = 2 * Real.exp (-(t ^ 2 / 2)) := by ring
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- The coordinate `(i, j)` of `n` samples from `N(μ⋆, I_d)` has law `N(μ⋆ j, 1)`. -/
lemma measurePreserving_sampleLaw_coord {n d : ℕ} (μs : Vec d) (i : Fin n) (j : Fin d) :
    MeasurePreserving (fun X : Fin n → Vec d => X i j) (sampleLaw μs n)
      (gaussianReal (μs j) 1) := by
  have h1 : MeasurePreserving (Function.eval i) (sampleLaw μs n)
      (multivariateGaussian μs (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    measurePreserving_eval (μ := fun _ : Fin n =>
      multivariateGaussian μs (1 : Matrix (Fin d) (Fin d) ℝ)) i
  have h2 := measurePreserving_eval_multivariateGaussian (μ := μs) (i := j)
    (Matrix.PosSemidef.one (R := ℝ) (n := Fin d))
  simp only [Matrix.one_apply_eq, Real.toNNReal_one] at h2
  exact h2.comp h1

/-- Union bound over the `n d` coordinates: outside a set of probability at most `β/8`, every
coordinate satisfies `|X i j - μ⋆ j| ≤ √(2 log(16 n d/β))`. The bad event uses the strict
inequality `√(2 log(16 n d/β)) < |X i j - μ⋆ j|`. -/
theorem sampleLaw_coord_tail (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β)
    (hβ1 : β ≤ 1) (μs : Vec d) :
    sampleLaw μs n {X | ∃ i j, Real.sqrt (2 * Real.log (16 * n * d / β)) < |X i j - μs j|} ≤
      ENNReal.ofReal (β / 8) := by
  set s := Real.sqrt (2 * Real.log (16 * n * d / β)) with hs
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hy : (1 : ℝ) ≤ 16 * n * d / β := by
    rw [le_div_iff₀ hβ]
    nlinarith
  have hlog : 0 ≤ Real.log (16 * n * d / β) := Real.log_nonneg hy
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 / 2 = Real.log (16 * n * d / β) := by
    rw [hs, Real.sq_sqrt (by linarith)]
    ring
  -- each coordinate has mass at most `β / (8 n d)`
  have hcoord : ∀ (i : Fin n) (j : Fin d),
      sampleLaw μs n {X : Fin n → Vec d | s < |X i j - μs j|} ≤
        ENNReal.ofReal (β / (8 * n * d)) := by
    intro i j
    have hmp := measurePreserving_sampleLaw_coord μs i j
    calc sampleLaw μs n {X : Fin n → Vec d | s < |X i j - μs j|}
        ≤ sampleLaw μs n ((fun X : Fin n → Vec d => X i j) ⁻¹' {x | s ≤ |x - μs j|}) := by
          apply measure_mono
          intro X hX
          simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hX ⊢
          exact hX.le
      _ = gaussianReal (μs j) 1 {x | s ≤ |x - μs j|} :=
          hmp.measure_preimage (measurableSet_le measurable_const
            (by fun_prop : Measurable fun x : ℝ => |x - μs j|)).nullMeasurableSet
      _ ≤ ENNReal.ofReal (2 * Real.exp (-(s ^ 2 / 2))) := gaussianReal_abs_sub_tail _ _ hs0
      _ = ENNReal.ofReal (β / (8 * n * d)) := by
          congr 1
          rw [hs2, Real.exp_neg, Real.exp_log (by linarith)]
          field_simp
          ring
  have hsub : {X : Fin n → Vec d | ∃ i j, s < |X i j - μs j|} ⊆
      ⋃ i : Fin n, ⋃ j : Fin d, {X : Fin n → Vec d | s < |X i j - μs j|} := by
    intro X hX
    obtain ⟨i, j, h⟩ := hX
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, h⟩⟩
  calc sampleLaw μs n {X | ∃ i j, s < |X i j - μs j|}
      ≤ sampleLaw μs n (⋃ i : Fin n, ⋃ j : Fin d, {X : Fin n → Vec d | s < |X i j - μs j|}) :=
        measure_mono hsub
    _ ≤ ∑ i : Fin n, sampleLaw μs n (⋃ j : Fin d, {X : Fin n → Vec d | s < |X i j - μs j|}) :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin d, sampleLaw μs n {X : Fin n → Vec d | s < |X i j - μs j|} :=
        Finset.sum_le_sum fun i _ => measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin d, ENNReal.ofReal (β / (8 * n * d)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcoord i j
    _ = ENNReal.ofReal (β / 8) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

/-- `√(2 log(16 n d/β)) ≤ 2√d + √(2 log(8n/β))` for `n, d ≥ 1` and `0 < β ≤ 1`: split
`log(16 n d/β) = log(8n/β) + log(2d)`, use `√(a + b) ≤ √a + √b` and `2 log(2d) ≤ 4d`. -/
theorem sqrt_log_coord_le (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β)
    (hβ1 : β ≤ 1) :
    Real.sqrt (2 * Real.log (16 * n * d / β)) ≤
      2 * Real.sqrt d + Real.sqrt (2 * Real.log (8 * n / β)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h8 : (1 : ℝ) ≤ 8 * n / β := by
    rw [le_div_iff₀ hβ]
    nlinarith
  have hsplit : Real.log (16 * n * d / β) = Real.log (8 * n / β) + Real.log (2 * d) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have ha : 0 ≤ 2 * Real.log (8 * n / β) := by
    have := Real.log_nonneg h8
    linarith
  have hb : 2 * Real.log (2 * d) ≤ 4 * d := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * d by positivity)
    linarith
  have hb0 : 0 ≤ 2 * Real.log (2 * d) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * d by linarith)
    linarith
  set a := 2 * Real.log (8 * n / β)
  have hsd : Real.sqrt d ^ 2 = d := Real.sq_sqrt (by linarith)
  have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have hsd0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hsa0 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
  rw [hsplit, Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith [mul_nonneg hsd0 hsa0]

/-- If `‖μ⋆‖₂ ≤ R`, then outside a set of probability at most `β/8` every coordinate of the `n`
samples satisfies `|X i j| ≤ R + 2√d + √(2 log(8n/β))`. The bad event uses the strict
inequality. -/
theorem sampleLaw_coord_bound (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β)
    (hβ1 : β ≤ 1) (μs : Vec d) (R : ℝ) (hR : ‖μs‖ ≤ R) :
    sampleLaw μs n
        {X | ∃ i j, R + 2 * Real.sqrt d + Real.sqrt (2 * Real.log (8 * n / β)) < |X i j|} ≤
      ENNReal.ofReal (β / 8) := by
  refine le_trans (measure_mono ?_) (sampleLaw_coord_tail n d hn hd hβ hβ1 μs)
  intro X hX
  obtain ⟨i, j, h⟩ := hX
  refine ⟨i, j, ?_⟩
  have hμ : |μs j| ≤ R := by
    have := PiLp.norm_apply_le μs j
    rw [Real.norm_eq_abs] at this
    linarith
  have hle := sqrt_log_coord_le n d hn hd hβ hβ1
  have htri : |X i j| ≤ |X i j - μs j| + |μs j| := by
    have := abs_add_le (X i j - μs j) (μs j)
    simpa using this
  linarith

end SparseMean.Bit
