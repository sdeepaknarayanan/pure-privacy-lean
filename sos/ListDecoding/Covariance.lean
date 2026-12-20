module

public import ListDecoding.Gaussian
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Algebra.Order.Chebyshev
public import SumOfSquares.Toolkit.Nonnegativity.Quadratic

/-!
# Empirical covariance from the certifiable second and fourth moments

The estimates use the Euclidean norm for the mean and the Frobenius norm for the
second moment matrix about the population mean. Recentering at the empirical mean
can only decrease the directional second moment.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal RealInnerProductSpace ProbabilityTheory

namespace ListDecoding

noncomputable section

private theorem directionMoment_le {d t s : ℕ} {ν : Measure (Vec d)} {μ : Vec d}
    (h : CertifiablyBoundedMoments ν μ t) (hs : 2 ≤ s) (hEven : Even s) (hst : s ≤ t)
    (v : Vec d) :
    (∫ x, ⟪v, x - μ⟫ ^ s ∂ν) ≤ (s : ℝ) ^ (s / 2) * ‖v‖ ^ s := by
  obtain ⟨hi, q, Z, hproof⟩ := h s hs hEven hst
  have hnonneg := (hproof.isSumSq_of_empty.map (MvPolynomial.eval (fun j ↦ v j))).nonneg
  rw [map_sub, map_mul, MvPolynomial.eval_C, eval_populationMoment μ v hi] at hnonneg
  apply sub_nonneg.mp at hnonneg
  have heval : MvPolynomial.eval (fun j ↦ v j) (normPower d s) = ‖v‖ ^ s := by
    obtain ⟨k, rfl⟩ := hEven
    rw [normPower]
    simp only [map_pow, map_sum, MvPolynomial.eval_X, ← EuclideanSpace.real_norm_sq_eq,
      ← pow_mul]
    congr 1
    omega
  simpa only [heval] using hnonneg

private theorem coordPower_integrable {d s : ℕ} {ν : Measure (Vec d)} {μ : Vec d}
    (h : Integrable (fun x ↦ ‖x - μ‖ ^ s) ν) (j : Fin d) :
    Integrable (fun x ↦ (x - μ) j ^ s) ν := by
  refine h.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ _) _

private theorem coordMoment_le {d t s : ℕ} {ν : Measure (Vec d)} {μ : Vec d}
    (h : CertifiablyBoundedMoments ν μ t) (hs : 2 ≤ s) (hEven : Even s) (hst : s ≤ t)
    (j : Fin d) :
    (∫ x, (x - μ) j ^ s ∂ν) ≤ (s : ℝ) ^ (s / 2) := by
  simpa [EuclideanSpace.inner_single_left] using
    directionMoment_le h hs hEven hst (EuclideanSpace.single j (1 : ℝ))

/-- The total centered second moment is bounded by twice the ambient dimension. -/
theorem populationSecondNormMoment_le {d t : ℕ} {ν : Measure (Vec d)} {μ : Vec d}
    (h : CertifiablyBoundedMoments ν μ t) (ht : 2 ≤ t) :
    (∫ x, ‖x - μ‖ ^ 2 ∂ν) ≤ 2 * d := by
  have hi := (h 2 (by decide) (by decide) ht).1
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum Finset.univ (fun j _ ↦ coordPower_integrable hi j)]
  calc
    _ ≤ ∑ _j : Fin d, (2 : ℝ) := sum_le_sum fun j _ ↦ by
      simpa using coordMoment_le h (by decide : 2 ≤ 2) (by decide) ht j
    _ = _ := by simp [mul_comm]

/-- The total centered fourth moment is at most sixteen times the square of the dimension. -/
theorem populationFourthNormMoment_le {d t : ℕ} {ν : Measure (Vec d)} {μ : Vec d}
    (h : CertifiablyBoundedMoments ν μ t) (ht : 4 ≤ t) :
    (∫ x, ‖x - μ‖ ^ 4 ∂ν) ≤ 16 * (d : ℝ) ^ 2 := by
  have hi := (h 4 (by decide) (by decide) ht).1
  have hsum : Integrable (fun x ↦ ∑ j : Fin d, (x - μ) j ^ 4) ν :=
    integrable_finsetSum Finset.univ fun j _ ↦ coordPower_integrable hi j
  have hpt (x : Vec d) : ‖x - μ‖ ^ 4 ≤ (d : ℝ) * ∑ j : Fin d, (x - μ) j ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ (d : ℝ) * ∑ j : Fin d, ((x - μ) j ^ 2) ^ 2 := by
        simpa only [card_univ, Fintype.card_fin] using
          (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
            (f := fun j ↦ (x - μ) j ^ 2))
      _ = _ := by
        congr 1
        apply sum_congr rfl
        intro j hj
        rw [← pow_mul]
  calc
    _ ≤ ∫ x, (d : ℝ) * ∑ j : Fin d, (x - μ) j ^ 4 ∂ν :=
      integral_mono hi (hsum.const_mul _) hpt
    _ = (d : ℝ) * ∑ j : Fin d, ∫ x, (x - μ) j ^ 4 ∂ν := by
      rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ coordPower_integrable hi j]
    _ ≤ (d : ℝ) * ∑ _j : Fin d, (16 : ℝ) := by
      gcongr with j hj
      have hj' := coordMoment_le h (by decide : 2 ≤ 4) (by decide) ht j
      exact hj'.trans_eq (by norm_num)
    _ = _ := by simp; ring

private theorem sampleAverage_sq_sub_mean {d m : ℕ} {ν : Measure (Vec d)}
    [IsProbabilityMeasure ν] (hm : 0 < m) {f : Vec d → ℝ} (hf : MemLp f 2 ν) :
    let g : Data m d → ℝ := fun X ↦ (∑ i, f (X i)) / m
    Integrable (fun X ↦ (g X - ∫ x, f x ∂ν) ^ 2) (sampleLaw ν m) ∧
      (∫ X, (g X - ∫ x, f x ∂ν) ^ 2 ∂sampleLaw ν m) ≤ (∫ x, f x ^ 2 ∂ν) / m := by
  intro g
  let samples : Measure (Data m d) := sampleLaw ν m
  have : IsProbabilityMeasure samples := by unfold samples sampleLaw; infer_instance
  have hLP (i : Fin m) : MemLp (fun X : Data m d ↦ f (X i)) 2 samples :=
    hf.comp_measurePreserving (measurePreserving_eval (fun _i : Fin m ↦ ν) i)
  let S : Data m d → ℝ := ∑ i : Fin m, fun X ↦ f (X i)
  have hS : MemLp S 2 samples := memLp_finsetSum' Finset.univ fun i _ ↦ hLP i
  have hg : MemLp g 2 samples := by
    simpa only [g, S, Finset.sum_apply, div_eq_inv_mul] using
      hS.const_mul ((m : ℝ)⁻¹)
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmean : (∫ X, g X ∂samples) = ∫ x, f x ∂ν := by
    have heq (X : Data m d) : g X = (m : ℝ)⁻¹ * ∑ i, f (X i) := by
      simp only [g, div_eq_inv_mul]
    simp_rw [heq]
    rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ ↦ (hLP i).integrable (by norm_num))]
    simp_rw [show ∀ i : Fin m, (∫ X : Data m d, f (X i) ∂samples) = ∫ x, f x ∂ν from
      fun _ ↦ integral_comp_eval hf.aestronglyMeasurable]
    simp [hm']
  refine ⟨(hg.sub (memLp_const _)).integrable_sq, ?_⟩
  rw [← hmean, ← variance_eq_integral hg.aemeasurable]
  have hvar : variance g samples = variance f ν / m := by
    have heq : g = fun X ↦ (m : ℝ)⁻¹ * S X := by
      funext X
      simp only [g, S, Finset.sum_apply, div_eq_inv_mul]
    rw [heq, variance_const_mul]
    have hs : variance S samples = ∑ _i : Fin m, variance f ν :=
      variance_sum_pi (fun _ ↦ hf)
    rw [hs]
    simp [div_eq_mul_inv]
    field_simp
  have hfvar : variance f ν ≤ ∫ x, f x ^ 2 ∂ν := by
    rw [variance_eq_sub hf]
    exact sub_le_self _ (sq_nonneg _)
  rw [hvar]
  exact div_le_div_of_nonneg_right hfvar (by positivity)

private theorem measure_gt_one_le_integral {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f ν) (hn : ∀ x, 0 ≤ f x) :
    ν {x | 1 < f x} ≤ ENNReal.ofReal (∫ x, f x ∂ν) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hn)]
  refine meas_le_lintegral₀ hf.aemeasurable.ennreal_ofReal ?_
  intro x hx
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (le_of_lt hx)

private theorem coord_centered_integral {d : ℕ} {ν : Measure (Vec d)} [IsProbabilityMeasure ν]
    {μ : Vec d} (hμ : IsMean ν μ) (j : Fin d) :
    (∫ x, (x - μ) j ∂ν) = 0 := by
  let L : Vec d →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single j (1 : ℝ))
  have hL (x : Vec d) : L x = x j := by simp [L, EuclideanSpace.inner_single_left]
  simp_rw [← hL]
  have hi : Integrable (fun x : Vec d ↦ x - μ) ν := hμ.1.sub (integrable_const μ)
  rw [L.integral_comp_comm hi, integral_sub hμ.1 (integrable_const μ), hμ.2]
  simp

private theorem meanOf_sub_coord {m d : ℕ} (hm : 0 < m) (X : Data m d) (μ : Vec d) (j : Fin d) :
    (meanOf X - μ) j = (∑ i, (X i - μ) j) / m := by
  have hzero : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  change (∑ i, X i j) / m - μ j = _
  simp only [PiLp.sub_apply, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private theorem meanDev_sq {d m t : ℕ} {ν : Measure (Vec d)} [IsProbabilityMeasure ν]
    {μ : Vec d} (hm : 0 < m) (hμ : IsMean ν μ) (h : CertifiablyBoundedMoments ν μ t)
    (ht : 2 ≤ t) :
    Integrable (fun X ↦ ‖meanOf X - μ‖ ^ 2) (sampleLaw ν m) ∧
      (∫ X, ‖meanOf X - μ‖ ^ 2 ∂sampleLaw ν m) ≤ 2 * (d : ℝ) / m := by
  have h2 := (h 2 (by decide) (by decide) ht).1
  have hj (j : Fin d) :
      Integrable (fun X ↦ (meanOf X - μ) j ^ 2) (sampleLaw ν m) ∧
      (∫ X, (meanOf X - μ) j ^ 2 ∂sampleLaw ν m) ≤ 2 / m := by
    let f : Vec d → ℝ := fun x ↦ (x - μ) j
    have hLP : MemLp f 2 ν :=
      (memLp_two_iff_integrable_sq (by dsimp [f]; fun_prop)).2 (coordPower_integrable h2 j)
    have hg := sampleAverage_sq_sub_mean (ν := ν) hm hLP
    simp only [f] at hg
    rw [coord_centered_integral hμ j] at hg
    simp only [sub_zero, ← meanOf_sub_coord hm] at hg
    refine ⟨hg.1, hg.2.trans (div_le_div_of_nonneg_right ?_ (by positivity))⟩
    simpa using coordMoment_le h (by decide : 2 ≤ 2) (by decide) ht j
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  refine ⟨integrable_finsetSum Finset.univ (fun j _ ↦ (hj j).1), ?_⟩
  rw [integral_finsetSum Finset.univ fun j _ ↦ (hj j).1]
  calc
    _ ≤ ∑ _j : Fin d, (2 : ℝ) / m := sum_le_sum fun j _ ↦ (hj j).2
    _ = _ := by simp; ring

private noncomputable def secondEntry {d : ℕ} (μ : Vec d)
    (a : Fin d × Fin d) (x : Vec d) : ℝ :=
  (x - μ) a.1 * (x - μ) a.2

private theorem secondEntry_sq_integrable {d : ℕ} {ν : Measure (Vec d)} {μ : Vec d}
    (h4 : Integrable (fun x ↦ ‖x - μ‖ ^ 4) ν) (a : Fin d × Fin d) :
    Integrable (fun x ↦ secondEntry μ a x ^ 2) ν := by
  refine h4.mono' (by unfold secondEntry; fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [secondEntry, norm_pow, norm_mul]
  calc
    _ ≤ (‖x - μ‖ * ‖x - μ‖) ^ 2 := by
      gcongr <;> exact PiLp.norm_apply_le _ _
    _ = _ := by ring

private theorem secondEntry_sq_le {d t : ℕ} {ν : Measure (Vec d)} {μ : Vec d}
    (h : CertifiablyBoundedMoments ν μ t) (ht : 4 ≤ t) (a : Fin d × Fin d) :
    (∫ x, secondEntry μ a x ^ 2 ∂ν) ≤ 16 := by
  have h4 := (h 4 (by decide) (by decide) ht).1
  have ha := coordPower_integrable h4 a.1
  have hb := coordPower_integrable h4 a.2
  calc
    _ ≤ (∫ x, ((x - μ) a.1 ^ 4 + (x - μ) a.2 ^ 4) / 2 ∂ν) := by
      apply integral_mono (secondEntry_sq_integrable h4 a) ((ha.add hb).div_const _)
      intro x
      change ((x - μ) a.1 * (x - μ) a.2) ^ 2 ≤
        ((x - μ) a.1 ^ 4 + (x - μ) a.2 ^ 4) / 2
      nlinarith [sq_nonneg ((x - μ) a.1 ^ 2 - (x - μ) a.2 ^ 2)]
    _ = ((∫ x, (x - μ) a.1 ^ 4 ∂ν) + ∫ x, (x - μ) a.2 ^ 4 ∂ν) / 2 := by
      rw [integral_div, integral_add ha hb]
    _ ≤ _ := by
      have h1 := coordMoment_le h (by decide : 2 ≤ 4) (by decide) ht a.1
      have h2 := coordMoment_le h (by decide : 2 ≤ 4) (by decide) ht a.2
      have hnum : ((4 : ℕ) : ℝ) ^ (4 / 2 : ℕ) = 16 := by norm_num
      rw [hnum] at h1 h2
      linarith

private noncomputable def secondError {m d : ℕ} (ν : Measure (Vec d)) (μ : Vec d)
    (X : Data m d) (a : Fin d × Fin d) : ℝ :=
  (∑ i, secondEntry μ a (X i)) / m - ∫ x, secondEntry μ a x ∂ν

private noncomputable def secondErrorSq {m d : ℕ} (ν : Measure (Vec d)) (μ : Vec d)
    (X : Data m d) : ℝ :=
  ∑ a : Fin d × Fin d, secondError ν μ X a ^ 2

private theorem secondDev_sq {d m t : ℕ} {ν : Measure (Vec d)} [IsProbabilityMeasure ν]
    {μ : Vec d} (hm : 0 < m) (h : CertifiablyBoundedMoments ν μ t) (ht : 4 ≤ t) :
    Integrable (secondErrorSq ν μ) (sampleLaw ν m) ∧
      (∫ X : Data m d, secondErrorSq ν μ X ∂sampleLaw ν m) ≤ 16 * (d : ℝ) ^ 2 / m := by
  have h4 := (h 4 (by decide) (by decide) ht).1
  have ha (a : Fin d × Fin d) :
      Integrable (fun X ↦ secondError ν μ X a ^ 2) (sampleLaw ν m) ∧
        (∫ X : Data m d, secondError ν μ X a ^ 2 ∂sampleLaw ν m) ≤ 16 / m := by
    have hLp : MemLp (secondEntry μ a) 2 ν :=
      (memLp_two_iff_integrable_sq (by unfold secondEntry; fun_prop)).2
        (secondEntry_sq_integrable h4 a)
    have hvar := sampleAverage_sq_sub_mean hm hLp
    exact ⟨hvar.1, hvar.2.trans
      (div_le_div_of_nonneg_right (secondEntry_sq_le h ht a) (by positivity))⟩
  refine ⟨integrable_finsetSum Finset.univ (fun a _ ↦ (ha a).1), ?_⟩
  change (∫ X : Data m d, (∑ a : Fin d × Fin d, secondError ν μ X a ^ 2) ∂
    sampleLaw ν m) ≤ 16 * (d : ℝ) ^ 2 / m
  rw [integral_finsetSum Finset.univ fun a _ ↦ (ha a).1]
  calc
    _ ≤ ∑ _a : Fin d × Fin d, (16 : ℝ) / m := sum_le_sum fun a _ ↦ (ha a).2
    _ = _ := by simp; ring

private theorem secondEntry_direction {d : ℕ} (μ x v : Vec d) :
    (∑ a : Fin d × Fin d, secondEntry μ a x * (v a.1 * v a.2)) = ⟪v, x - μ⟫ ^ 2 := by
  simp only [Fintype.sum_prod_type, secondEntry, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  rw [pow_two, sum_mul_sum]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro k hk
  ring

private theorem secondError_direction {d m t : ℕ} {ν : Measure (Vec d)}
    [IsProbabilityMeasure ν] {μ : Vec d} (h : CertifiablyBoundedMoments ν μ t) (ht : 4 ≤ t)
    (X : Data m d) (v : Vec d) :
    (∑ a : Fin d × Fin d, secondError ν μ X a * (v a.1 * v a.2)) =
      (∑ i, ⟪v, X i - μ⟫ ^ 2) / m - ∫ x, ⟪v, x - μ⟫ ^ 2 ∂ν := by
  have h4 := (h 4 (by decide) (by decide) ht).1
  have hentry (a : Fin d × Fin d) : Integrable (secondEntry μ a) ν := by
    have hLp : MemLp (secondEntry μ a) 2 ν :=
      (memLp_two_iff_integrable_sq (by unfold secondEntry; fun_prop)).2
        (secondEntry_sq_integrable h4 a)
    exact hLp.integrable (by norm_num)
  simp only [secondError, sub_mul, sum_sub_distrib]
  congr 1
  · simp only [div_mul_eq_mul_div, sum_mul, ← sum_div]
    rw [sum_comm]
    simp_rw [secondEntry_direction]
  · simp_rw [← integral_mul_const]
    rw [← integral_finsetSum Finset.univ
      (fun a _ ↦ (hentry a).mul_const (v a.1 * v a.2))]
    simp_rw [secondEntry_direction]

private theorem secondError_direction_le {d m : ℕ} {ν : Measure (Vec d)} {μ : Vec d}
    {X : Data m d} (hdev : secondErrorSq ν μ X ≤ 1) (v : Vec d) :
    (∑ a : Fin d × Fin d, secondError ν μ X a * (v a.1 * v a.2)) ≤ ‖v‖ ^ 2 := by
  let f : Fin d × Fin d → ℝ := secondError ν μ X
  let g : Fin d × Fin d → ℝ := fun a ↦ v a.1 * v a.2
  change (∑ a, f a * g a) ≤ ‖v‖ ^ 2
  have hgnorm : (∑ a, g a ^ 2) = (‖v‖ ^ 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, pow_two, sum_mul_sum, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro k hk
    simp only [g]
    ring
  by_cases hpos : 0 ≤ ∑ a, f a * g a
  · apply (sq_le_sq₀ hpos (sq_nonneg ‖v‖)).1
    calc
      _ ≤ (∑ a, f a ^ 2) * ∑ a, g a ^ 2 := sum_mul_sq_le_sq_mul_sq Finset.univ f g
      _ ≤ _ := by
        rw [hgnorm]
        change (∑ a, f a ^ 2) ≤ 1 at hdev
        simpa only [one_mul] using
          (mul_le_mul_of_nonneg_right hdev (sq_nonneg (‖v‖ ^ 2)))
  · exact (le_of_not_ge hpos).trans (sq_nonneg ‖v‖)

private theorem inner_meanOf_sub {d m : ℕ} (hm : 0 < m) (X : Data m d) (μ v : Vec d) :
    ⟪v, meanOf X - μ⟫ = (∑ i, ⟪v, X i - μ⟫) / m := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, meanOf_sub_coord hm]
  simp only [div_mul_eq_mul_div, sum_mul, ← sum_div]
  congr 1
  rw [sum_comm]

private theorem centered_sq_average_le {d m : ℕ} (hm : 0 < m) (X : Data m d) (μ v : Vec d) :
    (∑ i, ⟪v, X i - meanOf X⟫ ^ 2) / m ≤ (∑ i, ⟪v, X i - μ⟫ ^ 2) / m := by
  let b := ⟪v, meanOf X - μ⟫
  let f (i : Fin m) := ⟪v, X i - μ⟫
  have hb : (∑ i, f i) = (m : ℝ) * b := by
    have hb' := inner_meanOf_sub hm X μ v
    change b = (∑ i, f i) / (m : ℝ) at hb'
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    exact (eq_div_iff hm'.ne').mp hb' |>.symm.trans (mul_comm _ _)
  have hsub (i : Fin m) : ⟪v, X i - meanOf X⟫ = f i - b := by
    dsimp only [b, f]
    simp only [inner_sub_right]
    ring
  have hsqsum : (∑ i : Fin m, (f i - b) ^ 2) = (∑ i : Fin m, f i ^ 2) - (m : ℝ) * b ^ 2 := by
    simp only [sub_sq, sum_sub_distrib, sum_add_distrib]
    simp_rw [mul_assoc, ← mul_sum, ← sum_mul, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, hb]
    ring
  simp_rw [hsub]
  rw [hsqsum]
  exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)

private theorem centered_covariance_le {d m t : ℕ} {ν : Measure (Vec d)}
    [IsProbabilityMeasure ν] {μ : Vec d} (hm : 0 < m) (h : CertifiablyBoundedMoments ν μ t)
    (ht : 4 ≤ t) (X : Data m d) (hdev : secondErrorSq ν μ X ≤ 1) (v : Vec d) :
    (∑ i, ⟪v, X i - meanOf X⟫ ^ 2) / m ≤ 3 * ‖v‖ ^ 2 := by
  have hpop := directionMoment_le h (by decide : 2 ≤ 2) (by decide) (by omega) v
  have hpop' : (∫ x, ⟪v, x - μ⟫ ^ 2 ∂ν) ≤ 2 * ‖v‖ ^ 2 := by
    exact hpop.trans_eq (by norm_num)
  have hdiff := secondError_direction_le hdev v
  rw [secondError_direction h ht X v] at hdiff
  exact (centered_sq_average_le hm X μ v).trans (by linarith)

private theorem empirical_second_bound_of_directions {m d : ℕ} (X : Data m d) (B : ℝ)
    (h : ∀ v : Vec d, (∑ i, ⟪v, X i - meanOf X⟫ ^ 2) / m ≤ B * ‖v‖ ^ 2) :
    MomentBound X Finset.univ (meanOf X) 2 B := by
  let p := MvPolynomial.C B * normPower d 2 -
    empiricalMoment X Finset.univ (meanOf X) 2
  have hdirection (x : Vec d) : (direction x).totalDegree ≤ 1 := by
    unfold direction
    exact MvPolynomial.totalDegree_finsetSum_le fun j _ ↦
      (MvPolynomial.totalDegree_C_mul_le _ _).trans (MvPolynomial.totalDegree_X j).le
  have hnorm : (normPower d 2).totalDegree ≤ 2 := by
    simp only [normPower, show 2 / 2 = 1 by decide, pow_one]
    exact MvPolynomial.totalDegree_finsetSum_le fun j _ ↦
      (MvPolynomial.totalDegree_X_pow j 2).le
  have hemp : (empiricalMoment X Finset.univ (meanOf X) 2).totalDegree ≤ 2 := by
    unfold empiricalMoment
    exact (MvPolynomial.totalDegree_C_mul_le _ _).trans
      (MvPolynomial.totalDegree_finsetSum_le fun i _ ↦
        MvPolynomial.totalDegree_pow_le_of_le _ (hdirection _))
  have hdeg : p.totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_sub _ _).trans
      (max_le ((MvPolynomial.totalDegree_C_mul_le _ _).trans hnorm) hemp)
  have hpos (v : Fin d → ℝ) : 0 ≤ MvPolynomial.eval v p := by
    let w : Vec d := WithLp.toLp 2 v
    change 0 ≤ MvPolynomial.eval (fun j ↦ w j) p
    have hw := h w
    rw [EuclideanSpace.real_norm_sq_eq] at hw
    simpa [p, normPower, empiricalMoment, direction, PiLp.inner_apply, RCLike.inner_apply,
      mul_comm, div_eq_mul_inv] using sub_nonneg.mpr hw
  exact ⟨0, SoS.coeffNorm1 p, SoS.Derives.of_isSumSq _ (SoS.isSumSq_of_totalDegree_le_two hdeg hpos)
    hdeg le_rfl⟩

/-- The quadratic Chebyshev step after Assumption 11.5. The mean error is at most one
and the sample covariance is at most `3 I`, with failure at most `2 d⁻⁸`. -/
theorem empiricalCovarianceChebyshev {d m t : ℕ} {ν : Measure (Vec d)}
    [IsProbabilityMeasure ν] {μ : Vec d} (hd : 0 < d) (hsize : 16 * d ^ 10 ≤ m)
    (hμ : IsMean ν μ) (h : CertifiablyBoundedMoments ν μ t) (ht : 4 ≤ t) :
    sampleLaw ν m {X | ¬ (‖meanOf X - μ‖ ≤ 1 ∧ MomentBound X Finset.univ (meanOf X) 2 3)} ≤
      ENNReal.ofReal (2 / (d : ℝ) ^ 8) := by
  have hm : 0 < m := (by positivity : 0 < 16 * d ^ 10).trans_le hsize
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hb2 : 16 * (d : ℝ) ^ 2 / m ≤ 1 / (d : ℝ) ^ 8 := by
    apply (div_le_div_iff₀ hm' (by positivity)).2
    rw [mul_assoc, ← pow_add, one_mul]
    exact_mod_cast hsize
  have hb1 : 2 * (d : ℝ) / m ≤ 1 / (d : ℝ) ^ 8 := by
    refine (div_le_div_of_nonneg_right ?_ hm'.le).trans hb2
    have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hMeanDev := meanDev_sq (ν := ν) hm hμ h (by omega)
  have hSecondDev := secondDev_sq (ν := ν) hm h ht
  have hE1 : sampleLaw ν m {X | 1 < ‖meanOf X - μ‖ ^ 2} ≤
      ENNReal.ofReal (1 / (d : ℝ) ^ 8) :=
    (measure_gt_one_le_integral hMeanDev.1 (fun _ ↦ sq_nonneg _)).trans
      (ENNReal.ofReal_le_ofReal (hMeanDev.2.trans hb1))
  have hE2 : sampleLaw ν m {X | 1 < secondErrorSq ν μ X} ≤
      ENNReal.ofReal (1 / (d : ℝ) ^ 8) :=
    (measure_gt_one_le_integral hSecondDev.1 (fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
      (ENNReal.ofReal_le_ofReal (hSecondDev.2.trans hb2))
  have hevents :
      {X : Data m d | ¬ (‖meanOf X - μ‖ ≤ 1 ∧ MomentBound X Finset.univ (meanOf X) 2 3)} ⊆
        {X | 1 < ‖meanOf X - μ‖ ^ 2} ∪ {X | 1 < secondErrorSq ν μ X} := by
    intro X hx
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hn
    apply hx
    refine ⟨(sq_le_sq₀ (norm_nonneg _) zero_le_one).1 (by simpa using hn.1), ?_⟩
    exact empirical_second_bound_of_directions X 3 (centered_covariance_le hm h ht X hn.2)
  refine (measure_mono hevents).trans ((measure_union_le _ _).trans ?_)
  calc
    _ ≤ ENNReal.ofReal (1 / (d : ℝ) ^ 8) + ENNReal.ofReal (1 / (d : ℝ) ^ 8) :=
      add_le_add hE1 hE2
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div]; norm_num

end

end ListDecoding
