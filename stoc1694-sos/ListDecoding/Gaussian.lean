module

public import ListDecoding.Statement
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Probability.Distributions.Gaussian.Fernique

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace NNReal

namespace ListDecoding

/-- The odd-factor product occurring in the Gaussian moment of degree `2 * k`. -/
def gaussianMomentFactor : ℕ → ℕ
  | 0 => 1
  | k + 1 => (2 * k + 1) * gaussianMomentFactor k

theorem gaussianMomentFactor_eq_doubleFactorial (k : ℕ) :
    gaussianMomentFactor k = (2 * k - 1).doubleFactorial := by
  induction k with
  | zero => simp [gaussianMomentFactor]
  | succ k ih =>
    cases k with
    | zero => simp [gaussianMomentFactor]
    | succ k =>
      rw [gaussianMomentFactor, ih]
      have e : 2 * (k + 1 + 1) - 1 = (2 * (k + 1) - 1) + 2 := by omega
      rw [e, Nat.doubleFactorial_add_two]
      congr 1

theorem gaussianMomentFactor_le (k : ℕ) :
    gaussianMomentFactor k ≤ (2 * k) ^ k := by
  induction k with
  | zero => simp [gaussianMomentFactor]
  | succ k ih =>
    rw [gaussianMomentFactor, pow_succ']
    exact Nat.mul_le_mul (by omega)
      (ih.trans (Nat.pow_le_pow_left (by omega) _))

private theorem deriv_gaussianMgf (v : ℝ) :
    deriv (fun t : ℝ ↦ Real.exp (v * t ^ 2 / 2)) =
      fun t ↦ v * (t * Real.exp (v * t ^ 2 / 2)) := by
  ext t
  rw [_root_.deriv_exp (by fun_prop)]
  simp only [deriv_div_const, differentiableAt_const, differentiableAt_fun_id,
    Nat.cast_ofNat, DifferentiableAt.fun_pow, deriv_fun_mul, deriv_const', zero_mul,
    deriv_fun_pow, Nat.add_one_sub_one, pow_one, deriv_id'', mul_one, zero_add]
  ring

/-- The Gaussian MGF derivative recurrence at the origin, obtained from its differential
equation and the product rule. -/
private theorem iteratedDeriv_gaussianMgf_add_two (v : ℝ) (j : ℕ) :
    iteratedDeriv (j + 2) (fun t : ℝ ↦ Real.exp (v * t ^ 2 / 2)) 0 =
      v * (j + 1) * iteratedDeriv j (fun t : ℝ ↦ Real.exp (v * t ^ 2 / 2)) 0 := by
  rw [iteratedDeriv_succ', deriv_gaussianMgf, iteratedDeriv_const_mul_field]
  rw [iteratedDeriv_fun_mul (by fun_prop) (by fun_prop)]
  rw [Finset.sum_eq_single 1]
  · rw [iteratedDeriv_fun_id_zero]
    simp [Nat.choose_one_right, mul_assoc]
  · intro i _ hi
    simp [iteratedDeriv_fun_id_zero, hi]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

/-- Each centered even Gaussian moment is its odd-factor product times the variance power. -/
theorem integral_even_pow_gaussianReal (v : ℝ≥0) (k : ℕ) :
    (∫ x, x ^ (2 * k) ∂gaussianReal 0 v) =
      gaussianMomentFactor k * (v : ℝ) ^ k := by
  have h (n : ℕ) :
      (∫ x, x ^ n ∂gaussianReal 0 v) =
        iteratedDeriv n (fun t : ℝ ↦ Real.exp ((v : ℝ) * t ^ 2 / 2)) 0 := by
    simpa only [Pi.pow_apply, mgf_fun_id_gaussianReal, zero_mul, zero_add] using
      (iteratedDeriv_mgf_zero (X := fun x : ℝ ↦ x) (μ := gaussianReal 0 v) (by simp) n).symm
  simp only [h]
  induction k with
  | zero => simp [gaussianMomentFactor]
  | succ k ih =>
    have e : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [e, iteratedDeriv_gaussianMgf_add_two, ih, gaussianMomentFactor, pow_succ]
    push_cast
    ring

/-- Identity covariance sends a centered direction to the centered one-dimensional
Gaussian with variance equal to the squared norm of that direction. -/
theorem map_centered_direction_multivariateGaussian {d : ℕ} (μ v : Vec d) :
    (multivariateGaussian μ (1 : Matrix (Fin d) (Fin d) ℝ)).map
      (fun x ↦ ⟪v, x - μ⟫) = gaussianReal 0 ((‖v‖ ^ 2 : ℝ).toNNReal) := by
  let L : StrongDual ℝ (Vec d) := innerSL ℝ v
  rw [multivariateGaussian]
  simp only [CFC.sqrt_one, map_one]
  change ((stdGaussian (Vec d)).map (fun x : Vec d ↦ μ + x)).map _ = _
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have hc : (fun x : Vec d ↦ ⟪v, x - μ⟫) ∘ (fun x ↦ μ + x) = (L : Vec d → ℝ) := by
    funext x
    change ⟪v, μ + x - μ⟫ = ⟪v, x⟫
    rw [add_comm μ x, add_sub_cancel_right]
  rw [hc, IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian]
  simp [L]

private theorem integrable_norm_sub_pow_multivariateGaussian {d : ℕ} (μ : Vec d) (s : ℕ) :
    Integrable (fun x ↦ ‖x - μ‖ ^ s)
      (multivariateGaussian μ (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  let ν := multivariateGaussian μ (1 : Matrix (Fin d) (Fin d) ℝ)
  have h := IsGaussian.memLp_id ν s (ENNReal.natCast_ne_top s)
  simpa [ν] using (h.sub (memLp_const μ)).integrable_norm_pow'

private noncomputable def monomialEmbedding (d s : ℕ) :
    (Fin d → Fin (s + 1)) ↪ (Fin d →₀ ℕ) where
  toFun a := Finsupp.equivFunOnFinite.symm (fun j ↦ (a j).val)
  inj' a b h := by
    have h' := Finsupp.equivFunOnFinite.symm.injective h
    funext i
    exact Fin.ext (congrFun h' i)

private theorem direction_pow_degree_le {d : ℕ} (x : Vec d) (s : ℕ) :
    (direction x ^ s).totalDegree ≤ s := by
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  have h : (direction x).totalDegree ≤ 1 := by
    unfold direction
    exact MvPolynomial.totalDegree_finsetSum_le fun j _ ↦
      (MvPolynomial.totalDegree_C_mul_le _ _).trans (MvPolynomial.totalDegree_X j).le
  exact (Nat.mul_le_mul_left _ h).trans_eq (Nat.mul_one _)

private theorem eval_eq_monomial_box {d s : ℕ} (p : Poly d) (v : Fin d → ℝ)
    (hp : p.totalDegree ≤ s) :
    MvPolynomial.eval v p =
      ∑ a : Fin d → Fin (s + 1),
        p.coeff (monomialEmbedding d s a) *
          (monomialEmbedding d s a).prod (fun i k ↦ v i ^ k) := by
  classical
  let box : Finset (Fin d → Fin (s + 1)) := Finset.univ
  have hbox : p.support ⊆ box.map (monomialEmbedding d s) := by
    intro a ha
    apply Finset.mem_map.mpr
    refine ⟨fun j ↦ ⟨a j, Nat.lt_succ_of_le
      ((MvPolynomial.le_degreeOf_of_mem_support j ha).trans
        ((MvPolynomial.degreeOf_le_totalDegree p j).trans hp))⟩, Finset.mem_univ _, ?_⟩
    ext j
    rfl
  rw [MvPolynomial.eval_eq]
  calc
    _ = ∑ a ∈ box.map (monomialEmbedding d s), p.coeff a * a.prod (fun i k ↦ v i ^ k) := by
      apply Finset.sum_subset hbox
      intro a _ ha
      simp [MvPolynomial.notMem_support_iff.mp ha]
    _ = _ := by rw [Finset.sum_map]

private theorem integrable_coeff_direction_pow {d s : ℕ} {ν : Measure (Vec d)}
    (μ : Vec d) (h : Integrable (fun x ↦ ‖x - μ‖ ^ s) ν) (a : Fin d →₀ ℕ) :
    Integrable (fun x ↦ (direction (x - μ) ^ s).coeff a) ν := by
  classical
  let term (w : Fin s → Fin d) (x : Vec d) := ∏ j, (x - μ) (w j)
  have hterm (w : Fin s → Fin d) : Integrable (term w) ν := by
    refine h.mono' (by unfold term; fun_prop) (ae_of_all _ fun x ↦ ?_)
    change ‖∏ j, (x - μ) (w j)‖ ≤ _
    rw [norm_prod]
    calc
      ∏ j, ‖(x - μ) (w j)‖ ≤ ∏ _j : Fin s, ‖x - μ‖ :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ PiLp.norm_apply_le (x - μ) (w j))
      _ = ‖x - μ‖ ^ s := by simp
  have heq (x : Vec d) : (direction (x - μ) ^ s).coeff a =
      ∑ w : Fin s → Fin d, term w x * (∏ j, MvPolynomial.X (w j) : Poly d).coeff a := by
    simp only [direction, Finset.sum_pow', Fintype.piFinset_univ, MvPolynomial.coeff_sum,
      Finset.prod_mul_distrib, ← map_prod MvPolynomial.C, MvPolynomial.coeff_C_mul, term]
  exact (integrable_finsetSum _ fun w _ ↦
    (hterm w).mul_const ((∏ j, MvPolynomial.X (w j) : Poly d).coeff a)).congr
    (ae_of_all _ fun x ↦ (heq x).symm)

/-- Direction evaluation of the population moment polynomial commutes with expectation. -/
theorem eval_populationMoment {d s : ℕ} {ν : Measure (Vec d)} (μ v : Vec d)
    (h : Integrable (fun x ↦ ‖x - μ‖ ^ s) ν) :
    MvPolynomial.eval (fun j ↦ v j) (populationMoment ν μ s) =
      ∫ x, ⟪v, x - μ⟫ ^ s ∂ν := by
  classical
  simp only [populationMoment, map_sum, MvPolynomial.eval_monomial]
  change (∑ a : Fin d → Fin (s + 1),
    (∫ x, (direction (x - μ) ^ s).coeff (monomialEmbedding d s a) ∂ν) *
      (monomialEmbedding d s a).prod (fun j k ↦ v j ^ k)) = _
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum Finset.univ (fun a _ ↦
    (integrable_coeff_direction_pow μ h (monomialEmbedding d s a)).mul_const _)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change (∑ a : Fin d → Fin (s + 1),
    (direction (x - μ) ^ s).coeff (monomialEmbedding d s a) *
      (monomialEmbedding d s a).prod (fun j k ↦ v j ^ k)) = ⟪v, x - μ⟫ ^ s
  rw [← eval_eq_monomial_box _ _ (direction_pow_degree_le _ _)]
  simp [direction, PiLp.inner_apply, mul_comm]

/-- The population directional Gaussian moment is exactly a multiple of the norm power. -/
theorem populationMoment_multivariateGaussian {d : ℕ} (μ : Vec d) (k : ℕ) :
    populationMoment (multivariateGaussian μ (1 : Matrix (Fin d) (Fin d) ℝ)) μ (2 * k) =
      MvPolynomial.C (gaussianMomentFactor k : ℝ) * normPower d (2 * k) := by
  apply MvPolynomial.funext
  intro x
  let v : Vec d := WithLp.toLp 2 x
  change MvPolynomial.eval (fun j ↦ v j) _ = _
  rw [eval_populationMoment _ _ (integrable_norm_sub_pow_multivariateGaussian _ _)]
  calc
    (∫ y, ⟪v, y - μ⟫ ^ (2 * k) ∂multivariateGaussian μ (1 : Matrix (Fin d) (Fin d) ℝ)) =
        ∫ z, z ^ (2 * k) ∂gaussianReal 0 ((‖v‖ ^ 2 : ℝ).toNNReal) := by
      rw [← map_centered_direction_multivariateGaussian μ v, integral_map (by fun_prop) (by fun_prop)]
    _ = MvPolynomial.eval x
        (MvPolynomial.C (gaussianMomentFactor k : ℝ) * normPower d (2 * k)) := by
      rw [integral_even_pow_gaussianReal, Real.coe_toNNReal _ (by positivity)]
      simp [normPower, EuclideanSpace.real_norm_sq_eq, v]

/-- Identity-covariance Gaussians satisfy Definition 11.3 at every order. -/
theorem multivariateGaussian_certifiablyBoundedMoments {d : ℕ} (μ : Vec d) (t : ℕ) :
    CertifiablyBoundedMoments (multivariateGaussian μ (1 : Matrix (Fin d) (Fin d) ℝ)) μ t := by
  intro s _ hs _
  refine ⟨integrable_norm_sub_pow_multivariateGaussian μ s, ?_⟩
  obtain ⟨k, rfl⟩ := hs
  rw [← two_mul, populationMoment_multivariateGaussian, ← sub_mul, ← map_sub]
  have hk : ((gaussianMomentFactor k : ℕ) : ℝ) ≤ (2 * (k : ℝ)) ^ k := by
    exact_mod_cast gaussianMomentFactor_le k
  have hnonneg : 0 ≤ ((2 * k : ℕ) : ℝ) ^ (2 * k / 2) - (gaussianMomentFactor k : ℝ) := by
    push_cast
    simpa using sub_nonneg.mpr hk
  have hnorm : IsSumSq (normPower d (2 * k)) :=
    (IsSumSq.sum_sq Finset.univ fun i : Fin d ↦ (MvPolynomial.X i : Poly d)).pow _
  let P := MvPolynomial.C (((2 * k : ℕ) : ℝ) ^ (2 * k / 2) - (gaussianMomentFactor k : ℝ)) *
    normPower d (2 * k)
  have hdeg : P.totalDegree ≤ 2 * k := by
    calc
      _ ≤ (normPower d (2 * k)).totalDegree := MvPolynomial.totalDegree_C_mul_le _ _
      _ ≤ (2 * k / 2) * 2 := MvPolynomial.totalDegree_pow_le_of_le _
        (MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ (MvPolynomial.totalDegree_X_pow i 2).le)
      _ ≤ _ := by omega
  exact ⟨0, SoS.coeffNorm1 P, SoS.Derives.of_isSumSq _ (SoS.isSumSq_C_mul hnonneg hnorm) hdeg le_rfl⟩

/-- The Gaussian mean parameter is the mean used by the population contracts. -/
theorem multivariateGaussian_isMean {d : ℕ} (μ : Vec d) :
    IsMean (multivariateGaussian μ (1 : Matrix (Fin d) (Fin d) ℝ)) μ :=
  ⟨IsGaussian.integrable_fun_id, integral_id_multivariateGaussian⟩

end ListDecoding
