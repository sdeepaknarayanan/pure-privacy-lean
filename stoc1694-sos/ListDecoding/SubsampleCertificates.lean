module

public import ListDecoding.Cited
public import Mathlib.Algebra.Order.Chebyshev
public import SumOfSquares.Toolkit.Distributions.Subgaussian.Tensor
public import SumOfSquares.Toolkit.Inequalities.PowerMean

@[expose] public section

open Finset MvPolynomial
open scoped RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace ListDecoding

open SoS.Subgaussian

noncomputable section

/-- Rows and columns of the moment matrix index the entries of a tensor power. -/
abbrev TensorIndex (d k : ℕ) := Fin k → Fin d

/-- The rank-one outer product of a centered point's tensor power. -/
def subsampleTensorOuter {d : ℕ} (k : ℕ) (x : Vec d) :
    Matrix (TensorIndex d k) (TensorIndex d k) ℝ :=
  fun l l' ↦ tens k (fun j ↦ x j) l * tens k (fun j ↦ x j) l'

/-- The average of the rank-one tensor matrices centered at the supplied point. -/
def subsampleTensorMean {n d : ℕ} (k : ℕ) (X : Data n d) (I : Finset (Fin n)) (μ : Vec d) :
    Matrix (TensorIndex d k) (TensorIndex d k) ℝ :=
  ((I.card : ℝ)⁻¹) • ∑ i ∈ I, subsampleTensorOuter k (X i - μ)

private theorem subsample_direction_degree {d : ℕ} (x : Vec d) :
    (direction x).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul _ _).trans (by simp)

private theorem subsample_normPower_degree {d s : ℕ} : (normPower d s).totalDegree ≤ s := by
  have hsum : (∑ j : Fin d, (X j : Poly d) ^ 2).totalDegree ≤ 2 := by
    apply totalDegree_finsetSum_le
    intro j _
    simp
  unfold normPower
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ hsum).trans (by omega))

private theorem subsample_empiricalMoment_degree {n d s : ℕ} (X : Data n d)
    (I : Finset (Fin n)) (μ : Vec d) : (empiricalMoment X I μ s).totalDegree ≤ s := by
  have hsum : (∑ i ∈ I, direction (X i - μ) ^ s).totalDegree ≤ s := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_pow _ _).trans
      ((Nat.mul_le_mul_left _ (subsample_direction_degree _)).trans (by simp))
  unfold empiricalMoment
  exact (totalDegree_mul _ _).trans (by simpa using hsum)

theorem momentBound_of_isSumSq {n d s : ℕ} {X : Data n d} {I : Finset (Fin n)}
    {μ : Vec d} {B : ℝ}
    (h : IsSumSq (C B * normPower d s - empiricalMoment X I μ s)) :
    MomentBound X I μ s B := by
  have hdegNorm : (C B * normPower d s).totalDegree ≤ s :=
    (totalDegree_mul _ _).trans (by simpa using (subsample_normPower_degree (d := d) (s := s)))
  have hdegree : (C B * normPower d s - empiricalMoment X I μ s).totalDegree ≤ s :=
    (totalDegree_sub _ _).trans (max_le hdegNorm (subsample_empiricalMoment_degree X I μ))
  exact ⟨0, _, SoS.Derives.of_isSumSq ∅ h hdegree le_rfl⟩

private theorem momentBound_isSumSq {n d s : ℕ} {X : Data n d} {I : Finset (Fin n)}
    {μ : Vec d} {B : ℝ} (h : MomentBound X I μ s B) :
    IsSumSq (C B * normPower d s - empiricalMoment X I μ s) := by
  obtain ⟨_, _, hproof⟩ := h
  exact hproof.isSumSq_of_empty

private theorem subsample_normPower_isSumSq {d : ℕ} (s : ℕ) : IsSumSq (normPower d s) :=
  (IsSumSq.sum_sq Finset.univ (fun j : Fin d ↦ (X j : Poly d))).pow _

theorem momentBound_mono_coefficient {n d s : ℕ} {X : Data n d} {I : Finset (Fin n)}
    {μ : Vec d} {A B : ℝ} (hAB : A ≤ B) (h : MomentBound X I μ s A) :
    MomentBound X I μ s B := by
  apply momentBound_of_isSumSq
  have hgap := SoS.isSumSq_C_mul (sub_nonneg.mpr hAB) (subsample_normPower_isSumSq (d := d) s)
  convert (momentBound_isSumSq h).add hgap using 1
  simp only [map_sub, sub_mul]
  ring

private theorem tensorOuter_kernelPoly {d : ℕ} (k : ℕ) (x : Vec d) :
    kernelPoly k (subsampleTensorOuter k x) = direction x ^ (2 * k) := by
  rw [show 2 * k = k * 2 by omega, pow_mul, direction, ← sum_tensPoly_mul_C_tens]
  simp only [kernelPoly, subsampleTensorOuter, pow_two, Finset.sum_mul_sum, map_mul]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun l' _ ↦ ?_
  ring

theorem subsampleTensorMean_kernelPoly {n d : ℕ} (k : ℕ) (X : Data n d)
    (I : Finset (Fin n)) (μ : Vec d) :
    kernelPoly k (subsampleTensorMean k X I μ) = empiricalMoment X I μ (2 * k) := by
  calc
    _ = C ((I.card : ℝ)⁻¹) * ∑ i ∈ I, kernelPoly k (subsampleTensorOuter k (X i - μ)) := by
      simp only [kernelPoly, subsampleTensorMean, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
        map_mul, map_sum, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      conv_lhs =>
        arg 2
        intro l
        rw [Finset.sum_comm]
      conv_lhs => rw [Finset.sum_comm]
    _ = _ := by simp only [tensorOuter_kernelPoly, empiricalMoment]

private theorem tensorMean_symmetric {n d : ℕ} (k : ℕ) (X : Data n d)
    (I : Finset (Fin n)) (μ : Vec d) (a b : TensorIndex d k) :
    subsampleTensorMean k X I μ a b = subsampleTensorMean k X I μ b a := by
  simp only [subsampleTensorMean, Matrix.smul_apply, Matrix.sum_apply, subsampleTensorOuter]
  congr 1
  exact sum_congr rfl fun i _ ↦ mul_comm _ _

private theorem subsample_qf_eq_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (e : ι → ℝ) :
    qf A e = ⟪(WithLp.toLp 2 e : EuclideanSpace ℝ ι),
      Matrix.toEuclideanCLM (𝕜 := ℝ) A (WithLp.toLp 2 e)⟫ := by
  rw [Matrix.inner_toEuclideanCLM]
  simp only [qf, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  ring

private theorem subsample_qf_le_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (e : ι → ℝ) :
    qf A e ≤ ‖A‖ * ∑ a, e a ^ 2 := by
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 e
  rw [subsample_qf_eq_inner]
  change ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) A v⟫ ≤ _
  have hv := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm v
  rw [Matrix.l2_opNorm_toEuclideanCLM] at hv
  calc
    _ ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A v‖ := real_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖A‖ * ‖v‖) := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
    _ = _ := by rw [show ‖v‖ * (‖A‖ * ‖v‖) = ‖A‖ * ‖v‖ ^ 2 by ring,
      EuclideanSpace.real_norm_sq_eq]

/-- An operator-norm bound on the tensor second-moment difference produces the
degree-`2*k` Gram certificate used in the subsampling lemma. -/
theorem subsampleTensorMean_gram {n d k : ℕ} {X : Data n d} {J G : Finset (Fin n)} {μ : Vec d}
    {B : ℝ}
    (h : ‖subsampleTensorMean k X G μ - subsampleTensorMean k X J μ‖ ≤ B) :
    IsSumSq (C B * normPower d (2 * k) -
      (empiricalMoment X G μ (2 * k) - empiricalMoment X J μ (2 * k))) := by
  let D := subsampleTensorMean k X G μ - subsampleTensorMean k X J μ
  let delta : TensorIndex d k → TensorIndex d k → ℝ := fun a b ↦ B * if a = b then 1 else 0
  let D' : TensorIndex d k → TensorIndex d k → ℝ := fun a b ↦ D a b
  let K : TensorIndex d k → TensorIndex d k → ℝ := fun a b ↦ delta a b - D' a b
  have hsym (a b : TensorIndex d k) : K a b = K b a := by
    have hD : D a b = D b a := by
      simp only [D, Matrix.sub_apply]
      rw [tensorMean_symmetric k X G μ a b, tensorMean_symmetric k X J μ a b]
    simp only [K, delta, D', hD, eq_comm (a := a) (b := b)]
  have hq (e : TensorIndex d k → ℝ) : 0 ≤ qf K e := by
    dsimp only [K]
    rw [qf_sub delta D' e]
    change 0 ≤ qf (fun a b : TensorIndex d k ↦ B * if a = b then 1 else 0) e - qf D' e
    rw [qf_const_mul_delta]
    exact sub_nonneg.mpr ((subsample_qf_le_opNorm D e).trans
      (mul_le_mul_of_nonneg_right h (sum_nonneg fun a _ ↦ sq_nonneg _)))
  have hsos := isSumSq_kernelPoly k hsym hq
  have hkernel : kernelPoly k K =
      C B * normPower d (2 * k) -
        (empiricalMoment X G μ (2 * k) - empiricalMoment X J μ (2 * k)) := by
    dsimp only [K]
    rw [kernelPoly_sub k delta D']
    change kernelPoly k (fun a b : TensorIndex d k ↦ B * if a = b then 1 else 0) -
      kernelPoly k D' = _
    rw [kernelPoly_const_mul_delta]
    have hD : kernelPoly k D =
        empiricalMoment X G μ (2 * k) - empiricalMoment X J μ (2 * k) := by
      change kernelPoly k (fun a b ↦ subsampleTensorMean k X G μ a b -
        subsampleTensorMean k X J μ a b) = _
      rw [kernelPoly_sub k (fun a b ↦ subsampleTensorMean k X G μ a b)
        (fun a b ↦ subsampleTensorMean k X J μ a b)]
      exact congrArg₂ (· - ·) (subsampleTensorMean_kernelPoly k X G μ)
        (subsampleTensorMean_kernelPoly k X J μ)
    change _ - kernelPoly k D = _
    rw [hD, normPower, show 2 * k / 2 = k by omega]
  rwa [hkernel] at hsos

/-- The truncated-population certificate transfers to the sampled set with additive slack
equal to the operator-norm error. -/
theorem momentBound_of_tensorConcentration {n d k : ℕ} {X : Data n d}
    {J G : Finset (Fin n)} {μ : Vec d} {A B : ℝ}
    (hJ : MomentBound X J μ (2 * k) A)
    (h : ‖subsampleTensorMean k X G μ - subsampleTensorMean k X J μ‖ ≤ B) :
    MomentBound X G μ (2 * k) (A + B) := by
  apply momentBound_of_isSumSq
  convert (momentBound_isSumSq hJ).add (subsampleTensorMean_gram h) using 1
  simp only [map_add, add_mul]
  ring

/-- Lemma 11.52's degree certificate at the original center after tensor concentration. -/
theorem subsample_momentBound {n d k : ℕ} {X : Data n d} {J G : Finset (Fin n)} {μ : Vec d}
    {M : ℝ} (hM : 0 ≤ M)
    (hJ : MomentBound X J μ (2 * k) ((100 / 99 : ℝ) * M ^ (2 * k)))
    (h : ‖subsampleTensorMean k X G μ - subsampleTensorMean k X J μ‖ ≤ M ^ (2 * k)) :
    MomentBound X G μ (2 * k) (3 * M ^ (2 * k)) := by
  apply momentBound_mono_coefficient _ (momentBound_of_tensorConcentration hJ h)
  linarith [pow_nonneg hM (2 * k)]


private def subsampleDirectionLinear (d : ℕ) : Vec d →ₗ[ℝ] Poly d where
  toFun := direction
  map_add' x y := by simp [direction, add_mul, sum_add_distrib]
  map_smul' a x := by
    simp [direction, PiLp.smul_apply, smul_eq_mul, map_mul, mul_assoc, Algebra.smul_def, mul_sum]

private theorem centeredMean_direction {n d : ℕ} (X : Data n d) (G : Finset (Fin n))
    (hG : G.Nonempty) (μ : Vec d) :
    direction (Cited.subsetMean X G - μ) =
      ∑ i ∈ G, C ((G.card : ℝ)⁻¹) * direction (X i - μ) := by
  let L := subsampleDirectionLinear d
  let w : ℝ := (G.card : ℝ)⁻¹
  have hcard : (G.card : ℝ) ≠ 0 := by exact_mod_cast hG.card_pos.ne'
  have hw : (∑ i ∈ G, w) = 1 := by simp [w, nsmul_eq_mul, hcard]
  change L (Cited.subsetMean X G - μ) = ∑ i ∈ G, C w * L (X i - μ)
  rw [Cited.subsetMean, map_sub, map_smul, MvPolynomial.smul_eq_C_mul, map_sum]
  simp_rw [map_sub, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hconst : (∑ i ∈ G, C w * L μ) = L μ := by
    rw [← Finset.sum_mul, ← map_sum, hw, map_one, one_mul]
  rw [hconst]

private theorem subsampleMean_isSumSq {n d k : ℕ} {X : Data n d} {G : Finset (Fin n)}
    {μ : Vec d} {B : ℝ} (hG : G.Nonempty) (hk : 0 < k)
    (h : MomentBound X G μ (2 * k) B) :
    IsSumSq (C B * normPower d (2 * k) - direction (Cited.subsetMean X G - μ) ^ (2 * k)) := by
  let w : ℝ := (G.card : ℝ)⁻¹
  have hcard : (G.card : ℝ) ≠ 0 := by exact_mod_cast hG.card_pos.ne'
  have hw : (∑ i ∈ G, w) = 1 := by simp [w, nsmul_eq_mul, hcard]
  have hJensen := SoS.isSumSq_pow_mean G (w := fun _ ↦ w)
    (fun _ _ ↦ by dsimp [w]; positivity) (fun i ↦ direction (X i - μ)) hk
  rw [hw, one_pow, map_one, one_mul, ← centeredMean_direction X G hG μ] at hJensen
  simp only [← Finset.mul_sum] at hJensen
  change IsSumSq (empiricalMoment X G μ (2 * k) -
    direction (Cited.subsetMean X G - μ) ^ (2 * k)) at hJensen
  convert (momentBound_isSumSq h).add hJensen using 1
  ring

private theorem subsample_eval_direction {d : ℕ} (x v : Vec d) :
    eval (fun j ↦ v j) (direction x) = ⟪v, x⟫ := by
  simp only [direction, map_sum, map_mul, eval_C, eval_X, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]

private theorem subsample_eval_normPower {d k : ℕ} (v : Vec d) :
    eval (fun j ↦ v j) (normPower d (2 * k)) = ‖v‖ ^ (2 * k) := by
  rw [normPower, show 2 * k / 2 = k by omega]
  simp only [map_pow, map_sum, eval_X, ← EuclideanSpace.real_norm_sq_eq, ← pow_mul]

/-- Jensen's inequality applied to a certified empirical moment bounds the mean shift. -/
theorem subsampleMean_pow_le {n d k : ℕ} {X : Data n d} {G : Finset (Fin n)}
    {μ : Vec d} {B : ℝ} (hG : G.Nonempty) (hk : 0 < k) (hB : 0 ≤ B)
    (h : MomentBound X G μ (2 * k) B) :
    ‖Cited.subsetMean X G - μ‖ ^ (2 * k) ≤ B := by
  let u := Cited.subsetMean X G - μ
  have hnonneg := ((subsampleMean_isSumSq hG hk h).map (eval (fun j ↦ u j))).nonneg
  rw [map_sub, map_mul, map_pow, eval_C, subsample_eval_direction, subsample_eval_normPower,
    show Cited.subsetMean X G - μ = u by rfl, real_inner_self_eq_norm_sq] at hnonneg
  by_cases hz : ‖u‖ = 0
  · change ‖u‖ ^ (2 * k) ≤ B
    rw [hz, zero_pow (by omega : 2 * k ≠ 0)]
    exact hB
  have hpow : 0 < ‖u‖ ^ (2 * k) := pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)) _
  apply le_of_mul_le_mul_right _ hpow
  have heq : (‖u‖ ^ 2) ^ (2 * k) = ‖u‖ ^ (2 * k) * ‖u‖ ^ (2 * k) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [heq] at hnonneg
  exact sub_nonneg.mp hnonneg

private theorem subsampleTriangle_isSumSq {d k : ℕ} (hk : 0 < k) (a b : Poly d) :
    IsSumSq (C ((2 : ℝ) ^ (2 * k - 1)) * (a ^ (2 * k) + b ^ (2 * k)) -
      (a - b) ^ (2 * k)) := by
  let f : Fin 2 → Poly d := ![a, -b]
  have h := SoS.isSumSq_pow_mean (Finset.univ : Finset (Fin 2)) (w := fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ zero_le_one) f hk
  have heven : Even (2 * k) := ⟨k, by omega⟩
  simpa [f, Fin.sum_univ_two, sub_eq_add_neg, heven.neg_pow] using h

/-- Recentering at the sample's own mean costs exactly the factor `2^(2*k)`. -/
theorem subsample_recenter_momentBound {n d k : ℕ} {X : Data n d} {G : Finset (Fin n)}
    {μ : Vec d} {B : ℝ} (hG : G.Nonempty) (hk : 0 < k)
    (h : MomentBound X G μ (2 * k) B) :
    MomentBound X G (Cited.subsetMean X G) (2 * k) ((2 : ℝ) ^ (2 * k) * B) := by
  let m := Cited.subsetMean X G
  let w : ℝ := (G.card : ℝ)⁻¹
  let c : ℝ := (2 : ℝ) ^ (2 * k - 1)
  let P := direction (m - μ) ^ (2 * k)
  have hcard : (G.card : ℝ) ≠ 0 := by exact_mod_cast hG.card_pos.ne'
  have hSumConst : C w * (∑ _i ∈ G, P) = P := by
    rw [sum_const, nsmul_eq_mul]
    rw [show (G.card : Poly d) = C (G.card : ℝ) by simp]
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcard, map_one, one_mul]
  have hPer (i : Fin n) :
      IsSumSq (C c * (direction (X i - μ) ^ (2 * k) + P) - direction (X i - m) ^ (2 * k)) := by
    let L := subsampleDirectionLinear d
    have heq : direction (X i - μ) - direction (m - μ) = direction (X i - m) := by
      change L (X i - μ) - L (m - μ) = L (X i - m)
      rw [← map_sub]
      congr 1
      abel
    have ht := subsampleTriangle_isSumSq hk (direction (X i - μ)) (direction (m - μ))
    rwa [heq] at ht
  have hTriangle : IsSumSq (C c * (empiricalMoment X G μ (2 * k) + P) -
      empiricalMoment X G m (2 * k)) := by
    have hh := SoS.isSumSq_C_mul (show 0 ≤ w by positivity) (IsSumSq.sum fun i (_ : i ∈ G) ↦ hPer i)
    convert hh using 1
    simp only [empiricalMoment, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      mul_sub, mul_add, ← Finset.mul_sum]
    have hh' : C w * (C c * ∑ _i ∈ G, P) = C c * P := by
      rw [mul_left_comm, hSumConst]
    rw [hh']
    dsimp [w]
    ring
  have hCenter := momentBound_isSumSq h
  have hMean := subsampleMean_isSumSq hG hk h
  have hBoth := SoS.isSumSq_C_mul (show 0 ≤ c by positivity) (hCenter.add hMean)
  apply momentBound_of_isSumSq
  convert hTriangle.add hBoth using 1
  have heq : (2 : ℝ) ^ (2 * k) * B = c * B + c * B := by
    have hpow : (2 : ℝ) ^ (2 * k) = c * 2 := calc
      _ = (2 : ℝ) ^ ((2 * k - 1) + 1) := congrArg ((2 : ℝ) ^ ·) (by omega)
      _ = _ := pow_succ _ _
    rw [hpow]
    ring
  rw [heq]
  simp only [map_add, map_mul]
  ring

private theorem subsample_root_power (k : ℕ) (hk : 0 < k) :
    ((3 : ℝ) ^ (1 / ((2 * k : ℕ) : ℝ))) ^ (2 * k) = 3 := by
  have hN : (((2 * k : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast (by omega : 2 * k ≠ 0)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), one_div,
    inv_mul_cancel₀ hN, Real.rpow_one]

/-- Lemma 11.52's conclusions for a sampled set once the matrix concentration event holds. -/
theorem subsample_certificates_of_tensorConcentration {n d k : ℕ} {X : Data n d}
    {J G : Finset (Fin n)} {μ : Vec d} {M : ℝ} (hG : G.Nonempty) (hk : 0 < k)
    (hM : 0 ≤ M)
    (hJ : MomentBound X J μ (2 * k) ((100 / 99 : ℝ) * M ^ (2 * k)))
    (h : ‖subsampleTensorMean k X G μ - subsampleTensorMean k X J μ‖ ≤ M ^ (2 * k)) :
    MomentBound X G μ (2 * k) (3 * M ^ (2 * k)) ∧
      ‖Cited.subsetMean X G - μ‖ ≤ (3 : ℝ) ^ (1 / ((2 * k : ℕ) : ℝ)) * M ∧
      MomentBound X G (Cited.subsetMean X G) (2 * k)
        ((2 * (3 : ℝ) ^ (1 / ((2 * k : ℕ) : ℝ)) * M) ^ (2 * k)) := by
  have hBound := subsample_momentBound hM hJ h
  have hShift := subsampleMean_pow_le hG hk (by positivity : 0 ≤ 3 * M ^ (2 * k)) hBound
  have hRecent := subsample_recenter_momentBound hG hk hBound
  have hscale :
      ((3 : ℝ) ^ (1 / ((2 * k : ℕ) : ℝ)) * M) ^ (2 * k) = 3 * M ^ (2 * k) := by
    rw [mul_pow, subsample_root_power k hk]
  refine ⟨hBound, ?_, ?_⟩
  · apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by omega : 2 * k ≠ 0)).mp
    rwa [hscale]
  · rw [mul_assoc, mul_pow, hscale]
    exact hRecent


/-- The Euclidean matrix operator norm is dominated by the Frobenius norm. -/
theorem subsample_opNorm_le_frobenius {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : ‖A‖ ≤ Real.sqrt (∑ i, ∑ j, A i j ^ 2) := by
  let q : ℝ := ∑ i, ∑ j, A i j ^ 2
  have hq : 0 ≤ q := by dsimp [q]; positivity
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt hq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  change (∑ i, (Matrix.toEuclideanCLM (𝕜 := ℝ) A v).ofLp i ^ 2) ≤ q * ∑ j, v.ofLp j ^ 2
  rw [Matrix.ofLp_toEuclideanCLM]
  calc
    _ ≤ ∑ i, (∑ j, A i j ^ 2) * (∑ j, v.ofLp j ^ 2) := by
      refine sum_le_sum fun i _ ↦ ?_
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) v.ofLp
    _ = _ := by rw [← Finset.sum_mul]

/-- The same deterministic conclusion may be invoked with a Frobenius concentration bound. -/
theorem subsample_certificates_of_frobeniusConcentration {n d k : ℕ} {X : Data n d}
    {J G : Finset (Fin n)} {μ : Vec d} {M : ℝ} (hG : G.Nonempty) (hk : 0 < k)
    (hM : 0 ≤ M)
    (hJ : MomentBound X J μ (2 * k) ((100 / 99 : ℝ) * M ^ (2 * k)))
    (h : Real.sqrt (∑ i, ∑ j,
      ((subsampleTensorMean k X G μ - subsampleTensorMean k X J μ) i j) ^ 2) ≤ M ^ (2 * k)) :
    MomentBound X G μ (2 * k) (3 * M ^ (2 * k)) ∧
      ‖Cited.subsetMean X G - μ‖ ≤ (3 : ℝ) ^ (1 / ((2 * k : ℕ) : ℝ)) * M ∧
      MomentBound X G (Cited.subsetMean X G) (2 * k)
        ((2 * (3 : ℝ) ^ (1 / ((2 * k : ℕ) : ℝ)) * M) ^ (2 * k)) :=
  subsample_certificates_of_tensorConcentration hG hk hM hJ
    ((subsample_opNorm_le_frobenius _).trans h)

/-- The positive semidefinite matrices supplied to the sampling inequality are rank-one
tensor outer products. -/
theorem subsampleTensorOuter_posSemidef {d : ℕ} (k : ℕ) (x : Vec d) :
    (subsampleTensorOuter k x).PosSemidef := by
  let e := tens k (fun j ↦ x j)
  change (Matrix.vecMulVec e e).PosSemidef
  simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star e

/-- The operator norm of a tensor outer product is at most the even norm power of its point. -/
theorem subsampleTensorOuter_opNorm_le {d : ℕ} (k : ℕ) (x : Vec d) :
    ‖subsampleTensorOuter k x‖ ≤ ‖x‖ ^ (2 * k) := by
  apply (subsample_opNorm_le_frobenius _).trans
  let e := tens k (fun j ↦ x j)
  change Real.sqrt (∑ i, ∑ j, (e i * e j) ^ 2) ≤ _
  simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, ← pow_two]
  rw [Real.sqrt_sq (by positivity)]
  exact le_of_eq (by rw [show (∑ i, e i ^ 2) = _ from sum_tens_sq k (fun j ↦ x j),
    ← EuclideanSpace.real_norm_sq_eq, ← pow_mul])

private theorem subsample_eval_empirical {n d s : ℕ} (X : Data n d)
    (I : Finset (Fin n)) (μ v : Vec d) :
    eval (fun j ↦ v j) (empiricalMoment X I μ s) =
      ((I.card : ℝ)⁻¹) * ∑ i ∈ I, ⟪v, X i - μ⟫ ^ s := by
  simp only [empiricalMoment, map_mul, eval_C, map_sum, map_pow, subsample_eval_direction]

private theorem subsample_coordinate_sum_le {n d k : ℕ} {X : Data n d} {I : Finset (Fin n)}
    {μ : Vec d} {B : ℝ} (hI : I.Nonempty) (h : MomentBound X I μ (2 * k) B)
    (j : Fin d) : (∑ i ∈ I, (X i - μ) j ^ (2 * k)) ≤ B * (I.card : ℝ) := by
  let v : Vec d := EuclideanSpace.single j (1 : ℝ)
  have hEval := ((momentBound_isSumSq h).map (eval (fun j ↦ v j))).nonneg
  rw [map_sub, map_mul, eval_C, subsample_eval_normPower, subsample_eval_empirical] at hEval
  have hi : (0 : ℝ) < I.card := by exact_mod_cast hI.card_pos
  apply (div_le_iff₀ hi).mp
  simpa [v, EuclideanSpace.inner_single_left, div_eq_inv_mul, mul_comm] using
    sub_nonneg.mp hEval

/-- Evaluating the input moment certificate on standard basis directions controls
the total even norm moment before trimming. -/
theorem subsample_norm_power_sum_le {n d k : ℕ} {X : Data n d} {I : Finset (Fin n)}
    {μ : Vec d} {B : ℝ} (hI : I.Nonempty) (hk : 0 < k)
    (h : MomentBound X I μ (2 * k) B) :
    (∑ i ∈ I, ‖X i - μ‖ ^ (2 * k)) ≤ (d : ℝ) ^ k * B * (I.card : ℝ) := by
  have hpoint (x : Vec d) : ‖x‖ ^ (2 * k) ≤
      (d : ℝ) ^ (k - 1) * ∑ j, x j ^ (2 * k) := by
    have hs := pow_sum_le_card_mul_sum_pow
      (s := (Finset.univ : Finset (Fin d))) (f := fun j ↦ x j ^ 2)
      (fun j _ ↦ sq_nonneg (x j)) (k - 1)
    rw [show k - 1 + 1 = k by omega] at hs
    rw [pow_mul, EuclideanSpace.real_norm_sq_eq]
    simpa only [Finset.card_univ, Fintype.card_fin, ← pow_mul] using hs
  calc
    _ ≤ ∑ i ∈ I, (d : ℝ) ^ (k - 1) * ∑ j, (X i - μ) j ^ (2 * k) :=
      sum_le_sum fun i _ ↦ hpoint _
    _ = (d : ℝ) ^ (k - 1) * ∑ j, ∑ i ∈ I, (X i - μ) j ^ (2 * k) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (d : ℝ) ^ (k - 1) * ∑ _j : Fin d, B * (I.card : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum fun j _ ↦ subsample_coordinate_sum_le hI h j
    _ = _ := by
      rw [sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hpow : (d : ℝ) ^ k = (d : ℝ) ^ (k - 1) * d := calc
        _ = (d : ℝ) ^ (k - 1 + 1) := congrArg ((d : ℝ) ^ ·) (by omega)
        _ = _ := pow_succ _ _
      rw [hpow]
      ring

/-- Deleting records only removes even powers from the sum of certified moments. -/
theorem momentBound_restrict {n d k : ℕ} {X : Data n d} {I J : Finset (Fin n)}
    {μ : Vec d} {B : ℝ} (hJ : J.Nonempty) (hJI : J ⊆ I)
    (h : MomentBound X I μ (2 * k) B) :
    MomentBound X J μ (2 * k) (((I.card : ℝ) / J.card) * B) := by
  let a : ℝ := I.card
  let b : ℝ := J.card
  let Q (i : Fin n) := direction (X i - μ) ^ (2 * k)
  have ha : 0 < a := by dsimp [a]; exact_mod_cast (hJ.mono hJI).card_pos
  have hb : 0 < b := by dsimp [b]; exact_mod_cast hJ.card_pos
  have hsos : IsSumSq (∑ i ∈ I \ J, Q i) := by
    apply IsSumSq.sum
    intro i _
    dsimp [Q]
    rw [show 2 * k = k * 2 by omega, pow_mul]
    exact IsSumSq.sq _
  have hA := SoS.isSumSq_C_mul (div_nonneg ha.le hb.le) (momentBound_isSumSq h)
  have hB := SoS.isSumSq_C_mul (inv_nonneg.mpr hb.le) hsos
  apply momentBound_of_isSumSq
  convert hA.add hB using 1
  change C (a / b * B) * normPower d (2 * k) - C b⁻¹ * ∑ i ∈ J, Q i =
    C (a / b) * (C B * normPower d (2 * k) - C a⁻¹ * ∑ i ∈ I, Q i) +
      C b⁻¹ * ∑ i ∈ I \ J, Q i
  have hsum : (∑ i ∈ I, Q i) = (∑ i ∈ I \ J, Q i) + ∑ i ∈ J, Q i :=
    (Finset.sum_sdiff hJI).symm
  have hw : C (a / b) * (C a⁻¹ : Poly d) = C b⁻¹ := by
    rw [← map_mul]
    congr 1
    field_simp
  rw [hsum, mul_sub, ← mul_assoc (C (a / b)) (C a⁻¹), hw]
  simp only [map_mul]
  ring

/-- Remove points whose norm power exceeds one hundred times the dimension-scaled bound. -/
def subsampleTrim {n d : ℕ} (k : ℕ) (X : Data n d) (I : Finset (Fin n))
    (μ : Vec d) (B : ℝ) : Finset (Fin n) :=
  I.filter fun i ↦ ‖X i - μ‖ ^ (2 * k) ≤ 100 * (d : ℝ) ^ k * B

/-- Deterministic trimming in Lemma 11.52 retains at least 99 percent and a degree certificate
with exactly the required coefficient. -/
theorem subsampleTrim_properties {n d k : ℕ} {X : Data n d} {I : Finset (Fin n)}
    {μ : Vec d} {B : ℝ} (hI : I.Nonempty) (hd : 0 < d) (hk : 0 < k) (hB : 0 < B)
    (h : MomentBound X I μ (2 * k) B) :
    let J := subsampleTrim k X I μ B
    J ⊆ I ∧ (99 / 100 : ℝ) * (I.card : ℝ) ≤ J.card ∧
      (∀ i ∈ J, ‖subsampleTensorOuter k (X i - μ)‖ ≤ 100 * (d : ℝ) ^ k * B) ∧
      MomentBound X J μ (2 * k) ((100 / 99 : ℝ) * B) := by
  intro J
  let S := I \ J
  let q := (d : ℝ) ^ k * B
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hq : 0 < q := by dsimp [q]; positivity
  have hJI : J ⊆ I := filter_subset _ _
  have hn : (0 : ℝ) < I.card := by exact_mod_cast hI.card_pos
  have hcut : ∀ i ∈ S, 100 * q ≤ ‖X i - μ‖ ^ (2 * k) := by
    intro i hi
    obtain ⟨hiI, hnot⟩ := mem_sdiff.mp hi
    have hnot' : ¬ ‖X i - μ‖ ^ (2 * k) ≤ 100 * (d : ℝ) ^ k * B :=
      fun hh ↦ hnot (mem_filter.mpr ⟨hiI, hh⟩)
    have hgreat := (lt_of_not_ge hnot').le
    dsimp [q]
    linarith only [hgreat]
  have hbad : (S.card : ℝ) * (100 * q) ≤ q * I.card := calc
    _ = ∑ _i ∈ S, (100 * q) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, ‖X i - μ‖ ^ (2 * k) := sum_le_sum hcut
    _ ≤ ∑ i ∈ I, ‖X i - μ‖ ^ (2 * k) :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ ↦ by positivity)
    _ ≤ _ := subsample_norm_power_sum_le hI hk h
  have hS : (S.card : ℝ) ≤ (I.card : ℝ) / 100 := by
    apply le_of_mul_le_mul_right _ hq
    linarith only [hbad]
  have hsum : (S.card : ℝ) + (J.card : ℝ) = I.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hJI
  have hJ : (99 / 100 : ℝ) * (I.card : ℝ) ≤ J.card := by linarith
  have hj : (0 : ℝ) < J.card := by linarith
  have hJne : J.Nonempty := Finset.card_pos.mp (by exact_mod_cast hj)
  refine ⟨hJI, hJ, ?_, ?_⟩
  · intro i hi
    exact (subsampleTensorOuter_opNorm_le k (X i - μ)).trans (mem_filter.mp hi).2
  · apply momentBound_mono_coefficient _ (momentBound_restrict hJne hJI h)
    apply mul_le_mul_of_nonneg_right _ hB.le
    apply (div_le_iff₀ hj).mpr
    linarith


/-- Tensor empirical means preserve positive semidefiniteness. -/
theorem subsampleTensorMean_posSemidef {n d : ℕ} (k : ℕ) (X : Data n d)
    (I : Finset (Fin n)) (μ : Vec d) :
    (subsampleTensorMean k X I μ).PosSemidef := by
  unfold subsampleTensorMean
  exact (Matrix.posSemidef_sum _ fun i _ ↦ subsampleTensorOuter_posSemidef k _).smul
    (by positivity : 0 ≤ (I.card : ℝ)⁻¹)

private theorem subsamplePSD_opNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {B : ℝ} (hB : 0 ≤ B) (hPSD : A.PosSemidef)
    (hq : ∀ e, qf A e ≤ B * ∑ a, e a ^ 2) : ‖A‖ ≤ B := by
  let hA := hPSD.1
  have hEig (i : ι) : hA.eigenvalues i ≤ B := by
    let v := hA.eigenvectorBasis i
    have hform : hA.eigenvalues i = ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) A v⟫ := by
      rw [hA.eigenvalues_eq i, Matrix.inner_toEuclideanCLM]
      simp [v]
    rw [hform]
    have hb := hq v.ofLp
    rw [subsample_qf_eq_inner, ← EuclideanSpace.real_norm_sq_eq] at hb
    simpa [v, OrthonormalBasis.norm_eq_one] using hb
  conv_lhs => rw [hA.spectral_theorem]
  simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun i ↦ ?_
  simpa [RCLike.ofReal_real_eq_id, Real.norm_eq_abs, abs_of_nonneg (hPSD.eigenvalues_nonneg i)]
    using hEig i

/-- In degree two the certificate bounds the average matrix operator norm directly.
This is the smaller variance parameter required by the Bernstein case. -/
theorem subsampleTensorMean_quadratic_opNorm_le {n d : ℕ} {X : Data n d} {I : Finset (Fin n)}
    {μ : Vec d} {B : ℝ} (hB : 0 ≤ B) (hCert : MomentBound X I μ 2 B) :
    ‖subsampleTensorMean 1 X I μ‖ ≤ B := by
  apply subsamplePSD_opNorm_le hB (subsampleTensorMean_posSemidef 1 X I μ)
  intro e
  let v : Vec d := WithLp.toLp 2 (fun j ↦ e (fun _ ↦ j))
  have he : tens 1 (fun j ↦ v j) = e := by
    funext a
    have ha : a = fun _ ↦ a 0 := by funext j; fin_cases j; rfl
    change (∏ j : Fin 1, v (a j)) = e a
    rw [Fin.prod_univ_one]
    change e (fun _ ↦ a 0) = e a
    rw [← ha]
  have hV : ‖v‖ ^ (2 * 1) = ∑ a, e a ^ 2 := by
    rw [← he, sum_tens_sq, pow_one, EuclideanSpace.real_norm_sq_eq]
  have hh := ((momentBound_isSumSq hCert).map (eval (fun j ↦ v j))).nonneg
  change 0 ≤ eval (fun j ↦ v j) (C B * normPower d (2 * 1) - empiricalMoment X I μ (2 * 1)) at hh
  rw [map_sub, map_mul, eval_C, subsample_eval_normPower, hV, ← subsampleTensorMean_kernelPoly] at hh
  change 0 ≤ B * (∑ a, e a ^ 2) -
    eval (fun j ↦ v j) (kernelPoly 1 (fun a b ↦ subsampleTensorMean 1 X I μ a b)) at hh
  rw [eval_kernelPoly, he] at hh
  exact sub_nonneg.mp hh

end

end ListDecoding
