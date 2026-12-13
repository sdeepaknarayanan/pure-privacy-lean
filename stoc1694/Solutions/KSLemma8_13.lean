import Solutions.KSNearRankOne
import Solutions.KSSmoothEigen
import Solutions.KSRIPOperator

set_option autoImplicit false

/-!
# Lemma 8.13 ("Smooth eigenvector")

This file assembles Lemma 8.13 of submission 1694 (printed p.74) from the near-rank-one
spectral bounds in `Solutions.KSNearRankOne`, the calculus theorem
`smooth_oriented_topEigenvector` in `Solutions.KSSmoothEigen`, and the deterministic
rank-two RIP bounds in `Solutions.KSRIPOperator`.

Let `A` satisfy rank-two RIP with constant `δ ≤ r`, where `0 < r ≤ 1/2000`, let `w` be a unit
vector and put `z_G = A(w wᵀ)`. On the open ball of radius `2r` about `z_G` the decoded matrix
`A* z` is within `(3 + 1/1000) r ≤ 1/100` of `w wᵀ` in operator norm, so its top eigengap
exceeds `0.99` there and the oriented unit top eigenvector `u(z)` is a `C²` function of `z`.
On the closed ball `B_G` of radius `r` the sharper distance `δ + √(1 + δ) r ≤ (2 + 1/1000) r`
gives `‖u(z) - w‖ < 3r`. The derivative bounds `‖Du(z)[v]‖ ≤ 2‖v‖` and
`‖D(Du(·)[v])(z)[v]‖ ≤ 6 (1 + δ) ‖v‖²` follow from `‖A* v‖ ≤ √(1 + δ) ‖v‖`.
The signal bound (8.28) follows from `‖u(z) - w‖ < 3r`.

## Main statements

* `adjointFamily`: the continuous linear family `z ↦ A* z` of self-adjoint operators.
* `lemma8_13`: Lemma 8.13.
* `lemma8_13_signal`: Lemma 8.13 together with the signal bound (8.28).
-/

open scoped RealInnerProductSpace
open KS1694RIP

namespace PurePrivacy1694.KSEigen

section Family

variable {n m : ℕ}

/-- The symmetric adjoint as a linear map of the sketch. -/
private noncomputable def symAdjLin
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun := symmetricAdjoint A
  map_add' q q' := by
    ext i j
    simp only [symmetricAdjoint, map_add, Matrix.add_apply, PiLp.add_apply]
    ring
  map_smul' c q := by
    ext i j
    simp only [symmetricAdjoint, map_smul, Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

/-- The decoded operator `z ↦ A* z` as a continuous linear family of operators on `ℝⁿ`. -/
noncomputable def adjointFamily
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
        ≃ₗ[ℝ] _).toLinearMap ∘ₗ
      (Matrix.toEuclideanLin : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] _).toLinearMap ∘ₗ symAdjLin A)

/-- The family `adjointFamily A` evaluated at `z` is the operator of the matrix `A* z`. -/
theorem adjointFamily_apply
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin m)) :
    adjointFamily A z = (symmetricAdjoint A z).toEuclideanLin.toContinuousLinearMap :=
  rfl

/-- On vectors, `adjointFamily A z` acts as the matrix `A* z`. -/
theorem adjointFamily_apply_apply
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    adjointFamily A z x = (symmetricAdjoint A z).toEuclideanLin x :=
  rfl

/-- Every operator `adjointFamily A z` is self-adjoint. -/
theorem adjointFamily_isSelfAdjoint
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin m)) : IsSelfAdjoint (adjointFamily A z) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric, adjointFamily_apply,
    LinearMap.coe_toContinuousLinearMap]
  exact Matrix.isSymmetric_toEuclideanLin_iff.mpr (symmetricAdjoint_hermitian A z)

end Family

section Helpers

variable {n : ℕ}

/-- The projector `w wᵀ` is positive semidefinite. -/
private theorem projector_posSemidef (w : EuclideanSpace ℝ (Fin n)) :
    (projector w).PosSemidef := by
  have h := Matrix.posSemidef_vecMulVec_self_star (R := ℝ) (fun i => w i)
  rwa [star_trivial] at h

/-- The projector of a unit vector has trace one. -/
private theorem projector_trace (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖ = 1) :
    (projector w).trace = 1 := by
  have h : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw]; norm_num
  rw [← h]
  simp only [projector, Matrix.trace_vecMulVec, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial]

/-- The operator of the matrix `w wᵀ` is `rankOne w w`. -/
private theorem projector_toCLM (w : EuclideanSpace ℝ (Fin n)) :
    (projector w).toEuclideanLin.toContinuousLinearMap = InnerProductSpace.rankOne ℝ w w := by
  ext1 v
  rw [InnerProductSpace.rankOne_apply, LinearMap.coe_toContinuousLinearMap']
  exact projector_action w v

/-- Rayleigh bound from the gap hypothesis. -/
private lemma rayleigh_le_of_gap {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : V →L[ℝ] V) (hB : ∀ a b, ⟪B a, b⟫ = ⟪a, B b⟫)
    {x : V} {μ g : ℝ} (hg : 0 ≤ g) (hx : ‖x‖ = 1) (hBx : B x = μ • x)
    (hgap : ∀ y, ⟪y, x⟫ = 0 → ⟪y, B y⟫ ≤ (μ - g) * ‖y‖ ^ 2) (y : V) :
    ⟪y, B y⟫ ≤ μ * ‖y‖ ^ 2 := by
  have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  set a := ⟪x, y⟫ with ha
  set p := y - a • x with hp
  have hpx : ⟪p, x⟫ = 0 := by
    rw [hp, inner_sub_left, real_inner_smul_left, hxx, real_inner_comm]; ring
  have hy : y = p + a • x := by rw [hp]; abel
  have hxBp : ⟪x, B p⟫ = 0 := by
    rw [← hB, hBx, real_inner_smul_left, real_inner_comm, hpx]; ring
  have hgp := hgap p hpx
  have hpp : 0 ≤ ‖p‖ ^ 2 := sq_nonneg _
  have e1 : ⟪y, B y⟫ = ⟪p, B p⟫ + a ^ 2 * μ := by
    rw [hy, map_add, map_smul, hBx]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hpx, hxBp, hxx]
    ring
  have hxp : ⟪x, p⟫ = 0 := by rw [real_inner_comm]; exact hpx
  have e2 : ‖y‖ ^ 2 = ‖p‖ ^ 2 + a ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hy]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hpx, hxx, hxp]
    ring
  rw [e1, e2]
  nlinarith

/-- The quadratic form at a unit vector `w` of an operator within `ε` of `rankOne w w` is at
least `1 - ε`. -/
private lemma form_ge_of_close (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖ = 1) {ε : ℝ}
    (hclose : ‖B - InnerProductSpace.rankOne ℝ w w‖ ≤ ε) : 1 - ε ≤ ⟪w, B w⟫ := by
  have hww : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw]; norm_num
  have heq : ⟪w, B w⟫ = ⟪w, (B - InnerProductSpace.rankOne ℝ w w) w⟫ + 1 := by
    rw [sub_apply, InnerProductSpace.rankOne_apply, inner_sub_right,
      real_inner_smul_right, hww]
    ring
  have hle : |⟪w, (B - InnerProductSpace.rankOne ℝ w w) w⟫| ≤ ε :=
    calc |⟪w, (B - InnerProductSpace.rankOne ℝ w w) w⟫|
        ≤ ‖w‖ * ‖(B - InnerProductSpace.rankOne ℝ w w) w‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖w‖ * (‖B - InnerProductSpace.rankOne ℝ w w‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ ε := by rw [hw, one_mul, mul_one]; exact hclose
  rw [heq]
  linarith [(abs_le.mp hle).1]

/-- A vector within `ρ` of `w` has inner product at least `|⟪w, v⟫| - ρ` with the sign-corrected
unit vector `s • v`. -/
private lemma signal_of_dist (w v x : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1) {s ρ : ℝ}
    (hs1 : |s| = 1) (hs : s * ⟪w, v⟫ = |⟪w, v⟫|) (hd : ‖x - w‖ < ρ) :
    |⟪w, v⟫| - ρ ≤ ⟪x, s • v⟫ := by
  have heq : ⟪x, s • v⟫ = s * ⟪w, v⟫ + s * ⟪x - w, v⟫ := by
    rw [real_inner_smul_right, inner_sub_left]; ring
  have hle : |s * ⟪x - w, v⟫| ≤ ρ := by
    rw [abs_mul, hs1, one_mul]
    calc |⟪x - w, v⟫| ≤ ‖x - w‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ ρ := by rw [hv, mul_one]; exact hd.le
  rw [heq, hs]
  linarith [(abs_le.mp hle).1]

end Helpers

/-- **Lemma 8.13** (printed p.74): for `δ ≤ r ≤ 1/2000`, the oriented unit top eigenvector of
`A* z` is a `C²` function on the ball of radius `2r` about `z_G = A(w wᵀ)`, and on the closed ball
`B_G` of radius `r` it is within `3r` of `w`, has eigengap at least `0.99`, and satisfies
`‖Du(z)[v]‖ ≤ 2‖v‖` and `‖D²u(z)[v, v]‖ ≤ 6 (1 + δ) ‖v‖²`. -/
theorem lemma8_13 {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {δ r : ℝ} (hδ0 : 0 ≤ δ) (hδr : δ ≤ r) (hr0 : 0 < r) (hr : r ≤ 1 / 2000)
    (hRIP : KS1694RIP.RankTwoRIP A.toLinearMap δ)
    (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖ = 1) :
    ∃ u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ 2 u (Metric.ball (A (flat (projector w))) (2 * r)) ∧
      ∀ z ∈ Metric.closedBall (A (flat (projector w))) r,
        ‖u z‖ = 1 ∧ 0 < ⟪w, u z⟫ ∧ ‖u z - w‖ < 3 * r ∧
        (∃ μ : ℝ, (symmetricAdjoint A z).toEuclideanLin (u z) = μ • u z ∧
          (∀ i, (symmetricAdjoint_hermitian A z).eigenvalues i ≤ μ) ∧
          ∀ x, ⟪x, u z⟫ = 0 →
            ⟪x, (symmetricAdjoint A z).toEuclideanLin x⟫ ≤ (μ - 99 / 100) * ‖x‖ ^ 2) ∧
        ∀ v, ‖fderiv ℝ u z v‖ ≤ 2 * ‖v‖ ∧
          ‖fderiv ℝ (fun z' => fderiv ℝ u z' v) z v‖ ≤ 6 * (1 + δ) * ‖v‖ ^ 2 := by
  set zG := A (flat (projector w)) with hzG
  have hX := projector_posSemidef w
  have htr := projector_trace w hw
  have hsq : Real.sqrt (1 + δ) ≤ 1 + δ := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  -- operator-norm distance from `w wᵀ` on a ball of radius `ρ`
  have hclose : ∀ z ρ, 0 ≤ ρ → ‖z - zG‖ ≤ ρ →
      ‖(symmetricAdjoint A z).toEuclideanLin.toContinuousLinearMap -
        InnerProductSpace.rankOne ℝ w w‖ ≤ δ + Real.sqrt (1 + δ) * ρ := by
    intro z ρ hρ hz
    have h := decoded_psd_error A δ ρ hδ0 hρ hRIP (projector w) hX htr z hz
    rwa [map_sub, map_sub, projector_toCLM] at h
  -- the uniform bound `c` on the ball of radius `2r`
  set c := (3 + 1 / 1000) * r with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 / 100 := by rw [hc]; linarith
  have hcU : ∀ z ∈ Metric.ball zG (2 * r),
      ‖(symmetricAdjoint A z).toEuclideanLin.toContinuousLinearMap -
        InnerProductSpace.rankOne ℝ w w‖ ≤ c := by
    intro z hz
    have hz' : ‖z - zG‖ ≤ 2 * r := (mem_ball_iff_norm.mp hz).le
    refine (hclose z (2 * r) (by linarith) hz').trans ?_
    have h2 : Real.sqrt (1 + δ) * (2 * r) ≤ (1 + δ) * (2 * r) :=
      mul_le_mul_of_nonneg_right hsq (by linarith)
    rw [hc]
    nlinarith
  -- the gap hypothesis of the calculus theorem, with `g = 99/100`
  have hgapU : ∀ z ∈ Metric.ball zG (2 * r), ∃ (x : EuclideanSpace ℝ (Fin n)) (μ : ℝ),
      ‖x‖ = 1 ∧ ⟪w, x⟫ ≠ 0 ∧ adjointFamily A z x = μ • x ∧
      ∀ y, ⟪y, x⟫ = 0 → ⟪y, adjointFamily A z y⟫ ≤ (μ - 99 / 100) * ‖y‖ ^ 2 := by
    intro z hz
    obtain ⟨x, μ, hx, hpos, heig, hμ, -, -⟩ :=
      nearRankOne_topEigenvector _ (symmetricAdjoint_hermitian A z) w hw hc0 hc1 (hcU z hz)
    refine ⟨x, μ, hx, hpos.ne', heig, fun y hy => ?_⟩
    have h := nearRankOne_eigengap _ (symmetricAdjoint_hermitian A z) w hw hc0 hc1 (hcU z hz)
      x μ hx heig hμ y hy
    calc ⟪y, adjointFamily A z y⟫ = ⟪y, (symmetricAdjoint A z).toEuclideanLin y⟫ := rfl
      _ ≤ (μ - (1 - 2 * c)) * ‖y‖ ^ 2 := h
      _ ≤ (μ - 99 / 100) * ‖y‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  obtain ⟨u, hcd, hu⟩ := smooth_oriented_topEigenvector (adjointFamily A)
    (adjointFamily_isSelfAdjoint A) w (Metric.ball zG (2 * r)) Metric.isOpen_ball
    (by norm_num) hgapU
  refine ⟨u, hcd, fun z hz => ?_⟩
  have hzU : z ∈ Metric.ball zG (2 * r) :=
    Metric.closedBall_subset_ball (by linarith) hz
  obtain ⟨hn, hpos, ⟨μ, heig, hgap⟩, hder⟩ := hu z hzU
  set M := symmetricAdjoint A z with hM
  have hMh : M.IsHermitian := symmetricAdjoint_hermitian A z
  have heigM : M.toEuclideanLin (u z) = μ • u z := heig
  -- the sharper distance `ε₁` on the closed ball of radius `r`
  set ε₁ := δ + Real.sqrt (1 + δ) * r with hε₁
  have h1 : ‖M.toEuclideanLin.toContinuousLinearMap - InnerProductSpace.rankOne ℝ w w‖ ≤ ε₁ :=
    hclose z r hr0.le (mem_closedBall_iff_norm.mp hz)
  have hε₁0 : 0 ≤ ε₁ := by positivity
  have hε₁r : ε₁ ≤ (2 + 1 / 1000) * r := by
    have h2 : Real.sqrt (1 + δ) * r ≤ (1 + δ) * r := mul_le_mul_of_nonneg_right hsq hr0.le
    rw [hε₁]
    nlinarith
  have hε₁1 : ε₁ ≤ 1 / 100 := by linarith
  -- the eigenvalue of `u z` is at least the Rayleigh quotient at `w`, hence at least `1 - ε₁`
  have hμ : 1 - ε₁ ≤ μ := by
    have hsym : ∀ a b, ⟪adjointFamily A z a, b⟫ = ⟪a, adjointFamily A z b⟫ :=
      fun a b => (adjointFamily_isSelfAdjoint A z).isSymmetric a b
    have hray := rayleigh_le_of_gap (adjointFamily A z) hsym (g := 99 / 100) (by norm_num) hn
      heig hgap w
    have hform := form_ge_of_close (adjointFamily A z) w hw h1
    rw [hw, one_pow, mul_one] at hray
    linarith
  obtain ⟨u₁, μ₁, hu₁, hpos₁, heig₁, hμ₁, -, hdist₁⟩ :=
    nearRankOne_topEigenvector M hMh w hw hε₁0 hε₁1 h1
  have heq : u z = u₁ :=
    nearRankOne_unique M hMh w hw hε₁0 hε₁1 h1 u₁ (u z) μ₁ μ
      ⟨hu₁, hpos₁, heig₁, hμ₁⟩ ⟨hn, hpos, heigM, hμ⟩
  have hdist : ‖u z - w‖ < 3 * r := by
    rw [heq]
    exact hdist₁.trans_lt (sqrt_two_mul_div_lt_three hr0 hr hε₁0 hε₁r)
  have htop : ∀ i, hMh.eigenvalues i ≤ μ :=
    nearRankOne_eigenvalue_le M hMh w hw hε₁0 hε₁1 h1 (u z) μ hn heigM hμ
  refine ⟨hn, hpos, hdist, ⟨μ, heigM, htop, fun x hx => hgap x hx⟩, fun v => ?_⟩
  -- derivative bounds from `‖A* v‖ ≤ √(1 + δ) ‖v‖`
  have hTv : ‖adjointFamily A v‖ ≤ Real.sqrt (1 + δ) * ‖v‖ :=
    adjoint_operator_norm A δ hδ0 hRIP v
  have hT1 : ‖adjointFamily A v‖ ≤ (1 + δ) * ‖v‖ :=
    hTv.trans (mul_le_mul_of_nonneg_right hsq (norm_nonneg _))
  have hT2 : ‖adjointFamily A v‖ ^ 2 ≤ (1 + δ) * ‖v‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hTv 2
    rwa [mul_pow, Real.sq_sqrt (by linarith)] at h
  have hs17 : Real.sqrt 17 < 5 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg _
  constructor
  · calc ‖fderiv ℝ u z v‖ ≤ ‖adjointFamily A v‖ / (99 / 100) := (hder v).1
      _ ≤ (1 + δ) * ‖v‖ / (99 / 100) := by gcongr
      _ ≤ 2 * ‖v‖ := by
          rw [div_le_iff₀ (by norm_num)]
          nlinarith [mul_nonneg hδ0 hv0]
  · have hX0 : 0 ≤ (1 + δ) * ‖v‖ ^ 2 := by positivity
    calc ‖fderiv ℝ (fun z' => fderiv ℝ u z' v) z v‖
        ≤ Real.sqrt 17 * ‖adjointFamily A v‖ ^ 2 / (99 / 100) ^ 2 := (hder v).2
      _ ≤ Real.sqrt 17 * ((1 + δ) * ‖v‖ ^ 2) / (99 / 100) ^ 2 := by gcongr
      _ ≤ 6 * (1 + δ) * ‖v‖ ^ 2 := by
          rw [div_le_iff₀ (by norm_num)]
          nlinarith [mul_le_mul_of_nonneg_right hs17.le hX0]

/-- **Lemma 8.13 with the signal bound (8.28)**: the eigenvector `u` of Lemma 8.13 also satisfies
`⟪u(z), s v*⟫ ≥ a - 3r` on `B_G` for every unit `v*` with `|⟪w, v*⟫| ≥ a`, where `s ∈ {1, -1}`
is a sign of `⟪w, v*⟫`. -/
theorem lemma8_13_signal {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {δ r : ℝ} (hδ0 : 0 ≤ δ) (hδr : δ ≤ r) (hr0 : 0 < r) (hr : r ≤ 1 / 2000)
    (hRIP : KS1694RIP.RankTwoRIP A.toLinearMap δ)
    (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖ = 1) :
    ∃ u : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n),
      ContDiffOn ℝ 2 u (Metric.ball (A (flat (projector w))) (2 * r)) ∧
      (∀ z ∈ Metric.closedBall (A (flat (projector w))) r,
        ‖u z‖ = 1 ∧ 0 < ⟪w, u z⟫ ∧ ‖u z - w‖ < 3 * r ∧
        (∃ μ : ℝ, (symmetricAdjoint A z).toEuclideanLin (u z) = μ • u z ∧
          (∀ i, (symmetricAdjoint_hermitian A z).eigenvalues i ≤ μ) ∧
          ∀ x, ⟪x, u z⟫ = 0 →
            ⟪x, (symmetricAdjoint A z).toEuclideanLin x⟫ ≤ (μ - 99 / 100) * ‖x‖ ^ 2) ∧
        ∀ v, ‖fderiv ℝ u z v‖ ≤ 2 * ‖v‖ ∧
          ‖fderiv ℝ (fun z' => fderiv ℝ u z' v) z v‖ ≤ 6 * (1 + δ) * ‖v‖ ^ 2) ∧
      ∀ vstar : EuclideanSpace ℝ (Fin n), ‖vstar‖ = 1 → ∀ a : ℝ, a ≤ |⟪w, vstar⟫| →
        ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s * ⟪w, vstar⟫ = |⟪w, vstar⟫| ∧
          ∀ z ∈ Metric.closedBall (A (flat (projector w))) r, a - 3 * r ≤ ⟪u z, s • vstar⟫ := by
  obtain ⟨u, hcd, hu⟩ := lemma8_13 A hδ0 hδr hr0 hr hRIP w hw
  refine ⟨u, hcd, hu, fun vstar hv a ha => ?_⟩
  rcases le_or_gt 0 ⟪w, vstar⟫ with h0 | h0
  · refine ⟨1, Or.inl rfl, by rw [one_mul, abs_of_nonneg h0], fun z hz => ?_⟩
    have h := signal_of_dist w vstar (u z) hv (s := 1) (by norm_num)
      (by rw [one_mul, abs_of_nonneg h0]) (hu z hz).2.2.1
    linarith
  · refine ⟨-1, Or.inr rfl, by rw [abs_of_neg h0]; ring, fun z hz => ?_⟩
    have h := signal_of_dist w vstar (u z) hv (s := -1) (by norm_num)
      (by rw [abs_of_neg h0]; ring) (hu z hz).2.2.1
    linarith

end PurePrivacy1694.KSEigen
