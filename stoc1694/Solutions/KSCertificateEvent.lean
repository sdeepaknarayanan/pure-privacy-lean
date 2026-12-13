import Solutions.KSCertificateAlgebra
import Solutions.KSInertia
import Solutions.KSPivot

set_option autoImplicit false

/-!
# The certificate holds on every good graph

Source: STOC 2027 submission 1694, proof of Proposition 8.5 (printed p.70).

This file is deterministic. It shows that the two certificate properties of
`Q_G` follow, graph by graph, from three properties of the graph: the filtered
Bethe-Hessian has at most two positive eigenvalues, the walk witness is
large, and the cross term is small.

* `certQ_posIndexLE_one`: at most one positive eigenvalue for `Q_G`, from at
  most two for `H_G` and the pivot bound. This is the Schur-elimination and
  congruence argument of the paper.
* `certificate_on_good_graph`: the complete deterministic statement. The
  exponent `k` comes from Lemma 8.9 and depends only on `B, ℓ, t, η_w`.
-/

open scoped BigOperators
open PurePrivacy1694.KSMain

namespace PurePrivacy1694.KSCert

variable {n : ℕ}

/-- **Eigenvalue count.** If `H_G` has at most two positive eigenvalues and the
pivot bound `n K₀ / k ≤ h_Gᵀ H_G h_G` holds, then every subspace on which the
quadratic form of `Q_G` is positive definite has dimension at most one. -/
theorem certQ_posIndexLE_one (B ℓ k : ℕ) (t K₀ s₀ : ℝ) (hK₀ : 0 < K₀) (hk : 1 ≤ k)
    (hs₀ : 0 ≤ s₀) (hn : 0 < n) (G : Graph n)
    (hpos : positiveEigenvalues (filteredBetheHessian B t G) ≤ 2)
    (hpivot : (n : ℝ) * K₀ / k ≤ certForm B k t K₀ G) :
    PosIndexLE (certQ B ℓ k t K₀ s₀ G) 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hc : 0 < (n : ℝ) * K₀ / k := by positivity
  have hhalf : (n : ℝ) * K₀ / (2 * k) ≤ (n : ℝ) * K₀ / k :=
    div_le_div_of_nonneg_left (by positivity) hk0 (by linarith)
  have hq : 0 < quadForm (filteredBetheHessian B t G) (certPivot B k t K₀ G) := by
    rw [← certForm_eq_quadForm]
    exact hc.trans_le hpivot
  rw [certQ_eq_of_floor_inactive B ℓ k t K₀ s₀ G (hhalf.trans hpivot)]
  have hH : PosIndexLE (filteredBetheHessian B t G) (1 + 1) :=
    posIndexLE_of_positiveEigenvalues (filteredBetheHessian_isSymm B t G) hpos
  exact ((hH.rankOne_sub (filteredBetheHessian_isSymm B t G) _ hq).conj
    (walkMatrix_isSymm B ℓ G)).sub_smul_one hs₀

/-! ## Applying Lemma 8.9 -/

/-- The row bound `K₀ = |t| B + 1 + t² (B + 1)` of the filtered Bethe-Hessian. -/
noncomputable def certK₀ (B : ℕ) (t : ℝ) : ℝ := |t| * B + 1 + t ^ 2 * (B + 1)

theorem certK₀_pos (B : ℕ) (t : ℝ) : 0 < certK₀ B t := by
  unfold certK₀
  positivity

theorem quadForm_smul (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (x : Fin n → ℝ) :
    quadForm M (c • x) = c ^ 2 * quadForm M x := by
  unfold quadForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- `xᵀ (W M W) x = (W x)ᵀ M (W x)` for symmetric `W`. -/
theorem quadForm_conj_of_isSymm {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quadForm (W * M * W) x = quadForm M (W.mulVec x) := by
  rw [quadForm_eq_dotProduct, quadForm_eq_dotProduct, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have h : Matrix.vecMul x W = W.mulVec x := by
    rw [← Matrix.mulVec_transpose, hW.eq]
  rw [h]

/-- Off the diagonal, `H_G` is `t` times the truncated adjacency matrix. -/
theorem filteredBetheHessian_offDiag (B : ℕ) (t : ℝ) (G : Graph n) {i j : Fin n} (hij : i ≠ j) :
    filteredBetheHessian B t G i j = t * truncAdjMatrix B G i j := by
  unfold filteredBetheHessian retainedDegrees
  simp [Matrix.sub_apply, Matrix.smul_apply, hij]

/-- **The certificate on a good graph.** Fix `B, ℓ`, `t ≥ 0` and `η_w > 0`, and
let `K₀ = certK₀ B t`. There is `k ≥ 1`, depending only on these, such that on
every graph with at least one vertex: if `H_G` has at most two positive
eigenvalues, the normalized walk witness at the labelling `x` is at least
`η_w`, and the normalized cross term is at most `δ` in absolute value, then
`Q_G` has positive index at most one and its normalized planted quadratic
form is at least `η_w − k δ² / K₀ − s₀`. -/
theorem certificate_on_good_graph (B ℓ : ℕ) (t ηw : ℝ) (ht : 0 ≤ t) (hηw : 0 < ηw) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ (s₀ δ : ℝ), 0 ≤ s₀ →
      ∀ (n : ℕ) (_ : 0 < n) (G : Graph n) (x : Label n),
        positiveEigenvalues (filteredBetheHessian B t G) ≤ 2 →
        ηw ≤ (1 / (n : ℝ)) * signQuadForm
          (walkMatrix B ℓ G * filteredBetheHessian B t G * walkMatrix B ℓ G) x →
        |(1 / (n : ℝ)) * ∑ i, sign (x i) * certVec B ℓ k t (certK₀ B t) G i| ≤ δ →
        PosIndexLE (certQ B ℓ k t (certK₀ B t) s₀ G) 1 ∧
        ηw - k * δ ^ 2 / certK₀ B t - s₀ ≤
          (1 / (n : ℝ)) * signQuadForm (certQ B ℓ k t (certK₀ B t) s₀ G) x := by
  have hRw : (0 : ℝ) < (B : ℝ) ^ ℓ + 1 := by positivity
  obtain ⟨k, hk, hpiv⟩ :=
    positive_polynomial_pivot (certK₀ B t) ((B : ℝ) ^ ℓ + 1) ηw (certK₀_pos B t) hRw hηw
  refine ⟨k, hk, ?_⟩
  intro s₀ δ hs₀ n hn G x hpos hwit hcross
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  -- the vector `r = W v*` with `v* = x / √n`
  set s : Fin n → ℝ := fun i => sign (x i) with hs
  set r : Fin n → ℝ := (1 / Real.sqrt n) • (walkMatrix B ℓ G).mulVec s with hr
  have hsabs : ∀ i, |s i| = 1 := by
    intro i
    simp only [hs]
    unfold sign
    split_ifs <;> norm_num
  have hWrow := (walkMatrix_localBounds (n := n) B ℓ (truncAdjMatrix_localBounds B)).row G
  have hrbound : ∀ i, |r i| ≤ ((B : ℝ) ^ ℓ + 1) / Real.sqrt n := by
    intro i
    have h1 : |(walkMatrix B ℓ G).mulVec s i| ≤ (B : ℝ) ^ ℓ := by
      calc |(walkMatrix B ℓ G).mulVec s i|
          = |∑ j, walkMatrix B ℓ G i j * s j| := rfl
        _ ≤ ∑ j, |walkMatrix B ℓ G i j * s j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |walkMatrix B ℓ G i j| :=
            Finset.sum_congr rfl fun j _ => by rw [abs_mul, hsabs j, mul_one]
        _ ≤ (B : ℝ) ^ ℓ := hWrow i
    have h2 : |r i| = |(walkMatrix B ℓ G).mulVec s i| / Real.sqrt n := by
      simp only [hr, Pi.smul_apply, smul_eq_mul]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt n)]
      ring
    rw [h2]
    exact div_le_div_of_nonneg_right (h1.trans (by linarith)) hsqrt.le
  have hrform : quadForm (filteredBetheHessian B t G) r =
      (1 / (n : ℝ)) * signQuadForm
        (walkMatrix B ℓ G * filteredBetheHessian B t G * walkMatrix B ℓ G) x := by
    rw [hr, quadForm_smul, signQuadForm_eq, quadForm_conj_of_isSymm (walkMatrix_isSymm B ℓ G)]
    congr 1
    rw [div_pow, one_pow, Real.sq_sqrt hn0.le]
  have hoff : ∀ i j, i ≠ j → 0 ≤ filteredBetheHessian B t G i j := by
    intro i j hij
    rw [filteredBetheHessian_offDiag B t G hij]
    exact mul_nonneg ht (truncAdjMatrix_nonneg B G i j)
  have hrowH : ∀ i, ∑ j, |filteredBetheHessian B t G i j| ≤ certK₀ B t :=
    (filteredBetheHessian_localBounds (n := n) B t).row G
  have hp := hpiv n (filteredBetheHessian B t G) r (filteredBetheHessian_isSymm B t G)
    hoff hrowH hrbound (hrform ▸ hwit)
  have hpivot : (n : ℝ) * certK₀ B t / k ≤ certForm B k t (certK₀ B t) G := by
    rw [certForm_eq_quadForm]
    exact hp.1
  exact ⟨certQ_posIndexLE_one B ℓ k t (certK₀ B t) s₀ (certK₀_pos B t) hk hs₀ hn G hpos hpivot,
    signQuadForm_certQ_ge B ℓ k t (certK₀ B t) s₀ ηw δ (certK₀_pos B t) hk hn G x hpivot hwit
      hcross⟩

end PurePrivacy1694.KSCert
