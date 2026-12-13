import Solutions.KSPoweredComparison
import Solutions.KSFiniteRepair
import Solutions.KSLemma8_13
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Powered-law comparisons and domination (WP-F of the Theorem 8.1 formalization)

Submission 1694, Section 8.2 and Appendix A.4.7 (TeX at commit `eb5d2df`); page numbers are
printed page numbers of the submitted PDF.

* **Lemma 8.15** (printed p.77), privacy of the symmetrized powered law `p^sym`:
  `lemma8_15_abstract` (any convex measurable localization balls, for instance the rational balls
  of Lemma A.26, and any `t` dominating the tail factor (8.41)), `lemma8_15` (the paper's
  `t_n = 2e^{2c}e^{-9n/2}`), `lemma8_15_normalized` (output normalizers derived, not assumed).
  The connectedness step is `chart_sign_alignment`, the aligned comparison (8.42) is
  `aligned_component_comparison`.
* **Lemma 8.16** (printed p.78), localization of the powered comparison law:
  `lemma8_16_abstract`, `lemma8_16` (`θ_n = 2e^{-9n/2}`).
* **Lemma 8.21** (printed p.82), pointwise Gaussian envelope of `p_G^{B_R}`: `lemma8_21_density`.
* The comparison law (8.45) needs a top eigenvector with a fixed tie rule on every map outcome:
  `topEigvec` (normalized projection onto the top eigenspace of the first standard basis vector
  not orthogonal to it), `topEigvec_spec`, `measurable_topEigenvector`,
  `measurable_topEigvec_sketch` (every sketch, including RIP failures), and
  `fullLaw_eq_poweredGaussianLaw` (the law is that of a Gibbs latent draw, its signed decoding
  and Gaussian noise).
* **(A.54)** (printed p.247), `P̄_G ≤ K_n V_n`, `K_n = 4e^{b_σ n + 2ξ}`:
  `comparison_density_envelope` (one RIP sketch, density level) and `comparison_envelope`
  (averaged over RIP sketches and rounded), with `reference_cutoff` (`V_{0,n} ≤ 2V_n`).
* **(A.55)–(A.56)** (printed pp.247–248), `P'_G ≤ R_{2,n} U_{2,n}` with
  `1 ≤ R_{2,n} ≤ 5e^{b_σ n + 2ξ}`: `outer_domination`, `outer_domination_event`,
  `outer_domination_measure`, `outer_domination_labels`.

Conventions. The latent space carries a base measure `ν` and the unnormalized Gibbs weight
`e^{s}` (in the paper `s = nβF_G`). Gaussian kernels are `gaussianKernel κ y v =
exp(-κ‖y - v‖²/2)` with `κ = n/σ²`; the omitted constant `(n/2πσ²)^{n/2}` cancels after
powering and normalization. A component index `b : Bool` stands for the orientation
`bsign b = ±1`. Output laws are normalized densities with respect to a finite output measure
`μ` carried by the ball of radius `R` (in the application, Lebesgue measure on `B_R`).

Inputs taken as hypotheses: the Gibbs tail outside the localization balls (Lemmas 8.12/A.26),
the gapped top-eigenvector property and continuity of the charts (Lemmas 8.13/A.26; see
`gapped_of_lemma8_13`), the cached-density comparison (A.42) of Lemma A.29, the representation of
the rounded comparison and reference laws, and the total-variation bound (A.50).
-/

set_option autoImplicit false

namespace PurePrivacy1694.KSCompare

open MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace BigOperators

noncomputable section

/-! ## Top eigenvectors -/

section Eigen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `u` is a unit eigenvector of `T` whose eigenvalue exceeds the quadratic form of `T` on the
orthogonal complement of `u` by at least `g` (the form produced by Lemma 8.13, `g = 99/100`). -/
def IsGappedTopEigvec (T : E →L[ℝ] E) (g : ℝ) (u : E) : Prop :=
  ‖u‖ = 1 ∧ ∃ μ : ℝ, T u = μ • u ∧ ∀ x, ⟪x, u⟫ = 0 → ⟪x, T x⟫ ≤ (μ - g) * ‖x‖ ^ 2

/-- `v` is a unit eigenvector of `T` whose eigenvalue dominates the quadratic form of `T`. -/
def IsTopEigvec (T : E →L[ℝ] E) (v : E) : Prop :=
  ‖v‖ = 1 ∧ ∃ μ : ℝ, T v = μ • v ∧ ∀ x, ⟪x, T x⟫ ≤ μ * ‖x‖ ^ 2

/-- Decomposition of a vector along a unit eigenvector of a symmetric operator. -/
private lemma quad_decomp (T : E →L[ℝ] E) (hT : (T : E →ₗ[ℝ] E).IsSymmetric) {u : E} {μ : ℝ}
    (hu : ‖u‖ = 1) (hTu : T u = μ • u) (y : E) :
    ⟪y - ⟪u, y⟫ • u, u⟫ = 0 ∧
      ‖y‖ ^ 2 = ⟪u, y⟫ ^ 2 + ‖y - ⟪u, y⟫ • u‖ ^ 2 ∧
      ⟪y, T y⟫ = ⟪u, y⟫ ^ 2 * μ + ⟪y - ⟪u, y⟫ • u, T (y - ⟪u, y⟫ • u)⟫ := by
  set a := ⟪u, y⟫ with ha
  set x := y - a • u with hx
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hxu : ⟪x, u⟫ = 0 := by
    rw [hx, inner_sub_left, real_inner_smul_left, huu, real_inner_comm, ← ha]; ring
  have hux : ⟪u, x⟫ = 0 := by rw [real_inner_comm]; exact hxu
  have hy : y = a • u + x := by rw [hx]; abel
  have hsym : ⟪u, T x⟫ = 0 := by
    have h := hT u x
    simp only [ContinuousLinearMap.coe_coe] at h
    rw [← h, hTu, real_inner_smul_left, hux, mul_zero]
  have hTxu : ⟪x, T u⟫ = 0 := by rw [hTu, real_inner_smul_right, hxu, mul_zero]
  refine ⟨hxu, ?_, ?_⟩
  · conv_lhs => rw [hy]
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      huu, hux, hxu]
    ring
  · conv_lhs => rw [hy]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hsym, hTxu]
    rw [hTu, real_inner_smul_right, huu]
    ring

/-- A gapped top eigenvector is a top eigenvector. -/
theorem IsGappedTopEigvec.isTopEigvec {T : E →L[ℝ] E} (hT : (T : E →ₗ[ℝ] E).IsSymmetric)
    {g : ℝ} (hg : 0 ≤ g) {u : E} (hu : IsGappedTopEigvec T g u) : IsTopEigvec T u := by
  obtain ⟨hu1, μ, hTu, hgap⟩ := hu
  refine ⟨hu1, μ, hTu, fun y => ?_⟩
  obtain ⟨hxu, hnorm, hquad⟩ := quad_decomp T hT hu1 hTu y
  have h := hgap _ hxu
  rw [hquad, hnorm]
  nlinarith [sq_nonneg ‖y - ⟪u, y⟫ • u‖]

/-- A top eigenvector agrees up to sign with a gapped top eigenvector (simplicity of the top
eigenvalue). -/
theorem eq_or_eq_neg_of_gapped {T : E →L[ℝ] E} (hT : (T : E →ₗ[ℝ] E).IsSymmetric)
    {g : ℝ} (hg : 0 < g) {u v : E} (hu : IsGappedTopEigvec T g u) (hv : IsTopEigvec T v) :
    v = u ∨ v = -u := by
  obtain ⟨hu1, μ, hTu, hgap⟩ := hu
  obtain ⟨hv1, μ', hTv, htop⟩ := hv
  obtain ⟨hxu, hnorm, hquad⟩ := quad_decomp T hT hu1 hTu v
  set a := ⟪u, v⟫ with ha
  set x := v - a • u with hx
  have h1 := hgap x hxu
  have hvv : ⟪v, T v⟫ = μ' := by
    rw [hTv, real_inner_smul_right, real_inner_self_eq_norm_sq, hv1]; ring
  have huu : ⟪u, T u⟫ = μ := by
    rw [hTu, real_inner_smul_right, real_inner_self_eq_norm_sq, hu1]; ring
  have hμ : μ ≤ μ' := by have := htop u; rw [huu, hu1] at this; linarith
  rw [hv1] at hnorm
  have hx0 : ‖x‖ ^ 2 = 0 := by
    have hxn : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
    rw [hvv] at hquad
    have e1 : μ' ≤ a ^ 2 * μ + (μ - g) * ‖x‖ ^ 2 := by linarith
    have e2 : a ^ 2 * μ + (μ - g) * ‖x‖ ^ 2 = μ * (a ^ 2 + ‖x‖ ^ 2) - g * ‖x‖ ^ 2 := by ring
    have e3 : μ * (a ^ 2 + ‖x‖ ^ 2) = μ := by rw [← hnorm]; ring
    have e4 : g * ‖x‖ ^ 2 ≤ 0 := by linarith
    by_contra hne
    have : 0 < g * ‖x‖ ^ 2 := mul_pos hg (lt_of_le_of_ne hxn (Ne.symm hne))
    linarith
  have hxz : x = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hx0)
  have hvau : v = a • u := by
    have : v - a • u = 0 := hxz
    exact sub_eq_zero.mp this
  have ha2 : a ^ 2 = 1 := by rw [hx0] at hnorm; linarith
  rcases sq_eq_one_iff.mp ha2 with h | h
  · left; rw [hvau, h, one_smul]
  · right; rw [hvau, h, neg_one_smul]

/-- Two gapped top eigenvectors of a symmetric operator agree up to sign. -/
theorem eq_or_eq_neg_of_gapped_gapped {T : E →L[ℝ] E} (hT : (T : E →ₗ[ℝ] E).IsSymmetric)
    {g : ℝ} (hg : 0 < g) {u v : E} (hu : IsGappedTopEigvec T g u)
    (hv : IsGappedTopEigvec T g v) : v = u ∨ v = -u :=
  eq_or_eq_neg_of_gapped hT hg hu (hv.isTopEigvec hT hg.le)

end Eigen

/-! ## A measurable top eigenvector with a fixed tie rule -/

section MeasurableEigen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The maximum of the Rayleigh quotient (the top eigenvalue for a symmetric operator). -/
def topEigval (T : E →L[ℝ] E) : ℝ := ⨆ x : {x : E // x ≠ 0}, ⟪T x, x⟫ / ‖(x : E)‖ ^ 2

omit [FiniteDimensional ℝ E] in
private lemma rayleigh_abs_le (T : E →L[ℝ] E) (x : E) : |⟪T x, x⟫ / ‖x‖ ^ 2| ≤ ‖T‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hpos : 0 < ‖x‖ ^ 2 := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc |⟪T x, x⟫| ≤ ‖T x‖ * ‖x‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖T‖ * ‖x‖ * ‖x‖ := by gcongr; exact T.le_opNorm x
    _ = ‖T‖ * ‖x‖ ^ 2 := by ring

omit [FiniteDimensional ℝ E] in
private lemma rayleigh_bdd (T : E →L[ℝ] E) :
    BddAbove (Set.range fun x : {x : E // x ≠ 0} => ⟪T x, x⟫ / ‖(x : E)‖ ^ 2) :=
  ⟨‖T‖, by rintro _ ⟨x, rfl⟩; exact (le_abs_self _).trans (rayleigh_abs_le T x)⟩

omit [FiniteDimensional ℝ E] in
/-- The quadratic form is bounded by the top eigenvalue. -/
theorem inner_le_topEigval (T : E →L[ℝ] E) (x : E) : ⟪T x, x⟫ ≤ topEigval T * ‖x‖ ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hpos : 0 < ‖x‖ ^ 2 := by positivity
  have h := le_ciSup (rayleigh_bdd T) ⟨x, hx⟩
  rw [div_le_iff₀ hpos] at h
  exact h

variable [Nontrivial E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma nonempty_ne_zero : Nonempty {x : E // x ≠ 0} :=
  let ⟨x, hx⟩ := exists_ne (0 : E); ⟨⟨x, hx⟩⟩

omit [FiniteDimensional ℝ E] in
/-- The top eigenvalue is at most the operator norm. -/
theorem topEigval_le_norm (T : E →L[ℝ] E) : topEigval T ≤ ‖T‖ := by
  have := nonempty_ne_zero (E := E)
  exact ciSup_le fun x => (le_abs_self _).trans (rayleigh_abs_le T x)

omit [FiniteDimensional ℝ E] in
/-- The top eigenvalue is at least minus the operator norm. -/
theorem neg_norm_le_topEigval (T : E →L[ℝ] E) : -‖T‖ ≤ topEigval T := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have h := le_ciSup (rayleigh_bdd T) ⟨x, hx⟩
  have h2 := neg_abs_le (⟪T x, x⟫ / ‖x‖ ^ 2)
  have h3 := rayleigh_abs_le T x
  exact le_trans (by linarith) h

omit [FiniteDimensional ℝ E] in
/-- The top eigenvalue is `1`-Lipschitz in the operator norm. -/
theorem topEigval_lipschitz : LipschitzWith 1 (topEigval : (E →L[ℝ] E) → ℝ) := by
  have := nonempty_ne_zero (E := E)
  apply LipschitzWith.of_le_add
  intro T T'
  apply ciSup_le
  intro x
  have hx := x.2
  have hpos : 0 < ‖(x : E)‖ ^ 2 := by have : (x : E) ≠ 0 := hx; positivity
  have h1 : ⟪T' x, x⟫ / ‖(x : E)‖ ^ 2 ≤ topEigval T' := le_ciSup (rayleigh_bdd T') x
  have h2 := (le_abs_self _).trans (rayleigh_abs_le (T - T') x)
  have hsplit : ⟪T x, x⟫ / ‖(x : E)‖ ^ 2 =
      ⟪T' x, x⟫ / ‖(x : E)‖ ^ 2 + ⟪(T - T') x, x⟫ / ‖(x : E)‖ ^ 2 := by
    rw [sub_apply, inner_sub_left]; ring
  rw [hsplit, dist_eq_norm]
  linarith

omit [FiniteDimensional ℝ E] in
/-- The top eigenvalue depends continuously on the operator. -/
theorem continuous_topEigval : Continuous (topEigval : (E →L[ℝ] E) → ℝ) :=
  topEigval_lipschitz.continuous

/-- For a symmetric operator, the top eigenvalue is an eigenvalue. -/
theorem exists_topEigval_eigvec (T : E →L[ℝ] E) (hT : (T : E →ₗ[ℝ] E).IsSymmetric) :
    ∃ v : E, v ≠ 0 ∧ T v = topEigval T • v := by
  have h := hT.hasEigenvalue_iSup_of_finiteDimensional
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  refine ⟨v, hv.2, ?_⟩
  have h' := Module.End.mem_eigenspace_iff.mp hv.1
  have he : (⨆ x : {x : E // x ≠ 0}, RCLike.re ⟪(T : E →ₗ[ℝ] E) x, x⟫ / ‖(x : E)‖ ^ 2 : ℝ) =
      topEigval T := by
    simp [topEigval]
  rw [he] at h'
  simpa using h'

/-- The contraction `I + (T - λ_max)/(2‖T‖ + 1)`, whose powers converge to the projector onto
the top eigenspace. -/
def shiftOp (T : E →L[ℝ] E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E +
    (2 * ‖T‖ + 1)⁻¹ • (T - topEigval T • ContinuousLinearMap.id ℝ E)

omit [FiniteDimensional ℝ E] in
/-- The contraction `shiftOp` depends continuously on the operator. -/
theorem continuous_shiftOp : Continuous (shiftOp : (E →L[ℝ] E) → E →L[ℝ] E) := by
  have hf : Continuous (fun T : E →L[ℝ] E => (2 * ‖T‖ + 1)⁻¹) :=
    ((continuous_const.mul continuous_norm).add continuous_const).inv₀
      (fun T => (by positivity : (0 : ℝ) < 2 * ‖T‖ + 1).ne')
  have hg : Continuous (fun T : E →L[ℝ] E => T - topEigval T • ContinuousLinearMap.id ℝ E) :=
    continuous_id.sub (continuous_topEigval.smul continuous_const)
  exact continuous_const.add (hf.smul hg)

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private lemma shiftOp_symm (T : E →L[ℝ] E) (hT : (T : E →ₗ[ℝ] E).IsSymmetric) :
    ((shiftOp T : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric := by
  intro x y
  simp only [shiftOp, ContinuousLinearMap.coe_coe, add_apply,
    ContinuousLinearMap.id_apply, smul_apply, sub_apply,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right]
  have h := hT x y
  simp only [ContinuousLinearMap.coe_coe] at h
  rw [h]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private lemma shiftOp_form (T : E →L[ℝ] E) (x : E) :
    ⟪shiftOp T x, x⟫ = ‖x‖ ^ 2 + (2 * ‖T‖ + 1)⁻¹ * (⟪T x, x⟫ - topEigval T * ‖x‖ ^ 2) := by
  simp only [shiftOp, add_apply, ContinuousLinearMap.id_apply,
    smul_apply, sub_apply, inner_add_left,
    real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq]

omit [FiniteDimensional ℝ E] in
private lemma shiftOp_form_bounds (T : E →L[ℝ] E) (x : E) :
    0 ≤ ⟪shiftOp T x, x⟫ ∧ ⟪shiftOp T x, x⟫ ≤ ‖x‖ ^ 2 := by
  rw [shiftOp_form]
  have hc : 0 < 2 * ‖T‖ + 1 := by positivity
  have hup := inner_le_topEigval T x
  have hlo : -‖T‖ * ‖x‖ ^ 2 ≤ ⟪T x, x⟫ := by
    have := (abs_real_inner_le_norm (T x) x).trans
      (mul_le_mul_of_nonneg_right (T.le_opNorm x) (norm_nonneg x))
    have h2 := neg_abs_le ⟪T x, x⟫
    nlinarith
  have hlam := topEigval_le_norm T
  have hx2 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
  constructor
  · have hd : -(2 * ‖T‖) * ‖x‖ ^ 2 ≤ ⟪T x, x⟫ - topEigval T * ‖x‖ ^ 2 := by nlinarith
    have hq : (2 * ‖T‖ + 1)⁻¹ * (-(2 * ‖T‖) * ‖x‖ ^ 2) ≤
        (2 * ‖T‖ + 1)⁻¹ * (⟪T x, x⟫ - topEigval T * ‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hc.le)
    have hk : (2 * ‖T‖ + 1)⁻¹ * (2 * ‖T‖) ≤ 1 := by
      rw [inv_mul_le_iff₀ hc]; linarith
    nlinarith
  · have : (2 * ‖T‖ + 1)⁻¹ * (⟪T x, x⟫ - topEigval T * ‖x‖ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hc.le) (by linarith)
    linarith

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private lemma pow_apply_eigen (S : E →L[ℝ] E) {v : E} {s : ℝ} (hv : S v = s • v) (k : ℕ) :
    (S ^ k) v = s ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, hv, map_smul, ih, smul_smul, pow_succ, mul_comm]

private lemma tendsto_pow_Icc {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ∃ L : ℝ, Tendsto (fun k : ℕ => s ^ k) atTop (𝓝 L) := by
  rcases eq_or_lt_of_le h1 with rfl | hlt
  · exact ⟨1, by simp⟩
  · exact ⟨0, tendsto_pow_atTop_nhds_zero_of_lt_one h0 hlt⟩

/-- For a symmetric operator, the powers of `shiftOp T` converge on every vector. -/
theorem shiftOp_pow_converges (T : E →L[ℝ] E) (hT : (T : E →ₗ[ℝ] E).IsSymmetric) (x : E) :
    ∃ L : E, Tendsto (fun k : ℕ => (shiftOp T ^ k) x) atTop (𝓝 L) := by
  set S := shiftOp T
  have hS := shiftOp_symm T hT
  let b := hS.eigenvectorBasis rfl
  have heig : ∀ i, S (b i) = (hS.eigenvalues rfl i) • b i := by
    intro i
    have h := hS.apply_eigenvectorBasis rfl i
    simpa only [ContinuousLinearMap.coe_coe, RCLike.ofReal_real_eq_id, id] using h
  have hrange : ∀ i, 0 ≤ hS.eigenvalues rfl i ∧ hS.eigenvalues rfl i ≤ 1 := by
    intro i
    have hb1 : ‖b i‖ = 1 := b.orthonormal.1 i
    have hform : ⟪S (b i), b i⟫ = hS.eigenvalues rfl i := by
      rw [heig, real_inner_smul_left, real_inner_self_eq_norm_sq, hb1]; ring
    obtain ⟨h0, h1⟩ := shiftOp_form_bounds T (b i)
    rw [hform, hb1] at *
    exact ⟨h0, by simpa using h1⟩
  choose L hL using fun i => tendsto_pow_Icc (hrange i).1 (hrange i).2
  refine ⟨∑ i, ⟪b i, x⟫ • (L i • b i), ?_⟩
  have hexp : ∀ k, (S ^ k) x = ∑ i, ⟪b i, x⟫ • ((hS.eigenvalues rfl i) ^ k • b i) := by
    intro k
    conv_lhs => rw [← b.sum_repr' x]
    rw [map_sum]
    congr 1
    funext i
    rw [map_smul, pow_apply_eigen S (heig i)]
  simp_rw [hexp]
  apply tendsto_finsetSum
  intro i _
  exact ((hL i).smul_const (b i)).const_smul _

/-- The projector onto the top eigenspace, as the limit of the powers of `shiftOp T`. -/
def topProj (T : E →L[ℝ] E) (x : E) : E := limUnder atTop (fun k : ℕ => (shiftOp T ^ k) x)

/-- For a symmetric operator, the powers of `shiftOp T` converge to `topProj T` on every vector. -/
theorem tendsto_topProj (T : E →L[ℝ] E) (hT : (T : E →ₗ[ℝ] E).IsSymmetric) (x : E) :
    Tendsto (fun k : ℕ => (shiftOp T ^ k) x) atTop (𝓝 (topProj T x)) :=
  tendsto_nhds_limUnder (shiftOp_pow_converges T hT x)

/-- The limit lies in the top eigenspace. -/
theorem topProj_eigen (T : E →L[ℝ] E) (hT : (T : E →ₗ[ℝ] E).IsSymmetric) (x : E) :
    T (topProj T x) = topEigval T • topProj T x := by
  have hc : (2 * ‖T‖ + 1 : ℝ) ≠ 0 := by positivity
  set N := T - topEigval T • ContinuousLinearMap.id ℝ E
  set c : ℝ := 2 * ‖T‖ + 1 with hcdef
  have hkey : ∀ y, N y = c • (shiftOp T y - y) := by
    intro y
    simp only [shiftOp, add_apply, ContinuousLinearMap.id_apply,
      smul_apply, add_sub_cancel_left, smul_smul, N]
    rw [hcdef, mul_inv_cancel₀ hc, one_smul]
  have hlim := tendsto_topProj T hT x
  have h1 : Tendsto (fun k : ℕ => N ((shiftOp T ^ k) x)) atTop (𝓝 (N (topProj T x))) :=
    (N.continuous.tendsto _).comp hlim
  have hshift : Tendsto (fun k : ℕ => (shiftOp T ^ (k + 1)) x) atTop (𝓝 (topProj T x)) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun k : ℕ => N ((shiftOp T ^ k) x)) atTop
      (𝓝 (c • (topProj T x - topProj T x))) := by
    have : (fun k : ℕ => N ((shiftOp T ^ k) x)) =
        fun k : ℕ => c • ((shiftOp T ^ (k + 1)) x - (shiftOp T ^ k) x) := by
      funext k
      rw [hkey, pow_succ', mul_apply_eq_comp]
    rw [this]
    exact (hshift.sub hlim).const_smul c
  have heq := tendsto_nhds_unique h1 h2
  rw [sub_self, smul_zero] at heq
  have : N (topProj T x) = T (topProj T x) - topEigval T • topProj T x := by
    simp [N]
  rw [this] at heq
  exact sub_eq_zero.mp heq

omit [FiniteDimensional ℝ E] in
/-- On the top eigenspace the limit is the identity. -/
theorem topProj_fix (T : E →L[ℝ] E) {v : E} (hv : T v = topEigval T • v) : topProj T v = v := by
  have hS : shiftOp T v = v := by
    simp [shiftOp, hv]
  have hk : ∀ k, (shiftOp T ^ k) v = v := by
    intro k
    have := pow_apply_eigen (shiftOp T) (s := 1) (by simpa using hS) k
    simpa using this
  unfold topProj
  simp_rw [hk]
  exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨v, tendsto_const_nhds⟩) tendsto_const_nhds

open Classical in
/-- The tie rule: the normalized projection of the first standard basis vector that is not
orthogonal to the top eigenspace. -/
def topEigvec (T : E →L[ℝ] E) : E :=
  ∑ i : Fin (Module.finrank ℝ E),
    if (∀ j, j < i → topProj T (stdOrthonormalBasis ℝ E j) = 0) ∧
        topProj T (stdOrthonormalBasis ℝ E i) ≠ 0 then
      ‖topProj T (stdOrthonormalBasis ℝ E i)‖⁻¹ • topProj T (stdOrthonormalBasis ℝ E i)
    else 0

private lemma topProj_linear (T : E →L[ℝ] E) (hT : (T : E →ₗ[ℝ] E).IsSymmetric)
    {ι : Type*} (s : Finset ι) (a : ι → ℝ) (x : ι → E) :
    topProj T (∑ i ∈ s, a i • x i) = ∑ i ∈ s, a i • topProj T (x i) := by
  have h1 := tendsto_topProj T hT (∑ i ∈ s, a i • x i)
  have h2 : Tendsto (fun k : ℕ => (shiftOp T ^ k) (∑ i ∈ s, a i • x i)) atTop
      (𝓝 (∑ i ∈ s, a i • topProj T (x i))) := by
    simp_rw [map_sum, map_smul]
    exact tendsto_finsetSum _ fun i _ => (tendsto_topProj T hT (x i)).const_smul (a i)
  exact tendsto_nhds_unique h1 h2

/-- Some standard basis vector has a nonzero projection on the top eigenspace. -/
theorem exists_topProj_ne_zero (T : E →L[ℝ] E) (hT : (T : E →ₗ[ℝ] E).IsSymmetric) :
    ∃ i, topProj T (stdOrthonormalBasis ℝ E i) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨v, hv0, hv⟩ := exists_topEigval_eigvec T hT
  have hfix := topProj_fix T hv
  have hexp := (stdOrthonormalBasis ℝ E).sum_repr' v
  have hlin := topProj_linear T hT Finset.univ (fun i => ⟪stdOrthonormalBasis ℝ E i, v⟫)
    (stdOrthonormalBasis ℝ E)
  rw [hexp, hfix] at hlin
  simp only [hcon, smul_zero, Finset.sum_const_zero] at hlin
  exact hv0 hlin

/-- The tie-broken eigenvector is a unit top eigenvector of every symmetric operator. -/
theorem topEigvec_spec (T : E →L[ℝ] E) (hT : (T : E →ₗ[ℝ] E).IsSymmetric) :
    IsTopEigvec T (topEigvec T) ∧ T (topEigvec T) = topEigval T • topEigvec T := by
  classical
  set b := stdOrthonormalBasis ℝ E
  set s := Finset.univ.filter fun i => topProj T (b i) ≠ 0 with hs
  have hne : s.Nonempty := by
    obtain ⟨i, hi⟩ := exists_topProj_ne_zero T hT
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  set i₀ := s.min' hne
  have hi₀ : topProj T (b i₀) ≠ 0 := by
    have := s.min'_mem hne
    simpa [hs] using this
  have hmin : ∀ j, j < i₀ → topProj T (b j) = 0 := by
    intro j hj
    by_contra h
    have hjs : j ∈ s := by simp [hs, h]
    exact absurd (s.min'_le j hjs) (not_le.mpr hj)
  have hval : topEigvec T = ‖topProj T (b i₀)‖⁻¹ • topProj T (b i₀) := by
    unfold topEigvec
    rw [Finset.sum_eq_single i₀]
    · rw [if_pos ⟨hmin, hi₀⟩]
    · intro i _ hi
      rw [if_neg]
      rintro ⟨hlt, hne'⟩
      rcases lt_or_gt_of_ne hi with h | h
      · exact hne' (hmin i h)
      · exact hi₀ (hlt i₀ h)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hnorm : ‖topProj T (b i₀)‖ ≠ 0 := norm_ne_zero_iff.mpr hi₀
  have heig : T (topEigvec T) = topEigval T • topEigvec T := by
    rw [hval, map_smul, topProj_eigen T hT, smul_comm]
  unfold IsTopEigvec
  refine ⟨⟨?_, topEigval T, heig, fun x => ?_⟩, heig⟩
  · rw [hval, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm]
  · have := inner_le_topEigval T x
    rw [real_inner_comm]
    exact this

variable [MeasurableSpace E] [BorelSpace E]

/-- **Measurable top eigenvector with a fixed tie rule.** For a continuous family of symmetric
operators, the tie-broken top eigenvector is a measurable function of the parameter. -/
theorem measurable_topEigenvector {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] (T : Z → E →L[ℝ] E) (hTc : Continuous T)
    (hT : ∀ z, ((T z : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric) :
    Measurable (fun z => topEigvec (T z)) := by
  classical
  set b := stdOrthonormalBasis ℝ E
  have hP : ∀ i, Measurable (fun z => topProj (T z) (b i)) := by
    intro i
    apply measurable_of_tendsto_metrizable (f := fun k z => (shiftOp (T z) ^ k) (b i))
    · intro k
      apply Continuous.measurable
      exact ((continuous_shiftOp.comp hTc).pow k).clm_apply continuous_const
    · rw [tendsto_pi_nhds]
      intro z
      exact tendsto_topProj (T z) (hT z) (b i)
  have hset : ∀ i, MeasurableSet {z | (∀ j, j < i → topProj (T z) (b j) = 0) ∧
      topProj (T z) (b i) ≠ 0} := by
    intro i
    have : {z | (∀ j, j < i → topProj (T z) (b j) = 0) ∧ topProj (T z) (b i) ≠ 0} =
        (⋂ j, ⋂ (_ : j < i), (fun z => topProj (T z) (b j)) ⁻¹' {0}) ∩
          ((fun z => topProj (T z) (b i)) ⁻¹' {0})ᶜ := by
      ext z; simp
    rw [this]
    exact (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      hP j (measurableSet_singleton 0)).inter (hP i (measurableSet_singleton 0)).compl
  unfold topEigvec
  apply Finset.measurable_sum
  intro i _
  apply Measurable.ite (hset i)
  · exact ((hP i).norm.inv).smul (hP i)
  · exact measurable_const

end MeasurableEigen

/-! ## Components, latent masses and normalizers -/

section Components

open PurePrivacy1694.KS.Powered

variable {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The sign attached to a component index: `true ↦ 1`, `false ↦ -1`. -/
def bsign (b : Bool) : ℝ := if b then 1 else -1

/-- The orientation of `J⁺` is `+1`. -/
@[simp] theorem bsign_true : bsign true = 1 := rfl
/-- The orientation of `J⁻` is `-1`. -/
@[simp] theorem bsign_false : bsign false = -1 := rfl

/-- Orienting a vector does not change its norm. -/
theorem norm_bsign_smul (b : Bool) (v : E) : ‖bsign b • v‖ = ‖v‖ := by
  cases b <;> simp [bsign]

/-- The unnormalized latent Gibbs weight `e^{s(z)}`. -/
def gibbsWeight (s : Z → ℝ) (z : Z) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (s z))

/-- The unnormalized latent mass `∫_S e^{s}` of a set `S`. -/
def latentMass (ν : Measure Z) (s : Z → ℝ) (S : Set Z) : ℝ≥0∞ := ∫⁻ z in S, gibbsWeight s z ∂ν

/-- The component density `J^b(y) = ∫_B e^{s(z)} φ_σ(y - b u(z)) dz` (8.33)/(8.36), without the
Gaussian normalizing constant (which cancels after powering and normalization), in `ℝ≥0∞`. -/
def componentMass (ν : Measure Z) (κ : ℝ) (s : Z → ℝ) (B : Set Z) (u : Z → E) (b : Bool)
    (y : E) : ℝ≥0∞ :=
  ∫⁻ z in B, gibbsWeight s z * ENNReal.ofReal (gaussianKernel κ y (bsign b • u z)) ∂ν

/-- The real-valued component density `J^b`; `b = true` is `J⁺` and `b = false` is `J⁻`. -/
def component (ν : Measure Z) (κ : ℝ) (s : Z → ℝ) (B : Set Z) (u : Z → E) (b : Bool)
    (y : E) : ℝ :=
  (componentMass ν κ s B u b y).toReal

/-- Component densities are nonnegative. -/
theorem component_nonneg (ν : Measure Z) (κ : ℝ) (s : Z → ℝ) (B : Set Z) (u : Z → E)
    (b : Bool) (y : E) : 0 ≤ component ν κ s B u b y := ENNReal.toReal_nonneg

omit [MeasurableSpace Z] [InnerProductSpace ℝ E] in
/-- The Gaussian kernel is positive. -/
theorem gaussianKernel_pos (κ : ℝ) (y v : E) : 0 < gaussianKernel κ y v := Real.exp_pos _

omit [MeasurableSpace Z] [InnerProductSpace ℝ E] in
/-- The unnormalized Gaussian kernel is at most one. -/
theorem gaussianKernel_le_one {κ : ℝ} (hκ : 0 ≤ κ) (y v : E) : gaussianKernel κ y v ≤ 1 := by
  unfold gaussianKernel
  apply Real.exp_le_one_iff.mpr
  have : 0 ≤ κ * ‖y - v‖ ^ 2 := by positivity
  linarith

omit [MeasurableSpace Z] [InnerProductSpace ℝ E] in
/-- On the output ball the Gaussian kernel at a unit center is at least `e^{-κ(R+1)²/2}`. -/
theorem gaussianKernel_lower {κ R : ℝ} (hκ : 0 ≤ κ) {y v : E} (hy : ‖y‖ ≤ R) (hv : ‖v‖ = 1) :
    Real.exp (-κ * (R + 1) ^ 2 / 2) ≤ gaussianKernel κ y v := by
  unfold gaussianKernel
  apply Real.exp_le_exp.mpr
  have h1 : ‖y - v‖ ≤ R + 1 := (norm_sub_le y v).trans (by rw [hv]; linarith)
  have h0 : 0 ≤ ‖y - v‖ := norm_nonneg _
  have h2 : ‖y - v‖ ^ 2 ≤ (R + 1) ^ 2 := pow_le_pow_left₀ h0 h1 2
  nlinarith

/-- The total latent mass is the Gibbs normalizer. -/
theorem latentMass_univ (ν : Measure Z) (s : Z → ℝ) :
    latentMass ν s Set.univ = densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))) := by
  simp [latentMass, densityNormalizer, gibbsWeight]

/-- A latent mass is at most the total latent mass. -/
theorem latentMass_le_univ (ν : Measure Z) (s : Z → ℝ) (S : Set Z) :
    latentMass ν s S ≤ latentMass ν s Set.univ :=
  lintegral_mono_set (Set.subset_univ S)

/-- Unnormalized latent masses are normalizer times Gibbs probability. -/
theorem latentMass_eq_gibbs (ν : Measure Z) (s : Z → ℝ)
    (h0 : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))) ≠ 0)
    (htop : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))) ≠ ∞)
    {S : Set Z} (hS : MeasurableSet S) :
    latentMass ν s S =
      densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))) *
        (gibbsLaw ν s h0 htop : Measure Z) S := by
  rw [gibbsLaw, normalizedDensity_apply _ _ h0 htop S hS, ← mul_assoc,
    ENNReal.mul_inv_cancel h0 htop, one_mul]
  rfl

/-- A Gibbs tail bound `η` bounds the unnormalized mass by `η` times the normalizer. -/
theorem latentMass_le_of_tail (ν : Measure Z) (s : Z → ℝ)
    (h0 : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))) ≠ 0)
    (htop : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))) ≠ ∞)
    {S : Set Z} (hS : MeasurableSet S) {η : ℝ}
    (htail : (gibbsLaw ν s h0 htop : Measure Z).real S ≤ η) :
    latentMass ν s S ≤ ENNReal.ofReal η * latentMass ν s Set.univ := by
  rw [latentMass_eq_gibbs ν s h0 htop hS, latentMass_univ, mul_comm]
  apply mul_le_mul_left
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ S)]
  exact ENNReal.ofReal_le_ofReal htail

/-- A score comparison `s₁ ≤ c + s₂` multiplies latent masses by at most `e^c`. -/
theorem latentMass_score_le (ν : Measure Z) (s₁ s₂ : Z → ℝ) (c : ℝ)
    (h : ∀ z, s₁ z ≤ c + s₂ z) (S : Set Z) :
    latentMass ν s₁ S ≤ ENNReal.ofReal (Real.exp c) * latentMass ν s₂ S := by
  unfold latentMass
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  unfold gibbsWeight
  dsimp only
  rw [← ENNReal.ofReal_mul (Real.exp_pos c).le, ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (h z))

/-- A component is at most the latent mass of its ball. -/
theorem componentMass_le_latentMass (ν : Measure Z) {κ : ℝ} (hκ : 0 ≤ κ) (s : Z → ℝ)
    (B : Set Z) (u : Z → E) (b : Bool) (y : E) :
    componentMass ν κ s B u b y ≤ latentMass ν s B := by
  unfold componentMass latentMass
  apply lintegral_mono
  intro z
  calc gibbsWeight s z * ENNReal.ofReal (gaussianKernel κ y (bsign b • u z))
      ≤ gibbsWeight s z * 1 := by
        gcongr
        exact ENNReal.ofReal_le_one.mpr (gaussianKernel_le_one hκ _ _)
    _ = gibbsWeight s z := mul_one _

/-- Components are finite when the Gibbs normalizer is. -/
theorem componentMass_ne_top (ν : Measure Z) {κ : ℝ} (hκ : 0 ≤ κ) (s : Z → ℝ)
    (hZtop : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))) ≠ ∞)
    (B : Set Z) (u : Z → E) (b : Bool) (y : E) : componentMass ν κ s B u b y ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [← latentMass_univ] at hZtop; exact hZtop)
    ((componentMass_le_latentMass ν hκ s B u b y).trans (latentMass_le_univ ν s B))

/-- On the output ball a component is at least `e^{-κ(R+1)²/2}` times the latent mass of its
ball. -/
theorem componentMass_lower (ν : Measure Z) {κ R : ℝ} (hκ : 0 ≤ κ) (s : Z → ℝ)
    {B : Set Z} (hB : MeasurableSet B) {u : Z → E} (hu : ∀ z ∈ B, ‖u z‖ = 1) (b : Bool)
    {y : E} (hy : ‖y‖ ≤ R) :
    ENNReal.ofReal (Real.exp (-κ * (R + 1) ^ 2 / 2)) * latentMass ν s B ≤
      componentMass ν κ s B u b y := by
  unfold componentMass latentMass
  rw [mul_comm, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' hB
  intro z hz
  gcongr
  exact gaussianKernel_lower hκ hy (by rw [norm_bsign_smul]; exact hu z hz)

/-- Restoring the latent mass discarded outside a common subdomain `A ⊆ B`: if the kernel at
any point of `B \ A` is at most `C` times the kernel at any point of `A`, and
`C · W(B \ A) ≤ t · W(A)`, then the `B`-integral is at most `1 + t` times the `A`-integral. -/
private lemma restore_tail (ν : Measure Z) (w f : Z → ℝ≥0∞) (A B : Set Z)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) (C t : ℝ≥0∞) (hC : C ≠ ∞)
    (hf : ∀ z ∈ B \ A, ∀ z' ∈ A, f z ≤ C * f z') (hfin : ∀ z, f z ≠ ∞)
    (hWA0 : ∫⁻ z in A, w z ∂ν ≠ 0) (hWAtop : ∫⁻ z in A, w z ∂ν ≠ ∞)
    (hIA : ∫⁻ z in A, w z * f z ∂ν ≠ ∞)
    (hmass : C * ∫⁻ z in B \ A, w z ∂ν ≤ t * ∫⁻ z in A, w z ∂ν) :
    ∫⁻ z in B, w z * f z ∂ν ≤ (1 + t) * ∫⁻ z in A, w z * f z ∂ν := by
  set WA := ∫⁻ z in A, w z ∂ν
  set IA := ∫⁻ z in A, w z * f z ∂ν
  have hsplit : ∫⁻ z in B, w z * f z ∂ν = IA + ∫⁻ z in B \ A, w z * f z ∂ν := by
    conv_lhs => rw [← Set.union_sdiff_cancel hAB]
    exact lintegral_union (hB.diff hA) Set.disjoint_sdiff_right
  have hpt : ∀ z ∈ B \ A, f z * WA ≤ C * IA := by
    intro z hz
    calc f z * WA = ∫⁻ z' in A, f z * w z' ∂ν := (lintegral_const_mul' _ _ (hfin z)).symm
      _ ≤ ∫⁻ z' in A, C * (w z' * f z') ∂ν := by
          apply setLIntegral_mono' hA
          intro z' hz'
          calc f z * w z' ≤ (C * f z') * w z' := mul_le_mul_left (hf z hz z' hz') _
            _ = C * (w z' * f z') := by ring
      _ = C * IA := lintegral_const_mul' _ _ hC
  have hkey : (∫⁻ z in B \ A, w z * f z ∂ν) * WA ≤ (t * IA) * WA := by
    calc (∫⁻ z in B \ A, w z * f z ∂ν) * WA = ∫⁻ z in B \ A, w z * (f z * WA) ∂ν := by
          rw [← lintegral_mul_const' _ _ hWAtop]
          congr 1; funext z; ring
      _ ≤ ∫⁻ z in B \ A, w z * (C * IA) ∂ν := by
          apply setLIntegral_mono' (hB.diff hA)
          intro z hz
          exact mul_le_mul_right (hpt z hz) _
      _ = (∫⁻ z in B \ A, w z ∂ν) * (C * IA) :=
          lintegral_mul_const' _ _ (ENNReal.mul_ne_top hC hIA)
      _ = (C * ∫⁻ z in B \ A, w z ∂ν) * IA := by ring
      _ ≤ (t * WA) * IA := mul_le_mul_left hmass _
      _ = (t * IA) * WA := by ring
  have hdisc : ∫⁻ z in B \ A, w z * f z ∂ν ≤ t * IA :=
    (ENNReal.mul_le_mul_iff_left hWA0 hWAtop).mp hkey
  rw [hsplit, add_mul, one_mul]
  exact add_le_add le_rfl hdisc

/-- Real-arithmetic transfer for comparisons of finite masses. -/
private lemma ofReal_mul_le_ofReal_mul {p q : ℝ} {a b : ℝ≥0∞} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : a ≠ ∞) (hb : b ≠ ∞) (h : p * a.toReal ≤ q * b.toReal) :
    ENNReal.ofReal p * a ≤ ENNReal.ofReal q * b := by
  rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb,
    ← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_mul hq]
  exact ENNReal.ofReal_le_ofReal h

/-- The tail step of the proof of Lemma 8.15 ((8.39)–(8.41)): for adjacent latent laws, the
component restricted to the common domain `A = B₁ ∩ B₂` loses at most a factor `1 + t`. -/
theorem componentMass_le_common (ν : Measure Z) (s₁ s₂ : Z → ℝ) (B₁ B₂ : Set Z)
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
    (h01 : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s₁ z))) ≠ 0)
    (htop1 : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s₁ z))) ≠ ∞)
    (h02 : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s₂ z))) ≠ 0)
    (htop2 : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s₂ z))) ≠ ∞)
    (c η t κ R : ℝ) (hκ : 0 ≤ κ) (hsens : ∀ z, |s₁ z - s₂ z| ≤ c)
    (htail1 : (gibbsLaw ν s₁ h01 htop1 : Measure Z).real B₁ᶜ ≤ η)
    (htail2 : (gibbsLaw ν s₂ h02 htop2 : Measure Z).real B₂ᶜ ≤ η)
    (hsize : (1 + Real.exp (2 * c)) * η < 1)
    (ht : Real.exp (2 * c) * η * Real.exp (2 * κ * R) ≤ t * (1 - (1 + Real.exp (2 * c)) * η))
    (u : Z → E) (hu : ∀ z ∈ B₁, ‖u z‖ = 1) (b : Bool) (y : E) (hy : ‖y‖ ≤ R) :
    componentMass ν κ s₁ B₁ u b y ≤
      ENNReal.ofReal (1 + t) * componentMass ν κ s₁ (B₁ ∩ B₂) u b y := by
  set A := B₁ ∩ B₂ with hAdef
  have hA : MeasurableSet A := hB₁.inter hB₂
  set Z₁ := latentMass ν s₁ Set.univ with hZ₁
  set Z₂ := latentMass ν s₂ Set.univ with hZ₂
  have hZ₁top : Z₁ ≠ ∞ := by rw [hZ₁, latentMass_univ]; exact htop1
  have hZ₁0 : Z₁ ≠ 0 := by rw [hZ₁, latentMass_univ]; exact h01
  have hZ₂top : Z₂ ≠ ∞ := by rw [hZ₂, latentMass_univ]; exact htop2
  have hη0 : 0 ≤ η := le_trans measureReal_nonneg htail1
  have hec : 0 < Real.exp c := Real.exp_pos c
  have he2c : Real.exp (2 * c) = Real.exp c * Real.exp c := by
    rw [← Real.exp_add]; ring_nf
  -- tail masses
  have hW1c := latentMass_le_of_tail ν s₁ h01 htop1 hB₁.compl htail1
  have hW2c := latentMass_le_of_tail ν s₂ h02 htop2 hB₂.compl htail2
  have hsens12 : ∀ z, s₁ z ≤ c + s₂ z := fun z => by linarith [(abs_le.mp (hsens z)).2]
  have hsens21 : ∀ z, s₂ z ≤ c + s₁ z := fun z => by linarith [(abs_le.mp (hsens z)).1]
  have hcross : latentMass ν s₁ B₂ᶜ ≤ ENNReal.ofReal (Real.exp (2 * c) * η) * Z₁ := by
    calc latentMass ν s₁ B₂ᶜ ≤ ENNReal.ofReal (Real.exp c) * latentMass ν s₂ B₂ᶜ :=
          latentMass_score_le ν s₁ s₂ c hsens12 _
      _ ≤ ENNReal.ofReal (Real.exp c) * (ENNReal.ofReal η * Z₂) := mul_le_mul_right hW2c _
      _ ≤ ENNReal.ofReal (Real.exp c) * (ENNReal.ofReal η *
            (ENNReal.ofReal (Real.exp c) * Z₁)) :=
          mul_le_mul_right (mul_le_mul_right (latentMass_score_le ν s₂ s₁ c hsens21 _) _) _
      _ = ENNReal.ofReal (Real.exp (2 * c) * η) * Z₁ := by
          rw [he2c, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hec.le]; ring
  -- real versions
  have hfin : ∀ S, latentMass ν s₁ S ≠ ∞ := fun S =>
    ne_top_of_le_ne_top hZ₁top (latentMass_le_univ ν s₁ S)
  set z₁ := Z₁.toReal with hz₁
  have hz₁pos : 0 < z₁ := ENNReal.toReal_pos hZ₁0 hZ₁top
  have hr1c : (latentMass ν s₁ B₁ᶜ).toReal ≤ η * z₁ := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ₁top) hW1c
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη0] at this
  have hr2c : (latentMass ν s₁ B₂ᶜ).toReal ≤ Real.exp (2 * c) * η * z₁ := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ₁top) hcross
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  have hsum : latentMass ν s₁ A + latentMass ν s₁ Aᶜ = Z₁ := by
    unfold latentMass
    rw [lintegral_add_compl _ hA, hZ₁, latentMass, Measure.restrict_univ]
  have hAc : latentMass ν s₁ Aᶜ ≤ latentMass ν s₁ B₁ᶜ + latentMass ν s₁ B₂ᶜ := by
    unfold latentMass
    rw [hAdef, Set.compl_inter]
    exact lintegral_union_le _ _ _
  have hrA : (1 - (1 + Real.exp (2 * c)) * η) * z₁ ≤ (latentMass ν s₁ A).toReal := by
    have h1 : (latentMass ν s₁ A).toReal + (latentMass ν s₁ Aᶜ).toReal = z₁ := by
      rw [← ENNReal.toReal_add (hfin _) (hfin _), hsum]
    have h2 : (latentMass ν s₁ Aᶜ).toReal ≤
        (latentMass ν s₁ B₁ᶜ).toReal + (latentMass ν s₁ B₂ᶜ).toReal := by
      rw [← ENNReal.toReal_add (hfin _) (hfin _)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin _, hfin _⟩) hAc
    nlinarith
  have hrBA : (latentMass ν s₁ (B₁ \ A)).toReal ≤ Real.exp (2 * c) * η * z₁ := by
    refine le_trans (ENNReal.toReal_mono (hfin _) (lintegral_mono_set ?_)) hr2c
    intro z hz
    simp only [Set.mem_sdiff, hAdef, Set.mem_inter_iff, not_and] at hz
    exact hz.2 hz.1
  have hpos1 : 0 < 1 - (1 + Real.exp (2 * c)) * η := by linarith
  have hWApos : 0 < (latentMass ν s₁ A).toReal := lt_of_lt_of_le (by positivity) hrA
  have ht0 : 0 ≤ t := by
    by_contra hneg
    push Not at hneg
    have : t * (1 - (1 + Real.exp (2 * c)) * η) < 0 := mul_neg_of_neg_of_pos hneg hpos1
    have : 0 ≤ Real.exp (2 * c) * η * Real.exp (2 * κ * R) := by positivity
    linarith
  -- the restoration
  have hmain := restore_tail ν (gibbsWeight s₁)
    (fun z => ENNReal.ofReal (gaussianKernel κ y (bsign b • u z))) A B₁ hA hB₁
    Set.inter_subset_left (ENNReal.ofReal (Real.exp (2 * κ * R))) (ENNReal.ofReal t)
    ENNReal.ofReal_ne_top ?_ (fun _ => ENNReal.ofReal_ne_top)
    (fun h => by
      have : (latentMass ν s₁ A).toReal = 0 := by
        unfold latentMass; rw [h]; rfl
      linarith)
    (hfin A)
    (ne_top_of_le_ne_top (hfin A) (componentMass_le_latentMass ν hκ s₁ A u b y)) ?_
  · rw [ENNReal.ofReal_add zero_le_one ht0, ENNReal.ofReal_one]
    exact hmain
  · intro z hz z' hz'
    have hzB : z ∈ B₁ := hz.1
    have hz'B : z' ∈ B₁ := hz'.1
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (gaussianKernel_unit_ratio κ R y _ _ hκ hy
      (by rw [norm_bsign_smul]; exact hu z hzB) (by rw [norm_bsign_smul]; exact hu z' hz'B))
  · apply ofReal_mul_le_ofReal_mul (Real.exp_pos _).le ht0 (hfin _) (hfin _)
    calc Real.exp (2 * κ * R) * (latentMass ν s₁ (B₁ \ A)).toReal
        ≤ Real.exp (2 * κ * R) * (Real.exp (2 * c) * η * z₁) :=
          mul_le_mul_of_nonneg_left hrBA (Real.exp_pos _).le
      _ = (Real.exp (2 * c) * η * Real.exp (2 * κ * R)) * z₁ := by ring
      _ ≤ (t * (1 - (1 + Real.exp (2 * c)) * η)) * z₁ :=
          mul_le_mul_of_nonneg_right ht hz₁pos.le
      _ = t * ((1 - (1 + Real.exp (2 * c)) * η) * z₁) := by ring
      _ ≤ t * (latentMass ν s₁ A).toReal := mul_le_mul_of_nonneg_left hrA ht0

/-- On the common domain the aligned components differ only through the latent weights. -/
theorem componentMass_common_compare (ν : Measure Z) (s₁ s₂ : Z → ℝ) {A : Set Z}
    (hA : MeasurableSet A) (c κ : ℝ) (hsens : ∀ z, s₁ z ≤ c + s₂ z) (u₁ u₂ : Z → E)
    (b₁ b₂ : Bool) (hal : ∀ z ∈ A, bsign b₁ • u₁ z = bsign b₂ • u₂ z) (y : E) :
    componentMass ν κ s₁ A u₁ b₁ y ≤
      ENNReal.ofReal (Real.exp c) * componentMass ν κ s₂ A u₂ b₂ y := by
  unfold componentMass
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' hA
  intro z hz
  rw [hal z hz, ← mul_assoc]
  apply mul_le_mul_left
  unfold gibbsWeight
  rw [← ENNReal.ofReal_mul (Real.exp_pos c).le, ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hsens z))

/-- A density bounded below by a positive constant almost everywhere has a nonzero normalizer. -/
theorem normalizer_ne_zero_of_lower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (hμ : μ ≠ 0) (f : Ω → ℝ≥0∞) {c : ℝ} (hc : 0 < c)
    (h : ∀ᵐ x ∂μ, ENNReal.ofReal c ≤ f x) : densityNormalizer μ f ≠ 0 := by
  have hle : ENNReal.ofReal c * μ Set.univ ≤ densityNormalizer μ f := by
    rw [← lintegral_const]
    exact lintegral_mono_ae h
  intro h0
  rw [h0] at hle
  have hu : μ Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr hμ
  have : ENNReal.ofReal c * μ Set.univ = 0 := le_antisymm hle zero_le
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd h1 (ENNReal.ofReal_pos.mpr hc).ne'
  · exact hu h1

/-- A density bounded above by a constant almost everywhere has a finite normalizer. -/
theorem normalizer_ne_top_of_upper {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (f : Ω → ℝ≥0∞) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ᵐ x ∂μ, f x ≤ C) : densityNormalizer μ f ≠ ∞ := by
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hC (measure_ne_top μ Set.univ))
  rw [← lintegral_const]
  exact lintegral_mono_ae h

/-- Two-sided bounds on the components, on the output ball. -/
theorem component_bounds (ν : Measure Z) (s : Z → ℝ)
    (h0 : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))) ≠ 0)
    (htop : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))) ≠ ∞)
    {B : Set Z} (hB : MeasurableSet B) {u : Z → E} (hu : ∀ z ∈ B, ‖u z‖ = 1)
    {η κ R : ℝ} (hκ : 0 ≤ κ) (htail : (gibbsLaw ν s h0 htop : Measure Z).real Bᶜ ≤ η)
    (hη : η < 1) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ b y, ‖y‖ ≤ R →
      c₁ ≤ component ν κ s B u b y ∧ component ν κ s B u b y ≤ c₂ := by
  set Zs := latentMass ν s Set.univ with hZs
  have hZtop : Zs ≠ ∞ := by rw [hZs, latentMass_univ]; exact htop
  have hZ0 : Zs ≠ 0 := by rw [hZs, latentMass_univ]; exact h0
  have hfin : ∀ S, latentMass ν s S ≠ ∞ := fun S =>
    ne_top_of_le_ne_top hZtop (latentMass_le_univ ν s S)
  have hη0 : 0 ≤ η := le_trans measureReal_nonneg htail
  have hWc := latentMass_le_of_tail ν s h0 htop hB.compl htail
  have hsum : latentMass ν s B + latentMass ν s Bᶜ = Zs := by
    unfold latentMass
    rw [lintegral_add_compl _ hB, hZs, latentMass, Measure.restrict_univ]
  have hWB : (1 - η) * Zs.toReal ≤ (latentMass ν s B).toReal := by
    have h1 : (latentMass ν s B).toReal + (latentMass ν s Bᶜ).toReal = Zs.toReal := by
      rw [← ENNReal.toReal_add (hfin _) (hfin _), hsum]
    have h2 : (latentMass ν s Bᶜ).toReal ≤ η * Zs.toReal := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZtop) hWc
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη0] at this
    nlinarith
  have hZpos : 0 < Zs.toReal := ENNReal.toReal_pos hZ0 hZtop
  refine ⟨Real.exp (-κ * (R + 1) ^ 2 / 2) * ((1 - η) * Zs.toReal), Zs.toReal,
    by have : 0 < 1 - η := by linarith
       positivity, fun b y hy => ⟨?_, ?_⟩⟩
  · have hlow := componentMass_lower ν hκ s hB hu b hy
    have := ENNReal.toReal_mono (componentMass_ne_top ν hκ s htop B u b y) hlow
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
    exact le_trans (mul_le_mul_of_nonneg_left hWB (Real.exp_pos _).le) this
  · exact ENNReal.toReal_mono hZtop ((componentMass_le_latentMass ν hκ s B u b y).trans
      (latentMass_le_univ ν s B))

/-- The normalizers of the symmetrized law `p^sym` and of the localized law `p^loc` are
positive and finite. -/
theorem component_normalizer (ν : Measure Z) (s : Z → ℝ)
    (h0 : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))) ≠ 0)
    (htop : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))) ≠ ∞)
    {B : Set Z} (hB : MeasurableSet B) {u : Z → E} (hu : ∀ z ∈ B, ‖u z‖ = 1)
    {η κ R α : ℝ} (hκ : 0 ≤ κ) (hα : 0 ≤ α)
    (htail : (gibbsLaw ν s h0 htop : Measure Z).real Bᶜ ≤ η) (hη : η < 1)
    [MeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    (hball : ∀ᵐ y ∂μ, ‖y‖ ≤ R) :
    (densityNormalizer μ (poweredDensity α (component ν κ s B u)) ≠ 0 ∧
      densityNormalizer μ (poweredDensity α (component ν κ s B u)) ≠ ∞) ∧
    (densityNormalizer μ (KS.PoweredComparison.poweredSumDensity α (component ν κ s B u true)
        (component ν κ s B u false)) ≠ 0 ∧
      densityNormalizer μ (KS.PoweredComparison.poweredSumDensity α (component ν κ s B u true)
        (component ν κ s B u false)) ≠ ∞) := by
  obtain ⟨c₁, c₂, hc₁, hb⟩ := component_bounds ν s h0 htop hB hu (R := R) hκ htail hη
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · apply normalizer_ne_zero_of_lower μ hμ _ (c := 2 * c₁ ^ α) (by positivity)
    filter_upwards [hball] with y hy
    unfold poweredDensity poweredSignSum
    apply ENNReal.ofReal_le_ofReal
    rw [Fintype.sum_bool, two_mul]
    exact add_le_add (Real.rpow_le_rpow hc₁.le (hb true y hy).1 hα)
      (Real.rpow_le_rpow hc₁.le (hb false y hy).1 hα)
  · apply normalizer_ne_top_of_upper μ _ (C := ENNReal.ofReal (2 * c₂ ^ α)) ENNReal.ofReal_ne_top
    filter_upwards [hball] with y hy
    unfold poweredDensity poweredSignSum
    apply ENNReal.ofReal_le_ofReal
    rw [Fintype.sum_bool, two_mul]
    exact add_le_add (Real.rpow_le_rpow (component_nonneg _ _ _ _ _ _ _) (hb true y hy).2 hα)
      (Real.rpow_le_rpow (component_nonneg _ _ _ _ _ _ _) (hb false y hy).2 hα)
  · apply normalizer_ne_zero_of_lower μ hμ _ (c := (2 * c₁) ^ α) (by positivity)
    filter_upwards [hball] with y hy
    unfold KS.PoweredComparison.poweredSumDensity
    apply ENNReal.ofReal_le_ofReal
    apply Real.rpow_le_rpow (by positivity) _ hα
    linarith [(hb true y hy).1, (hb false y hy).1]
  · apply normalizer_ne_top_of_upper μ _ (C := ENNReal.ofReal ((2 * c₂) ^ α))
      ENNReal.ofReal_ne_top
    filter_upwards [hball] with y hy
    unfold KS.PoweredComparison.poweredSumDensity
    apply ENNReal.ofReal_le_ofReal
    apply Real.rpow_le_rpow (add_nonneg (component_nonneg _ _ _ _ _ _ _)
      (component_nonneg _ _ _ _ _ _ _)) _ hα
    linarith [(hb true y hy).2, (hb false y hy).2]

end Components


/-! ## Lemma 8.15 -/

section Lemma815

open PurePrivacy1694.KS.Powered

variable {Z E : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [MeasurableSpace Z] in
/-- The connectedness step of Lemma 8.15: on a convex common domain, two continuous unit charts
spanning the simple top eigenspaces of a symmetric family agree up to one global sign `s₀`,
which is a fixed permutation `e` of the two component orientations. -/
theorem chart_sign_alignment (T : Z → E →L[ℝ] E)
    (hT : ∀ z, ((T z : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric) {g : ℝ} (hg : 0 < g)
    {A : Set Z} (hA : Convex ℝ A) {u₁ u₂ : Z → E}
    (hc₁ : ContinuousOn u₁ A) (hc₂ : ContinuousOn u₂ A)
    (he₁ : ∀ z ∈ A, IsGappedTopEigvec (T z) g (u₁ z))
    (he₂ : ∀ z ∈ A, IsGappedTopEigvec (T z) g (u₂ z)) :
    ∃ e : Bool ≃ Bool, ∀ b, ∀ z ∈ A, bsign b • u₁ z = bsign (e b) • u₂ z := by
  have hpm : ∀ z ∈ A, u₁ z = u₂ z ∨ u₁ z = -u₂ z := fun z hz =>
    eq_or_eq_neg_of_gapped_gapped (hT z) hg (he₂ z hz) (he₁ z hz)
  have hunit2 : ∀ z ∈ A, ‖u₂ z‖ = 1 := fun z hz => (he₂ z hz).1
  by_cases hpos : ∀ z ∈ A, u₁ z = u₂ z
  · exact ⟨Equiv.refl Bool, fun b z hz => by rw [hpos z hz]; rfl⟩
  · push Not at hpos
    obtain ⟨z₁, hz₁, hne₁⟩ := hpos
    have hneg : ∀ z ∈ A, u₁ z = -u₂ z := by
      by_contra hcon
      push Not at hcon
      obtain ⟨z₂, hz₂, hne₂⟩ := hcon
      have h1 : u₁ z₁ = -u₂ z₁ := (hpm z₁ hz₁).resolve_left hne₁
      have h2 : u₁ z₂ = u₂ z₂ := (hpm z₂ hz₂).resolve_right hne₂
      have hsq : ∀ z ∈ A, ⟪u₂ z, u₂ z⟫ = 1 := fun z hz => by
        rw [real_inner_self_eq_norm_sq, hunit2 z hz]; norm_num
      have hf : ContinuousOn (fun z => ⟪u₁ z, u₂ z⟫) A := hc₁.inner hc₂
      have hf1 : ⟪u₁ z₁, u₂ z₁⟫ = -1 := by rw [h1, inner_neg_left, hsq z₁ hz₁]
      have hf2 : ⟪u₁ z₂, u₂ z₂⟫ = 1 := by rw [h2, hsq z₂ hz₂]
      have hmem : (0 : ℝ) ∈ Set.Icc (⟪u₁ z₁, u₂ z₁⟫) (⟪u₁ z₂, u₂ z₂⟫) := by
        rw [hf1, hf2]; constructor <;> norm_num
      obtain ⟨z, hz, hfz⟩ := hA.isPreconnected.intermediate_value hz₁ hz₂ hf hmem
      simp only at hfz
      rcases hpm z hz with h | h
      · rw [h, hsq z hz] at hfz; norm_num at hfz
      · rw [h, inner_neg_left, hsq z hz] at hfz; norm_num at hfz
    refine ⟨⟨not, not, Bool.not_not, Bool.not_not⟩, fun b z hz => ?_⟩
    rw [hneg z hz]
    cases b <;> simp [bsign]

/-- From an `ℝ≥0∞` comparison with a finite right side to the real comparison. -/
private lemma toReal_le_of_le_ofReal_mul {a b : ℝ≥0∞} {p : ℝ} (hp : 0 ≤ p) (hb : b ≠ ∞)
    (h : a ≤ ENNReal.ofReal p * b) : a.toReal ≤ p * b.toReal := by
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb) h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp] at this

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
/-- The aligned comparison (8.42) between adjacent certified datasets, on the output ball. -/
theorem aligned_component_comparison (ν : Measure Z) (s₁ s₂ : Z → ℝ) (B₁ B₂ : Set Z)
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
    (h01 : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s₁ z))) ≠ 0)
    (htop1 : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s₁ z))) ≠ ∞)
    (h02 : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s₂ z))) ≠ 0)
    (htop2 : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s₂ z))) ≠ ∞)
    (c η t κ R : ℝ) (hκ : 0 ≤ κ) (hsens : ∀ z, |s₁ z - s₂ z| ≤ c)
    (htail1 : (gibbsLaw ν s₁ h01 htop1 : Measure Z).real B₁ᶜ ≤ η)
    (htail2 : (gibbsLaw ν s₂ h02 htop2 : Measure Z).real B₂ᶜ ≤ η)
    (hsize : (1 + Real.exp (2 * c)) * η < 1)
    (ht : Real.exp (2 * c) * η * Real.exp (2 * κ * R) ≤ t * (1 - (1 + Real.exp (2 * c)) * η))
    (u₁ u₂ : Z → E) (hu₁ : ∀ z ∈ B₁, ‖u₁ z‖ = 1) (b₁ b₂ : Bool)
    (hal : ∀ z ∈ B₁ ∩ B₂, bsign b₁ • u₁ z = bsign b₂ • u₂ z) (y : E) (hy : ‖y‖ ≤ R)
    (ht0 : 0 ≤ t) :
    component ν κ s₁ B₁ u₁ b₁ y ≤ (Real.exp c * (1 + t)) * component ν κ s₂ B₂ u₂ b₂ y := by
  have hsens12 : ∀ z, s₁ z ≤ c + s₂ z := fun z => by linarith [(abs_le.mp (hsens z)).2]
  have h1 := componentMass_le_common ν s₁ s₂ B₁ B₂ hB₁ hB₂ h01 htop1 h02 htop2 c η t κ R hκ
    hsens htail1 htail2 hsize ht u₁ hu₁ b₁ y hy
  have h2 := componentMass_common_compare ν s₁ s₂ (hB₁.inter hB₂) c κ hsens12 u₁ u₂ b₁ b₂ hal y
  have h3 : componentMass ν κ s₂ (B₁ ∩ B₂) u₂ b₂ y ≤ componentMass ν κ s₂ B₂ u₂ b₂ y :=
    lintegral_mono_set Set.inter_subset_right
  apply toReal_le_of_le_ofReal_mul (by positivity) (componentMass_ne_top ν hκ s₂ htop2 B₂ u₂ b₂ y)
  calc componentMass ν κ s₁ B₁ u₁ b₁ y
      ≤ ENNReal.ofReal (1 + t) * componentMass ν κ s₁ (B₁ ∩ B₂) u₁ b₁ y := h1
    _ ≤ ENNReal.ofReal (1 + t) * (ENNReal.ofReal (Real.exp c) *
          componentMass ν κ s₂ B₂ u₂ b₂ y) := mul_le_mul_right (h2.trans (mul_le_mul_right h3 _)) _
    _ = ENNReal.ofReal (Real.exp c * (1 + t)) * componentMass ν κ s₂ B₂ u₂ b₂ y := by
        rw [ENNReal.ofReal_mul (Real.exp_pos c).le]; ring

/-- **Lemma 8.15 (abstract form)**: for latent Gibbs weights `e^{score d}` with score
sensitivity `c`, convex measurable localization balls with Gibbs tail mass at most `η`, continuous
unit charts that are gapped top eigenvectors of a common symmetric family, and any `t`
dominating the tail factor (8.41), the symmetrized powered laws `p^sym` on the output ball are
`2αc + 2α log(1+t)`-private. -/
theorem lemma8_15_abstract {D : Type*} (adj : D → D → Prop) (ν : Measure Z)
    (score : D → Z → ℝ)
    (hZ0 : ∀ d, densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (score d z))) ≠ 0)
    (hZtop : ∀ d, densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (score d z))) ≠ ∞)
    (c η t κ R α : ℝ) (hκ : 0 ≤ κ) (hα : 0 ≤ α)
    (hsens : ∀ d d', adj d d' → ∀ z, |score d z - score d' z| ≤ c)
    (Ball : D → Set Z) (hmeas : ∀ d, MeasurableSet (Ball d)) (hconv : ∀ d, Convex ℝ (Ball d))
    (htail : ∀ d, (gibbsLaw ν (score d) (hZ0 d) (hZtop d) : Measure Z).real (Ball d)ᶜ ≤ η)
    (hsize : (1 + Real.exp (2 * c)) * η < 1)
    (ht : Real.exp (2 * c) * η * Real.exp (2 * κ * R) ≤ t * (1 - (1 + Real.exp (2 * c)) * η))
    (T : Z → E →L[ℝ] E) (hT : ∀ z, ((T z : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric)
    {g : ℝ} (hg : 0 < g) (u : D → Z → E) (hcont : ∀ d, ContinuousOn (u d) (Ball d))
    (heig : ∀ d, ∀ z ∈ Ball d, IsGappedTopEigvec (T z) g (u d z))
    [MeasurableSpace E] (μ : Measure E) (hball : ∀ᵐ y ∂μ, ‖y‖ ≤ R)
    (h0 : ∀ d, densityNormalizer μ (poweredDensity α (component ν κ (score d) (Ball d) (u d))) ≠ 0)
    (htop : ∀ d,
      densityNormalizer μ (poweredDensity α (component ν κ (score d) (Ball d) (u d))) ≠ ∞) :
    PurePrivacy1694.PureDP adj (2 * α * c + 2 * α * Real.log (1 + t))
      (fun d => poweredComponentLaw μ α (component ν κ (score d) (Ball d) (u d))
        (h0 d) (htop d)) := by
  intro d d' hadj S hS
  have hη0 : 0 ≤ η := le_trans measureReal_nonneg (htail d)
  have hpos1 : 0 < 1 - (1 + Real.exp (2 * c)) * η := by linarith
  have ht0 : 0 ≤ t := by
    by_contra hneg
    push Not at hneg
    have : t * (1 - (1 + Real.exp (2 * c)) * η) < 0 := mul_neg_of_neg_of_pos hneg hpos1
    have : 0 ≤ Real.exp (2 * c) * η * Real.exp (2 * κ * R) := by positivity
    linarith
  obtain ⟨e, he⟩ := chart_sign_alignment T hT hg ((hconv d).inter (hconv d'))
    ((hcont d).mono Set.inter_subset_left) ((hcont d').mono Set.inter_subset_right)
    (fun z hz => heig d z hz.1) (fun z hz => heig d' z hz.2)
  have hsens' : ∀ z, |score d' z - score d z| ≤ c := fun z => by
    rw [abs_sub_comm]; exact hsens d d' hadj z
  have hunit : ∀ d, ∀ z ∈ Ball d, ‖u d z‖ = 1 := fun d z hz => (heig d z hz).1
  have hJK : ∀ᵐ y ∂μ, ∀ b, component ν κ (score d) (Ball d) (u d) b y ≤
      (Real.exp c * (1 + t)) * component ν κ (score d') (Ball d') (u d') (e b) y := by
    filter_upwards [hball] with y hy
    intro b
    exact aligned_component_comparison ν (score d) (score d') (Ball d) (Ball d')
      (hmeas d) (hmeas d') (hZ0 d) (hZtop d) (hZ0 d') (hZtop d') c η t κ R hκ
      (hsens d d' hadj) (htail d) (htail d') hsize ht (u d) (u d') (hunit d) b (e b)
      (fun z hz => he b z hz) y hy ht0
  have hKJ : ∀ᵐ y ∂μ, ∀ b, component ν κ (score d') (Ball d') (u d') (e b) y ≤
      (Real.exp c * (1 + t)) * component ν κ (score d) (Ball d) (u d) b y := by
    filter_upwards [hball] with y hy
    intro b
    exact aligned_component_comparison ν (score d') (score d) (Ball d') (Ball d)
      (hmeas d') (hmeas d) (hZ0 d') (hZtop d') (hZ0 d) (hZtop d) c η t κ R hκ
      hsens' (htail d') (htail d) hsize ht (u d') (u d) (hunit d') (e b) b
      (fun z hz => (he b z ⟨hz.2, hz.1⟩).symm) y hy ht0
  have h := poweredComponentLaw_event_private μ α c t
    (component ν κ (score d) (Ball d) (u d)) (component ν κ (score d') (Ball d') (u d')) e
    hα ht0 (fun b y => component_nonneg _ _ _ _ _ b y) (fun b y => component_nonneg _ _ _ _ _ b y)
    (h0 d) (htop d) (h0 d') (htop d') hJK hKJ S hS
  rwa [show 2 * (α * (c + Real.log (1 + t))) = 2 * α * c + 2 * α * Real.log (1 + t) by ring] at h

/-- **Lemma 8.15** with the paper's constants: if the Gibbs tail is at most `η ≤ e^{-9n}`,
`(1 + e^{2c}) η ≤ 1/2` and `2κR ≤ 9n/2` (that is, `2R/σ² ≤ 9/2` with `κ = n/σ²`), the
symmetrized family is `2αc + 2α log(1 + 2e^{2c}e^{-9n/2})`-private. -/
theorem lemma8_15 {D : Type*} (adj : D → D → Prop) (ν : Measure Z) (score : D → Z → ℝ)
    (hZ0 : ∀ d, densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (score d z))) ≠ 0)
    (hZtop : ∀ d, densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (score d z))) ≠ ∞)
    (n : ℕ) (c η κ R α : ℝ) (hκ : 0 ≤ κ) (hα : 0 ≤ α)
    (hsens : ∀ d d', adj d d' → ∀ z, |score d z - score d' z| ≤ c)
    (Ball : D → Set Z) (hmeas : ∀ d, MeasurableSet (Ball d)) (hconv : ∀ d, Convex ℝ (Ball d))
    (htail : ∀ d, (gibbsLaw ν (score d) (hZ0 d) (hZtop d) : Measure Z).real (Ball d)ᶜ ≤ η)
    (hη : η ≤ Real.exp (-9 * n)) (hsize : (1 + Real.exp (2 * c)) * η ≤ 1 / 2)
    (hR : 2 * κ * R ≤ 9 * n / 2)
    (T : Z → E →L[ℝ] E) (hT : ∀ z, ((T z : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric)
    {g : ℝ} (hg : 0 < g) (u : D → Z → E) (hcont : ∀ d, ContinuousOn (u d) (Ball d))
    (heig : ∀ d, ∀ z ∈ Ball d, IsGappedTopEigvec (T z) g (u d z))
    [MeasurableSpace E] (μ : Measure E) (hball : ∀ᵐ y ∂μ, ‖y‖ ≤ R)
    (h0 : ∀ d, densityNormalizer μ (poweredDensity α (component ν κ (score d) (Ball d) (u d))) ≠ 0)
    (htop : ∀ d,
      densityNormalizer μ (poweredDensity α (component ν κ (score d) (Ball d) (u d))) ≠ ∞) :
    PurePrivacy1694.PureDP adj
      (2 * α * c + 2 * α * Real.log (1 + 2 * Real.exp (2 * c) * Real.exp (-9 * n / 2)))
      (fun d => poweredComponentLaw μ α (component ν κ (score d) (Ball d) (u d))
        (h0 d) (htop d)) := by
  apply lemma8_15_abstract adj ν score hZ0 hZtop c η _ κ R α hκ hα hsens Ball hmeas hconv
    htail (by linarith) _ T hT hg u hcont heig μ hball h0 htop
  have he1 : 0 < Real.exp (2 * c) * Real.exp (2 * κ * R) := by positivity
  have h1 : Real.exp (2 * c) * η * Real.exp (2 * κ * R) ≤
      Real.exp (2 * c) * Real.exp (-9 * n) * Real.exp (2 * κ * R) := by
    have := mul_le_mul_of_nonneg_left hη he1.le
    nlinarith
  have h2 : Real.exp (2 * κ * R) ≤ Real.exp (9 * n / 2) := Real.exp_le_exp.mpr hR
  have h3 : Real.exp (-9 * n) * Real.exp (9 * n / 2) = Real.exp (-9 * n / 2) := by
    rw [← Real.exp_add]; ring_nf
  have h4 : 0 ≤ 2 * Real.exp (2 * c) * Real.exp (-9 * n / 2) := by positivity
  calc Real.exp (2 * c) * η * Real.exp (2 * κ * R)
      ≤ Real.exp (2 * c) * Real.exp (-9 * n) * Real.exp (9 * n / 2) := by
        refine h1.trans ?_
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 * Real.exp (2 * c) * Real.exp (-9 * n / 2) * (1 / 2) := by
        rw [mul_assoc, h3]; ring
    _ ≤ 2 * Real.exp (2 * c) * Real.exp (-9 * n / 2) * (1 - (1 + Real.exp (2 * c)) * η) :=
        mul_le_mul_of_nonneg_left (by linarith) h4

end Lemma815

section Lemma815Normalized

open PurePrivacy1694.KS.Powered

variable {Z E : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The size condition `(1 + e^{2c}) η ≤ 1/2` of Lemma 8.15 forces `η < 1`. -/
theorem size_eta_lt_one {c η : ℝ} (h : (1 + Real.exp (2 * c)) * η ≤ 1 / 2) : η < 1 := by
  by_contra hη
  push Not at hη
  have := Real.exp_pos (2 * c)
  nlinarith

/-- **Lemma 8.15**, with the output normalizers derived rather than assumed: on a finite nonzero
output measure carried by the ball of radius `R`, the symmetrized family is
`2αc + 2α log(1 + 2e^{2c}e^{-9n/2})`-private. -/
theorem lemma8_15_normalized {D : Type*} (adj : D → D → Prop) (ν : Measure Z)
    (score : D → Z → ℝ)
    (hZ0 : ∀ d, densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (score d z))) ≠ 0)
    (hZtop : ∀ d, densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (score d z))) ≠ ∞)
    (n : ℕ) (c η κ R α : ℝ) (hκ : 0 ≤ κ) (hα : 0 ≤ α)
    (hsens : ∀ d d', adj d d' → ∀ z, |score d z - score d' z| ≤ c)
    (Ball : D → Set Z) (hmeas : ∀ d, MeasurableSet (Ball d)) (hconv : ∀ d, Convex ℝ (Ball d))
    (htail : ∀ d, (gibbsLaw ν (score d) (hZ0 d) (hZtop d) : Measure Z).real (Ball d)ᶜ ≤ η)
    (hη : η ≤ Real.exp (-9 * n)) (hsize : (1 + Real.exp (2 * c)) * η ≤ 1 / 2)
    (hR : 2 * κ * R ≤ 9 * n / 2)
    (T : Z → E →L[ℝ] E) (hT : ∀ z, ((T z : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric)
    {g : ℝ} (hg : 0 < g) (u : D → Z → E) (hcont : ∀ d, ContinuousOn (u d) (Ball d))
    (heig : ∀ d, ∀ z ∈ Ball d, IsGappedTopEigvec (T z) g (u d z))
    [MeasurableSpace E] (μ : Measure E) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    (hball : ∀ᵐ y ∂μ, ‖y‖ ≤ R) :
    PurePrivacy1694.PureDP adj
      (2 * α * c + 2 * α * Real.log (1 + 2 * Real.exp (2 * c) * Real.exp (-9 * n / 2)))
      (fun d => poweredComponentLaw μ α (component ν κ (score d) (Ball d) (u d))
        (component_normalizer ν (score d) (hZ0 d) (hZtop d) (hmeas d)
          (fun z hz => (heig d z hz).1) hκ hα (htail d) (size_eta_lt_one hsize) μ hμ
          hball).1.1
        (component_normalizer ν (score d) (hZ0 d) (hZtop d) (hmeas d)
          (fun z hz => (heig d z hz).1) hκ hα (htail d) (size_eta_lt_one hsize) μ hμ
          hball).1.2) :=
  lemma8_15 adj ν score hZ0 hZtop n c η κ R α hκ hα hsens Ball hmeas hconv htail hη hsize hR
    T hT hg u hcont heig μ hball _ _

end Lemma815Normalized

/-! ## Lemma 8.16, the pointwise envelope of Lemma 8.21, and (A.54) -/

section Lemma816

open PurePrivacy1694.KS.Powered PurePrivacy1694.KS.GaussianEnvelope
  PurePrivacy1694.KS.PoweredComparison

variable {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E]

/-- The Gaussian pair kernel `φ_σ(y - φ(z)) + φ_σ(y + φ(z))` of (8.45), constant omitted. -/
def pairKernel (κ : ℝ) (φ : Z → E) (z : Z) (y : E) : ℝ≥0∞ :=
  ENNReal.ofReal (gaussianKernel κ y (φ z) + gaussianKernel κ y (-φ z))

/-- The density of `p_G^{B_R}`: the comparison law (8.45) powered (unnormalized form `q_G^α`
with `q_G = weightedMixture ν s (pairKernel κ φ)`), restricted to the output domain `μ` and
renormalized. -/
def fullDensity (μ : Measure E) (ν : Measure Z) (α κ : ℝ) (s : Z → ℝ) (φ : Z → E) (y : E) : ℝ :=
  (normalizedValue μ (poweredWeightedDensity ν α s (pairKernel κ φ)) y).toReal

/-- The density of the localized law `p^loc ∝ (J⁺ + J⁻)^α` of (8.44). -/
def locDensity (μ : Measure E) (ν : Measure Z) (α κ : ℝ) (s : Z → ℝ) (B : Set Z) (u : Z → E)
    (y : E) : ℝ :=
  (normalizedValue μ (poweredSumDensity α (component ν κ s B u true)
    (component ν κ s B u false)) y).toReal

/-- The density of the symmetrized law `p^sym ∝ (J⁺)^α + (J⁻)^α` of (8.37). -/
def symDensity (μ : Measure E) (ν : Measure Z) (α κ : ℝ) (s : Z → ℝ) (B : Set Z) (u : Z → E)
    (y : E) : ℝ :=
  (normalizedValue μ (poweredDensity α (component ν κ s B u)) y).toReal

/-- The density of the public Gaussian reference `p_ref` of (8.52). -/
def refDensity (μ : Measure E) (α κ : ℝ) (y : E) : ℝ :=
  (normalizedValue μ (referenceDensity α κ) y).toReal

omit [MeasurableSpace E] in
/-- `normalizedValue` is the density of the normalized law. -/
theorem normalizedDensity_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ≥0∞) (h0 : densityNormalizer μ f ≠ 0) (htop : densityNormalizer μ f ≠ ∞) :
    (normalizedDensity μ f h0 htop : Measure Ω) = μ.withDensity (normalizedValue μ f) := by
  change (densityNormalizer μ f)⁻¹ • μ.withDensity f = _
  rw [← withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr h0)]
  rfl

omit [MeasurableSpace Z] [MeasurableSpace E] in
private lemma pair_sum_eq (κ : ℝ) (y v : E) :
    ENNReal.ofReal (gaussianKernel κ y (bsign true • v)) +
        ENNReal.ofReal (gaussianKernel κ y (bsign false • v)) =
      ENNReal.ofReal (gaussianKernel κ y v + gaussianKernel κ y (-v)) := by
  rw [ENNReal.ofReal_add (gaussianKernel_pos _ _ _).le (gaussianKernel_pos _ _ _).le]
  simp [bsign]

omit [MeasurableSpace E] in
private lemma pair_ratio {κ R : ℝ} (hκ : 0 ≤ κ) {y v w : E} (hy : ‖y‖ ≤ R) (hv : ‖v‖ = 1)
    (hw : ‖w‖ = 1) :
    gaussianKernel κ y v + gaussianKernel κ y (-v) ≤
      Real.exp (2 * κ * R) * (gaussianKernel κ y w + gaussianKernel κ y (-w)) := by
  have h1 := gaussianKernel_unit_ratio κ R y v w hκ hy hv hw
  have h2 := gaussianKernel_unit_ratio κ R y (-v) (-w) hκ hy (by rw [norm_neg, hv])
    (by rw [norm_neg, hw])
  linarith

/-- The pointwise mass comparison in the proof of Lemma 8.16: on the output ball,
`J⁺ + J⁻ ≤ q ≤ (1 + θ)(J⁺ + J⁻)`. -/
theorem localization_mass_bounds [BorelSpace E] (ν : Measure Z) (s : Z → ℝ) (hs : Measurable s)
    (hZ0 : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))) ≠ 0)
    (hZtop : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))) ≠ ∞)
    {B : Set Z} (hB : MeasurableSet B) (u φ : Z → E) (hum : AEMeasurable u (ν.restrict B))
    (hφ : ∀ z, ‖φ z‖ = 1) (hφu : ∀ z ∈ B, φ z = u z ∨ φ z = -u z)
    {η θ κ R : ℝ} (hκ : 0 ≤ κ) (htail : (gibbsLaw ν s hZ0 hZtop : Measure Z).real Bᶜ ≤ η)
    (hη : η < 1) (hθ : η * Real.exp (2 * κ * R) ≤ θ * (1 - η)) (y : E) (hy : ‖y‖ ≤ R) :
    componentMass ν κ s B u true y + componentMass ν κ s B u false y ≤
        weightedMixture ν s (pairKernel κ φ) y ∧
      weightedMixture ν s (pairKernel κ φ) y ≤
        ENNReal.ofReal (1 + θ) *
          (componentMass ν κ s B u true y + componentMass ν κ s B u false y) := by
  have hkc : ∀ b : Bool,
      Continuous fun v : E => ENNReal.ofReal (gaussianKernel κ y (bsign b • v)) := by
    intro b
    exact ENNReal.continuous_ofReal.comp (by unfold gaussianKernel; fun_prop)
  have hmeasT : AEMeasurable
      (fun z => gibbsWeight s z * ENNReal.ofReal (gaussianKernel κ y (bsign true • u z)))
      (ν.restrict B) :=
    (hs.exp.ennreal_ofReal.aemeasurable).mul ((hkc true).measurable.comp_aemeasurable hum)
  have hsum : componentMass ν κ s B u true y + componentMass ν κ s B u false y =
      ∫⁻ z in B, gibbsWeight s z * pairKernel κ φ z y ∂ν := by
    unfold componentMass
    rw [← lintegral_add_left' hmeasT]
    apply setLIntegral_congr_fun hB
    intro z hz
    dsimp only
    rw [← mul_add, pair_sum_eq]
    congr 1
    unfold pairKernel
    rcases hφu z hz with h | h
    · rw [h]
    · rw [h, neg_neg, add_comm]
  set Zs := latentMass ν s Set.univ with hZs
  have hZsTop : Zs ≠ ∞ := by rw [hZs, latentMass_univ]; exact hZtop
  have hZs0 : Zs ≠ 0 := by rw [hZs, latentMass_univ]; exact hZ0
  have hfin : ∀ S, latentMass ν s S ≠ ∞ := fun S =>
    ne_top_of_le_ne_top hZsTop (latentMass_le_univ ν s S)
  have hη0 : 0 ≤ η := le_trans measureReal_nonneg htail
  have hWc := latentMass_le_of_tail ν s hZ0 hZtop hB.compl htail
  have hsplit : latentMass ν s B + latentMass ν s Bᶜ = Zs := by
    unfold latentMass
    rw [lintegral_add_compl _ hB, hZs, latentMass, Measure.restrict_univ]
  have hzpos : 0 < Zs.toReal := ENNReal.toReal_pos hZs0 hZsTop
  have hrc : (latentMass ν s Bᶜ).toReal ≤ η * Zs.toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZsTop) hWc
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη0] at this
  have hrB : (1 - η) * Zs.toReal ≤ (latentMass ν s B).toReal := by
    have h1 : (latentMass ν s B).toReal + (latentMass ν s Bᶜ).toReal = Zs.toReal := by
      rw [← ENNReal.toReal_add (hfin _) (hfin _), hsplit]
    nlinarith
  have hθ0 : 0 ≤ θ := by
    by_contra hneg
    push Not at hneg
    have : θ * (1 - η) < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
    have : 0 ≤ η * Real.exp (2 * κ * R) := by positivity
    linarith
  have hIAfin : ∫⁻ z in B, gibbsWeight s z * pairKernel κ φ z y ∂ν ≠ ∞ := by
    rw [← hsum]
    exact ENNReal.add_ne_top.mpr ⟨componentMass_ne_top ν hκ s hZtop B u true y,
      componentMass_ne_top ν hκ s hZtop B u false y⟩
  constructor
  · rw [hsum]
    exact setLIntegral_le_lintegral B _
  · have hmain := restore_tail ν (gibbsWeight s) (fun z => pairKernel κ φ z y) B Set.univ hB
      MeasurableSet.univ (Set.subset_univ B) (ENNReal.ofReal (Real.exp (2 * κ * R)))
      (ENNReal.ofReal θ) ENNReal.ofReal_ne_top ?_ (fun _ => ENNReal.ofReal_ne_top)
      (fun h => by
        have : (latentMass ν s B).toReal = 0 := by unfold latentMass; rw [h]; rfl
        nlinarith)
      (hfin B) hIAfin ?_
    · rw [Measure.restrict_univ] at hmain
      rw [hsum, ENNReal.ofReal_add zero_le_one hθ0, ENNReal.ofReal_one]
      exact hmain
    · intro z _ z' _
      unfold pairKernel
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal (pair_ratio hκ hy (hφ z) (hφ z'))
    · rw [← Set.compl_eq_univ_sdiff]
      apply ofReal_mul_le_ofReal_mul (Real.exp_pos _).le hθ0 (hfin _) (hfin _)
      calc Real.exp (2 * κ * R) * (latentMass ν s Bᶜ).toReal
          ≤ Real.exp (2 * κ * R) * (η * Zs.toReal) :=
            mul_le_mul_of_nonneg_left hrc (Real.exp_pos _).le
        _ = (η * Real.exp (2 * κ * R)) * Zs.toReal := by ring
        _ ≤ (θ * (1 - η)) * Zs.toReal := mul_le_mul_of_nonneg_right hθ hzpos.le
        _ = θ * ((1 - η) * Zs.toReal) := by ring
        _ ≤ θ * (latentMass ν s B).toReal := mul_le_mul_of_nonneg_left hrB hθ0

/-- **Lemma 8.16 (abstract form).** If the Gibbs tail outside the ball `B` is at most `η < 1`,
`η e^{2κR} ≤ θ(1 - η)`, the chart `u` is a.e.-measurable and unit on `B`, and the tie-broken unit
eigenvector `φ` equals `±u` on `B`, then on the output ball the localized density `p^loc` and the
density of `p_G^{B_R}` are within `(1 + θ)^{±α}`. -/
theorem lemma8_16_abstract [BorelSpace E] (ν : Measure Z) (s : Z → ℝ) (hs : Measurable s)
    (hZ0 : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))) ≠ 0)
    (hZtop : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))) ≠ ∞)
    {B : Set Z} (hB : MeasurableSet B) (u φ : Z → E) (hum : AEMeasurable u (ν.restrict B))
    (hu : ∀ z ∈ B, ‖u z‖ = 1) (hφ : ∀ z, ‖φ z‖ = 1) (hφu : ∀ z ∈ B, φ z = u z ∨ φ z = -u z)
    {η θ κ R α : ℝ} (hκ : 0 ≤ κ) (hα : 0 ≤ α)
    (htail : (gibbsLaw ν s hZ0 hZtop : Measure Z).real Bᶜ ≤ η) (hη : η < 1)
    (hθ : η * Real.exp (2 * κ * R) ≤ θ * (1 - η))
    (μ : Measure E) [IsFiniteMeasure μ] (hμ : μ ≠ 0) (hball : ∀ᵐ y ∂μ, ‖y‖ ≤ R)
    (y : E) (hy : ‖y‖ ≤ R) :
    (1 + θ) ^ (-α) * fullDensity μ ν α κ s φ y ≤ locDensity μ ν α κ s B u y ∧
      locDensity μ ν α κ s B u y ≤ (1 + θ) ^ α * fullDensity μ ν α κ s φ y := by
  have hη0 : 0 ≤ η := le_trans measureReal_nonneg htail
  have hθ0 : 0 ≤ θ := by
    by_contra hneg
    push Not at hneg
    have : θ * (1 - η) < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
    have : 0 ≤ η * Real.exp (2 * κ * R) := by positivity
    linarith
  set floc := poweredSumDensity α (component ν κ s B u true) (component ν κ s B u false)
  set ffull := poweredWeightedDensity ν α s (pairKernel κ φ)
  have hrel : ∀ y', ‖y'‖ ≤ R → floc y' ≤ ffull y' ∧
      ffull y' ≤ ENNReal.ofReal ((1 + θ) ^ α) * floc y' := by
    intro y' hy'
    obtain ⟨hlo, hhi⟩ := localization_mass_bounds ν s hs hZ0 hZtop hB u φ hum hφ hφu hκ htail
      hη hθ y' hy'
    have hT := componentMass_ne_top ν hκ s hZtop B u true y'
    have hF := componentMass_ne_top ν hκ s hZtop B u false y'
    have hfloc : floc y' =
        (componentMass ν κ s B u true y' + componentMass ν κ s B u false y') ^ α := by
      simp only [floc, poweredSumDensity, component]
      rw [← ENNReal.toReal_add hT hF,
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα,
        ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hT, hF⟩)]
    constructor
    · rw [hfloc]; exact ENNReal.rpow_le_rpow hlo hα
    · rw [hfloc]
      calc ffull y' = (weightedMixture ν s (pairKernel κ φ) y') ^ α := rfl
        _ ≤ (ENNReal.ofReal (1 + θ) *
              (componentMass ν κ s B u true y' + componentMass ν κ s B u false y')) ^ α :=
            ENNReal.rpow_le_rpow hhi hα
        _ = ENNReal.ofReal ((1 + θ) ^ α) *
              (componentMass ν κ s B u true y' + componentMass ν κ s B u false y') ^ α := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hα,
              ENNReal.ofReal_rpow_of_nonneg (by linarith) hα]
  obtain ⟨_, ⟨hl0, hltop⟩⟩ := component_normalizer ν s hZ0 hZtop hB hu hκ hα htail hη μ hμ hball
  have hf0 : densityNormalizer μ ffull ≠ 0 :=
    ne_bot_of_le_ne_bot hl0 (lintegral_mono_ae (hball.mono fun y' hy' => (hrel y' hy').1))
  have hftop : densityNormalizer μ ffull ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hltop)
      ((lintegral_mono_ae (hball.mono fun y' hy' => (hrel y' hy').2)).trans_eq
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top))
  obtain ⟨h1, h2⟩ := hrel y hy
  have hA := normalizedValue_le μ floc ffull 1 (ENNReal.ofReal ((1 + θ) ^ α))
    ENNReal.ofReal_ne_top hl0 hltop hf0 hftop (hball.mono fun y' hy' => (hrel y' hy').2) y
    (by rw [one_mul]; exact h1)
  have hB' := normalizedValue_le μ ffull floc (ENNReal.ofReal ((1 + θ) ^ α)) 1
    ENNReal.one_ne_top hf0 hftop hl0 hltop
    (hball.mono fun y' hy' => by rw [one_mul]; exact (hrel y' hy').1) y h2
  rw [mul_one] at hA
  rw [one_mul] at hB'
  have hlfin : normalizedValue μ floc y ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hl0) ENNReal.ofReal_ne_top
  have hffin : normalizedValue μ ffull y ≠ ∞ := by
    apply ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hf0)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h2
  have hpow : 0 < (1 + θ) ^ α := Real.rpow_pos_of_pos (by linarith) α
  have hAr := toReal_le_of_le_ofReal_mul hpow.le hffin hA
  have hBr := toReal_le_of_le_ofReal_mul hpow.le hlfin hB'
  refine ⟨?_, hAr⟩
  rw [Real.rpow_neg (by linarith)]
  calc ((1 + θ) ^ α)⁻¹ * fullDensity μ ν α κ s φ y
      ≤ ((1 + θ) ^ α)⁻¹ * ((1 + θ) ^ α * locDensity μ ν α κ s B u y) :=
        mul_le_mul_of_nonneg_left hBr (inv_nonneg.mpr hpow.le)
    _ = locDensity μ ν α κ s B u y := by rw [← mul_assoc, inv_mul_cancel₀ hpow.ne', one_mul]

/-- **Lemma 8.16** with the paper's constants: a Gibbs tail `η ≤ e^{-9n}`, `η ≤ 1/2` and
`2κR ≤ 9n/2` give the comparison with `θ_n = 2e^{-9n/2}`. -/
theorem lemma8_16 [BorelSpace E] (ν : Measure Z) (s : Z → ℝ) (hs : Measurable s)
    (hZ0 : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))) ≠ 0)
    (hZtop : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))) ≠ ∞)
    {B : Set Z} (hB : MeasurableSet B) (u φ : Z → E) (hum : AEMeasurable u (ν.restrict B))
    (hu : ∀ z ∈ B, ‖u z‖ = 1) (hφ : ∀ z, ‖φ z‖ = 1) (hφu : ∀ z ∈ B, φ z = u z ∨ φ z = -u z)
    (n : ℕ) {η κ R α : ℝ} (hκ : 0 ≤ κ) (hα : 0 ≤ α)
    (htail : (gibbsLaw ν s hZ0 hZtop : Measure Z).real Bᶜ ≤ η)
    (hη : η ≤ Real.exp (-9 * n)) (hη2 : η ≤ 1 / 2) (hR : 2 * κ * R ≤ 9 * n / 2)
    (μ : Measure E) [IsFiniteMeasure μ] (hμ : μ ≠ 0) (hball : ∀ᵐ y ∂μ, ‖y‖ ≤ R)
    (y : E) (hy : ‖y‖ ≤ R) :
    (1 + 2 * Real.exp (-9 * n / 2)) ^ (-α) * fullDensity μ ν α κ s φ y ≤
        locDensity μ ν α κ s B u y ∧
      locDensity μ ν α κ s B u y ≤
        (1 + 2 * Real.exp (-9 * n / 2)) ^ α * fullDensity μ ν α κ s φ y := by
  apply lemma8_16_abstract ν s hs hZ0 hZtop hB u φ hum hu hφ hφu hκ hα htail (by linarith) _
    μ hμ hball y hy
  have h2 : Real.exp (2 * κ * R) ≤ Real.exp (9 * n / 2) := Real.exp_le_exp.mpr hR
  have h3 : Real.exp (-9 * n) * Real.exp (9 * n / 2) = Real.exp (-9 * n / 2) := by
    rw [← Real.exp_add]; ring_nf
  calc η * Real.exp (2 * κ * R) ≤ Real.exp (-9 * n) * Real.exp (2 * κ * R) :=
        mul_le_mul_of_nonneg_right hη (Real.exp_pos _).le
    _ ≤ Real.exp (-9 * n) * Real.exp (9 * n / 2) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = 2 * Real.exp (-9 * n / 2) * (1 / 2) := by rw [h3]; ring
    _ ≤ 2 * Real.exp (-9 * n / 2) * (1 - η) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

omit [MeasurableSpace Z] [InnerProductSpace ℝ E] in
/-- The public reference density has a positive finite normalizer on any finite nonzero output
measure carried by the ball of radius `R`. -/
theorem reference_normalizer_ball (μ : Measure E) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {κ R α : ℝ} (hκ : 0 ≤ κ) (hα : 0 ≤ α) (hball : ∀ᵐ y ∂μ, ‖y‖ ≤ R) :
    densityNormalizer μ (referenceDensity α κ) ≠ 0 ∧
      densityNormalizer μ (referenceDensity α κ) ≠ ∞ := by
  have hbase : ∀ y' : E, ‖y'‖ ≤ R →
      2 * Real.exp (-κ * (R ^ 2 + 1) / 2) ≤ pairBaseline κ y' ∧ pairBaseline κ y' ≤ 2 := by
    intro y' hy'
    unfold pairBaseline
    have hn : ‖y'‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy' 2
    constructor
    · have : -κ * (R ^ 2 + 1) / 2 ≤ -κ * (‖y'‖ ^ 2 + 1) / 2 := by nlinarith
      linarith [Real.exp_le_exp.mpr this]
    · have : -κ * (‖y'‖ ^ 2 + 1) / 2 ≤ 0 := by
        have : 0 ≤ κ * (‖y'‖ ^ 2 + 1) := by positivity
        linarith
      linarith [Real.exp_le_one_iff.mpr this]
  constructor
  · apply normalizer_ne_zero_of_lower μ hμ _ (c := (2 * Real.exp (-κ * (R ^ 2 + 1) / 2)) ^ α)
      (by positivity)
    filter_upwards [hball] with y' hy'
    simp only [referenceDensity]
    rw [ENNReal.ofReal_rpow_of_nonneg (by unfold pairBaseline; positivity) hα]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) (hbase y' hy').1 hα)
  · apply normalizer_ne_top_of_upper μ _ (C := ENNReal.ofReal ((2 : ℝ) ^ α)) ENNReal.ofReal_ne_top
    filter_upwards [hball] with y' hy'
    simp only [referenceDensity]
    rw [ENNReal.ofReal_rpow_of_nonneg (by unfold pairBaseline; positivity) hα]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (by unfold pairBaseline; positivity) (hbase y' hy').2 hα)

/-- **Lemma 8.21, pointwise envelope.** For unit decoded vectors, the density of `p_G^{B_R}` is
within `e^{±ακR}` of the Gaussian reference density on the output ball (`ακR = b_σ n`). -/
theorem lemma8_21_density (ν : Measure Z) (s : Z → ℝ)
    (hZ0 : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))) ≠ 0)
    (hZtop : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))) ≠ ∞)
    (φ : Z → E) (hφ : ∀ z, ‖φ z‖ = 1) {κ R α : ℝ} (hκ : 0 ≤ κ) (hα : 0 ≤ α)
    (μ : Measure E) [IsFiniteMeasure μ] (hμ : μ ≠ 0) (hball : ∀ᵐ y ∂μ, ‖y‖ ≤ R)
    (y : E) (hy : ‖y‖ ≤ R) :
    Real.exp (-(α * κ * R)) * refDensity μ α κ y ≤ fullDensity μ ν α κ s φ y ∧
      fullDensity μ ν α κ s φ y ≤ Real.exp (α * κ * R) * refDensity μ α κ y := by
  set Zs := densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))) with hZs
  set ZA := Zs ^ α with hZA
  have hZA0 : ZA ≠ 0 := by
    simp only [hZA, ne_eq, ENNReal.rpow_eq_zero_iff, hZ0, false_and, false_or, not_and, not_lt]
    intro h; exact absurd h hZtop
  have hZAtop : ZA ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hα hZtop
  set e := ENNReal.ofReal (Real.exp (α * κ * R)) with he
  set fref := (referenceDensity α κ : E → ℝ≥0∞)
  set ffull := poweredWeightedDensity ν α s (pairKernel κ φ)
  have hrel : ∀ y', ‖y'‖ ≤ R → ZA * fref y' ≤ ffull y' ∧ ffull y' ≤ (ZA * e) * fref y' := by
    intro y' hy'
    have hlo : Zs * ENNReal.ofReal (pairBaseline κ y') ≤
        weightedMixture ν s (pairKernel κ φ) y' := by
      rw [hZs, densityNormalizer, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono
      intro z
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
        (gaussianPair_bounds κ R y' (φ z) hκ hy' (hφ z)).1) _
    have hhi : weightedMixture ν s (pairKernel κ φ) y' ≤
        Zs * ENNReal.ofReal (Real.exp (κ * R) * pairBaseline κ y') := by
      rw [hZs, densityNormalizer, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono
      intro z
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
        (gaussianPair_bounds κ R y' (φ z) hκ hy' (hφ z)).2) _
    constructor
    · calc ZA * fref y' = (Zs * ENNReal.ofReal (pairBaseline κ y')) ^ α := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hα, ← hZA]; rfl
        _ ≤ ffull y' := ENNReal.rpow_le_rpow hlo hα
    · calc ffull y' ≤ (Zs * ENNReal.ofReal (Real.exp (κ * R) * pairBaseline κ y')) ^ α :=
            ENNReal.rpow_le_rpow hhi hα
        _ = (ZA * e) * fref y' := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hα, ENNReal.ofReal_mul (Real.exp_pos _).le,
              ENNReal.mul_rpow_of_nonneg _ _ hα, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
              ← Real.exp_mul, he, show κ * R * α = α * κ * R by ring, ← hZA]
            simp only [fref, referenceDensity]
            ring
  obtain ⟨hr0, hrtop⟩ := reference_normalizer_ball μ hμ hκ hα hball
  have hf0 : densityNormalizer μ ffull ≠ 0 := by
    have hle : ZA * densityNormalizer μ fref ≤ densityNormalizer μ ffull := by
      rw [densityNormalizer, densityNormalizer, ← lintegral_const_mul' _ _ hZAtop]
      exact lintegral_mono_ae (hball.mono fun y' hy' => (hrel y' hy').1)
    exact ne_bot_of_le_ne_bot (mul_ne_zero hZA0 hr0) hle
  have hftop : densityNormalizer μ ffull ≠ ∞ := by
    have hle : densityNormalizer μ ffull ≤ (ZA * e) * densityNormalizer μ fref := by
      rw [densityNormalizer, densityNormalizer,
        ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top hZAtop ENNReal.ofReal_ne_top)]
      exact lintegral_mono_ae (hball.mono fun y' hy' => (hrel y' hy').2)
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hZAtop ENNReal.ofReal_ne_top) hrtop) hle
  have hinv : ZA⁻¹ * ZA = 1 := ENNReal.inv_mul_cancel hZA0 hZAtop
  have hdown : ∀ y', ‖y'‖ ≤ R → fref y' ≤ ZA⁻¹ * ffull y' := by
    intro y' hy'
    calc fref y' = ZA⁻¹ * (ZA * fref y') := by rw [← mul_assoc, hinv, one_mul]
      _ ≤ ZA⁻¹ * ffull y' := mul_le_mul_right (hrel y' hy').1 _
  obtain ⟨h1, h2⟩ := hrel y hy
  have hU := normalizedValue_le μ ffull fref (ZA * e) ZA⁻¹ (ENNReal.inv_ne_top.mpr hZA0)
    hf0 hftop hr0 hrtop (hball.mono fun y' hy' => hdown y' hy') y h2
  have hL := normalizedValue_le μ fref ffull ZA⁻¹ (ZA * e)
    (ENNReal.mul_ne_top hZAtop ENNReal.ofReal_ne_top) hr0 hrtop hf0 hftop
    (hball.mono fun y' hy' => (hrel y' hy').2) y (hdown y hy)
  have hc1 : ZA⁻¹ * (ZA * e) = e := by rw [← mul_assoc, hinv, one_mul]
  have hc2 : ZA * e * ZA⁻¹ = e := by rw [mul_comm, hc1]
  rw [hc1] at hU
  rw [hc2] at hL
  have hrfin : normalizedValue μ fref y ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hr0) (by
      simp only [fref, referenceDensity]
      exact ENNReal.rpow_ne_top_of_nonneg hα ENNReal.ofReal_ne_top)
  have hffin : normalizedValue μ ffull y ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hf0) (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hZAtop ENNReal.ofReal_ne_top)
        (by simp only [fref, referenceDensity]
            exact ENNReal.rpow_ne_top_of_nonneg hα ENNReal.ofReal_ne_top)) h2)
  have hUr := toReal_le_of_le_ofReal_mul (Real.exp_pos _).le hrfin hU
  have hLr := toReal_le_of_le_ofReal_mul (Real.exp_pos _).le hffin hL
  refine ⟨?_, hUr⟩
  calc Real.exp (-(α * κ * R)) * refDensity μ α κ y
      ≤ Real.exp (-(α * κ * R)) * (Real.exp (α * κ * R) * fullDensity μ ν α κ s φ y) :=
        mul_le_mul_of_nonneg_left hLr (Real.exp_pos _).le
    _ = fullDensity μ ν α κ s φ y := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- **(A.54), density level**: for one RIP sketch, if `p̄ ≤ e^ξ p^sym` on the output ball
((A.42)), then Lemmas 8.17, 8.16 and 8.21 and the margin `e^ξ 2^{1-α}(1+θ)^α ≤ 2e^{2ξ}` give
`p̄ ≤ 2e^{2ξ} e^{ακR} p_ref` there. -/
theorem comparison_density_envelope [BorelSpace E] (ν : Measure Z) (s : Z → ℝ)
    (hs : Measurable s)
    (hZ0 : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))) ≠ 0)
    (hZtop : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))) ≠ ∞)
    {B : Set Z} (hB : MeasurableSet B) (u φ : Z → E) (hum : AEMeasurable u (ν.restrict B))
    (hu : ∀ z ∈ B, ‖u z‖ = 1) (hφ : ∀ z, ‖φ z‖ = 1) (hφu : ∀ z ∈ B, φ z = u z ∨ φ z = -u z)
    {η θ κ R α ξ : ℝ} (hκ : 0 ≤ κ) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (htail : (gibbsLaw ν s hZ0 hZtop : Measure Z).real Bᶜ ≤ η) (hη : η < 1)
    (hθ : η * Real.exp (2 * κ * R) ≤ θ * (1 - η))
    (hutil : Real.exp ξ * (2 : ℝ) ^ (1 - α) * (1 + θ) ^ α ≤ 2 * Real.exp (2 * ξ))
    (μ : Measure E) [IsFiniteMeasure μ] (hμ : μ ≠ 0) (hball : ∀ᵐ y ∂μ, ‖y‖ ≤ R)
    (pbar : ℝ) (y : E) (hy : ‖y‖ ≤ R)
    (hpbar : pbar ≤ Real.exp ξ * symDensity μ ν α κ s B u y) :
    pbar ≤ 2 * Real.exp (2 * ξ) * Real.exp (α * κ * R) * refDensity μ α κ y := by
  obtain ⟨_, ⟨hl0, hltop⟩⟩ := component_normalizer ν s hZ0 hZtop hB hu hκ hα htail hη μ hμ hball
  have h817 := (lemma8_17_density μ α (component ν κ s B u true) (component ν κ s B u false)
    (Filter.Eventually.of_forall fun _ => component_nonneg _ _ _ _ _ _ _)
    (Filter.Eventually.of_forall fun _ => component_nonneg _ _ _ _ _ _ _) hα hα1 hl0 hltop y
    (component_nonneg _ _ _ _ _ _ _) (component_nonneg _ _ _ _ _ _ _)).2
  rw [sumPoweredDensity_eq_poweredDensity] at h817
  change symDensity μ ν α κ s B u y ≤ (2 : ℝ) ^ (1 - α) * locDensity μ ν α κ s B u y at h817
  have h816 := (lemma8_16_abstract ν s hs hZ0 hZtop hB u φ hum hu hφ hφu hκ hα htail hη hθ
    μ hμ hball y hy).2
  have h821 := (lemma8_21_density ν s hZ0 hZtop φ hφ hκ hα μ hμ hball y hy).2
  have hr0 : 0 ≤ refDensity μ α κ y := ENNReal.toReal_nonneg
  have hp1 : 0 ≤ (2 : ℝ) ^ (1 - α) := Real.rpow_nonneg (by norm_num) _
  have hp2 : 0 ≤ (1 + θ) ^ α := by
    have hη0 : 0 ≤ η := le_trans measureReal_nonneg htail
    have hθ0 : 0 ≤ θ := by
      by_contra hneg
      push Not at hneg
      have : θ * (1 - η) < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
      have : 0 ≤ η * Real.exp (2 * κ * R) := by positivity
      linarith
    exact Real.rpow_nonneg (by linarith) _
  have he := (Real.exp_pos ξ).le
  calc pbar ≤ Real.exp ξ * symDensity μ ν α κ s B u y := hpbar
    _ ≤ Real.exp ξ * ((2 : ℝ) ^ (1 - α) * ((1 + θ) ^ α *
          (Real.exp (α * κ * R) * refDensity μ α κ y))) := by
        apply mul_le_mul_of_nonneg_left _ he
        refine h817.trans (mul_le_mul_of_nonneg_left (h816.trans ?_) hp1)
        exact mul_le_mul_of_nonneg_left h821 hp2
    _ = (Real.exp ξ * (2 : ℝ) ^ (1 - α) * (1 + θ) ^ α) *
          (Real.exp (α * κ * R) * refDensity μ α κ y) := by ring
    _ ≤ (2 * Real.exp (2 * ξ)) * (Real.exp (α * κ * R) * refDensity μ α κ y) :=
        mul_le_mul_of_nonneg_right hutil (mul_nonneg (Real.exp_pos _).le hr0)
    _ = 2 * Real.exp (2 * ξ) * Real.exp (α * κ * R) * refDensity μ α κ y := by ring

end Lemma816

/-! ## Label laws: (A.54) after averaging and rounding, and (A.55)–(A.56) -/

section Labels

open PurePrivacy1694.KS.Powered PurePrivacy1694.KS.GaussianEnvelope
  PurePrivacy1694.KS.PoweredComparison PurePrivacy1694.KS.FiniteRepair SBM1694FiniteWalk

variable {Ω : Type*} [Fintype Ω]

omit [Fintype Ω] in
/-- Averaging dominated densities over a probability law of sketches and rounding them with a
common kernel preserves the domination of every label mass. -/
theorem rounded_mass_le {E Θ : Type*} [MeasurableSpace E] [MeasurableSpace Θ]
    (π : Measure Θ) [IsProbabilityMeasure π] (μ : Measure E)
    (pbar : Θ → E → ℝ≥0∞) (pref : E → ℝ≥0∞) (ρ : E → PMF Ω) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hdom : ∀ᵐ t ∂π, ∀ᵐ y ∂μ, pbar t y ≤ C * pref y) (x : Ω) :
    ∫⁻ t, ∫⁻ y, pbar t y * ρ y x ∂μ ∂π ≤ C * ∫⁻ y, pref y * ρ y x ∂μ := by
  calc ∫⁻ t, ∫⁻ y, pbar t y * ρ y x ∂μ ∂π ≤ ∫⁻ _t, C * ∫⁻ y, pref y * ρ y x ∂μ ∂π := by
        apply lintegral_mono_ae
        filter_upwards [hdom] with t ht
        rw [← lintegral_const_mul' _ _ hC]
        apply lintegral_mono_ae
        filter_upwards [ht] with y hy
        rw [← mul_assoc]
        exact mul_le_mul_left hy _
    _ = C * ∫⁻ y, pref y * ρ y x ∂μ := by rw [lintegral_const, measure_univ, mul_one]

/-- (A.53): a reference with cutoff mass `r ≤ 1/2` satisfies `V_{0,n} ≤ 2 V_n`. -/
theorem reference_cutoff (V0 U : PMF Ω) (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (x : Ω) :
    mass V0 x ≤ 2 * mass (mixtureLaw r hr0 (by linarith) V0 U) x := by
  rw [mixtureLaw_mass]
  have := mass_nonneg V0 x
  have := mass_nonneg U x
  nlinarith

/-- **(A.54)**: if for every RIP sketch `t` (the sketch law `π` being the graph-independent law
conditioned on RIP) the comparison density `p̄_t` is within `e^ξ` of `p^sym_t` on the output ball,
and `P̄`, `V₀` are the rounded laws of the averaged comparison densities and of `p_ref` under the
kernel `ρ`, then `P̄ ≤ 4e^{b_σ n + 2ξ} V_n` with `V_n = (1 - r)V₀ + rU`, `r ≤ 1/2`. -/
theorem comparison_envelope {Z E Θ : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Θ]
    (π : Measure Θ) [IsProbabilityMeasure π] (ν : Measure Z) (s : Θ → Z → ℝ)
    (hs : ∀ t, Measurable (s t))
    (hZ0 : ∀ t, densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s t z))) ≠ 0)
    (hZtop : ∀ t, densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s t z))) ≠ ∞)
    (B : Θ → Set Z) (hB : ∀ t, MeasurableSet (B t)) (u φ : Θ → Z → E)
    (hum : ∀ t, AEMeasurable (u t) (ν.restrict (B t))) (hu : ∀ t, ∀ z ∈ B t, ‖u t z‖ = 1)
    (hφ : ∀ t z, ‖φ t z‖ = 1) (hφu : ∀ t, ∀ z ∈ B t, φ t z = u t z ∨ φ t z = -u t z)
    (n : ℕ) {η θ κ R α ξ bσ : ℝ} (hκ : 0 ≤ κ) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (htail : ∀ t, (gibbsLaw ν (s t) (hZ0 t) (hZtop t) : Measure Z).real (B t)ᶜ ≤ η)
    (hη : η < 1) (hθ : η * Real.exp (2 * κ * R) ≤ θ * (1 - η))
    (hutil : Real.exp ξ * (2 : ℝ) ^ (1 - α) * (1 + θ) ^ α ≤ 2 * Real.exp (2 * ξ))
    (hbσ : α * κ * R = bσ * n)
    (μ : Measure E) [IsFiniteMeasure μ] (hμ : μ ≠ 0) (hball : ∀ᵐ y ∂μ, ‖y‖ ≤ R)
    (pbar : Θ → E → ℝ)
    (hpbar : ∀ t y, ‖y‖ ≤ R → pbar t y ≤ Real.exp ξ * symDensity μ ν α κ (s t) (B t) (u t) y)
    (ρ : E → PMF Ω) (Pbar V0 U : PMF Ω)
    (hP : ∀ x, Pbar x = ∫⁻ t, ∫⁻ y, ENNReal.ofReal (pbar t y) * ρ y x ∂μ ∂π)
    (hV0 : ∀ x, V0 x = ∫⁻ y, normalizedValue μ (referenceDensity α κ) y * ρ y x ∂μ)
    (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (x : Ω) :
    mass Pbar x ≤
      4 * Real.exp (bσ * n + 2 * ξ) * mass (mixtureLaw r hr0 (by linarith) V0 U) x := by
  set C := 2 * Real.exp (2 * ξ) * Real.exp (α * κ * R) with hC
  have hC0 : 0 ≤ C := by positivity
  have hdom : ∀ᵐ t ∂π, ∀ᵐ y ∂μ, ENNReal.ofReal (pbar t y) ≤
      ENNReal.ofReal C * normalizedValue μ (referenceDensity α κ) y := by
    refine Filter.Eventually.of_forall fun t => ?_
    filter_upwards [hball] with y hy
    have h := comparison_density_envelope ν (s t) (hs t) (hZ0 t) (hZtop t) (hB t) (u t) (φ t)
      (hum t) (hu t) (hφ t) (hφu t) hκ hα hα1 (htail t) hη hθ hutil μ hμ hball (pbar t y) y hy
      (hpbar t y hy)
    have hfin : normalizedValue μ (referenceDensity α κ) y ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (reference_normalizer_ball μ hμ hκ hα hball).1)
        (ENNReal.rpow_ne_top_of_nonneg hα ENNReal.ofReal_ne_top)
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul hC0]
    exact ENNReal.ofReal_le_ofReal h
  have hPx : Pbar x ≤ ENNReal.ofReal C * V0 x := by
    rw [hP x, hV0 x]
    exact rounded_mass_le π μ _ _ ρ _ ENNReal.ofReal_ne_top hdom x
  have hm : mass Pbar x ≤ C * mass V0 x :=
    toReal_le_of_le_ofReal_mul hC0 (PMF.apply_ne_top V0 x) hPx
  have hcut := reference_cutoff V0 U r hr0 hr x
  have hKn : 2 * C = 4 * Real.exp (bσ * n + 2 * ξ) := by
    rw [hC, hbσ, Real.exp_add]; ring
  calc mass Pbar x ≤ C * mass V0 x := hm
    _ ≤ C * (2 * mass (mixtureLaw r hr0 (by linarith) V0 U) x) :=
        mul_le_mul_of_nonneg_left hcut hC0
    _ = 4 * Real.exp (bσ * n + 2 * ξ) * mass (mixtureLaw r hr0 (by linarith) V0 U) x := by
        rw [← hKn]; ring

end Labels

/-! ## (A.55)–(A.56): the outer reference -/

section Outer

open PurePrivacy1694.KS.FiniteRepair SBM1694FiniteWalk

variable {Ω : Type*} [Fintype Ω]

/-- `A_{2,n} = (1 - λ_n) K_n` of (A.55). -/
def outerA (lam K : ℝ) : ℝ := (1 - lam) * K

/-- `B_{2,n} = λ_n + (1 - λ_n) τ N` of (A.55), with `N = 2^n` the number of labels. -/
def outerB (N lam τ : ℝ) : ℝ := lam + (1 - lam) * τ * N

/-- `R_{2,n} = A_{2,n} + B_{2,n}` of (A.55). -/
def outerR (N lam τ K : ℝ) : ℝ := outerA lam K + outerB N lam τ

/-- Clipping to `[0, 1]`; it is the identity on the outer mixing weight (`outerWeight_mem`). -/
def clipWeight (w : ℝ) : ℝ := max 0 (min 1 w)

/-- The clipped weight is nonnegative. -/
theorem clipWeight_nonneg (w : ℝ) : 0 ≤ clipWeight w := le_max_left _ _

/-- The clipped weight is at most one. -/
theorem clipWeight_le_one (w : ℝ) : clipWeight w ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

/-- `U_{2,n} = (A_{2,n} V_n + B_{2,n} U_{1,n}) / R_{2,n}` of (A.55), as a mixture with weight
`B_{2,n}/R_{2,n}` on the uniform law. -/
def outerReference [Nonempty Ω] (V : PMF Ω) (N lam τ K : ℝ) : PMF Ω :=
  mixtureLaw (clipWeight (outerB N lam τ / outerR N lam τ K)) (clipWeight_nonneg _)
    (clipWeight_le_one _) V (PMF.uniformOfFintype Ω)

/-- (A.56): `1 ≤ R_{2,n} ≤ K_n + τ N`. -/
theorem outerR_bounds {N lam τ K : ℝ} (hK : 1 ≤ K) (hτ : 0 ≤ τ) (hN : 0 ≤ N)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    1 ≤ outerR N lam τ K ∧ outerR N lam τ K ≤ K + τ * N := by
  unfold outerR outerA outerB
  have h1 : 0 ≤ (1 - lam) * τ * N := by
    have : 0 ≤ 1 - lam := by linarith
    positivity
  have h2 : 0 ≤ τ * N := by positivity
  constructor
  · nlinarith
  · nlinarith

/-- The outer mixing weight `B₂/R₂` lies in `[0, 1]`. -/
theorem outerWeight_mem {N lam τ K : ℝ} (hK : 1 ≤ K) (hτ : 0 ≤ τ) (hN : 0 ≤ N)
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) :
    0 ≤ outerB N lam τ / outerR N lam τ K ∧ outerB N lam τ / outerR N lam τ K ≤ 1 := by
  obtain ⟨hR1, -⟩ := outerR_bounds hK hτ hN hl0 hl1
  have hRpos : 0 < outerR N lam τ K := by linarith
  have hA : 0 ≤ outerA lam K := by unfold outerA; nlinarith
  have hB : 0 ≤ outerB N lam τ := by
    unfold outerB
    have : 0 ≤ 1 - lam := by linarith
    positivity
  constructor
  · exact div_nonneg hB hRpos.le
  · rw [div_le_one hRpos]; unfold outerR; linarith

/-- **(A.55)–(A.56), abstract form.** If `P̄ ≤ K V` atomwise with `K ≥ 1` and `‖P - P̄‖_TV ≤ τ`,
then the repaired law `P' = (1 - λ)P + λU` satisfies `P' ≤ R₂ U₂` atomwise, where `U₂` is the
outer reference and `1 ≤ R₂ ≤ K + τ N`, `N = |Ω|`. -/
theorem outer_domination [Nonempty Ω] (P Pbar V : PMF Ω) {K τ lam : ℝ} (hK : 1 ≤ K)
    (hτ : 0 ≤ τ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hcomp : ∀ x, mass Pbar x ≤ K * mass V x) (hTV : totalVariation P Pbar ≤ τ) :
    (∀ x, mass (uniformRepairLaw lam hl0 hl1 P) x ≤
        outerR (Fintype.card Ω) lam τ K *
          mass (outerReference V (Fintype.card Ω) lam τ K) x) ∧
      1 ≤ outerR (Fintype.card Ω) lam τ K ∧
      outerR (Fintype.card Ω) lam τ K ≤ K + τ * Fintype.card Ω := by
  set N : ℝ := (Fintype.card Ω : ℝ) with hNdef
  have hN : 0 < N := by rw [hNdef]; exact_mod_cast Fintype.card_pos
  obtain ⟨hR1, hR2⟩ := outerR_bounds hK hτ hN.le hl0 hl1
  refine ⟨fun x => ?_, hR1, hR2⟩
  have hRpos : 0 < outerR N lam τ K := by linarith
  have hw := outerWeight_mem hK hτ hN.le hl0 hl1
  have hclip : clipWeight (outerB N lam τ / outerR N lam τ K) =
      outerB N lam τ / outerR N lam τ K := by
    unfold clipWeight
    rw [min_eq_right hw.2, max_eq_right hw.1]
  simp only [uniformRepairLaw, outerReference, mixtureLaw_mass, uniform_mass, hclip]
  rw [← hNdef]
  have hPx : mass P x ≤ K * mass V x + τ := by
    have := (abs_le.mp ((SBM.mass_sub_le_totalVariation P Pbar x).trans hTV)).2
    linarith [hcomp x]
  have hexp : outerR N lam τ K * ((1 - outerB N lam τ / outerR N lam τ K) * mass V x +
      outerB N lam τ / outerR N lam τ K * N⁻¹) =
      outerA lam K * mass V x + outerB N lam τ * N⁻¹ := by
    field_simp
    unfold outerR
    ring
  rw [hexp]
  unfold outerA outerB
  have hid : (lam + (1 - lam) * τ * N) * N⁻¹ = lam * N⁻¹ + (1 - lam) * τ := by
    field_simp
  rw [hid]
  have h1 : (1 - lam) * mass P x ≤ (1 - lam) * (K * mass V x + τ) :=
    mul_le_mul_of_nonneg_left hPx (by linarith)
  nlinarith

/-- The atomwise domination of (A.55) on every event. -/
theorem outer_domination_event [Nonempty Ω] (P Pbar V : PMF Ω) {K τ lam : ℝ} (hK : 1 ≤ K)
    (hτ : 0 ≤ τ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hcomp : ∀ x, mass Pbar x ≤ K * mass V x) (hTV : totalVariation P Pbar ≤ τ)
    (S : Set Ω) :
    SBM.eventMass (mass (uniformRepairLaw lam hl0 hl1 P)) S ≤
      outerR (Fintype.card Ω) lam τ K *
        SBM.eventMass (mass (outerReference V (Fintype.card Ω) lam τ K)) S := by
  classical
  have h := (outer_domination P Pbar V hK hτ hl0 hl1 hcomp hTV).1
  unfold SBM.eventMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  split_ifs
  · exact h x
  · simp

/-- The domination of (A.55) for the associated measures, on every event (the form taken by
`KS1694Extension.numerical_extension_private`). -/
theorem outer_domination_measure [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (P Pbar V : PMF Ω) {K τ lam : ℝ} (hK : 1 ≤ K) (hτ : 0 ≤ τ) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hcomp : ∀ x, mass Pbar x ≤ K * mass V x)
    (hTV : totalVariation P Pbar ≤ τ) (S : Set Ω) :
    (uniformRepairLaw lam hl0 hl1 P).toMeasure.real S ≤
      outerR (Fintype.card Ω) lam τ K *
        (outerReference V (Fintype.card Ω) lam τ K).toMeasure.real S := by
  classical
  have h := (outer_domination P Pbar V hK hτ hl0 hl1 hcomp hTV).1
  have hreal : ∀ p : PMF Ω, p.toMeasure.real S = ∑ x, S.indicator (mass p) x := by
    intro p
    rw [measureReal_def, PMF.toMeasure_apply_fintype,
      ENNReal.toReal_sum (fun x _ => by
        by_cases hx : x ∈ S <;> simp [Set.indicator, hx, PMF.apply_ne_top])]
    congr 1
    funext x
    by_cases hx : x ∈ S <;> simp [Set.indicator, hx, mass]
  rw [hreal, hreal, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : x ∈ S
  · simp only [Set.indicator, hx, if_true]; exact h x
  · simp [Set.indicator, hx]

/-- (A.56): `K_n + τ_n^{in} 2^n ≤ 5 e^{b_σ n + 2ξ}` for `K_n = 4e^{b_σ n + 2ξ}`,
`τ_n^{in} = e^{-10n}`, `b_σ, ξ ≥ 0`. -/
theorem outer_envelope_rate (n : ℕ) {bσ ξ : ℝ} (hb : 0 ≤ bσ) (hξ : 0 ≤ ξ) :
    4 * Real.exp (bσ * n + 2 * ξ) + Real.exp (-10 * n) * 2 ^ n ≤
      5 * Real.exp (bσ * n + 2 * ξ) := by
  have h2 : (2 : ℝ) ^ n ≤ Real.exp (10 * n) := by
    rw [show (10 : ℝ) * n = n * 10 by ring, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by norm_num)
    linarith [Real.add_one_le_exp 10]
  have h1 : Real.exp (-10 * n) * 2 ^ n ≤ 1 := by
    calc Real.exp (-10 * n) * 2 ^ n ≤ Real.exp (-10 * n) * Real.exp (10 * n) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have h3 : 1 ≤ Real.exp (bσ * n + 2 * ξ) := Real.one_le_exp (by positivity)
  linarith

/-- **(A.55)–(A.56)** with the paper's constants on the label space `{±1}^n`: from
`P̄ ≤ K_n V_n`, `K_n = 4e^{b_σ n + 2ξ}`, and `‖P - P̄‖_TV ≤ e^{-10n}`, the repaired law
`P' = (1 - λ_n)P + λ_n U_{1,n}` satisfies `P' ≤ R₂ U₂` with `1 ≤ R₂ ≤ 5e^{b_σ n + 2ξ}`. -/
theorem outer_domination_labels (n : ℕ) (P Pbar V : PMF (Fin n → Bool)) {bσ ξ lam : ℝ}
    (hb : 0 ≤ bσ) (hξ : 0 ≤ ξ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hcomp : ∀ x, mass Pbar x ≤ 4 * Real.exp (bσ * n + 2 * ξ) * mass V x)
    (hTV : totalVariation P Pbar ≤ Real.exp (-10 * n)) :
    (∀ x, mass (uniformRepairLaw lam hl0 hl1 P) x ≤
        outerR (2 ^ n) lam (Real.exp (-10 * n)) (4 * Real.exp (bσ * n + 2 * ξ)) *
          mass (outerReference V (2 ^ n) lam (Real.exp (-10 * n))
            (4 * Real.exp (bσ * n + 2 * ξ))) x) ∧
      1 ≤ outerR (2 ^ n) lam (Real.exp (-10 * n)) (4 * Real.exp (bσ * n + 2 * ξ)) ∧
      outerR (2 ^ n) lam (Real.exp (-10 * n)) (4 * Real.exp (bσ * n + 2 * ξ)) ≤
        5 * Real.exp (bσ * n + 2 * ξ) := by
  have hK : 1 ≤ 4 * Real.exp (bσ * n + 2 * ξ) := by
    have := Real.one_le_exp (show 0 ≤ bσ * n + 2 * ξ by positivity)
    linarith
  have hcard : ((Fintype.card (Fin n → Bool) : ℕ) : ℝ) = 2 ^ n := by
    simp [Fintype.card_bool, Fintype.card_fin]
  obtain ⟨hdom, hR1, hR2⟩ := outer_domination P Pbar V hK (Real.exp_pos _).le hl0 hl1 hcomp hTV
  rw [hcard] at hdom hR1 hR2
  exact ⟨hdom, hR1, hR2.trans (outer_envelope_rate n hb hξ)⟩

end Outer

/-! ## The tie-broken eigenvector in the comparison law -/

section TieRule

open PurePrivacy1694.KS.Powered PurePrivacy1694.KS.GaussianEnvelope

variable {Z E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
/-- On a ball where the chart is a gapped top eigenvector, any top eigenvector (in particular the
tie-broken one) is `±` the chart: the hypothesis `hφu` of Lemma 8.16. -/
theorem topEigvec_eq_or_neg (T : E →L[ℝ] E) (hT : (T : E →ₗ[ℝ] E).IsSymmetric) {g : ℝ}
    (hg : 0 < g) {u v : E} (hu : IsGappedTopEigvec T g u) (hv : IsTopEigvec T v) :
    v = u ∨ v = -u :=
  eq_or_eq_neg_of_gapped hT hg hu hv

variable [MeasurableSpace Z] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
/-- With the measurable tie-broken eigenvector, the pair kernel is measurable in the latent
variable, so the comparison law (8.45) is the law of a latent Gibbs draw, its randomly signed
decoding and Gaussian noise: the powered law built from the normalized latent Gibbs law (the
object of Lemma 8.21 in `KSGaussianEnvelope`) equals the law with density `fullDensity`. -/
theorem fullLaw_eq_poweredGaussianLaw (ν : Measure Z) (s : Z → ℝ) (hs : Measurable s)
    (hZ0 : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))) ≠ 0)
    (hZtop : densityNormalizer ν (fun z => ENNReal.ofReal (Real.exp (s z))) ≠ ∞)
    (φ : Z → E) (hφm : Measurable φ) (hφ : ∀ z, ‖φ z‖ = 1) {α κ R : ℝ} (hα : 0 ≤ α)
    (hκ : 0 ≤ κ) (μ : Measure E) (hball : ∀ᵐ y ∂μ, ‖y‖ ≤ R)
    (h0 : densityNormalizer μ (referenceDensity α κ) ≠ 0)
    (htop : densityNormalizer μ (referenceDensity α κ) ≠ ∞)
    (hg0 : densityNormalizer μ (poweredWeightedDensity ν α s (pairKernel κ φ)) ≠ 0)
    (hgtop : densityNormalizer μ (poweredWeightedDensity ν α s (pairKernel κ φ)) ≠ ∞) :
    poweredGaussianLaw μ (gibbsLaw ν s hZ0 hZtop : Measure Z) α κ R φ
        (Filter.Eventually.of_forall hφ) hα hκ hball h0 htop =
      poweredWeightedLaw μ ν α s (pairKernel κ φ) hg0 hgtop := by
  have hK : ∀ y, Measurable (fun z => pairKernel κ φ z y) := by
    intro y
    unfold pairKernel gaussianKernel
    fun_prop
  exact poweredGibbsMixture_normalization_cancel μ ν α hα s (pairKernel κ φ)
    hs.exp.ennreal_ofReal hK hZ0 hZtop _ _ hg0 hgtop

/-- The tie-broken top eigenvector of a continuous symmetric family yields a well-defined
comparison law on every map outcome: it is unit, measurable, and its pair kernel is measurable. -/
theorem topEigvec_comparison_ready [TopologicalSpace Z] [OpensMeasurableSpace Z]
    (T : Z → E →L[ℝ] E) (hTc : Continuous T)
    (hT : ∀ z, ((T z : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric) (κ : ℝ) :
    Measurable (fun z => topEigvec (T z)) ∧ (∀ z, ‖topEigvec (T z)‖ = 1) ∧
      ∀ y, Measurable (fun z => pairKernel κ (fun z => topEigvec (T z)) z y) := by
  have hm := measurable_topEigenvector T hTc hT
  refine ⟨hm, fun z => (topEigvec_spec (T z) (hT z)).1.1, fun y => ?_⟩
  unfold pairKernel gaussianKernel
  fun_prop

end TieRule

/-! ## The sketch family of Lemma 8.13 -/

section Sketch

open KS1694RIP

variable {n m : ℕ}

/-- Every decoded operator `A* z` is symmetric. -/
theorem adjointFamily_symmetric
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin m)) :
    ((KSEigen.adjointFamily A z : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).IsSymmetric :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mp (KSEigen.adjointFamily_isSelfAdjoint A z)

/-- The eigenvector statement of `KSEigen.lemma8_13` is a gapped top eigenvector of the decoded
operator, with gap `99/100`. -/
theorem gapped_of_lemma8_13
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1)
    (heig : ∃ μ : ℝ, (symmetricAdjoint A z).toEuclideanLin v = μ • v ∧
      (∀ i, (symmetricAdjoint_hermitian A z).eigenvalues i ≤ μ) ∧
      ∀ x, ⟪x, v⟫ = 0 →
        ⟪x, (symmetricAdjoint A z).toEuclideanLin x⟫ ≤ (μ - 99 / 100) * ‖x‖ ^ 2) :
    IsGappedTopEigvec (KSEigen.adjointFamily A z) (99 / 100) v := by
  obtain ⟨μ, h1, -, h3⟩ := heig
  exact ⟨hv, μ, by rw [KSEigen.adjointFamily_apply_apply]; exact h1,
    fun x hx => by rw [KSEigen.adjointFamily_apply_apply]; exact h3 x hx⟩

/-- **Measurable tie-broken eigenvector for every sketch.** For every linear sketch `A`
(including maps that fail RIP), `z ↦ topEigvec (A* z)` is a measurable unit top eigenvector of
`A* z` with a fixed tie rule. -/
theorem measurable_topEigvec_sketch [Nontrivial (EuclideanSpace ℝ (Fin n))]
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    Measurable (fun z => topEigvec (KSEigen.adjointFamily A z)) ∧
      ∀ z, IsTopEigvec (KSEigen.adjointFamily A z) (topEigvec (KSEigen.adjointFamily A z)) :=
  ⟨measurable_topEigenvector _ (KSEigen.adjointFamily A).continuous
      (adjointFamily_symmetric A),
    fun z => (topEigvec_spec _ (adjointFamily_symmetric A z)).1⟩

end Sketch

end

end PurePrivacy1694.KSCompare
