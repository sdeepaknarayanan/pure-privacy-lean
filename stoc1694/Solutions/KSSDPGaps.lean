import Solutions.KSSDP

/-!
# Actual restricted SDP gaps on the KS matrix-certificate event

Submitted paper 1694, printed pp.64 and 72. The PSD contraction and quadratic
Cauchy–Schwarz estimates are proved for actual matrices, and the source's
`A ≥ ην/2`, `J ≥ ηρ²/32` conclusions follow from the proved (8.5) theorem.
-/

open scoped BigOperators Matrix RealInnerProductSpace
open PurePrivacy1694KSScoreSensitivity KS1694SDPGeometry KS1694SDPSpectral KS1694SDP

namespace KS1694SDPGaps

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem psd_quadratic_nonnegative (X : Matrix ι ι ℝ) (hX : X.PosSemidef)
    (u : EuclideanSpace ℝ ι) : 0 ≤ ⟪u, X.toEuclideanLin u⟫ := by
  rw [euclidean_quadratic_eq_dot]
  simpa using hX.dotProduct_mulVec_nonneg (fun i => u i)

/-- Cauchy–Schwarz for the semidefinite quadratic form, including singular X. -/
theorem psd_form_cauchy_schwarz (X : Matrix ι ι ℝ) (hX : X.PosSemidef)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u, X.toEuclideanLin v⟫ ^ 2 ≤ ⟪u, X.toEuclideanLin u⟫ * ⟪v, X.toEuclideanLin v⟫ := by
  have hsym : ⟪v, X.toEuclideanLin u⟫ = ⟪u, X.toEuclideanLin v⟫ := by
    calc
      _ = ⟪X.toEuclideanLin u, v⟫ := real_inner_comm _ _
      _ = _ := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hX.isHermitian) u v
  have hquad (t : ℝ) : 0 ≤ ⟪u, X.toEuclideanLin u⟫ * (t * t) +
      (2 * ⟪u, X.toEuclideanLin v⟫) * t + ⟪v, X.toEuclideanLin v⟫ := by
    have hp := psd_quadratic_nonnegative X hX (t • u + v)
    simp only [map_add, map_smul, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hsym] at hp
    nlinarith
  have hd := discrim_le_zero hquad
  dsimp [discrim] at hd
  nlinarith

theorem psd_trace_one_quadratic_le_norm_sq (X : Matrix ι ι ℝ)
    (hX : X.PosSemidef) (htrace : X.trace = 1) (u : EuclideanSpace ℝ ι) :
    ⟪u, X.toEuclideanLin u⟫ ≤ ‖u‖ ^ 2 := by
  have hev (i : ι) : hX.isHermitian.eigenvalues i ≤ 1 := by
    rw [← htrace, hX.isHermitian.trace_eq_sum_eigenvalues]
    exact Finset.single_le_sum (fun k _ => hX.eigenvalues_nonneg k) (Finset.mem_univ i)
  rw [SBM1694Spectral.rayleigh_eq_sum_eigenvalues hX.isHermitian,
    ← hX.isHermitian.eigenvectorBasis.sum_sq_inner_right u]
  apply Finset.sum_le_sum
  intro i _
  simpa using mul_le_mul_of_nonneg_right (hev i) (sq_nonneg ⟪hX.isHermitian.eigenvectorBasis i, u⟫)

theorem complement_quadratic (X : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) :
    ⟪u, (1 - X).toEuclideanLin u⟫ = ‖u‖ ^ 2 - ⟪u, X.toEuclideanLin u⟫ := by
  simp [map_sub, Matrix.toLpLin_one, LinearMap.sub_apply, inner_sub_right,
    real_inner_self_eq_norm_sq]

/-- A PSD trace-one matrix is an actual positive contraction: `I-X` is PSD. -/
theorem psd_trace_one_complement (X : Matrix ι ι ℝ)
    (hX : X.PosSemidef) (htrace : X.trace = 1) : (1 - X).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_one.sub hX.isHermitian)
  intro v
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hp : 0 ≤ ⟪u, (1 - X).toEuclideanLin u⟫ := by
    rw [complement_quadratic]
    exact sub_nonneg.mpr (psd_trace_one_quadratic_le_norm_sq X hX htrace u)
  rw [euclidean_quadratic_eq_dot] at hp
  simpa only [u, star_trivial] using hp

/-- A squared version of the source's two-square-root inequality. It is enough
to recover the paper's constants and avoids introducing square-root estimates. -/
theorem correlation_sq_le_deficit_signal (X : Matrix ι ι ℝ) (hX : X.PosSemidef)
    (htrace : X.trace = 1) (w v : EuclideanSpace ℝ ι) (hw : ‖w‖ = 1) (hv : ‖v‖ = 1) :
    ⟪w, v⟫ ^ 2 ≤ 2 * (1 - ⟪w, X.toEuclideanLin w⟫) + 2 * ⟪v, X.toEuclideanLin v⟫ := by
  have hC := psd_trace_one_complement X hX htrace
  have hcsX := psd_form_cauchy_schwarz X hX w v
  have hcsC := psd_form_cauchy_schwarz (1 - X) hC w v
  have hXw : ⟪w, X.toEuclideanLin w⟫ ≤ 1 := by
    simpa [htrace] using psd_unit_quadratic_le_trace X hX w hw
  have hXv0 := psd_quadratic_nonnegative X hX v
  have hCw0 := psd_quadratic_nonnegative (1 - X) hC w
  have hCv : ⟪v, (1 - X).toEuclideanLin v⟫ ≤ 1 := by
    rw [complement_quadratic, hv, one_pow]
    linarith
  have hBX := mul_le_mul_of_nonneg_right hXw hXv0
  have hBC := mul_le_mul_of_nonneg_left hCv hCw0
  have hCw : ⟪w, (1 - X).toEuclideanLin w⟫ = 1 - ⟪w, X.toEuclideanLin w⟫ := by
    rw [complement_quadratic, hw, one_pow]
  have hsplit : ⟪w, v⟫ = ⟪w, (1 - X).toEuclideanLin v⟫ + ⟪w, X.toEuclideanLin v⟫ := by
    simp [map_sub, Matrix.toLpLin_one, LinearMap.sub_apply, inner_sub_right]
  have hsq := sq_nonneg (⟪w, (1 - X).toEuclideanLin v⟫ - ⟪w, X.toEuclideanLin v⟫)
  have hsmallX : ⟪w, X.toEuclideanLin v⟫ ^ 2 ≤ ⟪v, X.toEuclideanLin v⟫ :=
    hcsX.trans (by simpa using hBX)
  have hsmallC : ⟪w, (1 - X).toEuclideanLin v⟫ ^ 2 ≤ 1 - ⟪w, X.toEuclideanLin w⟫ :=
    hcsC.trans (by simpa only [mul_one, hCw] using hBC)
  rw [hsplit]
  nlinarith

/-- The source only needs `ρ²/16`; the elementary squared estimate gives the
stronger `3ρ²/8` deficit under the same planted-signal cutoff. -/
theorem deficit_of_small_signal (X : Matrix ι ι ℝ) (hX : X.PosSemidef)
    (htrace : X.trace = 1) (w v : EuclideanSpace ℝ ι) (hw : ‖w‖ = 1) (hv : ‖v‖ = 1)
    (ρ : ℝ) (hcorr : ρ ^ 2 ≤ ⟪w, v⟫ ^ 2)
    (hsignal : ⟪v, X.toEuclideanLin v⟫ ≤ ρ ^ 2 / 8) :
    ρ ^ 2 / 16 ≤ 1 - ⟪w, X.toEuclideanLin w⟫ := by
  have hh := correlation_sq_le_deficit_signal X hX htrace w v hw hv
  nlinarith [sq_nonneg ρ]

/-- The Loewner spectral cap directly bounds every unit quadratic form. -/
theorem quadratic_le_spectral_cap (X : Matrix ι ι ℝ) (ν : ℝ)
    (hcap : ((1 - ν) • (1 : Matrix ι ι ℝ) - X).PosSemidef)
    (w : EuclideanSpace ℝ ι) (hw : ‖w‖ = 1) :
    ⟪w, X.toEuclideanLin w⟫ ≤ 1 - ν := by
  have hh := psd_quadratic_nonnegative _ hcap w
  simp [map_sub, map_smul, Matrix.toLpLin_one, LinearMap.sub_apply, LinearMap.smul_apply,
    inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hw] at hh
  linarith

/-- Both actual restricted optimum gaps on the matrix-certificate event.
The only optimum hypotheses identify the attained maxima over the stated
concrete sets; all certificate geometry is supplied by the full (8.5) theorem. -/
theorem certificate_restricted_gap_bounds {n : ℕ} (hn : 2 ≤ n)
    (η K ν ρ : ℝ) (hη : 0 < η) (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.IsHermitian)
    (hrow : ∀ i, ∑ j, |Q i j| ≤ K)
    (hsecond : hQ.eigenvalues₀ ⟨1, by simpa only [Fintype.card_fin] using (show 1 < n by omega)⟩ ≤ 0)
    (v : EuclideanSpace ℝ (Fin n)) (hflat : ∀ i, (v i) ^ 2 = 1 / (n : ℝ))
    (hplanted : η ≤ ⟪v, Q.toEuclideanLin v⟫) (hρ : ρ ^ 2 = η / (2 * K))
    (V W U : ℝ)
    (hV : IsGreatest (penalizedScore η Q '' feasibleSet (2 + 4 * K / η)) V)
    (hW : IsGreatest (penalizedScore η Q '' cappedFeasibleSet (2 + 4 * K / η) ν) W)
    (hU : IsGreatest (penalizedScore η Q ''
      {X ∈ feasibleSet (2 + 4 * K / η) | ⟪v, X.toEuclideanLin v⟫ ≤ ρ ^ 2 / 8}) U) :
    η * ν / 2 ≤ V - W ∧ η * ρ ^ 2 / 32 ≤ V - U := by
  obtain ⟨w, hw, hfeas, hgreatest, hcorr, hgap, _⟩ :=
    penalized_sdp_geometry hn η K hη Q hQ hrow hsecond v hflat hplanted
  have hvalue : penalizedScore η Q (KS1694RIP.projector w) = V :=
    le_antisymm (hV.2 ⟨_, hfeas, rfl⟩) (hgreatest.2 hV.1)
  have hv : ‖v‖ = 1 := flat_vector_unit (by omega) v hflat
  constructor
  · obtain ⟨X, hX, hscore⟩ := hW.1
    have hquad := quadratic_le_spectral_cap X ν hX.2 w hw
    have hg := hgap X hX.1
    rw [hvalue, hscore] at hg
    have hm := mul_le_mul_of_nonneg_left (show ν ≤ 1 - ⟪w, X.toEuclideanLin w⟫ by linarith)
      (show 0 ≤ η / 2 by positivity)
    nlinarith
  · obtain ⟨X, hX, hscore⟩ := hU.1
    have hdef := deficit_of_small_signal X hX.1.1 hX.1.2.1 w v hw hv ρ
      (by simpa [hρ] using hcorr) hX.2
    have hg := hgap X hX.1
    rw [hvalue, hscore] at hg
    have hm := mul_le_mul_of_nonneg_left hdef (show 0 ≤ η / 2 by positivity)
    nlinarith

end KS1694SDPGaps
