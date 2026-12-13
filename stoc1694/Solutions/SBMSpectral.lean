import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic
import Solutions.SBMRounding

/-!
# Exact leading-eigenvector alignment for submission 1694

This file verifies the exact PSD spectral step and, using SBMRounding, the full
conclusion of Lemma 7.10 (printed pp. 49–50). The spectral step is also used by
the numerical rounding analysis in Corollary A.20 (printed p. 219).
It does not claim an executable eigensolver or a bit-complexity bound.
-/

open scoped BigOperators RealInnerProductSpace Matrix

namespace SBM1694Spectral

/-- The sharp scalar inequality underlying the PSD rounding lemma. -/
theorem spectral_weight_alignment {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ev w : ι → ℝ) (j : ι) (t h : ℝ)
    (hev : ∀ i, 0 ≤ ev i) (hsum : ∑ i, ev i = t)
    (hw : ∀ i, 0 ≤ w i) (hwsum : ∑ i, w i = 1)
    (ht : 0 < t) (hh : h < 1 / 2)
    (hmax : ∀ i, ev i ≤ ev j)
    (hhigh : t * (1 - h) ≤ ∑ i, ev i * w i) :
    1 - h ≤ w j := by
  have hevj : ev j ≤ t := by
    rw [← hsum]
    exact Finset.single_le_sum (fun i _ => hev i) (Finset.mem_univ j)
  have hwj : w j ≤ 1 := by
    rw [← hwsum]
    exact Finset.single_le_sum (fun i _ => hw i) (Finset.mem_univ j)
  have htop : (∑ i, ev i * w i) ≤ ev j := by
    calc
      _ ≤ ∑ i, ev j * w i := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hmax i) (hw i))
      _ = ev j := by rw [← Finset.mul_sum, hwsum, mul_one]
  have htophalf : t / 2 < ev j := by nlinarith
  have hrestsum : (∑ i ∈ Finset.univ.erase j, ev i) = t - ev j := by
    have := Finset.sum_erase_add (Finset.univ : Finset ι) ev (Finset.mem_univ j)
    linarith
  have hwrest : (∑ i ∈ Finset.univ.erase j, w i) = 1 - w j := by
    have := Finset.sum_erase_add (Finset.univ : Finset ι) w (Finset.mem_univ j)
    linarith
  have hrest (i : ι) (hi : i ∈ Finset.univ.erase j) : ev i ≤ t - ev j := by
    rw [← hrestsum]
    exact Finset.single_le_sum (fun k _ => hev k) hi
  have hbound : (∑ i, ev i * w i) ≤ ev j * w j + (t - ev j) * (1 - w j) := by
    have hs := Finset.sum_erase_add (Finset.univ : Finset ι) (fun i => ev i * w i) (Finset.mem_univ j)
    have hr : (∑ i ∈ Finset.univ.erase j, ev i * w i) ≤ (t - ev j) * (1 - w j) := by
      calc
        _ ≤ ∑ i ∈ Finset.univ.erase j, (t - ev j) * w i :=
          Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hrest i hi) (hw i))
        _ = _ := by rw [← Finset.mul_sum, hwrest]
    linarith
  have hwhalf : 1 / 2 < w j := by
    by_contra hnot
    have hwle : w j ≤ 1 / 2 := le_of_not_gt hnot
    have hp := mul_nonneg (le_of_lt (sub_pos.mpr (by linarith : t < 2 * ev j)))
      (show 0 ≤ 1 / 2 - w j by linarith)
    nlinarith
  have hp := mul_nonneg (sub_nonneg.mpr hevj) (show 0 ≤ 2 * w j - 1 by linarith)
  have hfinal : t * (1 - h) ≤ t * w j := by nlinarith
  nlinarith

/-- Coordinate-level form covering every maximal unit eigenvector, even before
one proves that the high-correlation hypothesis forces the top eigenspace to
be one-dimensional.  That simplicity is proved inside the argument. -/
theorem spectral_vector_alignment {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ev a b : ι → ℝ) (t μ h : ℝ)
    (hev : ∀ i, 0 ≤ ev i) (hsum : ∑ i, ev i = t)
    (ha : ∑ i, (a i) ^ 2 = 1) (hb : ∑ i, (b i) ^ 2 = 1)
    (heig : ∀ i, ev i * a i = μ * a i)
    (hmax : ∀ i, ev i ≤ μ) (ht : 0 < t) (hh : h < 1 / 2)
    (hhigh : t * (1 - h) ≤ ∑ i, ev i * (b i) ^ 2) :
    1 - h ≤ (∑ i, a i * b i) ^ 2 := by
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra hnone
    have hz : ∀ j, a j = 0 := by simpa only [not_exists, not_not] using hnone
    simp [hz] at ha
  have hevj : ev j = μ := mul_right_cancel₀ hj (heig j)
  have htop : (∑ i, ev i * (b i) ^ 2) ≤ μ := by
    calc
      _ ≤ ∑ i, μ * (b i) ^ 2 :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hmax i) (sq_nonneg _))
      _ = μ := by rw [← Finset.mul_sum, hb, mul_one]
  have hμ : t / 2 < μ := by nlinarith
  have hrestsum : (∑ i ∈ Finset.univ.erase j, ev i) = t - μ := by
    have := Finset.sum_erase_add (Finset.univ : Finset ι) ev (Finset.mem_univ j)
    rw [hevj] at this
    linarith
  have hazero (i : ι) (hi : i ≠ j) : a i = 0 := by
    have hevi : ev i ≤ t - μ := by
      rw [← hrestsum]
      exact Finset.single_le_sum (fun k _ => hev k) (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    have hdiff : ev i - μ ≠ 0 := by linarith
    have hp : (ev i - μ) * a i = 0 := by nlinarith [heig i]
    exact (mul_eq_zero.mp hp).resolve_left hdiff
  have hasq : (a j) ^ 2 = 1 := by
    calc
      _ = ∑ i, (a i) ^ 2 := by
        symm
        exact Finset.sum_eq_single j (fun i _ hi => by simp [hazero i hi]) (by simp)
      _ = 1 := ha
  have hdot : (∑ i, a i * b i) = a j * b j := by
    exact Finset.sum_eq_single j (fun i _ hi => by simp [hazero i hi]) (by simp)
  have halign := spectral_weight_alignment ev (fun i => (b i) ^ 2) j t h hev hsum
    (fun i => sq_nonneg _) hb ht hh (fun i => by simpa [hevj] using hmax i) hhigh
  rw [hdot, mul_pow, hasq, one_mul]
  exact halign

/-- The coordinate action is derived from the actual matrix eigenbasis. -/
theorem eigenbasis_coordinate_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℝ} (hX : X.IsHermitian)
    (v : EuclideanSpace ℝ ι) (i : ι) :
    ⟪hX.eigenvectorBasis i, X.toEuclideanLin v⟫ =
      hX.eigenvalues i * ⟪hX.eigenvectorBasis i, v⟫ := by
  have hvec : X.toEuclideanLin (hX.eigenvectorBasis i) =
      hX.eigenvalues i • hX.eigenvectorBasis i := by
    ext k
    exact congrFun (hX.mulVec_eigenvectorBasis i) k
  have hs := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hX) (hX.eigenvectorBasis i) v
  rw [hvec, real_inner_smul_left] at hs
  exact hs.symm

/-- The Rayleigh quadratic form in the verified orthonormal eigenbasis. -/
theorem rayleigh_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℝ} (hX : X.IsHermitian) (v : EuclideanSpace ℝ ι) :
    ⟪v, X.toEuclideanLin v⟫ =
      ∑ i, hX.eigenvalues i * ⟪hX.eigenvectorBasis i, v⟫ ^ 2 := by
  rw [← hX.eigenvectorBasis.sum_inner_mul_inner v (X.toEuclideanLin v)]
  apply Finset.sum_congr rfl
  intro i _
  rw [eigenbasis_coordinate_apply, real_inner_comm v (hX.eigenvectorBasis i)]
  ring

/-- Exact matrix version of the sharp alignment step in Lemma 7.10.

For a positive-semidefinite matrix of positive trace, a unit vector with
Rayleigh quotient at least `1-h` of the trace has squared alignment at least
`1-h` with *every* unit leading eigenvector, provided `h < 1/2`.
The maximal-eigenvalue premise is precisely the definition of leading; all
trace, PSD, coordinate, and simplicity facts are proved from Mathlib's matrix
spectral theorem, rather than supplied as additional assumptions. -/
theorem leading_eigenvector_alignment {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℝ) (hX : X.PosSemidef)
    (u v : EuclideanSpace ℝ ι) (μ h : ℝ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (heig : X.toEuclideanLin u = μ • u)
    (hmax : ∀ i, hX.isHermitian.eigenvalues i ≤ μ)
    (htrace : 0 < X.trace) (hh : h < 1 / 2)
    (hhigh : X.trace * (1 - h) ≤ ⟪v, X.toEuclideanLin v⟫) :
    1 - h ≤ ⟪u, v⟫ ^ 2 := by
  let b := hX.isHermitian.eigenvectorBasis
  have ha : ∑ i, ⟪b i, u⟫ ^ 2 = 1 := by rw [b.sum_sq_inner_right, hu, one_pow]
  have hb : ∑ i, ⟪b i, v⟫ ^ 2 = 1 := by rw [b.sum_sq_inner_right, hv, one_pow]
  have heig' (i : ι) : hX.isHermitian.eigenvalues i * ⟪b i, u⟫ = μ * ⟪b i, u⟫ := by
    rw [← eigenbasis_coordinate_apply hX.isHermitian u i, heig, real_inner_smul_right]
  have hsum : ∑ i, hX.isHermitian.eigenvalues i = X.trace :=
    hX.isHermitian.trace_eq_sum_eigenvalues.symm
  have hhigh' : X.trace * (1 - h) ≤ ∑ i, hX.isHermitian.eigenvalues i * ⟪b i, v⟫ ^ 2 := by
    simpa only [rayleigh_eq_sum_eigenvalues hX.isHermitian] using hhigh
  have halign := spectral_vector_alignment hX.isHermitian.eigenvalues
    (fun i => ⟪b i, u⟫) (fun i => ⟪b i, v⟫) X.trace μ h
    hX.eigenvalues_nonneg hsum ha hb heig' hmax htrace hh hhigh'
  have hinner : (∑ i, ⟪b i, u⟫ * ⟪b i, v⟫) = ⟪u, v⟫ := by
    simpa only [real_inner_comm (b _) u] using b.sum_inner_mul_inner u v
  rwa [hinner] at halign

/-- The normalization step, with the paper's unnormalized planted vector.
No square root or approximate normalization is assumed. -/
theorem leading_eigenvector_alignment_unnormalized {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℝ) (hX : X.PosSemidef)
    (u z : EuclideanSpace ℝ ι) (n μ h : ℝ)
    (hn : 0 < n) (htrace : X.trace = n) (hz : ‖z‖ ^ 2 = n)
    (hu : ‖u‖ = 1) (heig : X.toEuclideanLin u = μ • u)
    (hmax : ∀ i, hX.isHermitian.eigenvalues i ≤ μ) (hh : h < 1 / 2)
    (hhigh : 1 - h ≤ ⟪z, X.toEuclideanLin z⟫ / n ^ 2) :
    (1 - h) * n ≤ ⟪u, z⟫ ^ 2 := by
  have hznorm : 0 < ‖z‖ := by nlinarith [norm_nonneg z]
  have hscale : (‖z‖⁻¹) ^ 2 = n⁻¹ := by rw [inv_pow, hz]
  let v : EuclideanSpace ℝ ι := ‖z‖⁻¹ • z
  have hv : ‖v‖ = 1 := by
    dsimp [v]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hznorm.ne']
  have hquad : ⟪v, X.toEuclideanLin v⟫ = ⟪z, X.toEuclideanLin z⟫ / n := by
    dsimp [v]
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    calc
      _ = (‖z‖⁻¹) ^ 2 * ⟪z, X.toEuclideanLin z⟫ := by ring
      _ = _ := by rw [hscale]; ring
  have hhigh' : X.trace * (1 - h) ≤ ⟪v, X.toEuclideanLin v⟫ := by
    rw [htrace, hquad]
    apply (le_div_iff₀ hn).mpr
    have hq := (le_div_iff₀ (sq_pos_of_pos hn)).mp hhigh
    nlinarith
  have halign := leading_eigenvector_alignment X hX u v μ h hu hv heig hmax
    (by simpa [htrace] using hn) hh hhigh'
  have hinner : ⟪u, v⟫ ^ 2 = ⟪u, z⟫ ^ 2 / n := by
    dsimp [v]
    rw [real_inner_smul_right, mul_pow, hscale]
    ring
  rw [hinner] at halign
  exact (le_div_iff₀ hn).mp halign

/-- The equivalent `z / sqrt n` alignment statement. -/
theorem leading_eigenvector_alignment_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℝ) (hX : X.PosSemidef)
    (u z : EuclideanSpace ℝ ι) (n μ h : ℝ)
    (hn : 0 < n) (htrace : X.trace = n) (hz : ‖z‖ ^ 2 = n)
    (hu : ‖u‖ = 1) (heig : X.toEuclideanLin u = μ • u)
    (hmax : ∀ i, hX.isHermitian.eigenvalues i ≤ μ) (hh : h < 1 / 2)
    (hhigh : 1 - h ≤ ⟪z, X.toEuclideanLin z⟫ / n ^ 2) :
    1 - h ≤ |⟪u, z⟫ / Real.sqrt n| ^ 2 := by
  rw [sq_abs, div_pow, Real.sq_sqrt hn.le]
  exact (le_div_iff₀ hn).mpr
    (leading_eigenvector_alignment_unnormalized X hX u z n μ h hn htrace hz hu heig hmax hh hhigh)

/-- Lemma 7.10 of the submitted paper: the coordinate signs of every unit
leading eigenvector have labeling error at most `h`.  The imported rounding
operation fixes `sign(0) = 1`, and its error is minimized over the two global
orientations of the planted binary labels. -/
theorem lemma7_10_spectral_rounding {n : ℕ} (hn : 2 ≤ n)
    (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.PosSemidef)
    (z : Fin n → ℝ) (hz : ∀ i, z i = 1 ∨ z i = -1)
    (u : EuclideanSpace ℝ (Fin n)) (μ h : ℝ)
    (htrace : X.trace = (n : ℝ)) (hu : ‖u‖ = 1)
    (heig : X.toEuclideanLin u = μ • u)
    (hmax : ∀ i, hX.isHermitian.eigenvalues i ≤ μ)
    (hh : 0 < h ∧ h < 1 / 2)
    (hhigh : 1 - h ≤ (z ⬝ᵥ (X *ᵥ z)) / (n : ℝ) ^ 2) :
    PurePrivacy1694SBMRounding.labelingError (fun i => u i) z ≤ h := by
  let zE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 z
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hzsq (i : Fin n) : z i ^ 2 = 1 := by rcases hz i with h | h <;> simp [h]
  have hzNorm : ‖zE‖ ^ 2 = (n : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [zE, hzsq]
  have hquadratic : ⟪zE, X.toEuclideanLin zE⟫ = z ⬝ᵥ (X *ᵥ z) := by
    simp [zE, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct_comm]
  have halign := leading_eigenvector_alignment_unnormalized X hX u zE n μ h
    hnR htrace hzNorm hu heig hmax hh.2 (by simpa [hquadratic] using hhigh)
  apply PurePrivacy1694SBMRounding.labeling_error_le_of_unit_alignment
    (fun i => u i) z h (by simpa using (show 0 < n by omega)) hz
  · rw [← EuclideanSpace.real_norm_sq_eq, hu, one_pow]
  · simpa [zE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using halign

end SBM1694Spectral
