import Solutions.SBMSpectral
import Solutions.SBMPartialStatement
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! The power-column approximation used in Corollary A.20. -/

namespace SBM1694Spectral

open scoped BigOperators RealInnerProductSpace Matrix
open Matrix

variable {n : ℕ}

def spectralColumn (X : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => X i j)

private theorem pow_mulVec_eigenvector (X : Matrix (Fin n) (Fin n) ℝ)
    (hX : X.IsHermitian) (i : Fin n) (k : ℕ) :
    (X ^ k) *ᵥ (hX.eigenvectorBasis i).ofLp =
      hX.eigenvalues i ^ k • (hX.eigenvectorBasis i).ofLp := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, hX.mulVec_eigenvectorBasis,
      Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

private theorem inner_eigenvector_column (X : Matrix (Fin n) (Fin n) ℝ)
    (hX : X.IsHermitian) (k : ℕ) (i j : Fin n) :
    ⟪hX.eigenvectorBasis i, spectralColumn (X ^ k) j⟫ =
      hX.eigenvalues i ^ k * hX.eigenvectorBasis i j := by
  have hP := hX.pow k
  have hmv := congrFun (pow_mulVec_eigenvector X hX i k) j
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hmv
  rw [← hmv]
  simp only [spectralColumn, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  apply Finset.sum_congr rfl
  intro l _
  have := hP.apply j l
  simp only [star_trivial] at this
  rw [this]

private theorem sum_eigenvector_coordinates (X : Matrix (Fin n) (Fin n) ℝ)
    (hX : X.IsHermitian) (j : Fin n) :
    ∑ i, (hX.eigenvectorBasis i j) ^ 2 = 1 := by
  have h := hX.eigenvectorBasis.sum_sq_inner_right (EuclideanSpace.single j (1 : ℝ))
  simp only [EuclideanSpace.inner_single_right, one_mul, conj_trivial, PiLp.norm_single,
    norm_one, one_pow] at h
  exact h

private theorem large_column (hn : 0 < n) (X : Matrix (Fin n) (Fin n) ℝ)
    (hX : X.IsHermitian) (i : Fin n) (k : ℕ) :
    ∃ j, (hX.eigenvalues i ^ k) ^ 2 / n ≤
      ⟪hX.eigenvectorBasis i, spectralColumn (X ^ k) j⟫ ^ 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hunit := hX.eigenvectorBasis.orthonormal.1 i
  have hsum : ∑ j, (hX.eigenvectorBasis i j) ^ 2 = 1 := by
    simpa [hunit] using (EuclideanSpace.real_norm_sq_eq (hX.eigenvectorBasis i)).symm
  have hmean : ∑ _j : Fin n, (1 / n : ℝ) ≤ ∑ j, (hX.eigenvectorBasis i j) ^ 2 := by
    rw [hsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    rfl
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le hne hmean
  refine ⟨j, ?_⟩
  rw [inner_eigenvector_column X hX, mul_pow, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hj) (sq_nonneg _)

private theorem spectral_deficit (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.PosSemidef)
    (top : Fin n)
    (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖ = 1) (g : ℝ)
    (hgap : ∀ i, i ≠ top → g ≤ hX.isHermitian.eigenvalues top - hX.isHermitian.eigenvalues i) :
    g * (1 - ⟪hX.isHermitian.eigenvectorBasis top, w⟫ ^ 2) ≤
      hX.isHermitian.eigenvalues top - ⟪w, X.toEuclideanLin w⟫ ∧
    hX.isHermitian.eigenvalues top - ⟪w, X.toEuclideanLin w⟫ ≤
      hX.isHermitian.eigenvalues top * (1 - ⟪hX.isHermitian.eigenvectorBasis top, w⟫ ^ 2) := by
  let ev := hX.isHermitian.eigenvalues
  let q := fun i => ⟪hX.isHermitian.eigenvectorBasis i, w⟫ ^ 2
  have hsum : ∑ i, q i = 1 := by
    dsimp [q]
    rw [hX.isHermitian.eigenvectorBasis.sum_sq_inner_right, hw, one_pow]
  have hsplit : ∑ i ∈ Finset.univ.erase top, q i = 1 - q top := by
    linarith [Finset.add_sum_erase (Finset.univ : Finset (Fin n)) q (Finset.mem_univ top)]
  have hdef : ev top - ⟪w, X.toEuclideanLin w⟫ =
      ∑ i ∈ Finset.univ.erase top, (ev top - ev i) * q i := by
    have hRay : ⟪w, X.toEuclideanLin w⟫ = ∑ i, ev i * q i :=
      rayleigh_eq_sum_eigenvalues hX.isHermitian w
    calc
      _ = ev top * (∑ i, q i) - ∑ i, ev i * q i := by rw [hsum, mul_one, hRay]
      _ = ∑ i, (ev top - ev i) * q i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        simp only [sub_mul]
      _ = _ := by
        rw [← Finset.add_sum_erase _ (fun i => (ev top - ev i) * q i) (Finset.mem_univ top)]
        simp only [sub_self, zero_mul, zero_add]
  change g * (1 - q top) ≤ ev top - _ ∧ ev top - _ ≤ ev top * (1 - q top)
  rw [hdef, ← hsplit, Finset.mul_sum, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (hgap i (Finset.ne_of_mem_erase hi)) (sq_nonneg _)
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (sub_le_self _ (hX.eigenvalues_nonneg i)) (sq_nonneg _)

private theorem normalize_spectralColumn (X : Matrix (Fin n) (Fin n) ℝ)
    (hX : X.PosSemidef) (hn : 0 < n) (top : Fin n)
    (hpos : 0 < hX.isHermitian.eigenvalues top)
    (hother : ∀ i, i ≠ top → hX.isHermitian.eigenvalues i ≤ hX.isHermitian.eigenvalues top / 2)
    (k : ℕ) :
    ∃ j : Fin n, 0 < ‖spectralColumn (X ^ k) j‖ ∧
      1 - ⟪hX.isHermitian.eigenvectorBasis top,
          ‖spectralColumn (X ^ k) j‖⁻¹ • spectralColumn (X ^ k) j⟫ ^ 2 ≤
        n * ((1 / 2 : ℝ) ^ k) ^ 2 := by
  let μ := hX.isHermitian.eigenvalues top
  let u := hX.isHermitian.eigenvectorBasis top
  obtain ⟨j, hj⟩ := large_column hn X hX.isHermitian top k
  let y := spectralColumn (X ^ k) j
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hproj : ⟪u, y⟫ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [← hX.isHermitian.eigenvectorBasis.sum_sq_inner_right]
    exact Finset.single_le_sum (s := Finset.univ)
      (f := fun i => ⟪hX.isHermitian.eigenvectorBasis i, y⟫ ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ top)
  have hcol : 0 < ‖y‖ := by
    have hmain : 0 < (μ ^ k) ^ 2 / (n : ℝ) := by positivity
    have := (hmain.trans_le hj).trans_le hproj
    nlinarith [norm_nonneg y]
  refine ⟨j, hcol, ?_⟩
  have horth : ‖y‖ ^ 2 - ⟪u, y⟫ ^ 2 ≤ ((μ / 2) ^ k) ^ 2 := by
    rw [← hX.isHermitian.eigenvectorBasis.sum_sq_inner_right,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ top)]
    change ⟪u, y⟫ ^ 2 + (∑ i ∈ Finset.univ.erase top,
      ⟪hX.isHermitian.eigenvectorBasis i, y⟫ ^ 2) - ⟪u, y⟫ ^ 2 ≤ _
    rw [add_sub_cancel_left]
    calc
      _ ≤ ∑ i ∈ Finset.univ.erase top,
          ((μ / 2) ^ k) ^ 2 * (hX.isHermitian.eigenvectorBasis i j) ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        dsimp [y]
        rw [inner_eigenvector_column X hX.isHermitian, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
          (pow_nonneg (hX.eigenvalues_nonneg i) _)
          (pow_le_pow_left₀ (hX.eigenvalues_nonneg i) (hother i (Finset.ne_of_mem_erase hi)) _) _)
          (sq_nonneg _)
      _ ≤ ∑ i, ((μ / 2) ^ k) ^ 2 * (hX.isHermitian.eigenvectorBasis i j) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun i _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = _ := by rw [← Finset.mul_sum, sum_eigenvector_coordinates X hX.isHermitian j, mul_one]
  change 1 - ⟪u, ‖y‖⁻¹ • y⟫ ^ 2 ≤ _
  rw [real_inner_smul_right, mul_pow, inv_pow, ← div_eq_inv_mul]
  have he : 1 - ⟪u, y⟫ ^ 2 / ‖y‖ ^ 2 = (‖y‖ ^ 2 - ⟪u, y⟫ ^ 2) / ‖y‖ ^ 2 := by
    field_simp
  rw [he]
  apply (div_le_iff₀ (sq_pos_of_pos hcol)).mpr
  have hnorm := (div_le_iff₀ hnR).mp (hj.trans hproj)
  calc
    _ ≤ ((μ / 2) ^ k) ^ 2 := horth
    _ = ((1 / 2 : ℝ) ^ k) ^ 2 * (μ ^ k) ^ 2 := by
      rw [div_eq_mul_inv, mul_pow, mul_pow, one_div]
      ring
    _ ≤ _ := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_left hnorm (sq_nonneg ((1 / 2 : ℝ) ^ k))

private theorem normalize_unit (y : EuclideanSpace ℝ (Fin n)) (hy : 0 < ‖y‖) :
    ‖‖y‖⁻¹ • y‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy.ne']

private theorem oriented_distance (u w : EuclideanSpace ℝ (Fin n))
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    ∃ v : EuclideanSpace ℝ (Fin n), (v = u ∨ v = -u) ∧ ‖v‖ = 1 ∧
      ‖w - v‖ ^ 2 ≤ 2 * (1 - ⟪u, w⟫ ^ 2) := by
  have key (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1)
      (ha : ⟪w, v⟫ = |⟪u, w⟫|) :
      ‖w - v‖ ^ 2 ≤ 2 * (1 - ⟪u, w⟫ ^ 2) := by
    rw [norm_sub_sq_real, hw, hv, ha]
    have hle := abs_real_inner_le_norm u w
    rw [hu, hw, mul_one] at hle
    nlinarith [mul_nonneg (abs_nonneg ⟪u, w⟫) (sub_nonneg.mpr hle), sq_abs ⟪u, w⟫]
  rcases le_or_gt 0 ⟪u, w⟫ with h | h
  · exact ⟨u, Or.inl rfl, hu, key u hu (by rw [real_inner_comm, abs_of_nonneg h])⟩
  · have hnu : ‖-u‖ = 1 := by simpa only [norm_neg] using hu
    exact ⟨-u, Or.inr rfl, hnu, key (-u) hnu (by rw [inner_neg_right,
      show ⟪w, u⟫ = ⟪u, w⟫ from real_inner_comm u w, abs_of_neg h])⟩

private theorem squared_inner_stable (a b z : EuclideanSpace ℝ (Fin n))
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hz : ‖z‖ = 1) :
    ⟪a, z⟫ ^ 2 - ⟪b, z⟫ ^ 2 ≤ 2 * ‖a - b‖ := by
  have hsum : |⟪a, z⟫ + ⟪b, z⟫| ≤ 2 := by
    calc
      _ ≤ |⟪a, z⟫| + |⟪b, z⟫| := abs_add_le ..
      _ ≤ 2 := by linarith [abs_real_inner_le_norm a z, abs_real_inner_le_norm b z,
        show ‖a‖ * ‖z‖ = 1 by simp [ha, hz], show ‖b‖ * ‖z‖ = 1 by simp [hb, hz]]
  have hdiff : |⟪a, z⟫ - ⟪b, z⟫| ≤ ‖a - b‖ := by
    simpa [inner_sub_left, hz] using abs_real_inner_le_norm (a - b) z
  rw [show ⟪a, z⟫ ^ 2 - ⟪b, z⟫ ^ 2 =
    (⟪a, z⟫ - ⟪b, z⟫) * (⟪a, z⟫ + ⟪b, z⟫) by ring]
  calc
    _ ≤ |(⟪a, z⟫ - ⟪b, z⟫) * (⟪a, z⟫ + ⟪b, z⟫)| := le_abs_self _
    _ ≤ _ := by
      rw [abs_mul, mul_comm 2]
      exact mul_le_mul hdiff hsum (abs_nonneg _) (norm_nonneg _)

/-- For a PSD trace-`n` matrix correlated with a unit vector, every column of its
power with maximal Rayleigh quotient has the required squared alignment. -/
theorem power_column_alignment (hn : 2 ≤ n) (X : Matrix (Fin n) (Fin n) ℝ)
    (hX : X.PosSemidef) (htrace : X.trace = n)
    (z : EuclideanSpace ℝ (Fin n)) (hz : ‖z‖ = 1)
    (α h : ℝ) (hα : α < 1 / 4) (hh : h ≤ α)
    (hhigh : (n : ℝ) * (1 - h) ≤ ⟪z, X.toEuclideanLin z⟫)
    (k : ℕ) (hk : (1 / 2 : ℝ) ^ k ≤ α / (4 * n)) :
    ∃ j : Fin n, 0 < ‖spectralColumn (X ^ k) j‖ ∧
      ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 →
        ⟪‖spectralColumn (X ^ k) j‖⁻¹ • spectralColumn (X ^ k) j,
          X.toEuclideanLin (‖spectralColumn (X ^ k) j‖⁻¹ • spectralColumn (X ^ k) j)⟫ ≤
          ⟪w, X.toEuclideanLin w⟫ →
        1 - h - α ≤ ⟪w, z⟫ ^ 2 := by
  have hn' : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn'
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  let ev := hX.isHermitian.eigenvalues
  obtain ⟨top, _, htop⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) ev
    ⟨⟨0, hn'⟩, Finset.mem_univ _⟩
  let μ := ev top
  let u := hX.isHermitian.eigenvectorBasis top
  have hmax (i : Fin n) : ev i ≤ μ := htop i (Finset.mem_univ _)
  have hsum : ∑ i, ev i = (n : ℝ) := hX.isHermitian.trace_eq_sum_eigenvalues.symm.trans htrace
  have hμle : μ ≤ (n : ℝ) := by
    rw [← hsum]
    exact Finset.single_le_sum (fun i _ => hX.eigenvalues_nonneg i) (Finset.mem_univ top)
  have hzRay : ⟪z, X.toEuclideanLin z⟫ ≤ μ := by
    have H := hX.isHermitian.eigenvectorBasis.sum_sq_inner_right z
    rw [hz, one_pow] at H
    rw [rayleigh_eq_sum_eigenvalues hX.isHermitian, ← mul_one μ, ← H, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hmax i) (sq_nonneg _)
  have hμ : 3 / 4 * (n : ℝ) ≤ μ := by
    calc
      _ ≤ (n : ℝ) * (1 - h) := by
        rw [mul_comm (3 / 4 : ℝ)]
        exact mul_le_mul_of_nonneg_left (by linarith) hnR.le
      _ ≤ _ := hhigh.trans hzRay
  have hμpos : 0 < μ := by linarith
  have hev (i : Fin n) (hi : i ≠ top) : ev i ≤ (n : ℝ) / 4 := by
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i, top})
      (fun l _ _ => hX.eigenvalues_nonneg l)
    change ∑ l ∈ ({i, top} : Finset (Fin n)), ev l ≤ ∑ l, ev l at hs
    rw [Finset.sum_pair hi, hsum] at hs
    change ev i + μ ≤ _ at hs
    linarith
  have hgap (i : Fin n) (hi : i ≠ top) : (n : ℝ) / 2 ≤ μ - ev i := by
    linarith [hev i hi]
  obtain ⟨j, hj, hgood⟩ := normalize_spectralColumn X hX hn' top hμpos
    (fun i hi => by
      change ev i ≤ μ / 2
      linarith [hev i hi]) k
  refine ⟨j, hj, ?_⟩
  let v := ‖spectralColumn (X ^ k) j‖⁻¹ • spectralColumn (X ^ k) j
  have hv := normalize_unit _ hj
  intro w hw hbest
  have hdefv := (spectral_deficit X hX top v hv ((n : ℝ) / 2) hgap).2
  have hdefw := (spectral_deficit X hX top w hw ((n : ℝ) / 2) hgap).1
  let r := (1 / 2 : ℝ) ^ k
  have hr : 0 ≤ r := by positivity
  have hperp : 1 - ⟪u, w⟫ ^ 2 ≤ 2 * (n : ℝ) * r ^ 2 := by
    have hb : (n : ℝ) / 2 * (1 - ⟪u, w⟫ ^ 2) ≤ (n : ℝ) ^ 2 * r ^ 2 := by
      calc
        _ ≤ μ - ⟪w, X.toEuclideanLin w⟫ := hdefw
        _ ≤ μ - ⟪v, X.toEuclideanLin v⟫ := sub_le_sub_left hbest μ
        _ ≤ μ * (1 - ⟪u, v⟫ ^ 2) := hdefv
        _ ≤ μ * ((n : ℝ) * r ^ 2) := mul_le_mul_of_nonneg_left hgood hμpos.le
        _ ≤ _ := by
          calc
            _ ≤ (n : ℝ) * ((n : ℝ) * r ^ 2) :=
              mul_le_mul_of_nonneg_right hμle (by positivity)
            _ = _ := by ring
    apply le_of_mul_le_mul_left (a := (n : ℝ) / 2) _ (by positivity)
    rw [show (n : ℝ) / 2 * (2 * (n : ℝ) * r ^ 2) = (n : ℝ) ^ 2 * r ^ 2 by ring]
    exact hb
  have hu : ‖u‖ = 1 := hX.isHermitian.eigenvectorBasis.orthonormal.1 top
  obtain ⟨a, ha, hau, hdist⟩ := oriented_distance u w hu hw
  have hk' : 4 * (n : ℝ) * r ≤ α := by
    change 4 * (n : ℝ) * ((1 / 2 : ℝ) ^ k) ≤ α
    rw [mul_comm]
    exact (le_div_iff₀ (show (0 : ℝ) < 4 * n by positivity)).mp hk
  have hb : 2 * ‖w - a‖ ≤ α := by
    have hnm : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_right hnm (sq_nonneg r)
    have hsq : ‖w - a‖ ^ 2 ≤ (2 * (n : ℝ) * r) ^ 2 := by nlinarith
    have hd := (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ 2 * (n : ℝ) * r by positivity)).mp hsq
    linarith
  have ha' : ⟪a, z⟫ ^ 2 = ⟪u, z⟫ ^ 2 := by
    rcases ha with rfl | rfl <;> simp
  have heig : X.toEuclideanLin u = μ • u := by
    ext i
    exact congrFun (hX.isHermitian.mulVec_eigenvectorBasis top) i
  have halign := leading_eigenvector_alignment X hX u z μ h hu hz heig hmax
      (by simpa [htrace] using hnR) (by linarith)
      (by simpa [htrace] using hhigh)
  have hs := squared_inner_stable a w z hau hw hz
  rw [norm_sub_rev, ha'] at hs
  linarith

end SBM1694Spectral

namespace PurePrivacy1694.SBMPartial

open scoped BigOperators RealInnerProductSpace Matrix
open Matrix SBM1694Spectral
open PurePrivacy1694SBMRounding

variable {n : ℕ}

/-- Binary length implements the exact logarithmic exponent of Corollary A.20. -/
def spectralExponent (n : ℕ) (α : ℚ) : ℕ :=
  (⌈4 * (n : ℚ) / α⌉₊ - 1).size

theorem spectralExponent_eq (hn : 0 < n) {α : ℚ} (hα : 0 < α) :
    spectralExponent n α = ⌈Real.logb 2 (4 * (n : ℝ) / (α : ℝ))⌉₊ := by
  have hx : (0 : ℝ) < 4 * (n : ℝ) / (α : ℝ) := by positivity
  have hb (k : ℕ) : spectralExponent n α ≤ k ↔ 4 * (n : ℝ) / (α : ℝ) ≤ 2 ^ k := by
    unfold spectralExponent
    rw [Nat.size_le]
    have he : ⌈4 * (n : ℚ) / α⌉₊ - 1 < 2 ^ k ↔ ⌈4 * (n : ℚ) / α⌉₊ ≤ 2 ^ k := by
      have hpow : 0 < (2 : ℕ) ^ k := by positivity
      omega
    rw [he, Nat.ceil_le]
    exact_mod_cast Iff.rfl
  have hr (k : ℕ) : ⌈Real.logb 2 (4 * (n : ℝ) / (α : ℝ))⌉₊ ≤ k ↔
      4 * (n : ℝ) / (α : ℝ) ≤ 2 ^ k := by
    rw [Nat.ceil_le, Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hx, Real.rpow_natCast]
  exact le_antisymm ((hb _).2 ((hr _).1 le_rfl)) ((hr _).2 ((hb _).1 le_rfl))

private theorem spectralExponent_accuracy (hn : 0 < n) {α : ℚ} (hα : 0 < α) :
    (1 / 2 : ℝ) ^ spectralExponent n α ≤ (α : ℝ) / (4 * n) := by
  have hx : (0 : ℝ) < 4 * (n : ℝ) / (α : ℝ) := by positivity
  have hb : 4 * (n : ℝ) / (α : ℝ) ≤ 2 ^ spectralExponent n α := by
    rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hx,
      ← Nat.ceil_le, spectralExponent_eq hn hα]
  simpa only [one_div, inv_pow, inv_div] using one_div_le_one_div_of_le hx hb

/-- Squared Euclidean norm of a rational vector. -/
def spectralSqNorm (v : Fin n → ℚ) : ℚ := ∑ i, v i ^ 2

/-- Rational Rayleigh quotient. Its value on zero is unused. -/
def spectralRayleigh (X : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) : ℚ :=
  (v ⬝ᵥ (X *ᵥ v)) / spectralSqNorm v

/-- First nonzero column of the power with maximal Rayleigh quotient. -/
def spectralIndex (X : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) : Option (Fin n) :=
  ((List.finRange n).filter fun j => 0 < spectralSqNorm (fun i => (X ^ k) i j)).argmax
    (fun j => spectralRayleigh X (fun i => (X ^ k) i j))

/-- Execute the paper's sign rounding with `true` representing `+1`.
The fallback is used only when the power has no nonzero column. -/
def spectralRound (X : Matrix (Fin n) (Fin n) ℚ) (α : ℚ) : KSMain.Label n :=
  let k := spectralExponent n α
  match spectralIndex X k with
  | none => fun _ => true
  | some j => fun i => decide (0 ≤ (X ^ k) i j)

private theorem mem_spectralCandidates (X : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) (j : Fin n) :
    j ∈ (List.finRange n).filter (fun l => decide (0 < spectralSqNorm (fun i => (X ^ k) i l))) ↔
      0 < spectralSqNorm (fun i => (X ^ k) i j) := by
  simp

/-- The chosen column is nonzero, maximizes the Rayleigh quotient, and is
the smallest index among columns with the same maximal quotient. -/
theorem spectralIndex_spec (X : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) {j : Fin n}
    (hj : spectralIndex X k = some j) :
    0 < spectralSqNorm (fun i => (X ^ k) i j) ∧
      (∀ l, 0 < spectralSqNorm (fun i => (X ^ k) i l) →
        spectralRayleigh X (fun i => (X ^ k) i l) ≤
          spectralRayleigh X (fun i => (X ^ k) i j)) ∧
      ∀ l, 0 < spectralSqNorm (fun i => (X ^ k) i l) →
        spectralRayleigh X (fun i => (X ^ k) i l) =
          spectralRayleigh X (fun i => (X ^ k) i j) → j ≤ l := by
  have hs := List.argmax_eq_some_iff.mp hj
  refine ⟨(mem_spectralCandidates X k j).mp hs.1,
    fun l hl => hs.2.1 l ((mem_spectralCandidates X k l).mpr hl), ?_⟩
  intro l hl he
  let L := (List.finRange n).filter
    (fun a => decide (0 < spectralSqNorm (fun i => (X ^ k) i a)))
  have hjL : j ∈ L := hs.1
  have hlL : l ∈ L := (mem_spectralCandidates X k l).mpr hl
  have hsrt : L.SortedLT := ((List.sortedLT_finRange n).pairwise.filter _).sortedLT
  have horder : L.idxOf j ≤ L.idxOf l := hs.2.2 l hlL he.ge
  have hj' : L.idxOf j < L.length := List.idxOf_lt_length_iff.mpr hjL
  have hl' : L.idxOf l < L.length := List.idxOf_lt_length_iff.mpr hlL
  have h := hsrt.sortedLE.getElem_le_getElem_of_le (hi := hj') (hj := hl') horder
  simpa only [List.getElem_idxOf] using h

noncomputable def spectralRealMatrix (X : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℝ :=
  X.map (Rat.castHom ℝ)

private def realVector (v : Fin n → ℚ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => (v i : ℝ))

private theorem realVector_column (X : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) (j : Fin n) :
    realVector (fun i => (X ^ k) i j) = spectralColumn (spectralRealMatrix X ^ k) j := by
  ext i
  exact congrFun (congrFun (Matrix.map_pow X (Rat.castHom ℝ) k) i) j

private theorem realVector_sqNorm (v : Fin n → ℚ) :
    ‖realVector v‖ ^ 2 = (spectralSqNorm v : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  push_cast [spectralSqNorm]
  rfl

private theorem spectralRealMatrix_trace (X : Matrix (Fin n) (Fin n) ℚ)
    (htrace : X.trace = (n : ℚ)) : (spectralRealMatrix X).trace = (n : ℝ) := by
  change (∑ i, (X i i : ℝ)) = (n : ℝ)
  simpa only [Matrix.trace, Matrix.diag, Rat.cast_sum, Rat.cast_natCast] using
    congrArg (Rat.cast : ℚ → ℝ) htrace

/-- Every positive-trace PSD input has a nonzero power column, whether or not
it satisfies the planted correlation premise. -/
theorem spectralIndex_exists (hn : 0 < n) (X : Matrix (Fin n) (Fin n) ℚ)
    (hX : (spectralRealMatrix X).PosSemidef) (htrace : X.trace = (n : ℚ)) (k : ℕ) :
    ∃ j, spectralIndex X k = some j := by
  let T := spectralRealMatrix X
  let ev := hX.isHermitian.eigenvalues
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : ∑ i, ev i = (n : ℝ) :=
    hX.isHermitian.trace_eq_sum_eigenvalues.symm.trans (spectralRealMatrix_trace X htrace)
  have htop : ∃ top, 0 < ev top := by
    by_contra! hp
    have hnonpos : ∑ i, ev i ≤ 0 := Finset.sum_nonpos (fun i _ => hp i)
    linarith
  obtain ⟨top, htop⟩ := htop
  obtain ⟨l, hl⟩ := large_column hn T hX.isHermitian top k
  let y := spectralColumn (T ^ k) l
  have hp : 0 < ⟪hX.isHermitian.eigenvectorBasis top, y⟫ ^ 2 :=
    lt_of_lt_of_le (show 0 < (ev top ^ k) ^ 2 / (n : ℝ) by positivity) hl
  have hs : ⟪hX.isHermitian.eigenvectorBasis top, y⟫ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [← hX.isHermitian.eigenvectorBasis.sum_sq_inner_right]
    exact Finset.single_le_sum (s := Finset.univ)
      (f := fun i => ⟪hX.isHermitian.eigenvectorBasis i, y⟫ ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ top)
  have hnonzero : 0 < spectralSqNorm (fun i => (X ^ k) i l) := by
    have h := hp.trans_le hs
    change 0 < ‖spectralColumn (T ^ k) l‖ ^ 2 at h
    rw [← realVector_column X k l, realVector_sqNorm] at h
    exact_mod_cast h
  apply Option.ne_none_iff_exists'.mp
  intro he
  have hmem := (mem_spectralCandidates X k l).mpr hnonzero
  rw [spectralIndex, List.argmax_eq_none] at he
  rw [he] at hmem
  exact List.not_mem_nil hmem

private theorem realVector_rayleigh (X : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ)
    (hv : 0 < ‖realVector v‖) :
    let w := ‖realVector v‖⁻¹ • realVector v
    ⟪w, (spectralRealMatrix X).toEuclideanLin w⟫ = (spectralRayleigh X v : ℝ) := by
  dsimp [spectralRayleigh]
  rw [map_smul, real_inner_smul_left, real_inner_smul_right]
  have hq : ⟪realVector v, (spectralRealMatrix X).toEuclideanLin (realVector v)⟫ =
      (((v ⬝ᵥ (X *ᵥ v)) : ℚ) : ℝ) := by
    simp only [realVector, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
      star_trivial, Matrix.mulVec, dotProduct, spectralRealMatrix, Matrix.map_apply]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  rw [hq, Rat.cast_div, ← realVector_sqNorm]
  field_simp

private theorem labelingError_eq_error (y z : KSMain.Label n) (hn : 0 < n) :
    labelingError (fun i => KSMain.sign (y i)) (fun i => KSMain.sign (z i)) = error y z := by
  let D := mismatchCount (fun i => KSMain.sign (y i)) (fun i => KSMain.sign (z i))
  let E := mismatchCount (fun i => KSMain.sign (y i)) (fun i => -KSMain.sign (z i))
  let s := ∑ i, KSMain.sign (y i) * KSMain.sign (z i)
  have hD : s = n - 2 * (D : ℝ) := by
    have he (i : Fin n) : KSMain.sign (y i) * KSMain.sign (z i) =
        1 - 2 * (if signPlus (KSMain.sign (y i)) ≠ KSMain.sign (z i) then 1 else 0 : ℝ) := by
      cases hy : y i <;> cases hz : z i <;> norm_num [KSMain.sign, signPlus, hy, hz]
    simp only [s, he, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, D, mismatchCount]
  have hE : -s = n - 2 * (E : ℝ) := by
    have he (i : Fin n) : -(KSMain.sign (y i) * KSMain.sign (z i)) =
        1 - 2 * (if signPlus (KSMain.sign (y i)) ≠ - KSMain.sign (z i) then 1 else 0 : ℝ) := by
      cases hy : y i <;> cases hz : z i <;> norm_num [KSMain.sign, signPlus, hy, hz]
    simp only [s, ← Finset.sum_neg_distrib, he, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_filter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, E, mismatchCount]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  change min ((D : ℝ) / Fintype.card (Fin n)) ((E : ℝ) / Fintype.card (Fin n)) =
    1 / 2 * (1 - |s| / n)
  rw [Fintype.card_fin]
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs, min_eq_left ((div_le_div_iff_of_pos_right hnR).2 (by linarith))]
    field_simp
    linarith
  · rw [abs_of_neg hs, min_eq_right ((div_le_div_iff_of_pos_right hnR).2 (by linarith))]
    field_simp
    linarith

/-- Corollary A.20: the exact rational power-column algorithm achieves the
claimed recovery error. No real square root is evaluated by the algorithm. -/
theorem spectralRound_accuracy (hn : 2 ≤ n) (X : Matrix (Fin n) (Fin n) ℚ)
    (hX : (spectralRealMatrix X).PosSemidef) (htrace : X.trace = (n : ℚ))
    {α : ℚ} (hα : 0 < α) (hα' : α < 1 / 4) (z : KSMain.Label n)
    {h : ℝ} (_hh : 0 ≤ h) (hh' : h ≤ (α : ℝ))
    (hhigh : 1 - h ≤
      ((fun i => KSMain.sign (z i)) ⬝ᵥ (spectralRealMatrix X *ᵥ fun i => KSMain.sign (z i))) / (n : ℝ) ^ 2) :
    error (spectralRound X α) z ≤ h + (α : ℝ) := by
  let T := spectralRealMatrix X
  let x := fun i => KSMain.sign (z i)
  let zE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  let zp := ‖zE‖⁻¹ • zE
  let k := spectralExponent n α
  have hn' : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn'
  have hs (i : Fin n) : x i = 1 ∨ x i = -1 := by
    cases hz : z i <;> simp [x, KSMain.sign, hz]
  have hs2 (i : Fin n) : x i ^ 2 = 1 := by rcases hs i with e | e <;> simp [e]
  have hzE : ‖zE‖ ^ 2 = (n : ℝ) := by rw [EuclideanSpace.real_norm_sq_eq]; simp [zE, hs2]
  have hzpos : 0 < ‖zE‖ := by
    have h := norm_nonneg zE
    nlinarith
  have hzp : ‖zp‖ = 1 := normalize_unit zE hzpos
  have hquad : ⟪zp, T.toEuclideanLin zp⟫ = (x ⬝ᵥ (T *ᵥ x)) / n := by
    dsimp only [zp]
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← pow_two,
      show (‖zE‖⁻¹ : ℝ) ^ 2 = (n : ℝ)⁻¹ by rw [inv_pow, hzE]]
    have hq : ⟪zE, T.toEuclideanLin zE⟫ = x ⬝ᵥ (T *ᵥ x) := by
      simp [zE, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct_comm]
    rw [hq]
    ring
  have hhigh' : (n : ℝ) * (1 - h) ≤ ⟪zp, T.toEuclideanLin zp⟫ := by
    rw [hquad, le_div_iff₀ hnR]
    have hq := (le_div_iff₀ (sq_pos_of_pos hnR)).mp hhigh
    convert hq using 1
    ring
  have ht : T.trace = (n : ℝ) := spectralRealMatrix_trace X htrace
  have hαR : (α : ℝ) < 1 / 4 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_lt.mpr hα' : (α : ℝ) < ((1 / 4 : ℚ) : ℝ))
  obtain ⟨l, hl, hgood⟩ := power_column_alignment hn T hX ht zp hzp (α : ℝ) h
    hαR hh' hhigh' k (spectralExponent_accuracy hn' hα)
  have hc (j : Fin n) : 0 < spectralSqNorm (fun i => (X ^ k) i j) ↔
      0 < ‖spectralColumn (T ^ k) j‖ := by
    have he : (0 < spectralSqNorm (fun i => (X ^ k) i j)) ↔
        (0 : ℝ) < (spectralSqNorm (fun i => (X ^ k) i j) : ℝ) := by exact_mod_cast Iff.rfl
    rw [he, ← realVector_sqNorm, realVector_column]
    exact ⟨fun h => by nlinarith [norm_nonneg (spectralColumn (T ^ k) j)], sq_pos_of_pos⟩
  obtain ⟨j, hj⟩ := spectralIndex_exists hn' X hX htrace k
  have hspec := spectralIndex_spec X k hj
  let w := realVector (fun i => (X ^ k) i j)
  let u := ‖w‖⁻¹ • w
  have hw : 0 < ‖w‖ := by
    dsimp [w]
    rw [realVector_column]
    exact (hc j).mp hspec.1
  have hu : ‖u‖ = 1 := normalize_unit w hw
  have hbest : ⟪‖spectralColumn (T ^ k) l‖⁻¹ • spectralColumn (T ^ k) l,
      T.toEuclideanLin (‖spectralColumn (T ^ k) l‖⁻¹ • spectralColumn (T ^ k) l)⟫ ≤
      ⟪u, T.toEuclideanLin u⟫ := by
    have hv : 0 < ‖realVector (fun i => (X ^ k) i l)‖ := by rw [realVector_column]; exact hl
    rw [← realVector_column X k l, realVector_rayleigh X _ hv]
    change _ ≤ ⟪‖w‖⁻¹ • w, T.toEuclideanLin (‖w‖⁻¹ • w)⟫
    rw [realVector_rayleigh X _ hw]
    exact_mod_cast hspec.2.1 l ((hc l).mpr hl)
  have halign := hgood u hu hbest
  have hinner : ⟪u, zp⟫ ^ 2 = (∑ i, x i * u i) ^ 2 / n := by
    dsimp only [zp]
    rw [real_inner_smul_right, mul_pow, inv_pow, hzE]
    have he : ⟪u, zE⟫ = ∑ i, x i * u i := by
      simp [zE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [he]
    ring
  rw [hinner] at halign
  have herr := labeling_error_le_of_unit_alignment (fun i => u i) x (h + (α : ℝ))
    (by simpa using hn') hs (by rw [← EuclideanSpace.real_norm_sq_eq, hu, one_pow])
    (by
      rw [Fintype.card_fin]
      have hh := (le_div_iff₀ hnR).mp halign
      rw [show (1 - (h + (α : ℝ))) * n = (1 - h - α) * n by ring]
      exact hh)
  rw [← labelingError_eq_error _ _ hn']
  have hsign (i : Fin n) : signPlus (KSMain.sign (spectralRound X α i)) = signPlus (u i) := by
    have hi : u i = ‖w‖⁻¹ * ((X ^ k) i j : ℝ) := rfl
    unfold spectralRound
    change signPlus (KSMain.sign ((match spectralIndex X k with
          | none => fun _ => true
          | some j => fun i => decide (0 ≤ (X ^ k) i j)) i)) = _
    rw [hj, hi]
    have hp : 0 < ‖w‖⁻¹ := inv_pos.mpr hw
    by_cases hq : 0 ≤ (X ^ k) i j
    · have hr : (0 : ℝ) ≤ ((X ^ k) i j : ℝ) := by exact_mod_cast hq
      simp [hq, KSMain.sign, signPlus, mul_nonneg hp.le hr]
    · have hr : ((X ^ k) i j : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hq
      simp [hq, KSMain.sign, signPlus, not_le_of_gt (mul_neg_of_pos_of_neg hp hr)]
  simpa only [labelingError, mismatchCount, hsign, x] using herr

end PurePrivacy1694.SBMPartial
