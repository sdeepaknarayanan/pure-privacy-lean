module

public import MaxCut.Recovery

/-!
# Repair of approximate second moments

The matrix implication P0–P3 of Lemma A.62 (`lem:psdrepair`). The signed
Laplacian of the approximate moment matrix gives a quadratic form for the
two geometric bounds. The positive-part operation acts on the normalized
matrix's eigenvalues.
-/

@[expose] public section

open Matrix Finset MaxCut
open scoped BigOperators

namespace ListDecoding.PSDRepair

variable {d n : ℕ}

noncomputable def quad (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  x ⬝ᵥ (A *ᵥ x)

noncomputable def rowSum (W : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  ∑ j, W i j

noncomputable def degree (W : Matrix (Fin n) (Fin n) ℝ) (m e : ℝ) (i : Fin n) : ℝ :=
  rowSum W i / m + Real.sqrt e

noncomputable def signedLaplacian (W : Matrix (Fin n) (Fin n) ℝ) (m e : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (degree W m e) - m⁻¹ • W

noncomputable def degreeRoot (W : Matrix (Fin n) (Fin n) ℝ) (m e : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i => Real.sqrt (degree W m e i)

noncomputable def inverseDegreeRoot (W : Matrix (Fin n) (Fin n) ℝ) (m e : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i => (Real.sqrt (degree W m e i))⁻¹

noncomputable def normalized (W : Matrix (Fin n) (Fin n) ℝ) (m e : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  m⁻¹ • (inverseDegreeRoot W m e * W * inverseDegreeRoot W m e)

noncomputable def scaledData (X : Matrix (Fin d) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (m e : ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  (Real.sqrt m)⁻¹ • (X * degreeRoot W m e)

noncomputable def positivePart {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    Matrix (Fin n) (Fin n) ℝ := specIdx hA fun i => max (hA.eigenvalues i) 0

theorem dot_self_eq_sum (x : Fin n → ℝ) : x ⬝ᵥ x = ∑ i, (x i) ^ 2 := by
  simp only [dotProduct, pow_two]

private theorem quad_diagonal (a x : Fin n → ℝ) :
    quad (Matrix.diagonal a) x = ∑ i, a i * x i ^ 2 := by
  simp only [quad, Matrix.mulVec_diagonal, dotProduct]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem quad_sub (A B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quad (A - B) x = quad A x - quad B x := by
  rw [quad, Matrix.sub_mulVec, dotProduct_sub]
  rfl

theorem quad_smul (a : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quad (a • A) x = a * quad A x := by
  rw [quad, Matrix.smul_mulVec, dotProduct_smul]
  rfl

theorem quad_congr (X : Matrix (Fin d) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin d → ℝ) :
    quad (X * A * Xᵀ) x = quad A (Xᵀ *ᵥ x) := by
  unfold quad
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]

theorem psd_congr (X : Matrix (Fin d) (Fin n) ℝ) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsPSD A) : IsPSD (X * A * Xᵀ) := by
  refine ⟨?_, ?_⟩
  · unfold Matrix.IsSymm
    rw [transpose_mul, transpose_mul, transpose_transpose, hA.1.eq, Matrix.mul_assoc]
  · intro x
    change 0 ≤ quad (X * A * Xᵀ) x
    rw [quad_congr]
    exact hA.2 _

theorem psd_specIdx {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) : IsPSD (specIdx hA w) := by
  refine ⟨specIdx_isSymm hA _, fun x => ?_⟩
  rw [quad_specIdx]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

theorem positivePart_psd {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    IsPSD (positivePart hA) :=
  psd_specIdx hA _ fun i => le_max_right (hA.eigenvalues i) 0

theorem positivePart_dominates {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    IsPSD (positivePart hA - A) := by
  have h : positivePart hA - A = specIdx hA (fun i => max (hA.eigenvalues i) 0 - hA.eigenvalues i) := by
    conv_lhs => arg 2; rw [← specIdx_eigenvalues hA]
    exact specIdx_sub hA _ _
  rw [h]
  exact psd_specIdx hA _ fun i => sub_nonneg.mpr (le_max_left _ _)

theorem trace_specIdx' {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (w : Fin n → ℝ) : Matrix.trace (specIdx hA w) = ∑ i, w i := by
  rw [specIdx, Matrix.trace_mul_comm, ← Matrix.mul_assoc, eigU_transpose_mul, one_mul,
    Matrix.trace_diagonal]

theorem eig_weighted_bounds {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {a b : ℝ} (ha : ∀ x : Fin n → ℝ, a * (x ⬝ᵥ x) ≤ quad A x)
    (hb : ∀ x : Fin n → ℝ, quad A x ≤ b * (x ⬝ᵥ x)) (i : Fin n) :
    a ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ b := by
  let x := eigU hA *ᵥ Pi.single i (1 : ℝ)
  have hx : eigCoord hA x = Pi.single i 1 := by
    unfold x eigCoord
    rw [Matrix.mulVec_mulVec, eigU_transpose_mul, Matrix.one_mulVec]
  have hnorm : x ⬝ᵥ x = 1 := by
    rw [← sum_eigCoord_sq hA, hx]
    simp [Pi.single_apply]
  have hq : quad A x = hA.eigenvalues i := by
    unfold quad
    rw [quad_eq_sum hA, hx]
    simp [Pi.single_apply, mul_ite]
  constructor
  · simpa only [hnorm, hq, mul_one] using ha x
  · simpa only [hnorm, hq, mul_one] using hb x

/-- The squared separation sum of a real vector is bounded by twice the sample
count times its squared norm. -/
theorem sum_pair_sq_sub_le (x : Fin n → ℝ) :
    (∑ i, ∑ j, (x i - x j) ^ 2) ≤ 2 * (n : ℝ) * (x ⬝ᵥ x) := by
  have h : (∑ i, ∑ j, (x i - x j) ^ 2) =
      2 * (n : ℝ) * (x ⬝ᵥ x) - 2 * (∑ i, x i) ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    rw [dot_self_eq_sum]
    simp_rw [← Finset.mul_sum]
    ring_nf
    simp_rw [← Finset.sum_mul]
    ring
  rw [h]
  exact sub_le_self _ (by positivity)

/-- The signed Laplacian's exact quadratic representation. -/
theorem signedLaplacian_quad (W : Matrix (Fin n) (Fin n) ℝ) (hW : W.IsSymm)
    (m e : ℝ) (x : Fin n → ℝ) :
    quad (signedLaplacian W m e) x =
      (1 / (2 * m)) * (∑ i, ∑ j, W i j * (x i - x j) ^ 2) + Real.sqrt e * (x ⬝ᵥ x) := by
  let a := ∑ i, ∑ j, W i j * x i ^ 2
  let b := ∑ i, ∑ j, W i j * x j ^ 2
  let c := ∑ i, ∑ j, W i j * x i * x j
  have hb : b = a := by
    unfold a b
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [show W j i = W i j from congr_fun₂ hW.eq i j]
  have hWq : quad W x = c := by
    simp only [quad, c, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hDq : quad (Matrix.diagonal (degree W m e)) x =
      m⁻¹ * a + Real.sqrt e * (x ⬝ᵥ x) := by
    rw [quad_diagonal, dot_self_eq_sum]
    simp only [degree, rowSum, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    unfold a
    simp only [Finset.sum_mul, Finset.mul_sum, div_eq_mul_inv]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hsum : (∑ i, ∑ j, W i j * (x i - x j) ^ 2) = a + b - 2 * c := by
    have hm (i j : Fin n) : W i j * (x i - x j) ^ 2 =
        W i j * x i ^ 2 + W i j * x j ^ 2 - 2 * (W i j * x i * x j) := by ring
    simp only [hm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, a, b, c]
  rw [signedLaplacian, quad_sub, quad_smul, hWq, hDq, hsum, hb]
  rw [one_div, mul_inv]
  ring

theorem signedLaplacian_psd (W : Matrix (Fin n) (Fin n) ℝ) (hW : W.IsSymm)
    {m e : ℝ} (hm : 0 < m) (he : 0 ≤ e)
    (hEntries : ∀ i j, -e ≤ W i j) (her : e * (n : ℝ) / m ≤ Real.sqrt e) :
    IsPSD (signedLaplacian W m e) := by
  refine ⟨?_, ?_⟩
  · unfold signedLaplacian Matrix.IsSymm
    rw [transpose_sub, transpose_smul, hW.eq, diagonal_transpose]
  · intro x
    change 0 ≤ quad (signedLaplacian W m e) x
    rw [signedLaplacian_quad W hW]
    have h1 : -e * (∑ i, ∑ j, (x i - x j) ^ 2) ≤ ∑ i, ∑ j, W i j * (x i - x j) ^ 2 := by
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hEntries i j) (sq_nonneg _)
    have h2 := mul_le_mul_of_nonpos_left (sum_pair_sq_sub_le x) (neg_nonpos.mpr he)
    have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) (by positivity : 0 ≤ 1 / (2 * m))
    have h4 := mul_le_mul_of_nonneg_right her (dot_self_nonneg x)
    have heq : (1 / (2 * m)) * (-e * (2 * (n : ℝ) * (x ⬝ᵥ x))) =
        -(e * (n : ℝ) / m * (x ⬝ᵥ x)) := by field_simp
    rw [heq] at h3
    linarith

/-- The exact N3 premise implies every scalar bound used by A.62. -/
theorem n3_consequences (hd : 0 < d) {t : ℕ} (ht : 2 ≤ t)
    {α η R e : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (hη : 0 ≤ η) (hR : 1 ≤ R)
    (he : 0 ≤ e) (hN3 : e ≤ (α * min η 1 / (100 * d * R ^ 2)) ^ t) :
    2 * e ≤ Real.sqrt e / 2 ∧ e / α ≤ Real.sqrt e ∧ e ≤ Real.sqrt e ∧
      e + (Real.sqrt e * R ^ 2) / α ≤ 1 / 50 ∧
      Real.sqrt e / α ≤ 1 / 100 ∧ (d : ℝ) * e ≤ 1 / 10000 := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hR₂ : 1 ≤ R ^ 2 := by nlinarith only [hR, sq_nonneg (R - 1)]
  let q := α * min η 1 / (100 * (d : ℝ) * R ^ 2)
  have hq₀ : 0 ≤ q := div_nonneg (mul_nonneg hα.le (le_min hη zero_le_one)) (by positivity)
  have hmin : α * min η 1 ≤ α := by
    simpa using mul_le_mul_of_nonneg_left (min_le_right η 1) hα.le
  have hden : (100 : ℝ) ≤ 100 * d * R ^ 2 := by
    have hprod : (1 : ℝ) ≤ (d : ℝ) * R ^ 2 := one_le_mul_of_one_le_of_one_le hdR hR₂
    linarith only [mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 100)]
  have hqα : q ≤ α / 100 := by
    calc
      q ≤ α / (100 * d * R ^ 2) := div_le_div_of_nonneg_right hmin (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left hα.le (by norm_num) hden
  have hq100 : q ≤ 1 / 100 := hqα.trans (div_le_div_of_nonneg_right hα₁ (by norm_num))
  have hq₁ : q ≤ 1 := hq100.trans (by norm_num)
  have heq : e ≤ q ^ 2 := by
    have hp : q ^ (t - 2) ≤ 1 := pow_le_one₀ hq₀ hq₁
    change e ≤ q ^ t at hN3
    rw [show t = 2 + (t - 2) by omega, pow_add] at hN3
    exact hN3.trans (by simpa using mul_le_mul_of_nonneg_left hp (sq_nonneg q))
  have hroot : Real.sqrt e ≤ q := (Real.sqrt_le_left hq₀).mpr heq
  have hs := hroot.trans hq100
  have hsq := Real.sq_sqrt he
  have h2 : 2 * e ≤ Real.sqrt e / 2 := by
    have h := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg e)
    nlinarith only [h, hsq, Real.sqrt_nonneg e]
  have heα : e / α ≤ Real.sqrt e := by
    apply (div_le_iff₀ hα).mpr
    have hαr : Real.sqrt e ≤ α := (hroot.trans hqα).trans (by linarith)
    have h := mul_le_mul_of_nonneg_left hαr (Real.sqrt_nonneg e)
    nlinarith only [h, hsq]
  have her : e ≤ Real.sqrt e := by
    have h := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg e)
    nlinarith only [h, hsq, Real.sqrt_nonneg e]
  have hrootR : Real.sqrt e * R ^ 2 ≤ α / 100 := by
    calc
      _ ≤ q * R ^ 2 := mul_le_mul_of_nonneg_right hroot (sq_nonneg _)
      _ = α * min η 1 / (100 * (d : ℝ)) := by
        unfold q
        field_simp
      _ ≤ α / (100 * (d : ℝ)) := div_le_div_of_nonneg_right hmin (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left hα.le (by norm_num) (by linarith)
  have hsmall : Real.sqrt e * R ^ 2 / α ≤ 1 / 100 := (div_le_iff₀ hα).mpr (by linarith)
  have hsmall' : Real.sqrt e / α ≤ 1 / 100 :=
    (div_le_iff₀ hα).mpr (by linarith only [hroot.trans hqα])
  have hdRoot : Real.sqrt e * (d : ℝ) ≤ α / 100 := by
    have hQ : q ≤ α / (100 * d * R ^ 2) := div_le_div_of_nonneg_right hmin (by positivity)
    have h := (le_div_iff₀ (by positivity : 0 < 100 * (d : ℝ) * R ^ 2)).mp (hroot.trans hQ)
    have hh := mul_le_mul_of_nonneg_left hR₂ (by positivity : 0 ≤ 100 * (d : ℝ) * Real.sqrt e)
    nlinarith only [h, hh]
  have hde : (d : ℝ) * e ≤ 1 / 10000 := by
    have h := mul_le_mul hdRoot hs (Real.sqrt_nonneg e) (by positivity : 0 ≤ α / 100)
    have heq := congrArg (fun x : ℝ => (d : ℝ) * x) hsq
    nlinarith only [h, heq, hα₁]
  exact ⟨h2, heα, her, by linarith only [her, hs, hsmall], hsmall', hde⟩

private theorem W_diag_lower {W : Matrix (Fin n) (Fin n) ℝ} {e : ℝ}
    (hW₁ : ∀ x : Fin n → ℝ, -e * (x ⬝ᵥ x) ≤ quad W x) (i : Fin n) :
    -e ≤ W i i := by
  simpa [quad, dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, ite_mul] using hW₁ (Pi.single i 1)

theorem degree_lower {W : Matrix (Fin n) (Fin n) ℝ} {m e k : ℝ}
    (hm : 1 ≤ m) (he : 0 ≤ e) (hk : 0 ≤ k) (hkm : k ≤ m)
    (hsmall : 2 * e ≤ Real.sqrt e / 2)
    (hW₁ : ∀ x : Fin n → ℝ, -e * (x ⬝ᵥ x) ≤ quad W x)
    (hW₃ : ∀ i, k * W i i - e ≤ rowSum W i) (i : Fin n) :
    Real.sqrt e / 2 ≤ degree W m e i := by
  have hWd := W_diag_lower hW₁ i
  have hprod := mul_le_mul_of_nonneg_left hWd hk
  have hmProd := mul_le_mul_of_nonneg_right hm he
  have hkProd := mul_le_mul_of_nonneg_right hkm he
  have hrow : -2 * e * m ≤ rowSum W i := by nlinarith only [hprod, hmProd, hkProd, hW₃ i]
  have hdiv := (le_div_iff₀ (zero_lt_one.trans_le hm)).mpr hrow
  unfold degree
  linarith only [hdiv, hsmall]

theorem normalized_isHermitian (W : Matrix (Fin n) (Fin n) ℝ) (hW : W.IsSymm)
    (m e : ℝ) : (normalized W m e).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  unfold normalized inverseDegreeRoot Matrix.IsSymm
  rw [transpose_smul, transpose_mul, transpose_mul, diagonal_transpose, hW.eq, Matrix.mul_assoc]

private theorem degreeRoot_mul_self {W : Matrix (Fin n) (Fin n) ℝ} {m e : ℝ}
    (hD : ∀ i, 0 < degree W m e i) :
    degreeRoot W m e * degreeRoot W m e = diagonal (degree W m e) := by
  unfold degreeRoot
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  exact Real.mul_self_sqrt (hD i).le

private theorem degreeRoot_cancel {W : Matrix (Fin n) (Fin n) ℝ} {m e : ℝ}
    (hD : ∀ i, 0 < degree W m e i) :
    degreeRoot W m e * inverseDegreeRoot W m e = 1 ∧
      inverseDegreeRoot W m e * degreeRoot W m e = 1 := by
  unfold degreeRoot inverseDegreeRoot
  constructor
  · rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hD i)).ne'
  · rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hD i)).ne'

private theorem normalized_complement (W : Matrix (Fin n) (Fin n) ℝ) (m e : ℝ)
    (hD : ∀ i, 0 < degree W m e i) :
    (1 : Matrix (Fin n) (Fin n) ℝ) - normalized W m e =
      inverseDegreeRoot W m e * signedLaplacian W m e * (inverseDegreeRoot W m e)ᵀ := by
  let D := degreeRoot W m e
  let C := inverseDegreeRoot W m e
  have hD₂ : D * D = diagonal (degree W m e) := degreeRoot_mul_self hD
  obtain ⟨hDC, hCD⟩ := degreeRoot_cancel hD
  have hCt : Cᵀ = C := Matrix.diagonal_transpose _
  have hcan : C * diagonal (degree W m e) * C = 1 := by
    rw [← hD₂]
    calc
      _ = (C * D) * (D * C) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hDC, hCD, Matrix.one_mul]
  change 1 - m⁻¹ • (C * W * C) = C * (diagonal (degree W m e) - m⁻¹ • W) * Cᵀ
  rw [hCt, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, hcan]

private theorem scaledData_square (X : Matrix (Fin d) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) {m e : ℝ}
    (hm : 0 < m) (hD : ∀ i, 0 < degree W m e i) :
    scaledData X W m e * (scaledData X W m e)ᵀ =
      m⁻¹ • (X * diagonal (degree W m e) * Xᵀ) := by
  let D := degreeRoot W m e
  have hDt : Dᵀ = D := Matrix.diagonal_transpose _
  have he : (Real.sqrt m)⁻¹ * (Real.sqrt m)⁻¹ = m⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hm.le]
  change ((Real.sqrt m)⁻¹ • (X * D)) * ((Real.sqrt m)⁻¹ • (X * D))ᵀ = _
  rw [transpose_smul, transpose_mul, hDt, Matrix.smul_mul, Matrix.mul_smul, smul_smul, he]
  congr 1
  rw [← degreeRoot_mul_self hD]
  simp only [D, Matrix.mul_assoc]

theorem scaledData_normalized (X : Matrix (Fin d) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) {m e : ℝ}
    (hm : 0 < m) (hD : ∀ i, 0 < degree W m e i) :
    scaledData X W m e * normalized W m e * (scaledData X W m e)ᵀ =
      (m ^ 2)⁻¹ • (X * W * Xᵀ) := by
  let D := degreeRoot W m e
  let C := inverseDegreeRoot W m e
  let s := (Real.sqrt m)⁻¹
  obtain ⟨hDC, hCD⟩ := degreeRoot_cancel hD
  have hDt : Dᵀ = D := Matrix.diagonal_transpose _
  change (s • (X * D)) * (m⁻¹ • (C * W * C)) * (s • (X * D))ᵀ = _
  rw [transpose_smul, transpose_mul, hDt]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hp : (X * D) * (C * W * C) * (D * Xᵀ) = X * W * Xᵀ := by
    calc
      _ = X * (D * C) * W * (C * D) * Xᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hDC, hCD, Matrix.mul_one, Matrix.mul_one]
  have hs : s * (m⁻¹ * s) = (m ^ 2)⁻¹ := by
    unfold s
    rw [show (Real.sqrt m)⁻¹ * (m⁻¹ * (Real.sqrt m)⁻¹) =
        ((Real.sqrt m)⁻¹ * (Real.sqrt m)⁻¹) * m⁻¹ by ring,
      ← mul_inv (Real.sqrt m) (Real.sqrt m), Real.mul_self_sqrt hm.le, ← mul_inv, pow_two]
  rw [hp, hs]

theorem scaledData_complement (X : Matrix (Fin d) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) {m e : ℝ}
    (hm : 0 < m) (hD : ∀ i, 0 < degree W m e i) :
    scaledData X W m e * (1 - normalized W m e) * (scaledData X W m e)ᵀ =
      m⁻¹ • (X * signedLaplacian W m e * Xᵀ) := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, scaledData_square X W hm hD,
    scaledData_normalized X W hm hD]
  unfold signedLaplacian
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_smul]
  rw [← mul_inv, pow_two]

private theorem inverseDegreeRoot_norm {W : Matrix (Fin n) (Fin n) ℝ} {m e : ℝ}
    (he : 0 < e) (hD : ∀ i, Real.sqrt e / 2 ≤ degree W m e i) (x : Fin n → ℝ) :
    (inverseDegreeRoot W m e *ᵥ x) ⬝ᵥ (inverseDegreeRoot W m e *ᵥ x) ≤
      (2 / Real.sqrt e) * (x ⬝ᵥ x) := by
  have her : 0 < Real.sqrt e := Real.sqrt_pos.mpr he
  rw [dot_self_eq_sum, dot_self_eq_sum x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hDpos : 0 < degree W m e i := (div_pos her (by norm_num)).trans_le (hD i)
  have hs : (Real.sqrt (degree W m e i))⁻¹ ^ 2 = (degree W m e i)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hDpos.le]
  simp only [inverseDegreeRoot, Matrix.mulVec_diagonal, mul_pow, hs]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hh := inv_anti₀ (div_pos her (by norm_num)) (hD i)
  convert hh using 1
  field_simp

private theorem normalized_quad_lower {W : Matrix (Fin n) (Fin n) ℝ} {m e : ℝ}
    (hm : 0 < m) (he : 0 < e) (hD : ∀ i, Real.sqrt e / 2 ≤ degree W m e i)
    (hW₁ : ∀ x : Fin n → ℝ, -e * (x ⬝ᵥ x) ≤ quad W x) (x : Fin n → ℝ) :
    -(2 * Real.sqrt e / m) * (x ⬝ᵥ x) ≤ quad (normalized W m e) x := by
  let C := inverseDegreeRoot W m e
  let y := C *ᵥ x
  have hCt : Cᵀ = C := Matrix.diagonal_transpose _
  have hnorm := inverseDegreeRoot_norm he hD x
  have h₂ := mul_le_mul_of_nonpos_left hnorm (neg_nonpos.mpr he.le)
  have h := mul_le_mul_of_nonneg_left (h₂.trans (hW₁ y)) (inv_nonneg.mpr hm.le)
  change m⁻¹ * (-e * (2 / Real.sqrt e * (x ⬝ᵥ x))) ≤ m⁻¹ * quad W y at h
  have hEq : m⁻¹ * (-e * (2 / Real.sqrt e * (x ⬝ᵥ x))) =
      -(2 * Real.sqrt e / m) * (x ⬝ᵥ x) := by
    let r := Real.sqrt e
    have hr : r ^ 2 = e := Real.sq_sqrt he.le
    have hr0 : 0 < r := Real.sqrt_pos.mpr he
    change m⁻¹ * (-e * (2 / r * (x ⬝ᵥ x))) = -(2 * r / m) * (x ⬝ᵥ x)
    rw [← hr]
    field_simp [hm.ne', hr0.ne']
  change _ ≤ quad (m⁻¹ • (C * W * C)) x
  have hCQ : quad (C * W * C) x = quad W y := calc
    _ = quad (C * W * Cᵀ) x := by rw [hCt]
    _ = _ := by rw [quad_congr, hCt]
  rw [quad_smul, hCQ]
  simpa only [hEq] using h

private theorem normalized_trace {W : Matrix (Fin n) (Fin n) ℝ} {m e : ℝ}
    (hm : 0 < m) (hD : ∀ i, 0 < degree W m e i) :
    Matrix.trace (normalized W m e) = ∑ i, W i i / (m * degree W m e i) := by
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, normalized, inverseDegreeRoot, Matrix.smul_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal, smul_eq_mul]
  let r := Real.sqrt (degree W m e i)
  have hr : r ^ 2 = degree W m e i := Real.sq_sqrt (hD i).le
  have hr₀ : 0 < r := Real.sqrt_pos.mpr (hD i)
  change m⁻¹ * (r⁻¹ * W i i * r⁻¹) = _
  rw [← hr]
  field_simp [hm.ne', hr₀.ne']

private theorem normalized_trace_le {W : Matrix (Fin n) (Fin n) ℝ} {m e k : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hD : ∀ i, 0 < degree W m e i)
    (he : e ≤ m * Real.sqrt e) (hW₃ : ∀ i, k * W i i - e ≤ rowSum W i) :
    Matrix.trace (normalized W m e) ≤ (n : ℝ) / k := by
  rw [normalized_trace hm hD]
  have h : (∑ _ : Fin n, 1 / k) = (n : ℝ) / k := by
    simp [div_eq_mul_inv, nsmul_eq_mul]
  rw [← h]
  refine Finset.sum_le_sum fun i _ => ?_
  apply (div_le_div_iff₀ (mul_pos hm (hD i)) hk).mpr
  have hDi : m * degree W m e i = rowSum W i + m * Real.sqrt e := by
    unfold degree
    rw [mul_add, mul_div_cancel₀ _ hm.ne']
  rw [one_mul, hDi]
  linarith only [hW₃ i, he]

private theorem projection_energy_le {X : Matrix (Fin d) (Fin n) ℝ} {R : ℝ}
    (hX : ∀ i, ∑ j, (X j i) ^ 2 ≤ R ^ 2)
    (u : Fin d → ℝ) (hu : u ⬝ᵥ u = 1) :
    (Xᵀ *ᵥ u) ⬝ᵥ (Xᵀ *ᵥ u) ≤ (n : ℝ) * R ^ 2 := by
  have h : (∑ _ : Fin n, R ^ 2) = (n : ℝ) * R ^ 2 := by simp [nsmul_eq_mul]
  rw [dot_self_eq_sum, ← h]
  refine Finset.sum_le_sum fun i _ => ?_
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => X j i) u
  have hu' : (∑ j, (u j) ^ 2) = 1 := (dot_self_eq_sum u).symm.trans hu
  rw [hu', mul_one] at hh
  change (∑ j, X j i * u j) ^ 2 ≤ R ^ 2
  exact hh.trans (hX i)

private theorem quad_extend_unit {A : Matrix (Fin d) (Fin d) ℝ} {a : ℝ}
    (h : ∀ u : Fin d → ℝ, u ⬝ᵥ u = 1 → quad A u ≤ a) (x : Fin d → ℝ) :
    quad A x ≤ a * (x ⬝ᵥ x) := by
  by_cases hzero : x = 0
  · simp [hzero, quad]
  have hx : 0 < x ⬝ᵥ x := by
    have hi : ∃ i, x i ≠ 0 := by by_contra! he; exact hzero (funext he)
    obtain ⟨i, hi⟩ := hi
    rw [dot_self_eq_sum]
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  let r := Real.sqrt (x ⬝ᵥ x)
  let y := r⁻¹ • x
  have hr : 0 < r := Real.sqrt_pos.mpr hx
  have hr₂ : r ^ 2 = x ⬝ᵥ x := Real.sq_sqrt hx.le
  have hy : y ⬝ᵥ y = 1 := by
    unfold y
    rw [smul_dotProduct, dotProduct_smul, ← hr₂]
    simp only [smul_eq_mul]
    field_simp
  have hxy : r • y = x := by unfold y; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hqu : quad A x = r ^ 2 * quad A y := by
    conv_lhs => arg 2; rw [← hxy]
    rw [quad, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
    simp only [quad, smul_eq_mul]
    ring
  rw [hqu, ← hr₂, mul_comm a]
  exact mul_le_mul_of_nonneg_left (h y hy) (sq_nonneg r)

/-- The concrete covariance geometry of the signed Laplacian before taking the
positive part of the normalized matrix. -/
theorem scaledData_complement_quad_le (X : Matrix (Fin d) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : W.IsSymm) {m e R κ : ℝ}
    (hm : 0 < m) (hD : ∀ i, 0 < degree W m e i)
    (hX : ∀ i, ∑ j, (X j i) ^ 2 ≤ R ^ 2)
    (hW₄ : ∀ u : Fin d → ℝ, u ⬝ᵥ u = 1 →
      (1 / (2 * m ^ 2)) * (∑ i, ∑ j, W i j * ((Xᵀ *ᵥ u) i - (Xᵀ *ᵥ u) j) ^ 2) ≤ κ + e)
    (hSmall : e + Real.sqrt e * ((n : ℝ) * R ^ 2) / m ≤ 1 / 50)
    (u : Fin d → ℝ) :
    quad (scaledData X W m e * (1 - normalized W m e) * (scaledData X W m e)ᵀ) u ≤
      (κ + 1 / 50) * (u ⬝ᵥ u) := by
  apply quad_extend_unit _ u
  intro y hy
  rw [scaledData_complement X W hm hD, quad_smul, quad_congr, signedLaplacian_quad W hW]
  let z := Xᵀ *ᵥ y
  let s := ∑ i, ∑ j, W i j * (z i - z j) ^ 2
  have hq : m⁻¹ * ((1 / (2 * m)) * s + Real.sqrt e * (z ⬝ᵥ z)) =
      (1 / (2 * m ^ 2)) * s + Real.sqrt e * (z ⬝ᵥ z) / m := by field_simp
  change m⁻¹ * ((1 / (2 * m)) * s + Real.sqrt e * (z ⬝ᵥ z)) ≤ _
  rw [hq]
  have h₀ : (1 / (2 * m ^ 2)) * s ≤ κ + e := hW₄ y hy
  have h1 := projection_energy_le hX y hy
  change z ⬝ᵥ z ≤ (n : ℝ) * R ^ 2 at h1
  have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg e)) hm.le
  linarith only [h₀, h2, hSmall]

private theorem upper_psd_of_quad {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {b : ℝ}
    (hb : ∀ x : Fin n → ℝ, quad A x ≤ b * (x ⬝ᵥ x)) :
    IsPSD (b • (1 : Matrix (Fin n) (Fin n) ℝ) - A) := by
  refine ⟨?_, ?_⟩
  · unfold Matrix.IsSymm
    rw [transpose_sub, transpose_smul, transpose_one, hA.eq]
  · intro x
    change 0 ≤ quad (b • (1 : Matrix (Fin n) (Fin n) ℝ) - A) x
    rw [quad_sub, quad_smul]
    change 0 ≤ b * (x ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x)) - quad A x
    rw [Matrix.one_mulVec]
    exact sub_nonneg.mpr (hb x)

private theorem psd_add {A B : Matrix (Fin n) (Fin n) ℝ} (hA : IsPSD A) (hB : IsPSD B) :
    IsPSD (A + B) := by
  refine ⟨hA.1.add hB.1, ?_⟩
  intro x
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_nonneg (hA.2 x) (hB.2 x)

private theorem positivePart_le_one {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hb : ∀ i, hA.eigenvalues i ≤ 1) : IsPSD (1 - positivePart hA) := by
  have h₁ : specIdx hA (fun _ => 1) = 1 := by
    rw [specIdx, Matrix.diagonal_one, Matrix.mul_one, eigU_mul_transpose]
  have heq : 1 - positivePart hA = specIdx hA (fun i => 1 - max (hA.eigenvalues i) 0) := by
    rw [← h₁, positivePart, specIdx_sub]
    rfl
  rw [heq]
  exact psd_specIdx hA _ fun i => sub_nonneg.mpr (max_le (hb i) zero_le_one)

private theorem trace_positivePart_le {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {b : ℝ} (hb : 0 ≤ b) (ha : ∀ i, -b ≤ hA.eigenvalues i) :
    Matrix.trace (positivePart hA) ≤ Matrix.trace A + n * b := by
  have hTrace : Matrix.trace A = ∑ i, hA.eigenvalues i := by
    conv_lhs => arg 1; rw [← specIdx_eigenvalues hA]
    exact trace_specIdx' hA _
  rw [positivePart, trace_specIdx', hTrace]
  have h : (∑ i : Fin n, (hA.eigenvalues i + b)) = (∑ i, hA.eigenvalues i) + n * b := by
    simp [Finset.sum_add_distrib, nsmul_eq_mul]
  rw [← h]
  exact Finset.sum_le_sum fun i _ => max_le (le_add_of_nonneg_right hb) (by linarith [ha i])

/-- P0–P3 of Lemma A.62. The fourth approximate moment fact uses an arbitrary
covariance cap `κ`, hence both the additive cap `2` and the strong cap are
covered by the same repair. -/
theorem repair_geometry {t : ℕ} (hd : 0 < d) (ht : 2 ≤ t)
    {α k η R e κ : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) (hη : 0 ≤ η) (hR : 1 ≤ R)
    (he : 0 < e) (hN3 : e ≤ (α * min η 1 / (100 * d * R ^ 2)) ^ t)
    (hmass : 2 ≤ α ^ 2 * (n : ℝ)) (hk : 9 / 10 * α * n ≤ k) (hkmax : k ≤ α * n)
    (X : Matrix (Fin d) (Fin n) ℝ) (hX : ∀ i, ∑ j, (X j i) ^ 2 ≤ R ^ 2)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : W.IsSymm)
    (hW₁ : ∀ x : Fin n → ℝ, -e * (x ⬝ᵥ x) ≤ quad W x)
    (hW₂ : ∀ i j, -e ≤ W i j)
    (hW₃ : ∀ i, k * W i i - e ≤ rowSum W i)
    (hW₄ : ∀ u : Fin d → ℝ, u ⬝ᵥ u = 1 →
      (1 / (2 * (α * n) ^ 2)) * (∑ i, ∑ j, W i j * ((Xᵀ *ᵥ u) i - (Xᵀ *ᵥ u) j) ^ 2) ≤ κ + e) :
    let m := α * (n : ℝ)
    let A := scaledData X W m e
    let Tplus := positivePart (normalized_isHermitian W hW m e)
    (∀ i, 0 < degree W m e i) ∧
      IsPSD (A * Tplus * Aᵀ - (m ^ 2)⁻¹ • (X * W * Xᵀ)) ∧
      IsPSD Tplus ∧ IsPSD (1 - Tplus) ∧
      Matrix.trace Tplus ≤ (n : ℝ) / k + 2 * Real.sqrt e / α ∧
      IsPSD ((κ + 1 / 50) • (1 : Matrix (Fin d) (Fin d) ℝ) - A * (1 - Tplus) * Aᵀ) := by
  dsimp only
  let m := α * (n : ℝ)
  let A := scaledData X W m e
  let T := normalized W m e
  let hT := normalized_isHermitian W hW m e
  let Tplus := positivePart hT
  have hα₂ : α ^ 2 ≤ α := by nlinarith only [mul_le_mul_of_nonneg_right hα₁ hα.le]
  have hm₁ : 1 ≤ m := by
    have hh := mul_le_mul_of_nonneg_right hα₂ (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    unfold m
    linarith only [hmass, hh]
  have hm : 0 < m := zero_lt_one.trans_le hm₁
  have hn : (n : ℝ) ≠ 0 := by
    intro heq
    unfold m at hm
    rw [heq, mul_zero] at hm
    exact (lt_irrefl _ hm).elim
  have hk₀ : 0 < k := by
    change 9 / 10 * α * (n : ℝ) ≤ k at hk
    unfold m at hm
    linarith only [hk, hm]
  obtain ⟨he₁, he₂, he₃, he₄, _, _⟩ := n3_consequences hd ht hα hα₁ hη hR he.le hN3
  have hDlo : ∀ i, Real.sqrt e / 2 ≤ degree W m e i :=
    degree_lower hm₁ he.le hk₀.le hkmax he₁ hW₁ hW₃
  have hD : ∀ i, 0 < degree W m e i :=
    fun i => (div_pos (Real.sqrt_pos.mpr he) (by norm_num)).trans_le (hDlo i)
  have hnorm_small : e * (n : ℝ) / m ≤ Real.sqrt e := by
    have heq : e * (n : ℝ) / m = e / α := by unfold m; field_simp [hn, hα.ne']
    rwa [heq]
  have hL := signedLaplacian_psd W hW hm he.le hW₂ hnorm_small
  have hUnit : IsPSD (1 - T) := by
    change IsPSD (1 - normalized W m e)
    rw [normalized_complement W m e hD]
    exact psd_congr _ hL
  have hT_upper (x : Fin n → ℝ) : quad T x ≤ 1 * (x ⬝ᵥ x) := by
    have h := hUnit.2 x
    change 0 ≤ quad (1 - T) x at h
    rw [quad_sub] at h
    change 0 ≤ (x ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x)) - quad T x at h
    rw [Matrix.one_mulVec] at h
    simpa only [one_mul] using sub_nonneg.mp h
  have hT_lower (x : Fin n → ℝ) : -(2 * Real.sqrt e / m) * (x ⬝ᵥ x) ≤ quad T x :=
    normalized_quad_lower hm he hDlo hW₁ x
  have hEig := eig_weighted_bounds hT hT_lower hT_upper
  have hDom : IsPSD (Tplus - T) := positivePart_dominates hT
  have hP₀ : IsPSD (A * Tplus * Aᵀ - (m ^ 2)⁻¹ • (X * W * Xᵀ)) := by
    have h := psd_congr A hDom
    rw [Matrix.mul_sub, Matrix.sub_mul] at h
    change IsPSD (A * Tplus * Aᵀ -
      scaledData X W m e * normalized W m e * (scaledData X W m e)ᵀ) at h
    rw [scaledData_normalized X W hm hD] at h
    exact h
  have hP₂ : Matrix.trace Tplus ≤ (n : ℝ) / k + 2 * Real.sqrt e / α := by
    have hEm : e ≤ m * Real.sqrt e := calc
      e ≤ Real.sqrt e := he₃
      _ ≤ _ := by simpa only [one_mul] using (mul_le_mul_of_nonneg_right hm₁ (Real.sqrt_nonneg e))
    have hRaw := normalized_trace_le hm hk₀ hD hEm hW₃
    have hPlus := trace_positivePart_le hT (by positivity : 0 ≤ 2 * Real.sqrt e / m)
      (fun i => (hEig i).1)
    have hclean : (n : ℝ) * (2 * Real.sqrt e / m) = 2 * Real.sqrt e / α := by
      unfold m
      field_simp [hn, hα.ne']
    rw [hclean] at hPlus
    exact hPlus.trans (add_le_add hRaw le_rfl)
  have hsmall : e + Real.sqrt e * ((n : ℝ) * R ^ 2) / m ≤ 1 / 50 := by
    have heq : Real.sqrt e * ((n : ℝ) * R ^ 2) / m = Real.sqrt e * R ^ 2 / α := by
      unfold m
      field_simp [hn, hα.ne']
    rwa [heq]
  have hTraw : (A * (1 - T) * Aᵀ).IsSymm := by
    have hh : (1 - T).IsSymm := by
      unfold Matrix.IsSymm
      rw [transpose_sub, transpose_one, hT.isSymm.eq]
    unfold Matrix.IsSymm
    rw [transpose_mul, transpose_mul, transpose_transpose, hh.eq, Matrix.mul_assoc]
  have hP₃raw := upper_psd_of_quad hTraw
    (scaledData_complement_quad_le X W hW hm hD hX hW₄ hsmall)
  have hP₃cut := psd_congr A hDom
  have hP₃ : IsPSD ((κ + 1 / 50) • (1 : Matrix (Fin d) (Fin d) ℝ) - A * (1 - Tplus) * Aᵀ) := by
    have heq : (κ + 1 / 50) • (1 : Matrix (Fin d) (Fin d) ℝ) - A * (1 - Tplus) * Aᵀ =
        ((κ + 1 / 50) • (1 : Matrix (Fin d) (Fin d) ℝ) - A * (1 - T) * Aᵀ) +
          (A * (Tplus - T) * Aᵀ) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      abel
    rw [heq]
    exact psd_add hP₃raw hP₃cut
  exact ⟨hD, hP₀, positivePart_psd hT, positivePart_le_one hT (fun i => (hEig i).2), hP₂, hP₃⟩

end ListDecoding.PSDRepair
