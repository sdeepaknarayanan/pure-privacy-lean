module

public import ListDecoding.MainInlierPoint
public import ListDecoding.FiniteParameterBounds

/-! The chosen main score radius covers point moments and both Gram factors. -/

@[expose] public section

namespace ListDecoding

open MvPolynomial SoS SoS.Solver Matrix Finset RawCertificate
open scoped BigOperators

noncomputable section

/-- Factor the exact covariance gap and bound both the latent deviations
and the trace of that factor. -/
theorem mainCovarianceFactor {n d : ℕ} (Y : Data n d) (μ : Vec d) {m κ : ℝ}
    (hm : 0 < m)
    (h : ∀ v : Fin d → ℝ, m⁻¹ * ∑ i : Fin n, (∑ j, (Y i j - μ j) * v j) ^ 2 ≤
      κ * ∑ j, v j ^ 2) :
    ∃ U : Matrix (Fin d) (Fin d) ℝ,
      (∀ i j : Fin d, (U * Uᵀ) i j =
        (if i = j then κ else 0) - m⁻¹ * ∑ k : Fin n, (Y k i - μ i) * (Y k j - μ j)) ∧
      (∑ i, ∑ j, U i j ^ 2) ≤ κ * (d : ℝ) ∧
      (∑ i : Fin n, ‖Y i - μ‖ ^ 2) ≤ m * κ * (d : ℝ) := by
  let V : Matrix (Fin n) (Fin d) ℝ := fun i j => Y i j - μ j
  let G := κ • (1 : Matrix (Fin d) (Fin d) ℝ) - m⁻¹ • (Vᵀ * V)
  have hGs : G.IsSymm := by
    change Gᵀ = G
    simp [G, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul]
  have hGpsd : G.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hGs)
    intro v
    rw [star_trivial]
    change 0 ≤ v ⬝ᵥ (G *ᵥ v)
    unfold G
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    apply sub_nonneg.mpr
    simpa only [dotProduct, smul_eq_mul, Matrix.mulVec, V, pow_two] using h v
  obtain ⟨U, hU⟩ := exists_psd_factor hGpsd
  have hEntry (i j : Fin d) : (U * Uᵀ) i j =
        (if i = j then κ else 0) - m⁻¹ * ∑ k : Fin n, (Y k i - μ i) * (Y k j - μ j) := by
    rw [hU]
    simp only [G, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
    by_cases hij : i = j <;> simp [V, hij, Matrix.one_apply]
  have hDiag (j : Fin d) : G j j = κ - m⁻¹ * ∑ k : Fin n, (Y k j - μ j) ^ 2 := by
    rw [← hU, hEntry]
    simp only [ite_true, pow_two]
  have hDiagLe (j : Fin d) : G j j ≤ κ := by rw [hDiag]; exact sub_le_self _ (by positivity)
  have hTrace : Matrix.trace G ≤ κ * (d : ℝ) := by
    calc
      _ ≤ ∑ _ : Fin d, κ := Finset.sum_le_sum fun j _ => hDiagLe j
      _ = _ := by simp [mul_comm]
  have hCol (j : Fin d) : (∑ k : Fin n, (Y k j - μ j) ^ 2) ≤ m * κ := by
    have hh := hGpsd.diag_nonneg (i := j)
    rw [hDiag, sub_nonneg, ← div_eq_inv_mul] at hh
    exact (div_le_iff₀ hm).mp hh |>.trans_eq (mul_comm _ _)
  refine ⟨U, hEntry, (factor_sq_length U G hU).le.trans hTrace, ?_⟩
  simp only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : Fin d, m * κ := Finset.sum_le_sum fun j _ => hCol j
    _ = _ := by simp [mul_comm]

/-- The raw coordinate budget follows from the two factor traces and
from the centered latent variance. -/
theorem mainInlierPoint_coordinateBudget (a : Layout) (I : Finset (Fin a.records))
    (Y : Data a.records a.dimension) (μ : Vec a.dimension)
    (Q : Matrix (Fin a.directionBasis.length) (Fin a.directionBasis.length) ℝ)
    (U : Matrix (Fin a.dimension) (Fin a.dimension) ℝ) {R κ : ℝ}
    (hn : 0 < a.records) (hd : 0 < a.dimension) (hR : 1 ≤ R) (hκ : 2 ≤ κ)
    (hμ : ‖μ‖ ≤ R) (hQ : ∑ i, ∑ j, Q i j ^ 2 ≤ 1)
    (hU : ∑ i, ∑ j, U i j ^ 2 ≤ κ * (a.dimension : ℝ))
    (hDev : (∑ i : Fin a.records, ‖Y i - μ‖ ^ 2) ≤ (I.card : ℝ) * κ * (a.dimension : ℝ)) :
    (∑ j, mainInlierPoint a I Y μ Q U j ^ 2) ≤ 8 * κ * (a.dimension : ℝ) * a.records * R ^ 2 := by
  let n : ℝ := a.records
  let d : ℝ := a.dimension
  let b := κ * d * n * R ^ 2
  have hn₁ : 1 ≤ n := by unfold n; exact_mod_cast hn
  have hd₁ : 1 ≤ d := by unfold d; exact_mod_cast hd
  have hκ₁ : 1 ≤ κ := by linarith
  have hR₂ : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hc : (I.card : ℝ) ≤ n := by
    change (I.card : ℝ) ≤ (a.records : ℝ)
    exact_mod_cast (show I.card ≤ a.records by simpa using Finset.card_le_univ I)
  have hμ₂ : ‖μ‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hμ _
  have hAccount (i : Fin a.records) : ‖Y i‖ ^ 2 ≤ 2 * ‖Y i - μ‖ ^ 2 + 2 * ‖μ‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by nlinarith only [sq_nonneg (Y i j - 2 * μ j)]
  have hY : (∑ i : Fin a.records, ‖Y i‖ ^ 2) ≤ 2 * ((I.card : ℝ) * κ * d) + 2 * n * R ^ 2 := by
    calc
      _ ≤ ∑ i : Fin a.records, (2 * ‖Y i - μ‖ ^ 2 + 2 * ‖μ‖ ^ 2) := Finset.sum_le_sum fun i _ => hAccount i
      _ = 2 * (∑ i : Fin a.records, ‖Y i - μ‖ ^ 2) + 2 * n * ‖μ‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        unfold n
        ring
      _ ≤ _ := by gcongr
  have hbN : n ≤ b := by
    unfold b
    calc _ = 1 * 1 * n * 1 := by ring
         _ ≤ _ := by gcongr
  have hbCov : κ * d ≤ b := by
    unfold b
    calc _ = κ * d * 1 * 1 := by ring
         _ ≤ _ := by gcongr
  have hbR : R ^ 2 ≤ b := by
    unfold b
    calc _ = 1 * 1 * 1 * R ^ 2 := by ring
         _ ≤ _ := by gcongr
  have hbY₁ : (I.card : ℝ) * κ * d ≤ b := by
    unfold b
    calc _ = κ * d * (I.card : ℝ) * 1 := by ring
         _ ≤ _ := by gcongr
  have hbY₂ : n * R ^ 2 ≤ b := by
    unfold b
    calc _ = 1 * 1 * n * R ^ 2 := by ring
         _ ≤ _ := by gcongr
  rw [mainInlierPoint_normSq]
  change _ ≤ 8 * κ * d * n * R ^ 2
  have he : 8 * κ * d * n * R ^ 2 = 8 * b := by unfold b; ring
  rw [he]
  change (∑ i, ∑ j, U i j ^ 2) ≤ κ * d at hU
  linarith only [hc, hμ₂, hU, hY, hQ, hbN, hbCov, hbR, hbY₁, hbY₂, hn₁]

/-- The public dimension bound includes the constant moment as well. -/
theorem pointMomentVector_normSq_add_one_of_ball {n D : ℕ} (z : Fin n → ℝ) {B : ℝ}
    (hB : 1 ≤ B) (hz : (∑ j, z j ^ 2) ≤ B) :
    1 + (∑ r, pointMomentVector n D z r ^ 2) ≤ (((n + 1 : ℕ) : ℝ) * B) ^ D := by
  let R := Real.sqrt B
  have hR : 1 ≤ R := Real.one_le_sqrt.mpr hB
  have hZ (i : Fin n) : |z i| ≤ R := by
    have h := (Finset.single_le_sum (f := fun j : Fin n => z j ^ 2)
      (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)).trans hz
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg B)).mp
    rw [sq_abs, Real.sq_sqrt (by linarith only [hB])]
    exact h
  have hM := pointMomentVector_normSq_le (D := D) z hR hZ
  have hPow : R ^ (2 * D) = B ^ D := by
    unfold R
    rw [pow_mul, Real.sq_sqrt (by linarith only [hB])]
  rw [hPow] at hM
  have hDim : 1 + momentDimension n D ≤ (n + 1) ^ D := by
    have hf : (momentExponents n D).length < (Mono.all n D).length := by
      unfold momentExponents
      apply List.length_filter_lt_length_iff_exists.mpr
      exact ⟨List.replicate n 0, Mono.mem_all.mpr (by simp), by simp⟩
    exact (show 1 + momentDimension n D ≤ (Mono.all n D).length by unfold momentDimension; omega).trans
      (Mono.length_all_le n D)
  have hDimR : 1 + (momentDimension n D : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ D := by exact_mod_cast hDim
  rw [mul_pow]
  calc
    _ ≤ 1 + (momentDimension n D : ℝ) * B ^ D := add_le_add_right hM _
    _ ≤ (1 + (momentDimension n D : ℝ)) * B ^ D := by
      rw [add_mul, one_mul]
      exact add_le_add_left (one_le_pow₀ hB) _
    _ ≤ _ := mul_le_mul_of_nonneg_right hDimR (by positivity)

end

end ListDecoding
