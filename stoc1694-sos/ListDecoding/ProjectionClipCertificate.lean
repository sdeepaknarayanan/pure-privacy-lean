module

public import ListDecoding.FarPoints
public import ListDecoding.ProjectedMoments
public import ListDecoding.ModelScale

/-! The actual projection and clipping preserve the inlier certificate used by E2. -/

@[expose] public section

open Finset Matrix MvPolynomial
open scoped BigOperators

namespace ListDecoding

theorem frameOrthonormal_cast {d q : ℕ} (U : Matrix (Fin d) (Fin q) ℚ) (hU : Uᵀ * U = 1) :
    (U.map (Rat.castHom ℝ))ᵀ * U.map (Rat.castHom ℝ) = 1 := by
  have h := congrArg (fun U : Matrix (Fin q) (Fin q) ℚ => U.map (Rat.castHom ℝ)) hU
  simpa only [Matrix.map_mul, Matrix.transpose_map, Matrix.map_one _ (map_zero _) (map_one _)] using h

private theorem restrict_moment_from_univ {n d k : ℕ} {X : Data n d} {μ : Vec d} {b : ℝ}
    (I : Finset (Fin n)) (hI : I.Nonempty) (hAll : MomentBound X univ μ (2 * k) b) :
    MomentBound X I μ (2 * k) ((n : ℝ) / I.card * b) := by
  classical
  obtain ⟨_, _, hCert⟩ := hAll
  have hn : (n : ℝ) ≠ 0 := by
    have hi := hI.card_pos
    have hle : I.card ≤ n := by simpa only [Fintype.card_fin] using card_le_univ I
    exact_mod_cast (show n ≠ 0 by omega)
  have hIc : (0 : ℝ) < I.card := by exact_mod_cast hI.card_pos
  let dir := fun i : Fin n => direction (X i - μ) ^ (2 * k)
  let J := (univ : Finset (Fin n)) \ I
  have hnI : 0 ≤ (n : ℝ) / I.card := by positivity
  have h1 := SoS.isSumSq_C_mul hnI hCert.isSumSq_of_empty
  have h2 : IsSumSq (C ((I.card : ℝ)⁻¹) * ∑ i ∈ J, dir i) := by
    apply SoS.isSumSq_C_mul (inv_nonneg.mpr hIc.le)
    apply IsSumSq.sum
    intro i _
    dsimp [dir]
    rw [show 2 * k = k * 2 by omega, pow_mul]
    exact IsSumSq.sq _
  apply momentBound_of_isSumSq
  have hs : (∑ i ∈ J, dir i) + (∑ i ∈ I, dir i) = ∑ i, dir i :=
    Finset.sum_sdiff (subset_univ I)
  have hscale : (n : ℝ) / I.card * (n : ℝ)⁻¹ = (I.card : ℝ)⁻¹ := by field_simp
  convert h1.add h2 using 1
  simp only [empiricalMoment, card_univ, Fintype.card_fin, mul_sub, ← mul_assoc, ← C_mul, hscale]
  change _ - C ((I.card : ℝ)⁻¹) * (∑ i ∈ I, dir i) =
    _ - C ((I.card : ℝ)⁻¹) * (∑ i, dir i) + C ((I.card : ℝ)⁻¹) * (∑ i ∈ J, dir i)
  rw [← hs]
  ring

/-- Projected clean records survive clipping, and the strong model loses exactly
the inverse inlier fraction when its latent certificate is restricted. -/
theorem projectedClip_inlierCertificate {n d q : ℕ} (p : Parameters) (hp : p.Valid n d 1)
    (U : Matrix (Fin d) (Fin q) ℚ) (hU : Uᵀ * U = 1) (X : QData n d) (μ : Vec d)
    (hμ : ‖μ‖ ≤ (p.R : ℝ))
    (hMoment : InputMoments p.model (inlierCount p.α n) p.t (fun i => ofRat (X i)) μ) :
    let u : QData n q := fun i => clipPoint (finiteFarBound p n) (Uᵀ *ᵥ X i)
    let θ := frameMul (U.map (Rat.castHom ℝ))ᵀ μ
    ∃ I : Finset (Fin n), I.card = inlierCount p.α n ∧
      MomentBound (fun i => ofRat (u i)) I θ p.t ((modelMomentScale p) ^ p.t) := by
  intro u θ
  let A := U.map (Rat.castHom ℝ)
  let Xr := fun i => ofRat (X i)
  have hA : Aᵀ * A = 1 := frameOrthonormal_cast U hU
  have hPr (i : Fin n) : ofRat (Uᵀ *ᵥ X i) = frameMul Aᵀ (Xr i) := by
    have h := ofRat_liftRationalCenter Uᵀ (X i)
    simpa only [liftRationalCenter, Matrix.transpose_map, Xr, A, Rat.coe_castHom] using h
  have hclip (i : Fin n) (hi : ‖Xr i‖ ≤ (finiteFarBound p n : ℝ)) :
      ofRat (u i) = frameMul Aᵀ (Xr i) := by
    change ofRat (clipPoint (finiteFarBound p n) (Uᵀ *ᵥ X i)) = _
    rw [clipPoint_eq_of_norm_le]
    · exact hPr i
    · rw [hPr]
      exact (frameMul_transpose_norm_le A hA (Xr i)).trans hi
  obtain ⟨hn, _, ht, heven, hα, _, _, _, _, _, _, hcount⟩ := hp
  have htp : 0 < p.t := by omega
  have hpow := modelMomentScale_pow p htp heven hα
  cases hModel : p.model <;> simp only [InputMoments, hModel] at hMoment
  · obtain ⟨I, hI, hCert⟩ := hMoment
    have hcert := hCert p.t (by simp)
    have hproj := hcert.frameProject A hA
    have hEq : empiricalMoment (fun i => ofRat (u i)) I θ p.t =
        empiricalMoment (fun i => frameMul Aᵀ (Xr i)) I θ p.t := by
      apply empiricalMoment_eq_of_agreement
      intro i hi
      exact hclip i (record_norm_le_finiteFarBound p hn ht heven hi hμ hcert)
    refine ⟨I, hI, ?_⟩
    have hM : (modelMomentScale p) ^ p.t = (p.t : ℝ) ^ (p.t / 2) := by
      rw [hpow]
      simp [finiteModelMomentPower, hModel]
    unfold MomentBound at hproj ⊢
    rw [hEq, hM]
    exact hproj
  · obtain ⟨Y, ⟨J, hJ, hSame⟩, hCert⟩ := hMoment
    obtain ⟨I, hIJ, hI⟩ := exists_subset_card_eq hJ
    refine ⟨I, hI, ?_⟩
    have hαR : (0 : ℝ) < p.α := by exact_mod_cast hα
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hcard : (I.card : ℝ) = (p.α : ℝ) * n := by rw [hI, hcount]
    have hIpos : (0 : ℝ) < I.card := by rw [hcard]; positivity
    have hInonempty : I.Nonempty := card_pos.mp (by exact_mod_cast hIpos)
    have hCertT := hCert p.t (by simp)
    obtain ⟨k, hk⟩ := heven
    have htEq : p.t = 2 * k := by omega
    have hT : MomentBound Y univ μ (2 * k) ((p.t : ℝ) ^ (p.t / 2)) := by
      rw [← htEq]
      exact hCertT
    have hRest := restrict_moment_from_univ I hInonempty hT
    rw [← htEq] at hRest
    have hProj := hRest.frameProject A hA
    have hEq : empiricalMoment (fun i => ofRat (u i)) I θ p.t =
        empiricalMoment (fun i => frameMul Aᵀ (Y i)) I θ p.t := by
      apply empiricalMoment_eq_of_agreement
      intro i hi
      have he : Xr i = Y i := hSame i (hIJ hi)
      have hNorm := record_norm_le_finiteFarBound p hn ht ⟨k, hk⟩ (mem_univ i) hμ hCertT
      exact (hclip i (he.symm ▸ hNorm)).trans (congrArg (frameMul Aᵀ) he)
    have hCoeff : (modelMomentScale p) ^ p.t = (n : ℝ) / I.card * (p.t : ℝ) ^ (p.t / 2) := by
      rw [hpow, hcard]
      simp [finiteModelMomentPower, hModel]
      field_simp
    unfold MomentBound at hProj ⊢
    rw [hEq, hCoeff]
    exact hProj

end ListDecoding
