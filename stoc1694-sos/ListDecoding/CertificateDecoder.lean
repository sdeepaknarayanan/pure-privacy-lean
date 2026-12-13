module

public import ListDecoding.CertificateUtility

/-! Composition of PSD repair, the repaired spectrum, and numerical decoding. -/

@[expose] public section

open Matrix MaxCut ListDecoding.PSDRepair ListDecoding.RepairedSpectral
open ListDecoding.Recovery ListDecoding.StableRecovery ListDecoding.NumericalDecode
open ListDecoding.CertificateUtility
open scoped BigOperators

namespace ListDecoding.CertificateDecoder

variable {n d p : ℕ}

/-- The finite A.48 output is a projector of the requested rank whenever
the recovery phase returns a matrix. -/
theorem decode_geometry_of_nonzero
    (solve : SoS.Solver.Input → SoS.Solver.Output) (Z : Fin p → Matrix (Fin d) (Fin d) ℚ)
    (θ : Fin p → ℚ) {η : ℚ} (hη : 0 < η) (hd : 0 < d) (B : ℚ) (r : ℕ)
    (hne : approximateDecodeWith solve Z θ η B r ≠ 0) :
    let P := approximateDecodeWith solve Z θ η B r
    let Pℝ := P.map (Rat.castHom ℝ)
    P.rank = min r d ∧ Pℝ.IsSymm ∧ Pℝ * Pℝ = Pℝ := by
  dsimp only [approximateDecodeWith] at hne ⊢
  cases hOut : runRecoveryWith solve Z θ (3 * η / 2) B (η / 16) with
  | none => exact (hne (by rw [hOut]; rfl)).elim
  | some out =>
    dsimp only [Option.elim]
    have hη' : 0 < η / 16 := by positivity
    have hSym := spectralProjector_isSymm (readRecovery d out) (η / 16) r
    have hId := spectralProjector_idempotent hd (readRecovery d out) (readRecovery_isSymm d out) hη' r
    refine ⟨spectralProjector_rank hd (readRecovery d out) (readRecovery_isSymm d out) hη' r, ?_, ?_⟩
    · rw [Matrix.IsSymm, ← Matrix.transpose_map, hSym.eq]
    · simpa only [Matrix.map_mul] using congrArg (fun M => M.map (Rat.castHom ℝ)) hId

/-- The numerical A.64 projection bound from the evaluated certificate
inequalities. This applies the concrete recovery program and spectral
iterations in A.48 after deriving their eigenvalue and tail inputs. -/
theorem certificateDecode_of_evaluated
    {t s r : ℕ} (hd : 0 < d) (ht : 2 ≤ t)
    {α e Rbar j Q μ κ k overlap : ℝ} {η R : ℚ}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hη : 0 < η) (hR : 1 ≤ R) (hRbar : 1 ≤ Rbar)
    (he : 0 < e) (hN3 : e ≤ (α * min (η : ℝ) 1 / (100 * d * Rbar ^ 2)) ^ t)
    (hj : 0 ≤ j) (hμ : 2 ≤ μ) (hκ : 0 ≤ κ) (hκμ : κ ≤ μ) (hQ : 9 ≤ Q)
    (hEta : 6 * (η : ℝ) ≤ α * errorScale α t j)
    (hMuScale : μ ≤ (101 / 100 : ℝ) * (t : ℝ) * α ^ (-(2 * (j - 1)) / (t : ℝ)))
    (hMass : 2 ≤ α ^ 2 * (n : ℝ)) (hk : (9 / 10) * (α * (n : ℝ)) ≤ k) (hkmax : k ≤ α * n)
    (hOverlap : α / 2 < overlap)
    (hr : (Q + 3) * α ^ (-2 + 2 / (t : ℝ)) ≤ (r : ℝ))
    (hs : (2 * Q) ^ 2 * α ^ (-4 + 4 / (t : ℝ)) ≤ (s : ℝ))
    (X : Matrix (Fin d) (Fin n) ℝ) (hX : ∀ i, ∑ l, (X l i) ^ 2 ≤ Rbar ^ 2)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : W.IsSymm)
    (hW₁ : ∀ x : Fin n → ℝ, -e * (x ⬝ᵥ x) ≤ quad W x)
    (hW₂ : ∀ i l, -e ≤ W i l)
    (hW₃ : ∀ i, k * W i i - e ≤ rowSum W i)
    (hW₄ : ∀ u : Fin d → ℝ, u ⬝ᵥ u = 1 →
      (1 / (2 * (α * n) ^ 2)) * (∑ i, ∑ l, W i l * ((Xᵀ *ᵥ u) i - (Xᵀ *ᵥ u) l) ^ 2) ≤ κ + e)
    (M Xi : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsHermitian)
    (hMpos : IsPSD (M + e • (1 : Matrix (Fin d) (Fin d) ℝ))) (hXi : IsPSD Xi)
    (hTrace : Matrix.trace M ≤ (R : ℝ) ^ 2 + e)
    (hXiTrace : Matrix.trace Xi ≤ μ + 2 * (d : ℝ) * e)
    (hRaw : IsPSD ((2 : ℝ) • Xi + (2 : ℝ) • (((α * n) ^ 2)⁻¹ • (X * W * Xᵀ)) +
      (2 * e) • (1 : Matrix (Fin d) (Fin d) ℝ) -
      ((k / (α * (n : ℝ))) ^ 2) • (M + e • (1 : Matrix (Fin d) (Fin d) ℝ))))
    (solve : SoS.Solver.Input → SoS.Solver.Output) (Z : Fin p → Matrix (Fin d) (Fin d) ℚ) (θ : Fin p → ℚ)
    (hRip : RIP (realSketch Z) (4 * s) (1 / 10))
    (hMsk : ‖sketch (realSketch Z) M - realTarget θ‖ ≤ 5 * (η : ℝ) / 4)
    (hSol : CorrectRecovery Z θ (3 * η / 2) (4 * R ^ 2) (η / 16)
      (runRecoveryWith solve Z θ (3 * η / 2) (4 * R ^ 2) (η / 16)))
    (y : Fin d → ℝ) (bias moment : (Fin d → ℝ) → ℝ)
    (hBV : ∀ v, v ⬝ᵥ v = 1 → overlap * (y ⬝ᵥ v) ^ 2 ≤ 2 * overlap * bias v + 2 * quad M v + e)
    (hMoment : ∀ v, v ⬝ᵥ v = 1 → moment v ≤ normalizedMomentCap α t j + 2 * e / α)
    (hHolder : ∀ v, v ⬝ᵥ v = 1 →
      let l := holderParameter t (η : ℝ) (moment v)
      bias v ≤ (2 / (t : ℝ)) * l ^ (1 - (t : ℝ) / 2) * moment v + (1 - 2 / (t : ℝ)) * l + e) :
    let P := approximateDecodeWith solve Z θ η (4 * R ^ 2) r
    let Pℝ := P.map (Rat.castHom ℝ)
    P.rank = min r d ∧ Pℝ.IsSymm ∧ Pℝ * Pℝ = Pℝ ∧
      Real.sqrt (((1 - Pℝ) *ᵥ y) ⬝ᵥ ((1 - Pℝ) *ᵥ y)) ≤ 8 * Real.sqrt t * α ^ (-j / (t : ℝ)) := by
  intro P Pℝ
  let m := α * (n : ℝ)
  let A := scaledData X W m e
  let T := positivePart (normalized_isHermitian W hW m e)
  have hηR : (0 : ℝ) < η := by exact_mod_cast hη
  have hRR : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hm : 0 < m := by
    have hN : (0 : ℝ) < n := by
      by_contra! hz
      have hz' : (n : ℝ) = 0 := le_antisymm hz (Nat.cast_nonneg _)
      rw [hz', mul_zero] at hMass
      norm_num at hMass
    exact mul_pos hα hN
  obtain ⟨_, hP₀, hT, hTU, hTTrace, hCov⟩ := repair_geometry hd ht hα hα₁ hηR.le
    hRbar he hN3 hMass (by simpa only [mul_assoc] using hk) hkmax X hX W hW hW₁ hW₂ hW₃ hW₄
  let I_d : Matrix (Fin d) (Fin d) ℝ := 1
  let base := (2 : ℝ) • Xi + (2 * e) • I_d
  let Mshift := ((k / m) ^ 2) • (M + e • I_d)
  have hRaw' : IsPSD (base + (2 : ℝ) • ((m ^ 2)⁻¹ • (X * W * Xᵀ)) - Mshift) := by
    convert hRaw using 1
    unfold base m Mshift I_d
    abel
  have hDom' := replace_dominated_term hRaw' hP₀
  have hDom : IsPSD ((2 : ℝ) • Xi + (2 : ℝ) • (A * T * Aᵀ) + (2 * e) • I_d - Mshift) := by
    convert hDom' using 1
    unfold base
    abel
  obtain ⟨_, _, _, _, hSqrt, hdE⟩ := n3_consequences hd ht hα hα₁ hηR.le hRbar he.le hN3
  obtain ⟨hEigen, hTail⟩ := approxVariance_spectrum A hT hTU hM hα hα₁ ht hm hk he.le hSqrt hdE
    (by linarith only [hκ] : 0 ≤ κ + 1 / 50) (by linarith only [hκμ] : κ + 1 / 50 ≤ μ + 1 / 50)
    hμ hQ hTTrace hCov hMpos hXi hXiTrace hDom
  obtain ⟨hSR, hSRoot⟩ := recoveryRank_lower ht hα hα₁
    (by linarith only [hQ] : 0 ≤ 2 * Q)
    (by nlinarith only [hQ, sq_nonneg (Q - 9)] : 3 ≤ (2 * Q) ^ 2) hs
  have hsRpos : (0 : ℝ) < s := (div_pos (by norm_num : (0 : ℝ) < 3) hα).trans_le hSR
  have hspos : 1 ≤ s := Nat.succ_le_of_lt (by exact_mod_cast hsRpos)
  have hrpos : 0 < r := by
    have hp : 0 < (Q + 3) * α ^ (-2 + 2 / (t : ℝ)) :=
      mul_pos (by linarith only [hQ]) (Real.rpow_pos_of_pos hα _)
    exact_mod_cast hp.trans_le hr
  let I := leadingIndices d s
  have hI : I.card ≤ s := by rw [leadingIndices_card]; exact min_le_left _ _
  have hNuc : nuclear hM ≤ ((4 * R ^ 2 : ℚ) : ℝ) := by
    have h := nuclear_le_radius hd hM he.le hRR hdE hMpos hTrace
    push_cast
    nlinarith only [h, sq_nonneg (R : ℝ)]
  obtain ⟨hne, hDecode⟩ := approximateDecode_correct solve Z θ hη (4 * R ^ 2)
    hspos hrpos hd hRip hM I hI hNuc hMsk hSol
  obtain ⟨hRank, hPS, hPP⟩ := decode_geometry_of_nonzero solve Z θ hη hd (4 * R ^ 2) r hne
  refine ⟨hRank, hPS, hPP, ?_⟩
  exact certificateProjectionBound hd ht hspos hα hα₁ hηR he.le hRbar hj (by linarith only [hμ])
    hEta hN3 hOverlap hSRoot hMuScale Pℝ hPS hPP y M hM hMpos I (hTail s hSR)
    (fun hi => hEigen r hi hr) hDecode bias moment
    (fun v hv _ => hBV v hv) (fun v hv _ => hMoment v hv) (fun v hv _ => hHolder v hv)

end ListDecoding.CertificateDecoder
