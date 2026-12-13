module

public import ListDecoding.CertificateRawDecoder
public import ListDecoding.CertificateVarianceRows
public import ListDecoding.CertificateBiasMomentBudget

/-! The A.64 utility estimate from the actual main score certificate rows. -/

@[expose] public section

open Matrix MaxCut MvPolynomial SoS
open ListDecoding.CertificateUtility ListDecoding.CertificateMomentMatrices
open ListDecoding.NumericalDecode ListDecoding.Recovery
open scoped BigOperators

namespace ListDecoding.RawCertificate

set_option maxHeartbeats 2000000 in
/-- A raw main certificate with the source's overlap and sketch accuracy
guarantees A.64 for the native numerical decoder. The public envelope covers
the local Gram sizes and the full linear numerical defect. -/
theorem certificateDecode_of_rawCertificate
    (a : Layout) (data : ℕ → ℕ → ℚ) (m cap gramScale κ η R : ℚ)
    (k C₀ D s r p : ℕ) (hOrder : a.order = 2 * k + 2) (hd : 0 < a.dimension)
    {α e Rbar A j Q μ K level δ c : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hη : 0 < η) (hR : 1 ≤ R) (hRbar : 1 ≤ Rbar)
    (he : 0 < e) (hN3 : e ≤ (α * min (η : ℝ) 1 / (100 * a.dimension * Rbar ^ 2)) ^ a.order)
    (hA : 2 ≤ A) (hN : (a.records : ℝ) ≤ A) (hDim : (a.dimension : ℝ) + 1 ≤ A)
    (hT : (a.order : ℝ) ≤ A) (hRbarA : Rbar ≤ A)
    (hαI : α⁻¹ ≤ A) (hηI : (η : ℝ)⁻¹ ≤ A) (hηA : (η : ℝ) ≤ A)
    (hm : 1 ≤ (m : ℝ)) (hmA : (m : ℝ) ≤ A) (hmEq : (m : ℝ) = α * (a.records : ℝ))
    (hδ : 0 ≤ δ) (hc₀ : 0 ≤ c) (hc : c ≤ δ * A ^ 2)
    (hG₀ : 0 ≤ gramScale) (hG : (gramScale : ℝ) ≤ A ^ (C₀ * a.order))
    (heBudget : δ * A ^ ((C₀ + 20) * a.order) ≤ e)
    (hKcap : (cap : ℝ) = K ^ (k + 1)) (hK₀ : 1 ≤ K) (hK : K ≤ A) (hKμ : K ≤ μ)
    (hCap : (cap : ℝ) ≤ (a.order : ℝ) ^ ((a.order : ℝ) / 2) * α ^ (1 - j))
    (hj : 0 ≤ j) (hj₂ : j ≤ 2) (hμ : 2 ≤ μ) (hκ : (0 : ℝ) ≤ κ) (hκμ : (κ : ℝ) ≤ μ) (hQ : 9 ≤ Q)
    (hEta : 6 * (η : ℝ) ≤ α * errorScale α a.order j)
    (hMuScale : μ ≤ (101 / 100 : ℝ) * (a.order : ℝ) *
      α ^ (-(2 * (j - 1)) / (a.order : ℝ)))
    (hMass : 2 ≤ α ^ 2 * (a.records : ℝ))
    (hLevel : (9 / 10) * (α * (a.records : ℝ)) ≤ level) (hLevelMax : level ≤ (m : ℝ))
    (hr : (Q + 3) * α ^ (-2 + 2 / (a.order : ℝ)) ≤ (r : ℝ))
    (hs : (2 * Q) ^ 2 * α ^ (-4 + 4 / (a.order : ℝ)) ≤ (s : ℝ))
    (hX : ∀ i : Fin a.records, ∑ l : Fin a.dimension, (data i l : ℝ) ^ 2 ≤ Rbar ^ 2)
    (L : MvPolynomial (Fin a.size) ℝ →ₗ[ℝ] ℝ) (hOne : L 1 = 1) (hD : 6 * a.order ≤ D)
    (hPos : LocalCertificate L D 1 δ)
    (hCardHi : LocalCertificate L D (C (m : ℝ) - ∑ i, scoreWeight a i) c)
    (hCardLo : LocalCertificate L D ((∑ i, scoreWeight a i) - C level) c)
    (hSelect : ∀ i, LocalCertificate L D (scoreWeight a i) δ)
    (hCompl : ∀ i, LocalCertificate L D (1 - scoreWeight a i) δ)
    (hBool : ∀ i, LocalCertificate L D (scoreWeight a i ^ 2 - scoreWeight a i) δ)
    (hBool' : ∀ i, LocalCertificate L D (-(scoreWeight a i ^ 2 - scoreWeight a i)) δ)
    (hRows : ∀ g ∈ momentEquations a m cap gramScale,
      LocalCertificate L D (g.toPoly a.size) δ ∧ LocalCertificate L D (-(g.toPoly a.size)) δ)
    (hAgree : ∀ g ∈ agreementEquations a data,
      LocalCertificate L D (g.toPoly a.size) δ ∧ LocalCertificate L D (-(g.toPoly a.size)) δ)
    (hCov : ∀ g ∈ covarianceEquations a m κ,
      LocalCertificate L D (g.toPoly a.size) δ ∧ LocalCertificate L D (-(g.toPoly a.size)) δ)
    (hRadius : LocalCertificate L D ((meanRadius a R).toPoly a.size) δ)
    (solve : SoS.Solver.Input → SoS.Solver.Output)
    (Z : Fin p → Matrix (Fin a.dimension) (Fin a.dimension) ℚ) (θ : Fin p → ℚ)
    (hRip : RIP (realSketch Z) (4 * s) (1 / 10))
    (hMsk : ‖sketch (realSketch Z) (secondMoment L (scoreMean a)) - realTarget θ‖ ≤ 5 * (η : ℝ) / 4)
    (hSol : CorrectRecovery Z θ (3 * η / 2) (4 * R ^ 2) (η / 16)
      (runRecoveryWith solve Z θ (3 * η / 2) (4 * R ^ 2) (η / 16)))
    (y : Fin a.dimension → ℝ) (Inliers : Finset (Fin a.records)) (hI : (Inliers.card : ℝ) = (m : ℝ))
    (hY : ∑ l, (y l) ^ 2 ≤ A ^ 2)
    (hOverlap : α / 2 < L (∑ i ∈ Inliers, scoreWeight a i) / (m : ℝ))
    (hEmp : ∀ u : Fin a.dimension → ℝ, u ⬝ᵥ u = 1 →
      (∑ i ∈ Inliers, (((scoreDataMatrix a data)ᵀ *ᵥ u) i - y ⬝ᵥ u) ^ a.order) ≤
        (m : ℝ) * (cap : ℝ)) :
    let P := approximateDecodeWith solve Z θ η (4 * R ^ 2) r
    let Pℝ := P.map (Rat.castHom ℝ)
    P.rank = min r a.dimension ∧ Pℝ.IsSymm ∧ Pℝ * Pℝ = Pℝ ∧
      Real.sqrt (((1 - Pℝ) *ᵥ y) ⬝ᵥ ((1 - Pℝ) *ᵥ y)) ≤ 8 * Real.sqrt a.order * α ^ (-j / (a.order : ℝ)) := by
  have ht : 2 ≤ a.order := by omega
  have hA₁ : 1 ≤ A := by linarith
  have hDim' : (a.dimension : ℝ) ≤ A := by linarith
  have hHalf : (k : ℝ) + 1 ≤ A := by
    have hEq : (a.order : ℝ) = 2 * ((k : ℝ) + 1) := by rw [hOrder]; push_cast; ring
    linarith only [hEq, hT, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have grow {i : ℕ} (h : i ≤ (C₀ + 20) * a.order) : δ * A ^ i ≤ e :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA₁ h) hδ).trans heBudget
  have h20 : 20 ≤ (C₀ + 20) * a.order :=
    (show 20 ≤ 20 * 2 by decide).trans (Nat.mul_le_mul (by omega) ht)
  have hBudget10 : δ * A ^ ((C₀ + 10) * a.order) ≤ e :=
    grow (Nat.mul_le_mul_right _ (by omega))
  have hData : ∀ i : Fin a.records, ∑ l : Fin a.dimension, (data i l : ℝ) ^ 2 ≤ A ^ 2 :=
    fun i => (hX i).trans (pow_le_pow_left₀ (by linarith : 0 ≤ Rbar) hRbarA 2)
  have hLevel₀ : 0 ≤ level := by
    exact (by positivity : 0 ≤ (9 / 10 : ℝ) * (α * (a.records : ℝ))).trans hLevel
  have hW4 := scoreWeightCovariance_of_local a data m κ L D hA hN hDim' hm hmA hδ hc₀ hc
    (grow h20) (by omega) hOne hData hPos hCardHi hBool hBool' hCompl hAgree hCov
  have hVar := scoreVariance_direction_of_local a data m L D hA hN hDim' hm hmA hLevel₀ hLevelMax
    hδ hc₀ hc (grow ((by decide : 16 ≤ 20).trans h20)) (by omega) hData hPos hCardLo hAgree
  have hCap₀ : (0 : ℝ) ≤ cap := by rw [hKcap]; positivity
  have hMom (u : Fin a.dimension → ℝ) (hu : u ⬝ᵥ u = 1) :=
    scoreHighMoment_of_local a data m cap gramScale k C₀ D hOrder L hα hA hN hDim hT hm hmA hδ
      heBudget hCap₀ hCap hG₀ hG hD hOne hPos hSelect hCompl hAgree hRows hData
      Inliers hI hOverlap y u hu hY (hEmp u hu)
  have hBias (u : Fin a.dimension → ℝ) (hu : u ⬝ᵥ u = 1) :=
    (scoreBiasDefect_le a y u hu hA hDim' hY hδ).trans (grow ((by decide : 8 ≤ 20).trans h20))
  let S := ∑ i ∈ Inliers, scoreWeight a i
  let overlap := L S / (m : ℝ)
  have hm₀ : 0 < (m : ℝ) := by positivity
  have ho₀ : 0 < overlap := (by positivity : 0 < α / 2).trans hOverlap
  have hS₀ : 0 < L S := (div_pos_iff_of_pos_right hm₀).mp ho₀
  have hRate : δ * (Inliers.card : ℝ) / L S = δ / overlap := by
    unfold overlap
    rw [hI]
    field_simp
  have hηR : (0 : ℝ) < η := by exact_mod_cast hη
  refine certificateDecode_from_rawRows a m cap gramScale κ η R k C₀ D s r p hOrder hd hα hα₁ hη
    hR hRbar he hN3 hA hN hDim hHalf hm hmA hmEq hδ hc₀ hc hG₀ hG hBudget10
    hKcap hK₀ hK hKμ hj hμ hκ hκμ hQ hEta hMuScale hMass hLevel hLevelMax hr hs
    (scoreDataMatrix a data) hX L hOne hD hPos hCardHi hCardLo hSelect hCompl hBool hBool'
    hRows hRadius solve Z θ hRip hMsk hSol y Inliers hI hOverlap hW4 hVar hMom hBias ?_
  dsimp only
  intro u hu
  let x := polynomialDirection (scoreMean a) u - C (y ⬝ᵥ u)
  let z := decoderConditionedFunctional L S (x ^ a.order)
  let l := holderParameter a.order (η : ℝ) z
  let B := max 1 ((Real.sqrt l)⁻¹ * coeffNorm1 x)
  change 4 * (δ * (Inliers.card : ℝ) / L S) * ((k : ℝ) + 1) * l * B ^ a.order ≤ e
  rw [hRate]
  have hNorm : coeffNorm1 x ≤ A ^ 3 := (scoreBiasNorms a y u hu hA hDim' hY).2.1
  have h := holderDefect_le hd ht hOrder hα hα₁ hηR hRbar he.le hN3 hA hT hηA hαI hηI hj hj₂
    hδ hOverlap (coeffNorm1_nonneg x) hNorm (hMom u hu)
  exact h.trans (grow (Nat.mul_le_mul_right _ (by omega)))

end ListDecoding.RawCertificate
