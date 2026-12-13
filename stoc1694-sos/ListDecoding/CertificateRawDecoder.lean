module

public import ListDecoding.CertificateLocalRows
public import ListDecoding.CertificateHolder
public import ListDecoding.CertificateBias

/-! The numerical decoder applied to a raw score certificate. -/

@[expose] public section

open Matrix MaxCut MvPolynomial SoS ListDecoding.PSDRepair
open ListDecoding.CertificateDecoder ListDecoding.CertificateUtility
open ListDecoding.CertificateMomentMatrices ListDecoding.CertificateMomentFacts
open ListDecoding.CertificateTraceIntegration ListDecoding.CertificateHolder
open ListDecoding.CertificateBias ListDecoding.NumericalDecode ListDecoding.Recovery
open scoped BigOperators

namespace ListDecoding.RawCertificate

/-- The trace correction from the repaired second moment is one slack per
coordinate. -/
theorem trace_shift {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (e : ℝ) :
    Matrix.trace (M + e • 1) = Matrix.trace M + (d : ℝ) * e := by
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm e]

/-- The scalar unshifted moment inequality implies the repaired PSD domination. -/
theorem repaired_domination {d : ℕ}
    (M Xi G : Matrix (Fin d) (Fin d) ℝ) (hM : M.IsSymm) (hXi : Xi.IsSymm) (hG : G.IsSymm)
    {e k m : ℝ} (he : 0 ≤ e) (hm : 0 < m) (hk₀ : 0 ≤ k) (hk : k ≤ m)
    (hTest : ∀ u : Fin d → ℝ, u ⬝ᵥ u = 1 →
      (k / m) ^ 2 * quad M u ≤ 2 * quad Xi u + 2 * quad G u + e) :
    IsPSD ((2 : ℝ) • (Xi + e • 1) + (2 : ℝ) • G + (2 * e) • 1 -
      ((k / m) ^ 2) • (M + e • 1)) := by
  apply isPSD_of_unit
  · unfold Matrix.IsSymm
    rw [Matrix.transpose_sub]
    simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hM.eq, hXi.eq, hG.eq]
  intro u hu
  have hAdd (A B : Matrix (Fin d) (Fin d) ℝ) : quad (A + B) u = quad A u + quad B u := by
    simp only [quad, Matrix.add_mulVec, dotProduct_add]
  have hOne : quad (1 : Matrix (Fin d) (Fin d) ℝ) u = 1 := by
    simpa only [quad, Matrix.one_mulVec] using hu
  have hs : (k / m) ^ 2 ≤ 1 := by
    have h := (div_le_one₀ hm).mpr hk
    simpa only [one_pow] using pow_le_pow_left₀ (div_nonneg hk₀ hm.le) h 2
  have hE := mul_le_mul_of_nonneg_right hs he
  simp only [quad_sub, hAdd, quad_smul, hOne, mul_one]
  linarith only [hTest u hu, hE, he]

set_option maxHeartbeats 1000000 in
/-- Raw moments, normalization, and explicit local residual budgets imply
the decoded subspace bound. The premises for the three longer scalar chains
are their evaluated forms, with the paper's numerical slack. -/
theorem certificateDecode_from_rawRows
    (a : Layout) (m cap gramScale κ η R : ℚ) (k C₀ D s r p : ℕ)
    (hOrder : a.order = 2 * k + 2) (hd : 0 < a.dimension)
    {α e Rbar A j Q μ K level δ c : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hη : 0 < η) (hR : 1 ≤ R) (hRbar : 1 ≤ Rbar)
    (he : 0 < e) (hN3 : e ≤ (α * min (η : ℝ) 1 / (100 * a.dimension * Rbar ^ 2)) ^ a.order)
    (hA : 2 ≤ A) (hN : (a.records : ℝ) ≤ A) (hDim : (a.dimension : ℝ) + 1 ≤ A)
    (hHalf : (k : ℝ) + 1 ≤ A)
    (hm : 1 ≤ (m : ℝ)) (hmA : (m : ℝ) ≤ A) (hmEq : (m : ℝ) = α * (a.records : ℝ))
    (hδ : 0 ≤ δ) (hc₀ : 0 ≤ c) (hc : c ≤ δ * A ^ 2)
    (hG₀ : 0 ≤ gramScale) (hG : (gramScale : ℝ) ≤ A ^ (C₀ * a.order))
    (heBudget : δ * A ^ ((C₀ + 10) * a.order) ≤ e)
    (hKcap : (cap : ℝ) = K ^ (k + 1)) (hK₀ : 1 ≤ K) (hK : K ≤ A) (hKμ : K ≤ μ)
    (hj : 0 ≤ j) (hμ : 2 ≤ μ) (hκ : (0 : ℝ) ≤ κ) (hκμ : (κ : ℝ) ≤ μ) (hQ : 9 ≤ Q)
    (hEta : 6 * (η : ℝ) ≤ α * errorScale α a.order j)
    (hMuScale : μ ≤ (101 / 100 : ℝ) * (a.order : ℝ) *
      α ^ (-(2 * (j - 1)) / (a.order : ℝ)))
    (hMass : 2 ≤ α ^ 2 * (a.records : ℝ))
    (hLevel : (9 / 10) * (α * (a.records : ℝ)) ≤ level) (hLevelMax : level ≤ (m : ℝ))
    (hr : (Q + 3) * α ^ (-2 + 2 / (a.order : ℝ)) ≤ (r : ℝ))
    (hs : (2 * Q) ^ 2 * α ^ (-4 + 4 / (a.order : ℝ)) ≤ (s : ℝ))
    (XData : Matrix (Fin a.dimension) (Fin a.records) ℝ) (hX : ∀ i, ∑ l, (XData l i) ^ 2 ≤ Rbar ^ 2)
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
    (hRadius : LocalCertificate L D ((meanRadius a R).toPoly a.size) δ)
    (solve : SoS.Solver.Input → SoS.Solver.Output)
    (Z : Fin p → Matrix (Fin a.dimension) (Fin a.dimension) ℚ) (θ : Fin p → ℚ)
    (hRip : RIP (realSketch Z) (4 * s) (1 / 10))
    (hMsk : ‖sketch (realSketch Z) (secondMoment L (scoreMean a)) - realTarget θ‖ ≤ 5 * (η : ℝ) / 4)
    (hSol : CorrectRecovery Z θ (3 * η / 2) (4 * R ^ 2) (η / 16)
      (runRecoveryWith solve Z θ (3 * η / 2) (4 * R ^ 2) (η / 16)))
    (y : Fin a.dimension → ℝ) (Inliers : Finset (Fin a.records)) (hI : (Inliers.card : ℝ) = (m : ℝ))
    (hOverlap : α / 2 < L (∑ i ∈ Inliers, scoreWeight a i) / (m : ℝ))
    (hCovariance : let W := weightMoment L (scoreWeightIndex a)
      ∀ u : Fin a.dimension → ℝ, u ⬝ᵥ u = 1 →
        (1 / (2 * (m : ℝ) ^ 2)) * (∑ i, ∑ l, W i l *
          ((XDataᵀ *ᵥ u) i - (XDataᵀ *ᵥ u) l) ^ 2) ≤ (κ : ℝ) + e)
    (hDomination : let W := weightMoment L (scoreWeightIndex a)
      let M := secondMoment L (scoreMean a)
      let Xi := secondMoment L (residualVector (scoreWeight a) (scoreDeviation a) (m : ℝ))
      ∀ u : Fin a.dimension → ℝ, u ⬝ᵥ u = 1 →
        (level / (m : ℝ)) ^ 2 * quad M u ≤
          2 * quad Xi u + 2 * ((m : ℝ) ^ 2)⁻¹ * quad (XData * W * XDataᵀ) u + e)
    (hHighMoment : let L' := decoderConditionedFunctional L (∑ i ∈ Inliers, scoreWeight a i)
      ∀ u : Fin a.dimension → ℝ, u ⬝ᵥ u = 1 →
        L' ((polynomialDirection (scoreMean a) u - C (y ⬝ᵥ u)) ^ a.order) ≤
          normalizedMomentCap α a.order j + 2 * e / α)
    (hBiasDefect : ∀ u : Fin a.dimension → ℝ, u ⬝ᵥ u = 1 →
      δ * (coeffNorm1 (C (y ⬝ᵥ u) - 2 * polynomialDirection (scoreMean a) u) ^ 2 +
        2 * coeffNorm1 (polynomialDirection (scoreMean a) u) ^ 2) ≤ e)
    (hHolderDefect : let S := ∑ i ∈ Inliers, scoreWeight a i
      let L' := decoderConditionedFunctional L S
      ∀ u : Fin a.dimension → ℝ, u ⬝ᵥ u = 1 →
        let x := polynomialDirection (scoreMean a) u - C (y ⬝ᵥ u)
        let l := holderParameter a.order (η : ℝ) (L' (x ^ a.order))
        let B := max 1 ((Real.sqrt l)⁻¹ * coeffNorm1 x)
        4 * (δ * (Inliers.card : ℝ) / L S) * ((k : ℝ) + 1) * l * B ^ a.order ≤ e) :
    let P := approximateDecodeWith solve Z θ η (4 * R ^ 2) r
    let Pℝ := P.map (Rat.castHom ℝ)
    P.rank = min r a.dimension ∧ Pℝ.IsSymm ∧ Pℝ * Pℝ = Pℝ ∧
      Real.sqrt (((1 - Pℝ) *ᵥ y) ⬝ᵥ ((1 - Pℝ) *ᵥ y)) ≤ 8 * Real.sqrt a.order * α ^ (-j / (a.order : ℝ)) := by
  let w := scoreWeightIndex a
  let W := weightMoment L w
  let μp := scoreMean a
  let ξ := residualVector (scoreWeight a) (scoreDeviation a) (m : ℝ)
  let M := secondMoment L μp
  let Xi := secondMoment L ξ
  let XiPlus := Xi + e • 1
  let S := ∑ i ∈ Inliers, scoreWeight a i
  let L' := decoderConditionedFunctional L S
  let overlap := L S / (m : ℝ)
  let x := fun u : Fin a.dimension → ℝ => polynomialDirection μp u - C (y ⬝ᵥ u)
  let bias := fun u => L' (x u ^ 2)
  let moment := fun u => L' (x u ^ a.order)
  have ht : 2 ≤ a.order := by omega
  have hA₁ : 1 ≤ A := by linarith
  have hDim' : (a.dimension : ℝ) ≤ A := by linarith
  have hm₀ : (0 : ℝ) < m := by positivity
  have hηR : (0 : ℝ) < η := by exact_mod_cast hη
  have grow {b : ℕ} (hb : b ≤ (C₀ + 10) * a.order) : δ * A ^ b ≤ e :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA₁ hb) hδ).trans heBudget
  have hb₀ : 20 ≤ (C₀ + 10) * a.order := by
    have h := Nat.mul_le_mul (show 10 ≤ C₀ + 10 by omega) ht
    omega
  have hδe : δ ≤ e := by simpa only [pow_zero, mul_one] using grow (b := 0) (by omega)
  have hMd : ∀ i, (μp i).totalDegree ≤ 1 := by intro i; simp [μp, scoreMean]
  have hMB : ∀ i, coeffNorm1 (μp i) ≤ 1 := by intro i; simp [μp, scoreMean]
  have hξD (j : Fin a.dimension) : (ξ j).totalDegree ≤ 2 := by
    unfold ξ residualVector
    apply (totalDegree_C_mul_le _ _).trans
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans
      (add_le_add (by simp [scoreWeight] : (scoreWeight a i).totalDegree ≤ 1) (scoreDeviation_degree a i j))
  have hξB (j : Fin a.dimension) : coeffNorm1 (ξ j) ≤ A ^ 2 := by
    unfold ξ residualVector
    rw [coeffNorm1_C_mul, abs_of_nonneg (by positivity)]
    calc
      _ ≤ (m : ℝ)⁻¹ * ((a.records : ℝ) * 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h (i : Fin a.records) (_ : i ∈ Finset.univ) :
            coeffNorm1 (scoreWeight a i * scoreDeviation a i j) ≤ 2 := by
          have hi : coeffNorm1 (scoreWeight a i) ≤ 1 := by simp [scoreWeight]
          simpa only [one_mul] using coeffNorm1_mul_le_of_le hi (scoreDeviation_norm a i j)
        simpa only [Finset.card_univ, Fintype.card_fin] using coeffNorm1_sum_le_card_mul _ _ h
      _ ≤ 1 * (A * A) := by
        have hinv : (m : ℝ)⁻¹ ≤ 1 := by simpa only [one_div] using div_le_one_of_le₀ hm hm₀.le
        gcongr
      _ = _ := by ring
  have hMpos : IsPSD (M + e • 1) := secondMoment_shift_psd L μp hδ (by omega) hMd hMB hPos (by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Nat.cast_nonneg a.dimension) hDim' 2) hδ
    simpa only [mul_one] using h.trans (grow (b := 2) (by omega)))
  have hXiPos : IsPSD XiPlus := secondMoment_shift_psd L ξ hδ (by omega) hξD hξB hPos (by
    have h : (a.dimension : ℝ) * A ^ 2 ≤ A ^ 3 := by
      rw [show A ^ 3 = A * A ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right hDim' (sq_nonneg _)
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) hδ
    rw [← pow_mul] at hh
    exact hh.trans (grow (b := 6) (by omega)))
  have hXiTr : Matrix.trace XiPlus ≤ μ + 2 * (a.dimension : ℝ) * e := by
    have h := scoreResidualTrace_le a m cap gramScale k C₀ D hOrder hKcap hA hN hDim
      hHalf hm hmA hK₀ hK hδ hc₀ hc hG₀ hG hD hOne hPos hCardHi hSelect hCompl hRows
    change L (∑ i, ξ i ^ 2) ≤ _ at h
    unfold XiPlus Xi
    rw [trace_shift, secondMoment_trace]
    have hdR : (1 : ℝ) ≤ a.dimension := by exact_mod_cast hd
    have hde := mul_le_mul_of_nonneg_right hdR he.le
    linarith only [h, heBudget, hde, hKμ]
  have hTrace : Matrix.trace M ≤ (R : ℝ) ^ 2 + e :=
    (scoreMean_trace_le a R L D hδ (by omega) hOne hRadius).trans (add_le_add le_rfl hδe)
  have hw : Function.Injective w := fun _ _ h => Fin.ext (congrArg (fun i : Fin a.size => i.val) h)
  have hW : W.IsSymm := weightMoment_isSymm L w
  have hW₁ (u : Fin a.records → ℝ) : -e * (u ⬝ᵥ u) ≤ quad W u := by
    have hD : 0 ≤ u ⬝ᵥ u := by rw [dot_self_eq_sum]; positivity
    have h := weightMoment_quad_lower L w hw (by omega) hPos u
    have hlo : -e * (u ⬝ᵥ u) ≤ -(δ * (u ⬝ᵥ u)) := by
      simpa only [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_right hδe hD)
    exact hlo.trans h
  have hW₂ (i l : Fin a.records) : -e ≤ W i l := by
    have h32 : (25 : ℝ) ≤ A ^ 5 := by
      calc _ ≤ (2 : ℝ) ^ (5 : ℕ) := by norm_num
           _ ≤ _ := pow_le_pow_left₀ (by norm_num) hA _
    have h := (mul_le_mul_of_nonneg_left h32 hδ).trans (grow (b := 5) (by omega))
    rw [mul_comm δ (25 : ℝ)] at h
    exact (neg_le_neg h).trans (weightMoment_entry_lower L w hδ (by omega) hPos hBool hBool' i l)
  have hW₃ (i : Fin a.records) : level * W i i - e ≤ rowSum W i := by
    have h := weightMoment_cardinality L w hδ hc₀ (by omega) hCardLo i (hBool i) (hBool' i)
    have hn := pow_le_pow_left₀ (Nat.cast_nonneg a.records) hN 2
    have hA₂ : 1 ≤ A ^ 2 := one_le_pow₀ hA₁
    have hA₄ : (3 : ℝ) * A ^ 2 ≤ A ^ 4 := by
      have h4 : (3 : ℝ) ≤ A ^ 2 := by nlinarith only [hA, sq_nonneg (A - 2)]
      rw [show (4 : ℕ) = 2 + 2 by decide, pow_add]
      exact mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
    have he' : c + δ * ((a.records : ℝ) ^ 2 + 1) ≤ e := by
      calc
        _ ≤ δ * (3 * A ^ 2) := by
          have hnn := mul_le_mul_of_nonneg_left (add_le_add hn hA₂) hδ
          linarith only [hnn, hc]
        _ ≤ δ * A ^ 4 := mul_le_mul_of_nonneg_left hA₄ hδ
        _ ≤ _ := grow (b := 4) (by omega)
    linarith only [h, he']
  have hMsy := secondMoment_isSymm L μp
  have hMherm : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hMsy
  have hXisy := secondMoment_isSymm L ξ
  let G := ((m : ℝ) ^ 2)⁻¹ • (XData * W * XDataᵀ)
  have hGsy : G.IsSymm := by
    unfold G Matrix.IsSymm
    simp only [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose, hW.eq, Matrix.mul_assoc]
  have hLevel₀ : 0 ≤ level := by
    have hL : (9 / 10 : ℝ) * (m : ℝ) ≤ level := by rwa [hmEq]
    exact (by positivity : 0 ≤ (9 / 10 : ℝ) * (m : ℝ)).trans hL
  have hRaw := repaired_domination M Xi G hMsy hXisy hGsy he.le hm₀ hLevel₀ hLevelMax (fun u hu => by
    simp only [G, quad_smul]
    have h := hDomination u hu
    linarith only [h])
  have hS₀ : 0 < L S := by
    have hO : 0 < overlap := (by positivity : 0 < α / 2).trans hOverlap
    exact (div_pos_iff_of_pos_right hm₀).mp hO
  have hIpos : 0 < Inliers.card := by exact_mod_cast (show (0 : ℝ) < Inliers.card by rwa [hI])
  have hBV (u : Fin a.dimension → ℝ) (hu : u ⬝ᵥ u = 1) :
      overlap * (y ⬝ᵥ u) ^ 2 ≤ 2 * overlap * bias u + 2 * quad M u + e := by
    let z := polynomialDirection μp u
    have hz : z.totalDegree ≤ 1 := polynomialDirection_degree μp u hMd
    have h := overlap_biasVariance_of_local L Inliers w (a := y ⬝ᵥ u) hδ (by omega) hIpos z hz
      (fun i _ => hSelect i) (fun i _ => hCompl i) hS₀
    change (L S / (Inliers.card : ℝ)) * (y ⬝ᵥ u) ^ 2 ≤
      2 * (L S / (Inliers.card : ℝ)) * bias u + 2 * L (z ^ 2) +
        δ * (coeffNorm1 (C (y ⬝ᵥ u) - 2 * z) ^ 2 + 2 * coeffNorm1 z ^ 2) at h
    rw [hI, ← secondMoment_quad] at h
    exact h.trans (add_le_add le_rfl (hBiasDefect u hu))
  have hHolder (u : Fin a.dimension → ℝ) (hu : u ⬝ᵥ u = 1) :
      let l := holderParameter a.order (η : ℝ) (moment u)
      bias u ≤ (2 / (a.order : ℝ)) * l ^ (1 - (a.order : ℝ) / 2) * moment u +
        (1 - 2 / (a.order : ℝ)) * l + e := by
    intro l
    let B := max 1 ((Real.sqrt l)⁻¹ * coeffNorm1 (x u))
    have hl : 0 < l := (by positivity : 0 < (η : ℝ) / 100).trans_le (le_max_right _ _)
    have hx : (x u).totalDegree ≤ 1 := by
      unfold x
      exact (totalDegree_sub _ _).trans (max_le (polynomialDirection_degree μp u hMd)
        (by simp only [totalDegree_C, Nat.zero_le]))
    exact holder_of_selector_certificate L Inliers w hOrder (by omega) hδ hl (le_max_left _ _)
      (fun i _ => hSelect i) hS₀ (x u) hx (le_max_right _ _) (hHolderDefect u hu)
  exact certificateDecode_of_evaluated hd ht hα hα₁ hη hR hRbar he hN3 hj hμ hκ hκμ hQ hEta
    hMuScale hMass hLevel (by rwa [← hmEq]) hOverlap hr hs XData hX W hW hW₁ hW₂ hW₃
    (by simpa only [hmEq] using hCovariance) M XiPlus hMherm hMpos hXiPos hTrace hXiTr
    (by simpa only [hmEq, G, XiPlus] using hRaw) solve Z θ hRip hMsk hSol y bias moment hBV hHighMoment hHolder

end ListDecoding.RawCertificate
