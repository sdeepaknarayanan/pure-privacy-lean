module

public import ListDecoding.CertificateRawMoment
public import ListDecoding.CertificateTraceBudget

/-! The A.64 residual trace bound from the concrete main certificate rows. -/

@[expose] public section

open MvPolynomial SoS SoS.Solver Finset
open scoped BigOperators

namespace ListDecoding.RawCertificate

/-- A selector polynomial for the concrete main score layout. -/
noncomputable def scoreWeight (a : Layout) (i : Fin a.records) : MvPolynomial (Fin a.size) ℝ :=
  X ⟨i, a.weight_lt_size i.isLt⟩

/-- The raw main certificate's local rows imply the variance trace estimate
at the residual direction. The exact root of the cap may be real. -/
theorem scoreResidualTrace_le (a : Layout) (m cap gramScale : ℚ) (k C₀ D : ℕ)
    (hOrder : a.order = 2 * k + 2)
    {L : MvPolynomial (Fin a.size) ℝ →ₗ[ℝ] ℝ} {δ c K A : ℝ}
    (hKcap : (cap : ℝ) = K ^ (k + 1))
    (hA : 2 ≤ A) (hN : (a.records : ℝ) ≤ A) (hd : (a.dimension : ℝ) + 1 ≤ A)
    (hr : (k : ℝ) + 1 ≤ A) (hm : 1 ≤ (m : ℝ)) (hmA : (m : ℝ) ≤ A)
    (hK₀ : 1 ≤ K) (hK : K ≤ A) (hδ : 0 ≤ δ) (hc₀ : 0 ≤ c) (hc : c ≤ δ * A ^ 2)
    (hG₀ : 0 ≤ gramScale) (hG : (gramScale : ℝ) ≤ A ^ (C₀ * a.order))
    (hD : 6 * a.order ≤ D) (hOne : L 1 = 1) (hPos : LocalCertificate L D 1 δ)
    (hCard : LocalCertificate L D (C (m : ℝ) - ∑ i, scoreWeight a i) c)
    (hSelect : ∀ i, LocalCertificate L D (scoreWeight a i) δ)
    (hCompl : ∀ i, LocalCertificate L D (1 - scoreWeight a i) δ)
    (hRows : ∀ g ∈ momentEquations a m cap gramScale,
      LocalCertificate L D (g.toPoly a.size) δ ∧ LocalCertificate L D (-(g.toPoly a.size)) δ) :
    let p := CertificateTraceIntegration.residualVector (scoreWeight a) (scoreDeviation a) (m : ℝ)
    L (∑ j, p j ^ 2) ≤ K + δ * A ^ ((C₀ + 10) * a.order) := by
  intro p
  let q := ∑ j, p j ^ 2
  let y := ∑ i : Fin a.records, (∑ j : Fin a.dimension, scoreDeviation a i j * p j) ^ a.order
  have ht : 2 ≤ a.order := by omega
  have heven : Even a.order := ⟨k + 1, by omega⟩
  have hhalf : a.order / 2 = k + 1 := by omega
  have hmR : (0 : ℝ) < m := by positivity
  have hmQ : 0 < m := by exact_mod_cast hmR
  have hwD (i : Fin a.records) : (scoreWeight a i).totalDegree ≤ 1 := by simp [scoreWeight]
  have hwB (i : Fin a.records) : coeffNorm1 (scoreWeight a i) ≤ 1 := by simp [scoreWeight]
  have hpD (j : Fin a.dimension) : (p j).totalDegree ≤ 2 := by
    unfold p CertificateTraceIntegration.residualVector
    apply (totalDegree_C_mul_le _ _).trans
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (add_le_add (hwD i) (scoreDeviation_degree a i j))
  have hpB (j : Fin a.dimension) : coeffNorm1 (p j) ≤ A ^ 2 := by
    unfold p CertificateTraceIntegration.residualVector
    rw [coeffNorm1_C_mul, abs_of_nonneg (by positivity)]
    calc
      _ ≤ (m : ℝ)⁻¹ * ((a.records : ℝ) * 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [Finset.card_univ, Fintype.card_fin] using
          (coeffNorm1_sum_le_card_mul Finset.univ (fun i => scoreWeight a i * scoreDeviation a i j)
            (fun i _ => by
              have h := coeffNorm1_mul_le_of_le (hwB i) (scoreDeviation_norm a i j)
              simpa only [one_mul] using h))
      _ ≤ 1 * (A * A) := by
        have hinv : (m : ℝ)⁻¹ ≤ 1 := by simpa only [one_div] using div_le_one_of_le₀ hm hmR.le
        gcongr
      _ = _ := by ring
  have hRaw := scoreMoment_sum_le a m cap gramScale hmQ heven p L 2 D hδ hG₀ hPos hpD hpB
    (by omega) (fun g hg => ⟨(hRows g hg).1, (hRows g hg).2,
      by have hd := scoreMomentRow_degree a m cap gramScale ht g hg; omega⟩)
  have hDefect := scoreMoment_defect_le a C₀ (by omega) hA hd hmR.le hmA hδ
    (by exact_mod_cast hG₀) hG (by positivity : 0 ≤ A ^ 2) (le_rfl : A ^ 2 ≤ A ^ 2)
  have hGram : L y ≤ (m : ℝ) * K ^ (k + 1) * L (q ^ (k + 1)) + δ * A ^ ((C₀ + 8) * a.order) := by
    have h := hRaw.trans (add_le_add le_rfl hDefect)
    simpa only [y, q, hKcap, hhalf] using h
  have hDim : (a.dimension : ℝ) ≤ A := by linarith only [hd]
  have hTrace := CertificateTraceBudget.residualTrace_le k (C₀ + 8) hA hN hDim hr hm hK₀ hK
    (by norm_num : (0 : ℝ) ≤ 2) hA hδ hc₀ hc (by omega) hOne
    (scoreWeight a) (scoreDeviation a) hwD hwB (scoreDeviation_degree a) (scoreDeviation_norm a)
    (by omega) hPos hCard hSelect hCompl (by
      simpa only [y, q, p, hOrder, CertificateTraceIntegration.residualTests] using hGram)
  simpa only [p, hOrder, Nat.add_assoc] using hTrace

end ListDecoding.RawCertificate
