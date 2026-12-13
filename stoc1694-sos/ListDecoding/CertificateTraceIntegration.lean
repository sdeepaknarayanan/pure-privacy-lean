module

public import ListDecoding.CertificateTrace
public import ListDecoding.CertificateWeightedMoment

/-! The residual-vector substitution in the A.64 trace argument. -/

@[expose] public section

open MvPolynomial SoS
open scoped BigOperators

namespace ListDecoding.CertificateTraceIntegration

variable {σ : Type*} {n d D : ℕ}

/-- The vector of average weighted deviations in the moment decomposition. -/
noncomputable def residualVector (w : Fin n → MvPolynomial σ ℝ)
    (z : Fin n → Fin d → MvPolynomial σ ℝ) (m : ℝ) : Fin d → MvPolynomial σ ℝ :=
  fun j => C m⁻¹ * ∑ i, w i * z i j

/-- Individual deviations tested in the residual direction. -/
noncomputable def residualTests (z : Fin n → Fin d → MvPolynomial σ ℝ)
    (p : Fin d → MvPolynomial σ ℝ) : Fin n → MvPolynomial σ ℝ :=
  fun i => ∑ j, z i j * p j

theorem residualMean_eq (w : Fin n → MvPolynomial σ ℝ)
    (z : Fin n → Fin d → MvPolynomial σ ℝ) {m : ℝ} (hm : 0 < m) :
    (∑ i, w i * residualTests z (residualVector w z m) i) =
      C m * ∑ j, residualVector w z m j ^ 2 := by
  let p := residualVector w z m
  have hp (j : Fin d) : C m * p j = ∑ i, w i * z i j := by
    unfold p residualVector
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hm.ne', map_one, one_mul]
  change (∑ i, w i * ∑ j, z i j * p j) = C m * ∑ j, p j ^ 2
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul, ← hp]
  ring

/-- The evaluated high-moment substitution implies the trace bound with
explicit residual budgets. The Gram equation supplies the single test at the
polynomial residual direction. -/
theorem residualTrace_of_projectedMoment
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {δ c m K B eGram : ℝ}
    (hδ : 0 ≤ δ) (hc : 0 ≤ c) (hm : 0 < m) (hK : 0 < K) (hOne : L 1 = 1)
    (w : Fin n → MvPolynomial σ ℝ) (z : Fin n → Fin d → MvPolynomial σ ℝ) (k : ℕ)
    (hw : ∀ i, (w i).totalDegree ≤ 1) (hw₁ : ∀ i, coeffNorm1 (w i) ≤ 1)
    (hz : ∀ i j, (z i j).totalDegree ≤ 1) (hz₁ : ∀ i j, coeffNorm1 (z i j) ≤ B)
    (hD : 1 + (2 * k + 2) * 4 ≤ D)
    (hpos : LocalCertificate L D 1 δ) (hCard : LocalCertificate L D (C m - ∑ i, w i) c)
    (hSelect : ∀ i, LocalCertificate L D (w i) δ)
    (hCompl : ∀ i, LocalCertificate L D (1 - w i) δ)
    (hGram : let p := residualVector w z m
      let q := ∑ j, p j ^ 2
      L (∑ i, residualTests z p i ^ (2 * k + 2)) ≤ m * K ^ (k + 1) * L (q ^ (k + 1)) + eGram) :
    let p := residualVector w z m
    let q := ∑ j, p j ^ 2
    let a := residualTests z p
    let BX := ((n : ℝ) / m) * B
    let BT := max ((d : ℝ) * (B * BX)) ((d : ℝ) * BX ^ 2)
    let E₁ := (n : ℝ) * (4 * δ * ((k + 1 : ℕ) : ℝ) ^ 2 * BT ^ (2 * k + 2))
    let E₂ := ((2 * k + 1 : ℕ) : ℝ) * c * coeffNorm1 (q ^ (k + 1)) ^ 2
    let E₃ := ∑ i, δ * coeffNorm1 (a i ^ (k + 1)) ^ 2
    let eMean := (eGram + E₁ + E₂ + E₃) / m
    let eCancel := (eMean + δ * coeffNorm1 (q ^ (k + 1) - C (K ^ (k + 1))) ^ 2) / K ^ (k + 1)
    let eRoot := δ * coeffNorm1 (q - C K) ^ 2 * ∑ j ∈ Finset.range k,
      ((k - j : ℕ) : ℝ) * K ^ (k - 1 - j) * ((d : ℝ) * BX ^ 2) ^ j
    L q ≤ K + (eCancel + eRoot) / (((k : ℝ) + 1) * K ^ k) := by
  intro p q a BX BT E₁ E₂ E₃ eMean eCancel eRoot
  have hp : ∀ j, (p j).totalDegree ≤ 2 := by
    intro j
    unfold p residualVector
    apply (totalDegree_C_mul_le _ _).trans
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (add_le_add (hw i) (hz i j))
  have hpB : ∀ j, coeffNorm1 (p j) ≤ BX := by
    intro j
    unfold p residualVector BX
    rw [coeffNorm1_C_mul, abs_of_nonneg (by positivity)]
    calc
      _ ≤ m⁻¹ * ((n : ℝ) * B) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [Finset.card_univ, Fintype.card_fin] using
          (coeffNorm1_sum_le_card_mul Finset.univ (fun i => w i * z i j) (fun i _ => by
            simpa only [one_mul] using coeffNorm1_mul_le_of_le (hw₁ i) (hz₁ i j)))
      _ = _ := by ring
  have ha (i : Fin n) : (a i).totalDegree ≤ 4 := by
    apply totalDegree_finsetSum_le
    intro j _
    exact (totalDegree_mul _ _).trans ((add_le_add (hz i j) (hp j)).trans (by decide))
  have haB (i : Fin n) : coeffNorm1 (a i) ≤ BT := by
    apply le_trans _ (le_max_left _ _)
    simpa only [a, residualTests, Finset.card_univ, Fintype.card_fin] using
      coeffNorm1_sum_le_card_mul Finset.univ (fun j => z i j * p j)
        (fun j _ => coeffNorm1_mul_le_of_le (hz₁ i j) (hpB j))
  have hq : q.totalDegree ≤ 4 := by
    apply totalDegree_finsetSum_le
    intro j _
    exact totalDegree_pow_le_of_le 2 (hp j)
  have hqB : coeffNorm1 q ≤ BT := by
    apply le_trans _ (le_max_right _ _)
    simpa only [q, Finset.card_univ, Fintype.card_fin] using
      coeffNorm1_sum_le_card_mul Finset.univ (fun j => p j ^ 2)
        (fun j _ => coeffNorm1_pow_le_of_le (hpB j) 2)
  have hJ := CertificateWeightedMoment.weightedJensen_of_local hδ hc hm w a q k 4
    hw ha hq haB hqB hD (residualMean_eq w z hm) hCard hSelect hCompl
  change L (q ^ (2 * k + 2)) ≤ (L (∑ i, a i ^ (2 * k + 2)) + E₁ + E₂ + E₃) / m at hJ
  change L (∑ i, a i ^ (2 * k + 2)) ≤ m * K ^ (k + 1) * L (q ^ (k + 1)) + eGram at hGram
  have hMoment : L (q ^ (2 * k + 2)) ≤ K ^ (k + 1) * L (q ^ (k + 1)) + eMean := by
    apply (mul_le_mul_iff_of_pos_right hm).mp
    unfold eMean
    rw [add_mul, div_mul_cancel₀ _ hm.ne']
    linarith only [(le_div_iff₀ hm).mp hJ, hGram]
  exact CertificateTrace.trace_le_of_momentRelation hδ hK hOne hpos p 2 k hp hpB (by omega) hMoment

end ListDecoding.CertificateTraceIntegration
