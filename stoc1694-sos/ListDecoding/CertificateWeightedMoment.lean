module

public import ListDecoding.DecoderMomentTransfer

/-! Weighted Jensen under the local upper cardinality constraint. -/

@[expose] public section

open MvPolynomial SoS
open scoped BigOperators

namespace ListDecoding.CertificateWeightedMoment

variable {σ : Type*} {n D : ℕ}

/-- The weighted Jensen identity used for the residual-vector trace. -/
theorem weightedTangent_identity {R : Type*} [CommRing R] (w a : Fin n → R)
    (m q : R) (k : ℕ) (hq : ∑ i, w i * a i = m * q) :
    (∑ i, w i * (a i ^ (2 * k + 2) - ((2 * k + 2 : ℕ) : R) * q ^ (2 * k + 1) * a i +
      ((2 * k + 1 : ℕ) : R) * q ^ (2 * k + 2))) +
      ((2 * k + 1 : ℕ) : R) * ((m - ∑ i, w i) * q ^ (2 * k + 2)) =
        (∑ i, w i * a i ^ (2 * k + 2)) - m * q ^ (2 * k + 2) := by
  have hSum :
      (∑ i, w i * (a i ^ (2 * k + 2) - ((2 * k + 2 : ℕ) : R) * q ^ (2 * k + 1) * a i +
        ((2 * k + 1 : ℕ) : R) * q ^ (2 * k + 2))) =
      (∑ i, w i * a i ^ (2 * k + 2)) -
        (((2 * k + 2 : ℕ) : R) * q ^ (2 * k + 1)) * (∑ i, w i * a i) +
        (((2 * k + 1 : ℕ) : R) * q ^ (2 * k + 2)) * ∑ i, w i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hSum, hq, show q ^ (2 * k + 2) = q ^ (2 * k + 1) * q by rw [← pow_succ]]
  push_cast
  ring

/-- Transfer the weighted Jensen and selector-dropping steps to a local
certificate. All losses are linear in the local residuals. -/
theorem weightedJensen_of_local {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    {δ c m B : ℝ} (hδ : 0 ≤ δ) (hc : 0 ≤ c) (hm : 0 < m)
    (w a : Fin n → MvPolynomial σ ℝ) (q : MvPolynomial σ ℝ) (k d : ℕ)
    (hw : ∀ i, (w i).totalDegree ≤ 1) (ha : ∀ i, (a i).totalDegree ≤ d)
    (hq : q.totalDegree ≤ d) (haB : ∀ i, coeffNorm1 (a i) ≤ B) (hqB : coeffNorm1 q ≤ B)
    (hD : 1 + (2 * k + 2) * d ≤ D)
    (hAvg : ∑ i, w i * a i = C m * q)
    (hCard : LocalCertificate L D (C m - ∑ i, w i) c)
    (hPos : ∀ i, LocalCertificate L D (w i) δ)
    (hCompl : ∀ i, LocalCertificate L D (1 - w i) δ) :
    let t := 2 * k + 2
    let E₁ := (n : ℝ) * (4 * δ * ((k + 1 : ℕ) : ℝ) ^ 2 * B ^ t)
    let E₂ := ((2 * k + 1 : ℕ) : ℝ) * c * coeffNorm1 (q ^ (k + 1)) ^ 2
    let E₃ := ∑ i, δ * coeffNorm1 (a i ^ (k + 1)) ^ 2
    L (q ^ t) ≤ (L (∑ i, a i ^ t) + E₁ + E₂ + E₃) / m := by
  intro t E₁ E₂ E₃
  let G (i : Fin n) := a i ^ t - ((2 * k + 2 : ℕ) : MvPolynomial σ ℝ) * q ^ (2 * k + 1) * a i +
    ((2 * k + 1 : ℕ) : MvPolynomial σ ℝ) * q ^ t
  let S := ∑ i, w i
  let b := C m - S
  let e := 4 * δ * ((k + 1 : ℕ) : ℝ) ^ 2 * B ^ t
  have hTest : 1 + 2 * ((k + 1) * d) ≤ D := by
    convert hD using 1
    ring
  have hW (i : Fin n) : -e ≤ L (w i * G i) := by
    let F := L.comp (LinearMap.mulLeft ℝ (w i))
    exact decoder_tangentGap_lower F (a i) q k d (ha i) hq (haB i) hqB hδ (by
      intro p hp
      change _ ≤ L (w i * p ^ 2)
      apply decoder_local_square_lower hδ (hPos i)
      have h := hw i
      omega)
  have hS : S.totalDegree ≤ 1 := totalDegree_finsetSum_le fun i _ => hw i
  have hb : b.totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (by simp) hS)
  have hPowers (p : MvPolynomial σ ℝ) : (p ^ (k + 1)) ^ 2 = p ^ t := by
    rw [← pow_mul]
    congr 1
    unfold t
    omega
  have hqD := totalDegree_pow_le_of_le (k + 1) hq
  have hCard' := decoder_local_square_lower (g := b) (p := q ^ (k + 1)) hc hCard (by omega)
  rw [hPowers] at hCard'
  have hDrop (i : Fin n) :
      -(δ * coeffNorm1 (a i ^ (k + 1)) ^ 2) ≤ L (a i ^ t) - L (w i * a i ^ t) := by
    have hWi : (1 - w i).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le (by simp) (hw i))
    have hap := totalDegree_pow_le_of_le (k + 1) (ha i)
    have hh := decoder_local_square_lower (p := a i ^ (k + 1)) hδ (hCompl i) (by omega)
    rw [hPowers, sub_mul, one_mul, map_sub] at hh
    exact hh
  have hWsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hW i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hWsum
  have hWsum' : -E₁ ≤ ∑ i, L (w i * G i) := by
    unfold E₁
    unfold e at hWsum
    linarith only [hWsum]
  have hC := mul_le_mul_of_nonneg_left hCard'
    (Nat.cast_nonneg (2 * k + 1) : (0 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ))
  have hC' : -E₂ ≤ ((2 * k + 1 : ℕ) : ℝ) * L (b * q ^ t) := by
    unfold E₂
    linarith only [hC]
  have hDropSum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hDrop i
  rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib] at hDropSum
  have hId := congrArg L (weightedTangent_identity w a (C m) q k hAvg)
  change L ((∑ i, w i * G i) + ((2 * k + 1 : ℕ) : MvPolynomial σ ℝ) * (b * q ^ t)) =
    L ((∑ i, w i * a i ^ t) - C m * q ^ t) at hId
  simp only [map_add, map_sub, map_sum, ← C_eq_natCast, C_mul', map_smul, smul_eq_mul] at hId
  apply (le_div_iff₀ hm).mpr
  rw [map_sum]
  change -(E₃) ≤ (∑ i, L (a i ^ t)) - ∑ i, L (w i * a i ^ t) at hDropSum
  linarith only [hId, hWsum', hC', hDropSum]

end ListDecoding.CertificateWeightedMoment
