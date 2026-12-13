module

public import ListDecoding.CertificateTraceIntegration

/-! A polynomial envelope for the exact local errors in the A.64 trace proof. -/

@[expose] public section

open MvPolynomial SoS
open scoped BigOperators

namespace ListDecoding.CertificateTraceBudget

variable {σ : Type*} {n : ℕ}

/-- The trace defect is at most the local slack times a fixed power of the
public coefficient envelope. The projected Gram defect may carry any
larger absolute exponent. -/
theorem traceDefect_le
    (q : MvPolynomial σ ℝ) (a : Fin n → MvPolynomial σ ℝ) (k C₀ : ℕ)
    {A m K δ c BT S eGram : ℝ}
    (hA : 2 ≤ A) (hm : 1 ≤ m) (hK₀ : 1 ≤ K) (hK : K ≤ A) (hδ : 0 ≤ δ)
    (hc₀ : 0 ≤ c) (hc : c ≤ δ * A ^ 2)
    (hN : (n : ℝ) ≤ A) (hR : (k : ℝ) + 1 ≤ A)
    (hBT₀ : 0 ≤ BT) (hBT : BT ≤ A ^ 5)
    (hS₀ : 0 ≤ S) (hS : S ≤ A ^ 5)
    (hq : coeffNorm1 q ≤ A ^ 5) (ha : ∀ i, coeffNorm1 (a i) ≤ A ^ 5)
    (hC₀ : 8 ≤ C₀) (heGram : eGram ≤ δ * A ^ (C₀ * (2 * k + 2))) :
    let t := 2 * k + 2
    let E₁ := (n : ℝ) * (4 * δ * ((k + 1 : ℕ) : ℝ) ^ 2 * BT ^ t)
    let E₂ := ((2 * k + 1 : ℕ) : ℝ) * c * coeffNorm1 (q ^ (k + 1)) ^ 2
    let E₃ := ∑ i, δ * coeffNorm1 (a i ^ (k + 1)) ^ 2
    let eMean := (eGram + E₁ + E₂ + E₃) / m
    let eCancel := (eMean + δ * coeffNorm1 (q ^ (k + 1) - C (K ^ (k + 1))) ^ 2) / K ^ (k + 1)
    let eRoot := δ * coeffNorm1 (q - C K) ^ 2 * ∑ j ∈ Finset.range k,
      ((k - j : ℕ) : ℝ) * K ^ (k - 1 - j) * S ^ j
    (eCancel + eRoot) / (((k : ℝ) + 1) * K ^ k) ≤ δ * A ^ ((C₀ + 2) * t) := by
  intro t E₁ E₂ E₃ eMean eCancel eRoot
  have hA₁ : 1 ≤ A := by linarith
  have hA₀ : 0 ≤ A := by positivity
  have hk₀ : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hr : ((k + 1 : ℕ) : ℝ) ≤ A := by simpa only [Nat.cast_add, Nat.cast_one] using hR
  let R := δ * A ^ (C₀ * t)
  have hR₀ : 0 ≤ R := by unfold R; positivity
  have grow {u v : ℕ} (h : u ≤ v) : δ * A ^ u ≤ δ * A ^ v :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA₁ h) hδ
  have h4 : (4 : ℝ) ≤ A ^ 2 := by nlinarith only [hA, sq_nonneg (A - 2)]
  have htwo : ((2 * k + 1 : ℕ) : ℝ) ≤ A ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hA hA₀
    push_cast
    nlinarith only [h, hR]
  have hNorm (p : MvPolynomial σ ℝ) (hp : coeffNorm1 p ≤ A ^ 5) :
      coeffNorm1 (p ^ (k + 1)) ^ 2 ≤ A ^ (5 * t) := by
    have h := pow_le_pow_left₀ (coeffNorm1_nonneg _) (coeffNorm1_pow_le_of_le hp (k + 1)) 2
    rw [← pow_mul, ← pow_mul, show (k + 1) * 2 = t by unfold t; omega] at h
    exact h
  have hE₁ : E₁ ≤ R := by
    unfold E₁ R
    have hBT' : BT ^ t ≤ A ^ (5 * t) := by
      simpa only [pow_mul] using pow_le_pow_left₀ hBT₀ hBT t
    calc
      _ ≤ A * (A ^ 2 * δ * A ^ 2 * A ^ (5 * t)) := by gcongr
      _ = δ * A ^ (5 * t + 5) := by rw [pow_add, show (5 : ℕ) = 1 + 2 + 2 by decide, pow_add, pow_add, pow_one]; ring
      _ ≤ _ := grow (by unfold t; nlinarith only [hC₀, Nat.zero_le k,
        Nat.mul_le_mul_right (2 * k + 2) hC₀])
  have hE₂ : E₂ ≤ R := by
    unfold E₂ R
    calc
      _ ≤ A ^ 2 * (δ * A ^ 2) * A ^ (5 * t) := by
        have h := hNorm q hq
        gcongr
      _ = δ * A ^ (5 * t + 4) := by rw [pow_add, show (4 : ℕ) = 2 + 2 by decide, pow_add]; ring
      _ ≤ _ := grow (by unfold t; nlinarith only [Nat.mul_le_mul_right (2 * k + 2) hC₀])
  have hE₃ : E₃ ≤ R := by
    unfold E₃ R
    calc
      _ ≤ ∑ _ : Fin n, δ * A ^ (5 * t) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hNorm (a i) (ha i)) hδ
      _ = (n : ℝ) * (δ * A ^ (5 * t)) := by simp [nsmul_eq_mul]
      _ ≤ A * (δ * A ^ (5 * t)) := by gcongr
      _ = δ * A ^ (5 * t + 1) := by rw [pow_add, pow_one]; ring
      _ ≤ _ := grow (by unfold t; nlinarith only [Nat.mul_le_mul_right (2 * k + 2) hC₀])
  have heMean : eMean ≤ 4 * R := by
    unfold eMean
    have hm₀ : 0 < m := by positivity
    apply (div_le_iff₀ hm₀).mpr
    have h := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4 * R)
    change eGram ≤ R at heGram
    linarith only [heGram, hE₁, hE₂, hE₃, h]
  have hRad : δ * coeffNorm1 (q ^ (k + 1) - C (K ^ (k + 1))) ^ 2 ≤ R := by
    have hK₀' : 0 ≤ K := by positivity
    have hterm : K ^ (k + 1) ≤ A ^ (5 * (k + 1)) :=
      (pow_le_pow_left₀ hK₀' hK _).trans (pow_le_pow_right₀ hA₁ (by omega))
    have hNorm' : coeffNorm1 (q ^ (k + 1) - C (K ^ (k + 1))) ≤ A ^ (5 * (k + 1) + 1) := by
      calc
        _ ≤ (A ^ 5) ^ (k + 1) + |K ^ (k + 1)| := by
          simpa only [coeffNorm1_C] using
            coeffNorm1_sub_le_of_le (coeffNorm1_pow_le_of_le hq (k + 1))
              (le_rfl : coeffNorm1 (C (K ^ (k + 1)) : MvPolynomial σ ℝ) ≤ _)
        _ ≤ A ^ (5 * (k + 1)) + A ^ (5 * (k + 1)) := by
          rw [← pow_mul, abs_of_nonneg (by positivity)]
          exact add_le_add le_rfl hterm
        _ ≤ _ := by rw [← two_mul, pow_succ']; gcongr
    calc
      _ ≤ δ * A ^ (5 * t + 2) := by
        have h := pow_le_pow_left₀ (coeffNorm1_nonneg _) hNorm' 2
        rw [← pow_mul, show (5 * (k + 1) + 1) * 2 = 5 * t + 2 by unfold t; omega] at h
        exact mul_le_mul_of_nonneg_left h hδ
      _ ≤ _ := grow (by unfold t; nlinarith only [Nat.mul_le_mul_right (2 * k + 2) hC₀])
  have heCancel : eCancel ≤ 5 * R := by
    unfold eCancel
    have hKpow : 1 ≤ K ^ (k + 1) := one_le_pow₀ hK₀
    apply (div_le_iff₀ (by positivity : 0 < K ^ (k + 1))).mpr
    have h := mul_le_mul_of_nonneg_left hKpow (by positivity : 0 ≤ 5 * R)
    linarith only [heMean, hRad, h]
  have heRoot : eRoot ≤ R := by
    let f (j : ℕ) := ((k - j : ℕ) : ℝ) * K ^ (k - 1 - j) * S ^ j
    have hSum : (∑ j ∈ Finset.range k, f j) ≤ A ^ (5 * k + 1) := by
      have hEach (j : ℕ) (hj : j ∈ Finset.range k) : f j ≤ A ^ (5 * k) := by
        have hkJ : j < k := Finset.mem_range.mp hj
        have hkj : ((k - j : ℕ) : ℝ) ≤ A :=
          (by exact_mod_cast Nat.sub_le k j : ((k - j : ℕ) : ℝ) ≤ k).trans (by linarith only [hR])
        have hpow : S ^ j ≤ A ^ (5 * j) := by simpa only [pow_mul] using pow_le_pow_left₀ hS₀ hS j
        unfold f
        calc
          _ ≤ A * A ^ (k - 1 - j) * A ^ (5 * j) := by gcongr
          _ = A ^ (1 + (k - 1 - j) + 5 * j) := by rw [pow_add, pow_add, pow_one]
          _ ≤ _ := pow_le_pow_right₀ hA₁ (by omega)
      calc
        _ ≤ ∑ _ ∈ Finset.range k, A ^ (5 * k) := Finset.sum_le_sum hEach
        _ = (k : ℝ) * A ^ (5 * k) := by simp [nsmul_eq_mul]
        _ ≤ A * A ^ (5 * k) := by gcongr; linarith only [hR]
        _ = _ := by rw [pow_succ']
    have hCoeff : coeffNorm1 (q - C K) ≤ A ^ 6 := by
      calc
        _ ≤ A ^ 5 + A := by
          apply coeffNorm1_sub_le_of_le hq
          simpa only [coeffNorm1_C, abs_of_nonneg (by positivity : 0 ≤ K)] using hK
        _ ≤ A ^ 5 + A ^ 5 := add_le_add le_rfl
          (by simpa only [pow_one] using pow_le_pow_right₀ hA₁ (show 1 ≤ 5 by decide))
        _ ≤ _ := by rw [← two_mul, show (6 : ℕ) = 1 + 5 by decide, pow_add, pow_one]; gcongr
    change δ * coeffNorm1 (q - C K) ^ 2 * (∑ j ∈ Finset.range k, f j) ≤ R
    calc
      _ ≤ δ * A ^ 12 * A ^ (5 * k + 1) := by
        have h := pow_le_pow_left₀ (coeffNorm1_nonneg _) hCoeff 2
        rw [← pow_mul] at h
        gcongr
      _ = δ * A ^ (5 * k + 13) := by rw [mul_assoc, ← pow_add]; congr 2; omega
      _ ≤ _ := grow (by unfold t; nlinarith only [Nat.mul_le_mul_right (2 * k + 2) hC₀])
  have hDenom : 1 ≤ ((k : ℝ) + 1) * K ^ k := by
    calc
      _ = (1 : ℝ) * 1 := by simp
      _ ≤ _ := mul_le_mul (by linarith only [hk₀]) (one_le_pow₀ hK₀) zero_le_one (by positivity)
  have hRight : 6 * R ≤ δ * A ^ ((C₀ + 2) * t) := by
    have h8 : (8 : ℝ) ≤ A ^ 3 := by
      simpa only [show (2 : ℝ) ^ (3 : ℕ) = 8 by norm_num] using
        pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hA 3
    calc
      _ ≤ A ^ 3 * R := mul_le_mul_of_nonneg_right (by linarith only [h8]) hR₀
      _ = δ * A ^ (C₀ * t + 3) := by unfold R; rw [pow_add]; ring
      _ ≤ _ := grow (by unfold t; rw [Nat.add_mul]; omega)
  apply le_trans _ hRight
  apply (div_le_iff₀ (by positivity : 0 < ((k : ℝ) + 1) * K ^ k)).mpr
  have h := mul_le_mul_of_nonneg_left hDenom (by positivity : 0 ≤ 6 * R)
  linarith only [heCancel, heRoot, h]

/-- The A.64 residual trace bound in terms of the certificate slack and a
public coefficient envelope for the local rows and moment Gram equation. -/
theorem residualTrace_le {d D : ℕ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {δ c m K B A : ℝ} (k C₀ : ℕ)
    (hA : 2 ≤ A) (hN : (n : ℝ) ≤ A) (hd : (d : ℝ) ≤ A) (hr : (k : ℝ) + 1 ≤ A)
    (hm : 1 ≤ m) (hK₀ : 1 ≤ K) (hK : K ≤ A) (hB₀ : 0 ≤ B) (hB : B ≤ A)
    (hδ : 0 ≤ δ) (hc₀ : 0 ≤ c) (hc : c ≤ δ * A ^ 2)
    (hC₀ : 8 ≤ C₀) (hOne : L 1 = 1)
    (w : Fin n → MvPolynomial σ ℝ) (z : Fin n → Fin d → MvPolynomial σ ℝ)
    (hw : ∀ i, (w i).totalDegree ≤ 1) (hw₁ : ∀ i, coeffNorm1 (w i) ≤ 1)
    (hz : ∀ i j, (z i j).totalDegree ≤ 1) (hz₁ : ∀ i j, coeffNorm1 (z i j) ≤ B)
    (hD : 1 + (2 * k + 2) * 4 ≤ D) (hpos : LocalCertificate L D 1 δ)
    (hCard : LocalCertificate L D (C m - ∑ i, w i) c)
    (hSelect : ∀ i, LocalCertificate L D (w i) δ)
    (hCompl : ∀ i, LocalCertificate L D (1 - w i) δ)
    (hGram : let p := CertificateTraceIntegration.residualVector w z m
      let q := ∑ j, p j ^ 2
      L (∑ i, CertificateTraceIntegration.residualTests z p i ^ (2 * k + 2)) ≤
        m * K ^ (k + 1) * L (q ^ (k + 1)) + δ * A ^ (C₀ * (2 * k + 2))) :
    L (∑ i, CertificateTraceIntegration.residualVector w z m i ^ 2) ≤
      K + δ * A ^ ((C₀ + 2) * (2 * k + 2)) := by
  let p := CertificateTraceIntegration.residualVector w z m
  let q := ∑ j, p j ^ 2
  let a := CertificateTraceIntegration.residualTests z p
  let BX := ((n : ℝ) / m) * B
  let S := (d : ℝ) * BX ^ 2
  let BT := max ((d : ℝ) * (B * BX)) S
  have hm₀ : 0 < m := by positivity
  have hK₀' : 0 < K := by positivity
  have hA₀ : 0 ≤ A := by positivity
  have hA₁ : 1 ≤ A := by linarith
  have hBX₀ : 0 ≤ BX := by unfold BX; positivity
  have hS₀ : 0 ≤ S := by unfold S; positivity
  have hBT₀ : 0 ≤ BT := le_max_of_le_right hS₀
  have hBX : BX ≤ A ^ 2 := by
    unfold BX
    rw [pow_two]
    exact mul_le_mul ((div_le_self (Nat.cast_nonneg n) hm).trans hN) hB hB₀ hA₀
  have hS : S ≤ A ^ 5 := by
    unfold S
    calc
      _ ≤ A * (A ^ 2) ^ 2 := by gcongr
      _ = _ := by ring
  have hT : (d : ℝ) * (B * BX) ≤ A ^ 5 := by
    calc
      _ ≤ A * (A * A ^ 2) := by gcongr
      _ = A ^ 4 := by ring
      _ ≤ _ := pow_le_pow_right₀ hA₁ (by decide)
  have hBT : BT ≤ A ^ 5 := max_le hT hS
  have hpB (j : Fin d) : coeffNorm1 (p j) ≤ BX := by
    unfold p CertificateTraceIntegration.residualVector BX
    rw [coeffNorm1_C_mul, abs_of_nonneg (by positivity)]
    calc
      _ ≤ m⁻¹ * ((n : ℝ) * B) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [Finset.card_univ, Fintype.card_fin] using
          (coeffNorm1_sum_le_card_mul Finset.univ (fun i => w i * z i j) (fun i _ => by
            simpa only [one_mul] using coeffNorm1_mul_le_of_le (hw₁ i) (hz₁ i j)))
      _ = _ := by ring
  have hq : coeffNorm1 q ≤ A ^ 5 := by
    apply le_trans _ hS
    simpa only [q, S, Finset.card_univ, Fintype.card_fin] using
      coeffNorm1_sum_le_card_mul Finset.univ (fun j => p j ^ 2)
        (fun j _ => coeffNorm1_pow_le_of_le (hpB j) 2)
  have ha (i : Fin n) : coeffNorm1 (a i) ≤ A ^ 5 := by
    apply le_trans _ hT
    simpa only [a, CertificateTraceIntegration.residualTests, Finset.card_univ, Fintype.card_fin] using
      coeffNorm1_sum_le_card_mul Finset.univ (fun j => z i j * p j)
        (fun j _ => coeffNorm1_mul_le_of_le (hz₁ i j) (hpB j))
  have hTrace := CertificateTraceIntegration.residualTrace_of_projectedMoment
    hδ hc₀ hm₀ hK₀' hOne w z k hw hw₁ hz hz₁ hD hpos hCard hSelect hCompl hGram
  exact hTrace.trans (add_le_add le_rfl (traceDefect_le q a k C₀ hA hm hK₀ hK hδ hc₀ hc
    hN hr hBT₀ hBT hS₀ hS hq ha hC₀ le_rfl))

end ListDecoding.CertificateTraceBudget
