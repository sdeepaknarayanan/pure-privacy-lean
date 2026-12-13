module

public import ListDecoding.DecoderTriangle
public import Mathlib.Algebra.Ring.GeomSum

/-! The high-moment numerator in the approximate certificate bias calculation. -/

@[expose] public section

open MvPolynomial SoS
open scoped BigOperators

namespace ListDecoding.CertificateBiasMoment

variable {σ : Type*}

/-- The multiplier converting a difference of linear polynomials into a
difference of powers in the agreement equation. -/
noncomputable def powerDifferenceMultiplier (x y : MvPolynomial σ ℝ) (t : ℕ) :
    MvPolynomial σ ℝ := ∑ i ∈ Finset.range t, x ^ i * y ^ (t - 1 - i)

theorem powerDifferenceMultiplier_degree {x y : MvPolynomial σ ℝ}
    (hx : x.totalDegree ≤ 1) (hy : y.totalDegree ≤ 1) (t : ℕ) :
    (powerDifferenceMultiplier x y t).totalDegree ≤ t - 1 := by
  unfold powerDifferenceMultiplier
  apply totalDegree_finsetSum_le
  intro i hi
  have hi' := Finset.mem_range.mp hi
  apply (totalDegree_mul _ _).trans
  have h₁ := totalDegree_pow_le_of_le i hx
  have h₂ := totalDegree_pow_le_of_le (t - 1 - i) hy
  omega

/-- Apply a paired agreement row at the multiplier for the difference of
the two directional powers. -/
theorem powerDifference_eval_abs {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {D t : ℕ}
    {δ : ℝ} (hδ : 0 ≤ δ) (hD : 2 * t ≤ D) (ht : 1 ≤ t)
    (w x y : MvPolynomial σ ℝ)
    (hw : w.totalDegree ≤ 1) (hx : x.totalDegree ≤ 1) (hy : y.totalDegree ≤ 1)
    (hPos : LocalCertificate L D (w * (x - y)) δ)
    (hNeg : LocalCertificate L D (-(w * (x - y))) δ) :
    |L (w * x ^ t) - L (w * y ^ t)| ≤
      δ * (coeffNorm1 (powerDifferenceMultiplier x y t) ^ 2 + 1) := by
  let q := powerDifferenceMultiplier x y t
  have hg : (w * (x - y)).totalDegree ≤ 2 :=
    (totalDegree_mul _ _).trans (add_le_add hw ((totalDegree_sub _ _).trans (max_le hx hy)))
  have hq := powerDifferenceMultiplier_degree hx hy t
  have hResidual := decoder_local_eq_mul_abs (p := q) hδ hPos hNeg (by
    change
    (w * (x - y)).totalDegree + 2 * (powerDifferenceMultiplier x y t).totalDegree ≤ D
    omega)
  have hId : (w * (x - y)) * q = w * x ^ t - w * y ^ t := by
    unfold q powerDifferenceMultiplier
    rw [mul_assoc, mul_comm (x - y), geom_sum₂_mul, mul_sub]
  rw [hId, map_sub] at hResidual
  exact hResidual

/-- A single selected sample contributes to the A.64 high-moment numerator.
The three displayed defects come from the agreement row, the even-power
triangle certificate, and dropping the selector in each summand. -/
theorem localBiasMoment {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {D k : ℕ}
    {δ B a a₀ : ℝ} (hδ : 0 ≤ δ) (hD : 2 * (2 * k + 2) ≤ D)
    (hOne : L 1 = 1) (w y z : MvPolynomial σ ℝ)
    (hw : w.totalDegree ≤ 1) (hy : y.totalDegree ≤ 1) (hz : z.totalDegree ≤ 1)
    (hzB : coeffNorm1 z ≤ B) (haB : |a - a₀| ≤ B)
    (hSelect : LocalCertificate L D w δ)
    (hCompl : LocalCertificate L D (1 - w) δ)
    (hAgree : LocalCertificate L D (w * (z + y - C a)) δ)
    (hAgree' : LocalCertificate L D (-(w * (z + y - C a))) δ) :
    let t := 2 * k + 2
    let x := y - C a₀
    let q := C (a - a₀) - z
    L (w * x ^ t) ≤ (2 : ℝ) ^ (2 * k + 1) * ((a - a₀) ^ t + L (z ^ t)) +
      δ * (coeffNorm1 (powerDifferenceMultiplier x q t) ^ 2 + 1) +
      δ * (2 : ℝ) ^ (4 * (k + 1)) * B ^ t +
      (2 : ℝ) ^ (2 * k + 1) * δ * ((a - a₀) ^ t + coeffNorm1 (z ^ (k + 1)) ^ 2) := by
  intro t x q
  let b : MvPolynomial σ ℝ := C (a - a₀)
  have hx : x.totalDegree ≤ 1 := (totalDegree_sub _ _).trans (max_le hy (by simp))
  have hq : q.totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (by simp only [totalDegree_C, zero_le]) hz)
  have heq : w * (x - q) = w * (z + y - C a) := by
    unfold x q
    rw [map_sub]
    ring
  have hAgr := powerDifference_eval_abs hδ (t := t) hD (by dsimp only [t]; omega)
    w x q hw hx hq (heq ▸ hAgree) ((congrArg Neg.neg heq) ▸ hAgree')
  let F := L.comp (LinearMap.mulLeft ℝ w)
  have hF (p : MvPolynomial σ ℝ) : F p = L (w * p) := rfl
  have hTriangle := decoder_approximate_triangle F b (-z) k 1
    (by unfold b; simp only [totalDegree_C, zero_le])
    (by simpa only [totalDegree_neg] using hz)
    (by simpa only [b, coeffNorm1_C] using haB)
    (by simpa only [coeffNorm1_neg] using hzB) hδ (by
      intro p hp
      rw [hF]
      apply decoder_local_square_lower hδ hSelect
      omega)
  have hbEval : L (w * b ^ t) = (a - a₀) ^ t * L w := by
    unfold b
    rw [← map_pow, mul_comm, C_mul', map_smul, smul_eq_mul]
  have hzNeg : (-z) ^ t = z ^ t := by
    unfold t
    have hEven : Even (2 * k + 2) := ⟨k + 1, by omega⟩
    exact hEven.neg_pow z
  have hBq : b + -z = q := sub_eq_add_neg _ _ |>.symm
  change F ((b + -z) ^ t) ≤ (2 : ℝ) ^ (2 * k + 1) * (F (b ^ t) + F ((-z) ^ t)) +
    δ * (2 : ℝ) ^ (4 * (k + 1)) * B ^ t at hTriangle
  rw [hBq, hzNeg, hF, hF, hF, hbEval] at hTriangle
  have hComplDeg : (1 - w).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (by simp) hw)
  have hp := totalDegree_pow_le_of_le (k + 1) hz
  have hDropZ := decoder_local_square_lower (p := z ^ (k + 1)) hδ hCompl (by omega)
  have hEven : (z ^ (k + 1)) ^ 2 = z ^ t := by rw [← pow_mul]; congr 1; dsimp only [t]; omega
  rw [sub_mul, one_mul, map_sub, hEven] at hDropZ
  have hDrop1 := decoder_local_square_lower (p := 1) hδ hCompl (by simp only [totalDegree_one]; omega)
  simp only [one_pow, coeffNorm1_one, mul_one, map_sub, hOne] at hDrop1
  have hPow₀ : 0 ≤ (a - a₀) ^ t :=
    Even.pow_nonneg ⟨k + 1, by dsimp only [t]; omega⟩ _
  have hDropA := mul_le_mul_of_nonneg_left
    (show L w ≤ 1 + δ by linarith only [hDrop1]) hPow₀
  have hDrop : (a - a₀) ^ t * L w + L (w * z ^ t) ≤
      (a - a₀) ^ t + L (z ^ t) + δ * ((a - a₀) ^ t + coeffNorm1 (z ^ (k + 1)) ^ 2) := by
    nlinarith only [hDropA, hDropZ]
  have hMon := mul_le_mul_of_nonneg_left hDrop (by positivity : 0 ≤ (2 : ℝ) ^ (2 * k + 1))
  ring_nf at hTriangle hMon ⊢
  linarith only [(abs_le.mp hAgr).2, hTriangle, hMon]

/-- Combine the selected sample estimates into the unnormalized numerator.
The omitted indices cost their explicit square-positivity defects. -/
theorem biasMoment_numerator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (I : Finset ι) (hI : 0 < I.card)
    (w : ι → σ) (z : ι → MvPolynomial σ ℝ) (x : MvPolynomial σ ℝ)
    (b error : ι → ℝ) {D k : ℕ} {K δ : ℝ} (hD : 2 * k + 2 ≤ D) (hδ : 0 ≤ δ)
    (hz : ∀ i, (z i).totalDegree ≤ 1)
    (hpos : LocalCertificate L D 1 δ)
    (hOutside : L (∑ i, z i ^ (2 * k + 2)) ≤ (I.card : ℝ) * K)
    (hData : (∑ i ∈ I, b i ^ (2 * k + 2)) ≤ (I.card : ℝ) * K)
    (hRows : ∀ i ∈ I, L (X (w i) * x ^ (2 * k + 2)) ≤
      (2 : ℝ) ^ (2 * k + 1) * (b i ^ (2 * k + 2) + L (z i ^ (2 * k + 2))) + error i) :
    L ((∑ i ∈ I, X (w i)) * x ^ (2 * k + 2)) / (I.card : ℝ) ≤ (2 : ℝ) ^ (2 * k + 2) * K +
      ((∑ i ∈ I, error i) +
        (2 : ℝ) ^ (2 * k + 1) * ∑ i ∈ Iᶜ, δ * coeffNorm1 (z i ^ (k + 1)) ^ 2) / (I.card : ℝ) := by
  classical
  let t := 2 * k + 2
  let c := (2 : ℝ) ^ (2 * k + 1)
  let eOut := ∑ i ∈ Iᶜ, δ * coeffNorm1 (z i ^ (k + 1)) ^ 2
  have hSquare (i : ι) : (z i ^ (k + 1)) ^ 2 = z i ^ t := by
    rw [← pow_mul]
    congr 1
    dsimp only [t]
    omega
  have hExtra : -eOut ≤ ∑ i ∈ Iᶜ, L (z i ^ t) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hp := totalDegree_pow_le_of_le (k + 1) (hz i)
    have h := decoder_local_square_lower (p := z i ^ (k + 1)) hδ hpos
      (by simp only [totalDegree_one]; omega)
    simpa only [hSquare, one_mul] using h
  have hSum : (∑ i ∈ Iᶜ, L (z i ^ t)) + ∑ i ∈ I, L (z i ^ t) ≤ (I.card : ℝ) * K := by
    rw [Finset.sum_compl_add_sum, ← map_sum]
    exact hOutside
  have hPosC : 0 ≤ c := by unfold c; positivity
  have hAllMom : (∑ i ∈ I, b i ^ t) + ∑ i ∈ I, L (z i ^ t) ≤ 2 * ((I.card : ℝ) * K) + eOut := by
    change (∑ i ∈ I, b i ^ t) ≤ (I.card : ℝ) * K at hData
    linarith only [hData, hSum, hExtra]
  have hTotal :
      L ((∑ i ∈ I, X (w i)) * x ^ t) ≤ c * ((∑ i ∈ I, b i ^ t) + ∑ i ∈ I, L (z i ^ t)) +
        ∑ i ∈ I, error i := by
    have h := Finset.sum_le_sum (s := I) hRows
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    rw [Finset.sum_mul, map_sum]
    exact h
  have hEnd := hTotal.trans (add_le_add (mul_le_mul_of_nonneg_left hAllMom hPosC) le_rfl)
  have hm : 0 < (I.card : ℝ) := by exact_mod_cast hI
  change L ((∑ i ∈ I, X (w i)) * x ^ t) / (I.card : ℝ) ≤
    (2 : ℝ) ^ t * K + ((∑ i ∈ I, error i) + c * eOut) / (I.card : ℝ)
  have hCoeff : (2 : ℝ) ^ t = 2 * c := by
    unfold t c
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ, mul_comm]
  apply (div_le_iff₀ hm).mpr
  rw [add_mul, div_mul_cancel₀ _ hm.ne', hCoeff]
  linarith only [hEnd]

end ListDecoding.CertificateBiasMoment
