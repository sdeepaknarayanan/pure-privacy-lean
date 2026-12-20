module

public import ListDecoding.DecoderMomentTransfer

/-! The cardinality and agreement part of the approximate moment decomposition. -/

@[expose] public section

open MvPolynomial SoS
open scoped BigOperators

namespace ListDecoding.CertificateVariance

variable {σ : Type*} {n D : ℕ}

/-- A square of the empirical count dominates the squared lower cardinality
after evaluation, with one ordinary square and one localized square. -/
theorem squaredCardinality_of_local {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    {δ c k : ℝ} (hδ : 0 ≤ δ) (hc : 0 ≤ c) (hk : 0 ≤ k) (hD : 4 ≤ D)
    (S y : MvPolynomial σ ℝ) (hS : S.totalDegree ≤ 1) (hy : y.totalDegree ≤ 1)
    (hpos : LocalCertificate L D 1 δ)
    (hCard : LocalCertificate L D (S - C k) c) :
    k ^ 2 * L (y ^ 2) ≤ L ((S * y) ^ 2) +
      δ * coeffNorm1 ((S - C k) * y) ^ 2 + 2 * k * c * coeffNorm1 y ^ 2 := by
  let g := S - C k
  have hg : g.totalDegree ≤ 1 := (totalDegree_sub _ _).trans (max_le hS (by simp))
  have hgY := totalDegree_mul g y
  have hsq := decoder_local_square_lower (p := g * y) hδ hpos (by
    simp only [totalDegree_one]
    omega)
  rw [one_mul] at hsq
  have hcard := decoder_local_square_lower (g := g) (p := y) hc hCard (by omega)
  have hlin (r : ℝ) (p : MvPolynomial σ ℝ) : L (C r * p) = r * L p := by
    rw [C_mul', map_smul, smul_eq_mul]
  have hPoly : (S * y) ^ 2 - C (k ^ 2) * y ^ 2 =
      (g * y) ^ 2 + C (2 * k) * (g * y ^ 2) := by
    unfold g
    rw [map_pow, map_mul, map_ofNat]
    ring
  have hEval := congrArg L hPoly
  simp only [map_sub, map_add, hlin] at hEval
  have hCard' := mul_le_mul_of_nonneg_left hcard (by positivity : 0 ≤ 2 * k)
  change k ^ 2 * L (y ^ 2) ≤ L ((S * y) ^ 2) + δ * coeffNorm1 (g * y) ^ 2 +
    2 * k * c * coeffNorm1 y ^ 2
  linarith only [hEval, hsq, hCard']

/-- The directional mean-moment decomposition before applying PSD repair,
with the sample count, residual vector and weighted data left unscaled. -/
theorem momentDecomposition_of_local {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    {δ c k : ℝ} (hδ : 0 ≤ δ) (hc : 0 ≤ c) (hk : 0 ≤ k) (hD : 6 ≤ D)
    (w Y : Fin n → MvPolynomial σ ℝ) (y : MvPolynomial σ ℝ) (a : Fin n → ℝ)
    (hw : ∀ i, (w i).totalDegree ≤ 1) (hY : ∀ i, (Y i).totalDegree ≤ 1) (hy : y.totalDegree ≤ 1)
    (hpos : LocalCertificate L D 1 δ)
    (hCard : LocalCertificate L D ((∑ i, w i) - C k) c)
    (hAgree : ∀ i, LocalCertificate L D (w i * (Y i - C (a i))) δ)
    (hAgree' : ∀ i, LocalCertificate L D (-(w i * (Y i - C (a i)))) δ) :
    let S := ∑ i, w i
    let u := S * y
    let ξ := ∑ i, w i * (y - Y i)
    let b := ∑ i, w i * C (a i)
    let E := δ * (coeffNorm1 ((S - C k) * y) ^ 2 +
      (n : ℝ) * (coeffNorm1 (u + (ξ + b)) ^ 2 + 1) + coeffNorm1 (ξ - b) ^ 2) +
      2 * k * c * coeffNorm1 y ^ 2
    k ^ 2 * L (y ^ 2) ≤ 2 * L (ξ ^ 2) + 2 * L (b ^ 2) + E := by
  intro S u ξ b E
  have hS : S.totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro i _
    exact hw i
  have hU : u.totalDegree ≤ 2 := (totalDegree_mul _ _).trans (by omega)
  have hXi : ξ.totalDegree ≤ 2 := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans
      (add_le_add (hw i) ((totalDegree_sub _ _).trans (max_le hy (hY i))))
  have hB : b.totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, add_zero] using hw i)
  let q := u + (ξ + b)
  have hQ : q.totalDegree ≤ 2 := (totalDegree_add _ _).trans
    (max_le hU ((totalDegree_add _ _).trans (max_le hXi (hB.trans (by decide)))))
  have hEach (i : Fin n) :
      |L ((w i * (Y i - C (a i))) * q)| ≤ δ * (coeffNorm1 q ^ 2 + 1) := by
    have hG : (w i * (Y i - C (a i))).totalDegree ≤ 2 :=
      (totalDegree_mul _ _).trans (add_le_add (hw i) ((totalDegree_sub _ _).trans
        (max_le (hY i) (by simp))))
    exact decoder_local_eq_mul_abs hδ (hAgree i) (hAgree' i) (by omega)
  have hId : u ^ 2 - (ξ + b) ^ 2 = ∑ i, (w i * (Y i - C (a i))) * q := by
    have hDiff : u - (ξ + b) = ∑ i, w i * (Y i - C (a i)) := by
      unfold u S ξ b
      simp only [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [← Finset.sum_mul, ← hDiff]
    unfold q
    ring
  have hDiff : L (u ^ 2) - L ((ξ + b) ^ 2) ≤ (n : ℝ) * (δ * (coeffNorm1 q ^ 2 + 1)) := by
    rw [← map_sub, hId, map_sum]
    calc
      _ ≤ ∑ i : Fin n, δ * (coeffNorm1 q ^ 2 + 1) :=
        Finset.sum_le_sum fun i _ => (abs_le.mp (hEach i)).2
      _ = _ := by simp [nsmul_eq_mul]
  have hSub : (ξ - b).totalDegree ≤ 2 :=
    (totalDegree_sub _ _).trans (max_le hXi (hB.trans (by decide)))
  have hTri := decoder_local_square_lower (p := ξ - b) hδ hpos
    (by simp only [totalDegree_one]; omega)
  have hId' : (ξ - b) ^ 2 = (ξ ^ 2 + ξ ^ 2) + (b ^ 2 + b ^ 2) - (ξ + b) ^ 2 := by ring
  rw [one_mul, hId'] at hTri
  simp only [map_sub, map_add] at hTri
  have hCount := squaredCardinality_of_local hδ hc hk (by omega) S y hS hy hpos hCard
  unfold E
  change k ^ 2 * L (y ^ 2) ≤ 2 * L (ξ ^ 2) + 2 * L (b ^ 2) +
    (δ * (coeffNorm1 ((S - C k) * y) ^ 2 +
      (n : ℝ) * (coeffNorm1 q ^ 2 + 1) + coeffNorm1 (ξ - b) ^ 2) +
      2 * k * c * coeffNorm1 y ^ 2)
  linarith only [hCount, hDiff, hTri]

end ListDecoding.CertificateVariance
