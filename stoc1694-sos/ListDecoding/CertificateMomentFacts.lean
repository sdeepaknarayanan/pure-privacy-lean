module

public import ListDecoding.DecoderMomentTransfer
public import ListDecoding.LocalizingMatrix
public import ListDecoding.PSDRepair

/-! Local certificate residuals in the second moment arguments of Lemma A.62. -/

@[expose] public section

open Matrix MvPolynomial SoS MaxCut
open scoped BigOperators

namespace ListDecoding.CertificateMomentFacts

variable {σ : Type*} {n D : ℕ}

/-- The selector second moment read from the functional. -/
noncomputable def weightMoment (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (w : Fin n → σ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => L (X (w i) * X (w j))

theorem weightMoment_isSymm (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (w : Fin n → σ) :
    (weightMoment L w).IsSymm := by
  ext i j
  change L (X (w j) * X (w i)) = L (X (w i) * X (w j))
  rw [mul_comm]

/-- Item one of the four facts about W, with the original local matrix slack. -/
theorem weightMoment_quad_lower (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (w : Fin n → σ)
    (hw : Function.Injective w) {δ : ℝ} (hD : 2 ≤ D)
    (hpos : LocalCertificate L D 1 δ) (x : Fin n → ℝ) :
    -(δ * (x ⬝ᵥ x)) ≤ PSDRepair.quad (weightMoment L w) x := by
  let m : Fin n → σ →₀ ℕ := fun i => Finsupp.single (w i) 1
  have hm : Function.Injective m := fun _ _ h => hw (Finsupp.single_left_injective (by decide) h)
  have hForm : weightMoment L w = localizingMatrix m L 1 := by
    ext i j
    change L (X (w i) * X (w j)) = L (1 * (X (w i) * X (w j)))
    rw [one_mul]
  have hdegree : (basisPolynomial m x).totalDegree ≤ 1 := by
    unfold basisPolynomial
    apply totalDegree_finsetSum_le
    intro i _
    apply (totalDegree_C_mul_le _ _).trans
    change (X (w i) : MvPolynomial σ ℝ).totalDegree ≤ 1
    simp
  have h := hpos (basisPolynomial m x) (by simp only [totalDegree_one]; omega)
  rw [one_mul, coeffNorm_basisPolynomial m hm] at h
  rw [hForm, PSDRepair.quad, localizingMatrix_form, one_mul, PSDRepair.dot_self_eq_sum]
  exact h

/-- Item two, obtained by replacing a pair of selector variables by their square. -/
theorem weightMoment_entry_lower (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (w : Fin n → σ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hD : 4 ≤ D)
    (hpos : LocalCertificate L D 1 δ)
    (hBool : ∀ i, LocalCertificate L D (X (w i) ^ 2 - X (w i)) δ)
    (hBool' : ∀ i, LocalCertificate L D (-(X (w i) ^ 2 - X (w i))) δ)
    (i j : Fin n) : -(25 * δ) ≤ weightMoment L w i j := by
  simpa only [coeffNorm1_one, one_pow, mul_one, weightMoment] using
    (decoder_local_bool_product_sq_lower (u := X (w i)) (v := X (w j)) (p := 1) hδ
      hpos (hBool i) (hBool' i) (hBool j) (hBool' j)
      (by simp) (by simp) (by simp [coeffNorm1_X]) (by simp [coeffNorm1_X])
      (by simpa only [totalDegree_one, mul_zero, add_zero] using hD))

/-- The lower cardinality row, as a polynomial in the selectors. -/
noncomputable def lowerCardinality (w : Fin n → σ) (k : ℝ) : MvPolynomial σ ℝ :=
    (∑ i, X (w i)) - C k

theorem lowerCardinality_degree (w : Fin n → σ) (k : ℝ) :
    (lowerCardinality w k).totalDegree ≤ 1 := by
  apply (totalDegree_sub _ _).trans
  apply max_le _ (by simp)
  apply totalDegree_finsetSum_le
  intro i _
  simp

/-- Item three. The local cardinality slack and the Boolean replacement error
are kept separate in the bound. -/
theorem weightMoment_cardinality (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (w : Fin n → σ)
    {δ c k : ℝ} (hδ : 0 ≤ δ) (hc : 0 ≤ c) (hD : 4 ≤ D)
    (hCard : LocalCertificate L D (lowerCardinality w k) c)
    (i : Fin n)
    (hBool : LocalCertificate L D (X (w i) ^ 2 - X (w i)) δ)
    (hBool' : LocalCertificate L D (-(X (w i) ^ 2 - X (w i))) δ) :
    k * weightMoment L w i i - (c + δ * ((n : ℝ) ^ 2 + 1)) ≤
      PSDRepair.rowSum (weightMoment L w) i := by
  let g := lowerCardinality w k
  let p : MvPolynomial σ ℝ := X (w i)
  have hgd : g.totalDegree ≤ 1 := lowerCardinality_degree w k
  have hpd : p.totalDegree ≤ 1 := by simp [p]
  let q : MvPolynomial σ ℝ := ∑ j, X (w j)
  have hqd : q.totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro j _
    simp
  have hbd : (p ^ 2 - p).totalDegree ≤ 2 :=
    (totalDegree_sub _ _).trans (max_le (by simpa using totalDegree_pow_le_of_le 2 hpd) (by omega))
  have hp : coeffNorm1 p ^ 2 ≤ 1 := by
    simp [p, coeffNorm1_X]
  have hcard := decoder_local_square_lower (p := p) (g := g) hc hCard (by omega)
  have hp' := mul_le_mul_of_nonneg_left hp hc
  have hb := decoder_local_eq_mul_abs (p := q) hδ hBool hBool' (by
    change (p ^ 2 - p).totalDegree + 2 * q.totalDegree ≤ D
    omega)
  have hId : g * p ^ 2 = p * q - C k * p ^ 2 + (p ^ 2 - p) * q := by
    change (q - C k) * p ^ 2 = _
    ring
  change -(c * coeffNorm1 p ^ 2) ≤ L (g * p ^ 2) at hcard
  rw [hId, map_add, map_sub, C_mul', map_smul, smul_eq_mul] at hcard
  have hrow : L (p * q) = PSDRepair.rowSum (weightMoment L w) i := by
    simp only [q, Finset.mul_sum, map_sum, PSDRepair.rowSum, weightMoment, p]
  have hdiag : L (p ^ 2) = weightMoment L w i i := by
    simp only [p, pow_two, weightMoment]
  rw [hrow, hdiag] at hcard
  have hNorm : coeffNorm1 q ≤ n := by
    unfold q
    simpa using (coeffNorm1_sum_le Finset.univ fun j => (X (w j) : MvPolynomial σ ℝ))
  have hErr := mul_le_mul_of_nonneg_left
    (add_le_add_right (pow_le_pow_left₀ (coeffNorm1_nonneg _) hNorm 2) 1) hδ
  linarith only [hcard, hp', (abs_le.mp hb).2, hErr]

/-- Algebraic pairwise variance before applying the local upper-cardinality,
Booleanity and covariance rows. -/
theorem weightMoment_pairVariance_identity {S : Type*} [CommRing S]
    (w z : Fin n → S) :
    (∑ i, ∑ j, w i * w j * (z i - z j) ^ 2) =
      2 * ((∑ j, w j) * ∑ i, w i * z i ^ 2) - 2 * (∑ i, w i * z i) ^ 2 := by
  have hterm (i j : Fin n) : w i * w j * (z i - z j) ^ 2 =
      (w i * z i ^ 2) * w j + w i * (w j * z j ^ 2) -
        2 * ((w i * z i) * (w j * z j)) := by ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, pow_two]
  ring

/-- An arbitrary directional combination of paired equation rows. This applies
to both the agreement equations and the entrywise covariance Gram equations. -/
theorem weightedEquation_sq_abs {ι : Type*} [Fintype ι]
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {δ : ℝ} (g : ι → MvPolynomial σ ℝ)
    (v : ι → ℝ) (p : MvPolynomial σ ℝ)
    (hPos : ∀ i, LocalCertificate L D (g i) δ)
    (hNeg : ∀ i, LocalCertificate L D (-g i) δ)
    (hD : ∀ i, (g i).totalDegree + 2 * p.totalDegree ≤ D) :
    |L ((∑ i, C (v i) * g i) * p ^ 2)| ≤
      δ * (∑ i, |v i|) * coeffNorm p ^ 2 := by
  have hAbs (i : ι) : |L (g i * p ^ 2)| ≤ δ * coeffNorm p ^ 2 := by
    have h₁ := hPos i p (hD i)
    have h₂ := hNeg i p (by simpa only [totalDegree_neg] using hD i)
    rw [neg_mul, map_neg] at h₂
    exact abs_le.mpr ⟨h₁, by linarith only [h₂]⟩
  rw [Finset.sum_mul, map_sum]
  simp_rw [mul_assoc, C_mul', map_smul, smul_eq_mul]
  calc
    _ ≤ ∑ i, |v i * L (g i * p ^ 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |v i| * (δ * coeffNorm p ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hAbs i) (abs_nonneg _)
    _ = (∑ i, |v i|) * (δ * coeffNorm p ^ 2) := (Finset.sum_mul _ _ _).symm
    _ = _ := by ring

/-- When the directional polynomial retains the row degree, the directional
combination is again a pair of local certificate rows. -/
theorem weightedEquation_localCertificate {ι : Type*} [Fintype ι]
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {δ : ℝ} (g : ι → MvPolynomial σ ℝ) (v : ι → ℝ)
    (hPos : ∀ i, LocalCertificate L D (g i) δ)
    (hNeg : ∀ i, LocalCertificate L D (-g i) δ)
    (hDeg : ∀ i, (g i).totalDegree ≤ (∑ j, C (v j) * g j).totalDegree) :
    LocalCertificate L D (∑ i, C (v i) * g i) (δ * ∑ i, |v i|) ∧
      LocalCertificate L D (-(∑ i, C (v i) * g i)) (δ * ∑ i, |v i|) := by
  constructor
  · intro p hp
    exact (abs_le.mp (weightedEquation_sq_abs g v p hPos hNeg
      (fun i => (add_le_add (hDeg i) le_rfl).trans hp))).1
  · intro p hp
    rw [totalDegree_neg] at hp
    rw [neg_mul, map_neg]
    have h := (abs_le.mp (weightedEquation_sq_abs g v p hPos hNeg
      (fun i => (add_le_add (hDeg i) le_rfl).trans hp))).2
    linarith only [h]

/-- Replacing a pair of data values by the two witness values incurs two
polarized agreement residuals. The common polynomial mean cancels. -/
theorem pair_agreement_residual {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    {δ a b : ℝ} (hδ : 0 ≤ δ) (hD : 6 ≤ D)
    (u v z z' y : MvPolynomial σ ℝ)
    (hu : u.totalDegree ≤ 1) (hv : v.totalDegree ≤ 1)
    (hz : z.totalDegree ≤ 1) (hz' : z'.totalDegree ≤ 1) (hy : y.totalDegree ≤ 1)
    (ha : LocalCertificate L D (u * (z + y - C a)) δ)
    (ha' : LocalCertificate L D (-(u * (z + y - C a))) δ)
    (hb : LocalCertificate L D (v * (z' + y - C b)) δ)
    (hb' : LocalCertificate L D (-(v * (z' + y - C b))) δ) :
    let l := C (a - b) + (z - z')
    |(a - b) ^ 2 * L (u * v) - L (u * v * (z - z') ^ 2)| ≤
      δ * (coeffNorm1 (u * l) ^ 2 + 1) + δ * (coeffNorm1 (v * l) ^ 2 + 1) := by
  let l := C (a - b) + (z - z')
  have hl : l.totalDegree ≤ 1 := by
    apply (totalDegree_add _ _).trans
    exact max_le (by simp only [totalDegree_C, zero_le])
      ((totalDegree_sub _ _).trans (max_le hz hz'))
  have ha₁ : (u * (z + y - C a)).totalDegree ≤ 2 := by
    have hzy : (z + y - C a).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_le hz hy)) (by simp))
    exact (totalDegree_mul _ _).trans (by omega)
  have hb₁ : (v * (z' + y - C b)).totalDegree ≤ 2 := by
    have hzy : (z' + y - C b).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans (max_le hz' hy)) (by simp))
    exact (totalDegree_mul _ _).trans (by omega)
  have hu₁ := totalDegree_mul u l
  have hv₁ := totalDegree_mul v l
  have h₁ := decoder_local_eq_mul_abs (p := v * l) hδ ha ha' (by omega)
  have h₂ := decoder_local_eq_mul_abs (p := u * l) hδ hb hb' (by omega)
  have hId : C ((a - b) ^ 2) * (u * v) - u * v * (z - z') ^ 2 =
      (v * (z' + y - C b)) * (u * l) - (u * (z + y - C a)) * (v * l) := by
    unfold l
    rw [map_pow, map_sub]
    ring
  have hh := congrArg L hId
  simp only [map_sub, C_mul', map_smul, smul_eq_mul] at hh
  dsimp only
  rw [hh]
  exact (abs_sub _ _).trans (add_le_add h₂ h₁)

/-- Apply upper cardinality to a weighted squared deviation and undo the
extra selector introduced by its localizing square. -/
theorem upperCardinality_weightedSquare {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    {δ c m : ℝ} (hδ : 0 ≤ δ) (hc : 0 ≤ c) (hD : 8 ≤ D)
    (S w z : MvPolynomial σ ℝ)
    (hS : S.totalDegree ≤ 1) (hw : w.totalDegree ≤ 1) (hz : z.totalDegree ≤ 1)
    (hCard : LocalCertificate L D (C m - S) c)
    (hBool : LocalCertificate L D (w ^ 2 - w) δ)
    (hBool' : LocalCertificate L D (-(w ^ 2 - w)) δ) :
    L (S * (w * z ^ 2)) ≤ m * L (w * z ^ 2) +
      c * coeffNorm1 (w * z) ^ 2 + δ * (coeffNorm1 ((C m - S) * z ^ 2) ^ 2 + 1) := by
  let g := C m - S
  have hg : g.totalDegree ≤ 1 := (totalDegree_sub _ _).trans (max_le (by simp) hS)
  have hwz := totalDegree_mul w z
  have hz₂ := totalDegree_pow_le_of_le 2 hz
  have hw₂ := totalDegree_pow_le_of_le 2 hw
  have hBoolD := totalDegree_sub (w ^ 2) w
  have hgD := totalDegree_mul g (z ^ 2)
  have h₁ := decoder_local_square_lower (g := g) (p := w * z) hc hCard (by omega)
  have h₂ := decoder_local_eq_mul_abs (p := g * z ^ 2) hδ hBool hBool' (by omega)
  have hId : g * (w * z) ^ 2 =
      C m * (w * z ^ 2) - S * (w * z ^ 2) + (w ^ 2 - w) * (g * z ^ 2) := by
    unfold g
    ring
  rw [hId, map_add, map_sub, C_mul', map_smul, smul_eq_mul] at h₁
  change L (S * (w * z ^ 2)) ≤ m * L (w * z ^ 2) + c * coeffNorm1 (w * z) ^ 2 +
    δ * (coeffNorm1 (g * z ^ 2) ^ 2 + 1)
  linarith only [h₁, (abs_le.mp h₂).2]

/-- Dropping the selector in a square uses its complement localizing row. -/
theorem weightedSquare_le_square {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    {δ : ℝ} (hδ : 0 ≤ δ) (w z : MvPolynomial σ ℝ)
    (hCompl : LocalCertificate L D (1 - w) δ)
    (hD : (1 - w).totalDegree + 2 * z.totalDegree ≤ D) :
    L (w * z ^ 2) ≤ L (z ^ 2) + δ * coeffNorm1 z ^ 2 := by
  have h := decoder_local_square_lower hδ hCompl hD
  rw [sub_mul, one_mul, map_sub] at h
  linarith only [h]

/-- The covariance Gram identity bounds the unweighted covariance test. Its
error is the sum of the local square defects and the equation residual. -/
theorem covarianceTest_le_of_gram {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    {q : ℕ} {δ cap e : ℝ} (hδ : 0 ≤ δ) (hD : 2 ≤ D) (hOne : L 1 = 1)
    (hpos : LocalCertificate L D 1 δ) (z : Fin n → MvPolynomial σ ℝ)
    (g : Fin q → MvPolynomial σ ℝ) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (hEq : |L (C cap - (∑ i, z i ^ 2) - ∑ j, g j ^ 2)| ≤ e) :
    L (∑ i, z i ^ 2) ≤ cap + e + δ * ∑ j, coeffNorm1 (g j) ^ 2 := by
  have hSquare : -(δ * ∑ j, coeffNorm1 (g j) ^ 2) ≤ L (∑ j, g j ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, map_sum]
    apply Finset.sum_le_sum
    intro j _
    have h := decoder_local_square_lower (p := g j) hδ hpos (by
      simp only [totalDegree_one]
      have hj := hg j
      omega)
    simpa only [one_mul] using h
  have hConstant : L (C cap) = cap := by
    rw [← mul_one (C cap), C_mul', map_smul, hOne, smul_eq_mul, mul_one]
  rw [map_sub, map_sub, hConstant] at hEq
  linarith only [(abs_le.mp hEq).1, hSquare]

/-- Item four of Lemma A.62, with all local residuals displayed. The
covariance test can be obtained from `covarianceTest_le_of_gram`. -/
theorem weightMoment_pairVariance_le (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (w : Fin n → σ) (z : Fin n → MvPolynomial σ ℝ) (y : MvPolynomial σ ℝ)
    (a : Fin n → ℝ) {m κ δ c eCov : ℝ}
    (hm : 0 < m) (hδ : 0 ≤ δ) (hc : 0 ≤ c) (hD : 8 ≤ D)
    (hz : ∀ i, (z i).totalDegree ≤ 1) (hy : y.totalDegree ≤ 1)
    (hpos : LocalCertificate L D 1 δ)
    (hCard : LocalCertificate L D (C m - ∑ i, X (w i)) c)
    (hBool : ∀ i, LocalCertificate L D (X (w i) ^ 2 - X (w i)) δ)
    (hBool' : ∀ i, LocalCertificate L D (-(X (w i) ^ 2 - X (w i))) δ)
    (hCompl : ∀ i, LocalCertificate L D (1 - X (w i)) δ)
    (hAgree : ∀ i, LocalCertificate L D (X (w i) * (z i + y - C (a i))) δ)
    (hAgree' : ∀ i, LocalCertificate L D (-(X (w i) * (z i + y - C (a i)))) δ)
    (hCov : L (∑ i, z i ^ 2) ≤ m * κ + eCov) :
    let p : Fin n → MvPolynomial σ ℝ := fun i => X (w i)
    let S := ∑ i, p i
    let l := fun i j => C (a i - a j) + (z i - z j)
    let ePair := ∑ i, ∑ j,
      (δ * (coeffNorm1 (p i * l i j) ^ 2 + 1) + δ * (coeffNorm1 (p j * l i j) ^ 2 + 1))
    let eCard := ∑ i, (c * coeffNorm1 (p i * z i) ^ 2 +
      δ * (coeffNorm1 ((C m - S) * z i ^ 2) ^ 2 + 1))
    let eDrop := ∑ i, δ * coeffNorm1 (z i) ^ 2
    let eSquare := δ * coeffNorm1 (∑ i, p i * z i) ^ 2
    (∑ i, ∑ j, weightMoment L w i j * (a i - a j) ^ 2) / (2 * m ^ 2) ≤
      κ + (ePair + 2 * eCard + 2 * m * (eCov + eDrop) + 2 * eSquare) / (2 * m ^ 2) := by
  intro p S l ePair eCard eDrop eSquare
  have hp (i : Fin n) : (p i).totalDegree ≤ 1 := by simp [p]
  have hS : S.totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro i _
    exact hp i
  have hPair :
      (∑ i, ∑ j, weightMoment L w i j * (a i - a j) ^ 2) ≤
      (∑ i, ∑ j, L (p i * p j * (z i - z j) ^ 2)) + ePair := by
    unfold ePair
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    have h := pair_agreement_residual (L := L) hδ (by omega) (p i) (p j) (z i) (z j) y
      (hp i) (hp j) (hz i) (hz j) hy (hAgree i) (hAgree' i) (hAgree j) (hAgree' j)
    change |(a i - a j) ^ 2 * weightMoment L w i j - L (p i * p j * (z i - z j) ^ 2)| ≤
      δ * (coeffNorm1 (p i * l i j) ^ 2 + 1) + δ * (coeffNorm1 (p j * l i j) ^ 2 + 1) at h
    linarith only [(abs_le.mp h).2]
  let mean := ∑ i, p i * z i
  have hPairId :
      (∑ i, ∑ j, L (p i * p j * (z i - z j) ^ 2)) =
      2 * (∑ i, L (S * (p i * z i ^ 2))) - 2 * L (mean ^ 2) := by
    have hFun : (fun i => ∑ j, L (p i * p j * (z i - z j) ^ 2)) =
        (fun i => L (∑ j, p i * p j * (z i - z j) ^ 2)) := by
      funext i
      exact (map_sum L _ _).symm
    rw [hFun, ← map_sum, weightMoment_pairVariance_identity]
    change L (2 * (S * ∑ i, p i * z i ^ 2) - 2 * mean ^ 2) = _
    simp only [Finset.mul_sum, two_mul, map_add, map_sub, map_sum]
  have hSumCard :
      (∑ i, L (S * (p i * z i ^ 2))) ≤ m * (∑ i, L (p i * z i ^ 2)) + eCard := by
    simp only [eCard, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    simpa only [add_assoc] using
      upperCardinality_weightedSquare hδ hc hD S (p i) (z i) hS (hp i) (hz i)
        hCard (hBool i) (hBool' i)
  have hSumDrop : (∑ i, L (p i * z i ^ 2)) ≤ L (∑ i, z i ^ 2) + eDrop := by
    simp only [eDrop, map_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hP : (1 - p i).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le (by simp) (hp i))
    exact weightedSquare_le_square hδ (p i) (z i) (hCompl i) (by have hi := hz i; omega)
  have hMean : mean.totalDegree ≤ 2 := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (add_le_add (hp i) (hz i))
  have hSquare := decoder_local_square_lower (p := mean) hδ hpos
    (by simp only [totalDegree_one]; omega)
  have hSquare' : -eSquare ≤ L (mean ^ 2) := by simpa only [eSquare, mean, one_mul] using hSquare
  have hDropCov : L (∑ i, z i ^ 2) + eDrop ≤ m * κ + eCov + eDrop :=
    add_le_add hCov le_rfl
  have hDropScale := mul_le_mul_of_nonneg_left (hSumDrop.trans hDropCov) hm.le
  have hDenom : 0 < 2 * m ^ 2 := by positivity
  apply (div_le_iff₀ hDenom).mpr
  rw [add_mul, div_mul_cancel₀ _ hDenom.ne']
  rw [hPairId] at hPair
  linarith only [hPair, hSumCard, hDropScale, hSquare']

end ListDecoding.CertificateMomentFacts
