module

public import ListDecoding.SelectionCertificate
public import ListDecoding.ScoreSearch

/-!
# Certificate feasibility and shifted sensitivity

The score uses the relaxed local conditions of A.52. The auxiliary rows and sketch
polynomials have their own variables, so deleting an edited selection variable
changes neither family.
-/

@[expose] public section

open MvPolynomial Finset SoS

namespace ListDecoding

structure CertificateSystem (n d dimension : ℕ) (ι : Type) where
  degree : ℕ
  inliers : ℝ
  R : ℝ
  η : ℝ
  ν : ℝ
  momentRadius : ℝ
  momentIndices : Finset ((Fin n ⊕ ι) →₀ ℕ)
  Y : Fin n → Fin d → ι
  ineq : List (MvPolynomial ι ℝ)
  eqs : List (MvPolynomial ι ℝ)
  sketchCoordinates : Fin dimension → MvPolynomial ι ℝ

/-- A finite auxiliary equation uses the two opposite localizing rows. -/
def EqualityCertificate {σ : Type*} (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (D : ℕ)
    (f : MvPolynomial σ ℝ) (s : ℝ) : Prop :=
  LocalCertificate L D f s ∧ LocalCertificate L D (-f) s

noncomputable def CertificateSystem.sketch {n d q : ℕ} {ι : Type}
    (S : CertificateSystem n d q ι) (L : SelectionPoly n ι →ₗ[ℝ] ℝ) : Vec q :=
  WithLp.toLp 2 (fun i => L (rename Sum.inr (S.sketchCoordinates i)))

structure ScoreCertificate {n d q : ℕ} {ι : Type}
    (S : CertificateSystem n d q ι) (data : QData n d) (level threshold : ℝ) (θ : Vec q)
    (L : SelectionPoly n ι →ₗ[ℝ] ℝ) : Prop where
  normalization : L 1 = 1
  momentBound : (∑ a ∈ S.momentIndices, L (monomial a 1) ^ 2) ≤
    (S.momentRadius + S.ν * threshold) ^ 2
  positive : LocalCertificate L S.degree 1 (S.ν * threshold)
  weightLower : ∀ i : Fin n, LocalCertificate L S.degree (X (.inl i)) (S.ν * threshold)
  weightUpper : ∀ i : Fin n, LocalCertificate L S.degree (1 - X (.inl i)) (S.ν * threshold)
  boolean : ∀ i : Fin n, EqualityCertificate L S.degree
    (X (.inl i) ^ 2 - X (.inl i)) (S.ν * threshold)
  agreement : ∀ i a, EqualityCertificate L S.degree (agreementRow S.Y data i a) (S.ν * threshold)
  auxiliaryIneq : ∀ f ∈ S.ineq, LocalCertificate L S.degree (rename Sum.inr f) (S.ν * threshold)
  auxiliaryEq : ∀ f ∈ S.eqs, EqualityCertificate L S.degree (rename Sum.inr f) (S.ν * threshold)
  cardinalLower : LocalCertificate L S.degree (selectionSum n ι - C level)
    ((1 + S.inliers - level) * (S.ν * threshold))
  cardinalUpper : LocalCertificate L S.degree (C S.inliers - selectionSum n ι)
    ((1 + S.inliers - level) * (S.ν * threshold))
  spread : (∑ i : Fin n, L (X (.inl i)) ^ 2) ≤
    (16 + S.ν) * threshold * (1 + S.ν * threshold)
  proximity : ‖S.sketch L - θ‖ ≤ S.η + S.ν * threshold
  radius : ‖S.sketch L‖ ≤ 2 * S.R ^ 2 - S.η / 4 + S.ν * threshold

private theorem fixed_local {σ : Type*} [DecidableEq σ] {D : ℕ} {j : σ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {f : MvPolynomial σ ℝ} {s : ℝ}
    (hsub : zeroAt j f = f) (hs : 0 ≤ s) (h : LocalCertificate L D f s) :
    LocalCertificate (L.comp (zeroAt j).toLinearMap) D f s :=
  h.zeroAt hs hsub le_rfl

private theorem fixed_eq {σ : Type*} [DecidableEq σ] {D : ℕ} {j : σ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {f : MvPolynomial σ ℝ} {s : ℝ}
    (hsub : zeroAt j f = f) (hs : 0 ≤ s) (h : EqualityCertificate L D f s) :
    EqualityCertificate (L.comp (zeroAt j).toLinearMap) D f s :=
  ⟨fixed_local hsub hs h.1, fixed_local (by rw [map_neg, hsub]) hs h.2⟩

private theorem zero_eq {σ : Type*} [DecidableEq σ] {D : ℕ} {j : σ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {f : MvPolynomial σ ℝ} {s : ℝ}
    (hsub : zeroAt j f = 0) (hs : 0 ≤ s) :
    EqualityCertificate (L.comp (zeroAt j).toLinearMap) D f s :=
  ⟨LocalCertificate.zeroAt_vanishes hsub hs, LocalCertificate.zeroAt_vanishes
    (by rw [map_neg, hsub, neg_zero]) hs⟩

set_option maxHeartbeats 3000000 in
/-- Dropping the edited record preserves the threshold at one level lower. -/
theorem ScoreCertificate.replacement {n d q : ℕ} {ι : Type} [DecidableEq ι]
    {S : CertificateSystem n d q ι} {X₁ X₂ : QData n d} {k T : ℝ} {θ : Vec q}
    {L : SelectionPoly n ι →ₗ[ℝ] ℝ} (h : ScoreCertificate S X₁ k T θ L)
    {j : Fin n} (hX : ∀ i ≠ j, X₁ i = X₂ i) (hk : k ≤ S.inliers) (hT : 0 ≤ T)
    (hν : 0 ≤ S.ν) :
    ScoreCertificate S X₂ (k - 1) T θ (L.comp (zeroAt (.inl j)).toLinearMap) := by
  have hs : 0 ≤ S.ν * T := mul_nonneg hν hT
  have hc : 0 ≤ (1 + S.inliers - k) * (S.ν * T) := mul_nonneg (by linarith) hs
  have hcard := cardinality_after_zeroAt j L S.degree k S.inliers
    ((1 + S.inliers - k) * (S.ν * T)) (S.ν * T) hc hs
    h.cardinalLower h.cardinalUpper (h.weightLower j) (h.weightUpper j)
  have hslack : (1 + S.inliers - k) * (S.ν * T) + S.ν * T =
      (1 + S.inliers - (k - 1)) * (S.ν * T) := by ring
  rw [hslack] at hcard
  have hsketch : S.sketch (L.comp (zeroAt (.inl j)).toLinearMap) = S.sketch L := by
    ext i
    change L (zeroAt (.inl j) (rename Sum.inr (S.sketchCoordinates i))) =
      L (rename Sum.inr (S.sketchCoordinates i))
    rw [zeroAt_auxiliary]
  refine ⟨?_, ?_, fixed_local (map_one _) hs h.positive, ?_, ?_, ?_, ?_, ?_, ?_,
    hcard.1, hcard.2, ?_, ?_, ?_⟩
  · change L (zeroAt (.inl j) 1) = 1
    rw [map_one]
    exact h.normalization
  · change (∑ a ∈ S.momentIndices, L (zeroAt (Sum.inl j : Fin n ⊕ ι) (monomial a 1)) ^ 2) ≤
      (S.momentRadius + S.ν * T) ^ 2
    exact le_trans (zeroAt_moment_norm_le (Sum.inl j : Fin n ⊕ ι) S.momentIndices L) h.momentBound
  · intro i
    by_cases hi : i = j
    · subst i
      let a : Fin n ⊕ ι := .inl j
      exact LocalCertificate.zeroAt_vanishes (j := a) (L := L) (D := S.degree)
        (g := X a) (zeroAt_X_same a) hs
    · apply fixed_local _ hs (h.weightLower i)
      apply zeroAt_X_other
      intro e
      exact hi (Sum.inl.inj e)
  · intro i
    by_cases hi : i = j
    · subst i
      let a : Fin n ⊕ ι := .inl j
      have he : zeroAt a (1 - X a) = 1 := by simp
      have hd : (1 : SelectionPoly n ι).totalDegree ≤ ((1 : SelectionPoly n ι) - X a).totalDegree := by simp
      exact LocalCertificate.zeroAt (g := 1) (g' := 1 - X a) (j := a) h.positive hs he hd
    · apply fixed_local _ hs (h.weightUpper i)
      rw [map_sub, map_one, zeroAt_X_other (by simp [hi])]
  · intro i
    by_cases hi : i = j
    · subst i
      exact zero_eq (by simp) hs
    · apply fixed_eq _ hs (h.boolean i)
      rw [map_sub, map_pow, zeroAt_X_other (by simp [hi])]
  · intro i a
    by_cases hi : i = j
    · subst i
      exact zero_eq (zeroAt_agreementRow_same S.Y X₂ j a) hs
    · have heq : agreementRow S.Y X₂ i a = agreementRow S.Y X₁ i a := by
        unfold agreementRow
        rw [hX i hi]
      rw [heq]
      exact fixed_eq (zeroAt_agreementRow_other S.Y X₁ hi a) hs (h.agreement i a)
  · exact fun f hf => fixed_local (zeroAt_auxiliary j f) hs (h.auxiliaryIneq f hf)
  · exact fun f hf => fixed_eq (zeroAt_auxiliary j f) hs (h.auxiliaryEq f hf)
  · change (∑ i : Fin n, L (zeroAt (Sum.inl j : Fin n ⊕ ι) (X (.inl i))) ^ 2) ≤
      (16 + S.ν) * T * (1 + S.ν * T)
    exact le_trans (selectionSpread_after_zeroAt L j) h.spread
  · rw [hsketch]
    exact h.proximity
  · rw [hsketch]
    exact h.radius


noncomputable def certificateDeficit {n d q : ℕ} {ι : Type}
    (S : CertificateSystem n d q ι) (data : QData n d) (inverseTemperature : ℝ) (level : ℕ) (θ : Vec q) : ℝ :=
  cappedDeficit ((level : ℝ) + 1 / inverseTemperature)
    (fun T => ∃ L, ScoreCertificate S data level T θ L)

noncomputable def certificateScore {n d q : ℕ} {ι : Type}
    (S : CertificateSystem n d q ι) (data : QData n d) (inverseTemperature : ℝ) (θ : Vec q) (level : ℕ) : ℝ :=
  (level : ℝ) - certificateDeficit S data inverseTemperature level θ

theorem certificateScore_le_level {n d q : ℕ} {ι : Type}
    (S : CertificateSystem n d q ι) (data : QData n d) {inverseTemperature : ℝ} (hTemperature : 0 < inverseTemperature)
    (θ : Vec q) (level : ℕ) :
    certificateScore S data inverseTemperature θ level ≤ level := by
  unfold certificateScore certificateDeficit
  have h := (cappedDeficit_bounds (by positivity : 0 ≤ (level : ℝ) + 1 / inverseTemperature)
    (fun T => ∃ L, ScoreCertificate S data level T θ L)).1
  linarith

/-- Shifted sensitivity of the A.52 certificate score, with the public cap applied. -/
theorem certificateScore_shift_of_agreeExcept {n d q : ℕ} {ι : Type} [DecidableEq ι]
    (S : CertificateSystem n d q ι) (hν : 0 ≤ S.ν) {X₁ X₂ : QData n d}
    (j : Fin n) (hX : ∀ i ≠ j, X₁ i = X₂ i) {inverseTemperature : ℝ} (hTemperature : 0 < inverseTemperature) (θ : Vec q)
    (level : ℕ) (hlevel : ((level + 1 : ℕ) : ℝ) ≤ S.inliers) :
    certificateScore S X₁ inverseTemperature θ (level + 1) ≤ certificateScore S X₂ inverseTemperature θ level + 1 := by
  have hcap : (level : ℝ) + 1 / inverseTemperature ≤ ((level + 1 : ℕ) : ℝ) + 1 / inverseTemperature := by
    push_cast
    linarith
  have hs : certificateDeficit S X₂ inverseTemperature level θ ≤ certificateDeficit S X₁ inverseTemperature (level + 1) θ := by
    unfold certificateDeficit
    apply cappedDeficit_shift (by positivity) hcap
    intro T hT _ h
    obtain ⟨L, hL⟩ := h
    refine ⟨L.comp (zeroAt (.inl j)).toLinearMap, ?_⟩
    have ht := hL.replacement hX hlevel hT hν
    have he : ((level + 1 : ℕ) : ℝ) - 1 = (level : ℝ) := by push_cast; ring
    rw [he] at ht
    exact ht
  unfold certificateScore
  push_cast
  linarith

theorem certificateScore_shift {n d q : ℕ} {ι : Type} [DecidableEq ι]
    (S : CertificateSystem n d q ι) (hν : 0 ≤ S.ν) {X₁ X₂ : QData n d}
    (hX : Replacement X₁ X₂) {inverseTemperature : ℝ} (hTemperature : 0 < inverseTemperature) (θ : Vec q)
    (level : ℕ) (hlevel : ((level + 1 : ℕ) : ℝ) ≤ S.inliers) :
    certificateScore S X₁ inverseTemperature θ (level + 1) ≤ certificateScore S X₂ inverseTemperature θ level + 1 := by
  obtain ⟨j, _, hj⟩ := hX
  exact certificateScore_shift_of_agreeExcept S hν j hj hTemperature θ level hlevel

end ListDecoding
