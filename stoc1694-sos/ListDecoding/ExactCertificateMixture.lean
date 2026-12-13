module

public import ListDecoding.CertificateOptimum
public import ListDecoding.CertificateOverlap

/-!
# Mixing a relaxed certificate with an exact witness
-/

@[expose] public section

open MvPolynomial Finset SoS

namespace ListDecoding

private theorem localCertificate_mix_exact {σ : Type*}
    {L P : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {D : ℕ} {g : MvPolynomial σ ℝ}
    {s s' a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hs : (1 - a) * s ≤ s')
    (h : LocalCertificate L D g s) (hP : LocalCertificate P D g 0) :
    LocalCertificate (a • P + (1 - a) • L) D g s' := by
  intro f hf
  have h₁ := mul_le_mul_of_nonneg_left (h f hf) (sub_nonneg.mpr ha₁)
  have h₂ := mul_le_mul_of_nonneg_left (hP f hf) ha
  have h₃ := mul_le_mul_of_nonneg_right hs (sq_nonneg (coeffNorm f))
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  simp only [zero_mul, neg_zero, mul_zero] at h₂
  nlinarith only [h₁, h₂, h₃]

private theorem equalityCertificate_mix_exact {σ : Type*}
    {L P : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {D : ℕ} {g : MvPolynomial σ ℝ}
    {s s' a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hs : (1 - a) * s ≤ s')
    (h : EqualityCertificate L D g s) (hP : EqualityCertificate P D g 0) :
    EqualityCertificate (a • P + (1 - a) • L) D g s' :=
  ⟨localCertificate_mix_exact ha ha₁ hs h.1 hP.1, localCertificate_mix_exact ha ha₁ hs h.2 hP.2⟩

private theorem momentSq_mix_exact {I : Type*} (s : Finset I) (v w : I → ℝ)
    {a b R e e' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hR : 0 ≤ R) (he : 0 ≤ R + e) (he' : 0 ≤ R + e') (hs : b * e ≤ e')
    (hv : (∑ i ∈ s, v i ^ 2) ≤ R ^ 2) (hw : (∑ i ∈ s, w i ^ 2) ≤ (R + e) ^ 2) :
    (∑ i ∈ s, (a * v i + b * w i) ^ 2) ≤ (R + e') ^ 2 := by
  classical
  let x : EuclideanSpace ℝ s := WithLp.toLp 2 (fun i => v i)
  let y : EuclideanSpace ℝ s := WithLp.toLp 2 (fun i => w i)
  have hx : ‖x‖ ≤ R := by
    apply (sq_le_sq₀ (norm_nonneg _) hR).mp
    rw [EuclideanSpace.real_norm_sq_eq, Finset.univ_eq_attach]
    change (∑ i ∈ s.attach, v i.val ^ 2) ≤ R ^ 2
    rw [Finset.sum_attach s (fun i => v i ^ 2)]
    exact hv
  have hy : ‖y‖ ≤ R + e := by
    apply (sq_le_sq₀ (norm_nonneg _) he).mp
    rw [EuclideanSpace.real_norm_sq_eq, Finset.univ_eq_attach]
    change (∑ i ∈ s.attach, w i.val ^ 2) ≤ (R + e) ^ 2
    rw [Finset.sum_attach s (fun i => w i ^ 2)]
    exact hw
  have hsum : ‖a • x + b • y‖ ≤ R + e' := by
    calc
      _ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ ≤ a * R + b * (R + e) := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
        exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ ≤ _ := by nlinarith only [hab, hs, congrArg (fun t : ℝ => t * R) hab]
  have hsq := (sq_le_sq₀ (norm_nonneg _) he').mpr hsum
  rw [EuclideanSpace.real_norm_sq_eq, Finset.univ_eq_attach] at hsq
  change (∑ i ∈ s.attach, (a * v i.val + b * w i.val) ^ 2) ≤ (R + e') ^ 2 at hsq
  rw [Finset.sum_attach s (fun i => (a * v i + b * w i) ^ 2)] at hsq
  exact hsq

set_option maxHeartbeats 1200000 in
theorem ScoreCertificate.mix_exact_lower {n d q : ℕ} {ι : Type}
    {S : CertificateSystem n d q ι} {X : QData n d} {k σ τ T a : ℝ}
    {θ θ' : Vec q} {L P : SelectionPoly n ι →ₗ[ℝ] ℝ}
    (h : ScoreCertificate S X k σ θ L)
    (hP : ScoreCertificate {S with ν := 0} X k τ θ' P)
    (hk : k ≤ S.inliers) (hσ : 0 ≤ σ) (hT : 0 ≤ T)
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hsmall : (1 - a) * σ ≤ T)
    (hν : 0 ≤ S.ν) (hη : 0 ≤ S.η) (hM : 0 ≤ S.momentRadius)
    (hSpread : (∑ i : Fin n, (a * P (MvPolynomial.X (.inl i)) +
        (1 - a) * L (MvPolynomial.X (.inl i))) ^ 2) ≤ (16 + S.ν) * T * (1 + S.ν * T)) :
    let F : SelectionPoly n ι →ₗ[ℝ] ℝ := a • P + (1 - a) • L
    ScoreCertificate S X k T (S.sketch F) F := by
  intro F
  have ha' := sub_nonneg.mpr ha₁
  have hs : (1 - a) * (S.ν * σ) ≤ S.ν * T := by
    calc
      _ = S.ν * ((1 - a) * σ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsmall hν
  have hcard : (1 - a) * ((1 + S.inliers - k) * (S.ν * σ)) ≤
        (1 + S.inliers - k) * (S.ν * T) := by
    calc
      _ = (1 + S.inliers - k) * ((1 - a) * (S.ν * σ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by linarith)
  have hh {g : SelectionPoly n ι} (h₁ : LocalCertificate L S.degree g (S.ν * σ))
      (h₂ : LocalCertificate P S.degree g 0) : LocalCertificate F S.degree g (S.ν * T) :=
    localCertificate_mix_exact ha ha₁ hs h₁ h₂
  have he {g : SelectionPoly n ι} (h₁ : EqualityCertificate L S.degree g (S.ν * σ))
      (h₂ : EqualityCertificate P S.degree g 0) : EqualityCertificate F S.degree g (S.ν * T) :=
    equalityCertificate_mix_exact ha ha₁ hs h₁ h₂
  refine ⟨?_, ?_, hh h.positive (by simpa using hP.positive),
    fun i => hh (h.weightLower i) (by simpa using hP.weightLower i),
    fun i => hh (h.weightUpper i) (by simpa using hP.weightUpper i),
    fun i => he (h.boolean i) (by simpa using hP.boolean i),
    fun i j => he (h.agreement i j) (by simpa using hP.agreement i j),
    fun g hg => hh (h.auxiliaryIneq g hg) (by simpa using hP.auxiliaryIneq g hg),
    fun g hg => he (h.auxiliaryEq g hg) (by simpa using hP.auxiliaryEq g hg),
    localCertificate_mix_exact ha ha₁ hcard h.cardinalLower (by simpa using hP.cardinalLower),
    localCertificate_mix_exact ha ha₁ hcard h.cardinalUpper (by simpa using hP.cardinalUpper),
    ?_, ?_, ?_⟩
  · simp only [F, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h.normalization, hP.normalization]
    ring
  · simp only [F, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    exact momentSq_mix_exact S.momentIndices _ _ ha ha' (by ring) hM (by positivity)
      (by positivity) hs (by simpa using hP.momentBound) h.momentBound
  · simpa only [F, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] using hSpread
  · rw [sub_self, norm_zero]
    exact add_nonneg hη (mul_nonneg hν hT)
  · have hsk : S.sketch F = a • S.sketch P + (1 - a) • S.sketch L := by
      ext i
      rfl
    have hPR : ‖S.sketch P‖ ≤ 2 * S.R ^ 2 - S.η / 4 := by
      simpa [CertificateSystem.sketch] using hP.radius
    rw [hsk]
    calc
      _ ≤ ‖a • S.sketch P‖ + ‖(1 - a) • S.sketch L‖ := norm_add_le _ _
      _ ≤ a * (2 * S.R ^ 2 - S.η / 4) + (1 - a) * (2 * S.R ^ 2 - S.η / 4 + S.ν * σ) := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg ha']
        exact add_le_add (mul_le_mul_of_nonneg_left hPR ha) (mul_le_mul_of_nonneg_left h.radius ha')
      _ ≤ _ := by nlinarith only [hs]

end ListDecoding
