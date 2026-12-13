module

public import ListDecoding.CertificateScore

/-!
# Changes of threshold and query for a certificate score

Increasing the threshold makes every allowed defect larger. A change of query
uses only the additional slack in the proximity constraint.
-/

@[expose] public section

open MvPolynomial

namespace ListDecoding

private theorem localCertificate_monoSlack {σ : Type*}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {D : ℕ} {g : MvPolynomial σ ℝ}
    {x y : ℝ} (h : LocalCertificate L D g x) (hle : x ≤ y) :
    LocalCertificate L D g y := by
  intro p hp
  have hr := mul_le_mul_of_nonneg_right hle (sq_nonneg (SoS.coeffNorm p))
  exact le_trans (neg_le_neg hr) (h p hp)

private theorem equalityCertificate_monoSlack {σ : Type*}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {D : ℕ} {g : MvPolynomial σ ℝ}
    {x y : ℝ} (h : EqualityCertificate L D g x) (hle : x ≤ y) :
    EqualityCertificate L D g y :=
  ⟨localCertificate_monoSlack h.1 hle, localCertificate_monoSlack h.2 hle⟩

theorem ScoreCertificate.moveQuery {n d q : ℕ} {ι : Type}
    {S : CertificateSystem n d q ι} {X : QData n d} {k T T' : ℝ} {θ θ' : Vec q}
    {L : SelectionPoly n ι →ₗ[ℝ] ℝ} (h : ScoreCertificate S X k T θ L)
    (hk : k ≤ S.inliers) (hT : 0 ≤ T) (hT' : T ≤ T') (hν : 0 ≤ S.ν)
    (hR : 0 ≤ S.momentRadius) (hdist : ‖θ - θ'‖ ≤ S.ν * (T' - T)) :
    ScoreCertificate S X k T' θ' L := by
  have hs := mul_le_mul_of_nonneg_left hT' hν
  have hνT := mul_nonneg hν hT
  have hs' := mul_le_mul_of_nonneg_left hs (show 0 ≤ 1 + S.inliers - k by linarith)
  refine ⟨h.normalization, ?_, localCertificate_monoSlack h.positive hs,
    (fun i => localCertificate_monoSlack (h.weightLower i) hs),
    (fun i => localCertificate_monoSlack (h.weightUpper i) hs),
    (fun i => equalityCertificate_monoSlack (h.boolean i) hs),
    (fun i j => equalityCertificate_monoSlack (h.agreement i j) hs),
    (fun f hf => localCertificate_monoSlack (h.auxiliaryIneq f hf) hs),
    (fun f hf => equalityCertificate_monoSlack (h.auxiliaryEq f hf) hs),
    localCertificate_monoSlack h.cardinalLower hs', localCertificate_monoSlack h.cardinalUpper hs',
    ?_, ?_, ?_⟩
  · exact h.momentBound.trans (pow_le_pow_left₀ (add_nonneg hR hνT) (by linarith) 2)
  · refine h.spread.trans ?_
    have ht := mul_le_mul_of_nonneg_left hT' (show 0 ≤ 16 + S.ν by positivity)
    exact mul_le_mul ht (by linarith) (by linarith)
      (mul_nonneg (by linarith) (hT.trans hT'))
  · calc
      ‖S.sketch L - θ'‖ ≤ ‖S.sketch L - θ‖ + ‖θ - θ'‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (S.η + S.ν * T) + S.ν * (T' - T) := add_le_add h.proximity hdist
      _ = _ := by ring
  · linarith [h.radius]

theorem ScoreCertificate.threshold_mono {n d q : ℕ} {ι : Type}
    {S : CertificateSystem n d q ι} {X : QData n d} {k T T' : ℝ} {θ : Vec q}
    {L : SelectionPoly n ι →ₗ[ℝ] ℝ} (h : ScoreCertificate S X k T θ L)
    (hk : k ≤ S.inliers) (hT : 0 ≤ T) (hT' : T ≤ T') (hν : 0 ≤ S.ν)
    (hR : 0 ≤ S.momentRadius) :
    ScoreCertificate S X k T' θ L :=
  h.moveQuery hk hT hT' hν hR (by simpa using mul_nonneg hν (sub_nonneg.mpr hT'))

theorem certificateDeficit_query_le {n d q : ℕ} {ι : Type}
    (S : CertificateSystem n d q ι) (X : QData n d) {inverseTemperature : ℝ}
    (hTemperature : 0 < inverseTemperature) (level : ℕ) (hk : (level : ℝ) ≤ S.inliers)
    (hν : 0 < S.ν) (hR : 0 ≤ S.momentRadius) (θ θ' : Vec q) :
    certificateDeficit S X inverseTemperature level θ' ≤
      certificateDeficit S X inverseTemperature level θ + ‖θ - θ'‖ / S.ν := by
  unfold certificateDeficit
  apply cappedDeficit_slack (by positivity) (by positivity)
  intro T hT hcap h
  obtain ⟨L, hL⟩ := h
  refine ⟨L, hL.moveQuery hk hT (le_add_of_nonneg_right (by positivity)) hν.le hR ?_⟩
  rw [add_sub_cancel_left, mul_div_cancel₀ _ hν.ne']

private theorem localCertificate_mix {σ : Type*}
    {L L' : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {D : ℕ} {g : MvPolynomial σ ℝ}
    {s a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (h : LocalCertificate L D g s) (h' : LocalCertificate L' D g s) :
    LocalCertificate (a • L + (1 - a) • L') D g s := by
  intro f hf
  have hx := mul_le_mul_of_nonneg_left (h f hf) ha
  have hy := mul_le_mul_of_nonneg_left (h' f hf) (sub_nonneg.mpr ha')
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  nlinarith only [hx, hy]

private theorem sum_sq_mix_le {I : Type*} (s : Finset I) (x y : I → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    (∑ i ∈ s, (a * x i + (1 - a) * y i) ^ 2) ≤
      a * (∑ i ∈ s, x i ^ 2) + (1 - a) * ∑ i ∈ s, y i ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := mul_nonneg (mul_nonneg ha (sub_nonneg.mpr ha')) (sq_nonneg (x i - y i))
  nlinarith only [h]

private theorem norm_mix_le {d : ℕ} (x y : Vec d) {a R : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖a • x + (1 - a) • y‖ ≤ R := by
  calc
    _ ≤ ‖a • x‖ + ‖(1 - a) • y‖ := norm_add_le _ _
    _ = a * ‖x‖ + (1 - a) * ‖y‖ := by
      simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg (sub_nonneg.mpr ha')]
    _ ≤ a * R + (1 - a) * R := by gcongr
    _ = R := by ring

/-- At a fixed threshold the admissible certificate and query pairs are convex. -/
theorem ScoreCertificate.mix {n d q : ℕ} {ι : Type}
    {S : CertificateSystem n d q ι} {data : QData n d} {k T a : ℝ} {θ θ' : Vec q}
    {L L' : SelectionPoly n ι →ₗ[ℝ] ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (h : ScoreCertificate S data k T θ L) (h' : ScoreCertificate S data k T θ' L') :
    ScoreCertificate S data k T (a • θ + (1 - a) • θ') (a • L + (1 - a) • L') := by
  have hmix {g : SelectionPoly n ι} {s : ℝ}
      (h₁ : LocalCertificate L S.degree g s) (h₂ : LocalCertificate L' S.degree g s) :
      LocalCertificate (a • L + (1 - a) • L') S.degree g s := localCertificate_mix ha ha' h₁ h₂
  have heq {g : SelectionPoly n ι} {s : ℝ}
      (h₁ : EqualityCertificate L S.degree g s) (h₂ : EqualityCertificate L' S.degree g s) :
      EqualityCertificate (a • L + (1 - a) • L') S.degree g s :=
    ⟨hmix h₁.1 h₂.1, hmix h₁.2 h₂.2⟩
  have hsketch : S.sketch (a • L + (1 - a) • L') = a • S.sketch L + (1 - a) • S.sketch L' := by
    ext i
    simp [CertificateSystem.sketch]
  refine ⟨?_, ?_, hmix h.positive h'.positive, (fun i => hmix (h.weightLower i) (h'.weightLower i)),
    (fun i => hmix (h.weightUpper i) (h'.weightUpper i)), (fun i => heq (h.boolean i) (h'.boolean i)),
    (fun i j => heq (h.agreement i j) (h'.agreement i j)),
    (fun f hf => hmix (h.auxiliaryIneq f hf) (h'.auxiliaryIneq f hf)),
    (fun f hf => heq (h.auxiliaryEq f hf) (h'.auxiliaryEq f hf)),
    hmix h.cardinalLower h'.cardinalLower, hmix h.cardinalUpper h'.cardinalUpper, ?_, ?_, ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h.normalization, h'.normalization]
    ring
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    refine (sum_sq_mix_le S.momentIndices _ _ ha ha').trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left h.momentBound ha,
      mul_le_mul_of_nonneg_left h'.momentBound (sub_nonneg.mpr ha')]
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    refine (sum_sq_mix_le Finset.univ _ _ ha ha').trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left h.spread ha,
      mul_le_mul_of_nonneg_left h'.spread (sub_nonneg.mpr ha')]
  · rw [hsketch, ← sub_add_sub_comm, ← smul_sub, ← smul_sub]
    exact norm_mix_le _ _ ha ha' h.proximity h'.proximity
  · rw [hsketch]
    exact norm_mix_le _ _ ha ha' h.radius h'.radius

theorem certificateDeficit_continuous {n d q : ℕ} {ι : Type}
    (S : CertificateSystem n d q ι) (data : QData n d) {inverseTemperature : ℝ}
    (hTemperature : 0 < inverseTemperature) (k : ℕ) (hk : (k : ℝ) ≤ S.inliers)
    (hν : 0 < S.ν) (hR : 0 ≤ S.momentRadius) :
    Continuous (certificateDeficit S data inverseTemperature k) := by
  apply (show LipschitzWith (Real.toNNReal (1 / S.ν))
    (certificateDeficit S data inverseTemperature k) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro θ θ'
  have h₁ := certificateDeficit_query_le S data hTemperature k hk hν hR θ θ'
  have h₂ := certificateDeficit_query_le S data hTemperature k hk hν hR θ' θ
  rw [norm_sub_rev θ' θ] at h₂
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity), abs_le]
  rw [one_div, mul_comm, ← div_eq_mul_inv]
  constructor <;> linarith

private theorem exists_certificate_of_deficit_lt {n d q : ℕ} {ι : Type}
    (S : CertificateSystem n d q ι) (data : QData n d) {inverseTemperature : ℝ}
    (hTemperature : 0 < inverseTemperature) (level : ℕ) (θ : Vec q) {u : ℝ}
    (hcap : u ≤ (level : ℝ) + 1 / inverseTemperature)
    (hu : certificateDeficit S data inverseTemperature level θ < u) :
    ∃ T, 0 ≤ T ∧ T < u ∧ ∃ L, ScoreCertificate S data level T θ L := by
  by_contra! h
  unfold certificateDeficit cappedDeficit at hu
  have hc : ((level : ℝ) + 1 / inverseTemperature) ∈
      feasibleThresholds ((level : ℝ) + 1 / inverseTemperature)
        (fun T => ∃ L, ScoreCertificate S data level T θ L) := Or.inl rfl
  have ht : u ≤ sInf (feasibleThresholds ((level : ℝ) + 1 / inverseTemperature)
      (fun T => ∃ L, ScoreCertificate S data level T θ L)) := by
    apply le_csInf ⟨_, hc⟩
    intro T hT
    rcases hT with rfl | ⟨h₀, _, hL⟩
    · exact hcap
    · by_contra! hh
      obtain ⟨L, hL⟩ := hL
      exact h T h₀ hh L hL
  exact (not_le_of_gt hu) ht

/-- The level sets used by A.68 are convex even at a capped deficit. -/
theorem certificateDeficit_sublevel_convex {n d q : ℕ} {ι : Type}
    (S : CertificateSystem n d q ι) (data : QData n d) {inverseTemperature : ℝ}
    (hTemperature : 0 < inverseTemperature) (k : ℕ) (hk : (k : ℝ) ≤ S.inliers)
    (hν : 0 ≤ S.ν) (hR : 0 ≤ S.momentRadius) (threshold : ℝ) :
    Convex ℝ {θ | certificateDeficit S data inverseTemperature k θ ≤ threshold} := by
  intro θ hθ θ' hθ' a b ha hb hab
  change certificateDeficit S data inverseTemperature k θ ≤ threshold at hθ
  change certificateDeficit S data inverseTemperature k θ' ≤ threshold at hθ'
  have hb' : b = 1 - a := by linarith
  subst b
  change certificateDeficit S data inverseTemperature k (a • θ + (1 - a) • θ') ≤ threshold
  let cap : ℝ := k + 1 / inverseTemperature
  have hc : 0 ≤ cap := by dsimp [cap]; positivity
  apply le_of_forall_gt_imp_ge_of_dense
  intro u hu
  by_cases hcap : u ≤ cap
  · obtain ⟨T, hT, hTu, L, hL⟩ :=
      exists_certificate_of_deficit_lt S data hTemperature k θ hcap (hθ.trans_lt hu)
    obtain ⟨T', hT', hTu', L', hL'⟩ :=
      exists_certificate_of_deficit_lt S data hTemperature k θ' hcap (hθ'.trans_lt hu)
    have ht : 0 ≤ max T T' := hT.trans (le_max_left _ _)
    have hmix := ScoreCertificate.mix ha (by linarith)
      (hL.threshold_mono hk hT (le_max_left _ _) hν hR)
      (hL'.threshold_mono hk hT' (le_max_right _ _) hν hR)
    exact (cappedDeficit_le hc ht ⟨_, hmix⟩).trans (max_le hTu.le hTu'.le)
  · exact (cappedDeficit_bounds hc _).2.trans (le_of_not_ge hcap)

end ListDecoding
