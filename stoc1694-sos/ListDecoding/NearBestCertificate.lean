module

public import ListDecoding.ExactCertificateMixture

/-!
# A.63 for the actual certificate score
-/

@[expose] public section

open MvPolynomial Finset SoS

namespace ListDecoding

theorem selectionSum_degree {n : ℕ} {ι : Type} :
    (selectionSum n ι).totalDegree ≤ 1 :=
  totalDegree_finsetSum_le (fun _ _ => (totalDegree_X _).le)

theorem ScoreCertificate.cardinalSum {n d q : ℕ} {ι : Type}
    {S : CertificateSystem n d q ι} {X : QData n d} {k T : ℝ} {θ : Vec q}
    {L : SelectionPoly n ι →ₗ[ℝ] ℝ}
    (h : ScoreCertificate S X k T θ L) (hD : 1 ≤ S.degree)
    (hk : 1 ≤ k) (hν : 0 ≤ S.ν) (hT : 0 ≤ T) :
    k - S.inliers * S.ν * T ≤ ∑ i : Fin n, L (MvPolynomial.X (.inl i)) := by
  have hd : (selectionSum n ι - C k : SelectionPoly n ι).totalDegree ≤ 1 := by
    exact (totalDegree_sub _ _).trans (max_le selectionSum_degree (by simp))
  have hf : (selectionSum n ι - C k : SelectionPoly n ι).totalDegree +
      2 * (1 : SelectionPoly n ι).totalDegree ≤ S.degree := by
    simpa using hd.trans hD
  have hv := h.cardinalLower 1 hf
  have hconst : L (C k) = k := by
    rw [show C k = k • (1 : SelectionPoly n ι) by rw [smul_eq_C_mul, mul_one]]
    simp [h.normalization]
  have hslack : (1 + S.inliers - k) * (S.ν * T) ≤ S.inliers * S.ν * T := by
    calc
      _ ≤ S.inliers * (S.ν * T) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hν hT)
      _ = _ := by ring
  simp only [one_pow, mul_one, coeffNorm_one, map_sub, hconst, selectionSum, map_sum] at hv
  linarith only [hv, hslack]

theorem exactScoreCertificate_relax {n d q : ℕ} {ι : Type} {S : CertificateSystem n d q ι}
    {X : QData n d} {k σ : ℝ} {θ : Vec q} {P : SelectionPoly n ι →ₗ[ℝ] ℝ}
    (h : ScoreCertificate {S with ν := 0} X k σ θ P)
    (hk : k ≤ S.inliers) (hν : 0 ≤ S.ν) (hσ : 0 ≤ σ) (hη : 0 ≤ S.η) (hM : 0 ≤ S.momentRadius) :
    ScoreCertificate S X k σ (S.sketch P) P := by
  have hm : (∑ a ∈ S.momentIndices, P (monomial a 1) ^ 2) ≤ S.momentRadius ^ 2 := by
    have hp := h.momentBound
    change _ ≤ (S.momentRadius + (0 : ℝ) * σ) ^ 2 at hp
    simpa only [zero_mul, add_zero] using hp
  have hs : 0 ≤ S.ν * σ := mul_nonneg hν hσ
  have hcard : 0 ≤ (1 + S.inliers - k) * (S.ν * σ) := mul_nonneg (by linarith) hs
  have hLocal {g : SelectionPoly n ι} {s : ℝ} (hs : 0 ≤ s)
      (hg : LocalCertificate P S.degree g 0) : LocalCertificate P S.degree g s := by
    intro f hf
    have hx := hg f hf
    simp only [zero_mul, neg_zero] at hx
    exact (neg_nonpos.mpr (mul_nonneg hs (sq_nonneg _))).trans hx
  have eqrow {g : SelectionPoly n ι} {s : ℝ} (hs : 0 ≤ s) (hg : EqualityCertificate P S.degree g 0) :
      EqualityCertificate P S.degree g s := ⟨hLocal hs hg.1, hLocal hs hg.2⟩
  refine ⟨h.normalization, ?_, hLocal hs (by simpa using h.positive),
    fun i => hLocal hs (by simpa using h.weightLower i),
    fun i => hLocal hs (by simpa using h.weightUpper i),
    fun i => eqrow hs (by simpa using h.boolean i),
    fun i j => eqrow hs (by simpa using h.agreement i j),
    fun g hg => hLocal hs (by simpa using h.auxiliaryIneq g hg),
    fun g hg => eqrow hs (by simpa using h.auxiliaryEq g hg),
    hLocal hcard (by simpa using h.cardinalLower),
    hLocal hcard (by simpa using h.cardinalUpper), ?_, ?_, ?_⟩
  · exact hm.trans (pow_le_pow_left₀ hM (by linarith) 2)
  · have hspread : (∑ i : Fin n, P (MvPolynomial.X (.inl i)) ^ 2) ≤ 16 * σ := by
      simpa using h.spread
    refine hspread.trans ?_
    calc
      _ ≤ (16 + S.ν) * σ := mul_le_mul_of_nonneg_right (by linarith) hσ
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)
  · rw [sub_self, norm_zero]
    exact add_nonneg hη hs
  · have hp : ‖S.sketch P‖ ≤ 2 * S.R ^ 2 - S.η / 4 := by simpa [CertificateSystem.sketch] using h.radius
    exact hp.trans (le_add_of_nonneg_right hs)

theorem bestCertificateScore_lower {q : ℕ} (c : CertificateProgramParams)
    (X : QData c.layout.records c.layout.dimension) (Z : Fin q → ℕ → ℕ → ℚ)
    {lam : ℝ} (hlam : 0 < lam) {m : ℕ} (hm : 0 < m)
    (hν : (0 : ℝ) ≤ c.nu) (hη : (0 : ℝ) ≤ c.eta) (hM : (0 : ℝ) ≤ c.momentRadius)
    (hlevels : (m : ℝ) = (c.inliers : ℝ))
    (hpoint : ∃ θ : Vec q, ∃ P,
      ScoreCertificate {rawCertificateSystem c Z with ν := 0} X (m : ℝ) ((m : ℝ) / 16) θ P) :
    15 / 16 * (m : ℝ) ≤ bestCertificateScore c X Z lam m hm := by
  let S := rawCertificateSystem c Z
  obtain ⟨θ, P, hP⟩ := hpoint
  have hlev : (m : ℝ) ≤ S.inliers := hlevels.le
  have hT : (0 : ℝ) ≤ (m : ℝ) / 16 := by positivity
  have hP' : ScoreCertificate S X (m : ℝ) ((m : ℝ) / 16) (S.sketch P) P :=
    exactScoreCertificate_relax hP hlev hν hT hη hM
  have hdef : certificateDeficit S X lam m (S.sketch P) ≤ (m : ℝ) / 16 :=
    cappedDeficit_le (Feasible := fun T => ∃ L, ScoreCertificate S X (m : ℝ) T (S.sketch P) L)
      (by positivity) hT ⟨P, hP'⟩
  have hmax := bestCertificateScore_ge c X Z hlam hm (m - 1) (by omega) (S.sketch P)
  rw [show m - 1 + 1 = m by omega] at hmax
  change (m : ℝ) - certificateDeficit S X lam m (S.sketch P) ≤ _ at hmax
  linarith only [hdef, hmax]

set_option maxHeartbeats 1500000 in
theorem nearBestCertificate_overlap {q : ℕ} (c : CertificateProgramParams)
    (X : QData c.layout.records c.layout.dimension) (Z : Fin q → ℕ → ℕ → ℚ)
    {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α) (hα₁ : α ≤ 1)
    {m : ℕ} (hm : 0 < m) (hn : 0 < c.layout.records) (hD : 2 ≤ c.degree)
    (hν : (0 : ℝ) ≤ c.nu) (hη : (0 : ℝ) ≤ c.eta) (hM : (0 : ℝ) ≤ c.momentRadius)
    (hMass : (m : ℝ) = α * c.layout.records) (hlevels : (m : ℝ) = (c.inliers : ℝ))
    (hN : (c.nu : ℝ) * (α * c.layout.records + 1) ≤ α / 30)
    (hbest : 15 / 16 * (m : ℝ) ≤ bestCertificateScore c X Z lam m hm)
    (j : ℕ) (hj : j < m) (θ : Vec q)
    (hNear : bestCertificateScore c X Z lam m hm - CertificateOverlap.gap α c.layout.records <
      certificateScore (rawCertificateSystem c Z) X lam θ (j + 1))
    (I : Finset (Fin c.layout.records)) (hI : I.card = m)
    (P : SelectionPoly c.layout.records c.layout.Auxiliary →ₗ[ℝ] ℝ)
    (θP : Vec q)
    (hPoint : ScoreCertificate {rawCertificateSystem c Z with ν := 0} X (j + 1 : ℕ) ((m : ℝ) / 16) θP P)
    (hWeights : ∀ i : Fin c.layout.records, P (MvPolynomial.X (.inl i)) = if i ∈ I then 1 else 0) :
    ∃ L, ScoreCertificate (rawCertificateSystem c Z) X (j + 1 : ℕ)
      (certificateDeficit (rawCertificateSystem c Z) X lam (j + 1) θ) θ L ∧
      959 / 1024 * (m : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ∧
      α / 2 < (∑ i ∈ I, L (MvPolynomial.X (.inl i))) / (m : ℝ) := by
  let S := rawCertificateSystem c Z
  let k := ((j + 1 : ℕ) : ℝ)
  let cap := k + 1 / lam
  let σ := certificateDeficit S X lam (j + 1) θ
  let T₀ := ownSketchDeficit c X Z lam (j + 1)
  let best := bestCertificateScore c X Z lam m hm
  have hcap : 0 ≤ cap := by dsimp only [cap, k]; positivity
  have σ₀ : 0 ≤ σ :=
    (cappedDeficit_bounds hcap (fun T => ∃ L, ScoreCertificate S X k T θ L)).1
  have hNear' : best - CertificateOverlap.gap α c.layout.records < k - σ := hNear
  have hb : (15 / 16 : ℝ) * α * (c.layout.records : ℝ) ≤ best := by
    change 15 / 16 * (m : ℝ) ≤ best at hbest
    rw [hMass] at hbest
    linarith only [hbest]
  have hk0 := CertificateOverlap.nearOptimal_level hα.le hα₁ σ₀ hb hNear'
  have hk : k ≤ S.inliers := by
    change k ≤ (c.inliers : ℝ)
    rw [← hlevels]
    dsimp only [k]
    exact_mod_cast Nat.succ_le_of_lt hj
  have h1 : 1 ≤ k := by dsimp only [k]; exact_mod_cast (show 1 ≤ j + 1 by omega)
  have hmPos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ (m : ℝ) / 16 := by positivity
  have hgap : CertificateOverlap.gap α c.layout.records ≤ (m : ℝ) / 1024 := by
    have hpow : α ^ 3 ≤ α := by
      simpa only [pow_one] using pow_le_pow_of_le_one hα.le hα₁ (show 1 ≤ 3 by decide)
    unfold CertificateOverlap.gap
    rw [hMass]
    linarith only [mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg c.layout.records)]
  have hσlt : σ < cap := by
    have hpos : 0 < 1 / lam := one_div_pos.mpr hlam
    change 15 / 16 * (m : ℝ) ≤ best at hbest
    dsimp only [cap]
    linarith only [hNear', hbest, hgap, hmPos, hpos]
  have hattain := cappedDeficit_attained c X Z k cap hD hcap hν hM
    (fun _ => θ) continuous_const
  have hcert : ∃ L, ScoreCertificate S X k σ θ L := by
    rcases hattain with hEq | h
    · exact False.elim (hσlt.ne hEq)
    · exact h
  obtain ⟨L, hL⟩ := hcert
  have hP' : ScoreCertificate S X k ((m : ℝ) / 16) (S.sketch P) P :=
    exactScoreCertificate_relax hPoint hk hν hm0 hη hM
  have hT₀max : T₀ ≤ (m : ℝ) / 16 :=
    cappedDeficit_le (Feasible := certificateAtOwnSketch S X k) hcap hm0 ⟨P, hP'⟩
  have hT₀ : 0 ≤ T₀ := (cappedDeficit_bounds hcap (certificateAtOwnSketch S X k)).1
  have hT₀cap : T₀ ≤ cap := (cappedDeficit_bounds hcap (certificateAtOwnSketch S X k)).2
  have hT₀lt : T₀ < cap := by
    have hpos : 0 < 1 / lam := one_div_pos.mpr hlam
    have hk0' : (959 / 1024 : ℝ) * (m : ℝ) ≤ k := by rw [hMass, ← mul_assoc]; exact hk0
    dsimp only [cap]
    linarith only [hT₀max, hk0', hmPos, hpos]
  have hminAtt := cappedDeficit_attained c X Z k cap hD hcap hν hM id continuous_id
  have hMin : ∃ L', ScoreCertificate S X k T₀ (S.sketch L') L' := by
    rcases hminAtt with hEq | h
    · exact False.elim (hT₀lt.ne hEq)
    · exact h
  obtain ⟨L', hL'⟩ := hMin
  have hbestLevel : k - min cap T₀ ≤ best := by
    rw [min_eq_right hT₀cap]
    exact Finset.le_sup' (fun i => ((i + 1 : ℕ) : ℝ) - ownSketchDeficit c X Z lam (i + 1))
      (Finset.mem_range.mpr hj)
  let w (i : Fin c.layout.records) := L (MvPolynomial.X (.inl i))
  let w' (i : Fin c.layout.records) := L' (MvPolynomial.X (.inl i))
  have hD' : 1 ≤ S.degree := by change 1 ≤ c.degree; omega
  have hCard := hL.cardinalSum hD' h1 hν σ₀
  have hCard' := hL'.cardinalSum hD' h1 hν hT₀
  have hm' : S.inliers = α * c.layout.records := hlevels.symm.trans hMass
  rw [hm'] at hCard hCard'
  have hI' : (I.card : ℝ) = α * c.layout.records := by rw [hI, hMass]
  have hMix (T : ℝ) (hT : 0 ≤ T) (hf : (1 - α / 8) * σ ≤ T)
      (hs : CertificateOverlap.spread (CertificateOverlap.mix α I w) ≤
        CertificateOverlap.spreadLimit (c.nu : ℝ) T) : T₀ ≤ T := by
    have hs' : (∑ i : Fin c.layout.records, (α / 8 * P (MvPolynomial.X (.inl i)) +
          (1 - α / 8) * L (MvPolynomial.X (.inl i))) ^ 2) ≤
          (16 + S.ν) * T * (1 + S.ν * T) := by
      change _ ≤ (16 + (c.nu : ℝ)) * T * (1 + (c.nu : ℝ) * T)
      simpa only [hWeights, CertificateOverlap.spread, CertificateOverlap.mix,
        CertificateOverlap.spreadLimit, w] using hs
    have hmix := hL.mix_exact_lower hPoint hk σ₀ hT (by positivity : 0 ≤ α / 8)
      (by linarith : α / 8 ≤ 1) hf hν hη hM hs'
    exact cappedDeficit_le (Feasible := certificateAtOwnSketch S X k) hcap hT ⟨_, hmix⟩
  have hres := CertificateOverlap.certificateOverlap hn hα hα₁ hν hN hb hbestLevel hNear' hT₀
    (by rw [← hMass]; exact hT₀max) σ₀ w' w hCard' hL'.spread hCard hL.spread I hI' hMix
  rw [hMass]
  exact ⟨L, hL, by rw [← mul_assoc]; exact hres.1, hres.2⟩

end ListDecoding
