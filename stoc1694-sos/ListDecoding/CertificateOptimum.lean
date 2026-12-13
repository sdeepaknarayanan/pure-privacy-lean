module

public import ListDecoding.CertificateCompact

/-!
# The best certificate score and its full-radius ball
-/

@[expose] public section

open Finset Metric

namespace ListDecoding

noncomputable def ownSketchDeficit {q : ℕ} (c : CertificateProgramParams)
    (X : QData c.layout.records c.layout.dimension) (Z : Fin q → ℕ → ℕ → ℚ)
    (lam : ℝ) (k : ℕ) : ℝ :=
  cappedDeficit ((k : ℝ) + 1 / lam) (certificateAtOwnSketch (rawCertificateSystem c Z) X k)

noncomputable def bestCertificateScore {q : ℕ} (c : CertificateProgramParams)
    (X : QData c.layout.records c.layout.dimension) (Z : Fin q → ℕ → ℕ → ℚ)
    (lam : ℝ) (m : ℕ) (hm : 0 < m) : ℝ :=
  (Finset.range m).sup' (Finset.nonempty_range_iff.mpr hm.ne') fun i =>
    ((i + 1 : ℕ) : ℝ) - ownSketchDeficit c X Z lam (i + 1)

theorem bestCertificateScore_ge {q : ℕ} (c : CertificateProgramParams)
    (X : QData c.layout.records c.layout.dimension) (Z : Fin q → ℕ → ℕ → ℚ)
    {lam : ℝ} (hlam : 0 < lam) {m : ℕ} (hm : 0 < m)
    (i : ℕ) (hi : i < m) (θ : Vec q) :
    certificateScore (rawCertificateSystem c Z) X lam θ (i + 1) ≤
      bestCertificateScore c X Z lam m hm := by
  have h := cappedDeficit_ownSketch_le (rawCertificateSystem c Z) X
    (cap := ((i + 1 : ℕ) : ℝ) + 1 / lam) (by positivity) ((i + 1 : ℕ) : ℝ) θ
  unfold certificateScore certificateDeficit
  apply (sub_le_sub_left h _).trans
  exact Finset.le_sup' (fun j => ((j + 1 : ℕ) : ℝ) - ownSketchDeficit c X Z lam (j + 1))
    (Finset.mem_range.mpr hi)

theorem scoreCertificate_ball {q : ℕ} {c : CertificateProgramParams}
    {X : QData c.layout.records c.layout.dimension} {Z : Fin q → ℕ → ℕ → ℚ}
    {k T : ℝ} {quo : Vec q}
    {L : SelectionPoly c.layout.records c.layout.Auxiliary →ₗ[ℝ] ℝ}
    (h : ScoreCertificate (rawCertificateSystem c Z) X k T quo L)
    (hT : 0 ≤ T) (hν : (0 : ℝ) ≤ c.nu) (hslack : (c.nu : ℝ) * T ≤ (c.eta : ℝ) / 4) :
    let S := rawCertificateSystem c Z
    ∀ z ∈ closedBall (S.sketch L) (S.η : ℝ),
      z ∈ closedBall 0 (2 * (c.R : ℝ) ^ 2 + (c.eta : ℝ)) ∧
        ScoreCertificate S X k T z L := by
  intro S z hz
  have hz' : ‖z - S.sketch L‖ ≤ (c.eta : ℝ) := by
    rw [mem_closedBall, dist_eq_norm] at hz
    exact hz
  have hnorm := h.radius
  change ‖S.sketch L‖ ≤ 2 * (c.R : ℝ) ^ 2 - (c.eta : ℝ) / 4 + (c.nu : ℝ) * T at hnorm
  have hb : ‖z‖ ≤ ‖z - S.sketch L‖ + ‖S.sketch L‖ := by
    calc
      _ = ‖z - S.sketch L + S.sketch L‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  refine ⟨mem_closedBall_zero_iff.mpr (by linarith only [hz', hb, hnorm, hslack]), ?_⟩
  refine {h with proximity := ?_}
  change ‖S.sketch L - z‖ ≤ (c.eta : ℝ) + (c.nu : ℝ) * T
  rw [norm_sub_rev]
  exact hz'.trans (le_add_of_nonneg_right (mul_nonneg hν hT))

theorem exists_bestCertificateBall {q : ℕ} (c : CertificateProgramParams)
    (X : QData c.layout.records c.layout.dimension) (Z : Fin q → ℕ → ℕ → ℚ)
    {lam : ℝ} (hlam : 0 < lam) {m : ℕ} (hm : 0 < m) (hD : 2 ≤ c.degree)
    (hν : (0 : ℝ) ≤ c.nu) (hM : (0 : ℝ) ≤ c.momentRadius)
    (hslack : (c.nu : ℝ) * ((m : ℝ) + 1 / lam) ≤ (c.eta : ℝ) / 4)
    (hbest : 0 < bestCertificateScore c X Z lam m hm) :
    ∃ j < m, ∃ orig : Vec q, ∀ z ∈ closedBall orig (c.eta : ℝ),
      z ∈ closedBall 0 (2 * (c.R : ℝ) ^ 2 + (c.eta : ℝ)) ∧
      bestCertificateScore c X Z lam m hm ≤
        certificateScore (rawCertificateSystem c Z) X lam z (j + 1) := by
  let S := rawCertificateSystem c Z
  obtain ⟨j, hj, hval⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_range_iff.mpr hm.ne')
    (fun i => ((i + 1 : ℕ) : ℝ) - ownSketchDeficit c X Z lam (i + 1))
  have hj' := Finset.mem_range.mp hj
  let cap := ((j + 1 : ℕ) : ℝ) + 1 / lam
  let σ := ownSketchDeficit c X Z lam (j + 1)
  change bestCertificateScore c X Z lam m hm = ((j + 1 : ℕ) : ℝ) - σ at hval
  have hcap : 0 ≤ cap := by dsimp only [cap]; positivity
  have hpos := cappedDeficit_bounds hcap (certificateAtOwnSketch S X ((j + 1 : ℕ) : ℝ))
  have hσ : 0 ≤ σ := hpos.1
  have hσcap : σ ≤ cap := hpos.2
  have hattain := cappedDeficit_attained c X Z ((j + 1 : ℕ) : ℝ) cap hD hcap hν hM id continuous_id
  have hcases : σ = cap ∨ ∃ L, ScoreCertificate S X (j + 1 : ℕ) σ (S.sketch L) L := hattain
  rcases hcases with he | ⟨L, hL⟩
  · rw [he] at hval
    have hh : 0 < 1 / lam := one_div_pos.mpr hlam
    dsimp only [cap] at hval
    linarith only [hbest, hval, hh]
  · refine ⟨j, hj', S.sketch L, fun z hz => ?_⟩
    have hsub : ((j + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt hj'
    have hle : cap ≤ (m : ℝ) + 1 / lam := by dsimp only [cap]; linarith
    have hbudget := (mul_le_mul_of_nonneg_left (hσcap.trans hle) hν).trans hslack
    obtain ⟨hball, hcert⟩ := scoreCertificate_ball hL hσ hν hbudget z hz
    refine ⟨hball, ?_⟩
    have hdef : certificateDeficit S X lam (j + 1) z ≤ σ :=
      cappedDeficit_le (Feasible := fun T => ∃ Λ, ScoreCertificate S X (j + 1 : ℕ) T z Λ)
        hcap hσ ⟨L, hcert⟩
    rw [hval]
    exact sub_le_sub_left hdef _

end ListDecoding
