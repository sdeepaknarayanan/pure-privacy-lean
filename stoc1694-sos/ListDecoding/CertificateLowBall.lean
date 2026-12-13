module

public import ListDecoding.ScoreSearchSound

/-!
# The finite low-scoring ball of A.59
-/

@[expose] public section

open MvPolynomial Matrix Finset Metric

namespace ListDecoding

/-- Omitting the query is equivalent to putting it at the witness's actual sketch. -/
def certificateAtOwnSketch {n d q : ℕ} {ι : Type} (S : CertificateSystem n d q ι)
    (X : QData n d) (k T : ℝ) : Prop :=
  ∃ L, ScoreCertificate S X k T (S.sketch L) L

theorem ScoreCertificate.atOwnSketch {n d q : ℕ} {ι : Type}
    {S : CertificateSystem n d q ι} {X : QData n d} {k T : ℝ} {θ : Vec q}
    {L : SelectionPoly n ι →ₗ[ℝ] ℝ}
    (h : ScoreCertificate S X k T θ L) : ScoreCertificate S X k T (S.sketch L) L :=
  { h with proximity := by simpa only [sub_self, norm_zero] using (norm_nonneg _).trans h.proximity }

theorem cappedDeficit_ownSketch_le {n d q : ℕ} {ι : Type}
    (S : CertificateSystem n d q ι) (X : QData n d) {cap : ℝ} (hcap : 0 ≤ cap)
    (k : ℝ) (θ : Vec q) :
    cappedDeficit cap (certificateAtOwnSketch S X k) ≤
      cappedDeficit cap (fun T => ∃ L, ScoreCertificate S X k T θ L) := by
  apply cappedDeficit_shift hcap le_rfl
  intro T hT hTc h
  obtain ⟨L, hL⟩ := h
  exact ⟨L, hL.atOwnSketch⟩

theorem ofRat_evalAffineScalar {n : ℕ} (a : AffineScalar n) (y : Fin n → ℚ) :
    (evalAffineScalar a y : ℝ) = a.constant + ∑ j, (a.linear j : ℝ) * (y j : ℝ) := by
  unfold evalAffineScalar
  push_cast
  rw [← List.ofFn_eq_map]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, Rat.cast_mul]

theorem solveCertificateAt_ownSketch {q : ℕ} {p : CertificateProgramParams}
    (solve : SoS.Solver.Input → SoS.Solver.Output) (hsolve : ScoreSolverCorrect solve)
    (hv : CertificateSearchValid p) {X : ℕ → ℕ → ℚ} {Z : Fin q → ℕ → ℕ → ℚ}
    {k T a : ℚ} (hk : k ≤ p.inliers) (hT : 0 ≤ T) (ha : 0 < a)
    {y : Fin p.moments → ℚ} (hs : solveCertificateAt solve p X Z k T a none = some y) :
    let v := fun i : Fin q => evalAffineScalar
      (rawAffine p.layout.size p.degree (rawSketch p.layout Z i)) y
    ∃ L, ScoreCertificate (rawCertificateSystem p Z) (fun i j => X i j)
      k ((T : ℝ) + a) (ofRat v) L ∧ (rawCertificateSystem p Z).sketch L = ofRat v := by
  let v := fun i : Fin q => evalAffineScalar (rawAffine p.layout.size p.degree (rawSketch p.layout Z i)) y
  let yy : Fin p.moments → ℝ := fun i => (y i : ℝ)
  have hh := solveCertificateAt_feasible solve hsolve p X Z k T a none hk
    (hv.positive hT).1.le (mul_pos hv.slack ha) ha hs
  have hsk : certificateSketch p Z yy = ofRat v := by
    ext i
    change normalizedMomentMap p.layout.size p.degree yy ((rawSketch p.layout Z i).toPoly p.layout.size) =
      ((v i : ℚ) : ℝ)
    rw [show (v i : ℝ) = _ from ofRat_evalAffineScalar _ y]
    exact (rawAffine_value _ yy).symm
  obtain ⟨hM, hS, hR, hθ⟩ := hv.positive (add_nonneg hT ha.le)
  have hp : ‖certificateSketch p Z yy - ofRat v‖ ≤ ((p.eta + p.nu * (T + a) : ℚ) : ℝ) := by
    rw [hsk, sub_self, norm_zero]
    exact_mod_cast hθ.le
  have hh' := hh.withProximity hθ hp
  refine ⟨rawCertificateEvaluation p yy, ?_, ?_⟩
  · simpa only [Rat.cast_add] using hh'.scoreCertificate hM hS hR hθ
  · rw [← hsk]
    ext i
    exact rawCertificateEvaluation_sketch p Z yy i

set_option maxHeartbeats 1800000 in
/-- The rational low-ball search supplies all the bounds used in the level oracle. -/
theorem certificateLowBall_valid {q : ℕ} {p : CertificateProgramParams}
    (solve : SoS.Solver.Input → SoS.Solver.Output) (hsolve : ScoreSolverCorrect solve)
    (hv : CertificateSearchValid p) (X : ℕ → ℕ → ℚ) (Z : Fin q → ℕ → ℕ → ℚ)
    (k : ℕ) (temperature accuracy : ℚ) (hk : (k : ℚ) ≤ p.inliers)
    (hl : 0 < temperature) (ha : 0 < accuracy)
    (hslack : p.nu * ((k : ℚ) + 1 / temperature) ≤ p.eta / 4) :
    let cap := (k : ℚ) + 1 / temperature
    let result := certificateLowBall solve p X Z k cap accuracy
    let deficit := certificateDeficit (rawCertificateSystem p Z) (fun i j => X i j) (temperature : ℝ)
      (level := k)
    (0 ≤ result.1 ∧ result.1 ≤ cap) ∧
    (∀ z, (result.1 : ℝ) ≤ deficit z + (accuracy : ℝ) / 8) ∧
    (closedBall (ofRat result.2) ((p.eta : ℝ) / 2) ⊆
      closedBall 0 (2 * (p.R : ℝ) ^ 2 + p.eta) ∩ {z | deficit z ≤ (result.1 : ℝ) + accuracy / 32}) := by
  let cap := (k : ℚ) + 1 / temperature
  let res := accuracy / 32
  let test := fun T => solveCertificateAt solve p X Z k T res none
  let btest := fun T => (test T).isSome
  let step := scoreBisectionSteps cap res
  let interval := scoreInterval btest cap step
  let S := rawCertificateSystem p Z
  let F := certificateAtOwnSketch S (fun i j => X i j) (k : ℝ)
  let σ := cappedDeficit (cap : ℝ) F
  let deficit := certificateDeficit S (fun i j => X i j) (temperature : ℝ) (level := k)
  have hc : 0 ≤ cap := by dsimp only [cap]; positivity
  have hc' : (0 : ℝ) ≤ cap := by exact_mod_cast hc
  have hr : 0 < res := by dsimp only [res]; positivity
  have ha' : (0 : ℝ) < accuracy := by exact_mod_cast ha
  have hvν : (0 : ℝ) ≤ S.ν := by
    change (0 : ℝ) ≤ (p.nu : ℝ)
    exact_mod_cast hv.slack.le
  have hvM : (0 : ℝ) ≤ S.momentRadius := by
    change (0 : ℝ) ≤ (p.momentRadius : ℝ)
    exact_mod_cast hv.momentRadius.le
  have hk' : (k : ℝ) ≤ S.inliers := by
    change (k : ℝ) ≤ (p.inliers : ℝ)
    exact_mod_cast hk
  have heta : (0 : ℝ) < p.eta := by exact_mod_cast hv.tolerance
  have hcapCast : (cap : ℝ) = (k : ℝ) + 1 / (temperature : ℝ) := by
    dsimp only [cap]
    push_cast
    rfl
  have hσ (z : Vec q) : σ ≤ deficit z := by
    dsimp only [deficit, certificateDeficit, σ, F]
    rw [hcapCast]
    exact cappedDeficit_ownSketch_le _ _ (by rw [← hcapCast]; exact hc') _ _
  have hcapAll (z : Vec q) : deficit z ≤ (cap : ℝ) := by
    dsimp only [deficit, certificateDeficit]
    rw [← hcapCast]
    exact (cappedDeficit_bounds hc' _).2
  have accept (T : ℚ) (hT : 0 ≤ T) (hF : F (T : ℝ)) : btest T = true := by
    obtain ⟨L, hL⟩ := hF
    apply solveCertificateAt_of_score solve hsolve hv (X := X) (Z := Z) (θ := none) hT hr
      (by simp)
    push_cast
    exact hL
  have reject (T : ℚ) (hT : 0 ≤ T) (hC : T ≤ cap) (hb : btest T = false) : (T : ℝ) ≤ σ := by
    apply cappedDeficit_ge_of_not_accepted hc hC
    intro T' hT' hF hbelow
    obtain ⟨L, hL⟩ := hF
    have hm := hL.threshold_mono hk' hT' hbelow.le hvν hvM
    rw [accept T hT ⟨L, hm⟩] at hb
    contradiction
  have loFacts := scoreInterval_bounds btest hc step
  have hlo : (interval.1 : ℝ) ≤ σ := by
    rcases scoreInterval_lower_zero_or_rejected btest cap step with he | he
    · have h := (cappedDeficit_bounds hc' F).1
      dsimp only [interval]
      rw [he, Rat.cast_zero]
      exact h
    · exact reject interval.1 loFacts.1 (loFacts.2.1.trans loFacts.2.2) he
  have hwidth : (interval.2 : ℝ) - (interval.1 : ℝ) ≤ (accuracy : ℝ) / 32 := by
    have hh := scoreBisectionSteps_width btest hc hr
    dsimp only [interval, step, res]
    exact_mod_cast hh
  have origin (hm : (cap : ℝ) ≤ σ + (accuracy : ℝ) / 8) :
      (0 ≤ cap ∧ cap ≤ cap) ∧
        (∀ z, (cap : ℝ) ≤ deficit z + (accuracy : ℝ) / 8) ∧
        closedBall (ofRat (0 : QPoint q)) ((p.eta : ℝ) / 2) ⊆
          closedBall 0 (2 * (p.R : ℝ) ^ 2 + p.eta) ∩
            {z | deficit z ≤ (cap : ℝ) + accuracy / 32} := by
    refine ⟨⟨hc, le_rfl⟩, fun z => hm.trans (add_le_add_left (hσ z) _), ?_⟩
    intro z hz
    have hz0 : ‖z‖ ≤ (p.eta : ℝ) / 2 := by
      have h0 : ofRat (0 : QPoint q) = 0 := by
        ext i
        change ((0 : ℚ) : ℝ) = 0
        norm_num
      rwa [h0, mem_closedBall_zero_iff] at hz
    exact ⟨mem_closedBall_zero_iff.mpr (by nlinarith only [hz0, heta, sq_nonneg (p.R : ℝ)]),
      (hcapAll z).trans (le_add_of_nonneg_right (by positivity))⟩
  change (0 ≤ (certificateLowBall solve p X Z k cap accuracy).1 ∧
      (certificateLowBall solve p X Z k cap accuracy).1 ≤ cap) ∧
    (∀ z, ((certificateLowBall solve p X Z k cap accuracy).1 : ℝ) ≤ deficit z + (accuracy : ℝ) / 8) ∧
    closedBall (ofRat (certificateLowBall solve p X Z k cap accuracy).2) ((p.eta : ℝ) / 2) ⊆
      closedBall 0 (2 * (p.R : ℝ) ^ 2 + p.eta) ∩
        {z | deficit z ≤ ((certificateLowBall solve p X Z k cap accuracy).1 : ℝ) + accuracy / 32}
  have hdef : certificateLowBall solve p X Z k cap accuracy =
      match test cap with
      | none => (cap, 0)
      | some _ =>
        if cap ≤ interval.2 + accuracy / 16 then (cap, 0)
        else match test interval.2 with
          | none => (cap, 0)
          | some y => (interval.2, fun i =>
            evalAffineScalar (rawAffine p.layout.size p.degree (rawSketch p.layout Z i)) y) := rfl
  rw [hdef]
  cases ht : test cap with
  | none =>
    have hb : btest cap = false := by simp [btest, ht]
    have h := reject cap hc le_rfl hb
    exact origin (by linarith only [h, ha'])
  | some y =>
    have hb : btest cap = true := by simp [btest, ht]
    by_cases hnear : cap ≤ interval.2 + accuracy / 16
    · simp only [ite_eq_left hnear]
      have hnear' : (cap : ℝ) ≤ (interval.2 : ℝ) + (accuracy : ℝ) / 16 := by exact_mod_cast hnear
      exact origin (by linarith only [hnear', hlo, hwidth, ha'])
    · simp only [ite_eq_right hnear]
      have hs := scoreInterval_upper_success btest cap step hb
      have hs' : (test interval.2).isSome := hs
      obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.mp hs'
      rw [hy']
      let v := fun i : Fin q => evalAffineScalar (rawAffine p.layout.size p.degree (rawSketch p.layout Z i)) y'
      have hh := solveCertificateAt_ownSketch solve hsolve hv hk
        (loFacts.1.trans loFacts.2.1) hr hy'
      obtain ⟨L, hL, hLsk⟩ := hh
      refine ⟨⟨loFacts.1.trans loFacts.2.1, loFacts.2.2⟩, ?_, ?_⟩
      · intro z
        linarith only [hlo, hwidth, hσ z, ha']
      · intro z hz
        have hdist : ‖z - ofRat v‖ ≤ (p.eta : ℝ) / 2 := by
          simpa only [mem_closedBall, dist_eq_norm] using hz
        have hpos : (0 : ℝ) ≤ (interval.2 : ℝ) + (res : ℝ) := by
          apply add_nonneg
          · exact_mod_cast loFacts.1.trans loFacts.2.1
          · exact_mod_cast hr.le
        have htcap : interval.2 + res ≤ cap := by
          have hh := lt_of_not_ge hnear
          dsimp only [res]
          linarith only [hh, ha]
        have hbudget := (mul_le_mul_of_nonneg_left htcap hv.slack.le).trans hslack
        have hb' : (p.nu : ℝ) * ((interval.2 : ℝ) + (res : ℝ)) ≤ (p.eta : ℝ) / 4 := by
          exact_mod_cast hbudget
        have hn : ‖ofRat v‖ ≤ 2 * (p.R : ℝ) ^ 2 := by
          have hrad := hL.radius
          rw [hLsk] at hrad
          change ‖ofRat v‖ ≤ 2 * (p.R : ℝ) ^ 2 - (p.eta : ℝ) / 4 +
            (p.nu : ℝ) * ((interval.2 : ℝ) + (res : ℝ)) at hrad
          linarith only [hrad, hb']
        constructor
        · apply mem_closedBall_zero_iff.mpr
          have ht : ‖z‖ ≤ ‖z - ofRat v‖ + ‖ofRat v‖ := by
            calc
              ‖z‖ = ‖z - ofRat v + ofRat v‖ := by rw [sub_add_cancel]
              _ ≤ _ := norm_add_le _ _
          linarith only [ht, hdist, hn, heta]
        · have hL' : ScoreCertificate S (fun i j => X i j) (k : ℝ)
              ((interval.2 : ℝ) + (res : ℝ)) z L := by
            refine { hL with proximity := ?_ }
            change ‖(rawCertificateSystem p Z).sketch L - z‖ ≤ _
            rw [hLsk, norm_sub_rev]
            exact hdist.trans (by
              change (p.eta : ℝ) / 2 ≤ (p.eta : ℝ) +
                (p.nu : ℝ) * ((interval.2 : ℝ) + (res : ℝ))
              have hn := mul_nonneg hvν hpos
              change 0 ≤ (p.nu : ℝ) * ((interval.2 : ℝ) + (res : ℝ)) at hn
              linarith only [hn, heta])
          have hh := cappedDeficit_le (Feasible := fun T => ∃ L',
              ScoreCertificate S (fun i j => X i j) (k : ℝ) T z L') hc' hpos ⟨L, hL'⟩
          change deficit z ≤ (interval.2 : ℝ) + (accuracy : ℝ) / 32
          dsimp only [deficit, certificateDeficit]
          rw [← hcapCast]
          simpa only [res, Rat.cast_div, Rat.cast_ofNat] using hh

end ListDecoding
