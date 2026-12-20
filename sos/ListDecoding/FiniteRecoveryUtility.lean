module

public import ListDecoding.MainScoreRawUtility
public import ListDecoding.CertificateMainUtility
public import ListDecoding.FiniteUtilityPrecision
public import ListDecoding.FiniteBlockBounds
public import ListDecoding.MainInlierMoments
public import ListDecoding.ScoreSearchSound

/-! Deterministic projection utility conditional on a good first-stage score. -/

@[expose] public section

namespace ListDecoding

open MvPolynomial SoS SoS.Solver Finset Matrix RawCertificate MaxCut
open NumericalDecode Recovery CertificateMomentMatrices
open scoped BigOperators

noncomputable section

/-- Record reader used by `finiteSketchWithMap`. -/
def finiteRecoveryClipped (Rbar : ℚ) (d : ℕ) (X : List (List ℚ)) (i j : ℕ) : ℚ :=
  if hj : j < d then (clipPoint Rbar (listPoint d (X.getD i []))) ⟨j, hj⟩ else 0

private theorem frameLift_gap_norm {d k : ℕ} (U : Matrix (Fin d) (Fin k) ℝ) (μ : Vec d) :
    ‖frameMul U (frameMul Uᵀ μ) - μ‖ =
      Real.sqrt (((1 - U * Uᵀ) *ᵥ (fun j => μ j)) ⬝ᵥ ((1 - U * Uᵀ) *ᵥ (fun j => μ j))) := by
  apply Eq.symm
  rw [← Real.sqrt_sq (norm_nonneg (frameMul U (frameMul Uᵀ μ) - μ))]
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  have h : (frameMul U (frameMul Uᵀ μ) - μ) j = -((1 - U * Uᵀ) *ᵥ (fun j => μ j)) j := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    change (U *ᵥ (Uᵀ *ᵥ fun i => μ i)) j - μ j =
      -((fun i => μ i) - U *ᵥ (Uᵀ *ᵥ fun i => μ i)) j
    rw [Pi.sub_apply]
    ring
  rw [h]
  ring

private theorem correctRecoveryWith_of_scoreSolver {d q : ℕ}
    (solve : SoS.Solver.Input → SoS.Solver.Output) (hsolve : ScoreSolverCorrect solve)
    (Z : Fin q → Matrix (Fin d) (Fin d) ℚ) (θ : QPoint q) {η : ℚ} (hη : 0 < η) (B : ℚ) :
    CorrectRecovery Z θ (3 * η / 2) B (η / 16) (runRecoveryWith solve Z θ (3 * η / 2) B (η / 16)) := by
  refine correctRecovery_of_solver Z θ _ B (by positivity) (by positivity) ?_
  let r : ℚ := 3 * η / 2
  let γ := recoveryTolerance (rawSketchConstraint Z θ r) (η / 16)
  change Correct (recoveryProblem Z θ B r) γ γ (solve (recoveryProblem Z θ B r, γ, γ))
  have hγ : 0 < γ := recoveryTolerance_pos _ (by positivity)
  exact hsolve _ (recoveryProblem_valid Z θ r B) _ _ hγ hγ

set_option maxHeartbeats 4000000 in
/-- On a cap-bounded attained score certificate of sufficiently high level
and overlap, the actual rational recovery returns an orthonormal frame
and its projection loses at most `8 · errorFactor`. -/
theorem finiteRecoverWithMap_of_score (c : FiniteConstants) (p : Parameters) (n d T ell : ℕ)
    (hv : p.Valid n d 1) (hMass : 2 ≤ (p.α : ℝ) ^ 2 * (n : ℝ))
    (hDegree : 6 ≤ c.degreeMultiplier) (hPrecision : 100 ≤ c.precisionMultiplier)
    (solve : SoS.Solver.Input → SoS.Solver.Output) (hsolve : ScoreSolverCorrect solve)
    (X : List (List ℚ)) (μ : Vec d) (hμ : ‖μ‖ ≤ (p.R : ℝ))
    (I : Finset (Fin n)) (hI : I.card = inlierCount p.α n) :
    let cfg := chooseFiniteParameters c p n d T ell
    let data := finiteRecoveryClipped cfg.Rbar d X
    let cert := cfg.certificate
    ∀ (Z : Fin (cfg.signsSide ^ 2) → Matrix (Fin d) (Fin d) ℚ) (θ : QPoint (cfg.signsSide ^ 2))
      (L : SelectionPoly n cert.layout.Auxiliary →ₗ[ℝ] ℝ) (level σ : ℝ),
      RIP (realSketch Z) (4 * finiteRecoveryRank p) (1 / 10) →
      ScoreCertificate (rawCertificateSystem cert (utilitySketchRows Z)) (fun i j => data i j)
        level σ (ofRat θ) L →
      0 ≤ σ → σ ≤ (cfg.score.cap cfg.score.levels : ℝ) →
      (959 / 1024 : ℝ) * (cert.inliers : ℝ) ≤ level → level ≤ (cert.inliers : ℝ) →
      (p.α : ℝ) / 2 < L (∑ i ∈ I, MvPolynomial.X (.inl i)) / (cert.inliers : ℝ) →
      MomentBound (fun i : Fin n => ofRat (fun j : Fin d => data i j)) I μ p.t cert.momentUpper →
      ∃ U : Matrix (Fin d) (Fin (min cfg.rank d)) ℚ,
        finiteRecoverWithMap solve cfg d rfl Z θ = some U ∧ Uᵀ * U = 1 ∧
        let V := U.map (Rat.castHom ℝ)
        ‖frameMul V (frameMul Vᵀ μ) - μ‖ ≤ 8 * errorFactor p.model p.t (p.α : ℝ) := by
  intro cfg data cert Z θ L level σ hRIP hCert hσ hσCap hLevel hLevelMax hOverlap hEmp
  let a : Layout := ⟨n,d,p.t⟩
  let α : ℝ := p.α
  let A := utilityEnvelope n d (cfg.Rbar : ℝ)
  let δ := (cert.nu : ℝ) * σ
  let countSlack := (1 + (cert.inliers : ℝ) - level) * δ
  let e := utilityNumericalError n d p.t (cfg.Rbar : ℝ) (cert.nu : ℝ) (cfg.score.cap cfg.score.levels : ℝ)
  let F := scoreRawEvaluation a L
  have hαQ := hv.2.2.2.2.1
  have hα₁Q := hv.2.2.2.2.2.1
  have hα : 0 < α := by unfold α; exact_mod_cast hαQ
  have hα₁ : α ≤ 1 := by unfold α; exact_mod_cast hα₁Q
  have hαn : 1 ≤ α * (n : ℝ) := by
    have hh : α ^ 2 * (n : ℝ) ≤ α * (n : ℝ) := by
      rw [pow_two]
      simpa only [mul_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hα₁ hα.le) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    exact (by norm_num : (1 : ℝ) ≤ 2).trans (hMass.trans hh)
  have hPublic := chooseFiniteTraceDecoder c p n d T ell hv hαn hDegree
  have hPrec := chooseFinitePrecision c p n d T ell hv hαn hPrecision
  have hSmall := chooseFinitePrecision_small c p n d T ell hv hαn hPrecision
  obtain ⟨hn, hd, ht, htEven, _, _, _, _, _, _, hR, _⟩ := hv
  obtain ⟨hD, hRbar, hηR, hA, hN, hDim, hT, hRbarA, hαI, hηI, hηA,
    hm, hmA, hmEq, hG₀, hG, hKcap, hK₀, hK, hKμ, hCap, hj, hj₂, hμvar, hκ, hκμ, hQ, hEta, hMuScale, hr, hs⟩ := hPublic
  obtain ⟨_, he, hN3, hBudget⟩ := hPrec
  have ⟨hδ, hBudget'⟩ := hBudget σ hσ hσCap
  have hη : 0 < cert.eta := by exact_mod_cast hηR
  have hLevel₀ : 0 ≤ level := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 959 / 1024)
    ((by norm_num : (0 : ℝ) ≤ 1).trans hm)).trans hLevel
  have hLevel' : (9 / 10 : ℝ) * (α * (n : ℝ)) ≤ level := by
    rw [← hmEq]
    exact (mul_le_mul_of_nonneg_right (by norm_num : (9 / 10 : ℝ) ≤ 959 / 1024)
      ((by norm_num : (0 : ℝ) ≤ 1).trans hm)).trans hLevel
  have ⟨hc₀, hc⟩ := utilityCountDefect hA hmA hLevel₀ hLevelMax hδ
  let k := p.t / 2 - 1
  have hOrder : a.order = 2 * k + 2 := by
    obtain ⟨j, hj⟩ := htEven
    change p.t = 2 * (p.t / 2 - 1) + 2
    omega
  have hHalf : p.t / 2 = k + 1 := by unfold k; omega
  have hMomentCap : (cert.momentUpper : ℝ) = utilityTraceCap p ^ (k + 1) := by
    rw [← hHalf]
    exact hKcap
  have hY : ∑ l : Fin d, (μ l) ^ 2 ≤ A ^ 2 := by
    have hRle : p.R ≤ cfg.Rbar := by
      change p.R ≤ finiteFarBound p n
      unfold finiteFarBound
      exact le_add_of_nonneg_right (by positivity)
    have hRleR : (p.R : ℝ) ≤ cfg.Rbar := by exact_mod_cast hRle
    rw [← EuclideanSpace.real_norm_sq_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hμ.trans hRleR).trans hRbarA) 2
  have hRbarQ : 0 ≤ cfg.Rbar := by
    have h : (0 : ℝ) ≤ cfg.Rbar := (by norm_num : (0 : ℝ) ≤ 1).trans hRbar
    exact_mod_cast h
  have hXnorm (i : Fin n) : (∑ l : Fin d, (data i l : ℝ) ^ 2) ≤ (cfg.Rbar : ℝ) ^ 2 := by
    have hc := clipPoint_norm_le cfg.Rbar hRbarQ (listPoint d (X.getD i []))
    have h := pow_le_pow_left₀ (norm_nonneg _) hc 2
    rw [EuclideanSpace.real_norm_sq_eq] at h
    simpa [data, finiteRecoveryClipped, ofRat] using h
  have hIR : (I.card : ℝ) = (cert.inliers : ℝ) := by
    change (I.card : ℝ) = (((inlierCount p.α n : ℕ) : ℚ) : ℝ)
    exact_mod_cast hI
  have hEmp' (u : Fin d → ℝ) (hu : u ⬝ᵥ u = 1) :
      (∑ i ∈ I, (((scoreDataMatrix a data)ᵀ *ᵥ u) i - (fun j => μ j) ⬝ᵥ u) ^ p.t) ≤
        (cert.inliers : ℝ) * (cert.momentUpper : ℝ) := by
    have hOrder' : 2 * (k + 1) = p.t := by change p.t = 2 * k + 2 at hOrder; omega
    have hMoment : MomentBound (fun i : Fin n => ofRat (fun j : Fin d => data i j)) I μ (2 * (k + 1))
        cert.momentUpper := hOrder' ▸ hEmp
    have hh := momentBound_eval_sum hMoment u
    have hu' : (∑ j, u j ^ 2) = 1 := by simpa only [pow_two, dotProduct] using hu
    rw [hOrder', hu', one_pow, mul_one, hIR, ← div_eq_inv_mul] at hh
    have hh' := (div_le_iff₀ (zero_lt_one.trans_le hm)).mp hh
    rw [mul_comm] at hh'
    refine le_trans (le_of_eq (Finset.sum_congr rfl (fun i hi => ?_))) hh'
    congr 1
    rw [scoreDataMatrix_projection, dotProduct, ← sum_sub_distrib]
    exact Finset.sum_congr rfl fun j hj => by
      change (data i j : ℝ) * u j - μ j * u j = ((data i j : ℝ) - μ j) * u j
      ring
  have hRows := hCert.utilityRawRows
  have hMsk : ‖sketch (realSketch Z) (secondMoment F (scoreMean a)) - realTarget θ‖ ≤
      5 * (cert.eta : ℝ) / 4 := by
    have heq : sketch (realSketch Z) (secondMoment F (scoreMean a)) =
        (rawCertificateSystem cert (utilitySketchRows Z)).sketch L := scoreRawEvaluation_sketch cert Z L
    have h := hCert.proximity
    change ‖(rawCertificateSystem cert (utilitySketchRows Z)).sketch L - realTarget θ‖ ≤
      (cert.eta : ℝ) + δ at h
    have hδsmall : δ ≤ (cert.eta : ℝ) / 100 :=
      (mul_le_mul_of_nonneg_left hσCap hSmall.1.le).trans hSmall.2.2.1
    change 0 < (cert.eta : ℝ) at hηR
    exact heq.symm ▸ (h.trans (by linarith only [hηR, hδsmall]))
  have hOverlap' : α / 2 < F (∑ i ∈ I, scoreWeight a i) / (cert.inliers : ℝ) := by
    have heq : F (∑ i ∈ I, scoreWeight a i) = L (∑ i ∈ I, MvPolynomial.X (.inl i)) :=
      scoreRawEvaluation_overlap a L I
    exact heq.symm ▸ hOverlap
  have hG₀Q : 0 ≤ cert.momentGramScale := by
    change (0 : ℝ) ≤ cert.momentGramScale at hG₀
    exact_mod_cast hG₀
  have hUtils := certificateDecode_of_rawCertificate a data cert.inliers cert.momentUpper cert.momentGramScale
    cert.covarianceUpper cert.eta cert.R k 2 cert.degree (finiteRecoveryRank p) cfg.rank (cfg.signsSide ^ 2) hOrder hd
    (α := α) (e := e) (Rbar := (cfg.Rbar : ℝ)) (A := A) (j := utilityExponent p.model)
    (Q := utilityTailCoefficient p.model) (μ := finiteUtilityVariance p) (K := utilityTraceCap p)
    (level := level) (δ := δ) (c := countSlack)
    hα hα₁ hη hR hRbar he hN3 hA hN hDim hT hRbarA hαI hηI hηA hm hmA hmEq hδ hc₀ hc
    hG₀Q hG hBudget' hMomentCap hK₀ hK hKμ hCap.le hj hj₂ hμvar hκ hκμ hQ hEta hMuScale
    hMass hLevel' hLevelMax hr hs hXnorm F hRows.one hD hRows.positive hRows.countHigh hRows.countLow
    hRows.select hRows.complement (fun i => (hRows.boolean i).1) (fun i => (hRows.boolean i).2)
    hRows.moment hRows.agreement hRows.covariance hRows.radius solve Z θ hRIP hMsk
    (correctRecoveryWith_of_scoreSolver solve hsolve Z θ hη _) (fun j => μ j) I hIR hY hOverlap' hEmp'
  let P := approximateDecodeWith solve Z θ cert.eta (4 * cert.R ^ 2) cfg.rank
  have hRank : P.rank = min cfg.rank d := hUtils.1
  have hrPosR : (0 : ℝ) < cfg.rank := by
    exact (mul_pos (by linarith only [hQ]) (Real.rpow_pos_of_pos hα _)).trans_le hr
  have hrPos : 0 < cfg.rank := by exact_mod_cast hrPosR
  have hmin : 0 < min cfg.rank d := lt_min hrPos hd
  have hPE : P = (finiteRecoverWithMap solve cfg d rfl Z θ).elim 0 (fun W => W * Wᵀ) :=
    approximateDecodeWith_eq_columns solve Z θ cert.eta (4 * cert.R ^ 2) cfg.rank
  cases hU : finiteRecoverWithMap solve cfg d rfl Z θ with
  | none =>
    rw [hU, Option.elim_none] at hPE
    rw [hPE, Matrix.rank_zero] at hRank
    omega
  | some U =>
    rw [hU, Option.elim_some] at hPE
    refine ⟨U, rfl, approximateColumns_orthonormal solve Z θ hη _ cfg.rank hd hU, ?_⟩
    intro V
    have hErr := hUtils.2.2.2
    change Real.sqrt (((1 - P.map (Rat.castHom ℝ)) *ᵥ fun j => μ j) ⬝ᵥ
      ((1 - P.map (Rat.castHom ℝ)) *ᵥ fun j => μ j)) ≤ _ at hErr
    rw [hPE, Matrix.map_mul, Matrix.transpose_map] at hErr
    rw [frameLift_gap_norm]
    simpa only [errorFactor, utilityExponent, V, α, mul_assoc] using hErr

end

end ListDecoding
