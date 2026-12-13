import Solutions.PolyEvalPublicPrecisionCost
import Solutions.PolyContractEvalRoot
import Solutions.PolyContractEvalBM
import Solutions.PolyContractEvalCoins
import Solutions.PolyContractEvalBranches

set_option autoImplicit false

/-! The exact KST81 evaluator contract, using the checked rational computations
for the finite sources and coins. -/

namespace PurePrivacy1694.KST81

open KSA37 PolyEval PolyEvalRoot

noncomputable section

variable {d γ ε : ℝ}

private def contractEvaluatorFamily (pub : A37Public d γ ε) (n : ℕ) : RatEvaluators n where
  kW := precWalk pub n
  qR := precStart pub n
  approx₀ := bmAtQ n (precStart pub n)
  ahat₀ := fun c => ahatRat n (precStart pub n) c
  Dn₀ := contractNorm (precStart pub n)
  Dn₀Q := fun y => DnRat (precStart pub n) (List.ofFn y)
  Dn₀_rat := contractNorm_rat (precStart pub n)
  qℓ := precProposal pub n
  approx := bmAtQ n (precProposal pub n)
  ahat := fun c => ahatRat n (precProposal pub n) c
  Dn := contractNorm (precProposal pub n)
  DnQ := fun y => DnRat (precProposal pub n) (List.ofFn y)
  Dn_rat := contractNorm_rat (precProposal pub n)
  accEval := acceptanceEval (precWalk pub n)
  accEvalQ := acceptanceQ (precWalk pub n)
  accEval_rat := acceptanceQ_cast (precWalk pub n)
  rProbW := roundingEval (precWalk pub n) pub.prm.M
  rProbW_meas := measurable_roundingEval (precWalk pub n) pub.prm.M
  rProbWQ := roundingQ (precWalk pub n) pub.prm.M
  rProbW_rat := roundingQ_cast (precWalk pub n) pub.prm.M
  kRef := precRef pub n
  kG := precGaussExponent pub n
  qG := precGauss pub n
  approxG := bmAtQ n (precGauss pub n)
  shat := shatRefRat n (precGauss pub n) (precRef pub n) (publicVariance pub n)
  rProbRef := roundingEval (precRef pub n) pub.prm.M
  rProbRef_meas := measurable_roundingEval (precRef pub n) pub.prm.M
  rProbRefQ := roundingQ (precRef pub n) pub.prm.M
  rProbRef_rat := roundingQ_cast (precRef pub n) pub.prm.M
  bV := precCoin n
  numV := contractNumV pub (precCoin n) n
  bL := precCoin n
  numL := contractNumL pub (precCoin n) n
  bR := precCoin n
  numR := contractNumR pub (precCoin n) n

private theorem unaryCost_from_typed {k : ℕ → ℕ}
    (h : PolyComputable Codec.bits Codec.bits (fun w => unary (k w.length))) : UnaryCost k := by
  obtain ⟨f, hf, he⟩ := h
  refine ⟨f, hf, fun n => ?_⟩
  simpa only [Codec.bits_encode, unary, List.length_replicate] using he (unary n)

set_option maxHeartbeats 1000000 in
private theorem contractEvaluatorFamily_computable (pub : A37Public d γ ε) :
    RatEvaluators.Computable (contractEvaluatorFamily pub) := by
  have hWalk := unaryCost_from_typed (poly_precWalk pub)
  have hRef := unaryCost_from_typed (poly_precRef pub)
  have hCoin := unaryCost_from_typed poly_precCoin
  obtain ⟨QR, hQR, eQR⟩ := unaryCost_from_typed (poly_precStart pub)
  obtain ⟨QL, hQL, eQL⟩ := unaryCost_from_typed (poly_precProposal pub)
  obtain ⟨QG, hQG, eQG⟩ := unaryCost_from_typed (poly_precGauss pub)
  obtain ⟨KR, hKR, eKR⟩ := hRef
  have ran (n : ℕ) : (QR (unary n)).length = precStart pub n := by
    rw [eQR n]
    simp [unary]
  have lan (n : ℕ) : (QL (unary n)).length = precProposal pub n := by
    rw [eQL n]
    simp [unary]
  have gan (n : ℕ) : (QG (unary n)).length = precGauss pub n := by
    rw [eQG n]
    simp [unary]
  refine
    { precisions := poly_precisions pub
      approx₀ := poly_bmAtQ (precStart pub) hQR ran
      ahat₀ := poly_contractAhat (precStart pub) hQR eQR
      Dn₀ := poly_contractNorm (precStart pub) hQR eQR
      approx := poly_bmAtQ (precProposal pub) hQL lan
      ahat := poly_contractAhat (precProposal pub) hQL eQL
      Dn := poly_contractNorm (precProposal pub) hQL eQL
      accEval := poly_acceptanceQ_field (precWalk pub) hWalk
      rProbW := poly_roundingQ_field (precWalk pub) hWalk pub.prm.M
      approxG := poly_bmAtQ (precGauss pub) hQG gan
      rProbRef := poly_roundingQ_field (precRef pub) ⟨KR, hKR, eKR⟩ pub.prm.M
      numV := poly_contractNumV_field pub precCoin hCoin
      constants := ?_ }
  obtain ⟨S, hS, eS⟩ := poly_contractShat pub (precGauss pub) (precRef pub) hQG hKR eQG eKR
  obtain ⟨T, hT, eT⟩ := poly_contractCoinSuffix pub precCoin precCoin hCoin hCoin
  refine ⟨fun w => bitPair (S w) (T w), PolyBit.pair hS hT, fun n => ?_⟩
  simp only [eS, eT, contractEvaluatorFamily]

set_option maxHeartbeats 1000000 in
private theorem contractEvaluatorFamily_spec (pub : A37Public d γ ε) (n : ℕ) (hn₀ : pub.prm.n0 ≤ n)
    {Tp : Type} (lowerV lowerW : KSMain.Graph n → ℚ)
    (field : KSMain.Graph n → SignSketch pub.prm.CT n → (Fin n → ℤ) → Tp → ℝ) :
    A37FiniteSpecOK pub (inputsAt pub n lowerV lowerW field)
      ((contractEvaluatorFamily pub n).toFinite _) := by
  let I := inputsAt pub n lowerV lowerW field
  let F := (contractEvaluatorFamily pub n).toFinite I
  change A37FiniteSpecOK pub I F
  have hn : 1 ≤ n := by
    have h := pub.prm.four_le_n0
    omega
  have hhy : 0 < I.hy := by
    change 0 < (mesh pub n : ℝ)
    exact_mod_cast mesh_pos pub hn
  have hM : 0 < I.Mr := by
    change 0 < (pub.prm.M : ℝ)
    exact_mod_cast pub.prm.M_pos
  have hvQ := contractVariance_pos pub (show 0 < n by omega)
  have hvCast : (publicVariance pub n : ℝ) = I.v :=
    publicVariance_cast pub n lowerV lowerW field
  have hv : 0 < I.v := by rw [← hvCast]; exact_mod_cast hvQ
  have hkW : walkPrecision n I.N I.R I.ℓ I.hy I.Mr ≤ precWalk pub n :=
    precWalk_ge pub n lowerV lowerW field
  have hkRef : refPrecision n I.Kref I.R I.v I.Mr ≤ precRef pub n :=
    precRef_ge pub n lowerV lowerW field
  have hW := (walkPrecision_spec n I.N I.R_pos I.ℓ I.hy I.Mr hkW).2
  have hR := (refPrecision_spec n I.Kref I.R_pos I.v hM hkRef).2
  have hshat := shatRefRat_spec n (precGauss pub n) (precRef pub n) (publicVariance pub n) hvQ.le
  rw [hvCast] at hshat
  refine ⟨?_, ?_, hkW, hkRef, le_rfl, le_rfl, le_rfl⟩
  · exact ⟨hn, hhy, hM, hv,
      precStart_eq pub n lowerV lowerW field, precProposal_eq pub n lowerV lowerW field,
      precGauss_eq pub n, hW,
      bmAtQ_spec n (precStart pub n), ahat_spec n (precStart pub n) hn,
      contractNorm_spec (precStart pub n),
      bmAtQ_spec n (precProposal pub n), ahat_spec n (precProposal pub n) hn,
      contractNorm_spec (precProposal pub n),
      acceptanceEval_spec (precWalk pub n),
      roundingEval_spec (precWalk pub n) pub.prm.M, hR,
      precGaussExponent_error pub n lowerV lowerW field,
      bmAtQ_spec n (precGauss pub n), hshat,
      roundingEval_spec (precRef pub n) pub.prm.M,
      contractNumV_spec pub (precCoin n) n lowerV lowerW field,
      contractNumL_spec pub (precCoin n) n lowerV lowerW field,
      contractNumR_spec pub (precCoin n) n lowerV lowerW field⟩
  · exact ⟨bmAtQ_dyadic n (precStart pub n), fun c => ahatRat_dyadic n (precStart pub n) c,
      contractNorm_dyadic (precStart pub n),
      bmAtQ_dyadic n (precProposal pub n), fun c => ahatRat_dyadic n (precProposal pub n) c,
      contractNorm_dyadic (precProposal pub n),
      bmAtQ_dyadic n (precGauss pub n),
      shatRefRat_dyadic n (precGauss pub n) (precRef pub n) (publicVariance pub n),
      acceptanceEval_dyadic (precWalk pub n),
      roundingEval_dyadic (precWalk pub n) pub.prm.M, roundingEval_dyadic (precRef pub n) pub.prm.M,
      contractNumV_le pub (precCoin n) n, contractNumL_le pub (precCoin n) n,
      contractNumR_le pub (precCoin n) n⟩

/-- Discharge the rational evaluator and finite dyadic coin contract of Theorem 1.1. -/
theorem contractEvaluators {d γ ε : ℝ} : ∀ pub : A37Public d γ ε, ContractEvaluators pub := by
  intro pub
  refine ⟨contractEvaluatorFamily pub, contractEvaluatorFamily_computable pub, ?_⟩
  intro n hn _ lowerV lowerW field
  exact contractEvaluatorFamily_spec pub n hn lowerV lowerW field

end

end PurePrivacy1694.KST81
