import Solutions.SBMRounding
import Solutions.SBMSpectral
import Solutions.SBMDyadicSampler
import Solutions.SBMDyadicApproximation
import Solutions.SBMTransition
import Solutions.SBMTransitionAccuracy
import Solutions.SBMFiniteSampler
import Solutions.SBMFiniteWalk
import Solutions.SBMFinitePrivacy
import Solutions.SBMSamplerTransfer
import Solutions.SBMGatedComposition

/-!
Kernel dependency audit of the completed SBM components.
This module is not a claim that Theorem 7.1, Proposition A.22, or polynomial
bit complexity has been proved. Read README.txt for the open obligations.
-/

#print axioms PurePrivacy1694SBMRounding.labeling_error_le_of_alignment
#print axioms PurePrivacy1694SBMRounding.rationalSign_cast
#print axioms SBM1694Spectral.leading_eigenvector_alignment
#print axioms SBM1694Spectral.lemma7_10_spectral_rounding
#print axioms PurePrivacy1694.SBM.dyadicSample_probability
#print axioms PurePrivacy1694.SBM.selectTicket_lt_length
#print axioms PurePrivacy1694.SBM.selectInspections_le
#print axioms PurePrivacy1694.SBM.dyadicProbability_bounds
#print axioms PurePrivacy1694.SBM.transitionCounts_sum
#print axioms PurePrivacy1694.SBM.rounded_row_halfL1_le
#print axioms PurePrivacy1694.SBM.roundedTableStep_kernel
#print axioms PurePrivacy1694.SBM.roundedTableStep_run_law
#print axioms PurePrivacy1694.SBM.roundedNeighborStep_totalVariation_le
#print axioms PurePrivacy1694.SBM.finite_sampler_pureDP_from_intervals
#print axioms SBM1694FiniteWalk.tapeLaw_exact_bits
#print axioms SBM1694FiniteWalk.run_law
#print axioms SBM1694FiniteWalk.trajectory_law
#print axioms SBM1694FiniteWalk.sampled_run_work_bound
#print axioms SBM1694FiniteWalk.run_totalVariation_le_of_half_budgets
#print axioms PurePrivacy1694.SBM.eventMass_sub_le_totalVariation
#print axioms PurePrivacy1694.SBM.run_finitePureDP_of_half_budgets
#print axioms PurePrivacy1694.SBM.Gated.a21_reject_iff
#print axioms PurePrivacy1694.SBM.Gated.a21_private

-- Execution checks exercise zero-mass entries, a residual atom, and signed rounding.
#eval (List.range 8).map (PurePrivacy1694.SBM.selectTicket [1, 2, 0, 5])
#eval PurePrivacy1694.SBM.transitionCounts 3
  (fun i : Fin 2 => if i = 0 then (1 / 8 : ℚ) else 5 / 16)
#eval [(-3 / 4 : ℚ), 0, 5 / 7].map PurePrivacy1694SBMRounding.rationalSign
#eval PurePrivacy1694.SBM.cumulativeStep (q := 3)
  (fun _ : ℕ => [1, 2, 0, 5]) (fun _ j => j) 0 (fun i => decide (i.val < 2))
