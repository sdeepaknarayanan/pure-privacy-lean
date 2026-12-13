import Solutions.KSActualUsefulGraph
import Solutions.KSRIPRecovery
import Solutions.KSLatentScore
import Solutions.KSGaussianReference
import Solutions.KSPoweredComparison
import Solutions.KSFiniteRepair
import Solutions.KSRoundingProbability
import Solutions.KSWeakRecovery
import Solutions.KSBallRounding
import Solutions.KSScoreSensitivity
import Solutions.KSDepthExtension
import Solutions.KSCanonicalRounding
import Solutions.KSOuterPrivacy
import Solutions.KSFailureBound

/-!
Audit of the verified weak-SBM-recovery components in Section 8 and Appendix A.4.
This is not a declaration that full Theorem 1.1 or its polynomial bit-time
guarantee has been proved. README.txt records the remaining statistical,
powering, sampling, simulation and implementation obligations.
-/

#print axioms KS1694Rounding.lemma8_3_expectation
#print axioms KS1694Rounding.lemma8_3_tail
#print axioms KS1694Rounding.lemma8_3_success_probability
#print axioms KS1694Rounding.lemma8_3_half_signal
#print axioms KS1694Decoder.ks_decoder_correlation
#print axioms KS1694Recovery.decoded_rounding_weak_recovery
#print axioms KS1694BallRounding.ball_rounding_failure
#print axioms PurePrivacy1694KSScoreSensitivity.psd_entry_cauchy_schwarz
#print axioms PurePrivacy1694KSScoreSensitivity.penalizedScore_sensitivity
#print axioms PurePrivacy1694KSScoreSensitivity.certified_depth_sensitivity_from_matrices
#print axioms PurePrivacy1694KSCertifiedDepth.numericalDepth_sensitivity
#print axioms PurePrivacy1694KSCertifiedDepth.numericalDepth_certifies
#print axioms PurePrivacy1694KSCertifiedDepth.numericalDepth_deep_margin
#print axioms KS1694Extension.numerical_extension_private
#print axioms KS1694Extension.numerical_extension_tv_on_deep_input
#print axioms PurePrivacy1694.KS.canonicalization_preserves_absoluteOverlap
#print axioms PurePrivacy1694.KS.repairCoinLaw_true
#print axioms PurePrivacy1694.KS.repair_event_le_reference_add
#print axioms PurePrivacy1694.KS.finalLaw_private
#print axioms PurePrivacy1694.KS.canonicalOverlap_canonicalize
#print axioms PurePrivacy1694.KS.canonicalLaw_eventMass
#print axioms PurePrivacy1694.KS.repaired_canonicalSource_failure
#print axioms PurePrivacy1694.KS.outer_algorithm_private
#print axioms KS1694Failure.a62_eventually_exponential


-- Theorem 1.1 development: proved mathematical dependencies, not an end-to-end claim.
#print axioms KS1694Bernstein.exp_le_quadratic
#print axioms KS1694SparseConcentration.lemma8_4
#print axioms KS1694Graph.graphEquiv
#print axioms KS1694Graph.sbm_edges_independent
#print axioms KS1694Graph.sbm_edge_mean
#print axioms KS1694Graph.sbm_sparse_lower_tail
#print axioms KS1694SDP.penalized_sdp_geometry
#print axioms KS1694SDPGaps.certificate_restricted_gap_bounds
#print axioms KS1694ActualUsefulGraph.lemma8_11_sbm
#print axioms KS1694ActualUsefulGraph.depth_coordinateBound
#print axioms KS1694RIP.psd_adjoint_error
#print axioms KS1694RIP.adjoint_operator_norm
#print axioms KS1694RIP.psd_sketch_localization_sq
#print axioms KS1694RIP.sketch_rounding_weak_recovery
#print axioms KS1694Direction.certified_common_direction
#print axioms KS1694Direction.certified_sketch_localization
#print axioms KS1694Latent.latentScore_isGreatest
#print axioms KS1694Latent.exists_global_latent_maximum
#print axioms KS1694Latent.near_global_latent_localization
#print axioms PurePrivacy1694.KS.Powered.poweredComponentLaw_private
#print axioms PurePrivacy1694.KS.GaussianEnvelope.poweredGaussianLaw_envelope
#print axioms PurePrivacy1694.KS.GaussianEnvelope.poweredGaussianLaw_private
#print axioms PurePrivacy1694.KS.GaussianReference.reference_normalizer
#print axioms PurePrivacy1694.KS.PoweredComparison.lemma8_17
#print axioms PurePrivacy1694.KS.FiniteRepair.lemma8_20
#print axioms PurePrivacy1694.KS.FiniteRepair.lemma8_20_largerWeight

-- Bounded deterministic checks: exact threshold coin and rational certificate arithmetic.
#eval PurePrivacy1694.KS.repairCoin 1 2 (fun _ => false)
#eval PurePrivacy1694.KS.repairCoin 1 2 (fun _ => true)
#eval PurePrivacy1694KSCertifiedDepth.numericalDepth 8 1 1 2 0
#eval PurePrivacy1694KSCertifiedDepth.numericalDepth 8 1 1 1 0
#eval List.ofFn (PurePrivacy1694.KS.canonicalize 4 ![true, false, true, false])
