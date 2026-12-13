import Solutions.KSCertificate
import Solutions.KSCertificateBridge

/-!
# Axiom audit for Proposition 8.5 and its link to Lemma 8.11

Every declaration listed below must depend only on `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms PurePrivacy1694.KSCert.LocalBounds.mul
#print axioms PurePrivacy1694.KSCert.LocalBounds.pow
#print axioms PurePrivacy1694.KSCert.truncAdjMatrix_localBounds
#print axioms PurePrivacy1694.KSCert.retainedDegrees_localBounds
#print axioms PurePrivacy1694.KSCert.filteredBetheHessian_localBounds
#print axioms PurePrivacy1694.KSCert.filteredBetheHessian_isSymm
#print axioms PurePrivacy1694.KSCert.walkMatrix_localBounds
#print axioms PurePrivacy1694.KSCert.walkMatrix_isSymm
#print axioms PurePrivacy1694.KSCert.rankOneQuot_l1_sub
#print axioms PurePrivacy1694.KSCert.certQ_localBounds
#print axioms PurePrivacy1694.KSCert.certQ_bounds
#print axioms PurePrivacy1694.KSCert.certQ_isSymm
#print axioms PurePrivacy1694.KSCert.certQ_bits_bounds
#print axioms KS1694ActualUsefulGraph.lemma8_11_sbm_certQ
#print axioms PurePrivacy1694.KSCert.positive_polynomial_pivot
#print axioms PurePrivacy1694.KSCert.PosIndexLE.rankOne_sub
#print axioms PurePrivacy1694.KSCert.eigenvalues₀_one_nonpos
#print axioms PurePrivacy1694.KSCert.certificate_on_good_graph
#print axioms PurePrivacy1694.KSCert.certQ_equivariant
#print axioms PurePrivacy1694.KSCert.sbmMeasure_map_relabel
#print axioms PurePrivacy1694.KSCert.sbm_lower_tail
#print axioms PurePrivacy1694.KSCert.sbm_integral_sub_le
#print axioms PurePrivacy1694.KSCert.exists_balanced_near
#print axioms PurePrivacy1694.KSCert.cross_term_small
#print axioms PurePrivacy1694.KSCert.balanced_witness
#print axioms PurePrivacy1694.KSCert.certificate_probability
#print axioms PurePrivacy1694.KSCert.sbmLaw_map_graphOfBits
#print axioms PurePrivacy1694.KSCert.certificate_event_probability
#print axioms KS1694ActualUsefulGraph.lemma8_11_from_lemma8_6
