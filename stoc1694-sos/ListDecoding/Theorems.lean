module

public import ListDecoding.MainTheorems

/-! Distributional corollaries of the common rational implementation. -/

@[expose] public section

namespace ListDecoding

/-- Real samples from a distribution with the required certifiably bounded moments. -/
theorem corollaryA
    (hRIP : Cited.RandomSignRIP) (hMatrix : Cited.MatrixSamplingWithoutReplacement)
    (hBall : Cited.PrivateDensestBall)
    (hSample : Cited.HKMNConvexBodySampling) (hCount : Cited.HKMNConvexBodyCounting)
    (hHL : Cited.HopkinsLiEmpiricalMoments) : CorollaryA := by
  obtain ⟨C, A, h⟩ := (preciseAndSharedMain hRIP hMatrix hBall hSample hCount).2
  exact corollaryA_of_main hHL C A h.constant_pos h.runtime h.statistical

/-- Corollary 11.8 for bounded covariance in the additive and strong models. -/
theorem corollaryB
    (hRIP : Cited.RandomSignRIP) (hMatrix : Cited.MatrixSamplingWithoutReplacement)
    (hBall : Cited.PrivateDensestBall)
    (hSample : Cited.HKMNConvexBodySampling) (hCount : Cited.HKMNConvexBodyCounting)
    (hDKP : Cited.DiakonikolasKanePensiaStability) : CorollaryB := by
  obtain ⟨C, A, h⟩ := (preciseAndSharedMain hRIP hMatrix hBall hSample hCount).2
  exact corollaryB_of_main hDKP C A h.constant_pos h.runtime h.statistical

/-- Corollary 11.9 for Gaussian inliers. -/
theorem corollaryC
    (hRIP : Cited.RandomSignRIP) (hMatrix : Cited.MatrixSamplingWithoutReplacement)
    (hBall : Cited.PrivateDensestBall)
    (hSample : Cited.HKMNConvexBodySampling) (hCount : Cited.HKMNConvexBodyCounting)
    (hHL : Cited.HopkinsLiEmpiricalMoments) : CorollaryC :=
  corollaryC_of_A (corollaryA hRIP hMatrix hBall hSample hCount hHL)

/-- Sub-Gaussian inliers with the stated scale and failure probability. -/
theorem corollaryD
    (hRIP : Cited.RandomSignRIP) (hMatrix : Cited.MatrixSamplingWithoutReplacement)
    (hBall : Cited.PrivateDensestBall)
    (hSample : Cited.HKMNConvexBodySampling) (hCount : Cited.HKMNConvexBodyCounting)
    (hHL : Cited.HopkinsLiEmpiricalMoments)
    (hDHPT : Cited.DiakonikolasHopkinsPensiaTiegelCertifiability) : CorollaryD :=
  corollaryD_of_A (corollaryA hRIP hMatrix hBall hSample hCount hHL) hDHPT

end ListDecoding
