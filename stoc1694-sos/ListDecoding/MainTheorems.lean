module

public import ListDecoding.PreciseImplementation

/-! The deterministic-input headlines of Section 11. -/

@[expose] public section

namespace ListDecoding

theorem preciseAndSharedMain
    (hRIP : Cited.RandomSignRIP) (hMatrix : Cited.MatrixSamplingWithoutReplacement)
    (hBall : Cited.PrivateDensestBall)
    (hSample : Cited.HKMNConvexBodySampling) (hCount : Cited.HKMNConvexBodyCounting) :
    Theorem11_58 ∧ SharedRationalMain := by
  obtain ⟨B, hB⟩ := exists_preciseBackend hRIP hMatrix hBall hSample hCount
  exact preciseAndSharedMain_of_paddedCompiler ⟨B, hB, B.paddedCompiler hB⟩

/-- Finite-bit Theorem 11.47 for both models with the sample bounds in (A.1). -/
theorem theorem11_58
    (hRIP : Cited.RandomSignRIP) (hMatrix : Cited.MatrixSamplingWithoutReplacement)
    (hBall : Cited.PrivateDensestBall)
    (hSample : Cited.HKMNConvexBodySampling) (hCount : Cited.HKMNConvexBodyCounting) : Theorem11_58 :=
  (preciseAndSharedMain hRIP hMatrix hBall hSample hCount).1

/-- Theorem 11.6 in the additive model with the Appendix A.7 sample bound. -/
theorem theorem11_6
    (hRIP : Cited.RandomSignRIP) (hMatrix : Cited.MatrixSamplingWithoutReplacement)
    (hBall : Cited.PrivateDensestBall)
    (hSample : Cited.HKMNConvexBodySampling) (hCount : Cited.HKMNConvexBodyCounting) : Theorem11_6 := by
  obtain ⟨C, A, h⟩ := (preciseAndSharedMain hRIP hMatrix hBall hSample hCount).2
  exact h.mainTheorem .additive

/-- Theorem 11.7 in the strong model with the Appendix A.7 sample bound. -/
theorem theorem11_7
    (hRIP : Cited.RandomSignRIP) (hMatrix : Cited.MatrixSamplingWithoutReplacement)
    (hBall : Cited.PrivateDensestBall)
    (hSample : Cited.HKMNConvexBodySampling) (hCount : Cited.HKMNConvexBodyCounting) : Theorem11_7 := by
  obtain ⟨C, A, h⟩ := (preciseAndSharedMain hRIP hMatrix hBall hSample hCount).2
  exact h.mainTheorem .strong

end ListDecoding
