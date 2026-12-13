module

public import ListDecoding.PaddedPreciseProjection
public import ListDecoding.PaddedPreciseTail
public import ListDecoding.PreciseHeadlines

/-! The one uniform multitape implementation of the precise rational program. -/

@[expose] public section

open Turing.MultiTapeTM

namespace ListDecoding

theorem PreciseBackend.paddedCompiler (B : PreciseBackend) (hB : B.Guarantees) : B.PaddedCompiler := by
  obtain ⟨K, a, hK, ha, hCoin⟩ := exists_preciseCoinBound B.sample B.count B.solve B.choose B.coins
    B.constants B.sizeConstant hB.scoreBudget
  have hRun := PaddedPreciseInput.program_polyTime_of_stages (B := B) (K := K) (a := a) (b := a)
    hB (PaddedPreciseInput.d_polyTime hK ha ha)
    (PaddedPreciseInput.projectionBudget_polyTime hK ha ha)
    (PaddedPreciseInput.finiteProjectionColumns_polyTime hK ha ha)
    (PaddedPreciseInput.tail_polyTime hB hK ha ha)
  obtain ⟨A_pad, hAgree, hPoly⟩ := exists_padded_program K a a hRun
  exact ⟨K, a, a, A_pad, hK, ha, ha, hCoin, hAgree, hPoly⟩

end ListDecoding
