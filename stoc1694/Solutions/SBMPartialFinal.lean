import Solutions.SBMPartialDischarge
import Solutions.SBMPartialOracleAdapter
import Solutions.SBMPartialSDPRawQueries
import Solutions.SBMPartialSDPMatrixLayout

set_option autoImplicit false

namespace PurePrivacy1694

open SBMPartial KST81

/-- The four stated external results imply the paper's uniform polynomial-time
purely edge-private partial recovery guarantee without any balance assumption. -/
theorem theorem7_1 (hGLS : Cited.GLSWeakOptimization)
    (hRIP : SBMPartial.Cited.RandomSignRIP) (hP : SBMPartial.Cited.WeightedPoincare)
    (hGroth : SBMPartial.Cited.RealGrothendieck) : PrivatePartialRecovery := by
  apply privatePartialRecovery_of_numerics hRIP hP hGroth
  intro C₀ ε₀ hC hε
  obtain ⟨e, he, ee⟩ := A18.empiricalRawQuote
  obtain ⟨s, hs, es⟩ := A18.scoreRawQuote C₀ ε₀
  obtain ⟨d, hd, ed⟩ := A18.decoderRawQuote C₀
  obtain ⟨m, hm, em⟩ := A18.poly_matrixInput
  let q (p : ℕ × List Bool) := m (bitPair (unary p.1) p.2)
  have hq : PolyComputable (unaryCodec.prod Codec.bits) Codec.bits q := ⟨m, hm, fun _ => rfl⟩
  apply A18.numerics_of_quotes hGLS C₀ ε₀ hC hε e s d q he hs hd hq
  · intro n G η _ _
    exact ee G η
  · intro n G ξ v η _ _
    exact es G ξ (meshPointQ v) η
  · intro n G ξ v _
    exact ed G ξ (meshPointQ v)
  · intro n z
    have h := em z
    change m (bitPair (unary n) (runVecCodec.encode (List.ofFn z))) = _ at h
    rw [runVecCodec_ofFn] at h
    exact h

end PurePrivacy1694
