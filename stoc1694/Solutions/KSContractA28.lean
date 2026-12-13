import Solutions.KSA28Field
import Solutions.KSA28Membership
import Solutions.KSA28QueryBound

set_option autoImplicit false

/-! Assemble the exact A.28 cache contract for Theorem 8.1. -/

namespace PurePrivacy1694.KST81

open KSA37 KSField A28

/-- Lemma A.28 with the exact output and probability specification of the frozen contract. -/
theorem contractA28 {d γ ε : ℝ} (hLV : Cited.LVVolume) (hGLS : Cited.GLSWeakOptimization) :
    ∀ pub : A37Public d γ ε, ContractA28 pub := by
  intro pub hCert a24 ha24 hSpec
  obtain ⟨B, hB⟩ := certificate_entry_bound pub
  obtain ⟨V, hV⟩ := exists_cacheVolume pub hLV hGLS B hB hCert a24 ha24
  obtain ⟨U, hU⟩ := cacheVolumeQuery_length_le pub B
  obtain ⟨k, hk⟩ := exists_cachePrecision pub
  let o := cacheOutputs pub B k V U
  refine ⟨o, cacheOutputs_computable pub B k V U, ?_⟩
  intro n hn
  refine ⟨a28Cσ_pos pub n, ?_, ?_⟩
  · exact cacheOutputs_bound pub B k V U n
  · intro G hG T hT g hy
    let I := rawInputs pub a24 o n
    have hM : ParamsMatch pub.prm I := paramsMatch_inputsAt pub n _ _ _
    have hCG := certifiedGraph_of_A24Spec pub.prm I hM (pub.certificate n) (a24.Xbar n)
      (hSpec n hn).1 (hSpec n hn).2 (G := G) hG
    have ey := ratPoint_gridPointQ pub a24 o g
    have hy' : ‖ratPoint (gridPointQ pub g)‖ ≤ (pub.prm.R : ℝ) + 1 := by rw [ey]; exact hy
    have hn0 : 0 < n := by have h := pub.prm.four_le_n0; omega
    have hKey : g ∈ keyBoxAt pub n := mem_keyBoxAt pub hn0 g hy
    exact cache_amplification pub B k V U hk a24 hn G hCG T hT (hB n G) g hy'
      (hU n G T g hKey) (hV n hn G hCG T hT g hy')

end PurePrivacy1694.KST81
