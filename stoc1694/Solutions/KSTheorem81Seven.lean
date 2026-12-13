import Solutions.KSTheorem81Final
import Solutions.LV07MixingProof

set_option autoImplicit false

namespace PurePrivacy1694

/-- The polynomial-bit weak recovery theorem after proving the mixing input. -/
theorem theorem8_1_seven {d γ ε : ℝ} (hε : 0 < ε) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hKS : 1 < d * γ ^ 2)
    (hW : KSMain.WalkWitness d γ) (hI : KSMain.BetheHessianInertia d γ)
    (hRIP : KSMain.RandomSignRIP) (hPre : Cited.PrekopaMarginal)
    (hIso : Cited.LV07Isoperimetry) (hGLS : Cited.GLSWeakOptimization)
    (hLV : Cited.LVVolume) : KSMain.WeakRecoveryAboveKS d γ ε :=
  theorem8_1 hε hγ0 hγ1 hKS hW hI hRIP hPre hIso lv07Mixing hGLS hLV

end PurePrivacy1694
