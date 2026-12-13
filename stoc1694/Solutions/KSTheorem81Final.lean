import Solutions.KSContractA24
import Solutions.KSContractA28
import Solutions.KSRunAssembly
import Solutions.PolyContractCertQ
import Solutions.PolyContractEvaluators

set_option autoImplicit false

namespace PurePrivacy1694

/-- Theorem 1.1, the polynomial-bit weak recovery theorem with the cited inputs. -/
theorem theorem8_1 {d γ ε : ℝ} (hε : 0 < ε) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hKS : 1 < d * γ ^ 2)
    (hW : KSMain.WalkWitness d γ) (hI : KSMain.BetheHessianInertia d γ) (hRIP : KSMain.RandomSignRIP)
    (hPre : Cited.PrekopaMarginal) (hIso : Cited.LV07Isoperimetry) (hMix : Cited.LV07Mixing)
    (hGLS : Cited.GLSWeakOptimization) (hLV : Cited.LVVolume) :
    KSMain.WeakRecoveryAboveKS d γ ε :=
  KST81.theorem8_1_of_contracts hε hγ0 hγ1 hKS hW hI hRIP hPre hIso hMix
    KST81.contractCertQ (KST81.contractA24 hGLS) (KST81.contractA28 hLV hGLS)
    KST81.contractEvaluators KST81.contractRun

end PurePrivacy1694
