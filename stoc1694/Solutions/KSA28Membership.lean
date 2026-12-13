import Solutions.KSA28MembershipCore
import Solutions.KSA27Score
import Solutions.KSA27ScoreSeparation

set_option autoImplicit false

namespace PurePrivacy1694.KST81.A28

open KSA37

/-- The same LV algorithm handles every eligible cache instance. -/
theorem exists_cacheVolume {d γ ε : ℝ} (pub : A37Public d γ ε)
    (hLV : Cited.LVVolume) (hGLS : Cited.GLSWeakOptimization)
    (B : ℕ) (hB : ∀ n (G : KSMain.Graph n) i j, |pub.certificate n G i j| ≤ (B : ℝ))
    (hcert : ContractCertQ pub) (o : A24Outputs) (ho : o.Computable) :
    ∃ V : RandAlg, VolumeGuarantee pub B o V :=
  exists_cacheVolume_of_score pub hLV
    (A27.exists_scoreEval_of_sep pub hGLS (A27.exists_scoreSep pub)) B hB hcert o ho

end PurePrivacy1694.KST81.A28
