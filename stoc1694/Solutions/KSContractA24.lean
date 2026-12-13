import Solutions.KSA24SepCost
import Solutions.KSA24PostCost

set_option autoImplicit false

/-! Discharge of the weak-optimization contract for Lemma A.24. -/

namespace PurePrivacy1694.KST81

open KSA37

theorem a24SepOracleComputable {d γ ε : ℝ} :
    ∀ pub : A37Public d γ ε, A24.SepOracleComputable pub :=
  fun pub => ⟨A24.poly_sepOracle pub, A24.poly_query pub, A24.poly_post pub⟩

theorem contractA24 {d γ ε : ℝ} (hGLS : Cited.GLSWeakOptimization) :
    ∀ pub : A37Public d γ ε, ContractA24 pub :=
  A24.contractA24_of_GLS hGLS a24SepOracleComputable

end PurePrivacy1694.KST81
