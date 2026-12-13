import Solutions.KSTheorem81Final

open PurePrivacy1694

example {d γ ε : ℝ} (hε : 0 < ε) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hKS : 1 < d * γ ^ 2)
    (hW : KSMain.WalkWitness d γ) (hI : KSMain.BetheHessianInertia d γ) (hRIP : KSMain.RandomSignRIP)
    (hPre : Cited.PrekopaMarginal) (hIso : Cited.LV07Isoperimetry) (hMix : Cited.LV07Mixing)
    (hGLS : Cited.GLSWeakOptimization) (hLV : Cited.LVVolume) :
    KSMain.WeakRecoveryAboveKS d γ ε :=
  theorem8_1 hε hγ0 hγ1 hKS hW hI hRIP hPre hIso hMix hGLS hLV

#print axioms theorem8_1
