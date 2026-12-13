import Solutions.KSWeakRecoveryLaw

set_option autoImplicit false

/-!
# Theorem 8.1 at law level for every finite instance meeting the specification

Source: STOC 2027 submission 1694, Theorem 8.1 (printed p.60) and Proposition A.23 (printed
p.222), proved in "Proof of Proposition A.23 and Theorem 8.1" (printed pp.250–251) with
Algorithm A.37 (printed p.250); Lemma A.35 (printed p.248) and the precisions chosen in its proof;
the computable evaluators of Lemmas A.30 and A.31.

`KSWeakRecoveryLaw` proves Theorem 8.1 at law level for the dyadic instance `dyadicFinite I` of
`KSA35`, whose evaluators are floors of exact reals. This file proves the same statements for every
finite instance `F : A37Finite I` that meets the specification used by Lemma A.35, so that the
[C] layer can plug in any computable instance (for example rational evaluators from Lemma A.30).

## Main statements

1. **The specification of a finite instance** (`A37FiniteSpecOK pub I F`): the evaluator
   tolerances `F.FiniteSpec`, the tape form `F.DyadicData`, walk precision
   `kW ≥ walkPrecision n N R ℓ h_y M`, reference precision `kRef ≥ refPrecision n K_ref R v M`,
   and at least `30n + 4` bits for each of the three branch coins. `A37FiniteSpecOK.a35Holds` is
   Lemma A.35 for such an instance (`KSA37.lemmaA35_of_precision`).
2. **Privacy for every finite instance** (`a37Law_private_componentOf_gen`): the general form of
   `KSField.a37Law_private_componentOf` (stated there for `dyadicFinite I`), proved from
   `KSField.a37Law_private_closed`, which holds for every `F` with `A35Holds`.
3. **Theorem 8.1 at law level** (`weakRecovery_lawLevel_gen`): the conclusions of
   `weakRecovery_lawLevel` for the law `F.a37Law n₀(pub) q₀(pub)` of every `F` with
   `A37FiniteSpecOK pub I F`, with the same public data `pub` and constants for all such `F`.
4. **The same for the tape function** (`weakRecovery_lawLevel_run_gen`): the law of `F.a37Run` on
   a uniform tape of `F.bitsA37 mS mT` fair bits, through `A37Finite.a37Run_law`.
5. **The dyadic instance** (`dyadicFinite_finiteSpecOK`, `weakRecovery_lawLevel_dyadic`):
   `dyadicFinite I` meets `A37FiniteSpecOK` for `n ≥ 1`, and the general theorem gives back the
   statement of `weakRecovery_lawLevel`.

## Deviations

* `A37FiniteSpecOK` contains `F.FiniteSpec`, which contains `1 ≤ n`. Below the size cutoff
  `n₀(pub)` the output law is graph-independent for every `F`, so the dyadic corollary treats sizes
  `n < n₀(pub)` (including `n = 0`) by the small-size branch instead of the specification.
-/

open MeasureTheory Metric
open scoped BigOperators RealInnerProductSpace

namespace PurePrivacy1694.KSA37

open PurePrivacy1694KSScoreSensitivity KS1694ActualUsefulGraph PurePrivacy1694KSCertifiedDepth
  KS1694RIP

noncomputable section

/-! ## 1. The specification of a finite instance -/

section Spec

variable {d γ ε : ℝ}

/-- **The specification of a finite instance of Algorithm A.37** for inputs `I` built from `pub`:
the evaluator tolerances, the dyadic tape form and the precisions of `KSA37.lemmaA35_of_precision`. -/
structure A37FiniteSpecOK (pub : A37Public d γ ε) {n : ℕ} {Tp : Type}
    (I : A37Inputs n (SignSketch pub.prm.CT n) Tp) (F : A37Finite I) : Prop where
  /-- Lemmas A.30, A.31 at the precisions of Lemmas A.33–A.35: the evaluator tolerances. -/
  finiteSpec : F.FiniteSpec
  /-- The tape form of the evaluators and coins (dyadic outputs, numerators `≤ 2^b`). -/
  dyadicData : F.DyadicData
  /-- The walk precision: `kW ≥ walkPrecision n N R ℓ h_y M`. -/
  kW_ge : walkPrecision n I.N I.R I.ℓ I.hy I.Mr ≤ F.kW
  /-- The reference precision: `kRef ≥ refPrecision n K_ref R v M`. -/
  kRef_ge : refPrecision n I.Kref I.R I.v I.Mr ≤ F.kRef
  /-- At least `30n + 4` bits for the extension coin `v̂` of (A.57). -/
  bV_ge : 30 * n + 4 ≤ F.bV
  /-- At least `30n + 4` bits for the inner repair coin `λ̂` of (A.51). -/
  bL_ge : 30 * n + 4 ≤ F.bL
  /-- At least `30n + 4` bits for the reference coin `ρ̂` of (A.55). -/
  bR_ge : 30 * n + 4 ≤ F.bR

/-- **Lemma A.35 for a finite instance meeting the specification**:
`‖P^fin_G − P⁰_G‖_TV ≤ 2^{-30n}` on every graph. -/
theorem A37FiniteSpecOK.a35Holds {pub : A37Public d γ ε} {n : ℕ} {Tp : Type} [Fintype Tp]
    [Nonempty Tp] {I : A37Inputs n (SignSketch pub.prm.CT n) Tp} {F : A37Finite I}
    (hF : A37FiniteSpecOK pub I F) : F.A35Holds :=
  lemmaA35_of_precision F hF.finiteSpec hF.kW_ge hF.kRef_ge hF.bV_ge hF.bL_ge hF.bR_ge

/-- **`dyadicFinite I` meets the specification** under the public-parameter facts `n ≥ 1`,
`h_y > 0`, `M > 0`, `v > 0`. -/
theorem dyadicFinite_finiteSpecOK (pub : A37Public d γ ε) {n : ℕ} {Tp : Type}
    (I : A37Inputs n (SignSketch pub.prm.CT n) Tp) (hn : 1 ≤ n) (hhy : 0 < I.hy)
    (hMr : 0 < I.Mr) (hv : 0 < I.v) : A37FiniteSpecOK pub I (dyadicFinite I) :=
  ⟨dyadicFinite_spec I hn hhy hMr hv, dyadicFinite_dyadicData I, le_rfl, le_rfl, le_rfl, le_rfl,
    le_rfl⟩

end Spec

/-! ## 2. Privacy for every finite instance -/

section Privacy

variable {d γ ε : ℝ} {K L η : ℚ} {RIPConst : ℚ → ℕ → Prop}

/-- `n ≥ n₀` gives `n > 0`. -/
private lemma pos_of_n0_gen (P : KSParams.KSPublicParams d γ ε K L η RIPConst) {n : ℕ}
    (hn : P.n0 ≤ n) : 0 < n :=
  lt_of_lt_of_le (by have := P.four_le_n0; omega) hn

/-- Below the size cutoff, the output law of Algorithm A.37 is graph-independent, hence private. -/
private lemma a37Law_small_private_gen {n : ℕ} {Sk Tp : Type} [Fintype Sk] [Nonempty Sk]
    [Fintype Tp] [Nonempty Tp] {I : A37Inputs n Sk Tp} (F : A37Finite I) {cutoff q0 : ℕ}
    (hn : n < cutoff) {ε' : ℝ} (hε : 0 ≤ ε') :
    KSMain.PureDP KSMain.EdgeAdjacent ε' (F.a37Law cutoff q0) := by
  have hgated : SBM.Gated.PureDP KSMain.EdgeAdjacent
      (fun G => KS.finalLaw n cutoff q0 (F.Pfin G)) ε' :=
    KS.finalLaw_small_private _ n cutoff q0 _ ε' (Or.inr hn) hε
  exact KSGlue.pureDP_map _ _ _ _ ((KSGlue.pureDP_iff_gated _ _ _).mpr hgated)

/-- **Privacy of Algorithm A.37 with the actual component data, for every finite instance with
Lemma A.35**: the statement of `KSField.a37Law_private_componentOf` for any `F` with `A35Holds`
in place of `dyadicFinite I`. -/
theorem a37Law_private_componentOf_gen {C : ℝ} (hC0 : 0 < C) (hC : KSCached.WalkConstant C)
    (hPre : Cited.PrekopaMarginal) (P : KSParams.KSPublicParams d γ ε K L η RIPConst) {n : ℕ}
    (hn : P.n0 ≤ n) {Tp : Type} [Fintype Tp] [Nonempty Tp]
    (I : A37Inputs n (Fin (KSParams.sketchDim P.CT n) → Fin n → Fin n → Bool) Tp)
    (hm : ParamsMatch P I) (hI : KSField.InputsMatch P I C)
    (Q : KSMain.Graph n → Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ G G', KSMain.EdgeAdjacent G G' → entrywiseL1 (Q G - Q G') ≤ (L : ℝ))
    (Xbar : KSMain.Graph n → Matrix (Fin n) (Fin n) ℚ)
    (hA24 : I.A24Spec (fun G => value (KSGlue.ksGamma K η : ℝ) η (Q G))
      (fun G => cappedValue (KSGlue.ksGamma K η : ℝ) P.ν η (Q G)))
    (hXbar : ∀ G, I.certified G →
      ((Xbar G).map (↑) : Matrix (Fin n) (Fin n) ℝ) ∈ feasibleSet (KSGlue.ksGamma K η : ℝ) ∧
        (I.lowerV G : ℝ) ≤ penalizedScore (η : ℝ) (Q G) ((Xbar G).map (↑)))
    {Cσ Wout : ℝ} (hCσ : 0 < Cσ)
    (hA28 : I.A28Spec (KSField.logJOf (P.β : ℝ) (P.σ : ℝ) Cσ (KSField.componentOf P Q Xbar))
      (fun T => KSMain.RankTwoRIP (P.r : ℝ) T) (I.ξ / 32) (KSField.cacheFailure I) Wout)
    (hrip : 1 - Real.exp (-12 * n) ≤
      KSMain.eventProb (sketchLaw (Fin (KSParams.sketchDim P.CT n) → Fin n → Fin n → Bool))
        {T | KSMain.RankTwoRIP (P.r : ℝ) T})
    (F : A37Finite I) (hA35 : F.A35Holds) (cutoff : ℕ) :
    KSMain.PureDP KSMain.EdgeAdjacent ε (F.a37Law cutoff P.q0) := by
  have hn0 := pos_of_n0_gen P hn
  have hP := KSField.FieldParams.of_publicParams P hn I hI.α_eq hm.ξ_eq hI.hy_pos hI.hy_le
    hI.key_cube
  have hE := KSField.EnvParams.of_publicParams P hn I hI.α_eq hI.Mr_eq hm.bσ_eq hI.R_eq hI.v_eq
    hI.Kref_eq hm.Δ_eq hm.ξ_eq hm.εa_eq
  have hΓq : KSGlue.ksGamma K η = P.Γ := by
    rw [P.Γ_eq]
    rfl
  have hΔ : I.Δ = KSGlue.ksGamma K η * L := by rw [hm.Δ_eq, P.Δ_eq, hΓq]
  have hΓ0 : (0 : ℚ) ≤ KSGlue.ksGamma K η := by
    rw [hΓq]
    have := P.Γ_ge_two
    linarith
  have hD : ∀ G, I.certified G → ∀ T, KSMain.RankTwoRIP (P.r : ℝ) T →
      (KSField.componentOf P Q Xbar G T).Valid (P.β : ℝ) (P.σ : ℝ) I.R := by
    intro G hG T hT
    rw [hI.R_eq]
    exact KSField.componentOf_valid P hn Q Xbar
      (KSField.certifiedGraph_of_A24Spec P I hm Q Xbar hA24 hXbar hG) hT
  have hL : ∀ G, I.certified G → ∀ T, KSMain.RankTwoRIP (P.r : ℝ) T →
      (KSField.componentOf P Q Xbar G T).Localized
        (KS1694Latent.publicCube (KSParams.sketchDim P.CT n)) (P.β : ℝ) :=
    fun G hG T hT => KSField.componentOf_localized P hn Q Xbar
      (KSField.certifiedGraph_of_A24Spec P I hm Q Xbar hA24 hXbar hG) hT
  have hsens : ∀ G G', I.certified G → I.certified G' → KSMain.EdgeAdjacent G G' →
      ∀ T, KSMain.RankTwoRIP (P.r : ℝ) T → ∀ z,
        |(KSField.componentOf P Q Xbar G T).F z - (KSField.componentOf P Q Xbar G' T).F z| ≤
          (I.Δ : ℝ) / n := by
    intro G G' _ _ hadj T _ z
    rw [hm.Δ_eq]
    exact KSField.componentOf_sens P hn0 Q hQ Xbar hadj T z
  have hsum : I.εp + I.s = (P.εbar : ℝ) := by
    rw [hm.εp_eq, hm.s_eq]
    exact_mod_cast P.εp_add_s
  have hεbar : (0 : ℝ) < P.εbar := by exact_mod_cast P.εbar_pos
  have hεa : I.εa ≤ I.εp := by
    rw [hm.εa_eq, hm.εp_eq]
    exact_mod_cast P.εa_le_εp
  have hb1 : I.εp + I.s ≤ 1 := by
    rw [hsum]
    exact_mod_cast P.εbar_le_one
  have hq0 : 2 / (I.εp + I.s) ≤ (P.q0 : ℝ) := by
    rw [hsum, div_le_iff₀ hεbar]
    exact_mod_cast P.q0_ge
  have hweight : cutoff ≤ n → KS.repairWeight n P.q0 ≤ 1 / 2 := fun _ => by
    unfold KS.repairWeight
    exact P.cutoff_repair n hn
  have hε : 2 * (I.εp + I.s) ≤ ε := by
    rw [hsum]
    exact P.two_εbar_le
  have hVW := a37_hV_hW I (KSGlue.ksGamma K η) L hΔ hΓ0 (η : ℝ) (P.ν : ℝ) Q hQ
  exact KSField.a37Law_private_closed hC0 hC hPre (KSField.componentOf P Q Xbar)
    (fun T => KSMain.RankTwoRIP (P.r : ℝ) T) hP hI.walk hE hCσ hA28
    (KS1694Latent.publicCube_compact _) (KSLocal.publicCube_volume_pos _).ne'
    (fun T => KSEigen.adjointFamily (KSGlue.signSketchCLM T))
    (fun T z => KSCompare.adjointFamily_symmetric _ z) (by norm_num : (0 : ℝ) < 99 / 100) hD hL
    (fun G hG T hT => KSField.componentOf_gapped P hn Q Xbar
      (KSField.certifiedGraph_of_A24Spec P I hm Q Xbar hA24 hXbar hG) hT)
    hsens hrip F cutoff P.q0 ε _ _ hA35 hA24 hVW.1 hVW.2 hεa hb1 hq0 hweight hε

end Privacy

/-! ## 3. Theorem 8.1 at law level for every finite instance -/

section Main

variable {d γ ε : ℝ}

/-- **Theorem 8.1 at law level for every finite instance meeting the specification**: as
`weakRecovery_lawLevel`, with the same public data `pub` and constants `c₀, c₁, n₀` for the law
`F.a37Law n₀(pub) q₀(pub)` of every `F : A37Finite I` with `A37FiniteSpecOK pub I F`. -/
theorem weakRecovery_lawLevel_gen (hε : 0 < ε) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hKS : 1 < d * γ ^ 2)
    (hW : KSMain.WalkWitness d γ) (hI : KSMain.BetheHessianInertia d γ)
    (hRIP : KSMain.RandomSignRIP) (hPre : Cited.PrekopaMarginal)
    (hIso : Cited.LV07Isoperimetry) (hMix : Cited.LV07Mixing) :
    ∃ (pub : A37Public d γ ε) (c₀ c₁ : ℝ) (n₀ : ℕ), 0 < c₀ ∧ 0 < c₁ ∧ d * (1 + γ) ≤ n₀ ∧
      (∀ (n : ℕ) {Tp : Type} [Fintype Tp] [Nonempty Tp]
        (I : A37Inputs n (SignSketch pub.prm.CT n) Tp), A37OracleSpec pub I →
        ∀ F : A37Finite I, A37FiniteSpecOK pub I F →
        KSMain.PureDP KSMain.EdgeAdjacent ε (F.a37Law pub.prm.n0 pub.prm.q0)) ∧
      (∀ n : ℕ, n₀ ≤ n → Even n → ∀ x : KSMain.Label n, KSMain.Balanced x →
        ∀ {Tp : Type} [Fintype Tp] [Nonempty Tp]
          (I : A37Inputs n (SignSketch pub.prm.CT n) Tp), A37OracleSpec pub I →
          ∀ F : A37Finite I, A37FiniteSpecOK pub I F →
          1 - Real.exp (-c₁ * n) ≤
            KSMain.eventProb
              ((KSMain.sbmLaw d γ x).bind (F.a37Law pub.prm.n0 pub.prm.q0))
              {y | c₀ ≤ KSMain.absOverlap y x}) := by
  have hd1 : 1 < d := by
    by_contra h
    push Not at h
    have hγ2 : γ ^ 2 < 1 := by nlinarith
    nlinarith [sq_nonneg γ]
  -- the rational certificate (Lemma A.25 from Lemma 8.6), with utility for every `prm`
  obtain ⟨B, ℓ, k, t, s₀, K, L, η, hη, hηK, hL, -, hedge, hU⟩ :=
    a37Law_utility_rat (ε := ε) hd1 hγ0 hγ1.le hW hI
  -- the mixing constant ([LV07]) and the public parameters ([CP11] for the sketch constant)
  obtain ⟨C, hC0, hC⟩ := KSCached.exists_walkConstant hIso hMix
  obtain ⟨prm⟩ := KSParams.exists_publicParams d γ hε (lt_of_lt_of_le hη hηK) hL hη hηK
    (KSField.signRIPConst_exists hRIP)
  obtain ⟨c₁, hc₁, n₀, hn₀, hcl⟩ := KSField.A37UtilityClause_closed (hU prm) hC0 hC hPre
  refine ⟨⟨B, ℓ, k, t, s₀, K, L, η, prm, C⟩, (prm.aStar : ℝ), c₁, n₀,
    by exact_mod_cast prm.aStar_pos, hc₁, ?_, ?_, ?_⟩
  · have h1 := prm.edge_le_n0
    have h2 : (prm.n0 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
    linarith
  · -- privacy, for every size
    intro n Tp _ _ I S F hF
    by_cases hn : prm.n0 ≤ n
    · have hn1 : 1 ≤ n := pos_of_n0_gen prm hn
      exact a37Law_private_componentOf_gen hC0 hC hPre prm hn I S.params S.inputs
        (fun G => KSCert.certQ B ℓ k (t : ℝ) (KSCert.certK₀ B (t : ℝ)) (s₀ : ℝ) G) (hedge n)
        S.Xbar S.lowerSpec S.nearOpt S.Cσ_pos S.logIntegralSpec
        (KSField.rip_of_signRIPConst prm hn1) F hF.a35Holds prm.n0
    · exact a37Law_small_private_gen _ (not_le.mp hn) hε.le
  · -- utility, for every even `n ≥ n₀`
    intro n hn hev x hx Tp _ _ I S F hF
    have hn0 : prm.n0 ≤ n := hn₀.trans hn
    have hn1 : 1 ≤ n := pos_of_n0_gen prm hn0
    set Q : KSMain.Graph n → Matrix (Fin n) (Fin n) ℝ :=
      fun G => KSCert.certQ B ℓ k (t : ℝ) (KSCert.certK₀ B (t : ℝ)) (s₀ : ℝ) G with hQ
    have hm : ParamsMatch prm I := S.params
    have hIn : KSField.InputsMatch prm I C := S.inputs
    have hA24 : I.A24Spec (fun G => value (KSGlue.ksGamma K η : ℝ) η (Q G))
        (fun G => cappedValue (KSGlue.ksGamma K η : ℝ) prm.ν η (Q G)) := S.lowerSpec
    have hXbar : ∀ G, I.certified G →
        ((S.Xbar G).map (↑) : Matrix (Fin n) (Fin n) ℝ) ∈ feasibleSet (KSGlue.ksGamma K η : ℝ) ∧
          (I.lowerV G : ℝ) ≤ penalizedScore (η : ℝ) (Q G) ((S.Xbar G).map (↑)) := S.nearOpt
    have hP := KSField.FieldParams.of_publicParams prm hn0 I hIn.α_eq hm.ξ_eq hIn.hy_pos
      hIn.hy_le hIn.key_cube
    have hT2 : KSField.Term2Params prm I (prm.σ : ℝ) := ⟨hIn.α_eq, hIn.R_eq, rfl, hIn.Mr_eq⟩
    have hD : ∀ G, I.certified G → ∀ T, KSMain.RankTwoRIP (prm.r : ℝ) T →
        (KSField.componentOf prm Q S.Xbar G T).Valid (prm.β : ℝ) (prm.σ : ℝ) I.R := by
      intro G hG T hT
      rw [hIn.R_eq]
      exact KSField.componentOf_valid prm hn0 Q S.Xbar
        (KSField.certifiedGraph_of_A24Spec prm I hm Q S.Xbar hA24 hXbar hG) hT
    have hL : ∀ G, I.certified G → ∀ T, KSMain.RankTwoRIP (prm.r : ℝ) T →
        (KSField.componentOf prm Q S.Xbar G T).Localized
          (KS1694Latent.publicCube (KSParams.sketchDim prm.CT n)) (prm.β : ℝ) :=
      fun G hG T hT => KSField.componentOf_localized prm hn0 Q S.Xbar
        (KSField.certifiedGraph_of_A24Spec prm I hm Q S.Xbar hA24 hXbar hG) hT
    have hsig := planted_signal_useful prm hn0 I hm B ℓ k (t : ℝ) (s₀ : ℝ) S.Xbar hA24 hXbar x
    exact hcl n hn hev x hx I F prm.n0 (KSField.componentOf prm Q S.Xbar)
      (fun T => KSMain.RankTwoRIP (prm.r : ℝ) T) hP hIn.walk hT2 S.Cσ_pos S.logIntegralSpec
      (KS1694Latent.publicCube_compact _) (KSLocal.publicCube_volume_pos _).ne' hD hL hsig
      (KSField.rip_of_signRIPConst prm hn1) hm hA24 hF.a35Holds hn0

/-- **Theorem 8.1 at law level for the tape function `a37Run` of every finite instance meeting the
specification**: as `weakRecovery_lawLevel_gen`, for the law of `F.a37Run` on a uniform tape of
`F.bitsA37 mS mT` fair bits, with any encodings `eS`, `eT` of the sketch and the cache tapes. -/
theorem weakRecovery_lawLevel_run_gen (hε : 0 < ε) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hKS : 1 < d * γ ^ 2)
    (hW : KSMain.WalkWitness d γ) (hI : KSMain.BetheHessianInertia d γ)
    (hRIP : KSMain.RandomSignRIP) (hPre : Cited.PrekopaMarginal)
    (hIso : Cited.LV07Isoperimetry) (hMix : Cited.LV07Mixing) :
    ∃ (pub : A37Public d γ ε) (c₀ c₁ : ℝ) (n₀ : ℕ), 0 < c₀ ∧ 0 < c₁ ∧ d * (1 + γ) ≤ n₀ ∧
      (∀ (n : ℕ) {Tp : Type} [Fintype Tp] [Nonempty Tp]
        (I : A37Inputs n (SignSketch pub.prm.CT n) Tp), A37OracleSpec pub I →
        ∀ F : A37Finite I, A37FiniteSpecOK pub I F →
        ∀ {mS mT : ℕ} (eS : SignSketch pub.prm.CT n ≃ (Fin mS → Bool))
          (eT : Tp ≃ (Fin mT → Bool)),
          KSMain.PureDP KSMain.EdgeAdjacent ε (fun G =>
            (PMF.uniformOfFintype (Fin (F.bitsA37 mS mT) → Bool)).map
              (F.a37Run eS eT pub.prm.n0 pub.prm.q0 G))) ∧
      (∀ n : ℕ, n₀ ≤ n → Even n → ∀ x : KSMain.Label n, KSMain.Balanced x →
        ∀ {Tp : Type} [Fintype Tp] [Nonempty Tp]
          (I : A37Inputs n (SignSketch pub.prm.CT n) Tp), A37OracleSpec pub I →
          ∀ F : A37Finite I, A37FiniteSpecOK pub I F →
          ∀ {mS mT : ℕ} (eS : SignSketch pub.prm.CT n ≃ (Fin mS → Bool))
            (eT : Tp ≃ (Fin mT → Bool)),
            1 - Real.exp (-c₁ * n) ≤
              KSMain.eventProb ((KSMain.sbmLaw d γ x).bind fun G =>
                  (PMF.uniformOfFintype (Fin (F.bitsA37 mS mT) → Bool)).map
                    (F.a37Run eS eT pub.prm.n0 pub.prm.q0 G))
                {y | c₀ ≤ KSMain.absOverlap y x}) := by
  obtain ⟨pub, c₀, c₁, n₀, h0, h1, h2, hpriv, hutil⟩ :=
    weakRecovery_lawLevel_gen hε hγ0 hγ1 hKS hW hI hRIP hPre hIso hMix
  refine ⟨pub, c₀, c₁, n₀, h0, h1, h2, ?_, ?_⟩
  · intro n Tp _ _ I S F hF mS mT eS eT
    have e : (fun G =>
        (PMF.uniformOfFintype (Fin (F.bitsA37 mS mT) → Bool)).map
          (F.a37Run eS eT pub.prm.n0 pub.prm.q0 G)) = F.a37Law pub.prm.n0 pub.prm.q0 :=
      funext fun G => F.a37Run_law eS eT hF.dyadicData _ _ G
    rw [e]
    exact hpriv n I S F hF
  · intro n hn hev x hx Tp _ _ I S F hF mS mT eS eT
    have e : (fun G =>
        (PMF.uniformOfFintype (Fin (F.bitsA37 mS mT) → Bool)).map
          (F.a37Run eS eT pub.prm.n0 pub.prm.q0 G)) = F.a37Law pub.prm.n0 pub.prm.q0 :=
      funext fun G => F.a37Run_law eS eT hF.dyadicData _ _ G
    rw [e]
    exact hutil n hn hev x hx I S F hF

/-- The public-parameter facts `h_y > 0`, `M > 0`, `v > 0` from the oracle specification, for
`n ≥ 1`. -/
private lemma oracleSpec_pos (pub : A37Public d γ ε) {n : ℕ} (hn : 1 ≤ n) {Tp : Type} [Fintype Tp]
    [Nonempty Tp] {I : A37Inputs n (SignSketch pub.prm.CT n) Tp} (S : A37OracleSpec pub I) :
    0 < I.hy ∧ 0 < I.Mr ∧ 0 < I.v := by
  refine ⟨S.inputs.hy_pos, ?_, ?_⟩
  · rw [S.inputs.Mr_eq]
    exact_mod_cast pub.prm.M_pos
  · rw [S.inputs.v_eq]
    have hσ : (0 : ℝ) < pub.prm.σ := by exact_mod_cast pub.prm.one_le_σ
    have hα : (0 : ℝ) < pub.prm.α := by exact_mod_cast pub.prm.α_pos
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    positivity

/-- **The dyadic instance as a corollary**: `weakRecovery_lawLevel_gen` with `F = dyadicFinite I`
(which meets `A37FiniteSpecOK` by `dyadicFinite_finiteSpecOK`) gives the statement of
`weakRecovery_lawLevel`. -/
theorem weakRecovery_lawLevel_dyadic (hε : 0 < ε) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hKS : 1 < d * γ ^ 2)
    (hW : KSMain.WalkWitness d γ) (hI : KSMain.BetheHessianInertia d γ)
    (hRIP : KSMain.RandomSignRIP) (hPre : Cited.PrekopaMarginal)
    (hIso : Cited.LV07Isoperimetry) (hMix : Cited.LV07Mixing) :
    ∃ (pub : A37Public d γ ε) (c₀ c₁ : ℝ) (n₀ : ℕ), 0 < c₀ ∧ 0 < c₁ ∧ d * (1 + γ) ≤ n₀ ∧
      (∀ (n : ℕ) {Tp : Type} [Fintype Tp] [Nonempty Tp]
        (I : A37Inputs n (SignSketch pub.prm.CT n) Tp), A37OracleSpec pub I →
        KSMain.PureDP KSMain.EdgeAdjacent ε ((dyadicFinite I).a37Law pub.prm.n0 pub.prm.q0)) ∧
      (∀ n : ℕ, n₀ ≤ n → Even n → ∀ x : KSMain.Label n, KSMain.Balanced x →
        ∀ {Tp : Type} [Fintype Tp] [Nonempty Tp]
          (I : A37Inputs n (SignSketch pub.prm.CT n) Tp), A37OracleSpec pub I →
          1 - Real.exp (-c₁ * n) ≤
            KSMain.eventProb
              ((KSMain.sbmLaw d γ x).bind ((dyadicFinite I).a37Law pub.prm.n0 pub.prm.q0))
              {y | c₀ ≤ KSMain.absOverlap y x}) := by
  obtain ⟨pub, c₀, c₁, n₀, h0, h1, h2, hpriv, hutil⟩ :=
    weakRecovery_lawLevel_gen hε hγ0 hγ1 hKS hW hI hRIP hPre hIso hMix
  have hd1 : 1 < d := by
    by_contra h
    push Not at h
    have hγ2 : γ ^ 2 < 1 := by nlinarith
    nlinarith [sq_nonneg γ]
  have hn₀ : 1 ≤ n₀ := by
    by_contra h
    have h0' : n₀ = 0 := by omega
    rw [h0', Nat.cast_zero] at h2
    nlinarith [mul_pos (by linarith : (0 : ℝ) < d) hγ0]
  refine ⟨pub, c₀, c₁, n₀, h0, h1, h2, ?_, ?_⟩
  · intro n Tp _ _ I S
    by_cases hn : pub.prm.n0 ≤ n
    · have hn1 : 1 ≤ n := pos_of_n0_gen pub.prm hn
      obtain ⟨hhy, hMr, hv⟩ := oracleSpec_pos pub hn1 S
      exact hpriv n I S _ (dyadicFinite_finiteSpecOK pub I hn1 hhy hMr hv)
    · exact a37Law_small_private_gen _ (not_le.mp hn) hε.le
  · intro n hn hev x hx Tp _ _ I S
    have hn1 : 1 ≤ n := hn₀.trans hn
    obtain ⟨hhy, hMr, hv⟩ := oracleSpec_pos pub hn1 S
    exact hutil n hn hev x hx I S _ (dyadicFinite_finiteSpecOK pub I hn1 hhy hMr hv)

end Main

end

end PurePrivacy1694.KSA37
