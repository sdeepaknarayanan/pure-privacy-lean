import Solutions.KSA35
import Solutions.KSUtility
import Solutions.KSCachedField

set_option autoImplicit false

/-!
# Utility of Algorithm A.37: the count (A.62) for its output law

Source: STOC 2027 submission 1694, the utility part of the proof of Proposition A.23 and
Theorem 8.1, equation (A.62) (printed pp.250–251), for the output law of Algorithm A.37
(printed p.250); Lemma A.25 (printed p.230); (A.51)–(A.52), (A.57)–(A.61) (printed pp.246–249).

1. **The SBM-averaged split** (`eventProb_bind_le_of_good`). If every graph of an event `U`
   fails with probability at most `B ≥ 0`, the failure probability averaged over the graph law is
   at most `Pr[G ∉ U] + B`. This is the first step of (A.62), with `U` the useful-graph event
   (A.29) of Lemma A.25 (`usefulEvent`).
2. **The per-graph bound** (`a37Law_fail_le_of_useful`). On a graph whose exact optima have gap
   at least `2h` (the first half of (A.29)) and whose certified lower optima meet Lemma A.24, the
   output law `a37Law` of Algorithm A.37 has overlap below `a_*` with probability at most the sum
   of terms 2–6 of (A.62):
   `2e^{2ξ}·11e^{-c_u n} + C_ε̄ e^{-(10-log 2)n} + 5e^{2ξ}e^{-3shn/(32Δ)} + 2^{-30n} + 2q₀2^{-29n}`.
   The terms come, in this order, from the final mixture (A.60)–(A.61) (`a37Law_eventProb`),
   Lemma A.35 / (A.59) (`Pfin_eventProb_le`), canonicalization (A.58) (`P0_eventProb`,
   `KSGlue.absOverlap_canonicalize`), the extension (A.57) (`extLaw_real_of_certified`,
   `KSUtility.a62_extension_loss` with the depth bound `d̃ ≥ hn/(8Δ)` of (A.28)), the inner repair
   (A.51)–(A.52) (`repairedLaw_toMeasure`, `KSUtility.a62_inner_loss`) and term 2.
3. **The exponential bound** (`a37Law_utility_of_lemmaA25`, `a37Law_utility`). With term 1 and the
   depth bound from `KSGlue.lemmaA25` (Lemma A.25 for the actual certificate, from the cited
   Lemma 8.6), the count `KSUtility.a62_utility_count` gives `c₁ > 0` and `n₀` with
   `1 − e^{−c₁ n} ≤ Pr[|⟨x̂, x⟩|/n ≥ a_*]` for every even `n ≥ n₀`, every balanced `x`, and every
   input of Algorithm A.37 built from the public parameters (`ParamsMatch`) whose certified lower
   optima meet Lemma A.24 and whose finite simulation meets Lemma A.35 (`A37UtilityClause`).
4. **(A.50) from the cached field** (`A37UtilityClause.cachedField`): for the comparison family
   `KSField.Pbar …` of the cached comparison sampler, `hTVin` is discharged by
   `KSField.hTVin_A50`.

## The two comparison hypotheses

Term 2 of (A.62) is not proved here. The utility statements take exactly two statements about a
comparison family `P̄ : Graph n → PMF (Fin n → Bool)` (a parameter, so that this file does not
depend on how `P̄` is built):

* `hTVin`: `‖P_G − P̄_G‖_TV ≤ τ^in_n = e^{-10n}` on every certified graph, with `P_G = compLaw G`.
  This is (A.50), exactly the conclusion of `KSField.hTVin_A50` with `P̄ = KSField.Pbar …`.
* `hterm2`: on every useful graph, `P̄_G` gives overlap below `a_*` probability at most
  `2e^{2ξ}·11e^{-c_u n}` (`C_u = 11`, `c_u = KSUtility.utilityRate prm`). This is the conclusion
  of (A.42) with Lemmas 8.16–8.18, in the form proved per sketch by `KSUtility.a62_term2`.

## Deviations from the paper

* The paper says that `P_G` fails with probability at most `2e^{2ξ}C_u e^{-c_u n}` and then adds
  the (A.52) loss `λ_n + (1−λ_n)τ^in_n`, which is a bound on `‖P'_G − P̄_G‖_TV`, not on
  `‖P'_G − P_G‖_TV`. The density comparison (A.42) controls `P̄_G`, so term 2 is stated here for
  `P̄_G`: with `P'_G = (1−λ_n) P_G + λ_n U` and `‖P_G − P̄_G‖_TV ≤ τ^in_n`, `P'_G` fails with
  probability at most `P̄_G(fail) + λ_n + (1−λ_n)τ^in_n`, the paper's terms 2 and 3.
* The paper's useful event is used only through its first half (gap `≥ 2h`, for the depth bound
  and certification) and through `hterm2` (where the planted-signal half is needed).
* The cutoff of the small-size branch is any `cutoff ≤ n`; the repair numerator is `prm.q0`.
-/

open MeasureTheory
open scoped ENNReal BigOperators Matrix RealInnerProductSpace

namespace PurePrivacy1694.KSA37

open PurePrivacy1694KSCertifiedDepth KS1694ActualUsefulGraph PurePrivacy1694KSScoreSensitivity

noncomputable section

/-! ## Event probabilities -/

section EventHelpers

private lemma outer_le_one {Y : Type*} (P : PMF Y) (E : Set Y) : P.toOuterMeasure E ≤ 1 := by
  have h1 : P.toOuterMeasure Set.univ = 1 :=
    (P.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)
  exact (MeasureTheory.measure_mono (Set.subset_univ E)).trans h1.le

private lemma eventProb_nonneg {Y : Type*} (P : PMF Y) (E : Set Y) :
    0 ≤ KSMain.eventProb P E :=
  ENNReal.toReal_nonneg

private lemma eventProb_le_one {Y : Type*} (P : PMF Y) (E : Set Y) :
    KSMain.eventProb P E ≤ 1 := by
  unfold KSMain.eventProb
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using outer_le_one P E)

private lemma eventProb_compl {Y : Type*} (P : PMF Y) (E : Set Y) :
    KSMain.eventProb P Eᶜ = 1 - KSMain.eventProb P E := by
  let _ : MeasurableSpace Y := ⊤
  have hE : MeasurableSet E := MeasurableSpace.measurableSet_top
  unfold KSMain.eventProb
  rw [← P.toMeasure_apply_eq_toOuterMeasure_apply hE.compl,
    ← P.toMeasure_apply_eq_toOuterMeasure_apply hE, ← measureReal_def, ← measureReal_def,
    probReal_compl_eq_one_sub hE]

private lemma toMeasure_real {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (P : PMF Ω) (E : Set Ω) : P.toMeasure.real E = KSMain.eventProb P E :=
  KSGlue.toProbabilityMeasure_real P E

private lemma eventProb_eq_mass {Ω : Type*} [Fintype Ω] (P : PMF Ω) (E : Set Ω) :
    KSMain.eventProb P E = SBM.eventMass (SBM1694FiniteWalk.mass P) E :=
  KSGlue.eventProb_eq_eventMass P E

/-- Total variation controls every event with constant one. -/
private lemma eventProb_le_add_tv {Ω : Type*} [Fintype Ω] (P Q : PMF Ω) (E : Set Ω) :
    KSMain.eventProb P E ≤
      KSMain.eventProb Q E + SBM1694FiniteWalk.totalVariation P Q := by
  rw [eventProb_eq_mass, eventProb_eq_mass]
  have h := SBM.eventMass_sub_le_totalVariation P Q E
  linarith [(abs_le.mp h).2]

/-- The real mass of a two-term mixture with real weights. -/
private lemma real_mix {α : Type*} [MeasurableSpace α] (μ ν : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (S : Set α) :
    (ENNReal.ofReal p • μ + ENNReal.ofReal q • ν).real S = p * μ.real S + q * ν.real S := by
  rw [measureReal_def, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul,
    smul_eq_mul, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ S))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν S)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq,
    measureReal_def, measureReal_def]

end EventHelpers

/-! ## 1. The SBM-averaged split -/

/-- **The SBM-averaged split** (first step of (A.62)): if every graph in `U` fails with
probability at most `B ≥ 0`, then the failure probability averaged over `μ` is at most
`Pr_μ[G ∉ U] + B`. -/
theorem eventProb_bind_le_of_good {Γ Ω : Type*} (μ : PMF Γ) (A : Γ → PMF Ω) (U : Set Γ)
    (E : Set Ω) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ G ∈ U, KSMain.eventProb (A G) E ≤ B) :
    KSMain.eventProb (μ.bind A) E ≤ KSMain.eventProb μ Uᶜ + B := by
  have hpt : ∀ G, μ G * (A G).toOuterMeasure E ≤
      Uᶜ.indicator μ G + μ G * ENNReal.ofReal B := by
    intro G
    by_cases hG : G ∈ U
    · have hfin : (A G).toOuterMeasure E ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (outer_le_one _ _)
      have hle : (A G).toOuterMeasure E ≤ ENNReal.ofReal B := by
        rw [← ENNReal.ofReal_toReal hfin]
        exact ENNReal.ofReal_le_ofReal (hB G hG)
      exact (mul_le_mul_of_nonneg_left hle zero_le).trans le_add_self
    · rw [Set.indicator_of_mem (Set.mem_compl hG)]
      calc μ G * (A G).toOuterMeasure E ≤ μ G * 1 :=
          mul_le_mul_of_nonneg_left (outer_le_one _ _) zero_le
        _ = μ G := mul_one _
        _ ≤ _ := le_self_add
  have htot : (μ.bind A).toOuterMeasure E ≤ μ.toOuterMeasure Uᶜ + ENNReal.ofReal B := by
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
    calc ∑' G, μ G * (A G).toOuterMeasure E
        ≤ ∑' G, (Uᶜ.indicator μ G + μ G * ENNReal.ofReal B) := ENNReal.tsum_le_tsum hpt
      _ = ∑' G, Uᶜ.indicator μ G + ∑' G, μ G * ENNReal.ofReal B := ENNReal.tsum_add
      _ = ∑' G, Uᶜ.indicator μ G + ENNReal.ofReal B := by
          rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
  have hfin1 : μ.toOuterMeasure Uᶜ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (outer_le_one _ _)
  unfold KSMain.eventProb
  calc ((μ.bind A).toOuterMeasure E).toReal
      ≤ (μ.toOuterMeasure Uᶜ + ENNReal.ofReal B).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, ENNReal.ofReal_ne_top⟩) htot
    _ = _ := by rw [ENNReal.toReal_add hfin1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hB0]

/-! ## 2. The inputs of Algorithm A.37 and the public parameters -/

section Params

variable {d γ ε : ℝ} {K L η : ℚ} {RIPConst : ℚ → ℕ → Prop}

/-- **The public parameters inside the inputs of Algorithm A.37**: the constants of (A.16) and
(A.19)–(A.20) carried by the inputs `I` are those of `prm`. These equations hold by construction
when `I` is built from `prm`. -/
structure ParamsMatch (prm : KSParams.KSPublicParams d γ ε K L η RIPConst) {n : ℕ}
    {Sk Tp : Type} (I : A37Inputs n Sk Tp) : Prop where
  /-- (A.16): `Δ = ΓL`. -/
  Δ_eq : I.Δ = prm.Δ
  /-- (A.16): `h = ην/16`. -/
  h_eq : I.h = prm.h
  /-- (A.19): `ε_a = ε̄/4`. -/
  εa_eq : I.εa = (prm.εa : ℝ)
  /-- (A.19): `ε_p = ε̄/2`. -/
  εp_eq : I.εp = (prm.εp : ℝ)
  /-- (A.19): `s = ε̄/2`. -/
  s_eq : I.s = (prm.s : ℝ)
  /-- (A.19): `ξ = ε̄/64`. -/
  ξ_eq : I.ξ = (prm.ξ : ℝ)
  /-- (A.20): `b_σ = αR/σ²`. -/
  bσ_eq : I.bσ = (prm.bσ : ℝ)

variable (prm : KSParams.KSPublicParams d γ ε K L η RIPConst) {n : ℕ} {Sk Tp : Type}
  {I : A37Inputs n Sk Tp}

/-- `λ_n` of (A.51) in the form of `KSUtility.a62_utility_count`. -/
private lemma lamIn_eq_prm (hm : ParamsMatch prm I) :
    I.lamIn = KS.FiniteRepair.repairWeight (2 ^ n) prm.εa prm.εp (Real.exp (-10 * n)) := by
  rw [I.lamIn_eq_paper, hm.εa_eq, hm.εp_eq]
  rfl

/-- `R_{2,n}` of (A.55) is `KSUtility.outerConstant`. -/
private lemma R2_eq_prm (hm : ParamsMatch prm I) :
    I.R2 = KSUtility.outerConstant prm n I.lamIn := by
  unfold A37Inputs.R2 KSCompare.outerR KSCompare.outerA KSCompare.outerB A37Inputs.Kn
    A37Inputs.tauIn KSUtility.outerConstant
  rw [hm.bσ_eq, hm.ξ_eq]

/-- The extension weight `v_n(t)` of (A.57) is `PurePrivacy1694Utility.mixingWeight`. -/
private lemma weight_eq_prm (hm : ParamsMatch prm I) (t : ℝ) :
    PurePrivacy1694.weight I.R2 I.s t =
      PurePrivacy1694Utility.mixingWeight (KSUtility.outerConstant prm n I.lamIn) prm.s t := by
  unfold PurePrivacy1694.weight PurePrivacy1694Utility.mixingWeight
  rw [R2_eq_prm prm hm, hm.s_eq]

end Params

/-! ## 3. The per-graph chain of (A.62) -/

section PerGraph

variable {d γ ε : ℝ} {K L η : ℚ} {RIPConst : ℚ → ℕ → Prop}
  (prm : KSParams.KSPublicParams d γ ε K L η RIPConst) {n : ℕ} {Sk Tp : Type}
  [Fintype Sk] [Nonempty Sk] [Fintype Tp] [Nonempty Tp] {I : A37Inputs n Sk Tp}

/-- The failure event on labels: canonicalization and `canonicalToLabel` leave it unchanged. -/
private lemma preimage_fail (x : KSMain.Label n) (c : ℝ) :
    KS.canonicalize n ⁻¹' (KSGlue.canonicalToLabel n ⁻¹' {y | KSMain.absOverlap y x < c}) =
      {ω | KSMain.absOverlap ω x < c} := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, KSGlue.absOverlap_canonicalize]

/-- **The stage identities and inequalities of (A.62) on one certified graph**, in the variables
of `KSUtility.a62_utility_count`: (A.61), (A.59) with (A.58), (A.57), and the inner repair
(A.51)–(A.52) with (A.50) for the comparison family `Pb`. -/
private lemma a62_chain (F : A37Finite I) (hm : ParamsMatch prm I) (hA35 : F.A35Holds)
    (hn : prm.n0 ≤ n) (cutoff : ℕ) (hcut : cutoff ≤ n) (x : KSMain.Label n)
    (G : KSMain.Graph n) (hc : I.certified G) (Pb : PMF (Fin n → Bool))
    (hTVin : SBM1694FiniteWalk.totalVariation (I.compLaw G) Pb ≤ A37Inputs.tauIn n) :
    ∃ fFin uQ f'' uRef f' : ℝ,
      0 ≤ fFin ∧ 0 ≤ uQ ∧ uQ ≤ 1 ∧
      KSMain.eventProb (F.a37Law cutoff prm.q0 G) {y | KSMain.absOverlap y x < prm.aStar} =
        (1 - KS.repairWeight n prm.q0) * fFin + KS.repairWeight n prm.q0 * uQ ∧
      fFin ≤ f'' + KS.simulationTolerance n ∧
      0 ≤ uRef ∧ uRef ≤ 1 ∧ 0 ≤ f' ∧
      f'' = (1 - PurePrivacy1694Utility.mixingWeight (KSUtility.outerConstant prm n I.lamIn)
            prm.s (I.depthQ G)) * uRef +
          PurePrivacy1694Utility.mixingWeight (KSUtility.outerConstant prm n I.lamIn) prm.s
            (I.depthQ G) * f' ∧
      f' ≤ KSMain.eventProb Pb {ω | KSMain.absOverlap ω x < prm.aStar} +
        (I.lamIn + (1 - I.lamIn) * Real.exp (-10 * n)) := by
  set S : Set (Fin n → Bool) := {ω | KSMain.absOverlap ω x < (prm.aStar : ℝ)} with hS
  have hn0 : n ≠ 0 := by
    have := prm.four_le_n0
    omega
  have hthr := prm.repair_threshold n hn
  have hpre := preimage_fail x (prm.aStar : ℝ)
  have hU1 : IsProbabilityMeasure (U1 n) := by unfold U1; infer_instance
  obtain ⟨hl0, hl1⟩ := I.lamIn_mem
  refine ⟨KSMain.eventProb (F.Pfin G) (KSGlue.canonicalToLabel n ⁻¹' S),
    KSMain.eventProb (KS.uniformCanonical n) (KSGlue.canonicalToLabel n ⁻¹' S),
    (I.extLaw G : Measure (Fin n → Bool)).real S, I.outerRefLaw.toMeasure.real S,
    (I.repairedLaw G).toMeasure.real S, eventProb_nonneg _ _, eventProb_nonneg _ _,
    eventProb_le_one _ _, a37Law_eventProb F cutoff prm.q0 G hn0 hcut hthr S, ?_,
    measureReal_nonneg, measureReal_le_one, measureReal_nonneg, ?_, ?_⟩
  · -- (A.59) and (A.58)
    have h1 := Pfin_eventProb_le F hA35 G (KSGlue.canonicalToLabel n ⁻¹' S)
    rw [P0_eventProb (I := I), hpre] at h1
    exact h1
  · -- (A.57)
    rw [extLaw_real_of_certified G hc S, weight_eq_prm prm hm]
  · -- (A.51)–(A.52) with (A.50)
    have hrep : (I.repairedLaw G).toMeasure.real S =
        (1 - I.lamIn) * (I.compLaw G).toMeasure.real S + I.lamIn * (U1 n).real S := by
      rw [I.repairedLaw_toMeasure G, real_mix _ _ (sub_nonneg.mpr hl1) hl0]
    have hcomp : (I.compLaw G).toMeasure.real S ≤ KSMain.eventProb Pb S + A37Inputs.tauIn n := by
      rw [toMeasure_real]
      exact (eventProb_le_add_tv _ _ S).trans (add_le_add le_rfl hTVin)
    have hU : (U1 n).real S ≤ 1 := measureReal_le_one
    have hbar0 := eventProb_nonneg Pb S
    have htau : A37Inputs.tauIn n = Real.exp (-10 * n) := rfl
    rw [hrep, ← htau]
    have h1 : (1 - I.lamIn) * (I.compLaw G).toMeasure.real S ≤
        (1 - I.lamIn) * (KSMain.eventProb Pb S + A37Inputs.tauIn n) :=
      mul_le_mul_of_nonneg_left hcomp (sub_nonneg.mpr hl1)
    have h2 : I.lamIn * (U1 n).real S ≤ I.lamIn := by nlinarith
    nlinarith [mul_nonneg hl0 hbar0]

omit [Fintype Sk] [Nonempty Sk] [Fintype Tp] [Nonempty Tp] in
/-- The depth bound gives membership in the numerical certified class `C̃`. -/
private lemma certified_of_depth (hn : 0 < n) (G : KSMain.Graph n)
    (hdepth : (prm.h : ℝ) * n / (8 * prm.Δ) ≤ (I.depthQ G : ℝ)) : I.certified G := by
  have hh : (0 : ℝ) < prm.h := by exact_mod_cast prm.h_pos
  have hΔ : (0 : ℝ) < prm.Δ := by exact_mod_cast prm.Δ_pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (I.depthQ G : ℝ) := lt_of_lt_of_le (by positivity) hdepth
  have : (0 : ℚ) < I.depthQ G := by exact_mod_cast hpos
  exact this

/-- The extension weight lies in `[0, 1]` and the extension loses at most `1 − v`. -/
private lemma ext_le (lam : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (dtil uRef f' : ℝ)
    (hdt : 0 ≤ dtil) (hu1 : uRef ≤ 1) (hf' : 0 ≤ f') :
    (1 - PurePrivacy1694Utility.mixingWeight (KSUtility.outerConstant prm n lam) prm.s dtil) *
        uRef + PurePrivacy1694Utility.mixingWeight (KSUtility.outerConstant prm n lam) prm.s
          dtil * f' ≤
      (1 - PurePrivacy1694Utility.mixingWeight (KSUtility.outerConstant prm n lam) prm.s dtil) +
        f' := by
  have hR1 := (KSUtility.outerConstant_bounds prm n lam hl0 hl1).1
  have hs : (0 : ℝ) < prm.s := by exact_mod_cast prm.s_pos
  have hv0 := PurePrivacy1694Utility.mixingWeight_nonneg (s := (prm.s : ℝ)) hR1 hs hdt
  have hv1 := PurePrivacy1694Utility.mixingWeight_le_one (s := (prm.s : ℝ)) (t := dtil) hR1
  nlinarith [mul_le_mul_of_nonneg_left hu1 (sub_nonneg.mpr hv1), mul_le_mul_of_nonneg_right hv1 hf']

/-- **The per-graph bound of (A.62)** on a useful graph: if the exact optima `V, W` of `G` have
gap at least `2h` (the first half of the useful event (A.29)), the computed lower optima meet the
Lemma A.24 tolerance, Lemma A.35 holds, and the comparison family `P̄_G` satisfies (A.50)
(`hTVin`) and fails with probability at most `2e^{2ξ}·11e^{-c_u n}` (`hterm2`), then Algorithm
A.37 outputs overlap below `a_*` with probability at most terms 2–6 of (A.62). -/
theorem a37Law_fail_le_of_useful (F : A37Finite I) (hm : ParamsMatch prm I) (hA35 : F.A35Holds)
    (hn : prm.n0 ≤ n) (cutoff : ℕ) (hcut : cutoff ≤ n) (x : KSMain.Label n)
    (G : KSMain.Graph n) (V W : ℝ)
    (hV : CertifiedLower V (I.lowerV G) (certificateTolerance n I.Δ I.h))
    (hW : CertifiedLower W (I.lowerW G) (certificateTolerance n I.Δ I.h))
    (hgap : 2 * (prm.h : ℝ) ≤ V - W) (Pb : PMF (Fin n → Bool))
    (hTVin : SBM1694FiniteWalk.totalVariation (I.compLaw G) Pb ≤ A37Inputs.tauIn n)
    (hterm2 : KSMain.eventProb Pb {ω | KSMain.absOverlap ω x < prm.aStar} ≤
      2 * Real.exp (2 * prm.ξ) * (11 * Real.exp (-KSUtility.utilityRate prm * n))) :
    KSMain.eventProb (F.a37Law cutoff prm.q0 G) {y | KSMain.absOverlap y x < prm.aStar} ≤
      2 * Real.exp (2 * prm.ξ) * (11 * Real.exp (-KSUtility.utilityRate prm * n)) +
        (1 + (1 + Real.exp prm.εa) / (Real.exp prm.εp - 1)) *
          Real.exp (-(10 - Real.log 2) * n) +
        5 * Real.exp (2 * prm.ξ) * Real.exp (-(3 * prm.s * prm.h / (32 * prm.Δ)) * n) +
        ((2 : ℝ) ^ (30 * n))⁻¹ + 2 * (prm.q0 : ℝ) * ((2 : ℝ) ^ (29 * n))⁻¹ := by
  have hn0 : 0 < n := lt_of_lt_of_le (by have := prm.four_le_n0; omega) hn
  -- the depth bound (A.28)
  have hcut4 : 4 * prm.Δ / prm.h ≤ (n : ℚ) :=
    prm.depth_le_n0.trans (by exact_mod_cast hn)
  rw [hm.Δ_eq, hm.h_eq] at hV hW
  have hdQ := numericalDepth_deep_margin n prm.Δ prm.h (I.lowerV G) (I.lowerW G) V W hn0
    prm.Δ_pos prm.h_pos hcut4 hV hW hgap
  have hdQ' : prm.h * n / (8 * prm.Δ) ≤ I.depthQ G := by
    rw [A37Inputs.depthQ, hm.Δ_eq, hm.h_eq]
    exact hdQ
  have hdepth : (prm.h : ℝ) * n / (8 * prm.Δ) ≤ (I.depthQ G : ℝ) := by exact_mod_cast hdQ'
  have hc := certified_of_depth prm hn0 G hdepth
  obtain ⟨fFin, uQ, f'', uRef, f', hFin0, huQ0, huQ1, hQ, hsim, huR0, huR1, hf'0, hext,
    hinner⟩ := a62_chain prm F hm hA35 hn cutoff hcut x G hc Pb hTVin
  obtain ⟨hl0, hl1⟩ := I.lamIn_mem
  -- final mixture
  have hw0 : 0 ≤ KS.repairWeight n prm.q0 := KS.repairWeight_nonneg n prm.q0
  have hQle : KSMain.eventProb (F.a37Law cutoff prm.q0 G) {y | KSMain.absOverlap y x < prm.aStar}
      ≤ fFin + KS.repairWeight n prm.q0 := by
    rw [hQ]
    nlinarith [mul_nonneg hw0 hFin0]
  -- extension
  have hdt0 : (0 : ℝ) ≤ I.depthQ G := le_trans (by
    have hh : (0 : ℝ) < prm.h := by exact_mod_cast prm.h_pos
    have hΔ : (0 : ℝ) < prm.Δ := by exact_mod_cast prm.Δ_pos
    positivity) hdepth
  have hextle := ext_le prm (n := n) I.lamIn hl0 hl1 _ uRef f' hdt0 huR1 hf'0
  rw [← hext] at hextle
  have hloss := KSUtility.a62_extension_loss prm n I.lamIn hl0 hl1 _ hdepth
  -- inner repair
  have hεp : (0 : ℝ) < prm.εp := by
    have := prm.εa_pos
    have := prm.εa_le_εp
    exact_mod_cast (by linarith : (0 : ℚ) < prm.εp)
  have hin := KSUtility.a62_inner_loss n prm.εa prm.εp hεp
  rw [← lamIn_eq_prm prm hm] at hin
  have hsimeq : KS.simulationTolerance n = ((2 : ℝ) ^ (30 * n))⁻¹ := rfl
  have hrepeq : KS.repairWeight n prm.q0 = 2 * (prm.q0 : ℝ) * ((2 : ℝ) ^ (29 * n))⁻¹ := by
    rw [KS.repairWeight, div_eq_mul_inv]
  rw [hsimeq] at hsim
  rw [hrepeq] at hQle
  linarith

end PerGraph

/-! ## 4. The exponential bound -/

section Exponential

variable {d γ ε : ℝ}

/-- **The useful-graph event (A.29)** of Lemma A.25 for the certificate `Q_G = certQ … G`,
`Γ = 2 + 4K/η`, `h = ην/16`, `b = η/(16K)` and planted labels `x`: the gap of the exact optima
is at least `2h` and every maximizer of the score has planted signal above `b`. -/
def usefulEvent (B ℓ k : ℕ) (t s₀ : ℝ) (K η ν : ℚ) {n : ℕ} (x : KSMain.Label n) :
    Set (KSMain.Graph n) :=
  {G | 2 * (KSGlue.ksMargin η ν : ℝ) ≤
      value (KSGlue.ksGamma K η : ℝ) η (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G) -
        cappedValue (KSGlue.ksGamma K η : ℝ) ν η
          (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G) ∧
    ∀ X ∈ feasibleSet (KSGlue.ksGamma K η : ℝ),
      penalizedScore η (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G) X =
          value (KSGlue.ksGamma K η : ℝ) η (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G) →
        (KSGlue.ksSignal K η : ℝ) <
          ⟪KS1694Rounding.normalizedPlanted (fun i => KSMain.sign (x i)),
            X.toEuclideanLin (KS1694Rounding.normalizedPlanted (fun i => KSMain.sign (x i)))⟫}

/-- **The utility clause of Theorem 8.1 for Algorithm A.37** with public parameters `prm` and
the certificate `certQ B ℓ k t (certK₀ B t) s₀`: there are `c₁ > 0` and `n₀ ≥ n₀(prm)` such that
for every even `n ≥ n₀`, every balanced `x`, every input `I` of Algorithm A.37 built from `prm`
whose lower optima meet Lemma A.24 for the exact optima of (A.23), every finite simulation `F`
meeting Lemma A.35, every cutoff `≤ n`, and every comparison family `P̄` meeting (A.50)
(`hTVin`) and term 2 of (A.62) on useful graphs (`hterm2`), the output overlaps `x` by at least
`a_*` except with probability at most `e^{-c₁ n}` over the graph and the algorithm. -/
def A37UtilityClause {K L η : ℚ} {RIPConst : ℚ → ℕ → Prop}
    (prm : KSParams.KSPublicParams d γ ε K L η RIPConst) (B ℓ k : ℕ) (t s₀ : ℝ) : Prop :=
  ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ n₀ : ℕ, prm.n0 ≤ n₀ ∧
    ∀ n : ℕ, n₀ ≤ n → Even n → ∀ x : KSMain.Label n, KSMain.Balanced x →
    ∀ {Sk Tp : Type} [Fintype Sk] [Nonempty Sk] [Fintype Tp] [Nonempty Tp]
      (I : A37Inputs n Sk Tp) (F : A37Finite I) (cutoff : ℕ)
      (Pbar : KSMain.Graph n → PMF (Fin n → Bool)),
      ParamsMatch prm I →
      I.A24Spec
        (fun G => value (KSGlue.ksGamma K η : ℝ) η
          (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G))
        (fun G => cappedValue (KSGlue.ksGamma K η : ℝ) prm.ν η
          (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G)) →
      F.A35Holds →
      cutoff ≤ n →
      (∀ G, I.certified G →
        SBM1694FiniteWalk.totalVariation (I.compLaw G) (Pbar G) ≤ A37Inputs.tauIn n) →
      (∀ G ∈ usefulEvent B ℓ k t s₀ K η prm.ν x,
        KSMain.eventProb (Pbar G) {ω | KSMain.absOverlap ω x < prm.aStar} ≤
          2 * Real.exp (2 * prm.ξ) * (11 * Real.exp (-KSUtility.utilityRate prm * n))) →
      1 - Real.exp (-c₁ * n) ≤
        KSMain.eventProb ((KSMain.sbmLaw d γ x).bind (F.a37Law cutoff prm.q0))
          {y | (prm.aStar : ℝ) ≤ KSMain.absOverlap y x}

/-- **The exponential utility bound from the conclusions of Lemma A.25**: the depth bound (A.28)
and the useful-event probability (A.29), with `ν = ν(prm)`, give the utility clause through
`KSUtility.a62_utility_count`. -/
theorem a37Law_utility_of_lemmaA25 {K L η : ℚ} {RIPConst : ℚ → ℕ → Prop}
    (prm : KSParams.KSPublicParams d γ ε K L η RIPConst) (B ℓ k : ℕ) (t s₀ : ℝ)
    (hdeep : ∀ (n : ℕ) (G : KSMain.Graph n) (a b : ℚ), 0 < n →
      4 * (KSGlue.ksGamma K η * L) / KSGlue.ksMargin η prm.ν ≤ (n : ℚ) →
      CertifiedLower
        (value (KSGlue.ksGamma K η : ℝ) η (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G)) a
        (certificateTolerance n (KSGlue.ksGamma K η * L) (KSGlue.ksMargin η prm.ν)) →
      CertifiedLower
        (cappedValue (KSGlue.ksGamma K η : ℝ) prm.ν η
          (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G)) b
        (certificateTolerance n (KSGlue.ksGamma K η * L) (KSGlue.ksMargin η prm.ν)) →
      2 * (KSGlue.ksMargin η prm.ν : ℝ) ≤
        value (KSGlue.ksGamma K η : ℝ) η (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G) -
          cappedValue (KSGlue.ksGamma K η : ℝ) prm.ν η
            (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G) →
      KSGlue.ksMargin η prm.ν * n / (8 * (KSGlue.ksGamma K η * L)) ≤
        numericalDepth n (KSGlue.ksGamma K η * L) (KSGlue.ksMargin η prm.ν) a b)
    (huseful : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ∀ x : KSMain.Label n, KSMain.Balanced x → d * (1 + γ) ≤ n →
        1 - 2 * Real.exp (-c * n) ≤
          KSMain.eventProb (KSMain.sbmLaw d γ x) (usefulEvent B ℓ k t s₀ K η prm.ν x)) :
    A37UtilityClause prm B ℓ k t s₀ := by
  obtain ⟨c, hc, N, huse⟩ := huseful
  obtain ⟨c₁, hc₁, n₁, hn₁, hcount⟩ := KSUtility.a62_utility_count prm 2 c (by norm_num) hc
  refine ⟨c₁, hc₁, max n₁ N, hn₁.trans (le_max_left _ _), ?_⟩
  intro n hn hev x hx Sk Tp _ _ _ _ I F cutoff Pbar hm hA24 hA35 hcut hTVin hterm2
  have hn₁n : n₁ ≤ n := (le_max_left _ _).trans hn
  have hn0 : prm.n0 ≤ n := hn₁.trans hn₁n
  have hNn : N ≤ n := (le_max_right _ _).trans hn
  have hnpos : 0 < n := lt_of_lt_of_le (by have := prm.four_le_n0; omega) hn0
  have hΓ : KSGlue.ksGamma K η * L = prm.Δ := by
    rw [prm.Δ_eq, prm.Γ_eq]
    rfl
  have hhh : KSGlue.ksMargin η prm.ν = prm.h := by
    rw [prm.h_eq]
    rfl
  have hh : (0 : ℝ) < prm.h := by exact_mod_cast prm.h_pos
  have hΔ : (0 : ℝ) < prm.Δ := by exact_mod_cast prm.Δ_pos
  have hs : (0 : ℝ) < prm.s := by exact_mod_cast prm.s_pos
  have hεp : (0 : ℝ) < prm.εp := by
    have := prm.εa_pos
    have := prm.εa_le_εp
    exact_mod_cast (by linarith : (0 : ℚ) < prm.εp)
  set U := usefulEvent B ℓ k t s₀ K η prm.ν x with hUdef
  set Sfail : Set (KSMain.Label n) := {y | KSMain.absOverlap y x < (prm.aStar : ℝ)} with hSf
  set pBad := KSMain.eventProb (KSMain.sbmLaw d γ x) Uᶜ with hpBad
  -- term 1: Lemma A.25 (A.29)
  have hsize : d * (1 + γ) ≤ n := by
    have h1 := prm.edge_le_n0
    have h2 : (prm.n0 : ℝ) ≤ n := by exact_mod_cast hn0
    linarith
  have hU := huse n hNn hev x hx hsize
  have hbad : pBad ≤ 2 * Real.exp (-c * n) := by
    rw [hpBad, eventProb_compl]
    linarith
  set lam := KS.FiniteRepair.repairWeight (2 ^ n) prm.εa prm.εp (Real.exp (-10 * n)) with hlam
  obtain ⟨hl0, hl1⟩ := KS.FiniteRepair.repairWeight_mem (2 ^ n) prm.εa prm.εp
    (Real.exp (-10 * n)) hεp (Real.exp_pos _).le
  -- the count with all stage terms zero: `pBad ≤ e^{-c₁ n}`
  have hzero : pBad ≤ Real.exp (-c₁ * n) := by
    refine hcount n hn₁n pBad pBad 0 0 0 0 0 0 0 0 lam ((prm.h : ℝ) * n / (8 * prm.Δ)) hbad
      (by linarith) le_rfl le_rfl zero_le_one (by ring) ?_ le_rfl hl0 hl1 le_rfl zero_le_one
      le_rfl (by ring) le_rfl rfl ?_ (by positivity)
    · have : 0 ≤ KS.simulationTolerance n := by unfold KS.simulationTolerance; positivity
      linarith
    · have : 0 ≤ (1 - lam) * Real.exp (-10 * n) :=
        mul_nonneg (sub_nonneg.mpr hl1) (Real.exp_pos _).le
      linarith
  -- per useful graph: `pBad + Pr_G[fail] ≤ e^{-c₁ n}`
  have hgood : ∀ G ∈ U, KSMain.eventProb (F.a37Law cutoff prm.q0 G) Sfail ≤
      Real.exp (-c₁ * n) - pBad := by
    intro G hG
    -- the depth bound (A.28) from Lemma A.25
    have hVc := (hA24 G).1
    have hWc := (hA24 G).2
    rw [hm.Δ_eq, hm.h_eq, ← hΓ, ← hhh] at hVc hWc
    have hcut4 : 4 * (KSGlue.ksGamma K η * L) / KSGlue.ksMargin η prm.ν ≤ (n : ℚ) := by
      rw [hΓ, hhh]
      exact prm.depth_le_n0.trans (by exact_mod_cast hn0)
    have hdQ := hdeep n G (I.lowerV G) (I.lowerW G) hnpos hcut4 hVc hWc hG.1
    rw [hΓ, hhh] at hdQ
    have hdQ' : prm.h * n / (8 * prm.Δ) ≤ I.depthQ G := by
      rw [A37Inputs.depthQ, hm.Δ_eq, hm.h_eq]
      exact hdQ
    have hdepth : (prm.h : ℝ) * n / (8 * prm.Δ) ≤ (I.depthQ G : ℝ) := by exact_mod_cast hdQ'
    have hc := certified_of_depth prm hnpos G hdepth
    obtain ⟨fFin, uQ, f'', uRef, f', hFin0, huQ0, huQ1, hQ, hsim, huR0, huR1, hf'0, hext,
      hinner⟩ := a62_chain prm F hm hA35 hn0 cutoff hcut x G hc (Pbar G) (hTVin G hc)
    obtain ⟨hil0, hil1⟩ := I.lamIn_mem
    have h := hcount n hn₁n (pBad + KSMain.eventProb (F.a37Law cutoff prm.q0 G) Sfail) pBad
      (KSMain.eventProb (F.a37Law cutoff prm.q0 G) Sfail) uQ fFin f'' f'' uRef f'
      (KSMain.eventProb (Pbar G) {ω | KSMain.absOverlap ω x < prm.aStar}) I.lamIn (I.depthQ G)
      hbad le_rfl hFin0 huQ0 huQ1 hQ hsim le_rfl hil0 hil1 huR0 huR1 hf'0 hext hdepth
      (lamIn_eq_prm prm hm) hinner (hterm2 G hG)
    linarith
  -- the SBM-averaged split
  have hsplit := eventProb_bind_le_of_good (KSMain.sbmLaw d γ x) (F.a37Law cutoff prm.q0) U Sfail
    (sub_nonneg.mpr hzero) hgood
  have hcompl : {y : KSMain.Label n | (prm.aStar : ℝ) ≤ KSMain.absOverlap y x} = Sfailᶜ := by
    ext y
    simp only [hSf, Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
  rw [hcompl, eventProb_compl]
  linarith

/-- **Utility of Algorithm A.37 above the Kesten–Stigum threshold** (the probability bound of
Theorem 8.1 at law level): from the cited Lemma 8.6, there is a certificate with rational bounds
`K, L, η` (row bound and edge sensitivity as in `KSGlue.lemmaA25`) such that for all public
parameters with these `K, L, η`, the utility clause `A37UtilityClause` holds. -/
theorem a37Law_utility (hd : 0 < d) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (h86 : KSMain.WalkWitnessAndInertia d γ) :
    ∃ (B ℓ k : ℕ) (t s₀ : ℝ) (K L η : ℚ), 0 < η ∧ η ≤ K ∧ 0 < L ∧
      (∀ (n : ℕ) (G : KSMain.Graph n) (i : Fin n),
        ∑ j, |KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G i j| ≤ (K : ℝ)) ∧
      (∀ (n : ℕ) (G G' : KSMain.Graph n), KSMain.EdgeAdjacent G G' →
        entrywiseL1 (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G -
          KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G') ≤ (L : ℝ)) ∧
      ∀ {RIPConst : ℚ → ℕ → Prop} (prm : KSParams.KSPublicParams d γ ε K L η RIPConst),
        A37UtilityClause prm B ℓ k t s₀ := by
  obtain ⟨B, ℓ, k, t, s₀, K, L, η, hη, hηK, hL, hrow, hedge, hν⟩ :=
    KSGlue.lemmaA25 hd hγ0 hγ1 h86
  refine ⟨B, ℓ, k, t, s₀, K, L, η, hη, hηK, hL, hrow, hedge, ?_⟩
  intro RIPConst prm
  have hν1 : prm.ν < 1 := prm.ν_lt_quarter.trans (by norm_num)
  obtain ⟨_, _, hdeep, huseful⟩ := hν prm.ν prm.ν_pos hν1
  exact a37Law_utility_of_lemmaA25 prm B ℓ k t s₀ hdeep huseful

/-- **The utility clause with (A.50) discharged by the cached field**: for the comparison family
`P̄ = KSField.Pbar …` of the cached comparison sampler, `hTVin` is `KSField.hTVin_A50` (Lemma A.29
with the Lemma A.28 specification, the cited walk constant and Prékopa–Leindler, and the RIP
probability of the sketch), and only term 2 remains as a hypothesis. -/
theorem A37UtilityClause.cachedField {K L η : ℚ} {RIPConst : ℚ → ℕ → Prop}
    {prm : KSParams.KSPublicParams d γ ε K L η RIPConst} {B ℓ k : ℕ} {t s₀ : ℝ}
    (hU : A37UtilityClause prm B ℓ k t s₀) {C : ℝ} (hC0 : 0 < C)
    (hC : KSCached.WalkConstant C) (hPre : Cited.PrekopaMarginal) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ n₀ : ℕ, prm.n0 ≤ n₀ ∧
      ∀ n : ℕ, n₀ ≤ n → Even n → ∀ x : KSMain.Label n, KSMain.Balanced x →
      ∀ {Sk Tp : Type} [Fintype Sk] [Nonempty Sk] [Fintype Tp] [Nonempty Tp]
        (I : A37Inputs n Sk Tp) (F : A37Finite I) (cutoff : ℕ) {m : ℕ} {β σ Cσ ζ ϑ Wout : ℝ}
        (D : KSMain.Graph n → Sk → KSField.ComponentData m n) (rip : Sk → Prop),
        KSField.FieldParams I β σ ζ ϑ → KSField.WalkParams I C σ → 0 < Cσ →
        I.A28Spec (KSField.logJOf β σ Cσ D) rip ζ ϑ Wout →
        (∀ G, I.certified G → ∀ T, rip T → (D G T).Valid β σ I.R) →
        1 - Real.exp (-12 * n) ≤ KSMain.eventProb (sketchLaw Sk) {T | rip T} →
        ParamsMatch prm I →
        I.A24Spec
          (fun G => value (KSGlue.ksGamma K η : ℝ) η
            (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G))
          (fun G => cappedValue (KSGlue.ksGamma K η : ℝ) prm.ν η
            (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G)) →
        F.A35Holds →
        cutoff ≤ n →
        (∀ G ∈ usefulEvent B ℓ k t s₀ K η prm.ν x,
          KSMain.eventProb (KSField.Pbar I (KSField.logJOf β σ Cσ D) ζ rip G)
              {ω | KSMain.absOverlap ω x < prm.aStar} ≤
            2 * Real.exp (2 * prm.ξ) * (11 * Real.exp (-KSUtility.utilityRate prm * n))) →
        1 - Real.exp (-c₁ * n) ≤
          KSMain.eventProb ((KSMain.sbmLaw d γ x).bind (F.a37Law cutoff prm.q0))
            {y | (prm.aStar : ℝ) ≤ KSMain.absOverlap y x} := by
  obtain ⟨c₁, hc₁, n₀, hn₀, h⟩ := hU
  refine ⟨c₁, hc₁, n₀, hn₀, ?_⟩
  intro n hn hev x hx Sk Tp _ _ _ _ I F cutoff m β σ Cσ ζ ϑ Wout D rip hP hW hCσ hA28 hD hrip
    hm hA24 hA35 hcut hterm2
  exact h n hn hev x hx I F cutoff _ hm hA24 hA35 hcut
    (KSField.hTVin_A50 I hC0 hC hPre D rip hP hW hCσ hA28 hD hrip) hterm2

end Exponential

end

end PurePrivacy1694.KSA37
