module

public import Solutions.SBMGatedComposition
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

set_option autoImplicit false

/-!
# Shim: the KS declarations used by the grid sampler

Copies, with their proofs, of exactly the declarations of `Solutions.KSMainStatement`,
`Solutions.KSPoweredPrivacy`, `Solutions.KSLocalization` and `Solutions.KSGlue` that the
grid-sampler files use. Fully qualified names are unchanged, so the importing files only
change their import lines.
-/

open MeasureTheory
open scoped BigOperators ENNReal

/-! ## From `Solutions.KSMainStatement` -/

namespace PurePrivacy1694.KSMain

/-- A labelling of the vertices by two communities. -/
abbrev Label (n : ℕ) := Fin n → Bool

/-- `true` is the sign `+1` and `false` is the sign `-1`. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- Probability of an event under a discrete law. -/
noncomputable def eventProb {Y : Type*} (P : PMF Y) (E : Set Y) : ℝ :=
  (P.toOuterMeasure E).toReal

/-- The random sign map (8.6): coordinate `k` of the sketch of `X` is
`m^{-1/2} ∑_{i,j} ξ_{k,i,j} X_{ij}`, with one sign per ordered pair `(i, j)`. -/
noncomputable def signSketch {n m : ℕ} (ξ : Fin m → Fin n → Fin n → Bool)
    (X : Matrix (Fin n) (Fin n) ℝ) (k : Fin m) : ℝ :=
  (Real.sqrt m)⁻¹ * ∑ i, ∑ j, sign (ξ k i j) * X i j

end PurePrivacy1694.KSMain

/-! ## From `Solutions.KSPoweredPrivacy` -/

namespace PurePrivacy1694.KS.Powered

noncomputable section

section Normalization

variable {Ω : Type*} [MeasurableSpace Ω]

def densityNormalizer (μ : Measure Ω) (f : Ω → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ x, f x ∂μ

/-- Normalize an actual density measure, with its necessary nonzero/finite mass hypotheses. -/
def normalizedDensity (μ : Measure Ω) (f : Ω → ℝ≥0∞)
    (h0 : densityNormalizer μ f ≠ 0) (htop : densityNormalizer μ f ≠ ∞) : ProbabilityMeasure Ω :=
  ⟨(densityNormalizer μ f)⁻¹ • μ.withDensity f, by
    constructor
    rw [Measure.smul_apply, withDensity_apply f MeasurableSet.univ, Measure.restrict_univ]
    exact ENNReal.inv_mul_cancel h0 htop⟩

theorem normalizedDensity_apply (μ : Measure Ω) (f : Ω → ℝ≥0∞)
    (h0 : densityNormalizer μ f ≠ 0) (htop : densityNormalizer μ f ≠ ∞)
    (A : Set Ω) (hA : MeasurableSet A) :
    (normalizedDensity μ f h0 htop : Measure Ω) A =
      (densityNormalizer μ f)⁻¹ * ∫⁻ x in A, f x ∂μ := by
  change ((densityNormalizer μ f)⁻¹ • μ.withDensity f) A = _
  rw [Measure.smul_apply, withDensity_apply f hA]
  rfl

/-- The latent Gibbs law itself, defined by normalization of its exponential density. -/
def gibbsLaw (μ : Measure Ω) (score : Ω → ℝ)
    (h0 : densityNormalizer μ (fun x => ENNReal.ofReal (Real.exp (score x))) ≠ 0)
    (htop : densityNormalizer μ (fun x => ENNReal.ofReal (Real.exp (score x))) ≠ ∞) :
    ProbabilityMeasure Ω :=
  normalizedDensity μ (fun x => ENNReal.ofReal (Real.exp (score x))) h0 htop

end Normalization

end

end PurePrivacy1694.KS.Powered

/-! ## From `Solutions.KSLocalization` -/

namespace PurePrivacy1694.KSLocal

open PurePrivacy1694.KS.Powered

noncomputable section

section GibbsTail

variable {m : ℕ}

/-- Change of variables under the midpoint homothety `z ↦ (z + c)/2`, Jacobian `2^{-m}`. -/
theorem lintegral_midpoint_map (c : EuclideanSpace ℝ (Fin m))
    (H : EuclideanSpace ℝ (Fin m) → ℝ≥0∞) :
    ∫⁻ z, H ((1 / 2 : ℝ) • (z + c)) = 2 ^ m * ∫⁻ y, H y := by
  have h1 : (fun z : EuclideanSpace ℝ (Fin m) => H ((1 / 2 : ℝ) • (z + c))) =
      fun z => (fun y => H (y + (1 / 2 : ℝ) • c)) ((1 / 2 : ℝ) • z) := by
    funext z
    rw [smul_add]
  rw [h1]
  let e : EuclideanSpace ℝ (Fin m) ≃ᵐ EuclideanSpace ℝ (Fin m) :=
    (Homeomorph.smulOfNeZero (1 / 2 : ℝ) (by norm_num)).toMeasurableEquiv
  have he : (⇑e : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) =
      fun x => (1 / 2 : ℝ) • x := rfl
  have h2 : (fun z => (fun y => H (y + (1 / 2 : ℝ) • c)) ((1 / 2 : ℝ) • z)) =
      fun z => (fun y => H (y + (1 / 2 : ℝ) • c)) (e z) := by
    rw [he]
  rw [h2, ← lintegral_map_equiv (μ := volume) (fun y => H (y + (1 / 2 : ℝ) • c)) e, he,
    Measure.map_addHaar_smul volume (by norm_num),
    lintegral_smul_measure, lintegral_add_right_eq_self H ((1 / 2 : ℝ) • c),
    finrank_euclideanSpace_fin]
  have h3 : |((1 / 2 : ℝ) ^ m)⁻¹| = 2 ^ m := by
    rw [abs_of_pos (by positivity), one_div, inv_pow, inv_inv]
  rw [h3, smul_eq_mul, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

/-- The core estimate behind Lemma 8.12: a midpoint contraction of the score gap toward one
point gives a Gibbs tail `2^m exp(-κt/2)` on every measurable set where the gap is at least `t`. -/
theorem gibbs_tail_of_midpoint (C T : Set (EuclideanSpace ℝ (Fin m)))
    (hC : MeasurableSet C) (hT : MeasurableSet T)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (κ M t : ℝ) (hκ : 0 ≤ κ)
    (zs : EuclideanSpace ℝ (Fin m))
    (hmid : ∀ z ∈ C, (1 / 2 : ℝ) • (z + zs) ∈ C ∧ (f z + M) / 2 ≤ f ((1 / 2 : ℝ) • (z + zs)))
    (hTf : ∀ z ∈ T ∩ C, f z ≤ M - t)
    (h0 : densityNormalizer (volume.restrict C)
      (fun z => ENNReal.ofReal (Real.exp (κ * f z))) ≠ 0)
    (htop : densityNormalizer (volume.restrict C)
      (fun z => ENNReal.ofReal (Real.exp (κ * f z))) ≠ ∞) :
    (gibbsLaw (volume.restrict C) (fun z => κ * f z) h0 htop : Measure _) T ≤
      ENNReal.ofReal (2 ^ m * Real.exp (-κ * t / 2)) := by
  set D : EuclideanSpace ℝ (Fin m) → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (κ * f z))
    with hD
  set Dh : EuclideanSpace ℝ (Fin m) → ℝ≥0∞ :=
    fun z => ENNReal.ofReal (Real.exp (κ * ((f z + M) / 2))) with hDh
  set Z := densityNormalizer (volume.restrict C) D with hZ
  -- the half-gap integral is at most `2^m Z`
  have hhalf : ∫⁻ z in C, Dh z ≤ 2 ^ m * Z := by
    calc
      ∫⁻ z in C, Dh z ≤ ∫⁻ z in C, C.indicator D ((1 / 2 : ℝ) • (z + zs)) := by
        apply setLIntegral_mono' hC
        intro z hz
        rw [Set.indicator_of_mem (hmid z hz).1]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left (hmid z hz).2 hκ
      _ ≤ ∫⁻ z, C.indicator D ((1 / 2 : ℝ) • (z + zs)) := setLIntegral_le_lintegral _ _
      _ = 2 ^ m * ∫⁻ y, C.indicator D y := lintegral_midpoint_map zs _
      _ = 2 ^ m * Z := by rw [lintegral_indicator hC]; rfl
  have hset : ∫⁻ z in T, D z ∂(volume.restrict C) ≤
      ENNReal.ofReal (Real.exp (-κ * t / 2)) * (2 ^ m * Z) := by
    rw [Measure.restrict_restrict' hC]
    calc
      ∫⁻ z in T ∩ C, D z ≤ ∫⁻ z in T ∩ C, ENNReal.ofReal (Real.exp (-κ * t / 2)) * Dh z := by
        apply setLIntegral_mono' (hT.inter hC)
        intro z hz
        rw [hD, hDh, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have := hTf z hz
        nlinarith
      _ = ENNReal.ofReal (Real.exp (-κ * t / 2)) * ∫⁻ z in T ∩ C, Dh z :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.exp (-κ * t / 2)) * ∫⁻ z in C, Dh z := by
        gcongr
        exact Set.inter_subset_right
      _ ≤ _ := by gcongr
  change (normalizedDensity (volume.restrict C) D h0 htop : Measure _) T ≤ _
  rw [normalizedDensity_apply _ _ h0 htop T hT]
  calc
    Z⁻¹ * ∫⁻ z in T, D z ∂(volume.restrict C) ≤
        Z⁻¹ * (ENNReal.ofReal (Real.exp (-κ * t / 2)) * (2 ^ m * Z)) := by gcongr
    _ = ENNReal.ofReal (Real.exp (-κ * t / 2)) * 2 ^ m := by
      rw [mul_comm, mul_assoc, mul_assoc, ENNReal.mul_inv_cancel h0 htop, mul_one]
    _ = _ := by
      rw [mul_comm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat]

/-- Positivity of the Gibbs normalizer on a compact set of positive volume. -/
theorem gibbs_normalizer_ne_zero (C : Set (EuclideanSpace ℝ (Fin m))) (hCc : IsCompact C)
    (hpos : volume C ≠ 0) (g : EuclideanSpace ℝ (Fin m) → ℝ) (hg : ContinuousOn g C) :
    densityNormalizer (volume.restrict C) (fun z => ENNReal.ofReal (Real.exp (g z))) ≠ 0 := by
  have hne : C.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simp [h] at hpos
  obtain ⟨z0, hz0, hmin⟩ := hCc.exists_isMinOn hne hg
  have hle : ∫⁻ z in C, ENNReal.ofReal (Real.exp (g z0)) ≤
      ∫⁻ z in C, ENNReal.ofReal (Real.exp (g z)) := by
    apply setLIntegral_mono' hCc.measurableSet
    intro z hz
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hmin hz))
  rw [setLIntegral_const] at hle
  have hp : 0 < ENNReal.ofReal (Real.exp (g z0)) * volume C :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hpos
  exact (lt_of_lt_of_le hp hle).ne'

/-- Finiteness of the Gibbs normalizer on a compact set. -/
theorem gibbs_normalizer_ne_top (C : Set (EuclideanSpace ℝ (Fin m))) (hCc : IsCompact C)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) (hg : ContinuousOn g C) :
    densityNormalizer (volume.restrict C) (fun z => ENNReal.ofReal (Real.exp (g z))) ≠ ∞ := by
  rcases C.eq_empty_or_nonempty with hC | hne
  · simp [densityNormalizer, hC]
  obtain ⟨z0, hz0, hmax⟩ := hCc.exists_isMaxOn hne hg
  have hle : ∫⁻ z in C, ENNReal.ofReal (Real.exp (g z)) ≤
      ∫⁻ z in C, ENNReal.ofReal (Real.exp (g z0)) := by
    apply setLIntegral_mono' hCc.measurableSet
    intro z hz
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hmax hz))
  rw [setLIntegral_const] at hle
  exact (lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (hCc.measure_lt_top))).ne

/-- The generic Gibbs tail of Lemma 8.12: for a concave continuous `f` on a compact convex
`C` of positive volume, the law `∝ exp(κ f)` on `C` gives mass at most `2^m exp(-κt/2)` to the
points of `C` whose value is below `max f - t`. -/
theorem gibbs_tail_of_concave (C : Set (EuclideanSpace ℝ (Fin m))) (hC : Convex ℝ C)
    (hCc : IsCompact C) (hpos : 0 < volume C) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hf : ConcaveOn ℝ C f) (hfc : ContinuousOn f C) (κ t : ℝ) (hκ : 0 ≤ κ)
    (S : Set (EuclideanSpace ℝ (Fin m)))
    (hS : ∀ z ∈ C, sSup (f '' C) - t ≤ f z → z ∈ S)
    (h0 : densityNormalizer (volume.restrict C)
      (fun z => ENNReal.ofReal (Real.exp (κ * f z))) ≠ 0)
    (htop : densityNormalizer (volume.restrict C)
      (fun z => ENNReal.ofReal (Real.exp (κ * f z))) ≠ ∞) :
    (gibbsLaw (volume.restrict C) (fun z => κ * f z) h0 htop : Measure _) (C \ S) ≤
      ENNReal.ofReal (2 ^ m * Real.exp (-κ * t / 2)) := by
  have hne : C.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simp [h] at hpos
  obtain ⟨zs, hzs, hmax⟩ := hCc.exists_isMaxOn hne hfc
  have hgreat : IsGreatest (f '' C) (f zs) := ⟨⟨zs, hzs, rfl⟩, by
    rintro _ ⟨z, hz, rfl⟩
    exact hmax hz⟩
  rw [hgreat.csSup_eq] at hS
  let T := C ∩ f ⁻¹' Set.Iic (f zs - t)
  have hTc : IsClosed T := hfc.preimage_isClosed_of_isClosed hCc.isClosed isClosed_Iic
  have hsub : C \ S ⊆ T := by
    rintro z ⟨hz, hzS⟩
    refine ⟨hz, ?_⟩
    by_contra hlt
    exact hzS (hS z hz (le_of_lt (not_le.mp hlt)))
  refine (measure_mono hsub).trans ?_
  apply gibbs_tail_of_midpoint C T hCc.measurableSet hTc.measurableSet f κ (f zs) t hκ zs
  · intro z hz
    refine ⟨?_, ?_⟩
    · have := hC hz hzs (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)
      simpa only [smul_add] using this
    · have := hf.2 hz hzs (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)
      simp only [smul_eq_mul] at this
      rw [smul_add]
      linarith
  · rintro z ⟨⟨_, hzT⟩, _⟩
    exact hzT

/-- Real-valued form of `gibbs_tail_of_concave`. -/
theorem gibbs_tail_of_concave_real (C : Set (EuclideanSpace ℝ (Fin m))) (hC : Convex ℝ C)
    (hCc : IsCompact C) (hpos : 0 < volume C) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hf : ConcaveOn ℝ C f) (hfc : ContinuousOn f C) (κ t : ℝ) (hκ : 0 ≤ κ)
    (S : Set (EuclideanSpace ℝ (Fin m)))
    (hS : ∀ z ∈ C, sSup (f '' C) - t ≤ f z → z ∈ S)
    (h0 : densityNormalizer (volume.restrict C)
      (fun z => ENNReal.ofReal (Real.exp (κ * f z))) ≠ 0)
    (htop : densityNormalizer (volume.restrict C)
      (fun z => ENNReal.ofReal (Real.exp (κ * f z))) ≠ ∞) :
    ((gibbsLaw (volume.restrict C) (fun z => κ * f z) h0 htop : Measure _) (C \ S)).toReal ≤
      2 ^ m * Real.exp (-κ * t / 2) :=
  ENNReal.toReal_le_of_le_ofReal (by positivity)
    (gibbs_tail_of_concave C hC hCc hpos f hf hfc κ t hκ S hS h0 htop)

end GibbsTail

end

end PurePrivacy1694.KSLocal

/-! ## From `Solutions.KSGlue` -/

namespace PurePrivacy1694.KSGlue

/-- On a finite type, the probability of an event is the sum of the atom masses in it. -/
theorem eventProb_eq_eventMass {Ω : Type*} [Fintype Ω] (P : PMF Ω) (E : Set Ω) :
    KSMain.eventProb P E = SBM.eventMass (SBM.Gated.atom P) E := by
  classical
  unfold KSMain.eventProb SBM.eventMass SBM.Gated.atom
  rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ E <;> simp [hv]
  · intro v _
    by_cases hv : v ∈ E <;> simp [hv, PMF.apply_ne_top]

end PurePrivacy1694.KSGlue
