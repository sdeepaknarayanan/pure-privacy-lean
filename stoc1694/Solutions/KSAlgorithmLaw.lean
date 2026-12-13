import Solutions.KSOuterPrivacy
import Solutions.KSGlue
import Solutions.KSPrivacyComparisons
import Solutions.KSReferenceSimulation
import Solutions.KSLazyCache
import Solutions.KSMixtureCoupling

set_option autoImplicit false

/-!
# Algorithm A.37 at the law level (work package WP-J, skeleton)

Source: STOC 2027 submission 1694, Appendix A.4.7–A.4.9: the repair within the numerical
certified class (A.50)–(A.52), the reference and extension (A.53)–(A.58) (printed pp.246–248),
Lemma A.35 and (A.59), the exact dyadic mixture (A.60)–(A.61), Lemma A.36 (printed pp.248–249),
and Algorithm A.37 (printed p.250).

## Contents

1. **Interfaces.** `A37Inputs n Sk Tp` collects, for one size `n`, the outputs of the paper's
   routines that the laws below use: the certified lower optima `lowerV, lowerW` of Lemma A.24,
   a finite sketch type `Sk` (the sign map (A.17), uniform law), a finite cache-tape type `Tp`
   (uniform law), the cache field `field G T g t` (the Lemma A.28 estimate `L_ω(g)` at grid key
   `g` with tape `t`, built on Lemmas A.26/A.27 for `G` and `T`), and the public walk, reference
   and privacy parameters. The interface carries no accuracy property. The specifications of
   Lemma A.24 (`A24Spec`) and Lemma A.28 (`A28Spec`) are separate propositions.
   `A37Finite I` collects the finite evaluators, precisions and dyadic coins of the finite
   simulation; their accuracy is the separate proposition `A37Finite.FiniteSpec`.
2. **The comparison law `P⁰_G` of (A.58)**, built by the paper's chain: the positive-component
   label law of the cached comparison walk averaged over cache tapes and sketches (`posLaw`), its
   label-level symmetrization `P_G` (`compLaw`), the inner repair `P'_G` (A.51) (`repairedLaw`),
   the rounded reference `V_n` (A.53) (`refLabelLaw`), the outer reference `U_{2,n}` (A.55)
   (`outerRefLaw`), the extension `P''_G` (A.57) (`extLaw`) and `P⁰_G = c_# P''_G` (`P0`).
   The reflection identity `canonicalLaw_symLabels` shows that canonicalization forgets the
   symmetrization, and `extLaw_eq_Pmix`, `P0_eq_Pmix` put `P''` in the nested mixture form of
   `KSMix.lemmaA35_family`.
3. **The finite law `P^fin_G`** (`A37Finite.Pfin`) with the same branch structure: exact zero
   test of the rational depth, dyadic branch coins from fair bits, the finite cached walk
   (`finiteStep` with the A.31 sources and the A.30 coins) and the finite reference sampler
   (`finiteRefLaw`), and one canonicalization; `Pfin_eq_PfinMix` puts it in the same nested
   form. `A37Finite.a37Law` is the output law of Algorithm A.37 on `KSMain.Label n`.
4. **Lemma A.35** as the proposition `A35Holds` (not proved here), and its reduction
   `A35Holds_of_leaves` to the leaf bounds of Lemmas A.33/A.34 and the coin errors.
5. **Privacy wiring.** `a37Law_private` and `a37Law_private_of_comparison`: pure `ε`-edge
   privacy of `a37Law` in the sense of `KSMain.PureDP`, by `KS.outer_algorithm_private`.

The symmetrization of `P_G` is done on labels (as in the paper's sentence "Let `P_G` be the
symmetrization of this label law"), not on points. Relating it to the point-level
`KSCached.symmetrize` used by Lemma A.29 needs `roundKernel Mr (-y) = (roundKernel Mr y).map flip`,
which is not proved here.

All laws are genuine `PMF`s or probability measures; no sampler is replaced by an assumption.
The algorithm as a function of a finite tape (layer [F]) and its bit cost (layer [C]) are not
treated here.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace PurePrivacy1694.KSA37

open PurePrivacy1694KSCertifiedDepth KS1694Extension

noncomputable section

/-! ## Label symmetrization and the reflection identity (8.35) -/

section Reflection

variable {n : ℕ}

/-- The symmetrization `(μ + (-)_# μ)/2` of a label law: the law of `S · X` for `X ∼ μ` and an
independent uniform global sign `S`. -/
def symLabels (μ : Measure (Fin n → Bool)) : Measure (Fin n → Bool) :=
  (2 : ℝ≥0∞)⁻¹ • (μ + μ.map (fun x i => !x i))

/-- The symmetrization of a probability law is a probability law. -/
instance symLabels_isProbability (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (symLabels μ) := by
  constructor
  rw [symLabels, Measure.smul_apply, Measure.add_apply,
    Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, Set.preimage_univ,
    measure_univ, smul_eq_mul, one_add_one_eq_two,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- **Reflection identity** ((8.35), used after (A.58)): canonicalization forgets the
symmetrization, `c_# (sym μ) = c_# μ`. Hence the canonical law can be generated from the
oriented positive component alone, canonicalizing once, with no global-sign coin. -/
theorem canonicalLaw_symLabels (μ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ] :
    KS.canonicalLaw n (symLabels μ) = KS.canonicalLaw n μ := by
  apply PMF.toMeasure_injective
  rw [KS.canonicalLaw_toMeasure, KS.canonicalLaw_toMeasure]
  exact KSMix.map_canonicalize_symmetrize n μ

/-- The symmetrization of a discrete label law, as a discrete law. -/
def symLabelPMF (p : PMF (Fin n → Bool)) : PMF (Fin n → Bool) :=
  (symLabels p.toMeasure).toPMF

/-- The discrete symmetrization has the measure `symLabels`. -/
theorem symLabelPMF_toMeasure (p : PMF (Fin n → Bool)) :
    (symLabelPMF p).toMeasure = symLabels p.toMeasure :=
  Measure.toPMF_toMeasure _

/-- **Reflection identity for discrete laws**: `c_# (sym p) = c_# p`. -/
theorem map_canonicalize_symLabelPMF (p : PMF (Fin n → Bool)) :
    (symLabelPMF p).map (KS.canonicalize n) = p.map (KS.canonicalize n) := by
  have h : (symLabelPMF p).map (KS.canonicalize n) = KS.canonicalLaw n (symLabels p.toMeasure) :=
    rfl
  rw [h, canonicalLaw_symLabels, KSMix.canonicalLaw_toMeasure_eq]

/-- `canonicalLaw` respects equality of probability measures (the instance is irrelevant). -/
theorem canonicalLaw_congr {μ ν : Measure (Fin n → Bool)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : μ = ν) : KS.canonicalLaw n μ = KS.canonicalLaw n ν := by
  subst h
  rfl

/-- The uniform label law `U_{1,n}` on `{±1}ⁿ`, as a measure. -/
def U1 (n : ℕ) : Measure (Fin n → Bool) := (PMF.uniformOfFintype (Fin n → Bool)).toMeasure

/-- Canonicalizing uniform signs gives uniform canonical labels: the `n − 1` fair bits of
`KS.uniformCanonical` have the law of `c_# U_{1,n}`. -/
theorem map_canonicalize_uniform (n : ℕ) :
    (PMF.uniformOfFintype (Fin n → Bool)).map (KS.canonicalize n) = KS.uniformCanonical n := by
  classical
  cases n with
  | zero =>
    ext y
    have hsub : ∀ a b : KS.CanonicalLabel 0, a = b := fun a b => funext fun i => i.elim0
    have h1 := PMF.tsum_coe ((PMF.uniformOfFintype (Fin 0 → Bool)).map (KS.canonicalize 0))
    have h2 := PMF.tsum_coe (KS.uniformCanonical 0)
    rw [tsum_eq_single y (fun b hb => absurd (hsub b y) hb)] at h1 h2
    rw [h1, h2]
  | succ n =>
    ext y
    -- the fibre of `y` is `{mk false, mk true}`
    let mk : Bool → Fin (n + 1) → Bool := fun b => Fin.cons b fun j => Bool.xor b (y j)
    have hfib : Fintype.card {x : Fin (n + 1) → Bool // y = KS.canonicalize (n + 1) x} = 2 := by
      have e : {x : Fin (n + 1) → Bool // y = KS.canonicalize (n + 1) x} ≃ Bool :=
        { toFun := fun x => x.1 0
          invFun := fun b => ⟨mk b, by
            funext j
            show y j = Bool.xor (mk b 0) (mk b j.succ)
            simp only [mk, Fin.cons_zero, Fin.cons_succ]
            cases b <;> cases y j <;> rfl⟩
          left_inv := fun x => by
            apply Subtype.ext
            funext i
            refine Fin.cases ?_ (fun j => ?_) i
            · simp [mk]
            · have hx := congrFun x.2 j
              simp only [mk, Fin.cons_succ]
              rw [hx]
              show Bool.xor (x.1 0) (Bool.xor (x.1 0) (x.1 j.succ)) = x.1 j.succ
              cases x.1 0 <;> cases x.1 j.succ <;> rfl
          right_inv := fun b => by simp [mk] }
      rw [Fintype.card_congr e, Fintype.card_bool]
    rw [PMF.map_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype, hfib,
      KS.uniformCanonical, SBM1694FiniteWalk.blockLaw, PMF.uniformOfFintype_apply]
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel]
    rw [pow_succ, Nat.cast_mul, ENNReal.mul_inv (Or.inr (by simp)) (Or.inr (by simp))]
    push_cast
    rw [mul_comm, mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

end Reflection

/-! ## Discrete laws as measures -/

section PMFMeasure

/-- A coin-indexed discrete law, as a measure: `(p ≫= f) = p(true) f(true) + p(false) f(false)`. -/
theorem toMeasure_bind_bool {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF Bool) (f : Bool → PMF α) :
    (p.bind f).toMeasure = p true • (f true).toMeasure + p false • (f false).toMeasure := by
  ext s _
  rw [PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toOuterMeasure_bind_apply, tsum_fintype,
    Fintype.sum_bool, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul,
    smul_eq_mul, PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toMeasure_apply_eq_toOuterMeasure]

/-- The real-weight mixture of Lemma 8.20 (`KS.FiniteRepair.mixtureLaw`), as a measure. -/
theorem toMeasure_mixtureLaw {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1) (P U : PMF Ω) :
    (KS.FiniteRepair.mixtureLaw w hw hw1 P U).toMeasure =
      ENNReal.ofReal (1 - w) • P.toMeasure + ENNReal.ofReal w • U.toMeasure := by
  classical
  ext s _
  rw [PMF.toMeasure_apply_fintype, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    PMF.toMeasure_apply_fintype, PMF.toMeasure_apply_fintype, smul_eq_mul, smul_eq_mul,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ s
  · simp only [Set.indicator_of_mem hx]
    have hP := SBM1694FiniteWalk.mass_nonneg P x
    have hU := SBM1694FiniteWalk.mass_nonneg U x
    rw [show (KS.FiniteRepair.mixtureLaw w hw hw1 P U) x =
        ENNReal.ofReal ((1 - w) * SBM1694FiniteWalk.mass P x + w * SBM1694FiniteWalk.mass U x)
        from rfl,
      ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hw1) hP) (mul_nonneg hw hU),
      ENNReal.ofReal_mul (sub_nonneg.mpr hw1), ENNReal.ofReal_mul hw,
      SBM1694FiniteWalk.mass, SBM1694FiniteWalk.mass, ENNReal.ofReal_toReal (P.apply_ne_top x),
      ENNReal.ofReal_toReal (U.apply_ne_top x)]
  · simp [Set.indicator_of_notMem hx]

end PMFMeasure

/-! ## Dyadic coins -/

/-- The probability `min{num, 2^b}/2^b` of the dyadic coin `dyadicCoin b num`. -/
def dyadicProb (b num : ℕ) : ℝ := ((min num (2 ^ b) : ℕ) : ℝ) / (2 : ℝ) ^ b

/-- A dyadic coin from `b` fair bits: `true` exactly when a uniform integer in `[0, 2^b)` is
below `num` (the coins of Lemma A.30 and of the branch decisions in Lemma A.35). -/
def dyadicCoin (b num : ℕ) : PMF Bool :=
  (PMF.uniformOfFintype (Fin (2 ^ b))).map fun r => decide (r.val < num)

/-- The dyadic coin probability lies in `[0, 1]`. -/
theorem dyadicProb_mem (b num : ℕ) : dyadicProb b num ∈ Set.Icc (0 : ℝ) 1 := by
  unfold dyadicProb
  have hpos : (0 : ℝ) < 2 ^ b := by positivity
  refine ⟨by positivity, (div_le_one hpos).mpr ?_⟩
  exact_mod_cast (show min num (2 ^ b) ≤ 2 ^ b from min_le_right _ _)

/-- The dyadic coin shows `true` with probability exactly `dyadicProb b num`. -/
theorem dyadicCoin_true (b num : ℕ) :
    dyadicCoin b num true = ENNReal.ofReal (dyadicProb b num) := by
  classical
  rw [dyadicCoin, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, eq_comm (a := true),
    decide_eq_true_eq]
  rw [Fin.sum_univ_eq_sum_range (fun r => if r < num then ((2 ^ b : ℕ) : ℝ≥0∞)⁻¹ else 0)]
  rw [← Finset.sum_filter]
  have hf : (Finset.range (2 ^ b)).filter (fun r => r < num) = Finset.range (min num (2 ^ b)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
    tauto
  rw [hf, Finset.sum_const, Finset.card_range, nsmul_eq_mul, dyadicProb,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, div_eq_mul_inv]
  congr 2
  rw [ENNReal.ofReal_pow (by norm_num)]
  push_cast
  simp

/-- The dyadic coin shows `false` with probability exactly `1 − dyadicProb b num`. -/
theorem dyadicCoin_false (b num : ℕ) :
    dyadicCoin b num false = ENNReal.ofReal (1 - dyadicProb b num) := by
  have h := PMF.tsum_coe (dyadicCoin b num)
  rw [tsum_fintype, Fintype.sum_bool, dyadicCoin_true] at h
  have hm := dyadicProb_mem b num
  rw [ENNReal.ofReal_sub _ hm.1, ENNReal.ofReal_one]
  exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top (by rw [add_comm]; exact h)

/-! ## Private measurability helpers -/

section Helpers

variable {n : ℕ}

private lemma bind_isProbability {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : Kernel X Y) [IsMarkovKernel κ] :
    IsProbabilityMeasure (μ.bind κ) := by
  constructor
  rw [Measure.bind_apply MeasurableSet.univ κ.measurable.aemeasurable]
  simp [measure_univ]

/-- The nested mixture of (A.51), (A.55), (A.57) of probability laws is a probability law. -/
private lemma isProbability_nested {α : Type*} [MeasurableSpace α] (U₁ V P : Measure α)
    [IsProbabilityMeasure U₁] [IsProbabilityMeasure V] [IsProbabilityMeasure P] {v lam ρ : ℝ}
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure
      (ENNReal.ofReal (1 - v) • (ENNReal.ofReal ρ • V + ENNReal.ofReal (1 - ρ) • U₁) +
        ENNReal.ofReal v • (ENNReal.ofReal (1 - lam) • P + ENNReal.ofReal lam • U₁)) := by
  constructor
  simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hρ.1 (sub_nonneg.mpr hρ.2), show ρ + (1 - ρ) = 1 by ring,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hlam.2) hlam.1, show 1 - lam + lam = 1 by ring,
    ENNReal.ofReal_one, mul_one, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hv.2) hv.1,
    show 1 - v + v = 1 by ring, ENNReal.ofReal_one]

private lemma measurable_roundU (q : ℕ) : Measurable (KSFinite.roundU q) := by
  have : KSFinite.roundU q = (fun m : ℕ => (⟨min (m - 1) (KSFinite.gridSize q - 1),
      by have : 0 < KSFinite.gridSize q := by positivity
         omega⟩ : Fin (KSFinite.gridSize q))) ∘
      (fun u : ℝ => ⌈(KSFinite.gridSize q : ℝ) * u⌉₊) := rfl
  rw [this]
  exact measurable_from_nat.comp (Measurable.nat_ceil (measurable_const_mul _))

private lemma measurable_roundV (q : ℕ) : Measurable (KSFinite.roundV q) := by
  have : KSFinite.roundV q = (fun m : ℕ => (⟨min m (KSFinite.gridSize q - 1),
      by have : 0 < KSFinite.gridSize q := by positivity
         omega⟩ : Fin (KSFinite.gridSize q))) ∘
      (fun v : ℝ => ⌊(KSFinite.gridSize q : ℝ) * v⌋₊) := rfl
  rw [this]
  exact measurable_from_nat.comp (Measurable.nat_floor (measurable_const_mul _))

private lemma measurable_ballTapeOf (q d : ℕ) : Measurable (KSFinite.ballTapeOf q d) := by
  have ht : Measurable (KSFinite.tapeOf q d) :=
    measurable_pi_lambda _ (fun j =>
      ((measurable_roundU q).comp (measurable_fst.comp (measurable_pi_apply j))).prodMk
        ((measurable_roundV q).comp (measurable_snd.comp (measurable_pi_apply j))))
  exact ht.prodMap (measurable_roundU q)

/-- The finite uniform-ball source of Lemma A.31 is measurable (it reads a countable tape). -/
private lemma measurable_finiteBallSource (r : ℝ) (q : ℕ)
    (approx : (Fin (KSFinite.numPairs n) → Fin (KSFinite.gridSize q) ×
      Fin (KSFinite.gridSize q)) → Cited.E n)
    (ahat : Fin (KSFinite.gridSize q) → ℝ) (Dn : Cited.E n → ℝ) :
    Measurable (KSWalkSim.finiteBallSource r q approx ahat Dn) := by
  have : KSWalkSim.finiteBallSource r q approx ahat Dn =
      (fun t => KSFinite.finiteBall n r (approx t.1) (ahat t.2) (Dn (approx t.1))) ∘
        KSFinite.ballTapeOf q n := rfl
  rw [this]
  exact (measurable_of_countable _).comp (measurable_ballTapeOf q n)

/-- The finite reference sampler of Lemma A.34 is a probability law. -/
instance finiteRefLaw_isProbability (q : ℕ)
    (approx : (Fin (KSFinite.numPairs n) → Fin (KSFinite.gridSize q) ×
      Fin (KSFinite.gridSize q)) → Cited.E n) (shat R : ℝ) (K : ℕ) :
    IsProbabilityMeasure (KSRefSim.finiteRefLaw q approx shat R K) := by
  rw [KSRefSim.finiteRefLaw_eq_tape]
  exact Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable

end Helpers

/-! ## 1. Interfaces -/

/-- The law of the sketch `T` of (A.17): uniform on the finite sketch type (all `m n²` signs are
independent fair bits). -/
def sketchLaw (Sk : Type) [Fintype Sk] [Nonempty Sk] : PMF Sk := PMF.uniformOfFintype Sk

/-- **The inputs of Algorithm A.37 at one size `n`.** Graph-dependent outputs of the paper's
routines, kept abstract where the routines are oracles, together with the public parameters.
`Sk` is the finite sketch type (the sign map (A.17)) and `Tp` the finite type of one cache tape.
No accuracy property is part of this structure; see `A24Spec` and `A28Spec`. -/
structure A37Inputs (n : ℕ) (Sk Tp : Type) where
  /-- (A.16): the score sensitivity `Δ = ΓL`. -/
  Δ : ℚ
  /-- (A.16): the score threshold `h = ην/16` (not the mesh `h_y`). -/
  h : ℚ
  /-- `Δ > 0`. -/
  Δ_pos : 0 < Δ
  /-- Lemma A.24: the certified rational lower optimum `ℓ_V(G)`. -/
  lowerV : KSMain.Graph n → ℚ
  /-- Lemma A.24: the certified rational lower optimum `ℓ_W(G)`. -/
  lowerW : KSMain.Graph n → ℚ
  /-- (A.39)–(A.40): the estimate `L_ω(g)` returned at grid key `g` (the grid point `h_y g`) with
  cache tape `t`, for graph `G` and sketch `T`: the Lemma A.28 oracle composed with Lemmas
  A.26/A.27. It is total: failed sketches and inaccurate runs return the bounded defaults. -/
  field : KSMain.Graph n → Sk → (Fin n → ℤ) → Tp → ℝ
  /-- Grid keys `g` with `|g_i| ≤ Kgrid` carry independent tapes (A.4.5: `Kgrid = ⌈(R+1)/h_y⌉`,
  so that the cube contains the `N_grid` points of `B(0, R+1)`). -/
  Kgrid : ℕ
  /-- (A.19): the flattening power `α`; the walk weight is `w_ω(y) = exp(α L_ω(κ y))` (A.40). -/
  α : ℝ
  /-- (A.20): the output radius `R` (support `ℬ_R` of the walk). -/
  R : ℝ
  /-- A.4.5: the proposal radius `ℓ = min{1/(2(1+L_y)), R/(10n)}`. -/
  ℓ : ℝ
  /-- (A.39): the mesh `h_y` of the cache key `κ`. -/
  hy : ℝ
  /-- (A.21): the rounding scale `M` of the label kernel (A.46). -/
  Mr : ℝ
  /-- (A.41): the walk length `N`. -/
  N : ℕ
  /-- `R > 0`. -/
  R_pos : 0 < R
  /-- `ℓ > 0`. -/
  ℓ_pos : 0 < ℓ
  /-- (A.53): the reference variance `v = σ²/(αn)`. -/
  v : ℝ
  /-- (A.53): the number `K_ref = 12n` of reference proposals. -/
  Kref : ℕ
  /-- (A.19): the comparison budget `ε_a`. -/
  εa : ℝ
  /-- (A.19): the repaired budget `ε_p`. -/
  εp : ℝ
  /-- (A.19): the extension rate `s`. -/
  s : ℝ
  /-- (A.19): the sampler tolerance `ξ`. -/
  ξ : ℝ
  /-- (A.20): the envelope rate `b_σ`. -/
  bσ : ℝ
  /-- `ε_p > 0`. -/
  εp_pos : 0 < εp
  /-- `s ≥ 0`. -/
  s_nonneg : 0 ≤ s
  /-- `ξ ≥ 0`. -/
  ξ_nonneg : 0 ≤ ξ
  /-- `b_σ ≥ 0`. -/
  bσ_nonneg : 0 ≤ bσ

namespace A37Inputs

variable {n : ℕ} {Sk Tp : Type}

section Specs

variable (I : A37Inputs n Sk Tp)

/-- **Specification of Lemma A.24** for the exact optima `V, W` of (A.23): the returned rationals
are certified lower values with tolerance `τ^cert_n = min{Δ/n, h/4}` (A.26). -/
def A24Spec (V W : KSMain.Graph n → ℝ) : Prop :=
  ∀ G, CertifiedLower (V G) (I.lowerV G) (certificateTolerance n I.Δ I.h) ∧
    CertifiedLower (W G) (I.lowerW G) (certificateTolerance n I.Δ I.h)

/-- The grid point `h_y g` of a cache key `g`. -/
def gridPoint (g : Fin n → ℤ) : Cited.E n := WithLp.toLp 2 fun i => I.hy * g i

/-- **Specification of Lemma A.28** for the cache field, relative to the exact log-integral
`logJ G T = log J⁺_{G,T}` of (A.36) and the RIP event `rip` of the sketch: every estimate is
bounded by `Wout` on every graph, sketch and tape; and for certified graphs, RIP sketches and grid
points of `B(0, R+1)`, the estimate is within `ζ` of `logJ` except with probability `ϑ` over its
tape (in the paper `ζ = ξ/32`, `ϑ = ϑ_n = 2^{-20n}/(4N_grid)`). It enters privacy only through
Lemma A.29, i.e. through (A.50) and (A.54). -/
def A28Spec [Fintype Tp] [Nonempty Tp] (logJ : KSMain.Graph n → Sk → Cited.E n → ℝ)
    (rip : Sk → Prop) (ζ ϑ Wout : ℝ) : Prop :=
  (∀ G T g t, |I.field G T g t| ≤ Wout) ∧
    ∀ G, computedCertified n I.Δ I.h I.lowerV I.lowerW G → ∀ T, rip T →
      ∀ g : Fin n → ℤ, ‖I.gridPoint g‖ ≤ I.R + 1 →
        1 - ϑ ≤ KSMain.eventProb (PMF.uniformOfFintype Tp)
          {t | |I.field G T g t - logJ G T (I.gridPoint g)| ≤ ζ}

end Specs

/-! ## 2. The comparison law `P⁰_G` of (A.58) -/

section Deterministic

variable (I : A37Inputs n Sk Tp)

/-- The numerical certified class `C̃ = {G : d̃(G) > 0}` of (A.27). -/
abbrev certified (G : KSMain.Graph n) : Prop :=
  computedCertified n I.Δ I.h I.lowerV I.lowerW G

/-- The rational numerical depth `d̃(G)` of (A.27). -/
def depthQ (G : KSMain.Graph n) : ℚ := numericalDepth n I.Δ I.h (I.lowerV G) (I.lowerW G)

/-- The cube of grid keys `|g_i| ≤ Kgrid` that carry independent cache tapes. -/
def keyBox : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(I.Kgrid : ℤ)) I.Kgrid

/-- The cached field at drawn tapes `f`, scaled by the flattening power: `a(g) = α L_ω(g)`, so
that `KSWalkSim.fieldWeight a h_y R` is the weight `w_ω = exp(α L_ω ∘ κ)` of (A.40) on `ℬ_R`. -/
def cachedField (G : KSMain.Graph n) (T : Sk) (f : (Fin n → ℤ) → Tp) : (Fin n → ℤ) → ℝ :=
  fun g => I.α * I.field G T g (f g)

/-- The lazy Metropolis ball-walk kernel of Lemma A.29 for the cached field `a`. -/
def walkKernel (a : (Fin n → ℤ) → ℝ) : Kernel (Cited.E n) (Cited.E n) :=
  Classical.choose (KSWalkSim.exists_fieldKernel I.ℓ_pos a I.hy I.R)

/-- The cached walk kernel is a Markov kernel. -/
instance walkKernel_isMarkov (a : (Fin n → ℤ) → ℝ) : IsMarkovKernel (I.walkKernel a) :=
  (Classical.choose_spec (KSWalkSim.exists_fieldKernel I.ℓ_pos a I.hy I.R)).1

/-- The walk kernel is the lazy Metropolis step of the cached weight. -/
theorem walkKernel_apply (a : (Fin n → ℤ) → ℝ) (x : Cited.E n) :
    I.walkKernel a x = BallWalk.stepMeasure (KSWalkSim.fieldWeight a I.hy I.R) I.R I.ℓ x :=
  (Classical.choose_spec (KSWalkSim.exists_fieldKernel I.ℓ_pos a I.hy I.R)).2 x

/-- Every kernel with the steps of the cached walk is `walkKernel` (the choice is canonical). -/
theorem eq_walkKernel (a : (Fin n → ℤ) → ℝ) (P : Kernel (Cited.E n) (Cited.E n))
    (hP : ∀ x, P x = BallWalk.stepMeasure (KSWalkSim.fieldWeight a I.hy I.R) I.R I.ℓ x) :
    P = I.walkKernel a :=
  Kernel.ext fun x => (hP x).trans (I.walkKernel_apply a x).symm

/-- The rounded output law of the ideal comparison walk for the cached field `a` (Lemma A.29,
oriented positive component): uniform start on `ℬ_R`, `N` lazy Metropolis steps with exact
continuous proposals and exact coins, then the label kernel (A.46) with scale `M`. -/
def walkLabelMeasure (a : (Fin n → ℤ) → ℝ) : Measure (Fin n → Bool) :=
  (Cited.stepLaw (I.walkKernel a) (KSCached.ballLaw I.R) I.N).bind (KSWalkSim.roundKernel I.Mr)

/-- The rounded walk output is a probability law. -/
instance walkLabelMeasure_isProbability (a : (Fin n → ℤ) → ℝ) :
    IsProbabilityMeasure (I.walkLabelMeasure a) := by
  have : IsProbabilityMeasure (KSCached.ballLaw (d := n) I.R) :=
    KSCached.ballLaw_isProbability I.R_pos
  have : IsProbabilityMeasure (Cited.stepLaw (I.walkKernel a) (KSCached.ballLaw I.R) I.N) := by
    rw [KSWalkSim.stepLaw_eq_iterLaw]
    infer_instance
  exact bind_isProbability _ _

/-- The walk label law as a discrete law. -/
def walkLabelLaw (a : (Fin n → ℤ) → ℝ) : PMF (Fin n → Bool) := (I.walkLabelMeasure a).toPMF

/-- The inner tolerance `τ^in_n = e^{-10n}` of (A.50). -/
def tauIn (n : ℕ) : ℝ := Real.exp (-10 * n)

/-- **`λ_n` of (A.51)**: the weight of Lemma 8.20 on the label space; `N = |{±1}ⁿ| = 2ⁿ`
(`lamIn_eq_paper`). -/
def lamIn : ℝ :=
  KS.FiniteRepair.repairWeight (Fintype.card (Fin n → Bool)) I.εa I.εp (tauIn n)

/-- `λ_n` with the paper's `2ⁿ`. -/
theorem lamIn_eq_paper :
    I.lamIn = KS.FiniteRepair.repairWeight (2 ^ n) I.εa I.εp (tauIn n) := by
  simp [lamIn]

/-- `λ_n ∈ [0, 1]`. -/
theorem lamIn_mem : 0 ≤ I.lamIn ∧ I.lamIn ≤ 1 :=
  KS.FiniteRepair.repairWeight_mem _ _ _ _ I.εp_pos (Real.exp_pos _).le

/-- The rounded reference measure of (A.53): at most `K_ref` Gaussian proposals `N(0, vI)`, the
first in `ℬ_R` (else `0`), then the same label kernel. -/
def refLabelMeasure : Measure (Fin n → Bool) :=
  (KSRefSim.refLaw n I.v I.R I.Kref).bind (KSWalkSim.roundKernel I.Mr)

/-- The rounded reference output is a probability law. -/
instance refLabelMeasure_isProbability : IsProbabilityMeasure I.refLabelMeasure := by
  have : IsProbabilityMeasure (KSRefSim.refLaw n I.v I.R I.Kref) :=
    KSRefSim.firstLaw_isProbability _ _ _
  exact bind_isProbability _ _

/-- **`V_n`** of (A.53), as a discrete law. -/
def refLabelLaw : PMF (Fin n → Bool) := I.refLabelMeasure.toPMF

/-- `K_n = 4e^{b_σ n + 2ξ}` of (A.54). -/
def Kn : ℝ := 4 * Real.exp (I.bσ * n + 2 * I.ξ)

/-- **`R_{2,n}`** of (A.55). -/
def R2 : ℝ := KSCompare.outerR (2 ^ n) I.lamIn (tauIn n) I.Kn

/-- **`U_{2,n}`** of (A.55). -/
def outerRefLaw : PMF (Fin n → Bool) :=
  KSCompare.outerReference I.refLabelLaw (2 ^ n) I.lamIn (tauIn n) I.Kn

/-- (A.56): `R_{2,n} ≥ 1`. -/
theorem one_le_R2 : 1 ≤ I.R2 := by
  have hK : 1 ≤ I.Kn := by
    have := Real.one_le_exp (show 0 ≤ I.bσ * n + 2 * I.ξ by
      have := I.bσ_nonneg; have := I.ξ_nonneg; positivity)
    unfold Kn; linarith
  exact (KSCompare.outerR_bounds hK (Real.exp_pos _).le (by positivity) I.lamIn_mem.1
    I.lamIn_mem.2).1

/-- The weight `ρ = A_{2,n}/R_{2,n}` of `V_n` in `U_{2,n}` (A.55). -/
def rhoComp : ℝ :=
  1 - KSCompare.clipWeight (KSCompare.outerB (2 ^ n) I.lamIn (tauIn n) / I.R2)

/-- `ρ ∈ [0, 1]`. -/
theorem rhoComp_mem : I.rhoComp ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 := KSCompare.clipWeight_nonneg (KSCompare.outerB (2 ^ n) I.lamIn (tauIn n) / I.R2)
  have h1 := KSCompare.clipWeight_le_one (KSCompare.outerB (2 ^ n) I.lamIn (tauIn n) / I.R2)
  exact ⟨by unfold rhoComp; linarith, by unfold rhoComp; linarith⟩

/-- The extension weight `v_n(d̃(G))` of (A.57), and `0` when the exact zero test fails. -/
def vComp (G : KSMain.Graph n) : ℝ :=
  if certifiedTest n I.Δ I.h (I.lowerV G) (I.lowerW G) then
    PurePrivacy1694.weight I.R2 I.s (I.depthQ G)
  else 0

/-- `v_n(d̃(G)) ∈ [0, 1]`. -/
theorem vComp_mem (G : KSMain.Graph n) : I.vComp G ∈ Set.Icc (0 : ℝ) 1 := by
  unfold vComp
  split_ifs
  · have ht : (0 : ℝ) ≤ (I.depthQ G : ℝ) := by
      exact_mod_cast numericalDepth_nonnegative n I.Δ I.h _ _ I.Δ_pos
    exact ⟨PurePrivacy1694.weight_nonneg _ _ _ I.one_le_R2 I.s_nonneg ht,
      PurePrivacy1694.weight_le_one _ _ _ I.one_le_R2⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- `U_{2,n} = ρ V_n + (1−ρ) U₁` as a measure. -/
theorem outerRefLaw_toMeasure :
    I.outerRefLaw.toMeasure =
      ENNReal.ofReal I.rhoComp • I.refLabelMeasure + ENNReal.ofReal (1 - I.rhoComp) • U1 n := by
  rw [outerRefLaw, KSCompare.outerReference, toMeasure_mixtureLaw, refLabelLaw,
    Measure.toPMF_toMeasure, rhoComp, sub_sub_cancel]
  rfl

end Deterministic

section Comparison

variable [Fintype Sk] [Nonempty Sk] [Fintype Tp] [Nonempty Tp] (I : A37Inputs n Sk Tp)

/-- The law of the conceptually preassigned cache tapes (A.4.5): independent uniform tapes on
the key cube, a fixed default elsewhere. This is `LazyCache.tapeLawOn`, so the lazy evaluation
of Algorithm A.37 has this law by `LazyCache.eagerLawOn_eq_lazyLaw`. -/
def cacheLaw : PMF ((Fin n → ℤ) → Tp) :=
  LazyCache.tapeLawOn (PMF.uniformOfFintype Tp) I.keyBox fun _ => Classical.arbitrary Tp

/-- **The oriented positive-component label law** of the comparison algorithm for `G`: draw the
sketch `T`, the cache tapes, run the comparison walk of Lemma A.29 and round (A.50 paragraph). -/
def posLaw (G : KSMain.Graph n) : PMF (Fin n → Bool) :=
  (sketchLaw Sk).bind fun T => I.cacheLaw.bind fun f => I.walkLabelLaw (I.cachedField G T f)

/-- **`P_G`** (A.50 paragraph): the symmetrization of the comparison label law. -/
def compLaw (G : KSMain.Graph n) : PMF (Fin n → Bool) := symLabelPMF (I.posLaw G)

/-- **`P'_G = (1 − λ_n) P_G + λ_n U_{1,n}`** of (A.51). -/
def repairedLaw (G : KSMain.Graph n) : PMF (Fin n → Bool) :=
  KS.FiniteRepair.uniformRepairLaw I.lamIn I.lamIn_mem.1 I.lamIn_mem.2 (I.compLaw G)

/-- The certified family `G ↦ P'_G` on `C̃`, as probability measures. -/
def certFamily (d : {G : KSMain.Graph n // I.certified G}) :
    ProbabilityMeasure (Fin n → Bool) :=
  KSGlue.toProbabilityMeasure (I.repairedLaw d.val)

/-- **`P''_G`** of (A.57): the extension of Lemma 5.1 with certified class `C̃`, certified laws
`P'`, reference `U_{2,n}`, constant `R_{2,n}`, rational depth `d̃` and rate `s`. -/
def extLaw (G : KSMain.Graph n) : ProbabilityMeasure (Fin n → Bool) :=
  numericalExtension n I.Δ I.h I.lowerV I.lowerW (KSGlue.toProbabilityMeasure I.outerRefLaw)
    I.certFamily I.R2 I.s I.Δ_pos I.one_le_R2 I.s_nonneg G

/-- **`P⁰_G = c_# P''_G`** of (A.58), the canonical comparison law (`KS.canonicalExtension`). -/
def P0 (G : KSMain.Graph n) : PMF (KS.CanonicalLabel n) :=
  KS.canonicalExtension n I.Δ I.h I.lowerV I.lowerW (KSGlue.toProbabilityMeasure I.outerRefLaw)
    I.certFamily I.R2 I.s I.Δ_pos I.one_le_R2 I.s_nonneg G

/-- `P⁰_G` is the canonicalization of `P''_G`. -/
theorem P0_eq (G : KSMain.Graph n) :
    I.P0 G = KS.canonicalLaw n (I.extLaw G : Measure (Fin n → Bool)) := rfl

/-- The certified component canonicalizes as the oriented positive component (reflection
identity): `c_# P_G = c_# P⁺_G`. -/
theorem compLaw_map_canonicalize (G : KSMain.Graph n) :
    (I.compLaw G).map (KS.canonicalize n) = (I.posLaw G).map (KS.canonicalize n) :=
  map_canonicalize_symLabelPMF _

/-- The same identity for the associated measures, the form used by `KSMix.lemmaA35_family`. -/
theorem compLaw_toMeasure_map (G : KSMain.Graph n) :
    (I.compLaw G).toMeasure.map (KS.canonicalize n) =
      (I.posLaw G).toMeasure.map (KS.canonicalize n) := by
  rw [compLaw, symLabelPMF_toMeasure]
  exact KSMix.map_canonicalize_symmetrize n _

/-- `P'_G = (1 − λ_n) P_G + λ_n U₁` as a measure. -/
theorem repairedLaw_toMeasure (G : KSMain.Graph n) :
    (I.repairedLaw G).toMeasure =
      ENNReal.ofReal (1 - I.lamIn) • (I.compLaw G).toMeasure + ENNReal.ofReal I.lamIn • U1 n := by
  rw [repairedLaw, KS.FiniteRepair.uniformRepairLaw, toMeasure_mixtureLaw]
  rfl

/-- **`P''_G` in nested mixture form**: `(1−v)(ρ V_n + (1−ρ) U₁) + v((1−λ_n) P_G + λ_n U₁)`. -/
def Pmix (G : KSMain.Graph n) : Measure (Fin n → Bool) :=
  ENNReal.ofReal (1 - I.vComp G) •
      (ENNReal.ofReal I.rhoComp • I.refLabelMeasure + ENNReal.ofReal (1 - I.rhoComp) • U1 n) +
    ENNReal.ofReal (I.vComp G) •
      (ENNReal.ofReal (1 - I.lamIn) • (I.compLaw G).toMeasure + ENNReal.ofReal I.lamIn • U1 n)

/-- The nested comparison mixture is a probability law. -/
instance Pmix_isProbability (G : KSMain.Graph n) : IsProbabilityMeasure (I.Pmix G) := by
  have : IsProbabilityMeasure (U1 n) := by unfold U1; infer_instance
  exact isProbability_nested _ _ _ (I.vComp_mem G) I.lamIn_mem (I.rhoComp_mem)

/-- **(A.57) in nested mixture form**: `P''_G = Pmix G` on every graph. -/
theorem extLaw_eq_Pmix (G : KSMain.Graph n) :
    (I.extLaw G : Measure (Fin n → Bool)) = I.Pmix G := by
  by_cases hc : I.certified G
  · have ht : certifiedTest n I.Δ I.h (I.lowerV G) (I.lowerW G) = true :=
      (certifiedTest_iff _ _ _ _ _).mpr hc
    have h1 : (I.extLaw G : Measure (Fin n → Bool)) =
        ENNReal.ofReal (1 - PurePrivacy1694.weight I.R2 I.s
            (computedDepth n I.Δ I.h I.lowerV I.lowerW G)) • I.outerRefLaw.toMeasure +
          ENNReal.ofReal (PurePrivacy1694.weight I.R2 I.s
            (computedDepth n I.Δ I.h I.lowerV I.lowerW G)) • (I.repairedLaw G).toMeasure :=
      KSMix.extension_coe_of_cert _ _ _ _ _ _ I.one_le_R2 I.s_nonneg
        (computedDepth_nonnegative n I.Δ I.h I.lowerV I.lowerW I.Δ_pos) hc
    rw [h1, I.outerRefLaw_toMeasure, Pmix, vComp, if_pos ht, repairedLaw,
      KS.FiniteRepair.uniformRepairLaw, toMeasure_mixtureLaw]
    rfl
  · have ht : certifiedTest n I.Δ I.h (I.lowerV G) (I.lowerW G) = false := by
      rcases h : certifiedTest n I.Δ I.h (I.lowerV G) (I.lowerW G)
      · rfl
      · exact absurd ((certifiedTest_iff _ _ _ _ _).mp h) hc
    have h1 : (I.extLaw G : Measure (Fin n → Bool)) = I.outerRefLaw.toMeasure :=
      KSMix.extension_coe_of_not_cert _ _ _ _ _ _ I.one_le_R2 I.s_nonneg
        (computedDepth_nonnegative n I.Δ I.h I.lowerV I.lowerW I.Δ_pos) hc
    rw [h1, I.outerRefLaw_toMeasure, Pmix, vComp, if_neg (by simp [ht]), KSMix.mix_weight_zero]

/-- **`P⁰_G` in the form of `KSMix.lemmaA35_family`**: the canonicalization of `Pmix G`. -/
theorem P0_eq_Pmix (G : KSMain.Graph n) : I.P0 G = KS.canonicalLaw n (I.Pmix G) :=
  canonicalLaw_congr (I.extLaw_eq_Pmix G)

end Comparison

end A37Inputs

/-! ## 3. The finite law `P^fin_G` and Algorithm A.37 -/

/-- **The finite evaluators and precisions of Algorithm A.37** for the inputs `I`: the A.31
uniform-ball sources of the walk start (radius `R`, precision `qR`) and of the proposals (radius
`ℓ`, precision `qℓ`), the A.30 acceptance-coin evaluator `accEval L L'` (approximating
`min{1, e^{L' - L}}` from two scaled cached values) and rounding coins, the variance-`v` Gaussian
source of Lemma A.34 at precision `qG`, and the dyadic branch coins of Lemma A.35 (`numV`
approximates `2^{bV} v_n(d̃)`, `numL` approximates `2^{bL} λ_n`, `numR` approximates
`2^{bR} A_{2,n}/R_{2,n}`). The paper's precisions `qR = ballPrecision n kW R`,
`qℓ = ballPrecision n kW ℓ`, `qG = gaussPrecision n kG` and all accuracy properties are in
`A37Finite.FiniteSpec`, not here. The measurability of the rounding evaluators is needed for
their kernels. -/
structure A37Finite {n : ℕ} {Sk Tp : Type} (I : A37Inputs n Sk Tp) where
  /-- Walk tolerance exponent: `ϑ = 2^{-kW}` in Lemma A.33. -/
  kW : ℕ
  /-- Precision of the A.31 start source (radius `R`). -/
  qR : ℕ
  /-- A.31 Box–Muller evaluator of the start source. -/
  approx₀ : (Fin (KSFinite.numPairs n) → Fin (KSFinite.gridSize qR) ×
    Fin (KSFinite.gridSize qR)) → Cited.E n
  /-- A.31 radial evaluator of the start source. -/
  ahat₀ : Fin (KSFinite.gridSize qR) → ℝ
  /-- A.31 norm evaluator of the start source. -/
  Dn₀ : Cited.E n → ℝ
  /-- Precision of the A.31 proposal source (radius `ℓ`). -/
  qℓ : ℕ
  /-- A.31 Box–Muller evaluator of the proposal source. -/
  approx : (Fin (KSFinite.numPairs n) → Fin (KSFinite.gridSize qℓ) ×
    Fin (KSFinite.gridSize qℓ)) → Cited.E n
  /-- A.31 radial evaluator of the proposal source. -/
  ahat : Fin (KSFinite.gridSize qℓ) → ℝ
  /-- A.31 norm evaluator of the proposal source. -/
  Dn : Cited.E n → ℝ
  /-- A.30 acceptance coin from the two scaled cached values `α L(κ y)`, `α L(κ ŷ')`. -/
  accEval : ℝ → ℝ → ℝ
  /-- A.30 rounding coins (A.46) of the walk output. -/
  rProbW : Cited.E n → Fin n → ℝ
  /-- The walk rounding evaluator is measurable (needed for its kernel). -/
  rProbW_meas : Measurable rProbW
  /-- Reference tolerance exponent: `ϑ = 2^{-kRef}` in Lemma A.34. -/
  kRef : ℕ
  /-- Gaussian-source exponent `k'` of Lemma A.34. -/
  kG : ℕ
  /-- Precision of the A.31 Gaussian source of the reference. -/
  qG : ℕ
  /-- A.31 Box–Muller evaluator of the reference source. -/
  approxG : (Fin (KSFinite.numPairs n) → Fin (KSFinite.gridSize qG) ×
    Fin (KSFinite.gridSize qG)) → Cited.E n
  /-- A.30 evaluation of `√v`. -/
  shat : ℝ
  /-- A.30 rounding coins (A.46) of the reference output. -/
  rProbRef : Cited.E n → Fin n → ℝ
  /-- The reference rounding evaluator is measurable (needed for its kernel). -/
  rProbRef_meas : Measurable rProbRef
  /-- Bits of the extension coin `v̂`. -/
  bV : ℕ
  /-- Numerator of the extension coin at the rational depth. -/
  numV : ℚ → ℕ
  /-- Bits of the inner repair coin `λ̂`. -/
  bL : ℕ
  /-- Numerator of the inner repair coin. -/
  numL : ℕ
  /-- Bits of the reference mixture coin `ρ̂` (weight of the reference sampler). -/
  bR : ℕ
  /-- Numerator of the reference mixture coin. -/
  numR : ℕ

namespace A37Finite

variable {n : ℕ} {Sk Tp : Type} {I : A37Inputs n Sk Tp} (F : A37Finite I)

section Deterministic

/-- The finite start source `Û₀` of Lemma A.31 (radius `R`). -/
def startSource : (Fin (KSFinite.numPairs n) → ℝ × ℝ) × ℝ → Cited.E n :=
  KSWalkSim.finiteBallSource I.R F.qR F.approx₀ F.ahat₀ F.Dn₀

/-- The finite proposal source `Û` of Lemma A.31 (radius `ℓ`). -/
def propSource : (Fin (KSFinite.numPairs n) → ℝ × ℝ) × ℝ → Cited.E n :=
  KSWalkSim.finiteBallSource I.ℓ F.qℓ F.approx F.ahat F.Dn

/-- The evaluated acceptance probabilities of the cached field `a` at two keys. -/
def coinProb (a : (Fin n → ℤ) → ℝ) : (Fin n → ℤ) → (Fin n → ℤ) → ℝ :=
  fun g g' => F.accEval (a g) (a g')

/-- The finite step kernel of Lemma A.33: lazy bit, the A.31 proposal source, the exact support
test and the A.30 acceptance coin. -/
def finKernel (a : (Fin n → ℤ) → ℝ) : Kernel (Cited.E n) (Cited.E n) :=
  Classical.choose (KSWalkSim.exists_finiteKernel (KSFinite.ballInputLaw n) I.hy I.R
    (measurable_finiteBallSource I.ℓ F.qℓ F.approx F.ahat F.Dn) (F.coinProb a))

/-- The finite step kernel is a Markov kernel. -/
instance finKernel_isMarkov (a : (Fin n → ℤ) → ℝ) : IsMarkovKernel (F.finKernel a) :=
  (Classical.choose_spec (KSWalkSim.exists_finiteKernel (KSFinite.ballInputLaw n) I.hy I.R
    (measurable_finiteBallSource I.ℓ F.qℓ F.approx F.ahat F.Dn) (F.coinProb a))).1

/-- The finite step kernel is the law of `finiteStep` from every point. -/
theorem finKernel_apply (a : (Fin n → ℤ) → ℝ) (y : Cited.E n) :
    F.finKernel a y = (KSWalkSim.stepSrc (KSFinite.ballInputLaw n)).map
      (KSWalkSim.finiteStep I.hy I.R F.propSource (F.coinProb a) y) :=
  (Classical.choose_spec (KSWalkSim.exists_finiteKernel (KSFinite.ballInputLaw n) I.hy I.R
    (measurable_finiteBallSource I.ℓ F.qℓ F.approx F.ahat F.Dn) (F.coinProb a))).2 y

/-- The finite rounding kernel `y ↦ coinLaw (rProbW y)` of the walk output. -/
def roundKernelW : Kernel (Cited.E n) (Fin n → Bool) :=
  Classical.choose (KSWalkSim.exists_coinKernel F.rProbW_meas)

/-- The walk rounding kernel is a Markov kernel. -/
instance roundKernelW_isMarkov : IsMarkovKernel F.roundKernelW :=
  (Classical.choose_spec (KSWalkSim.exists_coinKernel F.rProbW_meas)).1

/-- The walk rounding kernel draws independent coins with the evaluated probabilities. -/
theorem roundKernelW_apply (y : Cited.E n) :
    F.roundKernelW y = KSWalkSim.coinLaw (F.rProbW y) :=
  (Classical.choose_spec (KSWalkSim.exists_coinKernel F.rProbW_meas)).2 y

/-- The finite rounding kernel `y ↦ coinLaw (rProbRef y)` of the reference output. -/
def roundKernelRef : Kernel (Cited.E n) (Fin n → Bool) :=
  Classical.choose (KSWalkSim.exists_coinKernel F.rProbRef_meas)

/-- The reference rounding kernel is a Markov kernel. -/
instance roundKernelRef_isMarkov : IsMarkovKernel F.roundKernelRef :=
  (Classical.choose_spec (KSWalkSim.exists_coinKernel F.rProbRef_meas)).1

/-- The reference rounding kernel draws independent coins with the evaluated probabilities. -/
theorem roundKernelRef_apply (y : Cited.E n) :
    F.roundKernelRef y = KSWalkSim.coinLaw (F.rProbRef y) :=
  (Classical.choose_spec (KSWalkSim.exists_coinKernel F.rProbRef_meas)).2 y

/-- The rounded label law of the finite cached walk for the field `a` (Lemma A.33): start at
`Û₀`, `N` finite steps, then the finite rounding coins. -/
def finWalkMeasure (a : (Fin n → ℤ) → ℝ) : Measure (Fin n → Bool) :=
  (KSWalkSim.iterLaw (F.finKernel a) ((KSFinite.ballInputLaw n).map F.startSource) I.N).bind
    F.roundKernelW

/-- The rounded finite walk output is a probability law. -/
instance finWalkMeasure_isProbability (a : (Fin n → ℤ) → ℝ) :
    IsProbabilityMeasure (F.finWalkMeasure a) := by
  have : IsProbabilityMeasure ((KSFinite.ballInputLaw n).map F.startSource) :=
    Measure.isProbabilityMeasure_map (measurable_finiteBallSource _ _ _ _ _).aemeasurable
  exact bind_isProbability _ _

/-- The finite walk label law as a discrete law. -/
def finWalkLaw (a : (Fin n → ℤ) → ℝ) : PMF (Fin n → Bool) := (F.finWalkMeasure a).toPMF

/-- The rounded label measure of the finite reference sampler (Lemma A.34). -/
def finRefMeasure : Measure (Fin n → Bool) :=
  (KSRefSim.finiteRefLaw F.qG F.approxG F.shat I.R I.Kref).bind F.roundKernelRef

/-- The rounded finite reference output is a probability law. -/
instance finRefMeasure_isProbability : IsProbabilityMeasure F.finRefMeasure :=
  bind_isProbability _ _

/-- The finite reference label law as a discrete law. -/
def finRefLabelLaw : PMF (Fin n → Bool) := F.finRefMeasure.toPMF

/-- Step 3 of Algorithm A.37, reference branch: the dyadic mixture (A.55) of the finite
Gaussian-reference sampler (coin `true`, probability `ρ̂ ≈ A_{2,n}/R_{2,n}`) and uniform signs,
then canonicalization. -/
def finRefBranch : PMF (KS.CanonicalLabel n) :=
  (dyadicCoin F.bR F.numR).bind fun u =>
    if u then F.finRefLabelLaw.map (KS.canonicalize n)
    else (PMF.uniformOfFintype (Fin n → Bool)).map (KS.canonicalize n)

/-- The probability `λ̂` of the dyadic inner repair coin. -/
def lamFin : ℝ := dyadicProb F.bL F.numL

/-- The probability `ρ̂` of the dyadic reference coin. -/
def rhoFin : ℝ := dyadicProb F.bR F.numR

/-- The probability `v̂(d̃(G))` of the dyadic extension coin, and `0` when the exact zero test
fails. -/
def vFin (G : KSMain.Graph n) : ℝ :=
  if certifiedTest n I.Δ I.h (I.lowerV G) (I.lowerW G) then dyadicProb F.bV (F.numV (I.depthQ G))
  else 0

/-- `v̂(d̃(G)) ∈ [0, 1]`. -/
theorem vFin_mem (G : KSMain.Graph n) : F.vFin G ∈ Set.Icc (0 : ℝ) 1 := by
  unfold vFin
  split_ifs
  · exact dyadicProb_mem _ _
  · exact ⟨le_rfl, zero_le_one⟩

/-- **The specification of the finite evaluators** (Lemmas A.30, A.31 at the precisions of
Lemmas A.33–A.35): the hypotheses under which `KSWalkSim.lemmaA33` and `KSRefSim.lemmaA34` apply
to `finWalkMeasure` and `finRefMeasure`, and the dyadic coins are within `2^{-b}` of the exact
branch probabilities of (A.51), (A.55), (A.57). Lemma A.35 is to be proved from it. -/
def FiniteSpec : Prop :=
  -- positivity of the public parameters used by Lemmas A.33 and A.34
  1 ≤ n ∧ 0 < I.hy ∧ 0 < I.Mr ∧ 0 < I.v ∧
  -- precisions of Lemma A.33 and A.34
  F.qR = KSFinite.ballPrecision n F.kW I.R ∧ F.qℓ = KSFinite.ballPrecision n F.kW I.ℓ ∧
  F.qG = KSFinite.gaussPrecision n F.kG ∧
  (I.N + 1) * (1 / (2 : ℝ) ^ F.kW) ≤ min 1 (I.R / 2) ∧
  -- Lemma A.31 evaluators of the start and of the proposals
  (∀ t i, |F.approx₀ t i - KSFinite.finiteBoxMuller F.qR n t i| ≤ 1 / (2 : ℝ) ^ (3 * F.qR)) ∧
  (∀ c, 0 ≤ F.ahat₀ c ∧ F.ahat₀ c ≤ KSFinite.dyadicU F.qR c ^ (1 / (n : ℝ)) ∧
    KSFinite.dyadicU F.qR c ^ (1 / (n : ℝ)) - F.ahat₀ c ≤ 1 / (2 : ℝ) ^ (3 * F.qR)) ∧
  (∀ x, ‖x‖ ≤ F.Dn₀ x ∧ F.Dn₀ x ≤ ‖x‖ + 1 / (2 : ℝ) ^ (3 * F.qR)) ∧
  (∀ t i, |F.approx t i - KSFinite.finiteBoxMuller F.qℓ n t i| ≤ 1 / (2 : ℝ) ^ (3 * F.qℓ)) ∧
  (∀ c, 0 ≤ F.ahat c ∧ F.ahat c ≤ KSFinite.dyadicU F.qℓ c ^ (1 / (n : ℝ)) ∧
    KSFinite.dyadicU F.qℓ c ^ (1 / (n : ℝ)) - F.ahat c ≤ 1 / (2 : ℝ) ^ (3 * F.qℓ)) ∧
  (∀ x, ‖x‖ ≤ F.Dn x ∧ F.Dn x ≤ ‖x‖ + 1 / (2 : ℝ) ^ (3 * F.qℓ)) ∧
  -- Lemma A.30 coins of the walk
  (∀ L L', |min 1 (Real.exp (L' - L)) - F.accEval L L'| ≤ 2 * (1 / (2 : ℝ) ^ F.kW)) ∧
  (∀ y i, |KSWalkSim.roundProb I.Mr y i - F.rProbW y i| ≤ 1 / (2 : ℝ) ^ F.kW) ∧
  -- Lemma A.34 evaluators
  1 / (2 : ℝ) ^ F.kRef ≤ min 1 (I.R / 2) ∧
  1 / (2 : ℝ) ^ F.kG * (2 * max 1 I.v) ≤ 1 / (2 : ℝ) ^ F.kRef ∧
  (∀ t i, |F.approxG t i - KSFinite.finiteBoxMuller F.qG n t i| ≤ 1 / (2 : ℝ) ^ (3 * F.qG)) ∧
  |F.shat - √I.v| * (2 * (4 * √((n : ℝ) * ((F.qG : ℝ) + 1)))) ≤ 1 / (2 : ℝ) ^ F.kRef ∧
  (∀ y i, |KSWalkSim.roundProb I.Mr y i - F.rProbRef y i| ≤ 1 / (2 : ℝ) ^ F.kRef) ∧
  -- Lemma A.30 dyadic branch coins of (A.57), (A.51), (A.55)
  (∀ t : ℚ, 0 ≤ t →
    |dyadicProb F.bV (F.numV t) - PurePrivacy1694.weight I.R2 I.s t| ≤ 1 / (2 : ℝ) ^ F.bV) ∧
  |dyadicProb F.bL F.numL - I.lamIn| ≤ 1 / (2 : ℝ) ^ F.bL ∧
  |dyadicProb F.bR F.numR - I.rhoComp| ≤ 1 / (2 : ℝ) ^ F.bR

end Deterministic

section Laws

variable [Fintype Sk] [Nonempty Sk] [Fintype Tp] [Nonempty Tp]

/-- The finite positive-component label law: the same sketch and the same cache tapes as
`posLaw`, the finite walk in place of the ideal one. -/
def finPosLaw (G : KSMain.Graph n) : PMF (Fin n → Bool) :=
  (sketchLaw Sk).bind fun T => I.cacheLaw.bind fun f => F.finWalkLaw (I.cachedField G T f)

/-- Steps 4–6 of Algorithm A.37: the dyadic inner repair coin (A.51) with uniform canonical labels
on its uniform branch; otherwise the sketch, the finite cached walk of the positive component,
the rounding coins and one canonicalization. -/
def finCertBranch (G : KSMain.Graph n) : PMF (KS.CanonicalLabel n) :=
  (dyadicCoin F.bL F.numL).bind fun u =>
    if u then KS.uniformCanonical n else (F.finPosLaw G).map (KS.canonicalize n)

/-- **The finite canonical-label law `P^fin_G`** (Lemma A.35; steps 2–6 of Algorithm A.37): exact
zero test of the rational depth; on `d̃(G) > 0` the dyadic extension coin `v̂(d̃(G))` chooses the
certified branch, otherwise (and with probability one when `d̃(G) = 0`) the reference branch. -/
def Pfin (G : KSMain.Graph n) : PMF (KS.CanonicalLabel n) :=
  if certifiedTest n I.Δ I.h (I.lowerV G) (I.lowerW G) then
    (dyadicCoin F.bV (F.numV (I.depthQ G))).bind fun c =>
      if c then F.finCertBranch G else F.finRefBranch
  else F.finRefBranch

/-- **The output law of Algorithm A.37** on `KSMain.Label n`: the small-size branch and the exact
dyadic repair (A.60)–(A.61) (`KS.finalLaw`, step 1) around `P^fin_G`, released through
`canonicalToLabel` (first label `+1`). -/
def a37Law (cutoff q0 : ℕ) (G : KSMain.Graph n) : PMF (KSMain.Label n) :=
  (KS.finalLaw n cutoff q0 (F.Pfin G)).map (KSGlue.canonicalToLabel n)

/-- **Lemma A.35** (not proved here): on every graph, `‖P^fin_G − P⁰_G‖_TV ≤ τ^fin_n = 2^{-30n}`. -/
def A35Holds : Prop :=
  ∀ G, SBM1694FiniteWalk.totalVariation (F.Pfin G) (I.P0 G) ≤ KS.simulationTolerance n

/-- **`P^fin_G` before canonicalization, in nested mixture form**:
`(1−v̂)(ρ̂ V^fin + (1−ρ̂) U₁) + v̂((1−λ̂) P^{fin,+}_G + λ̂ U₁)`, with the exact coin
probabilities of the dyadic coins. -/
def PfinMix (G : KSMain.Graph n) : Measure (Fin n → Bool) :=
  ENNReal.ofReal (1 - F.vFin G) •
      (ENNReal.ofReal F.rhoFin • F.finRefMeasure + ENNReal.ofReal (1 - F.rhoFin) • U1 n) +
    ENNReal.ofReal (F.vFin G) •
      (ENNReal.ofReal (1 - F.lamFin) • (F.finPosLaw G).toMeasure + ENNReal.ofReal F.lamFin • U1 n)

/-- The nested finite mixture is a probability law. -/
instance PfinMix_isProbability (G : KSMain.Graph n) : IsProbabilityMeasure (F.PfinMix G) := by
  have : IsProbabilityMeasure (U1 n) := by unfold U1; infer_instance
  exact isProbability_nested _ _ _ (F.vFin_mem G) (dyadicProb_mem _ _) (dyadicProb_mem _ _)

/-- **Algorithm A.37 has the nested mixture law**: `P^fin_G = c_# PfinMix G`. The algorithm
samples only the positive component and canonicalizes once. -/
theorem Pfin_eq_PfinMix (G : KSMain.Graph n) : F.Pfin G = KS.canonicalLaw n (F.PfinMix G) := by
  apply PMF.toMeasure_injective
  rw [KS.canonicalLaw_toMeasure]
  have hc : Measurable (KS.canonicalize n) := measurable_of_countable _
  have hU : (U1 n).map (KS.canonicalize n) = (KS.uniformCanonical n).toMeasure := by
    rw [U1, PMF.toMeasure_map _ _ hc, map_canonicalize_uniform]
  have hV : F.finRefMeasure.map (KS.canonicalize n) =
      (F.finRefLabelLaw.map (KS.canonicalize n)).toMeasure := by
    rw [← PMF.toMeasure_map _ _ hc, finRefLabelLaw, Measure.toPMF_toMeasure]
  have hP : (F.finPosLaw G).toMeasure.map (KS.canonicalize n) =
      ((F.finPosLaw G).map (KS.canonicalize n)).toMeasure := PMF.toMeasure_map _ _ hc
  have href : F.finRefBranch.toMeasure =
      ENNReal.ofReal F.rhoFin • (F.finRefLabelLaw.map (KS.canonicalize n)).toMeasure +
        ENNReal.ofReal (1 - F.rhoFin) • (KS.uniformCanonical n).toMeasure := by
    rw [finRefBranch, toMeasure_bind_bool, dyadicCoin_true, dyadicCoin_false]
    simp only [if_true, Bool.false_eq_true, if_false]
    rw [map_canonicalize_uniform]
    rfl
  have hcert : (F.finCertBranch G).toMeasure =
      ENNReal.ofReal (1 - F.lamFin) • ((F.finPosLaw G).map (KS.canonicalize n)).toMeasure +
        ENNReal.ofReal F.lamFin • (KS.uniformCanonical n).toMeasure := by
    rw [finCertBranch, toMeasure_bind_bool, dyadicCoin_true, dyadicCoin_false]
    simp only [if_true, Bool.false_eq_true, if_false]
    rw [add_comm]
    rfl
  have hmap : ∀ v : ℝ, (ENNReal.ofReal (1 - v) •
      (ENNReal.ofReal F.rhoFin • F.finRefMeasure + ENNReal.ofReal (1 - F.rhoFin) • U1 n) +
      ENNReal.ofReal v •
        (ENNReal.ofReal (1 - F.lamFin) • (F.finPosLaw G).toMeasure +
          ENNReal.ofReal F.lamFin • U1 n)).map (KS.canonicalize n) =
      ENNReal.ofReal (1 - v) • F.finRefBranch.toMeasure +
        ENNReal.ofReal v • (F.finCertBranch G).toMeasure := by
    intro v
    simp only [Measure.map_add _ _ hc, Measure.map_smul]
    rw [hU, hV, hP, href, hcert]
  unfold PfinMix Pfin vFin
  split_ifs with ht
  · rw [hmap, toMeasure_bind_bool, dyadicCoin_true, dyadicCoin_false]
    simp only [if_true, Bool.false_eq_true, if_false]
    exact add_comm _ _
  · rw [hmap]
    simp

/-- **Reduction of Lemma A.35 to its leaves** (`KSMix.lemmaA35_family`): if, on certified graphs,
the canonical positive-component laws of the ideal and the finite cached walks are within
`τ^fin_n/4` on events (Lemma A.33 averaged over sketches and tapes), the canonical reference
laws are within `τ^fin_n/4` (Lemma A.34), and the three coins have total error at most
`τ^fin_n/4`, then `A35Holds`. -/
theorem A35Holds_of_leaves
    (hwalk : ∀ G, I.certified G →
      KSMix.EventClose ((I.posLaw G).toMeasure.map (KS.canonicalize n))
        ((F.finPosLaw G).toMeasure.map (KS.canonicalize n)) (KS.simulationTolerance n / 4))
    (href : KSMix.EventClose (I.refLabelMeasure.map (KS.canonicalize n))
      (F.finRefMeasure.map (KS.canonicalize n)) (KS.simulationTolerance n / 4))
    (hcoins : ∀ G, |I.vComp G - F.vFin G| + |I.lamIn - F.lamFin| + |I.rhoComp - F.rhoFin| ≤
      KS.simulationTolerance n / 4) :
    F.A35Holds := by
  intro G
  have : IsProbabilityMeasure (U1 n) := by unfold U1; infer_instance
  rw [F.Pfin_eq_PfinMix, I.P0_eq_Pmix]
  refine KSMix.lemmaA35_family n (fun G => I.certified G) (U₁ := U1 n) (V := I.refLabelMeasure)
    (Vf := F.finRefMeasure) (fun G => (I.compLaw G).toMeasure) (fun G => (F.finPosLaw G).toMeasure)
    I.Pmix F.PfinMix I.vComp F.vFin I.vComp_mem F.vFin_mem I.lamIn_mem (dyadicProb_mem _ _)
    I.rhoComp_mem (dyadicProb_mem _ _) (fun _ => rfl) (fun _ => rfl) ?_
    (fun _ _ => inferInstance) (fun _ _ => inferInstance) ?_ href hcoins G
  · intro G hG
    have ht : certifiedTest n I.Δ I.h (I.lowerV G) (I.lowerW G) = false := by
      rcases h : certifiedTest n I.Δ I.h (I.lowerV G) (I.lowerW G)
      · rfl
      · exact absurd ((certifiedTest_iff _ _ _ _ _).mp h) hG
    simp [A37Inputs.vComp, vFin, ht]
  · intro G hG
    rw [I.compLaw_toMeasure_map]
    exact hwalk G hG

end Laws

end A37Finite

/-! ## 5. Privacy of Algorithm A.37 -/

section Privacy

/-- Atomwise domination of discrete laws gives domination of the associated measures on every
event. -/
private lemma real_le_of_mass_le {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (P U : PMF Ω) (c : ℝ)
    (h : ∀ x, SBM1694FiniteWalk.mass P x ≤ c * SBM1694FiniteWalk.mass U x) (A : Set Ω) :
    (KSGlue.toProbabilityMeasure P : Measure Ω).real A ≤
      c * (KSGlue.toProbabilityMeasure U : Measure Ω).real A := by
  classical
  rw [KSGlue.toProbabilityMeasure_real, KSGlue.toProbabilityMeasure_real,
    KSGlue.eventProb_eq_eventMass, KSGlue.eventProb_eq_eventMass]
  unfold SBM.eventMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  split_ifs
  · exact h x
  · simp

variable {n : ℕ} {Sk Tp : Type} [Fintype Sk] [Nonempty Sk] [Fintype Tp] [Nonempty Tp]
  {I : A37Inputs n Sk Tp}

/-- **Privacy of Algorithm A.37** (Lemma A.36 with (A.57)–(A.58)): if Lemma A.35 holds, the
lower optima meet the Lemma A.24 specification for exact optima `V, W` of edge sensitivity
`Δ/n`, and the repaired comparison family `P'` is dominated by `R_{2,n} U_{2,n}` and
`ε_p`-private on `C̃`, then `a37Law` is pure `ε`-edge-private under the parameter conditions
of (A.60)–(A.61). -/
theorem a37Law_private (F : A37Finite I) (cutoff q0 : ℕ) (ε : ℝ) (V W : KSMain.Graph n → ℝ)
    (hA35 : F.A35Holds) (hA24 : I.A24Spec V W)
    (hV : ∀ G G', KSMain.EdgeAdjacent G G' → |V G - V G'| ≤ ((guard n I.Δ : ℚ) : ℝ))
    (hW : ∀ G G', KSMain.EdgeAdjacent G G' → |W G - W G'| ≤ ((guard n I.Δ : ℚ) : ℝ))
    (hdom : ∀ G, I.certified G → ∀ x,
      SBM1694FiniteWalk.mass (I.repairedLaw G) x ≤
        I.R2 * SBM1694FiniteWalk.mass I.outerRefLaw x)
    (hpriv : SBM.Gated.PureDP (fun d d' : {G : KSMain.Graph n // I.certified G} =>
      KSMain.EdgeAdjacent d.val d'.val) (fun d => I.repairedLaw d.val) I.εp)
    (hb1 : I.εp + I.s ≤ 1) (hq0 : 2 / (I.εp + I.s) ≤ (q0 : ℝ))
    (hweight : cutoff ≤ n → KS.repairWeight n q0 ≤ 1 / 2) (hε : 2 * (I.εp + I.s) ≤ ε) :
    KSMain.PureDP KSMain.EdgeAdjacent ε (F.a37Law cutoff q0) := by
  have hb : 0 < I.εp + I.s := by linarith [I.εp_pos, I.s_nonneg]
  have hgated : SBM.Gated.PureDP KSMain.EdgeAdjacent
      (fun G => KS.finalLaw n cutoff q0 (F.Pfin G)) ε := by
    by_cases hn : n = 0
    · exact KS.finalLaw_small_private _ n cutoff q0 _ ε (Or.inl hn) (by linarith)
    · refine KS.outer_algorithm_private KSMain.EdgeAdjacent n cutoff q0 I.Δ I.h V W I.lowerV
        I.lowerW (Nat.pos_of_ne_zero hn) I.Δ_pos (fun G => (hA24 G).1) (fun G => (hA24 G).2)
        hV hW (KSGlue.toProbabilityMeasure I.outerRefLaw) I.certFamily I.R2 I.s I.εp ε
        I.one_le_R2 I.s_nonneg I.εp_pos.le ?_ ?_ hb hb1 hq0 hweight hε F.Pfin hA35
      · intro d A _
        exact real_le_of_mass_le _ _ _ (hdom d.val d.prop) A
      · intro d d' hadj A hA
        exact ((KSGlue.gatedPureDP_iff_measure _ _ _).mp hpriv) d d' hadj A hA
  exact KSGlue.pureDP_map _ _ _ _ ((KSGlue.pureDP_iff_gated _ _ _).mpr hgated)

/-- **Privacy of Algorithm A.37 from the comparison statements of A.4.7**: Lemma A.35, the
Lemma A.24 specification and the optimum sensitivity, together with a comparison family `P̄` that
is `ε_a`-private on `C̃` (Lemma 8.15 with (A.42)), within `τ^in_n` of `P_G` ((A.50)) and dominated
by `K_n V_n` ((A.54)). The domination `P' ≤ R_{2,n} U_{2,n}` is (A.55)
(`KSCompare.outer_domination_labels`) and the privacy of `P'` is Lemma 8.20
(`KS.FiniteRepair.lemma8_20`). -/
theorem a37Law_private_of_comparison (F : A37Finite I) (cutoff q0 : ℕ) (ε : ℝ)
    (V W : KSMain.Graph n → ℝ) (Pbar : KSMain.Graph n → PMF (Fin n → Bool))
    (hA35 : F.A35Holds) (hA24 : I.A24Spec V W)
    (hV : ∀ G G', KSMain.EdgeAdjacent G G' → |V G - V G'| ≤ ((guard n I.Δ : ℚ) : ℝ))
    (hW : ∀ G G', KSMain.EdgeAdjacent G G' → |W G - W G'| ≤ ((guard n I.Δ : ℚ) : ℝ))
    (hTVin : ∀ G, I.certified G →
      SBM1694FiniteWalk.totalVariation (I.compLaw G) (Pbar G) ≤ A37Inputs.tauIn n)
    (henv : ∀ G, I.certified G → ∀ x,
      SBM1694FiniteWalk.mass (Pbar G) x ≤ I.Kn * SBM1694FiniteWalk.mass I.refLabelLaw x)
    (hPbar : SBM.Gated.PureDP (fun d d' : {G : KSMain.Graph n // I.certified G} =>
      KSMain.EdgeAdjacent d.val d'.val) (fun d => Pbar d.val) I.εa)
    (hεa0 : 0 ≤ I.εa) (hεa : I.εa ≤ I.εp)
    (hb1 : I.εp + I.s ≤ 1) (hq0 : 2 / (I.εp + I.s) ≤ (q0 : ℝ))
    (hweight : cutoff ≤ n → KS.repairWeight n q0 ≤ 1 / 2) (hε : 2 * (I.εp + I.s) ≤ ε) :
    KSMain.PureDP KSMain.EdgeAdjacent ε (F.a37Law cutoff q0) := by
  refine a37Law_private F cutoff q0 ε V W hA35 hA24 hV hW ?_ ?_ hb1 hq0 hweight hε
  · intro G hG x
    exact (KSCompare.outer_domination_labels n (I.compLaw G) (Pbar G) I.refLabelLaw
      I.bσ_nonneg I.ξ_nonneg I.lamIn_mem.1 I.lamIn_mem.2 (henv G hG) (hTVin G hG)).1 x
  · have hw : KS.FiniteRepair.repairWeight (Fintype.card (Fin n → Bool)) I.εa I.εp
        (A37Inputs.tauIn n) ≤ I.lamIn := le_rfl
    have h := KS.FiniteRepair.uniformRepair_private (Ω := Fin n → Bool)
      (fun d d' : {G : KSMain.Graph n // I.certified G} => KSMain.EdgeAdjacent d.val d'.val)
      (fun d => I.compLaw d.val) (fun d => Pbar d.val) I.εa I.εp (A37Inputs.tauIn n) I.lamIn
      I.εp_pos hεa0 hεa (Real.exp_pos _).le hw I.lamIn_mem.2 hPbar (fun d => hTVin d.val d.prop)
    exact h

end Privacy

/-! ## 6. The event decomposition of (A.62) for `a37Law` -/

section Utility

variable {n : ℕ} {Sk Tp : Type} [Fintype Sk] [Nonempty Sk] [Fintype Tp] [Nonempty Tp]
  {I : A37Inputs n Sk Tp}

/-- The real mass of a two-term mixture with real weights. -/
private lemma real_mix {α : Type*} [MeasurableSpace α] (μ ν : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (S : Set α) :
    (ENNReal.ofReal p • μ + ENNReal.ofReal q • ν).real S = p * μ.real S + q * ν.real S := by
  rw [measureReal_def, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul,
    smul_eq_mul, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ S))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν S)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq,
    measureReal_def, measureReal_def]

/-- `KSMain.eventProb` on a finite type is the atom sum `SBM.eventMass` of the masses. -/
private lemma eventProb_eq_mass {Ω : Type*} [Fintype Ω] (P : PMF Ω) (E : Set Ω) :
    KSMain.eventProb P E = SBM.eventMass (SBM1694FiniteWalk.mass P) E :=
  KSGlue.eventProb_eq_eventMass P E

/-- The success event of Theorem 8.1, read through canonical labels and canonicalization:
canonicalization and the sign convention of `canonicalToLabel` preserve the absolute overlap. -/
theorem preimage_success (x : KSMain.Label n) (c₀ : ℝ) :
    KS.canonicalize n ⁻¹' (KSGlue.canonicalToLabel n ⁻¹' {y | c₀ ≤ KSMain.absOverlap y x}) =
      {ω | c₀ ≤ KSMain.absOverlap ω x} := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, KSGlue.absOverlap_canonicalize]

/-- **(A.61) on events**: for `n ≥ n₀` the output law of Algorithm A.37 is the exact dyadic
mixture `(1 − λ^fin_n) P^fin_G + λ^fin_n U^can_n` (the split `f_Q = (1-λ)f_fin + λ u_Q` of
`KSUtility.a62_utility_count`). -/
theorem a37Law_eventProb (F : A37Finite I) (cutoff q0 : ℕ) (G : KSMain.Graph n) (hn : n ≠ 0)
    (hcut : cutoff ≤ n) (hthr : 2 * q0 ≤ 2 ^ (29 * n)) (E : Set (KSMain.Label n)) :
    KSMain.eventProb (F.a37Law cutoff q0 G) E =
      (1 - KS.repairWeight n q0) *
          KSMain.eventProb (F.Pfin G) (KSGlue.canonicalToLabel n ⁻¹' E) +
        KS.repairWeight n q0 *
          KSMain.eventProb (KS.uniformCanonical n) (KSGlue.canonicalToLabel n ⁻¹' E) := by
  have hbig : ¬(n = 0 ∨ n < cutoff) := by omega
  rw [A37Finite.a37Law, KSGlue.eventProb_map, KS.finalLaw, if_neg hbig, eventProb_eq_mass,
    eventProb_eq_mass, eventProb_eq_mass]
  exact KS.repairLaw_eventMass n q0 _ hthr _

/-- **(A.59) on events**: under Lemma A.35 the finite law loses at most `τ^fin_n` on every
event against `P⁰_G` (the hypothesis `f_fin ≤ f_0 + 2^{-30n}` of `a62_utility_count`). -/
theorem Pfin_eventProb_le (F : A37Finite I) (hA35 : F.A35Holds) (G : KSMain.Graph n)
    (E : Set (KS.CanonicalLabel n)) :
    KSMain.eventProb (F.Pfin G) E ≤ KSMain.eventProb (I.P0 G) E + KS.simulationTolerance n := by
  rw [eventProb_eq_mass, eventProb_eq_mass]
  have h := (SBM.eventMass_sub_le_totalVariation (F.Pfin G) (I.P0 G) E).trans (hA35 G)
  linarith [(abs_le.mp h).2]

/-- **(A.58) on events**: `P⁰_G(E) = P''_G(c⁻¹ E)`. -/
theorem P0_eventProb (G : KSMain.Graph n) (E : Set (KS.CanonicalLabel n)) :
    KSMain.eventProb (I.P0 G) E =
      (I.extLaw G : Measure (Fin n → Bool)).real (KS.canonicalize n ⁻¹' E) := by
  rw [eventProb_eq_mass, A37Inputs.P0_eq]
  exact KS.canonicalLaw_eventMass n _ E

/-- **(A.57) on events, certified graphs**: `P''_G = (1 − v_n(d̃)) U_{2,n} + v_n(d̃) P'_G`. -/
theorem extLaw_real_of_certified (G : KSMain.Graph n) (hc : I.certified G)
    (S : Set (Fin n → Bool)) :
    (I.extLaw G : Measure (Fin n → Bool)).real S =
      (1 - PurePrivacy1694.weight I.R2 I.s (I.depthQ G)) * I.outerRefLaw.toMeasure.real S +
        PurePrivacy1694.weight I.R2 I.s (I.depthQ G) * (I.repairedLaw G).toMeasure.real S := by
  have ht : (0 : ℝ) ≤ (I.depthQ G : ℝ) := by
    exact_mod_cast numericalDepth_nonnegative n I.Δ I.h _ _ I.Δ_pos
  have hw0 := PurePrivacy1694.weight_nonneg I.R2 I.s _ I.one_le_R2 I.s_nonneg ht
  have hw1 := PurePrivacy1694.weight_le_one I.R2 I.s (I.depthQ G) I.one_le_R2
  rw [A37Inputs.extLaw_eq_Pmix, A37Inputs.Pmix, A37Inputs.vComp,
    if_pos ((certifiedTest_iff _ _ _ _ _).mpr hc), ← A37Inputs.outerRefLaw_toMeasure,
    ← I.repairedLaw_toMeasure G, real_mix _ _ (sub_nonneg.mpr hw1) hw0]

/-- **(A.57) on events, other graphs**: off `C̃` the extension is the reference `U_{2,n}`. -/
theorem extLaw_real_of_not_certified (G : KSMain.Graph n) (hc : ¬I.certified G)
    (S : Set (Fin n → Bool)) :
    (I.extLaw G : Measure (Fin n → Bool)).real S = I.outerRefLaw.toMeasure.real S := by
  have h : (I.extLaw G : Measure (Fin n → Bool)) = I.outerRefLaw.toMeasure :=
    KSMix.extension_coe_of_not_cert _ _ _ _ _ _ I.one_le_R2 I.s_nonneg
      (computedDepth_nonnegative n I.Δ I.h I.lowerV I.lowerW I.Δ_pos) hc
  rw [h]

end Utility

end

end PurePrivacy1694.KSA37
