import Solutions.KSAlgorithmLaw

set_option autoImplicit false

/-!
# Lemma A.35 for Algorithm A.37

Source: STOC 2027 submission 1694, Appendix A.4.8, Lemma A.35 (Uniform approximation on
canonical labels), printed p.248 (proof pp.248–249); the choice of the least sufficient precision
after the proof of Lemma A.33 (printed p.245); Lemma A.34 (printed pp.245–246); the dyadic coins
of Lemma A.30; the exact optima (A.23) and the sensitivity argument in the proof of Lemma A.25
(printed pp.228–231).

This file discharges `A37Finite.A35Holds` for the concrete laws `posLaw`, `finPosLaw`,
`refLabelMeasure`, `finRefMeasure` and the coins of `KSAlgorithmLaw`.

1. **Rounding symmetry.** `roundKernel_neg`: the label kernel (A.46) commutes with the global
   sign, `roundKernel Mr (-y) = (roundKernel Mr y).map (fun x i => !x i)`.
   `bind_symmetrize_roundKernel`: rounding the point-level symmetrization `KSCached.symmetrize μ`
   is the label-level symmetrization `symLabels` of rounding `μ`.
2. **Precisions.** `walkConst` is the factor of (A.47) and `refConst` that of (A.49).
   `walkPrecision` and `refPrecision` are explicit public precisions
   (`30n + 2 + ⌈log₂ ⌈C⌉⌉ + radius term`) that make (A.47), resp. (A.49), at most `τ^fin_n/4` and
   meet the radius conditions of Lemmas A.33 and A.34. `leastWalkPrecision` is the paper's choice,
   the least admissible positive integer (`leastWalkPrecision_spec`: it is admissible, minimal, and
   at most `walkPrecision`).
3. **Leaves.** `walkLeaf_field`: Lemma A.33 (`KSWalkSim.lemmaA33`) for every cached field, hence
   every sketch and every cache-tape assignment (no RIP or accuracy property is used).
   `walkLeaf`: the same bound after averaging over sketches and tapes and canonicalizing, on every
   graph. `refLeaf`: Lemma A.34 (`KSRefSim.lemmaA34`). `walkLeaf_quarter`, `refLeaf_quarter`: the
   hypotheses `hwalk`, `href` of `A35Holds_of_leaves` under the precision conditions.
4. **Coins.** `coins_le` (from `FiniteSpec`) and `coins_le_nearest` (from nearest-dyadic
   numerators): `30n + 4` bits per branch coin keep the three coin errors within `τ^fin_n/4`.
5. **Lemma A.35.** `lemmaA35` (precision conditions as hypotheses) and `lemmaA35_of_precision`
   (`kW ≥ walkPrecision`, `kRef ≥ refPrecision`, `30n + 4` coin bits).
6. **A dyadic instance.** `dyadicFinite I` fills every field of `A37Finite I` with dyadic data:
   floor- or ceiling-dyadic approximations at `3q` bits of the exact A.31 quantities (`bmEval`,
   `radialEval`, `normEval`) and of `√v` (`shat`), and nearest-dyadic coins `a/2^b` (`nearNum`,
   `accEvalDyadic`, `roundEvalDyadic`). `dyadicFinite_spec` proves `FiniteSpec` from the
   public-parameter facts `n ≥ 1`, `h_y > 0`, `M > 0`, `v > 0`; `dyadicFinite_dyadicData` proves
   that the coins have the tape form of `KSWalkSim.finiteStep_map_eq_tape` and
   `KSWalkSim.coinLaw_dyadic`; `dyadicFinite_A35` and `exists_dyadic_finite` give Lemma A.35. At
   this layer the dyadic values are defined from the exact real quantities by floor and nearest
   rounding (an existence statement, as density of the dyadics would give). Computing them by
   rational interval arithmetic (Lemma A.30) belongs to layers [F] and [C]; any computed value
   within the same tolerances satisfies `FiniteSpec` as well, so Lemma A.35 transfers unchanged.
7. **Optimum sensitivity.** `optima_edge_sensitivity`, `a37_hV_hW`, `certificate_hV_hW`: the exact
   optima of (A.23), `V_G = max_{X ∈ 𝒦} s_G(X)` and `W_G = max_{X ∈ 𝒦, X ⪯ (1-ν)I} s_G(X)` with
   `s_G(X) = ⟨Q_G, X⟩ − (ηn/4) Σ X_ii²` (`KS1694ActualUsefulGraph.value`, `cappedValue` of the
   certificate matrix `Q_G = KSCert.certQ …`), have edge sensitivity at most `guard n Δ = Δ/n`
   with `Δ = ΓL`: these are the hypotheses `hV`, `hW` of `a37Law_private` for the `V, W` whose
   certified lower values are `lowerV`, `lowerW` in `A24Spec`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace PurePrivacy1694.KSA37

open PurePrivacy1694KSCertifiedDepth

noncomputable section

/-! ## 1. Rounding commutes with the global sign -/

section RoundingSymmetry

variable {n : ℕ}

open PurePrivacy1694.KSWalkSim PurePrivacy1694.Cited

private lemma unitUniform_decide {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    KSFinite.unitUniform {t : ℝ | decide (t ≤ c) = b} =
      ENNReal.ofReal (if b then c else 1 - c) := by
  rw [KSFinite.unitUniform, Measure.restrict_apply' measurableSet_Ioc]
  cases b
  · have hset : {t : ℝ | decide (t ≤ c) = false} ∩ Set.Ioc 0 1 = Set.Ioc c 1 := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, decide_eq_false_iff_not, not_le,
        Set.mem_Ioc]
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨h1, by linarith [hc.1], h3⟩
    rw [hset, Real.volume_Ioc]
    simp
  · have hset : {t : ℝ | decide (t ≤ c) = true} ∩ Set.Ioc 0 1 = Set.Ioc 0 c := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, decide_eq_true_eq, Set.mem_Ioc]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hc.2⟩
    rw [hset, Real.volume_Ioc]
    simp

private lemma measurable_coinLabels' (p : Fin n → ℝ) : Measurable (coinLabels p) := by
  refine measurable_pi_lambda _ fun i => measurable_to_bool ?_
  have : (fun v : Fin n → ℝ => coinLabels p v i) ⁻¹' {true} = {v | v i ≤ p i} := by
    ext v; simp [coinLabels]
  rw [this]
  exact measurableSet_le (measurable_pi_apply i) measurable_const

private lemma coinLaw_singleton (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin n → Bool) :
    coinLaw p {x} = ∏ i, ENNReal.ofReal (if x i then p i else 1 - p i) := by
  rw [coinLaw, Measure.map_apply (measurable_coinLabels' p) (measurableSet_singleton x)]
  have hset : coinLabels p ⁻¹' {x} = Set.univ.pi fun i => {t : ℝ | decide (t ≤ p i) = x i} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi, Set.mem_ofPred_eq]
    exact funext_iff
  rw [hset, coinSrc, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ => unitUniform_decide (hp i) (x i)

/-- Independent coins with probabilities `1 − pᵢ` are the sign flip of independent coins with
probabilities `pᵢ ∈ [0,1]`. -/
theorem coinLaw_one_sub (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) :
    coinLaw (fun i => 1 - p i) = (coinLaw p).map (fun x i => !x i) := by
  have hflip : Measurable (fun (x : Fin n → Bool) i => !x i) := measurable_of_countable _
  have hp' : ∀ i, 1 - p i ∈ Set.Icc (0 : ℝ) 1 :=
    fun i => ⟨by linarith [(hp i).2], by linarith [(hp i).1]⟩
  apply Measure.ext_iff_singleton.mpr
  intro x
  rw [Measure.map_apply hflip (measurableSet_singleton x)]
  have hpre : (fun (x : Fin n → Bool) i => !x i) ⁻¹' {x} = {fun i => !x i} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro rfl; funext i; simp
    · rintro rfl; funext i; simp
  rw [hpre, coinLaw_singleton _ hp', coinLaw_singleton _ hp]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases x i <;> simp

private lemma clip_neg (u : ℝ) : KS1694Rounding.clip (-u) = -KS1694Rounding.clip u := by
  unfold KS1694Rounding.clip
  by_cases h1 : u ≤ -1
  · rw [min_eq_right (by linarith : u ≤ 1), max_eq_left h1,
      min_eq_left (by linarith : (1 : ℝ) ≤ -u), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    norm_num
  · by_cases h2 : u ≤ 1
    · rw [min_eq_right h2, max_eq_right (by linarith : (-1 : ℝ) ≤ u),
        min_eq_right (by linarith : -u ≤ 1), max_eq_right (by linarith : (-1 : ℝ) ≤ -u)]
    · rw [min_eq_left (by linarith : (1 : ℝ) ≤ u), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
        min_eq_right (by linarith : -u ≤ 1), max_eq_left (by linarith : -u ≤ -1)]

/-- The rounding probabilities (A.46) are odd around `1/2`: `pᵢ(−y) = 1 − pᵢ(y)`. -/
theorem roundProb_neg (Mr : ℝ) (y : E n) (i : Fin n) :
    roundProb Mr (-y) i = 1 - roundProb Mr y i := by
  unfold roundProb
  rw [PiLp.neg_apply, mul_neg, neg_div, clip_neg]
  ring

/-- The rounding probabilities (A.46) lie in `[0, 1]`. -/
theorem roundProb_mem (Mr : ℝ) (y : E n) (i : Fin n) : roundProb Mr y i ∈ Set.Icc (0 : ℝ) 1 := by
  have := KS1694Rounding.clip_mem_Icc (Real.sqrt n * y i / Mr)
  unfold roundProb
  constructor <;> linarith [this.1, this.2]

/-- **Rounding commutes with negation**: `roundKernel Mr (−y)` is the sign flip of
`roundKernel Mr y`. -/
theorem roundKernel_neg (Mr : ℝ) (y : E n) :
    roundKernel Mr (-y) = (roundKernel Mr y).map (fun x i => !x i) := by
  rw [roundKernel_apply, roundKernel_apply, ← coinLaw_one_sub _ (roundProb_mem Mr y)]
  congr 1
  funext i
  exact roundProb_neg Mr y i

/-- **Point-to-label symmetrization**: rounding the point-level symmetrization
`KSCached.symmetrize μ` equals the label-level symmetrization `symLabels` of rounding `μ`. -/
theorem bind_symmetrize_roundKernel (Mr : ℝ) (μ : Measure (E n)) :
    (KSCached.symmetrize μ).bind (roundKernel Mr) = symLabels (μ.bind (roundKernel Mr)) := by
  have hflip : Measurable (fun (x : Fin n → Bool) i => !x i) := measurable_of_countable _
  have hk : ∀ ν : Measure (E n), AEMeasurable (roundKernel (n := n) Mr) ν :=
    fun _ => (roundKernel Mr).measurable.aemeasurable
  ext s hs
  rw [Measure.bind_apply hs (hk _), KSCached.symmetrize, lintegral_smul_measure,
    lintegral_add_measure, lintegral_map ((roundKernel Mr).measurable_coe hs) measurable_neg,
    symLabels, Measure.smul_apply, Measure.add_apply, Measure.map_apply hflip hs,
    Measure.bind_apply hs (hk _), Measure.bind_apply (hflip hs) (hk _)]
  congr 2
  refine lintegral_congr fun y => ?_
  rw [roundKernel_neg, Measure.map_apply hflip hs]

end RoundingSymmetry

/-! ## 2. Precision arithmetic -/

section Precision

private lemma le_two_pow_clog (x : ℝ) : x ≤ (2 : ℝ) ^ Nat.clog 2 ⌈x⌉₊ :=
  (Nat.le_ceil x).trans (by exact_mod_cast Nat.le_pow_clog one_lt_two _)

private lemma one_div_two_pow_anti {k K : ℕ} (h : K ≤ k) : 1 / (2 : ℝ) ^ k ≤ 1 / (2 : ℝ) ^ K :=
  one_div_pow_le_one_div_pow_of_le (by norm_num) h

private lemma mul_le_of_clog {C : ℝ} {m c k : ℕ} (hC : C ≤ (2 : ℝ) ^ c) (hk : m + c ≤ k) :
    1 / (2 : ℝ) ^ k * C ≤ 1 / (2 : ℝ) ^ m := by
  have h1 : 1 / (2 : ℝ) ^ k * C ≤ 1 / (2 : ℝ) ^ k * 2 ^ c :=
    mul_le_mul_of_nonneg_left hC (by positivity)
  have h2 : 1 / (2 : ℝ) ^ k * 2 ^ c ≤ 1 / (2 : ℝ) ^ (m + c) * 2 ^ c :=
    mul_le_mul_of_nonneg_right (one_div_two_pow_anti hk) (by positivity)
  have h3 : 1 / (2 : ℝ) ^ (m + c) * 2 ^ c = 1 / (2 : ℝ) ^ m := by
    rw [pow_add]; field_simp
  linarith

/-- The quarter tolerance of Lemma A.35: `τ^fin_n / 4 = 2^{-(30n+2)}`. -/
theorem simulationTolerance_quarter (n : ℕ) :
    KS.simulationTolerance n / 4 = 1 / (2 : ℝ) ^ (30 * n + 2) := by
  unfold KS.simulationTolerance
  rw [pow_add]
  norm_num
  ring

private lemma radius_of_clog {N : ℕ} {R : ℝ} (hR : 0 < R) {k : ℕ}
    (hk : Nat.clog 2 ⌈((N : ℝ) + 1) * max 1 (2 / R)⌉₊ ≤ k) :
    ((N : ℝ) + 1) * (1 / (2 : ℝ) ^ k) ≤ min 1 (R / 2) := by
  have h1 : ((N : ℝ) + 1) * max 1 (2 / R) ≤ 2 ^ k :=
    (le_two_pow_clog _).trans (pow_le_pow_right₀ (by norm_num) hk)
  have hN : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  rw [le_min_iff, mul_one_div]
  constructor
  · rw [div_le_one hpos]
    exact (le_mul_of_one_le_right hN (le_max_left _ _)).trans h1
  · rw [div_le_iff₀ hpos]
    have h2 : ((N : ℝ) + 1) * (2 / R) ≤ 2 ^ k :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hN).trans h1
    have h3 : ((N : ℝ) + 1) * (2 / R) = 2 * ((N : ℝ) + 1) / R := by ring
    rw [h3, div_le_iff₀ hR] at h2
    nlinarith

private lemma radius0_of_clog {R : ℝ} (hR : 0 < R) {k : ℕ}
    (hk : Nat.clog 2 ⌈max 1 (2 / R)⌉₊ ≤ k) : 1 / (2 : ℝ) ^ k ≤ min 1 (R / 2) := by
  have h := radius_of_clog (N := 0) hR (k := k) (by simpa using hk)
  simpa using h

/-- The constant of (A.47): the walk label error at `ϑ = 2^{-k}` is `2^{-k} · walkConst`, with
`𝓑_n = boundaryFactor n R ℓ h_y` of (A.45). -/
def walkConst (n N : ℕ) (R ℓ hy Mr : ℝ) : ℝ :=
  (N + 1) ^ 2 * KSFinite.boundaryFactor n R ℓ hy + 3 * N + 1 + n + n * (N + 1) / (2 * Mr)

/-- An explicit public walk precision,
`30n + 2 + ⌈log₂ ⌈walkConst⌉⌉ + ⌈log₂ ⌈(N+1) max{1, 2/R}⌉⌉`. -/
def walkPrecision (n N : ℕ) (R ℓ hy Mr : ℝ) : ℕ :=
  30 * n + 2 + Nat.clog 2 ⌈walkConst n N R ℓ hy Mr⌉₊ +
    Nat.clog 2 ⌈((N : ℝ) + 1) * max 1 (2 / R)⌉₊

/-- Every precision `k ≥ walkPrecision` makes (A.47) at most `τ^fin_n/4` and meets the radius
condition `(N+1) 2^{-k} ≤ min{1, R/2}` of Lemma A.33. -/
theorem walkPrecision_spec (n N : ℕ) {R : ℝ} (hR : 0 < R) (ℓ hy Mr : ℝ) {k : ℕ}
    (hk : walkPrecision n N R ℓ hy Mr ≤ k) :
    1 / (2 : ℝ) ^ k * walkConst n N R ℓ hy Mr ≤ KS.simulationTolerance n / 4 ∧
      ((N : ℝ) + 1) * (1 / (2 : ℝ) ^ k) ≤ min 1 (R / 2) := by
  unfold walkPrecision at hk
  refine ⟨?_, radius_of_clog hR (by omega)⟩
  rw [simulationTolerance_quarter]
  exact mul_le_of_clog (le_two_pow_clog _) (by omega)

/-- The paper's admissibility condition on the walk precision `k` (proof of Lemma A.35): `k` is
positive, (A.47) is at most `τ^fin_n/4`, and the radius condition of Lemma A.33 holds. -/
def WalkPrecisionOK (n N : ℕ) (R ℓ hy Mr : ℝ) (k : ℕ) : Prop :=
  0 < k ∧ 1 / (2 : ℝ) ^ k * walkConst n N R ℓ hy Mr ≤ KS.simulationTolerance n / 4 ∧
    ((N : ℝ) + 1) * (1 / (2 : ℝ) ^ k) ≤ min 1 (R / 2)

/-- An admissible walk precision exists (for example `walkPrecision`). -/
theorem exists_walkPrecisionOK (n N : ℕ) {R : ℝ} (hR : 0 < R) (ℓ hy Mr : ℝ) :
    ∃ k, WalkPrecisionOK n N R ℓ hy Mr k :=
  ⟨walkPrecision n N R ℓ hy Mr, by unfold walkPrecision; omega,
    walkPrecision_spec n N hR ℓ hy Mr le_rfl⟩

open Classical in
/-- The paper's choice: the least admissible walk precision (and `walkPrecision` in the
degenerate case `R ≤ 0`, where no precision is admissible). -/
def leastWalkPrecision (n N : ℕ) (R ℓ hy Mr : ℝ) : ℕ :=
  if h : ∃ k, WalkPrecisionOK n N R ℓ hy Mr k then Nat.find h else walkPrecision n N R ℓ hy Mr

/-- For `R > 0`, `leastWalkPrecision` is admissible, below every admissible precision, and at most
the explicit `walkPrecision`. -/
theorem leastWalkPrecision_spec (n N : ℕ) {R : ℝ} (hR : 0 < R) (ℓ hy Mr : ℝ) :
    WalkPrecisionOK n N R ℓ hy Mr (leastWalkPrecision n N R ℓ hy Mr) ∧
      (∀ k, WalkPrecisionOK n N R ℓ hy Mr k → leastWalkPrecision n N R ℓ hy Mr ≤ k) ∧
      leastWalkPrecision n N R ℓ hy Mr ≤ walkPrecision n N R ℓ hy Mr := by
  have h := exists_walkPrecisionOK n N hR ℓ hy Mr
  have hW : WalkPrecisionOK n N R ℓ hy Mr (walkPrecision n N R ℓ hy Mr) :=
    ⟨by unfold walkPrecision; omega, walkPrecision_spec n N hR ℓ hy Mr le_rfl⟩
  classical
  unfold leastWalkPrecision
  rw [dif_pos h]
  exact ⟨Nat.find_spec h, fun k hk => Nat.find_min' h hk, Nat.find_min' h hW⟩

/-- The constant of (A.49): the reference label error at `ϑ = 2^{-k}` is `2^{-k} · refConst`. -/
def refConst (n K : ℕ) (R v Mr : ℝ) : ℝ :=
  K * (1 + KSRefSim.gaussFactor n R v) + n / (2 * Mr) + n

/-- An explicit public reference precision: `30n + 2 + ⌈log₂ ⌈refConst⌉⌉ + ⌈log₂ ⌈max{1, 2/R}⌉⌉`. -/
def refPrecision (n K : ℕ) (R v Mr : ℝ) : ℕ :=
  30 * n + 2 + Nat.clog 2 ⌈refConst n K R v Mr⌉₊ + Nat.clog 2 ⌈max 1 (2 / R)⌉₊

/-- Every precision `k ≥ refPrecision` makes (A.49) at most `τ^fin_n/4` and meets the condition
`2^{-k} ≤ min{1, R/2}` of Lemma A.34. -/
theorem refPrecision_spec (n K : ℕ) {R : ℝ} (hR : 0 < R) (v : ℝ) {Mr : ℝ} (hMr : 0 < Mr) {k : ℕ}
    (hk : refPrecision n K R v Mr ≤ k) :
    K * (1 / (2 : ℝ) ^ k) * (1 + KSRefSim.gaussFactor n R v) + n * (1 / (2 : ℝ) ^ k) / (2 * Mr) +
        n * (1 / (2 : ℝ) ^ k) ≤ KS.simulationTolerance n / 4 ∧
      1 / (2 : ℝ) ^ k ≤ min 1 (R / 2) := by
  unfold refPrecision refConst at hk
  refine ⟨?_, radius0_of_clog hR (by omega)⟩
  rw [simulationTolerance_quarter]
  exact KSRefSim.labelError_le_pow K hMr (KSRefSim.gaussFactor_nonneg hR.le v) _ _ (by omega)

end Precision

/-! ## 3. Dyadic rounding -/

section DyadicRounding

/-- The floor-dyadic approximation `⌊x 2^m⌋ / 2^m` (a rational with denominator `2^m`). -/
def floorDyadic (m : ℕ) (x : ℝ) : ℝ := (⌊x * 2 ^ m⌋ : ℝ) / 2 ^ m

/-- The ceiling-dyadic approximation `⌈x 2^m⌉ / 2^m` (a rational with denominator `2^m`). -/
def ceilDyadic (m : ℕ) (x : ℝ) : ℝ := (⌈x * 2 ^ m⌉ : ℝ) / 2 ^ m

/-- The numerator of the nearest point of `2^{-b} ℤ ∩ [0, 1]` to `p` (ties rounded up, clamped
to `2^b`); its coin `a/2^b` is a dyadic coin on `b` fair bits. -/
def nearNum (b : ℕ) (p : ℝ) : ℕ := min ⌊p * 2 ^ b + 1 / 2⌋₊ (2 ^ b)

private lemma floorDyadic_le (m : ℕ) (x : ℝ) : floorDyadic m x ≤ x := by
  unfold floorDyadic
  rw [div_le_iff₀ (by positivity)]
  exact Int.floor_le _

private lemma sub_floorDyadic_le (m : ℕ) (x : ℝ) : x - floorDyadic m x ≤ 1 / 2 ^ m := by
  unfold floorDyadic
  have h := Int.lt_floor_add_one (x * 2 ^ m)
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hp]
  linarith

private lemma floorDyadic_nonneg (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ floorDyadic m x := by
  unfold floorDyadic
  have h : (0 : ℤ) ≤ ⌊x * 2 ^ m⌋ := Int.floor_nonneg.mpr (by positivity)
  exact div_nonneg (by exact_mod_cast h) (by positivity)

private lemma abs_floorDyadic_sub_le (m : ℕ) (x : ℝ) : |floorDyadic m x - x| ≤ 1 / 2 ^ m := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (floorDyadic_le m x))]
  exact sub_floorDyadic_le m x

private lemma le_ceilDyadic (m : ℕ) (x : ℝ) : x ≤ ceilDyadic m x := by
  unfold ceilDyadic
  rw [le_div_iff₀ (by positivity)]
  exact Int.le_ceil _

private lemma ceilDyadic_sub_le (m : ℕ) (x : ℝ) : ceilDyadic m x - x ≤ 1 / 2 ^ m := by
  unfold ceilDyadic
  have h := Int.ceil_lt_add_one (x * 2 ^ m)
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  rw [sub_le_iff_le_add, div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  linarith

private lemma nearNum_le (b : ℕ) (p : ℝ) : nearNum b p ≤ 2 ^ b := min_le_right _ _

private lemma abs_sub_nearNum_le {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (b : ℕ) :
    |p - (nearNum b p : ℝ) / 2 ^ b| ≤ 1 / 2 ^ b := by
  have hpos : (0 : ℝ) < 2 ^ b := by positivity
  have hx0 : 0 ≤ p * 2 ^ b := mul_nonneg hp.1 hpos.le
  have hx1 : p * 2 ^ b ≤ 2 ^ b := by nlinarith [hp.2]
  have hfl := Nat.floor_le (show 0 ≤ p * 2 ^ b + 1 / 2 by linarith)
  have hlt := Nat.lt_floor_add_one (p * 2 ^ b + 1 / 2)
  have hle : ⌊p * 2 ^ b + 1 / 2⌋₊ ≤ 2 ^ b := by
    have h1 : (⌊p * 2 ^ b + 1 / 2⌋₊ : ℝ) < ((2 ^ b : ℕ) : ℝ) + 1 := by push_cast; linarith
    have h2 : ⌊p * 2 ^ b + 1 / 2⌋₊ < 2 ^ b + 1 := by exact_mod_cast h1
    exact Nat.lt_succ_iff.mp h2
  have hnum : (nearNum b p : ℝ) = (⌊p * 2 ^ b + 1 / 2⌋₊ : ℝ) := by
    unfold nearNum
    rw [min_eq_left hle]
  have hsplit : p - (nearNum b p : ℝ) / 2 ^ b = (p * 2 ^ b - ⌊p * 2 ^ b + 1 / 2⌋₊) / 2 ^ b := by
    rw [hnum]
    field_simp
  rw [hsplit, abs_div, abs_of_pos hpos]
  gcongr
  rw [abs_le]
  constructor <;> linarith

private lemma measurable_nearNum (b : ℕ) : Measurable (nearNum b) := by
  have : nearNum b = (fun m : ℕ => min m (2 ^ b)) ∘ (fun p : ℝ => ⌊p * 2 ^ b + 1 / 2⌋₊) := rfl
  rw [this]
  exact measurable_from_nat.comp (Measurable.nat_floor ((measurable_id.mul_const _).add_const _))

private lemma gridSize_cast' (c : ℕ) : ((KSFinite.gridSize c : ℕ) : ℝ) = (2 : ℝ) ^ (8 * c) := by
  simp [KSFinite.gridSize]

private lemma nearNum_grid_err {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (c : ℕ) :
    |p - (nearNum (8 * c) p : ℝ) / KSFinite.gridSize c| ≤ 1 / (2 : ℝ) ^ c := by
  rw [gridSize_cast']
  exact (abs_sub_nearNum_le hp _).trans (one_div_two_pow_anti (by omega))

/-- The dyadic coin of a nearest-dyadic numerator has exactly the probability `a/2^b`. -/
theorem dyadicProb_nearNum (b : ℕ) (p : ℝ) :
    dyadicProb b (nearNum b p) = (nearNum b p : ℝ) / 2 ^ b := by
  unfold dyadicProb
  rw [min_eq_left (nearNum_le b p)]

private lemma dyadicProb_nearNum_err {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (b : ℕ) :
    |dyadicProb b (nearNum b p) - p| ≤ 1 / (2 : ℝ) ^ b := by
  rw [dyadicProb_nearNum, abs_sub_comm]
  exact abs_sub_nearNum_le hp _

end DyadicRounding

/-! ## 4. The leaves and the coins -/

section Leaves

variable {n : ℕ} {Sk Tp : Type} {I : A37Inputs n Sk Tp}

open PurePrivacy1694.KSWalkSim PurePrivacy1694.Cited

/-- `lemmaA33` with the precisions of the sources given as equations (so that evaluators whose
types mention `F.qR`, `F.qℓ` can be used). -/
private lemma lemmaA33_prec (hn : 1 ≤ n) {R ℓ h Mr : ℝ} (hR : 0 < R) (hℓ : 0 < ℓ) (hh : 0 < h)
    (hMr : 0 < Mr) (k N : ℕ) (hrad : (N + 1) * (1 / (2 : ℝ) ^ k) ≤ min 1 (R / 2))
    (a : (Fin n → ℤ) → ℝ) (qR qℓ : ℕ) (hqR : qR = KSFinite.ballPrecision n k R)
    (hqℓ : qℓ = KSFinite.ballPrecision n k ℓ)
    (approx₀ : (Fin (KSFinite.numPairs n) → Fin (KSFinite.gridSize qR) ×
      Fin (KSFinite.gridSize qR)) → E n)
    (happrox₀ : ∀ t i, |approx₀ t i - KSFinite.finiteBoxMuller qR n t i| ≤
      1 / (2 : ℝ) ^ (3 * qR))
    (ahat₀ : Fin (KSFinite.gridSize qR) → ℝ)
    (hahat₀ : ∀ c, 0 ≤ ahat₀ c ∧ ahat₀ c ≤ KSFinite.dyadicU qR c ^ (1 / (n : ℝ)) ∧
      KSFinite.dyadicU qR c ^ (1 / (n : ℝ)) - ahat₀ c ≤ 1 / (2 : ℝ) ^ (3 * qR))
    (Dn₀ : E n → ℝ) (hDn₀ : ∀ x, ‖x‖ ≤ Dn₀ x ∧ Dn₀ x ≤ ‖x‖ + 1 / (2 : ℝ) ^ (3 * qR))
    (approx : (Fin (KSFinite.numPairs n) → Fin (KSFinite.gridSize qℓ) ×
      Fin (KSFinite.gridSize qℓ)) → E n)
    (happrox : ∀ t i, |approx t i - KSFinite.finiteBoxMuller qℓ n t i| ≤
      1 / (2 : ℝ) ^ (3 * qℓ))
    (ahat : Fin (KSFinite.gridSize qℓ) → ℝ)
    (hahat : ∀ c, 0 ≤ ahat c ∧ ahat c ≤ KSFinite.dyadicU qℓ c ^ (1 / (n : ℝ)) ∧
      KSFinite.dyadicU qℓ c ^ (1 / (n : ℝ)) - ahat c ≤ 1 / (2 : ℝ) ^ (3 * qℓ))
    (Dn : E n → ℝ) (hDn : ∀ x, ‖x‖ ≤ Dn x ∧ Dn x ≤ ‖x‖ + 1 / (2 : ℝ) ^ (3 * qℓ))
    (coinProb : (Fin n → ℤ) → (Fin n → ℤ) → ℝ)
    (hcoin : ∀ g g', |min 1 (Real.exp (a g' - a g)) - coinProb g g'| ≤ 2 * (1 / (2 : ℝ) ^ k))
    (rProb : E n → Fin n → ℝ) (hrProb : ∀ y i, |roundProb Mr y i - rProb y i| ≤ 1 / (2 : ℝ) ^ k)
    (P : Kernel (E n) (E n)) (hP : ∀ x, P x = BallWalk.stepMeasure (fieldWeight a h R) R ℓ x)
    (Q : Kernel (E n) (E n))
    (hQ : ∀ y, Q y = (stepSrc (KSFinite.ballInputLaw n)).map
      (finiteStep h R (finiteBallSource ℓ qℓ approx ahat Dn) coinProb y))
    (ρ : Kernel (E n) (Fin n → Bool)) (hρ : ∀ y, ρ y = coinLaw (rProb y))
    (S : Set (Fin n → Bool)) :
    |(((stepLaw P (KSCached.ballLaw R) N).bind (roundKernel Mr)) S).toReal -
        (((iterLaw Q ((KSFinite.ballInputLaw n).map
          (finiteBallSource R qR approx₀ ahat₀ Dn₀)) N).bind ρ) S).toReal| ≤
      1 / (2 : ℝ) ^ k * ((N + 1) ^ 2 * KSFinite.boundaryFactor n R ℓ h + 3 * N + 1 + n +
        n * (N + 1) / (2 * Mr)) := by
  subst hqR hqℓ
  exact lemmaA33 hn hR hℓ hh hMr k N hrad a approx₀ happrox₀ ahat₀ hahat₀ Dn₀ hDn₀ approx happrox
    ahat hahat Dn hDn coinProb hcoin rProb hrProb P hP Q hQ ρ hρ S

/-- `lemmaA34` with the precision of the Gaussian source given as an equation. -/
private lemma lemmaA34_prec {v R Mr : ℝ} (hv : 0 < v) (hR : 0 < R) (hMr : 0 < Mr) (k k' K : ℕ)
    (hϑm : 1 / (2 : ℝ) ^ k ≤ min 1 (R / 2)) (shat : ℝ)
    (hk' : 1 / (2 : ℝ) ^ k' * (2 * max 1 v) ≤ 1 / (2 : ℝ) ^ k) (q : ℕ)
    (hq : q = KSFinite.gaussPrecision n k')
    (approx : (Fin (KSFinite.numPairs n) → Fin (KSFinite.gridSize q) ×
      Fin (KSFinite.gridSize q)) → E n)
    (happrox : ∀ t i, |approx t i - KSFinite.finiteBoxMuller q n t i| ≤ 1 / (2 : ℝ) ^ (3 * q))
    (hs : |shat - √v| * (2 * (4 * √((n : ℝ) * ((q : ℝ) + 1)))) ≤ 1 / (2 : ℝ) ^ k)
    (rProb : E n → Fin n → ℝ) (hrProb : ∀ y i, |roundProb Mr y i - rProb y i| ≤ 1 / (2 : ℝ) ^ k)
    (ρ : Kernel (E n) (Fin n → Bool)) (hρ : ∀ y, ρ y = coinLaw (rProb y))
    (S : Set (Fin n → Bool)) :
    |(((KSRefSim.refLaw n v R K).bind (roundKernel Mr)) S).toReal -
        (((KSRefSim.finiteRefLaw q approx shat R K).bind ρ) S).toReal| ≤
      K * (1 / (2 : ℝ) ^ k) * (1 + KSRefSim.gaussFactor n R v) +
        n * (1 / (2 : ℝ) ^ k) / (2 * Mr) + n * (1 / (2 : ℝ) ^ k) := by
  subst hq
  exact KSRefSim.lemmaA34 hv hR hMr k k' K hϑm shat hk' approx happrox hs rProb hrProb ρ hρ S

private lemma toReal_abs_le {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) {t : ℝ} (ht : 0 ≤ t)
    (h1 : a ≤ b + ENNReal.ofReal t) (h2 : b ≤ a + ENNReal.ofReal t) :
    |a.toReal - b.toReal| ≤ t := by
  have e1 := (ENNReal.toReal_le_toReal ha (ENNReal.add_ne_top.mpr ⟨hb, ENNReal.ofReal_ne_top⟩)).mpr
    h1
  have e2 := (ENNReal.toReal_le_toReal hb (ENNReal.add_ne_top.mpr ⟨ha, ENNReal.ofReal_ne_top⟩)).mpr
    h2
  rw [ENNReal.toReal_add hb ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht] at e1
  rw [ENNReal.toReal_add ha ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht] at e2
  rw [abs_le]
  constructor <;> linarith

private lemma le_add_of_toReal_abs {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) {t : ℝ}
    (h : |a.toReal - b.toReal| ≤ t) : a ≤ b + ENNReal.ofReal t := by
  have ht : 0 ≤ t := (abs_nonneg _).trans h
  have h1 : a.toReal ≤ b.toReal + t := by linarith [(abs_le.1 h).2]
  calc a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal ha).symm
    _ ≤ ENNReal.ofReal (b.toReal + t) := ENNReal.ofReal_le_ofReal h1
    _ = b + ENNReal.ofReal t := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ht, ENNReal.ofReal_toReal hb]

/-- Averaging two families of discrete laws over a common discrete law preserves a uniform
event bound (the PMF form of `KSMix.eventClose_bind`). -/
private lemma eventClose_pmf_bind {α β : Type*} [MeasurableSpace β] (p : PMF α)
    (f g : α → PMF β) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ a, KSMix.EventClose (f a).toMeasure (g a).toMeasure ε) :
    KSMix.EventClose (p.bind f).toMeasure (p.bind g).toMeasure ε := by
  have key : ∀ u v : α → ℝ≥0∞, (∀ a, u a ≤ 1) → (∀ a, v a ≤ 1) →
      (∀ a, |(u a).toReal - (v a).toReal| ≤ ε) →
      ∑' a, p a * u a ≤ ∑' a, p a * v a + ENNReal.ofReal ε := by
    intro u v hu hv huv
    calc ∑' a, p a * u a ≤ ∑' a, p a * (v a + ENNReal.ofReal ε) := by
          refine ENNReal.tsum_le_tsum fun a => ?_
          gcongr
          exact le_add_of_toReal_abs (ne_top_of_le_ne_top ENNReal.one_ne_top (hu a))
            (ne_top_of_le_ne_top ENNReal.one_ne_top (hv a)) (huv a)
      _ = ∑' a, p a * v a + ENNReal.ofReal ε := by
          simp_rw [mul_add]
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hfin : ∀ u : α → ℝ≥0∞, (∀ a, u a ≤ 1) → ∑' a, p a * u a ≠ ⊤ := by
    intro u hu
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc ∑' a, p a * u a ≤ ∑' a, p a * 1 := ENNReal.tsum_le_tsum fun a => by gcongr; exact hu a
      _ = 1 := by simp
  intro S hS
  rw [PMF.toMeasure_bind_apply p f S hS, PMF.toMeasure_bind_apply p g S hS]
  have hf1 : ∀ a, (f a).toMeasure S ≤ 1 := fun a => prob_le_one
  have hg1 : ∀ a, (g a).toMeasure S ≤ 1 := fun a => prob_le_one
  exact toReal_abs_le (hfin _ hf1) (hfin _ hg1) hε (key _ _ hf1 hg1 fun a => h a S hS)
    (key _ _ hg1 hf1 fun a => by rw [abs_sub_comm]; exact h a S hS)

/-- **Lemma A.33 for one field of Algorithm A.37**: for every cached field `a` (any sketch, any
tapes, no accuracy), the ideal and finite walk label laws are within `2^{-kW} · walkConst` on
every event. -/
theorem walkLeaf_field (F : A37Finite I) (hspec : F.FiniteSpec) (a : (Fin n → ℤ) → ℝ) :
    KSMix.EventClose (I.walkLabelLaw a).toMeasure (F.finWalkLaw a).toMeasure
      (1 / (2 : ℝ) ^ F.kW * walkConst n I.N I.R I.ℓ I.hy I.Mr) := by
  intro S _
  obtain ⟨hn, hhy, hMr, -, hqR, hqℓ, -, hrad, happ₀, hahat₀, hDn₀, happ, hahat, hDn, hacc, hrW,
    -⟩ := hspec
  rw [A37Inputs.walkLabelLaw, A37Finite.finWalkLaw, Measure.toPMF_toMeasure,
    Measure.toPMF_toMeasure]
  exact lemmaA33_prec hn I.R_pos I.ℓ_pos hhy hMr F.kW I.N hrad a F.qR F.qℓ hqR hqℓ F.approx₀ happ₀
    F.ahat₀ hahat₀ F.Dn₀ hDn₀ F.approx happ F.ahat hahat F.Dn hDn (F.coinProb a)
    (fun g g' => hacc (a g) (a g')) F.rProbW hrW (I.walkKernel a) (I.walkKernel_apply a)
    (F.finKernel a) (F.finKernel_apply a) F.roundKernelW F.roundKernelW_apply S

/-- **The walk leaf of Lemma A.35**: on every graph, the canonical positive-component laws of the
ideal and the finite cached walks (averaged over sketches and cache tapes) are within
`2^{-kW} · walkConst` on every event. -/
theorem walkLeaf [Fintype Sk] [Nonempty Sk] [Fintype Tp] [Nonempty Tp] (F : A37Finite I)
    (hspec : F.FiniteSpec) (G : KSMain.Graph n) :
    KSMix.EventClose ((I.posLaw G).toMeasure.map (KS.canonicalize n))
      ((F.finPosLaw G).toMeasure.map (KS.canonicalize n))
      (1 / (2 : ℝ) ^ F.kW * walkConst n I.N I.R I.ℓ I.hy I.Mr) := by
  have hε := (walkLeaf_field F hspec 0).nonneg
  refine KSMix.EventClose.map ?_ (measurable_of_countable _)
  exact eventClose_pmf_bind _ _ _ hε fun T => eventClose_pmf_bind _ _ _ hε fun f =>
    walkLeaf_field F hspec _

/-- **The reference leaf of Lemma A.35** (Lemma A.34 with the A.31 variance-`v` source): the
ideal and finite rounded reference laws are within (A.49) on every event. -/
theorem refLeaf (F : A37Finite I) (hspec : F.FiniteSpec) :
    KSMix.EventClose I.refLabelMeasure F.finRefMeasure
      (I.Kref * (1 / (2 : ℝ) ^ F.kRef) * (1 + KSRefSim.gaussFactor n I.R I.v) +
        n * (1 / (2 : ℝ) ^ F.kRef) / (2 * I.Mr) + n * (1 / (2 : ℝ) ^ F.kRef)) := by
  intro S _
  obtain ⟨-, -, hMr, hv, -, -, hqG, -, -, -, -, -, -, -, -, -, hradRef, hk', happG, hs, hrRef,
    -⟩ := hspec
  exact lemmaA34_prec hv I.R_pos hMr F.kRef F.kG I.Kref hradRef F.shat hk' F.qG hqG F.approxG
    happG hs F.rProbRef hrRef F.roundKernelRef F.roundKernelRef_apply S

private lemma coins_core (F : A37Finite I) (hbV : 30 * n + 4 ≤ F.bV)
    (hbL : 30 * n + 4 ≤ F.bL) (hbR : 30 * n + 4 ≤ F.bR)
    (hcV : ∀ t : ℚ, 0 ≤ t →
      |dyadicProb F.bV (F.numV t) - PurePrivacy1694.weight I.R2 I.s t| ≤ 1 / (2 : ℝ) ^ F.bV)
    (hcL : |dyadicProb F.bL F.numL - I.lamIn| ≤ 1 / (2 : ℝ) ^ F.bL)
    (hcR : |dyadicProb F.bR F.numR - I.rhoComp| ≤ 1 / (2 : ℝ) ^ F.bR) (G : KSMain.Graph n) :
    |I.vComp G - F.vFin G| + |I.lamIn - F.lamFin| + |I.rhoComp - F.rhoFin| ≤
      KS.simulationTolerance n / 4 := by
  have hz : ∀ b : ℕ, 30 * n + 4 ≤ b →
      1 / (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (-((30 * n + 4 : ℕ) : ℤ)) := by
    intro b hb
    rw [zpow_neg, zpow_natCast, ← one_div]
    exact one_div_two_pow_anti hb
  refine KSMix.coin_budget n (30 * n + 4) le_rfl ?_ ?_ ?_
  · unfold A37Inputs.vComp A37Finite.vFin
    split_ifs
    · rw [abs_sub_comm]
      have h0 : (0 : ℚ) ≤ I.depthQ G := numericalDepth_nonnegative n I.Δ I.h _ _ I.Δ_pos
      exact (hcV _ h0).trans (hz _ hbV)
    · rw [sub_self, abs_zero]
      positivity
  · rw [abs_sub_comm]
    exact hcL.trans (hz _ hbL)
  · rw [abs_sub_comm]
    exact hcR.trans (hz _ hbR)

/-- **The coin budget of Lemma A.35**: branch coins with at least `30n + 4` bits and the
`FiniteSpec` errors keep `|v − v̂| + |λ − λ̂| + |ρ − ρ̂| ≤ τ^fin_n/4` on every graph. -/
theorem coins_le (F : A37Finite I) (hspec : F.FiniteSpec) (hbV : 30 * n + 4 ≤ F.bV)
    (hbL : 30 * n + 4 ≤ F.bL) (hbR : 30 * n + 4 ≤ F.bR) (G : KSMain.Graph n) :
    |I.vComp G - F.vFin G| + |I.lamIn - F.lamFin| + |I.rhoComp - F.rhoFin| ≤
      KS.simulationTolerance n / 4 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcV, hcL, hcR⟩ := hspec
  exact coins_core F hbV hbL hbR hcV hcL hcR G

/-- **The coin budget from nearest-dyadic coins**: if the branch numerators are the
nearest-dyadic numerators (`nearNum`) of the exact `v_n(t)`, `λ_n`, `ρ` with at least `30n + 4`
bits, then `|v − v̂| + |λ − λ̂| + |ρ − ρ̂| ≤ τ^fin_n/4` on every graph. -/
theorem coins_le_nearest (F : A37Finite I) (hbV : 30 * n + 4 ≤ F.bV) (hbL : 30 * n + 4 ≤ F.bL)
    (hbR : 30 * n + 4 ≤ F.bR)
    (hnumV : ∀ t, F.numV t = nearNum F.bV (PurePrivacy1694.weight I.R2 I.s t))
    (hnumL : F.numL = nearNum F.bL I.lamIn) (hnumR : F.numR = nearNum F.bR I.rhoComp)
    (G : KSMain.Graph n) :
    |I.vComp G - F.vFin G| + |I.lamIn - F.lamFin| + |I.rhoComp - F.rhoFin| ≤
      KS.simulationTolerance n / 4 := by
  refine coins_core F hbV hbL hbR (fun t ht => ?_) ?_ ?_ G
  · rw [hnumV]
    exact dyadicProb_nearNum_err ⟨PurePrivacy1694.weight_nonneg _ _ _ I.one_le_R2 I.s_nonneg
      (by exact_mod_cast ht), PurePrivacy1694.weight_le_one _ _ _ I.one_le_R2⟩ _
  · rw [hnumL]
    exact dyadicProb_nearNum_err ⟨I.lamIn_mem.1, I.lamIn_mem.2⟩ _
  · rw [hnumR]
    exact dyadicProb_nearNum_err I.rhoComp_mem _

/-- **The walk leaf at the quarter tolerance**, exactly the hypothesis `hwalk` of
`A35Holds_of_leaves`, under the precision condition on `kW`. -/
theorem walkLeaf_quarter [Fintype Sk] [Nonempty Sk] [Fintype Tp] [Nonempty Tp] (F : A37Finite I)
    (hspec : F.FiniteSpec)
    (hkW : 1 / (2 : ℝ) ^ F.kW * walkConst n I.N I.R I.ℓ I.hy I.Mr ≤ KS.simulationTolerance n / 4)
    (G : KSMain.Graph n) :
    KSMix.EventClose ((I.posLaw G).toMeasure.map (KS.canonicalize n))
      ((F.finPosLaw G).toMeasure.map (KS.canonicalize n)) (KS.simulationTolerance n / 4) :=
  (walkLeaf F hspec G).mono hkW

/-- **The reference leaf at the quarter tolerance**, exactly the hypothesis `href` of
`A35Holds_of_leaves`, under the precision condition on `kRef`. -/
theorem refLeaf_quarter (F : A37Finite I) (hspec : F.FiniteSpec)
    (hkRef : I.Kref * (1 / (2 : ℝ) ^ F.kRef) * (1 + KSRefSim.gaussFactor n I.R I.v) +
        n * (1 / (2 : ℝ) ^ F.kRef) / (2 * I.Mr) + n * (1 / (2 : ℝ) ^ F.kRef) ≤
      KS.simulationTolerance n / 4) :
    KSMix.EventClose (I.refLabelMeasure.map (KS.canonicalize n))
      (F.finRefMeasure.map (KS.canonicalize n)) (KS.simulationTolerance n / 4) :=
  ((refLeaf F hspec).map (measurable_of_countable _)).mono hkRef

/-- **Lemma A.35** for Algorithm A.37: under `FiniteSpec`, if the walk precision makes (A.47) at
most `τ^fin_n/4`, the reference precision makes (A.49) at most `τ^fin_n/4`, and the three branch
coins use at least `30n + 4` bits, then `‖P^fin_G − P⁰_G‖_TV ≤ 2^{-30n}` on every graph. -/
theorem lemmaA35 [Fintype Sk] [Nonempty Sk] [Fintype Tp] [Nonempty Tp] (F : A37Finite I)
    (hspec : F.FiniteSpec)
    (hkW : 1 / (2 : ℝ) ^ F.kW * walkConst n I.N I.R I.ℓ I.hy I.Mr ≤ KS.simulationTolerance n / 4)
    (hkRef : I.Kref * (1 / (2 : ℝ) ^ F.kRef) * (1 + KSRefSim.gaussFactor n I.R I.v) +
        n * (1 / (2 : ℝ) ^ F.kRef) / (2 * I.Mr) + n * (1 / (2 : ℝ) ^ F.kRef) ≤
      KS.simulationTolerance n / 4)
    (hbV : 30 * n + 4 ≤ F.bV) (hbL : 30 * n + 4 ≤ F.bL) (hbR : 30 * n + 4 ≤ F.bR) :
    F.A35Holds :=
  F.A35Holds_of_leaves (fun G _ => walkLeaf_quarter F hspec hkW G) (refLeaf_quarter F hspec hkRef)
    (coins_le F hspec hbV hbL hbR)

/-- **Lemma A.35 with explicit precisions**: under `FiniteSpec`, `kW ≥ walkPrecision`,
`kRef ≥ refPrecision` and `30n + 4` bits per branch coin give `A35Holds`. -/
theorem lemmaA35_of_precision [Fintype Sk] [Nonempty Sk] [Fintype Tp] [Nonempty Tp]
    (F : A37Finite I) (hspec : F.FiniteSpec)
    (hkW : walkPrecision n I.N I.R I.ℓ I.hy I.Mr ≤ F.kW)
    (hkRef : refPrecision n I.Kref I.R I.v I.Mr ≤ F.kRef)
    (hbV : 30 * n + 4 ≤ F.bV) (hbL : 30 * n + 4 ≤ F.bL) (hbR : 30 * n + 4 ≤ F.bR) :
    F.A35Holds :=
  lemmaA35 F hspec (walkPrecision_spec n I.N I.R_pos I.ℓ I.hy I.Mr hkW).1
    (refPrecision_spec n I.Kref I.R_pos I.v hspec.2.2.1 hkRef).1 hbV hbL hbR

end Leaves

/-! ## 5. A finite instance with dyadic data -/

section Dyadic

variable {n : ℕ}

open PurePrivacy1694.KSWalkSim PurePrivacy1694.Cited

/-- The A.31 Box–Muller evaluator at precision `q`: each coordinate of the finite Box–Muller vector
rounded down to the grid `2^{-3q} ℤ`. -/
def bmEval (n q : ℕ)
    (t : Fin (KSFinite.numPairs n) → Fin (KSFinite.gridSize q) × Fin (KSFinite.gridSize q)) :
    E n :=
  WithLp.toLp 2 fun i => floorDyadic (3 * q) (KSFinite.finiteBoxMuller q n t i)

/-- The A.31 radial evaluator at precision `q`: `u^{1/n}` rounded down to the grid `2^{-3q} ℤ`. -/
def radialEval (n q : ℕ) (c : Fin (KSFinite.gridSize q)) : ℝ :=
  floorDyadic (3 * q) (KSFinite.dyadicU q c ^ (1 / (n : ℝ)))

/-- The A.31 norm evaluator at precision `q`: `‖x‖₂` rounded up to the grid `2^{-3q} ℤ`. -/
def normEval (n q : ℕ) (x : E n) : ℝ := ceilDyadic (3 * q) ‖x‖

/-- The A.30 acceptance coin on `8c` bits: the nearest dyadic `a/2^{8c}` to `min{1, e^{L'−L}}`. -/
def accEvalDyadic (c : ℕ) (L L' : ℝ) : ℝ :=
  (nearNum (8 * c) (min 1 (Real.exp (L' - L))) : ℝ) / KSFinite.gridSize c

/-- The A.30 rounding coins on `8c` bits: the nearest dyadic `a/2^{8c}` to each `pᵢ(y)` of
(A.46). -/
def roundEvalDyadic (n : ℕ) (Mr : ℝ) (c : ℕ) (y : E n) (i : Fin n) : ℝ :=
  (nearNum (8 * c) (roundProb Mr y i) : ℝ) / KSFinite.gridSize c

/-- The Box–Muller evaluator meets the A.31 tolerance `2^{-3q}` per coordinate. -/
theorem bmEval_spec (n q : ℕ) :
    ∀ t i, |bmEval n q t i - KSFinite.finiteBoxMuller q n t i| ≤ 1 / (2 : ℝ) ^ (3 * q) :=
  fun _ _ => abs_floorDyadic_sub_le _ _

/-- The radial evaluator meets the one-sided A.31 tolerance. -/
theorem radialEval_spec (n q : ℕ) :
    ∀ c, 0 ≤ radialEval n q c ∧ radialEval n q c ≤ KSFinite.dyadicU q c ^ (1 / (n : ℝ)) ∧
      KSFinite.dyadicU q c ^ (1 / (n : ℝ)) - radialEval n q c ≤ 1 / (2 : ℝ) ^ (3 * q) := by
  intro c
  have hu : 0 ≤ KSFinite.dyadicU q c := by unfold KSFinite.dyadicU; positivity
  exact ⟨floorDyadic_nonneg _ (Real.rpow_nonneg hu _), floorDyadic_le _ _,
    sub_floorDyadic_le _ _⟩

/-- The norm evaluator meets the one-sided A.31 tolerance. -/
theorem normEval_spec (n q : ℕ) :
    ∀ x : E n, ‖x‖ ≤ normEval n q x ∧ normEval n q x ≤ ‖x‖ + 1 / (2 : ℝ) ^ (3 * q) := by
  intro x
  have h := ceilDyadic_sub_le (3 * q) ‖x‖
  refine ⟨le_ceilDyadic _ _, ?_⟩
  unfold normEval
  linarith

/-- The dyadic acceptance coin is within `2 · 2^{-c}` of `min{1, e^{L'−L}}` (Lemma A.30). -/
theorem accEvalDyadic_spec (c : ℕ) (L L' : ℝ) :
    |min 1 (Real.exp (L' - L)) - accEvalDyadic c L L'| ≤ 2 * (1 / (2 : ℝ) ^ c) := by
  have hp : min 1 (Real.exp (L' - L)) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (Real.exp_pos _).le, min_le_left _ _⟩
  have h := nearNum_grid_err hp c
  have h0 : (0 : ℝ) ≤ 1 / 2 ^ c := by positivity
  unfold accEvalDyadic
  linarith

/-- The dyadic rounding coins are within `2^{-c}` of (A.46) (Lemma A.30). -/
theorem roundEvalDyadic_spec (Mr : ℝ) (c : ℕ) (y : E n) (i : Fin n) :
    |roundProb Mr y i - roundEvalDyadic n Mr c y i| ≤ 1 / (2 : ℝ) ^ c :=
  nearNum_grid_err (roundProb_mem Mr y i) c

private lemma measurable_roundProb_coord (Mr : ℝ) (i : Fin n) :
    Measurable fun y : E n => roundProb Mr y i := by
  unfold roundProb KS1694Rounding.clip
  have hc : Measurable fun y : E n => y i :=
    (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)
  exact (measurable_const.add (measurable_const.max (measurable_const.min
    ((measurable_const.mul hc).div_const _)))).div_const _

/-- The dyadic rounding evaluator is measurable (needed for its kernel). -/
theorem measurable_roundEvalDyadic (Mr : ℝ) (c : ℕ) : Measurable (roundEvalDyadic n Mr c) := by
  refine measurable_pi_lambda _ fun i => ?_
  have : (fun y : E n => roundEvalDyadic n Mr c y i) =
      (fun m : ℕ => (m : ℝ) / KSFinite.gridSize c) ∘ nearNum (8 * c) ∘
        (fun y => roundProb Mr y i) := rfl
  rw [this]
  exact measurable_from_nat.comp ((measurable_nearNum _).comp (measurable_roundProb_coord Mr i))

/-- The exponent `k'` of the reference Gaussian source: `refPrecision + ⌈log₂ ⌈2 max{1, v}⌉⌉`. -/
def gaussExponent (n K : ℕ) (R v Mr : ℝ) : ℕ :=
  refPrecision n K R v Mr + Nat.clog 2 ⌈2 * max 1 v⌉₊

/-- The bits of the dyadic scale `ŝ ≈ √v` of the reference source. -/
def shatBits (n K : ℕ) (R v Mr : ℝ) : ℕ :=
  refPrecision n K R v Mr + Nat.clog 2
    ⌈2 * (4 * √((n : ℝ) * ((KSFinite.gaussPrecision n (gaussExponent n K R v Mr) : ℝ) + 1)))⌉₊

variable {Sk Tp : Type}

/-- **A finite instance of Algorithm A.37 with dyadic data**: precisions `walkPrecision`,
`refPrecision`, `30n + 4` coin bits, floor/ceiling-dyadic A.31 evaluators and nearest-dyadic
coins. -/
def dyadicFinite (I : A37Inputs n Sk Tp) : A37Finite I where
  kW := walkPrecision n I.N I.R I.ℓ I.hy I.Mr
  qR := KSFinite.ballPrecision n (walkPrecision n I.N I.R I.ℓ I.hy I.Mr) I.R
  approx₀ := bmEval n _
  ahat₀ := radialEval n _
  Dn₀ := normEval n (KSFinite.ballPrecision n (walkPrecision n I.N I.R I.ℓ I.hy I.Mr) I.R)
  qℓ := KSFinite.ballPrecision n (walkPrecision n I.N I.R I.ℓ I.hy I.Mr) I.ℓ
  approx := bmEval n _
  ahat := radialEval n _
  Dn := normEval n (KSFinite.ballPrecision n (walkPrecision n I.N I.R I.ℓ I.hy I.Mr) I.ℓ)
  accEval := accEvalDyadic (walkPrecision n I.N I.R I.ℓ I.hy I.Mr)
  rProbW := roundEvalDyadic n I.Mr (walkPrecision n I.N I.R I.ℓ I.hy I.Mr)
  rProbW_meas := measurable_roundEvalDyadic _ _
  kRef := refPrecision n I.Kref I.R I.v I.Mr
  kG := gaussExponent n I.Kref I.R I.v I.Mr
  qG := KSFinite.gaussPrecision n (gaussExponent n I.Kref I.R I.v I.Mr)
  approxG := bmEval n _
  shat := floorDyadic (shatBits n I.Kref I.R I.v I.Mr) √I.v
  rProbRef := roundEvalDyadic n I.Mr (refPrecision n I.Kref I.R I.v I.Mr)
  rProbRef_meas := measurable_roundEvalDyadic _ _
  bV := 30 * n + 4
  numV := fun t => nearNum (30 * n + 4) (PurePrivacy1694.weight I.R2 I.s t)
  bL := 30 * n + 4
  numL := nearNum (30 * n + 4) I.lamIn
  bR := 30 * n + 4
  numR := nearNum (30 * n + 4) I.rhoComp

/-- A real number is dyadic when it is `z / 2^m` for some integer `z` and natural `m`. -/
def IsDyadic (x : ℝ) : Prop := ∃ (z : ℤ) (m : ℕ), x = z / 2 ^ m

/-- **Dyadic data** of a finite instance: every A.31 evaluator returns dyadic rationals, the
acceptance and rounding coins are `a/2^{8c}` with `a ≤ 2^{8c}` (the form of
`KSWalkSim.finiteStep_map_eq_tape` and `KSWalkSim.coinLaw_dyadic`), and the branch numerators are
at most `2^b` (so each branch coin has probability exactly `a/2^b`). -/
def A37Finite.DyadicData {I : A37Inputs n Sk Tp} (F : A37Finite I) : Prop :=
  (∀ t i, IsDyadic (F.approx₀ t i)) ∧ (∀ c, IsDyadic (F.ahat₀ c)) ∧ (∀ x, IsDyadic (F.Dn₀ x)) ∧
  (∀ t i, IsDyadic (F.approx t i)) ∧ (∀ c, IsDyadic (F.ahat c)) ∧ (∀ x, IsDyadic (F.Dn x)) ∧
  (∀ t i, IsDyadic (F.approxG t i)) ∧ IsDyadic F.shat ∧
  (∀ L L', ∃ a : ℕ, a ≤ KSFinite.gridSize F.kW ∧
    F.accEval L L' = (a : ℝ) / KSFinite.gridSize F.kW) ∧
  (∀ y i, ∃ a : ℕ, a ≤ KSFinite.gridSize F.kW ∧
    F.rProbW y i = (a : ℝ) / KSFinite.gridSize F.kW) ∧
  (∀ y i, ∃ a : ℕ, a ≤ KSFinite.gridSize F.kRef ∧
    F.rProbRef y i = (a : ℝ) / KSFinite.gridSize F.kRef) ∧
  (∀ t, F.numV t ≤ 2 ^ F.bV) ∧ F.numL ≤ 2 ^ F.bL ∧ F.numR ≤ 2 ^ F.bR

/-- `dyadicFinite I` has dyadic data. -/
theorem dyadicFinite_dyadicData (I : A37Inputs n Sk Tp) : (dyadicFinite I).DyadicData := by
  refine ⟨fun _ _ => ⟨_, _, rfl⟩, fun _ => ⟨_, _, rfl⟩, fun _ => ⟨_, _, rfl⟩,
    fun _ _ => ⟨_, _, rfl⟩, fun _ => ⟨_, _, rfl⟩, fun _ => ⟨_, _, rfl⟩, fun _ _ => ⟨_, _, rfl⟩,
    ⟨_, _, rfl⟩, fun _ _ => ⟨_, nearNum_le _ _, rfl⟩, fun _ _ => ⟨_, nearNum_le _ _, rfl⟩,
    fun _ _ => ⟨_, nearNum_le _ _, rfl⟩, fun _ => nearNum_le _ _, nearNum_le _ _,
    nearNum_le _ _⟩

/-- **`dyadicFinite I` satisfies `FiniteSpec`** under the public-parameter facts `n ≥ 1`,
`h_y > 0`, `M > 0`, `v > 0`. -/
theorem dyadicFinite_spec (I : A37Inputs n Sk Tp) (hn : 1 ≤ n) (hhy : 0 < I.hy) (hMr : 0 < I.Mr)
    (hv : 0 < I.v) : (dyadicFinite I).FiniteSpec := by
  have hW := walkPrecision_spec n I.N I.R_pos I.ℓ I.hy I.Mr
    (le_refl (walkPrecision n I.N I.R I.ℓ I.hy I.Mr))
  have hRef := refPrecision_spec n I.Kref I.R_pos I.v hMr
    (le_refl (refPrecision n I.Kref I.R I.v I.Mr))
  have hcoin : ∀ p : ℝ, p ∈ Set.Icc (0 : ℝ) 1 →
      |dyadicProb (30 * n + 4) (nearNum (30 * n + 4) p) - p| ≤ 1 / (2 : ℝ) ^ (30 * n + 4) :=
    fun p hp => dyadicProb_nearNum_err hp _
  refine ⟨hn, hhy, hMr, hv, rfl, rfl, rfl, hW.2, bmEval_spec n _, radialEval_spec n _,
    normEval_spec n _, bmEval_spec n _, radialEval_spec n _, normEval_spec n _,
    accEvalDyadic_spec _, fun y i => roundEvalDyadic_spec I.Mr _ y i, hRef.2, ?_,
    bmEval_spec n _, ?_, fun y i => roundEvalDyadic_spec I.Mr _ y i, ?_,
    hcoin _ ⟨I.lamIn_mem.1, I.lamIn_mem.2⟩, hcoin _ I.rhoComp_mem⟩
  · show 1 / (2 : ℝ) ^ gaussExponent n I.Kref I.R I.v I.Mr * (2 * max 1 I.v) ≤
      1 / (2 : ℝ) ^ refPrecision n I.Kref I.R I.v I.Mr
    exact mul_le_of_clog (le_two_pow_clog _) (by unfold gaussExponent; omega)
  · show |floorDyadic (shatBits n I.Kref I.R I.v I.Mr) √I.v - √I.v| *
        (2 * (4 * √((n : ℝ) * ((KSFinite.gaussPrecision n
          (gaussExponent n I.Kref I.R I.v I.Mr) : ℝ) + 1)))) ≤
      1 / (2 : ℝ) ^ refPrecision n I.Kref I.R I.v I.Mr
    have hB : (0 : ℝ) ≤ 2 * (4 * √((n : ℝ) * ((KSFinite.gaussPrecision n
        (gaussExponent n I.Kref I.R I.v I.Mr) : ℝ) + 1))) := by positivity
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_left (abs_floorDyadic_sub_le _ _) hB).trans ?_
    rw [mul_comm]
    exact mul_le_of_clog (le_two_pow_clog _) (by unfold shatBits; omega)
  · intro t ht
    exact hcoin _ ⟨PurePrivacy1694.weight_nonneg _ _ _ I.one_le_R2 I.s_nonneg
      (by exact_mod_cast ht), PurePrivacy1694.weight_le_one _ _ _ I.one_le_R2⟩

/-- **Lemma A.35 for the dyadic instance**: `‖P^fin_G − P⁰_G‖_TV ≤ 2^{-30n}` on every graph. -/
theorem dyadicFinite_A35 [Fintype Sk] [Nonempty Sk] [Fintype Tp] [Nonempty Tp]
    (I : A37Inputs n Sk Tp) (hn : 1 ≤ n) (hhy : 0 < I.hy) (hMr : 0 < I.Mr) (hv : 0 < I.v) :
    (dyadicFinite I).A35Holds :=
  lemmaA35_of_precision _ (dyadicFinite_spec I hn hhy hMr hv) le_rfl le_rfl le_rfl le_rfl le_rfl

/-- **Existence of a dyadic finite simulation** (Lemma A.35): some finite instance with dyadic
data satisfies `FiniteSpec` and `A35Holds`. -/
theorem exists_dyadic_finite [Fintype Sk] [Nonempty Sk] [Fintype Tp] [Nonempty Tp]
    (I : A37Inputs n Sk Tp) (hn : 1 ≤ n) (hhy : 0 < I.hy) (hMr : 0 < I.Mr) (hv : 0 < I.v) :
    ∃ F : A37Finite I, F.FiniteSpec ∧ F.DyadicData ∧ F.A35Holds :=
  ⟨dyadicFinite I, dyadicFinite_spec I hn hhy hMr hv, dyadicFinite_dyadicData I,
    dyadicFinite_A35 I hn hhy hMr hv⟩

end Dyadic

/-! ## 6. Edge sensitivity of the exact optima (`hV`, `hW` of `a37Law_private`) -/

section OptimumSensitivity

open KS1694ActualUsefulGraph PurePrivacy1694KSScoreSensitivity

private lemma entrywiseL1_nonneg' {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ entrywiseL1 Q :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma optimum_sensitivity' {n : ℕ} (Γ L η : ℝ) (hΓ : 0 ≤ Γ)
    (Q Q' : Matrix (Fin n) (Fin n) ℝ) (hQ : entrywiseL1 (Q - Q') ≤ L)
    (S : Set (Matrix (Fin n) (Fin n) ℝ)) (hS : S ⊆ feasibleSet Γ) (hc : IsCompact S) :
    |optimum S η Q - optimum S η Q'| ≤ Γ * L / n := by
  have hL : 0 ≤ L := (entrywiseL1_nonneg' (Q - Q')).trans hQ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hQQ : Q = Q' := Matrix.ext fun i _ => i.elim0
    rw [hQQ, sub_self, abs_zero]
    positivity
  by_cases hne : S.Nonempty
  · exact optimum_sensitivity_on_subset hn Γ L η hΓ Q Q' hQ S hS _ _
      (optimum_isGreatest S hc hne η Q) (optimum_isGreatest S hc hne η Q')
  · have hempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    unfold optimum
    rw [hempty]
    simp only [Set.image_empty, sub_self, abs_zero]
    positivity

/-- **Optimum sensitivity** ((A.23), proof of Lemma A.25): if the certificate matrices of
edge-adjacent graphs differ by at most `L` in entrywise `ℓ¹` and `Γ ≥ 0`, both exact optima
`V_G = value Γ η Q_G` and `W_G = cappedValue Γ ν η Q_G` have edge sensitivity at most
`guard n (ΓL) = ΓL/n`. -/
theorem optima_edge_sensitivity {n : ℕ} (Γ L : ℚ) (hΓ : 0 ≤ Γ) (η ν : ℝ)
    (Q : KSMain.Graph n → Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ G G', KSMain.EdgeAdjacent G G' → entrywiseL1 (Q G - Q G') ≤ (L : ℝ)) :
    (∀ G G', KSMain.EdgeAdjacent G G' →
      |value (Γ : ℝ) η (Q G) - value (Γ : ℝ) η (Q G')| ≤ ((guard n (Γ * L) : ℚ) : ℝ)) ∧
    (∀ G G', KSMain.EdgeAdjacent G G' →
      |cappedValue (Γ : ℝ) ν η (Q G) - cappedValue (Γ : ℝ) ν η (Q G')| ≤
        ((guard n (Γ * L) : ℚ) : ℝ)) := by
  have hguard : ((guard n (Γ * L) : ℚ) : ℝ) = (Γ : ℝ) * L / n := by
    simp [PurePrivacy1694KSCertifiedDepth.guard]
  have hΓR : (0 : ℝ) ≤ Γ := by exact_mod_cast hΓ
  refine ⟨fun G G' h => ?_, fun G G' h => ?_⟩ <;> rw [hguard]
  · exact optimum_sensitivity' _ _ η hΓR _ _ (hQ G G' h) _ (fun _ hx => hx)
      (feasibleSet_compact _)
  · exact optimum_sensitivity' _ _ η hΓR _ _ (hQ G G' h) _ (fun _ hx => hx.1)
      (cappedFeasibleSet_compact _ _)

/-- **`hV` and `hW` of `a37Law_private`**: with `Δ = ΓL` (A.16), the exact optima
`V_G = value Γ η Q_G`, `W_G = cappedValue Γ ν η Q_G` of (A.23), whose certified lower values are
the `lowerV`, `lowerW` of `A24Spec`, have edge sensitivity at most `guard n Δ`. -/
theorem a37_hV_hW {n : ℕ} {Sk Tp : Type} (I : A37Inputs n Sk Tp) (Γ L : ℚ) (hΔ : I.Δ = Γ * L)
    (hΓ : 0 ≤ Γ) (η ν : ℝ) (Q : KSMain.Graph n → Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ G G', KSMain.EdgeAdjacent G G' → entrywiseL1 (Q G - Q G') ≤ (L : ℝ)) :
    (∀ G G', KSMain.EdgeAdjacent G G' →
      |value (Γ : ℝ) η (Q G) - value (Γ : ℝ) η (Q G')| ≤ ((guard n I.Δ : ℚ) : ℝ)) ∧
    (∀ G G', KSMain.EdgeAdjacent G G' →
      |cappedValue (Γ : ℝ) ν η (Q G) - cappedValue (Γ : ℝ) ν η (Q G')| ≤
        ((guard n I.Δ : ℚ) : ℝ)) := by
  rw [hΔ]
  exact optima_edge_sensitivity Γ L hΓ η ν Q hQ

/-- **`hV`, `hW` for the actual certificate**: with the certificate of Lemma A.25
(`KSGlue.lemmaA25`, whose fifth conclusion is `hedge`), `Γ = ksGamma K η` and `Δ = ΓL`, the
exact optima of (A.23) on `Q_G = certQ … G` have edge sensitivity at most `guard n Δ`. -/
theorem certificate_hV_hW {n : ℕ} {Sk Tp : Type} (I : A37Inputs n Sk Tp) (B ℓ k : ℕ) (t s₀ : ℝ)
    (K L η : ℚ) (hη : 0 < η) (hηK : η ≤ K)
    (hedge : ∀ (n : ℕ) (G G' : KSMain.Graph n), KSMain.EdgeAdjacent G G' →
      entrywiseL1 (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G -
        KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G') ≤ (L : ℝ))
    (hΔ : I.Δ = KSGlue.ksGamma K η * L) (ν : ℝ) :
    (∀ G G' : KSMain.Graph n, KSMain.EdgeAdjacent G G' →
      |value (KSGlue.ksGamma K η : ℝ) η (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G) -
          value (KSGlue.ksGamma K η : ℝ) η (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G')| ≤
        ((guard n I.Δ : ℚ) : ℝ)) ∧
    (∀ G G' : KSMain.Graph n, KSMain.EdgeAdjacent G G' →
      |cappedValue (KSGlue.ksGamma K η : ℝ) ν η
            (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G) -
          cappedValue (KSGlue.ksGamma K η : ℝ) ν η
            (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G')| ≤ ((guard n I.Δ : ℚ) : ℝ)) := by
  have hΓ : 0 ≤ KSGlue.ksGamma K η := by
    unfold KSGlue.ksGamma
    have : 0 < K := hη.trans_le hηK
    positivity
  exact a37_hV_hW I _ L hΔ hΓ η ν _ (hedge n)

end OptimumSensitivity

end

end PurePrivacy1694.KSA37
