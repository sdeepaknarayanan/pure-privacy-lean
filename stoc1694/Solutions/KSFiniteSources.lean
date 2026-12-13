import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Function.Floor

set_option autoImplicit false

/-!
# Finite Gaussian and uniform-ball sources (Lemma A.31)

Submitted paper #1694, "Pure privacy for structured problems in polynomial time",
Lemma A.31 (Finite Gaussian and uniform-ball sources), printed p.241 (proof pp.242–243).
This file proves the mathematical content of that lemma in exact real arithmetic. The bit-work
and random-bit counts, and the rational interval evaluation of `log`, `√`, `cos`, `sin` and of
`w ↦ w^{1/d}` (Lemma A.30), are not treated here. Instead, every finite output is allowed to be
any vector within the paper's evaluation tolerance of the exact real value at the dyadic inputs.

## Representation of the coupling

* The continuous inputs are `w : Fin ⌈d/2⌉ → ℝ × ℝ` with law `inputLaw d`, the product of
  `⌈d/2⌉` copies of the uniform law on `(0,1]²`; the ball source adds one more uniform `W`
  (`ballInputLaw d`).
* `boxMullerVec d w` is the ideal Box–Muller vector in `EuclideanSpace ℝ (Fin d)`. Its law is
  `stdGaussian` (`boxMullerVec_law`), from the two-dimensional law `boxMuller_law`, proved by the
  polar change of variables.
* The finite tape is a family of independent uniform `8q`-bit integers (`tapeLaw`). The coupling
  map `tapeOf q d` rounds `U_j` upward and `V_j` downward; `dyadicU_roundU` and `dyadicV_roundV`
  identify the values with the paper's `2^{-8q} ⌈2^{8q} U_j⌉` and `2^{-8q} ⌊2^{8q} V_j⌋`, and
  `tapeOf_law` shows that the rounded inputs have exactly the law of the finite tape.
* `finiteBoxMuller q d t` is the exact real Box–Muller value at the dyadic inputs of the tape `t`.

## Main results

* `boxMuller_law`, `boxMullerVec_law`: the Box–Muller transform gives standard Gaussians.
* `gaussianSource_error`: Equation (A.44), `P{‖Ĝ − G‖₂ > 2^{-2q}} ≤ d 2^{-2q}`.
* `gaussianSource_norm_le`: the public bound `‖Ĝ‖₂ ≤ 4 √(d (q+1))`, which implies the paper's
  `‖Ĝ‖₂ ≤ 4 d (q+1)` (`gaussianSource_norm_le_paper`).
* `lemmaA31_gaussian`: the Gaussian assertion at `q = k + ⌈log₂(d+1)⌉ + 20`.
* `lemmaA31_variance`: the variance-`v` corollary.
* `ballPoint_law`, `ballInput_law`: the radial formula `r W^{1/d} G/‖G‖₂ ∼ Unif(B^d_2(r))`,
  via the polar decomposition `homeomorphUnitSphereProd` of Lebesgue measure and the radial
  density of `stdGaussian` (`ballUniform` is normalized Lebesgue measure on the closed ball).
* `ballSource_error`: the deterministic and probabilistic error analysis of the ball source.
* `lemmaA31_ball`: the uniform-ball assertion at `q = k + ⌈log₂(d+1)⌉ + ⌈log₂(1+r)⌉ + 20`.

## Conventions

* The continuous `V_j` are also taken uniform on `(0,1]`. At the null point `V_j = 1` the integer
  `roundV` is clamped to `2^{8q} − 1`, so `V̂_j = 1 − 2^{-8q}` there instead of the paper's `1`;
  both values are within `2^{-8q}` of `V_j`, and the law statements are unaffected.
* Finite outputs are arbitrary functions of the tape (`approx`, `ahat`, `Dn`) constrained only by
  the paper's tolerances: `2^{-3q}` per Gaussian coordinate, `0 ≤ Ŵ^{1/d} − â ≤ 2^{-3q}` and
  `‖Ĝ‖₂ ≤ D ≤ ‖Ĝ‖₂ + 2^{-3q}`. The exact choices satisfy these with zero error.
-/

namespace PurePrivacy1694.KSFinite

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

noncomputable section

/-- The continuous uniform law on `(0,1]`. -/
def unitUniform : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure unitUniform := ⟨by simp [unitUniform]⟩

/-- The Box–Muller radius `√(-2 log u)`. -/
def bmRadius (u : ℝ) : ℝ := √(-2 * Real.log u)

/-- The Box–Muller map `(u,v) ↦ √(-2 log u) (cos 2πv, sin 2πv)`. -/
def boxMuller (p : ℝ × ℝ) : ℝ × ℝ :=
  (bmRadius p.1 * cos (2 * π * p.2), bmRadius p.1 * sin (2 * π * p.2))

private lemma measurable_bmRadius : Measurable bmRadius := by
  unfold bmRadius; fun_prop

private lemma measurable_boxMuller : Measurable boxMuller := by
  unfold boxMuller
  have := measurable_bmRadius
  fun_prop

private lemma map_unitUniform_eq {T h h' : ℝ → ℝ} {E : Set ℝ} (hE : MeasurableSet E)
    (hT : Measurable T) (hderiv : ∀ x ∈ E, HasDerivAt h (h' x) x) (hinj : InjOn h E)
    (himage : ∀ s, h '' (s ∩ E) = T ⁻¹' s ∩ Ioo 0 1) :
    unitUniform.map T = (volume.restrict E).withDensity (fun x => ENNReal.ofReal |h' x|) := by
  ext s hs
  rw [Measure.map_apply hT hs, withDensity_apply _ hs, Measure.restrict_restrict hs,
    unitUniform, Measure.restrict_apply (hT hs)]
  have h1 : volume (T ⁻¹' s ∩ Ioc 0 1) = volume (T ⁻¹' s ∩ Ioo 0 1) :=
    measure_congr ((ae_eq_refl _).inter Ioo_ae_eq_Ioc.symm)
  rw [h1, ← himage s]
  have := lintegral_image_eq_lintegral_abs_deriv_mul (hs.inter hE)
    (fun x hx => (hderiv x hx.2).hasDerivWithinAt) (hinj.mono inter_subset_right) (fun _ => 1)
  simpa using this

private lemma hasDerivAt_gaussExp (x : ℝ) :
    HasDerivAt (fun ρ : ℝ => exp (-ρ ^ 2 / 2)) (-(x * exp (-x ^ 2 / 2))) x := by
  have h1 : HasDerivAt (fun ρ : ℝ => -ρ ^ 2 / 2) (-x) x := by
    have h := (hasDerivAt_pow 2 x).const_mul (-1/2 : ℝ)
    have hf : (fun ρ : ℝ => -ρ ^ 2 / 2) = (fun y => (-1/2 : ℝ) * y ^ 2) := by funext y; ring
    rw [hf]; exact h.congr_deriv (by norm_num; ring)
  exact h1.exp.congr_deriv (by ring)

private lemma map_bmRadius :
    unitUniform.map bmRadius = (volume.restrict (Ioi 0)).withDensity
      (fun x => ENNReal.ofReal |-(x * exp (-x ^ 2 / 2))|) := by
  apply map_unitUniform_eq measurableSet_Ioi measurable_bmRadius
    (fun x _ => hasDerivAt_gaussExp x)
  · intro x hx y hy hxy
    have h2 : x ^ 2 = y ^ 2 := by
      have := Real.exp_eq_exp.mp hxy
      linarith
    exact (pow_left_inj₀ (le_of_lt hx) (le_of_lt hy) two_ne_zero).mp h2
  · intro s
    ext u
    simp only [mem_image, mem_inter_iff, mem_Ioi, mem_preimage, mem_Ioo]
    constructor
    · rintro ⟨x, ⟨hxs, hx⟩, rfl⟩
      have hr : bmRadius (exp (-x ^ 2 / 2)) = x := by
        unfold bmRadius
        rw [Real.log_exp]
        have : -2 * (-x ^ 2 / 2) = x ^ 2 := by ring
        rw [this, Real.sqrt_sq hx.le]
      refine ⟨by rwa [hr], exp_pos _, ?_⟩
      rw [← Real.exp_zero]
      apply Real.exp_lt_exp.mpr
      have : 0 < x ^ 2 := by positivity
      linarith
    · rintro ⟨hs, hu0, hu1⟩
      refine ⟨bmRadius u, ⟨hs, ?_⟩, ?_⟩
      · unfold bmRadius
        apply Real.sqrt_pos.mpr
        have := Real.log_neg hu0 hu1
        linarith
      · unfold bmRadius
        have hl : 0 ≤ -2 * Real.log u := by
          have := Real.log_neg hu0 hu1
          linarith
        rw [Real.sq_sqrt hl]
        have : -(-2 * Real.log u) / 2 = Real.log u := by ring
        rw [this, Real.exp_log hu0]

/-- The angle map `v ↦ 2πv - π`. -/
private def angleMap (v : ℝ) : ℝ := 2 * π * v - π

private lemma map_angleMap :
    unitUniform.map angleMap = (volume.restrict (Ioo (-π) π)).withDensity
      (fun _ => ENNReal.ofReal |1 / (2 * π)|) := by
  have hπ : 0 < π := Real.pi_pos
  apply map_unitUniform_eq (h := fun θ => (θ + π) / (2 * π)) measurableSet_Ioo
    (by unfold angleMap; fun_prop)
  · intro x _
    have := ((hasDerivAt_id x).add_const π).div_const (2 * π)
    simpa using this
  · intro x _ y _ hxy
    simp only at hxy
    have h2 : (x + π) / (2 * π) * (2 * π) = (y + π) / (2 * π) * (2 * π) := by rw [hxy]
    field_simp at h2
    linarith
  · intro s
    ext v
    simp only [mem_image, mem_inter_iff, mem_Ioo, mem_preimage, angleMap]
    constructor
    · rintro ⟨x, ⟨hxs, hx1, hx2⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · have : 2 * π * ((x + π) / (2 * π)) - π = x := by field_simp; ring
        rwa [this]
      · apply div_pos <;> linarith
      · rw [div_lt_one (by linarith)]; linarith
    · rintro ⟨hs, hv0, hv1⟩
      refine ⟨2 * π * v - π, ⟨hs, ?_, ?_⟩, ?_⟩
      · nlinarith
      · nlinarith
      · field_simp; ring

private lemma gauss_density_polar (p : ℝ × ℝ) (hp : p ∈ polarCoord.target) :
    ENNReal.ofReal |-(p.1 * exp (-p.1 ^ 2 / 2))| * ENNReal.ofReal |1 / (2 * π)| =
      ENNReal.ofReal p.1 * (gaussianPDF 0 1 (polarCoord.symm p).1 *
        gaussianPDF 0 1 (polarCoord.symm p).2) := by
  have hρ : 0 < p.1 := hp.1
  have hπ : 0 < π := Real.pi_pos
  simp only [gaussianPDF, polarCoord_symm_apply]
  rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul hρ.le]
  congr 1
  rw [abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  have hs : (√(2 * π))⁻¹ * (√(2 * π))⁻¹ = 1 / (2 * π) := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity), one_div]
  have he : rexp (-(p.1 * cos p.2) ^ 2 / 2) * rexp (-(p.1 * sin p.2) ^ 2 / 2) =
      rexp (-p.1 ^ 2 / 2) := by
    rw [← Real.exp_add]
    congr 1
    have := Real.cos_sq_add_sin_sq p.2
    linear_combination (-p.1 ^ 2 / 2) * this
  calc p.1 * rexp (-p.1 ^ 2 / 2) * (1 / (2 * π))
      = p.1 * (((√(2 * π))⁻¹ * (√(2 * π))⁻¹) *
          (rexp (-(p.1 * cos p.2) ^ 2 / 2) * rexp (-(p.1 * sin p.2) ^ 2 / 2))) := by
        rw [hs, he]; ring
    _ = _ := by ring

private lemma map_polar_eq_gauss :
    (((volume.restrict (Ioi 0)).withDensity
      (fun x => ENNReal.ofReal |-(x * exp (-x ^ 2 / 2))|)).prod
      ((volume.restrict (Ioo (-π) π)).withDensity
      (fun _ => ENNReal.ofReal |1 / (2 * π)|))).map polarCoord.symm =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have hm1 : Measurable (fun x : ℝ => ENNReal.ofReal |-(x * exp (-x ^ 2 / 2))|) := by fun_prop
  have hm2 : Measurable (fun _ : ℝ => ENNReal.ofReal |1 / (2 * π)|) := measurable_const
  rw [prod_withDensity hm1 hm2, Measure.prod_restrict, ← Measure.volume_eq_prod,
    gaussianReal_of_var_ne_zero _ one_ne_zero,
    prod_withDensity (measurable_gaussianPDF 0 1) (measurable_gaussianPDF 0 1),
    ← Measure.volume_eq_prod]
  ext s hs
  have hpm : Measurable polarCoord.symm := continuous_polarCoord_symm.measurable
  have hT : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) := measurableSet_Ioi.prod measurableSet_Ioo
  rw [Measure.map_apply hpm hs, withDensity_apply _ (hpm hs), withDensity_apply _ hs,
    Measure.restrict_restrict (hpm hs), ← lintegral_indicator hs, ← lintegral_comp_polarCoord_symm,
    polarCoord_target, ← lintegral_indicator ((hpm hs).inter hT), ← lintegral_indicator hT]
  apply lintegral_congr
  intro p
  by_cases hp : p ∈ polarCoord.target
  · have hp' : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π := hp
    by_cases hps : polarCoord.symm p ∈ s
    · simp only [indicator, mem_inter_iff, mem_preimage, hps, hp', and_self, if_true,
        smul_eq_mul]
      exact gauss_density_polar p hp
    · rw [indicator_of_notMem (fun h => hps h.1), indicator_of_mem hp', indicator_of_notMem hps,
        smul_zero]
  · have hp' : p ∉ Ioi (0 : ℝ) ×ˢ Ioo (-π) π := hp
    simp [indicator, hp']

/-- Box–Muller: if `U, V` are independent and uniform on `(0,1]`, then
`√(-2 log U) (cos 2πV, sin 2πV)` is a pair of independent standard Gaussians. -/
theorem boxMuller_law :
    (unitUniform.prod unitUniform).map boxMuller = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have hfac : boxMuller = (fun p : ℝ × ℝ => -p) ∘ polarCoord.symm ∘ Prod.map bmRadius angleMap := by
    funext p
    simp only [boxMuller, Function.comp, Prod.map, polarCoord_symm_apply, angleMap,
      Real.cos_sub_pi, Real.sin_sub_pi, Prod.neg_mk, mul_neg, neg_neg]
  have hpm : Measurable polarCoord.symm := continuous_polarCoord_symm.measurable
  have hang : Measurable angleMap := by unfold angleMap; fun_prop
  rw [hfac, ← Measure.map_map (by fun_prop) (hpm.comp (measurable_bmRadius.prodMap hang)),
    ← Measure.map_map hpm (measurable_bmRadius.prodMap hang),
    ← Measure.map_prod_map _ _ measurable_bmRadius hang, map_bmRadius, map_angleMap,
    map_polar_eq_gauss]
  have hneg : (fun p : ℝ × ℝ => -p) = Prod.map (fun x : ℝ => -x) (fun x : ℝ => -x) := by
    funext p; rfl
  rw [hneg, ← Measure.map_prod_map _ _ measurable_neg measurable_neg, gaussianReal_map_neg,
    neg_zero]

/-! ### The `d`-dimensional Box–Muller vector -/

/-- The number `⌈d/2⌉` of Box–Muller pairs. -/
abbrev numPairs (d : ℕ) : ℕ := (d + 1) / 2

/-- The pair feeding the zero-based coordinate `i`, namely `⌊i/2⌋`. -/
def pairIdx (d : ℕ) (i : Fin d) : Fin (numPairs d) :=
  ⟨(i : ℕ) / 2, by show (i : ℕ) / 2 < (d + 1) / 2; omega⟩

/-- Coordinates `2j` and `2j+1` (zero-based) are the two components of pair `j`; the last
component is discarded when `d` is odd. -/
def pairsToVec (d : ℕ) (z : Fin (numPairs d) → ℝ × ℝ) : Fin d → ℝ :=
  fun i => if (i : ℕ) % 2 = 0 then (z (pairIdx d i)).1 else (z (pairIdx d i)).2

private lemma measurable_pairsToVec (d : ℕ) : Measurable (pairsToVec d) := by
  apply measurable_pi_lambda
  intro i
  unfold pairsToVec
  split_ifs
  · exact measurable_fst.comp (measurable_pi_apply _)
  · exact measurable_snd.comp (measurable_pi_apply _)

private lemma prod_range_two_mul (c : ℕ → ℝ≥0∞) (m : ℕ) :
    ∏ n ∈ Finset.range (2 * m), c n = ∏ j ∈ Finset.range m, (c (2 * j) * c (2 * j + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
      ih, Finset.prod_range_succ, mul_assoc]

/-- Reading `⌈d/2⌉` independent pairs of `μ`-variables as a vector gives `d` independent
`μ`-variables. -/
theorem pairsToVec_law (d : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (Measure.pi (fun _ : Fin (numPairs d) => μ.prod μ)).map (pairsToVec d) =
      Measure.pi (fun _ : Fin d => μ) := by
  classical
  symm
  apply Measure.pi_eq
  intro s hs
  let sN : ℕ → Set ℝ := fun n => if h : n < d then s ⟨n, h⟩ else univ
  have hsN : ∀ i : Fin d, s i = sN i := fun i => by simp [sN, i.isLt]
  have hsNm : ∀ n, MeasurableSet (sN n) := fun n => by
    by_cases h : n < d
    · simp only [sN, dif_pos h]; exact hs _
    · simp only [sN, dif_neg h]; exact MeasurableSet.univ
  have hpre : pairsToVec d ⁻¹' (univ.pi s) =
      univ.pi (fun j : Fin (numPairs d) => sN (2 * j) ×ˢ sN (2 * j + 1)) := by
    ext z
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h j
      constructor
      · by_cases hj : 2 * (j : ℕ) < d
        · have := h ⟨2 * j, hj⟩
          have hidx : pairIdx d ⟨2 * j, hj⟩ = j := Fin.ext (by simp [pairIdx])
          rw [hsN] at this
          simpa [pairsToVec, hidx] using this
        · simp [sN, hj]
      · by_cases hj : 2 * (j : ℕ) + 1 < d
        · have := h ⟨2 * j + 1, hj⟩
          have hidx : pairIdx d ⟨2 * j + 1, hj⟩ = j := Fin.ext (by simp [pairIdx]; omega)
          rw [hsN] at this
          have hmod : (2 * (j : ℕ) + 1) % 2 ≠ 0 := by omega
          simpa [pairsToVec, hidx, hmod] using this
        · simp [sN, hj]
    · intro h i
      rw [hsN]
      by_cases hi : (i : ℕ) % 2 = 0
      · have heq : (i : ℕ) = 2 * (pairIdx d i : ℕ) := by simp [pairIdx]; omega
        simp only [pairsToVec, if_pos hi]
        rw [heq]; exact (h _).1
      · have heq : (i : ℕ) = 2 * (pairIdx d i : ℕ) + 1 := by simp [pairIdx]; omega
        simp only [pairsToVec, if_neg hi]
        rw [heq]; exact (h _).2
  rw [Measure.map_apply (measurable_pairsToVec d) (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
  simp_rw [Measure.prod_prod]
  have h1 : ∏ i : Fin d, μ (s i) = ∏ n ∈ Finset.range d, μ (sN n) := by
    rw [← Fin.prod_univ_eq_prod_range (fun n => μ (sN n)) d]
    exact Finset.prod_congr rfl (fun i _ => by rw [hsN])
  have h2 : ∏ n ∈ Finset.range d, μ (sN n) = ∏ n ∈ Finset.range (2 * numPairs d), μ (sN n) := by
    apply Finset.prod_subset
    · intro n hn
      simp only [Finset.mem_range, numPairs] at hn ⊢
      omega
    · intro n _ hn
      simp only [Finset.mem_range] at hn
      simp [sN, hn]
  rw [h1, h2, prod_range_two_mul (fun n => μ (sN n)),
    ← Fin.prod_univ_eq_prod_range (fun j => μ (sN (2 * j)) * μ (sN (2 * j + 1)))]

/-- The law of one continuous Box–Muller input pair `(U_j, V_j)`. -/
def pairLaw : Measure (ℝ × ℝ) := unitUniform.prod unitUniform

instance : IsProbabilityMeasure pairLaw := by unfold pairLaw; infer_instance

/-- The law of the continuous inputs: `⌈d/2⌉` independent pairs, each uniform on `(0,1]²`. -/
def inputLaw (d : ℕ) : Measure (Fin (numPairs d) → ℝ × ℝ) := Measure.pi (fun _ => pairLaw)

instance (d : ℕ) : IsProbabilityMeasure (inputLaw d) := by unfold inputLaw; infer_instance

/-- The ideal `d`-dimensional Box–Muller vector built from `⌈d/2⌉` input pairs. -/
def boxMullerVec (d : ℕ) (w : Fin (numPairs d) → ℝ × ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (pairsToVec d (fun j => boxMuller (w j)))

private lemma measurable_boxMullerPairs (d : ℕ) :
    Measurable (fun (w : Fin (numPairs d) → ℝ × ℝ) j => boxMuller (w j)) :=
  measurable_pi_lambda _ (fun j => measurable_boxMuller.comp (measurable_pi_apply j))

private lemma measurable_boxMullerVec (d : ℕ) : Measurable (boxMullerVec d) :=
  (WithLp.measurable_toLp 2 _).comp ((measurable_pairsToVec d).comp (measurable_boxMullerPairs d))

/-- The ideal Box–Muller vector of `⌈d/2⌉` independent uniform pairs is a standard Gaussian vector
`N(0, I_d)`. -/
theorem boxMullerVec_law (d : ℕ) :
    (inputLaw d).map (boxMullerVec d) = stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have hfac : boxMullerVec d =
      WithLp.toLp 2 ∘ pairsToVec d ∘ (fun (w : Fin (numPairs d) → ℝ × ℝ) j => boxMuller (w j)) :=
    rfl
  rw [hfac, ← Measure.map_map (WithLp.measurable_toLp 2 _)
      ((measurable_pairsToVec d).comp (measurable_boxMullerPairs d)),
    ← Measure.map_map (measurable_pairsToVec d) (measurable_boxMullerPairs d), inputLaw,
    Measure.pi_map_pi (fun _ => measurable_boxMuller.aemeasurable)]
  simp_rw [pairLaw, boxMuller_law]
  rw [pairsToVec_law, map_pi_eq_stdGaussian]

/-! ### Dyadic inputs and their coupling with the continuous inputs -/

/-- The grid size `2^{8q}` of the `8q`-bit dyadic uniforms. -/
abbrev gridSize (q : ℕ) : ℕ := 2 ^ (8 * q)

private lemma gridSize_pos (q : ℕ) : 0 < gridSize q := by positivity

instance (q : ℕ) : NeZero (gridSize q) := ⟨(gridSize_pos q).ne'⟩

private lemma gridSize_cast (q : ℕ) : (gridSize q : ℝ) = ((2 : ℝ) ^ q) ^ 8 := by
  rw [gridSize, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm]

/-- The dyadic value `(a+1)/2^{8q} ∈ (0,1]` read from an `8q`-bit integer `a`. -/
def dyadicU (q : ℕ) (a : Fin (gridSize q)) : ℝ := ((a : ℕ) + 1 : ℝ) / (gridSize q : ℝ)

/-- The dyadic value `b/2^{8q} ∈ [0,1)` read from an `8q`-bit integer `b`. -/
def dyadicV (q : ℕ) (b : Fin (gridSize q)) : ℝ := (b : ℕ) / (gridSize q : ℝ)

/-- The integer whose dyadic value is the upward rounding `2^{-8q} ⌈2^{8q} u⌉` (for `u ∈ (0,1]`). -/
def roundU (q : ℕ) (u : ℝ) : Fin (gridSize q) :=
  ⟨min (⌈(gridSize q : ℝ) * u⌉₊ - 1) (gridSize q - 1), by have := gridSize_pos q; omega⟩

/-- The integer whose dyadic value is the downward rounding `2^{-8q} ⌊2^{8q} v⌋`
(for `v ∈ [0,1)`). -/
def roundV (q : ℕ) (v : ℝ) : Fin (gridSize q) :=
  ⟨min ⌊(gridSize q : ℝ) * v⌋₊ (gridSize q - 1), by have := gridSize_pos q; omega⟩

private lemma measurable_roundU (q : ℕ) : Measurable (roundU q) := by
  have : roundU q = (fun n : ℕ => (⟨min (n - 1) (gridSize q - 1),
      by have := gridSize_pos q; omega⟩ : Fin (gridSize q))) ∘
      (fun u : ℝ => ⌈(gridSize q : ℝ) * u⌉₊) := rfl
  rw [this]
  exact measurable_from_nat.comp (Measurable.nat_ceil (measurable_const_mul _))

private lemma measurable_roundV (q : ℕ) : Measurable (roundV q) := by
  have : roundV q = (fun n : ℕ => (⟨min n (gridSize q - 1),
      by have := gridSize_pos q; omega⟩ : Fin (gridSize q))) ∘
      (fun v : ℝ => ⌊(gridSize q : ℝ) * v⌋₊) := rfl
  rw [this]
  exact measurable_from_nat.comp (Measurable.nat_floor (measurable_const_mul _))

private lemma ceil_bounds (q : ℕ) {u : ℝ} (hu : u ∈ Ioc 0 1) :
    1 ≤ ⌈(gridSize q : ℝ) * u⌉₊ ∧ ⌈(gridSize q : ℝ) * u⌉₊ ≤ gridSize q := by
  have hN : (0 : ℝ) < gridSize q := by exact_mod_cast gridSize_pos q
  constructor
  · exact Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (by
      have := hu.1; positivity)))
  · apply Nat.ceil_le.mpr
    calc (gridSize q : ℝ) * u ≤ (gridSize q : ℝ) * 1 := by gcongr; exact hu.2
      _ = _ := mul_one _

/-- On `(0,1]`, the dyadic value of `roundU q u` is the paper's `Û = 2^{-8q} ⌈2^{8q} u⌉`. -/
theorem dyadicU_roundU (q : ℕ) {u : ℝ} (hu : u ∈ Ioc 0 1) :
    dyadicU q (roundU q u) = (⌈(gridSize q : ℝ) * u⌉₊ : ℝ) / gridSize q := by
  obtain ⟨h1, h2⟩ := ceil_bounds q hu
  have hmin : min (⌈(gridSize q : ℝ) * u⌉₊ - 1) (gridSize q - 1) = ⌈(gridSize q : ℝ) * u⌉₊ - 1 :=
    min_eq_left (by omega)
  simp only [dyadicU, roundU, hmin]
  rw [← Nat.cast_add_one, Nat.sub_add_cancel h1]

/-- On `[0,1)`, the dyadic value of `roundV q v` is the paper's `V̂ = 2^{-8q} ⌊2^{8q} v⌋`. -/
theorem dyadicV_roundV (q : ℕ) {v : ℝ} (hv : v ∈ Ico 0 1) :
    dyadicV q (roundV q v) = (⌊(gridSize q : ℝ) * v⌋₊ : ℝ) / gridSize q := by
  have hN : (0 : ℝ) < gridSize q := by exact_mod_cast gridSize_pos q
  have hlt : ⌊(gridSize q : ℝ) * v⌋₊ < gridSize q := by
    apply (Nat.floor_lt (by have := hv.1; positivity)).mpr
    calc (gridSize q : ℝ) * v < (gridSize q : ℝ) * 1 := by gcongr; exact hv.2
      _ = _ := mul_one _
  have hmin : min ⌊(gridSize q : ℝ) * v⌋₊ (gridSize q - 1) = ⌊(gridSize q : ℝ) * v⌋₊ :=
    min_eq_left (by omega)
  simp only [dyadicV, roundV, hmin]

private lemma roundU_bounds (q : ℕ) {u : ℝ} (hu : u ∈ Ioc 0 1) :
    u ≤ dyadicU q (roundU q u) ∧ dyadicU q (roundU q u) ≤ u + 1 / (gridSize q : ℝ) ∧
      dyadicU q (roundU q u) ≤ 1 := by
  have hN : (0 : ℝ) < gridSize q := by exact_mod_cast gridSize_pos q
  rw [dyadicU_roundU q hu]
  obtain ⟨_, h2⟩ := ceil_bounds q hu
  have hc1 := Nat.le_ceil ((gridSize q : ℝ) * u)
  have hc2 := Nat.ceil_lt_add_one (show 0 ≤ (gridSize q : ℝ) * u by have := hu.1; positivity)
  have hc3 : (⌈(gridSize q : ℝ) * u⌉₊ : ℝ) ≤ gridSize q := by exact_mod_cast h2
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hN]; linarith
  · rw [div_le_iff₀ hN, add_mul, one_div_mul_cancel hN.ne']; linarith
  · rw [div_le_one hN]; exact hc3

private lemma roundV_bounds (q : ℕ) {v : ℝ} (hv : v ∈ Icc 0 1) :
    |dyadicV q (roundV q v) - v| ≤ 1 / (gridSize q : ℝ) := by
  have hN : (0 : ℝ) < gridSize q := by exact_mod_cast gridSize_pos q
  have hNv : 0 ≤ (gridSize q : ℝ) * v := by have := hv.1; positivity
  have key : ∀ x : ℝ, x / gridSize q - v = (x - gridSize q * v) / gridSize q := fun x => by
    rw [sub_div, mul_div_cancel_left₀ _ hN.ne']
  simp only [dyadicV, roundV]
  have hf1 := Nat.floor_le hNv
  have hf2 := Nat.lt_floor_add_one ((gridSize q : ℝ) * v)
  by_cases hc : ⌊(gridSize q : ℝ) * v⌋₊ ≤ gridSize q - 1
  · rw [min_eq_left hc, key, abs_div, abs_of_pos hN, div_le_div_iff_of_pos_right hN, abs_le]
    constructor <;> linarith
  · rw [not_le] at hc
    have hNpos := gridSize_pos q
    have hcast : ((gridSize q - 1 : ℕ) : ℝ) = (gridSize q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hv1 : v = 1 := by
      apply le_antisymm hv.2
      have : (gridSize q : ℝ) ≤ ⌊(gridSize q : ℝ) * v⌋₊ := by
        exact_mod_cast (by omega : gridSize q ≤ _)
      have h3 : (gridSize q : ℝ) * 1 ≤ (gridSize q : ℝ) * v := by linarith
      exact le_of_mul_le_mul_left h3 hN
    rw [min_eq_right hc.le, hcast, key, abs_div, abs_of_pos hN, div_le_div_iff_of_pos_right hN,
      abs_le, hv1]
    constructor <;> linarith

private lemma dyadicU_bounds (q : ℕ) (a : Fin (gridSize q)) :
    1 / (gridSize q : ℝ) ≤ dyadicU q a ∧ dyadicU q a ≤ 1 := by
  have hN : (0 : ℝ) < gridSize q := by exact_mod_cast gridSize_pos q
  have ha : ((a : ℕ) : ℝ) + 1 ≤ gridSize q := by exact_mod_cast a.isLt
  unfold dyadicU
  constructor
  · apply div_le_div_of_nonneg_right _ hN.le; have : (0 : ℝ) ≤ (a : ℕ) := Nat.cast_nonneg _; linarith
  · rw [div_le_one hN]; exact ha

private lemma volume_sandwich {S : Set ℝ} {α β : ℝ} (h1 : Ioo α β ⊆ S) (h2 : S ⊆ Icc α β) :
    volume S = ENNReal.ofReal (β - α) :=
  le_antisymm ((measure_mono h2).trans Real.volume_Icc.le)
    (Real.volume_Ioo.symm.le.trans (measure_mono h1))

private lemma ofReal_step (q : ℕ) (a : ℕ) :
    ENNReal.ofReal (((a : ℝ) + 1) / gridSize q - (a : ℝ) / gridSize q) =
      ((gridSize q : ℕ) : ℝ≥0∞)⁻¹ := by
  have hN : (0 : ℝ) < gridSize q := by exact_mod_cast gridSize_pos q
  have : ((a : ℝ) + 1) / gridSize q - (a : ℝ) / gridSize q = ((gridSize q : ℕ) : ℝ)⁻¹ := by
    field_simp; ring
  rw [this, ENNReal.ofReal_inv_of_pos hN, ENNReal.ofReal_natCast]

/-- The uniform law on `Fin N`. -/
def unifFin (N : ℕ) [NeZero N] : Measure (Fin N) := (PMF.uniformOfFintype (Fin N)).toMeasure

instance (N : ℕ) [NeZero N] : IsProbabilityMeasure (unifFin N) := by
  unfold unifFin; infer_instance

private lemma unifFin_singleton (N : ℕ) [NeZero N] (a : Fin N) :
    unifFin N {a} = (N : ℝ≥0∞)⁻¹ := by
  rw [unifFin, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
    PMF.uniformOfFintype_apply, Fintype.card_fin]

private lemma map_roundU (q : ℕ) : unitUniform.map (roundU q) = unifFin (gridSize q) := by
  have hN : (0 : ℝ) < gridSize q := by exact_mod_cast gridSize_pos q
  apply Measure.ext_iff_singleton.mpr
  intro a
  rw [unifFin_singleton, Measure.map_apply (measurable_roundU q) (measurableSet_singleton a),
    unitUniform, Measure.restrict_apply ((measurable_roundU q) (measurableSet_singleton a)),
    ← ofReal_step q a]
  have ha : ((a : ℕ) : ℝ) + 1 ≤ gridSize q := by exact_mod_cast a.isLt
  apply volume_sandwich
  · intro u hu
    have hu0 : 0 < u := lt_of_le_of_lt (by positivity) hu.1
    have hu1 : u ≤ 1 := hu.2.le.trans ((div_le_one hN).mpr ha)
    refine ⟨?_, hu0, hu1⟩
    simp only [mem_preimage, mem_singleton_iff]
    apply Fin.ext
    have hceil : ⌈(gridSize q : ℝ) * u⌉₊ = (a : ℕ) + 1 := by
      rw [Nat.ceil_eq_iff (by omega)]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      constructor
      · have := hu.1; rw [div_lt_iff₀ hN] at this; linarith
      · have := hu.2.le; rw [le_div_iff₀ hN] at this; linarith
    simp only [roundU, hceil, Nat.add_sub_cancel]
    exact min_eq_left (by have := a.isLt; omega)
  · rintro u ⟨hpre, hu⟩
    simp only [mem_preimage, mem_singleton_iff] at hpre
    obtain ⟨h1, h2⟩ := ceil_bounds q hu
    have hval : ⌈(gridSize q : ℝ) * u⌉₊ - 1 = (a : ℕ) := by
      have := congrArg Fin.val hpre
      simp only [roundU] at this
      rw [min_eq_left (by omega)] at this
      exact this
    have hceil : (⌈(gridSize q : ℝ) * u⌉₊ : ℝ) = (a : ℕ) + 1 := by
      have : ⌈(gridSize q : ℝ) * u⌉₊ = (a : ℕ) + 1 := by omega
      exact_mod_cast this
    have hc1 := Nat.le_ceil ((gridSize q : ℝ) * u)
    have hc2 := Nat.ceil_lt_add_one (show 0 ≤ (gridSize q : ℝ) * u by have := hu.1; positivity)
    constructor
    · rw [div_le_iff₀ hN]; linarith
    · rw [le_div_iff₀ hN]; linarith

private lemma map_roundV (q : ℕ) : unitUniform.map (roundV q) = unifFin (gridSize q) := by
  have hN : (0 : ℝ) < gridSize q := by exact_mod_cast gridSize_pos q
  apply Measure.ext_iff_singleton.mpr
  intro b
  rw [unifFin_singleton, Measure.map_apply (measurable_roundV q) (measurableSet_singleton b),
    unitUniform, Measure.restrict_apply ((measurable_roundV q) (measurableSet_singleton b)),
    ← ofReal_step q b]
  have hb : ((b : ℕ) : ℝ) + 1 ≤ gridSize q := by exact_mod_cast b.isLt
  apply volume_sandwich
  · intro v hv
    have hv0 : 0 < v := lt_of_le_of_lt (by positivity) hv.1
    have hv1 : v ≤ 1 := hv.2.le.trans ((div_le_one hN).mpr hb)
    refine ⟨?_, hv0, hv1⟩
    simp only [mem_preimage, mem_singleton_iff]
    apply Fin.ext
    have hfloor : ⌊(gridSize q : ℝ) * v⌋₊ = (b : ℕ) := by
      rw [Nat.floor_eq_iff (by positivity)]
      constructor
      · have := hv.1; rw [div_lt_iff₀ hN] at this; linarith
      · have := hv.2; rw [lt_div_iff₀ hN] at this; linarith
    simp only [roundV, hfloor]
    exact min_eq_left (by have := b.isLt; omega)
  · rintro v ⟨hpre, hv⟩
    simp only [mem_preimage, mem_singleton_iff] at hpre
    have hval := congrArg Fin.val hpre
    simp only [roundV] at hval
    have hNv : 0 ≤ (gridSize q : ℝ) * v := by have := hv.1; positivity
    have hf1 := Nat.floor_le hNv
    have hf2 := Nat.lt_floor_add_one ((gridSize q : ℝ) * v)
    have hbf : (b : ℕ) ≤ ⌊(gridSize q : ℝ) * v⌋₊ := by rw [← hval]; exact min_le_left _ _
    have hbf' : ((b : ℕ) : ℝ) ≤ ⌊(gridSize q : ℝ) * v⌋₊ := by exact_mod_cast hbf
    constructor
    · rw [div_le_iff₀ hN]; linarith
    · by_cases hc : ⌊(gridSize q : ℝ) * v⌋₊ ≤ gridSize q - 1
      · rw [min_eq_left hc] at hval
        have : ((b : ℕ) : ℝ) = ⌊(gridSize q : ℝ) * v⌋₊ := by rw [hval]
        rw [le_div_iff₀ hN]; linarith
      · rw [not_le] at hc
        rw [min_eq_right hc.le] at hval
        have hb1 : (b : ℕ) + 1 = gridSize q := by have := gridSize_pos q; omega
        have : ((b : ℕ) : ℝ) + 1 = gridSize q := by exact_mod_cast hb1
        rw [this, div_self hN.ne']
        exact hv.2

/-- The finite random tape: one pair of independent uniform `8q`-bit integers per Box–Muller pair. -/
def tapeLaw (q d : ℕ) : Measure (Fin (numPairs d) → Fin (gridSize q) × Fin (gridSize q)) :=
  Measure.pi (fun _ => (unifFin (gridSize q)).prod (unifFin (gridSize q)))

/-- The coupling map: the tape obtained by rounding the continuous inputs, `Û_j` upward and `V̂_j`
downward. -/
def tapeOf (q d : ℕ) (w : Fin (numPairs d) → ℝ × ℝ) :
    Fin (numPairs d) → Fin (gridSize q) × Fin (gridSize q) :=
  fun j => (roundU q (w j).1, roundV q (w j).2)

/-- The rounded continuous inputs have exactly the law of the finite random tape, so
`(tapeOf q d w, w)` couples the tape with the continuous inputs. -/
theorem tapeOf_law (q d : ℕ) : (inputLaw d).map (tapeOf q d) = tapeLaw q d := by
  have hfac : tapeOf q d = fun w j => Prod.map (roundU q) (roundV q) (w j) := rfl
  rw [hfac, inputLaw, Measure.pi_map_pi
    (fun _ => ((measurable_roundU q).prodMap (measurable_roundV q)).aemeasurable)]
  simp_rw [pairLaw, ← Measure.map_prod_map _ _ (measurable_roundU q) (measurable_roundV q),
    map_roundU, map_roundV]
  rfl

/-! ### Deterministic error analysis of the Gaussian source -/

/-- The finite Box–Muller vector: the exact real Box–Muller value at the dyadic inputs read from
the tape (the rational interval evaluation of Lemma A.30 is not modelled here). -/
def finiteBoxMuller (q d : ℕ) (t : Fin (numPairs d) → Fin (gridSize q) × Fin (gridSize q)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (pairsToVec d (fun j => boxMuller (dyadicU q (t j).1, dyadicV q (t j).2)))

private lemma sqrt_sub_sqrt_le {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) : √a - √b ≤ √(a - b) := by
  have h1 : √a ≤ √b + √(a - b) := by
    rw [Real.sqrt_le_left (by positivity)]
    have e1 := Real.sq_sqrt hb
    have e2 := Real.sq_sqrt (sub_nonneg.mpr hab)
    nlinarith [mul_nonneg (Real.sqrt_nonneg b) (Real.sqrt_nonneg (a - b))]
  linarith

private lemma sqrt_sixteen : √(16 : ℝ) = 4 := by
  rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private lemma coord_error {t R R' c c' : ℝ} (ht : 2 ≤ t) (hR : 0 ≤ R) (hRt : R ≤ 2 * t)
    (hRR : |R' - R| ≤ (3 / 2) / t ^ 3) (hc' : |c'| ≤ 1) (hcc : |c' - c| ≤ 2 * π / t ^ 8) :
    |R' * c' - R * c| ≤ 3 / t ^ 3 := by
  have ht0 : 0 < t := by linarith
  have h1 : R' * c' - R * c = (R' - R) * c' + R * (c' - c) := by ring
  rw [h1]
  have h2 : |(R' - R) * c'| ≤ (3 / 2) / t ^ 3 := by
    rw [abs_mul]
    calc |R' - R| * |c'| ≤ (3 / 2) / t ^ 3 * 1 :=
          mul_le_mul hRR hc' (abs_nonneg _) (by positivity)
      _ = _ := mul_one _
  have h3 : |R * (c' - c)| ≤ (3 / 2) / t ^ 3 := by
    rw [abs_mul, abs_of_nonneg hR]
    have h16 : (16 : ℝ) ≤ t ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) ht 4
      norm_num at this
      linarith
    calc R * |c' - c| ≤ (2 * t) * (2 * π / t ^ 8) :=
          mul_le_mul hRt hcc (abs_nonneg _) (by positivity)
      _ = (4 * π / t ^ 4) * (1 / t ^ 3) := by field_simp; ring
      _ ≤ (3 / 2) * (1 / t ^ 3) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_iff₀ (by positivity)]
          nlinarith [Real.pi_le_four]
      _ = (3 / 2) / t ^ 3 := by ring
  calc |(R' - R) * c' + R * (c' - c)| ≤ |(R' - R) * c'| + |R * (c' - c)| := abs_add_le _ _
    _ ≤ (3 / 2) / t ^ 3 + (3 / 2) / t ^ 3 := add_le_add h2 h3
    _ = 3 / t ^ 3 := by ring

/-- One Box–Muller pair: if `u ≥ t^{-2}`, the upward rounding `û` of `u` is within `t^{-8}` and
`v̂` is within `t^{-8}` of `v`, then both coordinates move by at most `3 t^{-3}`. -/
private lemma pair_error {t u v uh vh : ℝ} (ht : 2 ≤ t)
    (hlow : 1 / t ^ 2 ≤ u) (hu1 : u ≤ uh) (huh : uh ≤ u + 1 / t ^ 8) (huh1 : uh ≤ 1)
    (hv : |vh - v| ≤ 1 / t ^ 8) :
    |(boxMuller (uh, vh)).1 - (boxMuller (u, v)).1| ≤ 3 / t ^ 3 ∧
      |(boxMuller (uh, vh)).2 - (boxMuller (u, v)).2| ≤ 3 / t ^ 3 := by
  have ht0 : 0 < t := by linarith
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hlow
  have huh0 : 0 < uh := lt_of_lt_of_le hu0 hu1
  have hL1 : Real.log uh - Real.log u ≤ 1 / t ^ 6 := by
    rw [← Real.log_div huh0.ne' hu0.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos huh0 hu0)
    have h2 : uh / u - 1 ≤ 1 / t ^ 6 := by
      rw [div_sub_one hu0.ne', div_le_iff₀ hu0]
      calc uh - u ≤ 1 / t ^ 8 := by linarith
        _ = 1 / t ^ 6 * (1 / t ^ 2) := by field_simp
        _ ≤ 1 / t ^ 6 * u := by gcongr
    linarith
  have hloguh : Real.log uh ≤ 0 := Real.log_nonpos huh0.le huh1
  have hlogle : Real.log u ≤ Real.log uh := Real.log_le_log hu0 hu1
  have hRR : |bmRadius uh - bmRadius u| ≤ (3 / 2) / t ^ 3 := by
    unfold bmRadius
    have hb : 0 ≤ -2 * Real.log uh := by linarith
    have hab : -2 * Real.log uh ≤ -2 * Real.log u := by linarith
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hab))]
    calc √(-2 * Real.log u) - √(-2 * Real.log uh) ≤ √(-2 * Real.log u - -2 * Real.log uh) :=
          sqrt_sub_sqrt_le hb hab
      _ ≤ (3 / 2) / t ^ 3 := by
          rw [Real.sqrt_le_left (by positivity)]
          have e : (3 / 2 / t ^ 3) ^ 2 = (9 / 4) * (1 / t ^ 6) := by field_simp; ring
          rw [e]
          have : 0 ≤ 1 / t ^ 6 := by positivity
          linarith
  have hR0 : 0 ≤ bmRadius u := Real.sqrt_nonneg _
  have hRt : bmRadius u ≤ 2 * t := by
    unfold bmRadius
    rw [Real.sqrt_le_left (by linarith)]
    have h1 : Real.log (1 / t ^ 2) ≤ Real.log u := Real.log_le_log (by positivity) hlow
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_pow] at h1
    have h2 : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht0
    push_cast at h1
    nlinarith
  have hang : |2 * π * vh - 2 * π * v| ≤ 2 * π / t ^ 8 := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    calc 2 * π * |vh - v| ≤ 2 * π * (1 / t ^ 8) := by gcongr
      _ = 2 * π / t ^ 8 := by ring
  have hcos := (Real.abs_cos_sub_cos_le (2 * π * vh) (2 * π * v)).trans hang
  have hsin := (Real.abs_sin_sub_sin_le (2 * π * vh) (2 * π * v)).trans hang
  exact ⟨coord_error ht hR0 hRt hRR (Real.abs_cos_le_one _) hcos,
    coord_error ht hR0 hRt hRR (Real.abs_sin_le_one _) hsin⟩

private lemma bmRadius_dyadic_le (q : ℕ) (a : Fin (gridSize q)) :
    bmRadius (dyadicU q a) ≤ 4 * √(q : ℝ) := by
  obtain ⟨h1, _⟩ := dyadicU_bounds q a
  have hN : (0 : ℝ) < gridSize q := by exact_mod_cast gridSize_pos q
  unfold bmRadius
  have hlog : -2 * Real.log (dyadicU q a) ≤ 16 * q := by
    have := Real.log_le_log (by positivity) h1
    rw [Real.log_div one_ne_zero hN.ne', Real.log_one, gridSize, Nat.cast_pow, Real.log_pow]
      at this
    push_cast at this
    have := mul_le_mul_of_nonneg_left log_two_le_one (Nat.cast_nonneg (α := ℝ) q)
    nlinarith
  calc √(-2 * Real.log (dyadicU q a)) ≤ √(16 * q) := Real.sqrt_le_sqrt hlog
    _ = 4 * √q := by rw [Real.sqrt_mul (by norm_num), sqrt_sixteen]

private lemma euclid_norm_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, |x i| ≤ c) : ‖x‖ ≤ √(d : ℝ) * c := by
  rw [EuclideanSpace.norm_eq]
  calc √(∑ i, ‖x i‖ ^ 2) ≤ √(∑ _i : Fin d, c ^ 2) := by
        apply Real.sqrt_le_sqrt
        apply Finset.sum_le_sum
        intro i _
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = √(d : ℝ) * c := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hc]

private lemma pairLaw_compl {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    pairLaw (Icc a 1 ×ˢ Icc 0 1)ᶜ = ENNReal.ofReal a := by
  rw [prob_compl_eq_one_sub (measurableSet_Icc.prod measurableSet_Icc), pairLaw,
    Measure.prod_prod, unitUniform, Measure.restrict_apply measurableSet_Icc,
    Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr (Icc_subset_Ioc ha0 le_rfl),
    inter_eq_right.mpr Ioc_subset_Icc_self, Real.volume_Icc, Real.volume_Ioc, sub_zero,
    ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (sub_nonneg.mpr ha1)]
  congr 1
  ring

/-- Equation (A.44): if `Ĝ` is within `2^{-3q}` per coordinate of the exact Box–Muller value at
the dyadic inputs, then under the rounding coupling `P{‖Ĝ − G‖₂ > 2^{-2q}} ≤ d 2^{-2q}`, where
`G` is the ideal Box–Muller vector. -/
theorem gaussianSource_error (d q : ℕ) (hq : 1 ≤ q) (hdq : 16 * d ≤ 2 ^ (2 * q))
    (approx : (Fin (numPairs d) → Fin (gridSize q) × Fin (gridSize q)) → EuclideanSpace ℝ (Fin d))
    (happrox : ∀ t i, |approx t i - finiteBoxMuller q d t i| ≤ 1 / (2 : ℝ) ^ (3 * q)) :
    inputLaw d {w | 1 / (2 : ℝ) ^ (2 * q) < ‖approx (tapeOf q d w) - boxMullerVec d w‖} ≤
      ENNReal.ofReal (d / (2 : ℝ) ^ (2 * q)) := by
  set T : ℝ := (2 : ℝ) ^ q with hT
  have hT2 : 2 ≤ T := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) hq
  have hp2 : (2 : ℝ) ^ (2 * q) = T ^ 2 := by rw [hT, ← pow_mul, mul_comm]
  have hp3 : (2 : ℝ) ^ (3 * q) = T ^ 3 := by rw [hT, ← pow_mul, mul_comm]
  have hN : (gridSize q : ℝ) = T ^ 8 := gridSize_cast q
  have h16 : (16 : ℝ) * d ≤ T ^ 2 := by rw [← hp2]; exact_mod_cast hdq
  rw [hp2]
  rw [hp3] at happrox
  set a : ℝ := 1 / T ^ 2 with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by rw [ha, div_le_one (by positivity)]; nlinarith
  have hGm : MeasurableSet (Icc a 1 ×ˢ Icc (0 : ℝ) 1) := measurableSet_Icc.prod measurableSet_Icc
  have hsub : {w | a < ‖approx (tapeOf q d w) - boxMullerVec d w‖} ⊆
      ⋃ j, Function.eval j ⁻¹' (Icc a 1 ×ˢ Icc (0 : ℝ) 1)ᶜ := by
    intro w hw
    by_contra hcon
    simp only [mem_iUnion, mem_preimage, mem_compl_iff, not_exists, not_not,
      Function.eval] at hcon
    simp only [mem_ofPred_eq] at hw
    apply (not_le.mpr hw)
    have hcoord : ∀ i, |(approx (tapeOf q d w) - boxMullerVec d w) i| ≤ 4 / T ^ 3 := by
      intro i
      obtain ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩ := hcon (pairIdx d i)
      have hu : (w (pairIdx d i)).1 ∈ Ioc 0 1 := ⟨lt_of_lt_of_le ha0 hu1, hu2⟩
      obtain ⟨b1, b2, b3⟩ := roundU_bounds q hu
      have b4 := roundV_bounds q ⟨hv1, hv2⟩
      rw [hN] at b2 b4
      obtain ⟨e1, e2⟩ := pair_error hT2 hu1 b1 b2 b3 b4
      have hfin : |finiteBoxMuller q d (tapeOf q d w) i - boxMullerVec d w i| ≤ 3 / T ^ 3 := by
        simp only [finiteBoxMuller, boxMullerVec, PiLp.toLp_apply, pairsToVec, tapeOf]
        split_ifs
        · exact e1
        · exact e2
      rw [PiLp.sub_apply]
      calc |approx (tapeOf q d w) i - boxMullerVec d w i|
          ≤ |approx (tapeOf q d w) i - finiteBoxMuller q d (tapeOf q d w) i| +
            |finiteBoxMuller q d (tapeOf q d w) i - boxMullerVec d w i| := abs_sub_le _ _ _
        _ ≤ 1 / T ^ 3 + 3 / T ^ 3 := add_le_add (happrox _ i) hfin
        _ = 4 / T ^ 3 := by ring
    have hsd : √(d : ℝ) * 4 ≤ T := by
      have h := Real.sqrt_le_sqrt h16
      rw [Real.sqrt_sq (by linarith), Real.sqrt_mul (by norm_num), sqrt_sixteen] at h
      linarith
    calc ‖approx (tapeOf q d w) - boxMullerVec d w‖ ≤ √(d : ℝ) * (4 / T ^ 3) :=
          euclid_norm_le _ (by positivity) hcoord
      _ = (√(d : ℝ) * 4) * (1 / T ^ 3) := by ring
      _ ≤ T * (1 / T ^ 3) := by gcongr
      _ = a := by rw [ha]; field_simp
  calc inputLaw d {w | a < ‖approx (tapeOf q d w) - boxMullerVec d w‖}
      ≤ inputLaw d (⋃ j, Function.eval j ⁻¹' (Icc a 1 ×ˢ Icc (0 : ℝ) 1)ᶜ) := measure_mono hsub
    _ ≤ ∑ j, inputLaw d (Function.eval j ⁻¹' (Icc a 1 ×ˢ Icc (0 : ℝ) 1)ᶜ) :=
        measure_iUnion_fintype_le _ _
    _ = ∑ _j : Fin (numPairs d), ENNReal.ofReal a := by
        apply Finset.sum_congr rfl
        intro j _
        rw [inputLaw, (measurePreserving_eval (fun _ => pairLaw) j).measure_preimage
          hGm.compl.nullMeasurableSet]
        exact pairLaw_compl ha0 ha1
    _ = ENNReal.ofReal (numPairs d * a) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (d / T ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        rw [ha, mul_one_div]
        gcongr
        exact_mod_cast (show numPairs d ≤ d by unfold numPairs; omega)

private lemma coord_norm_bound {q : ℕ} (hq : 1 ≤ q) {x e : ℝ} (hx : |x| ≤ 4 * √(q : ℝ))
    (he0 : 0 ≤ e) (he : e ≤ 1 / (2 : ℝ) ^ (3 * q)) : |x| + e ≤ 4 * √((q : ℝ) + 1) := by
  set T : ℝ := (2 : ℝ) ^ q with hT
  have hT2 : 2 ≤ T := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) hq
  have hp3 : (2 : ℝ) ^ (3 * q) = T ^ 3 := by rw [hT, ← pow_mul, mul_comm]
  rw [hp3] at he
  have hqT : (q : ℝ) ≤ (T ^ 3) ^ 2 := by
    have h1 : (q : ℝ) < T := by rw [hT]; exact_mod_cast q.lt_two_pow_self
    have h2 : T ≤ (T ^ 3) ^ 2 := by
      rw [← pow_mul]; exact le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hs : √(q : ℝ) ≤ T ^ 3 := by
    have := Real.sqrt_le_sqrt hqT
    rwa [Real.sqrt_sq (by positivity)] at this
  have hse : √(q : ℝ) * e ≤ 1 := by
    calc √(q : ℝ) * e ≤ T ^ 3 * (1 / T ^ 3) :=
          mul_le_mul hs he he0 (by positivity)
      _ = 1 := by field_simp
  have he1 : e ≤ 1 := he.trans (by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith))
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)
  have hs0 := Real.sqrt_nonneg (q : ℝ)
  calc |x| + e ≤ 4 * √(q : ℝ) + e := by linarith
    _ ≤ |4 * √(q : ℝ) + e| := le_abs_self _
    _ ≤ √(16 * ((q : ℝ) + 1)) := Real.abs_le_sqrt (by nlinarith)
    _ = 4 * √((q : ℝ) + 1) := by rw [Real.sqrt_mul (by norm_num), sqrt_sixteen]

private lemma finiteBoxMuller_coord_le (q d : ℕ)
    (t : Fin (numPairs d) → Fin (gridSize q) × Fin (gridSize q)) (i : Fin d) :
    |finiteBoxMuller q d t i| ≤ 4 * √(q : ℝ) := by
  have hR := bmRadius_dyadic_le q (t (pairIdx d i)).1
  have hR0 : 0 ≤ bmRadius (dyadicU q (t (pairIdx d i)).1) := Real.sqrt_nonneg _
  simp only [finiteBoxMuller, PiLp.toLp_apply, pairsToVec, boxMuller]
  split_ifs
  · rw [abs_mul, abs_of_nonneg hR0]
    calc _ ≤ bmRadius (dyadicU q (t (pairIdx d i)).1) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hR0
      _ ≤ _ := by rw [mul_one]; exact hR
  · rw [abs_mul, abs_of_nonneg hR0]
    calc _ ≤ bmRadius (dyadicU q (t (pairIdx d i)).1) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hR0
      _ ≤ _ := by rw [mul_one]; exact hR

/-- Public norm bound: every output within `2^{-3q}` per coordinate of the finite Box–Muller
vector satisfies `‖Ĝ‖₂ ≤ 4 √(d (q+1))` on every tape. -/
theorem gaussianSource_norm_le (d q : ℕ) (hq : 1 ≤ q)
    (approx : (Fin (numPairs d) → Fin (gridSize q) × Fin (gridSize q)) → EuclideanSpace ℝ (Fin d))
    (happrox : ∀ t i, |approx t i - finiteBoxMuller q d t i| ≤ 1 / (2 : ℝ) ^ (3 * q))
    (t : Fin (numPairs d) → Fin (gridSize q) × Fin (gridSize q)) :
    ‖approx t‖ ≤ 4 * √((d : ℝ) * ((q : ℝ) + 1)) := by
  have hc : ∀ i, |approx t i| ≤ 4 * √((q : ℝ) + 1) := by
    intro i
    have h1 : |approx t i| ≤ |finiteBoxMuller q d t i| + |approx t i - finiteBoxMuller q d t i| := by
      have := abs_add_le (finiteBoxMuller q d t i) (approx t i - finiteBoxMuller q d t i)
      simpa using this
    have h2 := coord_norm_bound hq (finiteBoxMuller_coord_le q d t i) (abs_nonneg _) (happrox t i)
    linarith
  calc ‖approx t‖ ≤ √(d : ℝ) * (4 * √((q : ℝ) + 1)) := euclid_norm_le _ (by positivity) hc
    _ = 4 * √((d : ℝ) * ((q : ℝ) + 1)) := by rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring

/-- The paper's weaker form `‖Ĝ‖₂ ≤ 4 d (q+1)` of the public norm bound. -/
theorem gaussianSource_norm_le_paper (d q : ℕ) (hq : 1 ≤ q)
    (approx : (Fin (numPairs d) → Fin (gridSize q) × Fin (gridSize q)) → EuclideanSpace ℝ (Fin d))
    (happrox : ∀ t i, |approx t i - finiteBoxMuller q d t i| ≤ 1 / (2 : ℝ) ^ (3 * q))
    (t : Fin (numPairs d) → Fin (gridSize q) × Fin (gridSize q)) :
    ‖approx t‖ ≤ 4 * (d : ℝ) * ((q : ℝ) + 1) := by
  have h := gaussianSource_norm_le d q hq approx happrox t
  have hx : √((d : ℝ) * ((q : ℝ) + 1)) ≤ (d : ℝ) * ((q : ℝ) + 1) := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; simp
    · have h1 : (1 : ℝ) ≤ (d : ℝ) * ((q : ℝ) + 1) :=
        one_le_mul_of_one_le_of_one_le (by exact_mod_cast h0) (by linarith [(q.cast_nonneg : (0 : ℝ) ≤ q)])
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
  linarith

/-! ### The Gaussian source at the paper's precision -/

/-- The paper's precision for the Gaussian-only source, `q = k + ⌈log₂(d+1)⌉ + 20`. -/
def gaussPrecision (d k : ℕ) : ℕ := k + Nat.clog 2 (d + 1) + 20

private lemma gaussPrecision_facts (d k : ℕ) :
    1 ≤ gaussPrecision d k ∧ 16 * d ≤ 2 ^ (2 * gaussPrecision d k) ∧
      (d + 1) * 2 ^ k ≤ 2 ^ gaussPrecision d k := by
  have hc := Nat.le_pow_clog (by norm_num : 1 < 2) (d + 1)
  have h1 : (d + 1) * 2 ^ k ≤ 2 ^ gaussPrecision d k := by
    unfold gaussPrecision
    rw [pow_add, pow_add]
    have : 1 ≤ 2 ^ 20 := Nat.one_le_two_pow
    calc (d + 1) * 2 ^ k ≤ 2 ^ Nat.clog 2 (d + 1) * 2 ^ k := Nat.mul_le_mul_right _ hc
      _ = 2 ^ k * 2 ^ Nat.clog 2 (d + 1) * 1 := by ring
      _ ≤ 2 ^ k * 2 ^ Nat.clog 2 (d + 1) * 2 ^ 20 := Nat.mul_le_mul_left _ this
  refine ⟨by unfold gaussPrecision; omega, ?_, h1⟩
  have h2 : 2 ^ 20 * (d + 1) ≤ 2 ^ gaussPrecision d k := by
    unfold gaussPrecision
    rw [pow_add, pow_add]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    calc 2 ^ 20 * (d + 1) ≤ 2 ^ 20 * 2 ^ Nat.clog 2 (d + 1) := Nat.mul_le_mul_left _ hc
      _ = 1 * 2 ^ Nat.clog 2 (d + 1) * 2 ^ 20 := by ring
      _ ≤ 2 ^ k * 2 ^ Nat.clog 2 (d + 1) * 2 ^ 20 := by gcongr
  have h3 : 2 ^ gaussPrecision d k ≤ 2 ^ (2 * gaussPrecision d k) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private lemma gaussianSource_at (d k q : ℕ) (hq1 : 1 ≤ q) (h16 : 16 * d ≤ 2 ^ (2 * q))
    (hdk : (d + 1) * 2 ^ k ≤ 2 ^ q)
    (approx : (Fin (numPairs d) → Fin (gridSize q) × Fin (gridSize q)) → EuclideanSpace ℝ (Fin d))
    (happrox : ∀ t i, |approx t i - finiteBoxMuller q d t i| ≤ 1 / (2 : ℝ) ^ (3 * q)) :
    inputLaw d {w | 1 / (2 : ℝ) ^ k < ‖approx (tapeOf q d w) - boxMullerVec d w‖} ≤
      ENNReal.ofReal (1 / (2 : ℝ) ^ k) := by
  have hkq : k ≤ 2 * q := by
    have h1 : 2 ^ k ≤ 2 ^ q := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hdk
    have : k ≤ q := (Nat.pow_le_pow_iff_right (by norm_num)).mp h1
    omega
  have hthr : 1 / (2 : ℝ) ^ (2 * q) ≤ 1 / (2 : ℝ) ^ k :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hkq)
  calc inputLaw d {w | 1 / (2 : ℝ) ^ k < ‖approx (tapeOf q d w) - boxMullerVec d w‖}
      ≤ inputLaw d {w | 1 / (2 : ℝ) ^ (2 * q) < ‖approx (tapeOf q d w) - boxMullerVec d w‖} := by
        apply measure_mono
        intro w hw
        exact lt_of_le_of_lt hthr hw
    _ ≤ ENNReal.ofReal (d / (2 : ℝ) ^ (2 * q)) := gaussianSource_error d q hq1 h16 approx happrox
    _ ≤ ENNReal.ofReal (1 / (2 : ℝ) ^ k) := by
        apply ENNReal.ofReal_le_ofReal
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have h1 : d * 2 ^ k ≤ 2 ^ (2 * q) := by
          have : 2 ^ q ≤ 2 ^ (2 * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
          nlinarith
        exact_mod_cast h1

/-- Lemma A.31 (Gaussian source): at `q = k + ⌈log₂(d+1)⌉ + 20` and for any output `Ĝ` within
`2^{-3q}` per coordinate of the exact Box–Muller value at the dyadic inputs, the ideal vector `G`
is `N(0, I_d)`, the rounded tape has the law of the finite tape, `P{‖Ĝ − G‖₂ > 2^{-k}} ≤ 2^{-k}`
under this coupling, and `‖Ĝ‖₂ ≤ 4 √(d (q+1))` on every tape. -/
theorem lemmaA31_gaussian (d k : ℕ)
    (approx : (Fin (numPairs d) → Fin (gridSize (gaussPrecision d k)) ×
      Fin (gridSize (gaussPrecision d k))) → EuclideanSpace ℝ (Fin d))
    (happrox : ∀ t i, |approx t i - finiteBoxMuller (gaussPrecision d k) d t i| ≤
      1 / (2 : ℝ) ^ (3 * gaussPrecision d k)) :
    (inputLaw d).map (boxMullerVec d) = stdGaussian (EuclideanSpace ℝ (Fin d)) ∧
    (inputLaw d).map (tapeOf (gaussPrecision d k) d) = tapeLaw (gaussPrecision d k) d ∧
    inputLaw d {w | 1 / (2 : ℝ) ^ k <
        ‖approx (tapeOf (gaussPrecision d k) d w) - boxMullerVec d w‖} ≤
      ENNReal.ofReal (1 / (2 : ℝ) ^ k) ∧
    ∀ t, ‖approx t‖ ≤ 4 * √((d : ℝ) * ((gaussPrecision d k : ℝ) + 1)) := by
  obtain ⟨hq1, h16, hdk⟩ := gaussPrecision_facts d k
  exact ⟨boxMullerVec_law d, tapeOf_law _ d, gaussianSource_at d k _ hq1 h16 hdk approx happrox,
    gaussianSource_norm_le d _ hq1 approx happrox⟩

/-- The exact-arithmetic case of `lemmaA31_gaussian`: the output is the exact real Box–Muller
value at the dyadic inputs. -/
theorem lemmaA31_gaussian_exact (d k : ℕ) :
    inputLaw d {w | 1 / (2 : ℝ) ^ k < ‖finiteBoxMuller (gaussPrecision d k) d
        (tapeOf (gaussPrecision d k) d w) - boxMullerVec d w‖} ≤
      ENNReal.ofReal (1 / (2 : ℝ) ^ k) ∧
    ∀ t, ‖finiteBoxMuller (gaussPrecision d k) d t‖ ≤
      4 * √((d : ℝ) * ((gaussPrecision d k : ℝ) + 1)) := by
  have h := lemmaA31_gaussian d k (finiteBoxMuller (gaussPrecision d k) d)
    (fun t i => by simp only [sub_self, abs_zero]; positivity)
  exact ⟨h.2.2.1, h.2.2.2⟩

/-! ### Variance `v` -/

private lemma sqrt_le_max_one (v : ℝ) (hv : 0 ≤ v) : √v ≤ max 1 v := by
  rcases le_total v 1 with h | h
  · calc √v ≤ √1 := Real.sqrt_le_sqrt h
      _ = 1 := Real.sqrt_one
      _ ≤ max 1 v := le_max_left _ _
  · calc √v ≤ v := by rw [Real.sqrt_le_left hv]; nlinarith
      _ ≤ max 1 v := le_max_right _ _

/-- The law `N(0, v I_d)` of `√v G` is the product of `d` independent `N(0, v)` coordinates. -/
theorem scaledGaussian_law (d : ℕ) (v : ℝ) (hv : 0 ≤ v) :
    (inputLaw d).map (fun w => √v • boxMullerVec d w) =
      (Measure.pi (fun _ : Fin d => gaussianReal 0 v.toNNReal)).map (WithLp.toLp 2) := by
  have hsm : Measurable (fun x : EuclideanSpace ℝ (Fin d) => √v • x) := measurable_const_smul _
  have hfac : (fun w => √v • boxMullerVec d w) =
      (fun x : EuclideanSpace ℝ (Fin d) => √v • x) ∘ boxMullerVec d := rfl
  rw [hfac, ← Measure.map_map hsm (measurable_boxMullerVec d), boxMullerVec_law,
    ← map_pi_eq_stdGaussian, Measure.map_map hsm (WithLp.measurable_toLp 2 _)]
  have hf : Measurable (fun (f : Fin d → ℝ) i => (fun y : ℝ => √v * y) (f i)) :=
    measurable_pi_lambda _ (fun i => (measurable_const_mul _).comp (measurable_pi_apply i))
  have hfac2 : (fun x : EuclideanSpace ℝ (Fin d) => √v • x) ∘ WithLp.toLp 2 =
      WithLp.toLp 2 ∘ (fun (f : Fin d → ℝ) i => (fun y : ℝ => √v * y) (f i)) := by
    funext f; rfl
  rw [hfac2, ← Measure.map_map (WithLp.measurable_toLp 2 _) hf,
    Measure.pi_map_pi (fun _ => (measurable_const_mul _).aemeasurable)]
  congr 2
  funext i
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext
  simp [Real.sq_sqrt hv, Real.coe_toNNReal _ hv]

/-- Lemma A.31 (variance `v`): if the Gaussian source runs at a precision `k'` with
`2^{-k'} · 2 max{1,v} ≤ 2^{-k}` and `ŝ` satisfies `|ŝ − √v| · 2 B₀ ≤ 2^{-k}` for the public norm
bound `B₀ = 4 √(d (q'+1))`, then `√v G` has the law `N(0, v I_d)` and
`P{‖ŝ Ĝ − √v G‖₂ > 2^{-k}} ≤ 2^{-k}`. -/
theorem lemmaA31_variance (d k k' : ℕ) (v : ℝ) (hv : 0 < v) (shat : ℝ)
    (hk' : 1 / (2 : ℝ) ^ k' * (2 * max 1 v) ≤ 1 / (2 : ℝ) ^ k)
    (approx : (Fin (numPairs d) → Fin (gridSize (gaussPrecision d k')) ×
      Fin (gridSize (gaussPrecision d k'))) → EuclideanSpace ℝ (Fin d))
    (happrox : ∀ t i, |approx t i - finiteBoxMuller (gaussPrecision d k') d t i| ≤
      1 / (2 : ℝ) ^ (3 * gaussPrecision d k'))
    (hs : |shat - √v| * (2 * (4 * √((d : ℝ) * ((gaussPrecision d k' : ℝ) + 1)))) ≤
      1 / (2 : ℝ) ^ k) :
    (inputLaw d).map (fun w => √v • boxMullerVec d w) =
      (Measure.pi (fun _ : Fin d => gaussianReal 0 v.toNNReal)).map (WithLp.toLp 2) ∧
    inputLaw d {w | 1 / (2 : ℝ) ^ k <
        ‖shat • approx (tapeOf (gaussPrecision d k') d w) - √v • boxMullerVec d w‖} ≤
      ENNReal.ofReal (1 / (2 : ℝ) ^ k) := by
  refine ⟨scaledGaussian_law d v hv.le, ?_⟩
  obtain ⟨_, _, hP, hB⟩ := lemmaA31_gaussian d k' approx happrox
  have hmax : 1 ≤ max 1 v := le_max_left _ _
  have hsv := sqrt_le_max_one v hv.le
  have hk'' : 1 / (2 : ℝ) ^ k' ≤ 1 / (2 : ℝ) ^ k := by
    have : 0 ≤ 1 / (2 : ℝ) ^ k' := by positivity
    nlinarith
  refine le_trans (measure_mono ?_) (hP.trans (ENNReal.ofReal_le_ofReal hk''))
  intro w hw
  simp only [mem_ofPred_eq] at hw ⊢
  by_contra hcon
  rw [not_lt] at hcon
  apply (not_le.mpr hw)
  have hid : ∀ x y : EuclideanSpace ℝ (Fin d),
      shat • x - √v • y = √v • (x - y) + (shat - √v) • x := fun x y => by module
  have hxB := hB (tapeOf (gaussPrecision d k') d w)
  have h0 : 0 ≤ ‖approx (tapeOf (gaussPrecision d k') d w)‖ := norm_nonneg _
  calc ‖shat • approx (tapeOf (gaussPrecision d k') d w) - √v • boxMullerVec d w‖
      ≤ ‖√v • (approx (tapeOf (gaussPrecision d k') d w) - boxMullerVec d w)‖ +
        ‖(shat - √v) • approx (tapeOf (gaussPrecision d k') d w)‖ := by
        rw [hid]; exact norm_add_le _ _
    _ = √v * ‖approx (tapeOf (gaussPrecision d k') d w) - boxMullerVec d w‖ +
        |shat - √v| * ‖approx (tapeOf (gaussPrecision d k') d w)‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ max 1 v * (1 / (2 : ℝ) ^ k') +
        |shat - √v| * (4 * √((d : ℝ) * ((gaussPrecision d k' : ℝ) + 1))) := by
        gcongr
    _ ≤ 1 / (2 : ℝ) ^ k / 2 + 1 / (2 : ℝ) ^ k / 2 := by
        apply add_le_add
        · nlinarith
        · nlinarith
    _ = 1 / (2 : ℝ) ^ k := by ring

/-! ### The uniform-ball source: deterministic part -/

/-- The ideal ball point `r W^{1/d} G/‖G‖₂` (equal to `0` when `G = 0`). -/
def ballPoint (d : ℕ) (r : ℝ) (g : EuclideanSpace ℝ (Fin d)) (w : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (r * w ^ (1 / (d : ℝ)) / ‖g‖) • g

/-- The finite ball output `r â Ĝ/D` (equal to `0` when `Ĝ = 0`). -/
def finiteBall (d : ℕ) (r : ℝ) (ghat : EuclideanSpace ℝ (Fin d)) (ahat D : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  if ghat = 0 then 0 else (r * ahat / D) • ghat

/-- The finite ball output lies in `B^d_2(r)` whenever `0 ≤ â ≤ 1` and `D ≥ ‖Ĝ‖₂`. -/
theorem finiteBall_norm_le (d : ℕ) {r : ℝ} (hr : 0 ≤ r) (ghat : EuclideanSpace ℝ (Fin d))
    {ahat D : ℝ} (ha0 : 0 ≤ ahat) (ha1 : ahat ≤ 1) (hD : ‖ghat‖ ≤ D) :
    ‖finiteBall d r ghat ahat D‖ ≤ r := by
  unfold finiteBall
  split_ifs with h
  · simpa using hr
  · have hg : 0 < ‖ghat‖ := norm_pos_iff.mpr h
    have hDp : 0 < D := lt_of_lt_of_le hg hD
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc r * ahat / D * ‖ghat‖ = r * ahat * (‖ghat‖ / D) := by ring
      _ ≤ r * 1 * 1 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left ha1 hr) ((div_le_one hDp).mpr hD)
            (by positivity) (by positivity)
      _ = r := by ring

private lemma normalize_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y : E}
    (hx : x ≠ 0) (hy : y ≠ 0) : ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 * ‖x - y‖ / ‖y‖ := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hid : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = ‖y‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • x := by module
  have h2 : |‖x‖⁻¹ - ‖y‖⁻¹| * ‖x‖ ≤ ‖x - y‖ / ‖y‖ := by
    have e : (‖x‖⁻¹ - ‖y‖⁻¹) * ‖x‖ = (‖y‖ - ‖x‖) / ‖y‖ := by field_simp
    calc |‖x‖⁻¹ - ‖y‖⁻¹| * ‖x‖ = |(‖x‖⁻¹ - ‖y‖⁻¹) * ‖x‖| := by rw [abs_mul, abs_of_pos hxn]
      _ = |‖y‖ - ‖x‖| / ‖y‖ := by rw [e, abs_div, abs_of_pos hyn]
      _ ≤ ‖x - y‖ / ‖y‖ := by
          gcongr
          rw [norm_sub_rev]
          exact abs_norm_sub_norm_le y x
  rw [hid]
  calc ‖‖y‖⁻¹ • (x - y) + (‖x‖⁻¹ - ‖y‖⁻¹) • x‖
      ≤ ‖‖y‖⁻¹ • (x - y)‖ + ‖(‖x‖⁻¹ - ‖y‖⁻¹) • x‖ := norm_add_le _ _
    _ = ‖x - y‖ / ‖y‖ + |‖x‖⁻¹ - ‖y‖⁻¹| * ‖x‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hyn,
          inv_mul_eq_div]
    _ ≤ ‖x - y‖ / ‖y‖ + ‖x - y‖ / ‖y‖ := by linarith
    _ = 2 * ‖x - y‖ / ‖y‖ := by ring

private lemma rpow_inc_le {d : ℕ} (hd : 1 ≤ d) {W Wh : ℝ} (hW : 0 < W) (hWWh : W ≤ Wh)
    (hWh : Wh ≤ 1) : Wh ^ (1 / (d : ℝ)) - W ^ (1 / (d : ℝ)) ≤ (Wh - W) / W := by
  have he0 : 0 ≤ 1 / (d : ℝ) := by positivity
  have he1 : 1 / (d : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hd
  have hratio : 1 ≤ Wh / W := (one_le_div hW).mpr hWWh
  have h1 : Wh ^ (1 / (d : ℝ)) = W ^ (1 / (d : ℝ)) * (Wh / W) ^ (1 / (d : ℝ)) := by
    rw [← Real.mul_rpow hW.le (by positivity), mul_div_cancel₀ _ hW.ne']
  have h2 : (Wh / W) ^ (1 / (d : ℝ)) ≤ Wh / W := by
    calc (Wh / W) ^ (1 / (d : ℝ)) ≤ (Wh / W) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hratio he1
      _ = Wh / W := Real.rpow_one _
  have h3 : W ^ (1 / (d : ℝ)) ≤ 1 := Real.rpow_le_one hW.le (hWWh.trans hWh) he0
  have h5 : 1 ≤ (Wh / W) ^ (1 / (d : ℝ)) := Real.one_le_rpow hratio he0
  rw [h1]
  calc W ^ (1 / (d : ℝ)) * (Wh / W) ^ (1 / (d : ℝ)) - W ^ (1 / (d : ℝ))
      = W ^ (1 / (d : ℝ)) * ((Wh / W) ^ (1 / (d : ℝ)) - 1) := by ring
    _ ≤ 1 * (Wh / W - 1) := mul_le_mul h3 (by linarith) (by linarith) zero_le_one
    _ = (Wh - W) / W := by field_simp

/-- The deterministic error of the ball source, in terms of `a = 2^{-q}`. -/
private lemma ball_error {d : ℕ} (hd : 1 ≤ d) {r a : ℝ} (hr : 0 ≤ r) (ha0 : 0 < a)
    (ha : a ≤ 1 / 2) {x y : EuclideanSpace ℝ (Fin d)} {W Wh ah D : ℝ}
    (hxy : ‖x - y‖ ≤ a ^ 2) (hy : a ≤ ‖y‖)
    (hW : a ^ 2 ≤ W) (hWWh : W ≤ Wh) (hWh : Wh ≤ W + a ^ 8) (hWh1 : Wh ≤ 1)
    (hah1 : ah ≤ Wh ^ (1 / (d : ℝ))) (hah2 : Wh ^ (1 / (d : ℝ)) - ah ≤ a ^ 3)
    (hD1 : ‖x‖ ≤ D) (hD2 : D ≤ ‖x‖ + a ^ 3) :
    ‖finiteBall d r x ah D - ballPoint d r y W‖ ≤ 5 * r * a := by
  have hyn : 0 < ‖y‖ := lt_of_lt_of_le ha0 hy
  have ha2 : a ^ 2 ≤ a / 2 := by nlinarith
  have hxn : a / 2 ≤ ‖x‖ := by
    have := norm_sub_norm_le y x
    rw [norm_sub_rev] at this
    linarith
  have hxpos : 0 < ‖x‖ := by linarith
  have hx0 : x ≠ 0 := norm_pos_iff.mp hxpos
  have hy0 : y ≠ 0 := norm_pos_iff.mp hyn
  have hDpos : 0 < D := lt_of_lt_of_le hxpos hD1
  have hW0 : 0 < W := lt_of_lt_of_le (by positivity) hW
  have hs0 : 0 ≤ W ^ (1 / (d : ℝ)) := Real.rpow_nonneg hW0.le _
  have hs1 : W ^ (1 / (d : ℝ)) ≤ 1 :=
    Real.rpow_le_one hW0.le (hWWh.trans hWh1) (by positivity)
  have hinc := rpow_inc_le hd hW0 hWWh hWh1
  have hinc' : (Wh - W) / W ≤ a ^ 6 := by
    rw [div_le_iff₀ hW0]
    calc Wh - W ≤ a ^ 8 := by linarith
      _ = a ^ 6 * a ^ 2 := by ring
      _ ≤ a ^ 6 * W := by gcongr
  have hsWh : W ^ (1 / (d : ℝ)) ≤ Wh ^ (1 / (d : ℝ)) :=
    Real.rpow_le_rpow hW0.le hWWh (by positivity)
  have ha63 : a ^ 6 ≤ a ^ 3 := pow_le_pow_of_le_one ha0.le (by linarith) (by norm_num)
  have ha3 : 0 < a ^ 3 := by positivity
  have has : |ah - W ^ (1 / (d : ℝ))| ≤ 2 * a ^ 3 := by
    rw [abs_le]; constructor <;> linarith
  have hxD : ‖D⁻¹ • x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hDpos, inv_mul_eq_div,
      div_le_one hDpos]
    exact hD1
  have hdir1 : ‖D⁻¹ • x - ‖x‖⁻¹ • x‖ ≤ 2 * a ^ 2 := by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have hinv : D⁻¹ ≤ ‖x‖⁻¹ := inv_anti₀ hxpos hD1
    rw [abs_of_nonpos (by linarith)]
    have e : -(D⁻¹ - ‖x‖⁻¹) * ‖x‖ = (D - ‖x‖) / D := by field_simp; ring
    rw [e, div_le_iff₀ hDpos]
    nlinarith
  have hdir2 : ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 * a := by
    calc ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 * ‖x - y‖ / ‖y‖ := normalize_sub_le hx0 hy0
      _ ≤ 2 * a := by
          rw [div_le_iff₀ hyn]
          nlinarith
  have hdir : ‖D⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 3 * a := by
    calc ‖D⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ ‖D⁻¹ • x - ‖x‖⁻¹ • x‖ + ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * a ^ 2 + 2 * a := add_le_add hdir1 hdir2
      _ ≤ 3 * a := by linarith
  have hid : finiteBall d r x ah D - ballPoint d r y W =
      r • ((ah - W ^ (1 / (d : ℝ))) • (D⁻¹ • x) +
        W ^ (1 / (d : ℝ)) • (D⁻¹ • x - ‖y‖⁻¹ • y)) := by
    simp only [finiteBall, if_neg hx0, ballPoint]
    module
  rw [hid, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
  have hsum : ‖(ah - W ^ (1 / (d : ℝ))) • (D⁻¹ • x) +
      W ^ (1 / (d : ℝ)) • (D⁻¹ • x - ‖y‖⁻¹ • y)‖ ≤ 5 * a := by
    calc _ ≤ ‖(ah - W ^ (1 / (d : ℝ))) • (D⁻¹ • x)‖ +
          ‖W ^ (1 / (d : ℝ)) • (D⁻¹ • x - ‖y‖⁻¹ • y)‖ := norm_add_le _ _
      _ = |ah - W ^ (1 / (d : ℝ))| * ‖D⁻¹ • x‖ +
          W ^ (1 / (d : ℝ)) * ‖D⁻¹ • x - ‖y‖⁻¹ • y‖ := by
          rw [norm_smul (ah - W ^ (1 / (d : ℝ))) (D⁻¹ • x),
            norm_smul (W ^ (1 / (d : ℝ))) (D⁻¹ • x - ‖y‖⁻¹ • y), Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg hs0]
      _ ≤ 2 * a ^ 3 * 1 + 1 * (3 * a) := by
          apply add_le_add
          · exact mul_le_mul has hxD (norm_nonneg _) (by positivity)
          · exact mul_le_mul hs1 hdir (norm_nonneg _) zero_le_one
      _ ≤ 5 * a := by nlinarith
  calc r * _ ≤ r * (5 * a) := mul_le_mul_of_nonneg_left hsum hr
    _ = 5 * r * a := by ring

/-! ### The uniform-ball source: coupling -/

/-- The continuous inputs of the ball source: the Box–Muller pairs and an extra uniform `W`. -/
def ballInputLaw (d : ℕ) : Measure ((Fin (numPairs d) → ℝ × ℝ) × ℝ) :=
  (inputLaw d).prod unitUniform

instance (d : ℕ) : IsProbabilityMeasure (ballInputLaw d) := by
  unfold ballInputLaw; infer_instance

/-- The finite random tape of the ball source: the Gaussian tape and one more `8q`-bit integer. -/
def ballTapeLaw (q d : ℕ) :
    Measure ((Fin (numPairs d) → Fin (gridSize q) × Fin (gridSize q)) × Fin (gridSize q)) :=
  (tapeLaw q d).prod (unifFin (gridSize q))

/-- The coupling map of the ball source: round the Box–Muller inputs and round `W` upward. -/
def ballTapeOf (q d : ℕ) (p : (Fin (numPairs d) → ℝ × ℝ) × ℝ) :
    (Fin (numPairs d) → Fin (gridSize q) × Fin (gridSize q)) × Fin (gridSize q) :=
  (tapeOf q d p.1, roundU q p.2)

private lemma measurable_tapeOf (q d : ℕ) : Measurable (tapeOf q d) :=
  measurable_pi_lambda _ (fun j =>
    ((measurable_roundU q).comp (measurable_fst.comp (measurable_pi_apply j))).prodMk
      ((measurable_roundV q).comp (measurable_snd.comp (measurable_pi_apply j))))

/-- The rounded inputs of the ball source have exactly the law of its finite random tape. -/
theorem ballTapeOf_law (q d : ℕ) : (ballInputLaw d).map (ballTapeOf q d) = ballTapeLaw q d := by
  have hfac : ballTapeOf q d = Prod.map (tapeOf q d) (roundU q) := rfl
  rw [hfac, ballInputLaw, ← Measure.map_prod_map _ _ (measurable_tapeOf q d) (measurable_roundU q),
    tapeOf_law, map_roundU]
  rfl

private lemma unitUniform_compl {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    unitUniform (Icc a 1)ᶜ = ENNReal.ofReal a := by
  rw [prob_compl_eq_one_sub measurableSet_Icc, unitUniform, Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr (Icc_subset_Ioc ha0 le_rfl), Real.volume_Icc, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (sub_nonneg.mpr ha1)]
  congr 1
  ring

private lemma measurable_coord (d : ℕ) (i : Fin d) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) => x i) :=
  (measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)

/-- Each coordinate of the ideal Box–Muller vector is a standard Gaussian. -/
theorem boxMullerVec_coord_law (d : ℕ) (i : Fin d) :
    (inputLaw d).map (fun w => boxMullerVec d w i) = gaussianReal 0 1 := by
  have hfac : (fun w => boxMullerVec d w i) =
      (fun x : EuclideanSpace ℝ (Fin d) => x i) ∘ boxMullerVec d := rfl
  rw [hfac, ← Measure.map_map (measurable_coord d i) (measurable_boxMullerVec d), boxMullerVec_law,
    ← map_pi_eq_stdGaussian, Measure.map_map (measurable_coord d i) (WithLp.measurable_toLp 2 _)]
  exact (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i).map_eq

private lemma gaussian_Ioo_le (a : ℝ) :
    gaussianReal 0 1 (Ioo (-a) a) ≤ ENNReal.ofReal a := by
  have hpi : (2 : ℝ) ≤ √(2 * π) := by
    have h4 : (4 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
    have := Real.sqrt_le_sqrt h4
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  rw [gaussianReal_apply 0 one_ne_zero]
  calc ∫⁻ x in Ioo (-a) a, gaussianPDF 0 1 x ≤ ∫⁻ _x in Ioo (-a) a, ENNReal.ofReal (1 / 2) := by
        apply lintegral_mono
        intro x
        apply ENNReal.ofReal_le_ofReal
        simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
        have h1 : rexp (-(x - 0) ^ 2 / 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x - 0)])
        have h2 : (√(2 * π))⁻¹ ≤ 1 / 2 := by
          rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hpi
        calc (√(2 * π))⁻¹ * rexp (-(x - 0) ^ 2 / 2) ≤ (1 / 2) * 1 :=
              mul_le_mul h2 h1 (Real.exp_pos _).le (by norm_num)
          _ = 1 / 2 := mul_one _
    _ = ENNReal.ofReal (1 / 2) * volume (Ioo (-a) a) := setLIntegral_const _ _
    _ = ENNReal.ofReal a := by
        rw [Real.volume_Ioo, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring

/-- Ball source error: if `Ĝ` is within `2^{-3q}` per coordinate of the finite Box–Muller vector,
`0 ≤ â ≤ Ŵ^{1/d} ≤ â + 2^{-3q}` and `‖Ĝ‖₂ ≤ D ≤ ‖Ĝ‖₂ + 2^{-3q}`, then under the rounding coupling
`P{‖Û − U‖₂ > 5 r 2^{-q}} ≤ (d+1) 2^{-2q} + 2^{-q}` for `U = r W^{1/d} G/‖G‖₂` and
`Û = r â Ĝ/D`. -/
theorem ballSource_error (d q : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q) (hdq : 16 * d ≤ 2 ^ (2 * q))
    {r : ℝ} (hr : 0 ≤ r)
    (approx : (Fin (numPairs d) → Fin (gridSize q) × Fin (gridSize q)) → EuclideanSpace ℝ (Fin d))
    (happrox : ∀ t i, |approx t i - finiteBoxMuller q d t i| ≤ 1 / (2 : ℝ) ^ (3 * q))
    (ahat : Fin (gridSize q) → ℝ)
    (hahat : ∀ c, 0 ≤ ahat c ∧ ahat c ≤ dyadicU q c ^ (1 / (d : ℝ)) ∧
      dyadicU q c ^ (1 / (d : ℝ)) - ahat c ≤ 1 / (2 : ℝ) ^ (3 * q))
    (Dn : EuclideanSpace ℝ (Fin d) → ℝ)
    (hDn : ∀ x, ‖x‖ ≤ Dn x ∧ Dn x ≤ ‖x‖ + 1 / (2 : ℝ) ^ (3 * q)) :
    ballInputLaw d {p | 5 * r / (2 : ℝ) ^ q <
      ‖finiteBall d r (approx (tapeOf q d p.1)) (ahat (roundU q p.2))
          (Dn (approx (tapeOf q d p.1))) - ballPoint d r (boxMullerVec d p.1) p.2‖} ≤
      ENNReal.ofReal ((d + 1) / (2 : ℝ) ^ (2 * q) + 1 / (2 : ℝ) ^ q) := by
  set T : ℝ := (2 : ℝ) ^ q with hT
  have hT2 : 2 ≤ T := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) hq
  have hp2 : (2 : ℝ) ^ (2 * q) = T ^ 2 := by rw [hT, ← pow_mul, mul_comm]
  have hp3 : (2 : ℝ) ^ (3 * q) = T ^ 3 := by rw [hT, ← pow_mul, mul_comm]
  have hN : (gridSize q : ℝ) = T ^ 8 := gridSize_cast q
  set a : ℝ := 1 / T with ha
  have ha0 : 0 < a := by positivity
  have ha12 : a ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hT2
  have hapow : ∀ n : ℕ, 1 / T ^ n = a ^ n := fun n => by rw [ha, one_div_pow]
  let i0 : Fin d := ⟨0, hd⟩
  let S1 : Set (Fin (numPairs d) → ℝ × ℝ) :=
    {w | 1 / (2 : ℝ) ^ (2 * q) < ‖approx (tapeOf q d w) - boxMullerVec d w‖}
  let S3 : Set (Fin (numPairs d) → ℝ × ℝ) := (fun w => boxMullerVec d w i0) ⁻¹' Ioo (-a) a
  have hsub : {p : (Fin (numPairs d) → ℝ × ℝ) × ℝ | 5 * r / (2 : ℝ) ^ q <
      ‖finiteBall d r (approx (tapeOf q d p.1)) (ahat (roundU q p.2))
          (Dn (approx (tapeOf q d p.1))) - ballPoint d r (boxMullerVec d p.1) p.2‖} ⊆
      S1 ×ˢ univ ∪ univ ×ˢ (Icc (a ^ 2) 1)ᶜ ∪ S3 ×ˢ univ := by
    intro p hp
    simp only [mem_ofPred_eq] at hp
    by_contra hcon
    simp only [mem_union, not_or] at hcon
    obtain ⟨⟨hA, hB⟩, hC⟩ := hcon
    have h1 : p.1 ∉ S1 := fun h => hA ⟨h, mem_univ _⟩
    have h2 : p.2 ∈ Icc (a ^ 2) 1 := by
      by_contra h; exact hB ⟨mem_univ _, h⟩
    have h3 : p.1 ∉ S3 := fun h => hC ⟨h, mem_univ _⟩
    apply (not_le.mpr hp)
    have hxy : ‖approx (tapeOf q d p.1) - boxMullerVec d p.1‖ ≤ a ^ 2 := by
      simp only [S1, mem_ofPred_eq, not_lt] at h1
      rwa [hp2, hapow] at h1
    have hy : a ≤ ‖boxMullerVec d p.1‖ := by
      have hax : a ≤ |boxMullerVec d p.1 i0| := by
        by_contra hlt
        rw [not_le, abs_lt] at hlt
        exact h3 hlt
      have hle := PiLp.norm_apply_le (boxMullerVec d p.1) i0
      rw [Real.norm_eq_abs] at hle
      linarith
    obtain ⟨hW1, hW2⟩ := h2
    have hWpos : p.2 ∈ Ioc 0 1 := ⟨lt_of_lt_of_le (by positivity) hW1, hW2⟩
    obtain ⟨b1, b2, b3⟩ := roundU_bounds q hWpos
    rw [hN, hapow] at b2
    obtain ⟨_, c1, c2⟩ := hahat (roundU q p.2)
    rw [hp3, hapow] at c2
    obtain ⟨D1, D2⟩ := hDn (approx (tapeOf q d p.1))
    rw [hp3, hapow] at D2
    calc _ ≤ 5 * r * a := ball_error hd hr ha0 ha12 hxy hy hW1 b1 b2 b3 c1 c2 D1 D2
      _ = 5 * r / T := by rw [ha]; ring
  have hS1 : inputLaw d S1 ≤ ENNReal.ofReal (d / T ^ 2) := by
    calc inputLaw d S1 ≤ ENNReal.ofReal (d / (2 : ℝ) ^ (2 * q)) :=
          gaussianSource_error d q hq hdq approx happrox
      _ = ENNReal.ofReal (d / T ^ 2) := by rw [hp2]
  have hS3 : inputLaw d S3 ≤ ENNReal.ofReal a := by
    have hf : Measurable (fun w => boxMullerVec d w i0) :=
      (measurable_coord d i0).comp (measurable_boxMullerVec d)
    calc inputLaw d S3 = ((inputLaw d).map (fun w => boxMullerVec d w i0)) (Ioo (-a) a) :=
          (Measure.map_apply hf measurableSet_Ioo).symm
      _ = gaussianReal 0 1 (Ioo (-a) a) := by rw [boxMullerVec_coord_law]
      _ ≤ ENNReal.ofReal a := gaussian_Ioo_le a
  have ha21 : a ^ 2 ≤ 1 := by nlinarith
  calc _ ≤ ballInputLaw d (S1 ×ˢ univ ∪ univ ×ˢ (Icc (a ^ 2) 1)ᶜ ∪ S3 ×ˢ univ) := measure_mono hsub
    _ ≤ ballInputLaw d (S1 ×ˢ univ) + ballInputLaw d (univ ×ˢ (Icc (a ^ 2) 1)ᶜ) +
        ballInputLaw d (S3 ×ˢ univ) :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ ENNReal.ofReal (d / T ^ 2) + ENNReal.ofReal (a ^ 2) + ENNReal.ofReal a := by
        rw [ballInputLaw, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ,
          measure_univ, mul_one, mul_one, one_mul, unitUniform_compl (by positivity) ha21]
        exact add_le_add (add_le_add hS1 le_rfl) hS3
    _ = ENNReal.ofReal ((d + 1) / T ^ 2 + 1 / T) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        rw [ha]
        field_simp
    _ = ENNReal.ofReal ((d + 1) / (2 : ℝ) ^ (2 * q) + a) := by rw [hp2, ha]

/-! ### The ball source at the paper's precision -/

/-- The paper's precision `q = k + ⌈log₂(d+1)⌉ + ⌈log₂(1+r)⌉ + 20` for the ball source, with
`⌈log₂(1+r)⌉` written as `Nat.clog 2 ⌈1 + r⌉₊`, the least `c` with `1 + r ≤ 2^c`. -/
def ballPrecision (d k : ℕ) (r : ℝ) : ℕ := k + Nat.clog 2 (d + 1) + Nat.clog 2 ⌈1 + r⌉₊ + 20

private lemma ballPrecision_facts (d k : ℕ) (r : ℝ) :
    1 ≤ ballPrecision d k r ∧ 16 * d ≤ 2 ^ (2 * ballPrecision d k r) ∧
      ((d : ℝ) + 1) * 2 ^ k * 2 ^ 20 ≤ (2 : ℝ) ^ ballPrecision d k r ∧
      (1 + r) * 2 ^ k * 2 ^ 20 ≤ (2 : ℝ) ^ ballPrecision d k r := by
  set c1 := Nat.clog 2 (d + 1)
  set c2 := Nat.clog 2 ⌈1 + r⌉₊
  have hc1 : d + 1 ≤ 2 ^ c1 := Nat.le_pow_clog (by norm_num) _
  have hc2 : ⌈1 + r⌉₊ ≤ 2 ^ c2 := Nat.le_pow_clog (by norm_num) _
  have hc1r : (d : ℝ) + 1 ≤ (2 : ℝ) ^ c1 := by exact_mod_cast hc1
  have hc2r : 1 + r ≤ (2 : ℝ) ^ c2 :=
    (Nat.le_ceil _).trans (by exact_mod_cast hc2)
  have hq : (2 : ℝ) ^ ballPrecision d k r = 2 ^ k * 2 ^ c1 * 2 ^ c2 * 2 ^ 20 := by
    unfold ballPrecision; rw [pow_add, pow_add, pow_add]
  have h1 : (1 : ℝ) ≤ 2 ^ c1 := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ 2 ^ c2 := one_le_pow₀ (by norm_num)
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  refine ⟨by unfold ballPrecision; omega, ?_, ?_, ?_⟩
  · have hnat : 2 ^ 20 * (d + 1) ≤ 2 ^ ballPrecision d k r := by
      have : (2 : ℝ) ^ 20 * ((d : ℝ) + 1) ≤ (2 : ℝ) ^ ballPrecision d k r := by
        rw [hq]
        have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        calc (2 : ℝ) ^ 20 * ((d : ℝ) + 1) ≤ 1 * 2 ^ c1 * 1 * 2 ^ 20 := by nlinarith
          _ ≤ 2 ^ k * 2 ^ c1 * 2 ^ c2 * 2 ^ 20 := by gcongr
      exact_mod_cast this
    have h3 : 2 ^ ballPrecision d k r ≤ 2 ^ (2 * ballPrecision d k r) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · rw [hq]
    calc ((d : ℝ) + 1) * 2 ^ k * 2 ^ 20 ≤ 2 ^ c1 * 2 ^ k * 2 ^ 20 := by gcongr
      _ = 2 ^ k * 2 ^ c1 * 1 * 2 ^ 20 := by ring
      _ ≤ 2 ^ k * 2 ^ c1 * 2 ^ c2 * 2 ^ 20 := by gcongr
  · rw [hq]
    calc (1 + r) * 2 ^ k * 2 ^ 20 ≤ 2 ^ c2 * 2 ^ k * 2 ^ 20 := by gcongr
      _ = 2 ^ k * 1 * 2 ^ c2 * 2 ^ 20 := by ring
      _ ≤ 2 ^ k * 2 ^ c1 * 2 ^ c2 * 2 ^ 20 := by gcongr

private lemma ballSource_at (d k q : ℕ) (hd : 1 ≤ d) (hq : 1 ≤ q) (hdq : 16 * d ≤ 2 ^ (2 * q))
    {r : ℝ} (hr : 0 ≤ r)
    (hdk : ((d : ℝ) + 1) * 2 ^ k * 2 ^ 20 ≤ (2 : ℝ) ^ q)
    (hrk : (1 + r) * 2 ^ k * 2 ^ 20 ≤ (2 : ℝ) ^ q)
    (approx : (Fin (numPairs d) → Fin (gridSize q) × Fin (gridSize q)) → EuclideanSpace ℝ (Fin d))
    (happrox : ∀ t i, |approx t i - finiteBoxMuller q d t i| ≤ 1 / (2 : ℝ) ^ (3 * q))
    (ahat : Fin (gridSize q) → ℝ)
    (hahat : ∀ c, 0 ≤ ahat c ∧ ahat c ≤ dyadicU q c ^ (1 / (d : ℝ)) ∧
      dyadicU q c ^ (1 / (d : ℝ)) - ahat c ≤ 1 / (2 : ℝ) ^ (3 * q))
    (Dn : EuclideanSpace ℝ (Fin d) → ℝ)
    (hDn : ∀ x, ‖x‖ ≤ Dn x ∧ Dn x ≤ ‖x‖ + 1 / (2 : ℝ) ^ (3 * q)) :
    ballInputLaw d {p | 1 / (2 : ℝ) ^ k <
      ‖finiteBall d r (approx (tapeOf q d p.1)) (ahat (roundU q p.2))
          (Dn (approx (tapeOf q d p.1))) - ballPoint d r (boxMullerVec d p.1) p.2‖} ≤
      ENNReal.ofReal (1 / (2 : ℝ) ^ k) := by
  have hK : (0 : ℝ) < 2 ^ k := by positivity
  have hQ : (0 : ℝ) < 2 ^ q := by positivity
  have hQ1 : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h20 : (2 : ℝ) ≤ 2 ^ 20 := by norm_num
  have hthr : 5 * r / (2 : ℝ) ^ q ≤ 1 / (2 : ℝ) ^ k := by
    rw [div_le_div_iff₀ hQ hK]
    nlinarith
  have h2K : 2 * (2 : ℝ) ^ k ≤ 2 ^ q := by nlinarith
  have hb1 : 1 / (2 : ℝ) ^ q ≤ 1 / (2 * (2 : ℝ) ^ k) :=
    one_div_le_one_div_of_le (by positivity) h2K
  have hb2 : ((d : ℝ) + 1) / (2 : ℝ) ^ (2 * q) ≤ 1 / (2 * (2 : ℝ) ^ k) := by
    have hsq : (2 : ℝ) ^ (2 * q) = ((2 : ℝ) ^ q) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [hsq, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2 * (2 : ℝ) ^ k) * ((d : ℝ) + 1) ≤ 2 ^ q := by nlinarith
    nlinarith
  calc _ ≤ ballInputLaw d {p : (Fin (numPairs d) → ℝ × ℝ) × ℝ | 5 * r / (2 : ℝ) ^ q <
        ‖finiteBall d r (approx (tapeOf q d p.1)) (ahat (roundU q p.2))
          (Dn (approx (tapeOf q d p.1))) - ballPoint d r (boxMullerVec d p.1) p.2‖} := by
        apply measure_mono
        intro p hp
        exact lt_of_le_of_lt hthr hp
    _ ≤ ENNReal.ofReal ((d + 1) / (2 : ℝ) ^ (2 * q) + 1 / (2 : ℝ) ^ q) :=
        ballSource_error d q hd hq hdq hr approx happrox ahat hahat Dn hDn
    _ ≤ ENNReal.ofReal (1 / (2 : ℝ) ^ k) := by
        apply ENNReal.ofReal_le_ofReal
        calc ((d : ℝ) + 1) / (2 : ℝ) ^ (2 * q) + 1 / (2 : ℝ) ^ q
            ≤ 1 / (2 * (2 : ℝ) ^ k) + 1 / (2 * (2 : ℝ) ^ k) := add_le_add hb2 hb1
          _ = 1 / (2 : ℝ) ^ k := by field_simp; ring

/-- Lemma A.31 (uniform-ball source, coupling part): at
`q = k + ⌈log₂(d+1)⌉ + ⌈log₂(1+r)⌉ + 20` and for `Ĝ`, `â`, `D` meeting the evaluation tolerances,
the rounded inputs have the law of the finite tape, `Û = r â Ĝ/D` lies in `B^d_2(r)` on every
tape, and `P{‖Û − U‖₂ > 2^{-k}} ≤ 2^{-k}` for the ideal point `U = r W^{1/d} G/‖G‖₂`. -/
theorem lemmaA31_ball_coupling (d k : ℕ) (hd : 1 ≤ d) {r : ℝ} (hr : 0 ≤ r)
    (approx : (Fin (numPairs d) → Fin (gridSize (ballPrecision d k r)) ×
      Fin (gridSize (ballPrecision d k r))) → EuclideanSpace ℝ (Fin d))
    (happrox : ∀ t i, |approx t i - finiteBoxMuller (ballPrecision d k r) d t i| ≤
      1 / (2 : ℝ) ^ (3 * ballPrecision d k r))
    (ahat : Fin (gridSize (ballPrecision d k r)) → ℝ)
    (hahat : ∀ c, 0 ≤ ahat c ∧ ahat c ≤ dyadicU (ballPrecision d k r) c ^ (1 / (d : ℝ)) ∧
      dyadicU (ballPrecision d k r) c ^ (1 / (d : ℝ)) - ahat c ≤
        1 / (2 : ℝ) ^ (3 * ballPrecision d k r))
    (Dn : EuclideanSpace ℝ (Fin d) → ℝ)
    (hDn : ∀ x, ‖x‖ ≤ Dn x ∧ Dn x ≤ ‖x‖ + 1 / (2 : ℝ) ^ (3 * ballPrecision d k r)) :
    (ballInputLaw d).map (ballTapeOf (ballPrecision d k r) d) =
      ballTapeLaw (ballPrecision d k r) d ∧
    (∀ t c, ‖finiteBall d r (approx t) (ahat c) (Dn (approx t))‖ ≤ r) ∧
    ballInputLaw d {p | 1 / (2 : ℝ) ^ k <
      ‖finiteBall d r (approx (tapeOf (ballPrecision d k r) d p.1))
          (ahat (roundU (ballPrecision d k r) p.2))
          (Dn (approx (tapeOf (ballPrecision d k r) d p.1))) -
        ballPoint d r (boxMullerVec d p.1) p.2‖} ≤
      ENNReal.ofReal (1 / (2 : ℝ) ^ k) := by
  obtain ⟨hq, hdq, hdk, hrk⟩ := ballPrecision_facts d k r
  refine ⟨ballTapeOf_law _ d, ?_,
    ballSource_at d k _ hd hq hdq hr hdk hrk approx happrox ahat hahat Dn hDn⟩
  intro t c
  obtain ⟨h0, h1, _⟩ := hahat c
  obtain ⟨u0, u1⟩ := dyadicU_bounds (ballPrecision d k r) c
  have hu0 : 0 ≤ dyadicU (ballPrecision d k r) c := le_trans (by positivity) u0
  have hle1 : ahat c ≤ 1 := h1.trans (Real.rpow_le_one hu0 u1 (by positivity))
  exact finiteBall_norm_le d hr _ h0 hle1 (hDn _).1

/-! ### The radial density of the standard Gaussian -/

private lemma lintegral_pi_prod (n : ℕ) (g : Fin n → ℝ → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x, ∏ i, g i (x i) ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ)) =
      ∏ i, ∫⁻ y, g i y := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) 0
    have hF : Measurable (fun x : Fin (n + 1) → ℝ => ∏ i, g i (x i)) :=
      Finset.measurable_prod _ (fun i _ => (hg i).comp (measurable_pi_apply i))
    rw [← (hmp.symm _).lintegral_comp hF]
    have hpt : ∀ p : ℝ × (Fin n → ℝ),
        ∏ i, g i ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm p i) =
          g 0 p.1 * ∏ j : Fin n, g j.succ (p.2 j) := by
      intro p
      rw [Fin.prod_univ_succ]
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp_rw [hpt]
    have hG : Measurable (fun z : Fin n → ℝ => ∏ j : Fin n, g j.succ (z j)) :=
      Finset.measurable_prod _ (fun j _ => (hg j.succ).comp (measurable_pi_apply j))
    rw [lintegral_prod_mul (f := g 0) (g := fun z : Fin n → ℝ => ∏ j : Fin n, g j.succ (z j))
      (hg 0).aemeasurable hG.aemeasurable,
      ih (fun j => g j.succ) (fun j => hg j.succ), Fin.prod_univ_succ]

private lemma pi_gaussian_eq_withDensity (n : ℕ) :
    Measure.pi (fun _ : Fin n => gaussianReal 0 1) =
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).withDensity
        (fun x => ∏ i, gaussianPDF 0 1 (x i)) := by
  refine Measure.pi_eq (fun s hs => ?_)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : (univ.pi s).indicator (fun x => ∏ i, gaussianPDF 0 1 (x i)) =
      fun x => ∏ i, (s i).indicator (gaussianPDF 0 1) (x i) := by
    funext x
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl (fun i _ => (indicator_of_mem (hx i (mem_univ i)) _).symm)
    · rw [indicator_of_notMem hx]
      simp only [mem_univ_pi, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  rw [hind, lintegral_pi_prod n _ (fun i => (measurable_gaussianPDF 0 1).indicator (hs i))]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [lintegral_indicator (hs i), gaussianReal_of_var_ne_zero _ one_ne_zero,
    withDensity_apply _ (hs i)]

/-- The radial profile of the standard Gaussian density on `ℝ^d`. -/
private def gaussRadial (d : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((√(2 * π))⁻¹ ^ d * rexp (-t ^ 2 / 2))

private lemma measurable_gaussRadial (d : ℕ) : Measurable (gaussRadial d) := by
  unfold gaussRadial; fun_prop

private lemma prod_gaussianPDF (d : ℕ) (x : Fin d → ℝ) :
    ∏ i, gaussianPDF 0 1 (x i) = gaussRadial d ‖WithLp.toLp 2 x‖ := by
  simp only [gaussianPDF, gaussRadial]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  congr 2
  rw [EuclideanSpace.real_norm_sq_eq]
  rw [← Finset.sum_div, ← Finset.sum_neg_distrib]

/-- The standard Gaussian on `EuclideanSpace ℝ (Fin d)` has the radial density
`(2π)^{-d/2} e^{-‖x‖²/2}`. -/
private lemma stdGaussian_eq_withDensity (d : ℕ) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) =
      volume.withDensity (fun x => gaussRadial d ‖x‖) := by
  rw [← map_pi_eq_stdGaussian, pi_gaussian_eq_withDensity]
  have hmp := PiLp.volume_preserving_toLp (Fin d)
  ext S hS
  have hm : Measurable (S.indicator (fun a : EuclideanSpace ℝ (Fin d) => gaussRadial d ‖a‖)) :=
    ((measurable_gaussRadial d).comp measurable_norm).indicator hS
  rw [Measure.map_apply (WithLp.measurable_toLp 2 _) hS, withDensity_apply _ hS,
    withDensity_apply _ ((WithLp.measurable_toLp 2 _) hS),
    ← lintegral_indicator ((WithLp.measurable_toLp 2 _) hS), ← lintegral_indicator hS,
    ← hmp.lintegral_comp hm]
  apply lintegral_congr
  intro x
  by_cases hx : WithLp.toLp 2 x ∈ S
  · rw [indicator_of_mem (show x ∈ WithLp.toLp 2 ⁻¹' S from hx), indicator_of_mem hx]
    exact prod_gaussianPDF d x
  · rw [indicator_of_notMem (show x ∉ WithLp.toLp 2 ⁻¹' S from hx), indicator_of_notMem hx]

/-! ### The law of the ideal ball point -/

private lemma nontrivial_euclid (d : ℕ) (hd : 1 ≤ d) : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; omega)

private lemma lintegral_polar (d : ℕ) (hd : 1 ≤ d) (F : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ∫⁻ x, F x = ∫⁻ p, F ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin d)))
      ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.prod
        (Measure.volumeIoiPow (d - 1))) := by
  have := nontrivial_euclid d hd
  have hmp :=
    (volume : Measure (EuclideanSpace ℝ (Fin d))).measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hmp
  have h1 := hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)
    (fun z => F ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin d))).symm z))
  simp only [Homeomorph.symm_apply_apply, homeomorphUnitSphereProd_symm_apply_coe] at h1
  rw [← h1, lintegral_subtype_comap (measurableSet_singleton _).compl,
    restrict_compl_singleton]

private lemma lintegral_volumeIoiPow (n : ℕ) (G : ℝ → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ ρ, G (ρ : ℝ) ∂(Measure.volumeIoiPow n) = ∫⁻ ρ in Ioi 0, ENNReal.ofReal (ρ ^ n) * G ρ := by
  have hGm : Measurable fun ρ : Ioi (0 : ℝ) => G ρ := hG.comp measurable_subtype_coe
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hGm]
  simp only [Pi.mul_apply]
  exact lintegral_subtype_comap measurableSet_Ioi (fun ρ => ENNReal.ofReal (ρ ^ n) * G ρ)

private lemma lintegral_unitUniform_radial (d : ℕ) (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    (F : ℝ → ℝ≥0∞) :
    ∫⁻ w, F (r * w ^ (1 / (d : ℝ))) ∂unitUniform =
      ENNReal.ofReal (d / r ^ d) * ∫⁻ ρ in Ioc 0 r, ENNReal.ofReal (ρ ^ (d - 1)) * F ρ := by
  have hd0 : d ≠ 0 := by omega
  have himg : (fun ρ : ℝ => (ρ / r) ^ d) '' Ioc 0 r = Ioc 0 1 := by
    ext w
    constructor
    · rintro ⟨ρ, ⟨h0, h1⟩, rfl⟩
      exact ⟨by positivity, pow_le_one₀ (by positivity) ((div_le_one hr).mpr h1)⟩
    · rintro ⟨h0, h1⟩
      refine ⟨r * w ^ (1 / (d : ℝ)), ⟨by positivity, ?_⟩, ?_⟩
      · calc r * w ^ (1 / (d : ℝ)) ≤ r * 1 := by
              gcongr; exact Real.rpow_le_one h0.le h1 (by positivity)
          _ = r := mul_one r
      · simp only
        rw [mul_div_cancel_left₀ _ hr.ne', one_div, Real.rpow_inv_natCast_pow h0.le hd0]
  have hderiv : ∀ ρ ∈ Ioc 0 r, HasDerivWithinAt (fun ρ : ℝ => (ρ / r) ^ d)
      ((d : ℝ) * (ρ / r) ^ (d - 1) * (1 / r)) (Ioc 0 r) ρ :=
    fun ρ _ => (((hasDerivAt_id' ρ).div_const r).pow d).hasDerivWithinAt
  have hinj : InjOn (fun ρ : ℝ => (ρ / r) ^ d) (Ioc 0 r) := by
    intro x hx y hy hxy
    have hx0 : 0 ≤ x / r := by have := hx.1; positivity
    have hy0 : 0 ≤ y / r := by have := hy.1; positivity
    have := (pow_left_inj₀ hx0 hy0 hd0).mp hxy
    field_simp at this
    exact this
  have key := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioc hderiv hinj
    (fun w => F (r * w ^ (1 / (d : ℝ))))
  rw [himg] at key
  rw [unitUniform, key, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro ρ hρ
  have hρ0 : 0 ≤ ρ := hρ.1.le
  have hroot : r * ((ρ / r) ^ d) ^ (1 / (d : ℝ)) = ρ := by
    rw [one_div, Real.pow_rpow_inv_natCast (by positivity) hd0, mul_div_cancel₀ _ hr.ne']
  simp only [hroot]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [abs_of_nonneg (by positivity)]
  have hrd : r ^ d = r ^ (d - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel hd]
  rw [hrd, div_pow]
  field_simp

private lemma ballPoint_polar (d : ℕ) (r w : ℝ) (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (ρ : Ioi (0 : ℝ)) :
    ballPoint d r ((ρ : ℝ) • (ω : EuclideanSpace ℝ (Fin d))) w =
      (r * w ^ (1 / (d : ℝ))) • (ω : EuclideanSpace ℝ (Fin d)) := by
  unfold ballPoint
  have hρ : 0 < (ρ : ℝ) := ρ.2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ, norm_eq_of_mem_sphere ω, mul_one, smul_smul]
  congr 1
  field_simp

/-- The uniform law on the closed ball `B^d_2(r)`. -/
def ballUniform (d : ℕ) (r : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r))⁻¹ •
    volume.restrict (Metric.closedBall 0 r)

/-- Radial formula: if `G ∼ N(0, I_d)` and `W ∼ Unif(0,1]` are independent, then
`r W^{1/d} G/‖G‖₂` is uniform on `B^d_2(r)`. -/
theorem ballPoint_law (d : ℕ) (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod unitUniform).map
      (fun z => ballPoint d r z.1 z.2) = ballUniform d r := by
  have := nontrivial_euclid d hd
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d)) with hγ
  set σ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere with hσ
  set lam := Measure.volumeIoiPow (d - 1) with hlam
  set C := ∫⁻ ρ, gaussRadial d (ρ : ℝ) ∂lam with hC
  set V := volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) with hV
  set K : (EuclideanSpace ℝ (Fin d) → ℝ≥0∞) → ℝ≥0∞ := fun f =>
    ∫⁻ p, (Iic r).indicator (fun ρ => f (ρ • (p.1 : EuclideanSpace ℝ (Fin d)))) (p.2 : ℝ)
      ∂(σ.prod lam) with hKdef
  have hrp : Measurable (fun w : ℝ => w ^ (1 / (d : ℝ))) := measurable_id.pow_const _
  have hΦ : Measurable (fun z : EuclideanSpace ℝ (Fin d) × ℝ => ballPoint d r z.1 z.2) := by
    unfold ballPoint; fun_prop
  have hK : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞, Measurable f →
      ∫⁻ ω, (∫⁻ ρ in Ioc 0 r, ENNReal.ofReal (ρ ^ (d - 1)) *
        f (ρ • (ω : EuclideanSpace ℝ (Fin d)))) ∂σ = K f := by
    intro f hf
    have hmeas : Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ) =>
        (Iic r).indicator (fun ρ => f (ρ • (p.1 : EuclideanSpace ℝ (Fin d)))) (p.2 : ℝ)) := by
      have h2 : Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ) =>
          f ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin d)))) := by fun_prop
      have h3 : MeasurableSet {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ) |
          (p.2 : ℝ) ∈ Iic r} :=
        measurableSet_Iic.preimage (measurable_subtype_coe.comp measurable_snd)
      convert h2.indicator h3 using 1
      funext p
      by_cases hp : (p.2 : ℝ) ∈ Iic r
      · rw [indicator_of_mem hp, indicator_of_mem (show p ∈ _ from hp)]
      · rw [indicator_of_notMem hp, indicator_of_notMem (show p ∉ _ from hp)]
    simp only [hKdef]
    rw [lintegral_prod _ hmeas.aemeasurable]
    apply lintegral_congr
    intro ω
    have hG : Measurable ((Iic r).indicator (fun ρ : ℝ => f (ρ • (ω : EuclideanSpace ℝ (Fin d))))) :=
      (hf.comp (by fun_prop)).indicator measurableSet_Iic
    rw [lintegral_volumeIoiPow (d - 1) _ hG]
    have hpt : ∀ ρ : ℝ, ENNReal.ofReal (ρ ^ (d - 1)) *
        (Iic r).indicator (fun t => f (t • (ω : EuclideanSpace ℝ (Fin d)))) ρ =
        (Iic r).indicator (fun t => ENNReal.ofReal (t ^ (d - 1)) *
          f (t • (ω : EuclideanSpace ℝ (Fin d)))) ρ := by
      intro ρ
      by_cases h : ρ ∈ Iic r
      · rw [indicator_of_mem h, indicator_of_mem h]
      · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
    simp_rw [hpt]
    rw [setLIntegral_indicator measurableSet_Iic, inter_comm, Ioi_inter_Iic]
  have hψ : Measurable (fun x : EuclideanSpace ℝ (Fin d) => gaussRadial d ‖x‖) :=
    (measurable_gaussRadial d).comp measurable_norm
  have hL : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞, Measurable f →
      ∫⁻ z, f (ballPoint d r z.1 z.2) ∂(γ.prod unitUniform) =
        C * ENNReal.ofReal (d / r ^ d) * K f := by
    intro f hf
    have hfΦ : Measurable (fun z : EuclideanSpace ℝ (Fin d) × ℝ => f (ballPoint d r z.1 z.2)) :=
      hf.comp hΦ
    rw [lintegral_prod_symm _ hfΦ.aemeasurable]
    have inner : ∀ w : ℝ, ∫⁻ g, f (ballPoint d r g w) ∂γ =
        (∫⁻ ω, f ((r * w ^ (1 / (d : ℝ))) • (ω : EuclideanSpace ℝ (Fin d))) ∂σ) * C := by
      intro w
      have hfw : Measurable (fun g : EuclideanSpace ℝ (Fin d) => f (ballPoint d r g w)) :=
        hf.comp (hΦ.comp (measurable_id.prodMk measurable_const))
      rw [hγ, stdGaussian_eq_withDensity, lintegral_withDensity_eq_lintegral_mul _ hψ hfw]
      simp only [Pi.mul_apply]
      rw [lintegral_polar d hd]
      have hpt : ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × Ioi (0 : ℝ),
          gaussRadial d ‖(p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin d))‖ *
            f (ballPoint d r ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin d))) w) =
          f ((r * w ^ (1 / (d : ℝ))) • (p.1 : EuclideanSpace ℝ (Fin d))) *
            gaussRadial d (p.2 : ℝ) := by
        intro p
        rw [ballPoint_polar, norm_smul, Real.norm_eq_abs, abs_of_pos p.2.2,
          norm_eq_of_mem_sphere p.1, mul_one, mul_comm]
      simp_rw [hpt]
      exact lintegral_prod_mul
        (f := fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
          f ((r * w ^ (1 / (d : ℝ))) • (ω : EuclideanSpace ℝ (Fin d))))
        (g := fun ρ : Ioi (0 : ℝ) => gaussRadial d (ρ : ℝ))
        (hf.comp (by fun_prop)).aemeasurable
        ((measurable_gaussRadial d).comp measurable_subtype_coe).aemeasurable
    simp only
    simp_rw [inner]
    have hJ : Measurable (fun w : ℝ =>
        ∫⁻ ω, f ((r * w ^ (1 / (d : ℝ))) • (ω : EuclideanSpace ℝ (Fin d))) ∂σ) :=
      Measurable.lintegral_prod_right'
        (f := fun q : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
          f ((r * q.1 ^ (1 / (d : ℝ))) • (q.2 : EuclideanSpace ℝ (Fin d)))) (hf.comp (by fun_prop))
    rw [lintegral_mul_const _ hJ]
    have hswap : AEMeasurable (Function.uncurry fun (w : ℝ)
        (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) =>
          f ((r * w ^ (1 / (d : ℝ))) • (ω : EuclideanSpace ℝ (Fin d)))) (unitUniform.prod σ) :=
      (hf.comp (by fun_prop)).aemeasurable
    rw [lintegral_lintegral_swap hswap]
    have hrad : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∫⁻ w, f ((r * w ^ (1 / (d : ℝ))) • (ω : EuclideanSpace ℝ (Fin d))) ∂unitUniform =
          ENNReal.ofReal (d / r ^ d) * ∫⁻ ρ in Ioc 0 r, ENNReal.ofReal (ρ ^ (d - 1)) *
            f (ρ • (ω : EuclideanSpace ℝ (Fin d))) :=
      fun ω => lintegral_unitUniform_radial d hd hr
        (fun t => f (t • (ω : EuclideanSpace ℝ (Fin d))))
    simp_rw [hrad]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hK f hf]
    ring
  have hR : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞, Measurable f →
      ∫⁻ x, f x ∂ballUniform d r = V⁻¹ * K f := by
    intro f hf
    rw [ballUniform, lintegral_smul_measure, ← lintegral_indicator measurableSet_closedBall,
      lintegral_polar d hd, smul_eq_mul]
    congr 1
    apply lintegral_congr
    intro p
    have hmem : (p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin d)) ∈ Metric.closedBall 0 r ↔
        (p.2 : ℝ) ∈ Iic r := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos p.2.2,
        norm_eq_of_mem_sphere p.1, mul_one, mem_Iic]
    by_cases h : (p.2 : ℝ) ∈ Iic r
    · rw [indicator_of_mem (hmem.mpr h), indicator_of_mem h]
    · rw [indicator_of_notMem (fun h' => h (hmem.mp h')), indicator_of_notMem h]
  have hV0 : V ≠ 0 := (Metric.measure_closedBall_pos volume 0 hr).ne'
  have hVt : V ≠ ⊤ := measure_closedBall_lt_top.ne
  have h1L : C * ENNReal.ofReal (d / r ^ d) * K (fun _ => 1) = 1 := by
    rw [← hL _ measurable_const, lintegral_const, measure_univ, mul_one]
  have h1R : V⁻¹ * K (fun _ => 1) = 1 := by
    rw [← hR _ measurable_const, lintegral_const, one_mul, ballUniform, Measure.smul_apply,
      Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel hV0 hVt]
  have hA : C * ENNReal.ofReal (d / r ^ d) = V⁻¹ := by
    rw [ENNReal.eq_inv_of_mul_eq_one_left h1L]
    exact (ENNReal.eq_inv_of_mul_eq_one_left h1R).symm
  ext S hS
  have hind : Measurable (S.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)) :=
    measurable_one.indicator hS
  rw [← lintegral_indicator_one hS, lintegral_map hind hΦ, hL _ hind, hA, ← hR _ hind,
    lintegral_indicator_one hS]

private lemma measurable_ballPoint (d : ℕ) (r : ℝ) :
    Measurable (fun z : EuclideanSpace ℝ (Fin d) × ℝ => ballPoint d r z.1 z.2) := by
  have hrp : Measurable (fun w : ℝ => w ^ (1 / (d : ℝ))) := measurable_id.pow_const _
  unfold ballPoint; fun_prop

/-- The ideal ball point `U = r W^{1/d} G/‖G‖₂` built from the continuous inputs of the ball
source is uniform on `B^d_2(r)`. -/
theorem ballInput_law (d : ℕ) (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    (ballInputLaw d).map (fun p => ballPoint d r (boxMullerVec d p.1) p.2) = ballUniform d r := by
  have hfac : (fun p : (Fin (numPairs d) → ℝ × ℝ) × ℝ => ballPoint d r (boxMullerVec d p.1) p.2) =
      (fun z : EuclideanSpace ℝ (Fin d) × ℝ => ballPoint d r z.1 z.2) ∘
        Prod.map (boxMullerVec d) id := rfl
  rw [hfac, ← Measure.map_map (measurable_ballPoint d r)
      ((measurable_boxMullerVec d).prodMap measurable_id), ballInputLaw,
    ← Measure.map_prod_map _ _ (measurable_boxMullerVec d) measurable_id, boxMullerVec_law,
    Measure.map_id]
  exact ballPoint_law d hd hr

/-- Lemma A.31 (uniform-ball source): at `q = k + ⌈log₂(d+1)⌉ + ⌈log₂(1+r)⌉ + 20` and for `Ĝ`,
`â`, `D` meeting the evaluation tolerances, the ideal point `U = r W^{1/d} G/‖G‖₂` is uniform on
`B^d_2(r)`, the rounded inputs have the law of the finite tape, `Û = r â Ĝ/D` lies in `B^d_2(r)`
on every tape, and `P{‖Û − U‖₂ > 2^{-k}} ≤ 2^{-k}` under the rounding coupling. -/
theorem lemmaA31_ball (d k : ℕ) (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r)
    (approx : (Fin (numPairs d) → Fin (gridSize (ballPrecision d k r)) ×
      Fin (gridSize (ballPrecision d k r))) → EuclideanSpace ℝ (Fin d))
    (happrox : ∀ t i, |approx t i - finiteBoxMuller (ballPrecision d k r) d t i| ≤
      1 / (2 : ℝ) ^ (3 * ballPrecision d k r))
    (ahat : Fin (gridSize (ballPrecision d k r)) → ℝ)
    (hahat : ∀ c, 0 ≤ ahat c ∧ ahat c ≤ dyadicU (ballPrecision d k r) c ^ (1 / (d : ℝ)) ∧
      dyadicU (ballPrecision d k r) c ^ (1 / (d : ℝ)) - ahat c ≤
        1 / (2 : ℝ) ^ (3 * ballPrecision d k r))
    (Dn : EuclideanSpace ℝ (Fin d) → ℝ)
    (hDn : ∀ x, ‖x‖ ≤ Dn x ∧ Dn x ≤ ‖x‖ + 1 / (2 : ℝ) ^ (3 * ballPrecision d k r)) :
    (ballInputLaw d).map (fun p => ballPoint d r (boxMullerVec d p.1) p.2) = ballUniform d r ∧
    (ballInputLaw d).map (ballTapeOf (ballPrecision d k r) d) =
      ballTapeLaw (ballPrecision d k r) d ∧
    (∀ t c, ‖finiteBall d r (approx t) (ahat c) (Dn (approx t))‖ ≤ r) ∧
    ballInputLaw d {p | 1 / (2 : ℝ) ^ k <
      ‖finiteBall d r (approx (tapeOf (ballPrecision d k r) d p.1))
          (ahat (roundU (ballPrecision d k r) p.2))
          (Dn (approx (tapeOf (ballPrecision d k r) d p.1))) -
        ballPoint d r (boxMullerVec d p.1) p.2‖} ≤
      ENNReal.ofReal (1 / (2 : ℝ) ^ k) :=
  ⟨ballInput_law d hd hr,
    lemmaA31_ball_coupling d k hd hr.le approx happrox ahat hahat Dn hDn⟩

end

end PurePrivacy1694.KSFinite
