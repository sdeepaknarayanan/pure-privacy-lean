import Solutions.KSWalkSimulation

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Metric
open scoped ENNReal

/-!
# Finite Gaussian-reference simulation (Lemma A.34)

Submitted paper #1694, "Pure privacy for structured problems in polynomial time", Appendix A,
Lemma A.34 (Finite Gaussian-reference simulation), printed p.245 (proof p.246), with the constant
(A.48), the bound (A.49) and the choice `v = σ²/(αn)`, `K_ref = 12n` that follows the proof; the
reference law is the one of (A.53), printed p.247.

## Notation

* `E n = ℝⁿ`. `gaussLaw n v` is `N(0, v Iₙ)`, the law of `n` independent `N(0, v)` coordinates
  (the law of Lemma A.31, variance `v`).
* `firstIn R K ys` is the first of the proposals `ys 0, …, ys (K-1)` in the closed ball
  `B(R) = closedBall 0 R`, and `0` if none is in it. `firstLaw γ R K` is its law for `K`
  independent `γ`-proposals, and `refLaw n v R K = firstLaw (gaussLaw n v) R K` is the reference
  sampler of (A.53) before rounding.
* The rounding scale `M` of (A.46) is called `Mr` (as in `KSWalkSimulation`); `roundKernel Mr` is
  the ideal label kernel and `coinLaw (rProb y)` the finite label coins.
* `gaussFactor n R v = 2n 2ⁿ (R+1)ⁿ⁻¹ max{1, v⁻¹}ⁿ` is `𝓑^Gauss_n` of (A.48).

## Main results

* `firstLaw_succ`, `firstLaw_eq_mixture`, `refLaw_eq_mixture`: the reference law is
  `(1 − r) · N(0, vI)[· | B(R)] + r · δ₀` with `r = (1 − p_R)^K`, `p_R = N(0, vI)(B(R))`, the
  form used in (A.53); `firstLaw_allFail` identifies `r` as the probability that all proposals
  fail, and `refLabelLaw_eq_mixture` is the same identity after rounding, where rounding `0`
  gives uniform labels (`roundKernel_zero_singleton`).
* `gaussLaw_le_volume`: `N(0, vI)(A) ≤ (2πv)^{-n/2} vol(A)`.
* `gaussLaw_shell_le`: the Gaussian shell bound `N(0, vI){|‖y‖ − R| ≤ ϑ} ≤ ϑ 𝓑^Gauss_n` for
  `0 ≤ ϑ ≤ min{1, R/2}`.
* `lemmaA34_core`: the coupling bound `K ϑ (1 + 𝓑) + n ϑ/(2Mr) + n ϑ` for any proposal law with a
  shell bound `𝓑`, any source with the coupling property of Lemma A.31 and any rounding
  coins within `ϑ` of (A.46).
* `lemmaA34_abstract`: (A.49) for any source with the A.31 coupling property for `N(0, vI)`.
* `lemmaA34`: (A.49) with the variance-`v` source of Lemma A.31 (`lemmaA31_variance`);
  `lemmaA34_canonical`: the same after any map of the labels (canonicalization).
* `finiteRefLaw_eq_tape`, `finiteRefLabel_eq_tape`: the finite reference reads a uniform finite
  tape (the A.31 tapes of the proposals and the `8c`-bit rounding-coin integers).
* `lemmaA34_paper`: the instance `v = σ²/(αn)`, `K_ref = 12n`. `labelError_le_pow`: the label
  error is at most `2^{-m}` once `k ≥ m + ⌈log₂ ⌈C⌉⌉`. `refReject_le`, `refReject_paper`:
  `r ≤ 16^{-K}` when `nv ≤ R²/16` (Markov), hence `r ≤ 16^{-12n} ≤ e^{-12n}` and `r ≤ 1/2` under the
  radius condition `R² ≥ 16(1 + σ²/α)` of (8.30) and (A.20).

## Not covered

Bit-operation and fair-bit counts, and the rational interval evaluations behind `shat`, `approx`
and `rProb` (Lemma A.30); they enter only through the stated error tolerances.
-/

namespace PurePrivacy1694.KSRefSim

open PurePrivacy1694.Cited PurePrivacy1694.KSFinite PurePrivacy1694.KSWalkSim

noncomputable section

variable {n : ℕ}

/-! ## The first accepted proposal -/

section First

open Classical in
/-- The first of the proposals `ys 0, …, ys (K-1)` that lies in the closed ball `B(0,R)`, and `0`
if none does. -/
def firstIn (R : ℝ) : (K : ℕ) → (Fin K → E n) → E n
  | 0, _ => 0
  | K + 1, ys => if ys 0 ∈ closedBall (0 : E n) R then ys 0 else firstIn R K (fun j => ys j.succ)

/-- The selection of the first accepted proposal is measurable. -/
theorem measurable_firstIn (R : ℝ) : ∀ K, Measurable (firstIn (n := n) R K)
  | 0 => measurable_const
  | K + 1 => by
      have h0 : Measurable (fun ys : Fin (K + 1) → E n => ys 0) := measurable_pi_apply 0
      have ht : Measurable (fun ys : Fin (K + 1) → E n => fun j : Fin K => ys j.succ) :=
        measurable_pi_lambda _ fun j => measurable_pi_apply j.succ
      exact Measurable.ite (h0 measurableSet_closedBall) h0 ((measurable_firstIn R K).comp ht)

/-- The exact support test `‖y‖² ≤ R²` of the finite algorithm is membership in `B(0,R)`. -/
theorem mem_closedBall_iff_sq {R : ℝ} (hR : 0 ≤ R) (y : E n) :
    y ∈ closedBall (0 : E n) R ↔ ‖y‖ ^ 2 ≤ R ^ 2 := by
  rw [mem_closedBall_zero_iff]
  exact (pow_le_pow_iff_left₀ (norm_nonneg y) hR two_ne_zero).symm

/-- If corresponding proposals make the same decision and are within `ϑ`, the first accepted
proposals are within `ϑ` (both are `0` when all proposals fail). -/
theorem firstIn_close {R ϑ : ℝ} (hϑ : 0 ≤ ϑ) : ∀ (K : ℕ) (ys zs : Fin K → E n),
    (∀ j, (ys j ∈ closedBall (0 : E n) R ↔ zs j ∈ closedBall (0 : E n) R) ∧
      ‖ys j - zs j‖ ≤ ϑ) →
    ‖firstIn R K ys - firstIn R K zs‖ ≤ ϑ
  | 0, _, _, _ => by simp [firstIn, hϑ]
  | K + 1, ys, zs, h => by
      simp only [firstIn]
      by_cases hy : ys 0 ∈ closedBall (0 : E n) R
      · have hz : zs 0 ∈ closedBall (0 : E n) R := (h 0).1.mp hy
        rw [if_pos hy, if_pos hz]
        exact (h 0).2
      · have hz : zs 0 ∉ closedBall (0 : E n) R := fun hz => hy ((h 0).1.mpr hz)
        rw [if_neg hy, if_neg hz]
        exact firstIn_close hϑ K _ _ fun j => h j.succ

/-- A point at distance more than `ϑ` from the sphere `‖y‖ = R` makes the same support decision
as every point within `ϑ` of it. -/
theorem mem_iff_of_far {R ϑ : ℝ} {y yh : E n} (hyy : ‖yh - y‖ ≤ ϑ) (hfar : ϑ < |‖y‖ - R|) :
    (y ∈ closedBall (0 : E n) R ↔ yh ∈ closedBall (0 : E n) R) := by
  rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff]
  have h1 : |‖yh‖ - ‖y‖| ≤ ϑ := (abs_norm_sub_norm_le yh y).trans hyy
  rw [abs_le] at h1
  rcases lt_abs.mp hfar with h | h
  · constructor <;> intro h' <;> linarith
  · constructor <;> intro h' <;> linarith

/-- The law of the first of `K` independent `γ`-proposals in `B(0,R)`, and `0` if all fail. -/
def firstLaw (γ : Measure (E n)) [IsProbabilityMeasure γ] (R : ℝ) (K : ℕ) : Measure (E n) :=
  (Measure.pi fun _ : Fin K => γ).map (firstIn R K)

/-- The first-accepted law is a probability law. -/
instance firstLaw_isProbability (γ : Measure (E n)) [IsProbabilityMeasure γ] (R : ℝ) (K : ℕ) :
    IsProbabilityMeasure (firstLaw γ R K) :=
  Measure.isProbabilityMeasure_map (measurable_firstIn R K).aemeasurable

/-- No proposal is needed: the output is `0`. -/
theorem firstLaw_zero (γ : Measure (E n)) [IsProbabilityMeasure γ] (R : ℝ) :
    firstLaw γ R 0 = Measure.dirac 0 := by
  have : firstIn (n := n) R 0 = fun _ => 0 := by funext ys; rfl
  rw [firstLaw, this, Measure.map_const, measure_univ, one_smul]

/-- One more proposal: accept it if it is in `B(0,R)`, otherwise run the remaining `K`. -/
theorem firstLaw_succ (γ : Measure (E n)) [IsProbabilityMeasure γ] (R : ℝ) (K : ℕ) :
    firstLaw γ R (K + 1) =
      γ.restrict (closedBall 0 R) + γ (closedBall 0 R)ᶜ • firstLaw γ R K := by
  set B := closedBall (0 : E n) R with hB
  have hBm : MeasurableSet B := measurableSet_closedBall
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (K + 1) => γ) 0
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) => E n) 0 with he
  classical
  set g : E n × (Fin K → E n) → E n := fun p => if p.1 ∈ B then p.1 else firstIn R K p.2 with hg
  have hgm : Measurable g :=
    Measurable.ite (measurable_fst hBm) measurable_fst ((measurable_firstIn R K).comp measurable_snd)
  have hfac : firstIn R (K + 1) = g ∘ e := by
    funext ys
    simp only [Function.comp_apply, hg, he, MeasurableEquiv.piFinSuccAbove, firstIn]
    rfl
  ext A hA
  rw [firstLaw, hfac, ← Measure.map_map hgm e.measurable, hmp.map_eq, Measure.map_apply hgm hA,
    Measure.add_apply, Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul, firstLaw,
    Measure.map_apply (measurable_firstIn R K) hA]
  have hset : g ⁻¹' A = ((A ∩ B) ×ˢ Set.univ) ∪ (Bᶜ ×ˢ (firstIn R K ⁻¹' A)) := by
    ext p
    simp only [Set.mem_preimage, hg, Set.mem_union, Set.mem_prod, Set.mem_inter_iff,
      Set.mem_univ, and_true, Set.mem_compl_iff]
    by_cases hp : p.1 ∈ B
    · simp [hp]
    · simp [hp]
  have hdisj : Disjoint ((A ∩ B) ×ˢ (Set.univ : Set (Fin K → E n))) (Bᶜ ×ˢ (firstIn R K ⁻¹' A)) := by
    rw [Set.disjoint_left]
    rintro p ⟨⟨_, hpB⟩, _⟩ ⟨hpB', _⟩
    exact hpB' hpB
  rw [hset, measure_union hdisj ((hBm.compl).prod (measurable_firstIn R K hA)),
    Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one]

/-- `γ` restricted to `B` is `γ(B)` times `γ` conditioned on `B`. -/
theorem restrict_eq_smul_cond (γ : Measure (E n)) [IsFiniteMeasure γ] (B : Set (E n)) :
    γ.restrict B = γ B • γ[|B] := by
  by_cases h0 : γ B = 0
  · rw [h0, zero_smul]
    exact Measure.restrict_eq_zero.mpr h0
  · rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel h0 (measure_ne_top γ B),
      one_smul]

/-- **The reference law as a mixture** (the form used in (A.53)): the law of the first of `K`
independent `γ`-proposals in `B(0,R)`, else `0`, is
`(1 − r) · γ[· | B(0,R)] + r · δ₀` with `r = (1 − γ(B(0,R)))^K`. -/
theorem firstLaw_eq_mixture (γ : Measure (E n)) [IsProbabilityMeasure γ] (R : ℝ) (K : ℕ) :
    firstLaw γ R K =
      (1 - (1 - γ (closedBall 0 R)) ^ K) • γ[|closedBall 0 R] +
        (1 - γ (closedBall 0 R)) ^ K • Measure.dirac 0 := by
  set B := closedBall (0 : E n) R with hB
  have hBm : MeasurableSet B := measurableSet_closedBall
  rw [← prob_compl_eq_one_sub hBm]
  set q := γ Bᶜ with hq
  have hq1 : q ≤ 1 := prob_le_one
  have hqtop : q ≠ ∞ := measure_ne_top γ _
  have hsum : γ B + q = 1 := by rw [hq, measure_add_measure_compl hBm, measure_univ]
  induction K with
  | zero => rw [firstLaw_zero, pow_zero, tsub_self, zero_smul, zero_add, one_smul]
  | succ K ih =>
    rw [firstLaw_succ, ih, restrict_eq_smul_cond γ B]
    have hcoef : γ B + q * (1 - q ^ K) = 1 - q ^ (K + 1) := by
      rw [ENNReal.mul_sub (fun _ _ => hqtop), mul_one, ← pow_succ',
        ← (ENNReal.cancel_of_ne (ENNReal.pow_ne_top hqtop)).add_tsub_assoc_of_le
          (pow_le_of_le_one zero_le hq1 (Nat.succ_ne_zero K)), hsum]
    rw [← hcoef]
    ext A hA
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    ring

/-- The weight `r = (1 − γ(B(0,R)))^K` of the point `0` is the probability that all `K`
proposals fail. -/
theorem firstLaw_allFail (γ : Measure (E n)) [IsProbabilityMeasure γ] (R : ℝ) (K : ℕ) :
    (Measure.pi fun _ : Fin K => γ) {ys | ∀ j, ys j ∉ closedBall (0 : E n) R} =
      (1 - γ (closedBall 0 R)) ^ K := by
  have hset : {ys : Fin K → E n | ∀ j, ys j ∉ closedBall (0 : E n) R} =
      Set.univ.pi fun _ => (closedBall (0 : E n) R)ᶜ := by
    ext ys; simp
  rw [hset, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    prob_compl_eq_one_sub measurableSet_closedBall]

end First

/-! ## The Gaussian proposal law and its shell bound -/

section Gaussian

/-- `N(0, v Iₙ)` on `ℝⁿ`: the law of `n` independent `N(0, v)` coordinates (the law of the
variance-`v` source of Lemma A.31). -/
def gaussLaw (n : ℕ) (v : ℝ) : Measure (E n) :=
  (Measure.pi fun _ : Fin n => gaussianReal 0 v.toNNReal).map (WithLp.toLp 2)

/-- `N(0, v Iₙ)` is a probability law. -/
instance gaussLaw_isProbability (v : ℝ) : IsProbabilityMeasure (gaussLaw n v) :=
  Measure.isProbabilityMeasure_map (WithLp.measurable_toLp 2 _).aemeasurable

/-- The ideal reference sampler of (A.53) before rounding: the first of `K` independent
`N(0, v Iₙ)` proposals in `B(0,R)`, and `0` if all fail. -/
def refLaw (n : ℕ) (v R : ℝ) (K : ℕ) : Measure (E n) := firstLaw (gaussLaw n v) R K

/-- **(A.53) before rounding.** The reference law is
`(1 − r) · N(0, vI)[· | B(0,R)] + r · δ₀` with `r = (1 − p_R)^K`, `p_R = N(0, vI)(B(0,R))`. -/
theorem refLaw_eq_mixture (n : ℕ) (v R : ℝ) (K : ℕ) :
    refLaw n v R K =
      (1 - (1 - gaussLaw n v (closedBall 0 R)) ^ K) • (gaussLaw n v)[|closedBall 0 R] +
        (1 - gaussLaw n v (closedBall 0 R)) ^ K • Measure.dirac 0 :=
  firstLaw_eq_mixture _ R K

/-- The rational constant `𝓑^Gauss_n = 2n 2ⁿ (R+1)ⁿ⁻¹ max{1, v⁻¹}ⁿ` of (A.48), over any linearly
ordered field. -/
def gaussFactor {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] (n : ℕ) (R v : 𝕜) : 𝕜 :=
  2 * n * 2 ^ n * (R + 1) ^ (n - 1) * max 1 v⁻¹ ^ n

/-- For rational inputs, `𝓑^Gauss_n` is the cast of the rational number given by (A.48). -/
theorem gaussFactor_ratCast (n : ℕ) (R v : ℚ) :
    ((gaussFactor n R v : ℚ) : ℝ) = gaussFactor n (R : ℝ) v := by
  simp only [gaussFactor]
  push_cast
  rfl

private lemma lintegral_pi_prod' (m : ℕ) (g : Fin m → ℝ → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x, ∏ i, g i (x i) ∂(Measure.pi fun _ : Fin m => (volume : Measure ℝ)) =
      ∏ i, ∫⁻ y, g i y := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ)) 0
    have hF : Measurable (fun x : Fin (m + 1) → ℝ => ∏ i, g i (x i)) :=
      Finset.measurable_prod _ (fun i _ => (hg i).comp (measurable_pi_apply i))
    rw [← (hmp.symm _).lintegral_comp hF]
    have hpt : ∀ p : ℝ × (Fin m → ℝ),
        ∏ i, g i ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm p i) =
          g 0 p.1 * ∏ j : Fin m, g j.succ (p.2 j) := by
      intro p
      rw [Fin.prod_univ_succ]
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp_rw [hpt]
    have hG : Measurable (fun z : Fin m → ℝ => ∏ j : Fin m, g j.succ (z j)) :=
      Finset.measurable_prod _ (fun j _ => (hg j.succ).comp (measurable_pi_apply j))
    rw [lintegral_prod_mul (f := g 0) (g := fun z : Fin m → ℝ => ∏ j : Fin m, g j.succ (z j))
      (hg 0).aemeasurable hG.aemeasurable,
      ih (fun j => g j.succ) (fun j => hg j.succ), Fin.prod_univ_succ]

private lemma pi_gaussian_withDensity (m : ℕ) {w : NNReal} (hw : w ≠ 0) :
    Measure.pi (fun _ : Fin m => gaussianReal 0 w) =
      (Measure.pi fun _ : Fin m => (volume : Measure ℝ)).withDensity
        (fun x => ∏ i, gaussianPDF 0 w (x i)) := by
  refine Measure.pi_eq (fun s hs => ?_)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : (Set.univ.pi s).indicator (fun x => ∏ i, gaussianPDF 0 w (x i)) =
      fun x => ∏ i, (s i).indicator (gaussianPDF 0 w) (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl (fun i _ => (Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm)
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [hind, lintegral_pi_prod' m _ (fun i => (measurable_gaussianPDF 0 w).indicator (hs i))]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [lintegral_indicator (hs i), gaussianReal_of_var_ne_zero _ hw, withDensity_apply _ (hs i)]

private lemma gaussianPDF_le {v : ℝ} (hv : 0 < v) (x : ℝ) :
    gaussianPDF 0 v.toNNReal x ≤ ENNReal.ofReal (Real.sqrt (2 * Real.pi * v))⁻¹ := by
  rw [gaussianPDF]
  apply ENNReal.ofReal_le_ofReal
  rw [gaussianPDFReal, Real.coe_toNNReal _ hv.le]
  have he : Real.exp (-(x - 0) ^ 2 / (2 * v)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_div]
    exact neg_nonpos.mpr (by positivity)
  have h0 : 0 ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ := by positivity
  calc (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * v))
      ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ * 1 := mul_le_mul_of_nonneg_left he h0
    _ = _ := mul_one _

/-- The density of `N(0, v Iₙ)` is at most `(2πv)^{-n/2}`: `N(0, vI)(A) ≤ (2πv)^{-n/2} vol(A)`. -/
theorem gaussLaw_le_volume {v : ℝ} (hv : 0 < v) {A : Set (E n)} (hA : MeasurableSet A) :
    gaussLaw n v A ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹ ^ n) * volume A := by
  have hw : v.toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact hv
  have hmp := PiLp.volume_preserving_toLp (Fin n)
  have hpre : MeasurableSet (WithLp.toLp 2 ⁻¹' A : Set (Fin n → ℝ)) :=
    (WithLp.measurable_toLp 2 _) hA
  rw [gaussLaw, Measure.map_apply (WithLp.measurable_toLp 2 _) hA, pi_gaussian_withDensity n hw,
    withDensity_apply _ hpre]
  calc ∫⁻ x in WithLp.toLp 2 ⁻¹' A, ∏ i, gaussianPDF 0 v.toNNReal (x i)
        ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ))
      ≤ ∫⁻ _x in WithLp.toLp 2 ⁻¹' A, ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹ ^ n)
        ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ)) := by
        refine lintegral_mono fun x => ?_
        calc ∏ i, gaussianPDF 0 v.toNNReal (x i)
            ≤ ∏ _i : Fin n, ENNReal.ofReal (Real.sqrt (2 * Real.pi * v))⁻¹ :=
              Finset.prod_le_prod' fun i _ => gaussianPDF_le hv (x i)
          _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹ ^ n) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
                ENNReal.ofReal_pow (by positivity)]
    _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹ ^ n) *
          (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) (WithLp.toLp 2 ⁻¹' A) :=
        setLIntegral_const _ _
    _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹ ^ n) * volume A := by
        rw [← volume_pi, hmp.measure_preimage hA.nullMeasurableSet]

private lemma gaussConst_le {v : ℝ} (hv : 0 < v) :
    (Real.sqrt (2 * Real.pi * v))⁻¹ ≤ max 1 v⁻¹ := by
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  rcases le_total 1 v with h | h
  · have h1 : 1 ≤ Real.sqrt (2 * Real.pi * v) := by
      rw [Real.one_le_sqrt]
      nlinarith
    exact (inv_le_one_of_one_le₀ h1).trans (le_max_left _ _)
  · have hsq : v ≤ Real.sqrt (2 * Real.pi * v) := by
      calc v = Real.sqrt (v ^ 2) := (Real.sqrt_sq hv.le).symm
        _ ≤ Real.sqrt (2 * Real.pi * v) := Real.sqrt_le_sqrt (by nlinarith)
    exact (inv_anti₀ hv hsq).trans (le_max_right _ _)

private lemma volume_box (a b : Fin n → ℝ) :
    volume {x : E n | ∀ j, a j ≤ x j ∧ x j ≤ b j} = ∏ j, ENNReal.ofReal (b j - a j) := by
  have hset : {x : E n | ∀ j, a j ≤ x j ∧ x j ≤ b j} = WithLp.ofLp ⁻¹' Set.Icc a b := by
    ext x
    simp [Pi.le_def, forall_and]
  rw [hset, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]

/-- `vol(Bⁿ₂) ≤ 2ⁿ`: the unit ball lies in the cube `[−1, 1]ⁿ`. -/
theorem volume_unitBall_le : volume (ball (0 : E n) 1) ≤ ENNReal.ofReal (2 ^ n) := by
  have hsub : ball (0 : E n) 1 ⊆ {x : E n | ∀ j, (fun _ => (-1 : ℝ)) j ≤ x j ∧ x j ≤ (fun _ => 1) j} := by
    intro x hx j
    rw [mem_ball_zero_iff] at hx
    have := (PiLp.norm_apply_le x j).trans hx.le
    rw [Real.norm_eq_abs] at this
    exact abs_le.mp this
  calc volume (ball (0 : E n) 1) ≤ _ := measure_mono hsub
    _ = ∏ _j : Fin n, ENNReal.ofReal (1 - -1) := volume_box _ _
    _ = ENNReal.ofReal (2 ^ n) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by norm_num)]
        norm_num

private lemma shell_volume_le {R t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (htR : t < R) :
    volume {x : E n | |‖x‖ - R| ≤ t} ≤
      ENNReal.ofReal (2 * n * t * (R + 1) ^ (n - 1)) * volume (ball (0 : E n) 1) := by
  have hsub : {x : E n | |‖x‖ - R| ≤ t} ⊆ closedBall 0 (R + t) \ ball 0 (R - t) := by
    intro x hx
    rw [Set.mem_ofPred_eq, abs_le] at hx
    refine ⟨mem_closedBall_zero_iff.mpr (by linarith), fun h => ?_⟩
    rw [mem_ball_zero_iff] at h
    linarith
  have hball : ball (0 : E n) (R - t) ⊆ closedBall 0 (R + t) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hfin : volume (ball (0 : E n) (R - t)) ≠ ∞ := measure_ball_lt_top.ne
  have hVtop : volume (ball (0 : E n) 1) ≠ ∞ := measure_ball_lt_top.ne
  have hpow : (R + t) ^ n - (R - t) ^ n ≤ 2 * n * t * (R + 1) ^ (n - 1) := by
    have h1 := abs_pow_sub_pow_le (R + t) (R - t) n
    have hmax : max |R + t| |R - t| = R + t := by
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      exact max_eq_left (by linarith)
    rw [hmax, show R + t - (R - t) = 2 * t by ring,
      abs_of_nonneg (show (0 : ℝ) ≤ 2 * t by linarith)] at h1
    have h2 : (R + t) ^ (n - 1) ≤ (R + 1) ^ (n - 1) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    calc (R + t) ^ n - (R - t) ^ n ≤ |(R + t) ^ n - (R - t) ^ n| := le_abs_self _
      _ ≤ 2 * t * n * (R + t) ^ (n - 1) := h1
      _ ≤ 2 * t * n * (R + 1) ^ (n - 1) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * n * t * (R + 1) ^ (n - 1) := by ring
  calc volume {x : E n | |‖x‖ - R| ≤ t}
      ≤ volume (closedBall (0 : E n) (R + t) \ ball 0 (R - t)) := measure_mono hsub
    _ = ENNReal.ofReal ((R + t) ^ n) * volume (ball (0 : E n) 1) -
          ENNReal.ofReal ((R - t) ^ n) * volume (ball (0 : E n) 1) := by
        rw [measure_sdiff hball measurableSet_ball.nullMeasurableSet hfin,
          Measure.addHaar_closedBall volume (0 : E n) (r := R + t) (by linarith),
          Measure.addHaar_ball_of_pos volume (0 : E n) (r := R - t) (by linarith),
          finrank_euclideanSpace_fin]
    _ = ENNReal.ofReal ((R + t) ^ n - (R - t) ^ n) * volume (ball (0 : E n) 1) := by
        have hRt : 0 ≤ (R - t) ^ n := pow_nonneg (by linarith) _
        rw [ENNReal.ofReal_sub _ hRt, ENNReal.sub_mul (fun _ _ => hVtop)]
    _ ≤ ENNReal.ofReal (2 * n * t * (R + 1) ^ (n - 1)) * volume (ball (0 : E n) 1) := by
        gcongr

/-- The Gaussian shell is a closed, hence measurable, set. -/
theorem measurableSet_shell (R ϑ : ℝ) : MeasurableSet {y : E n | |‖y‖ - R| ≤ ϑ} :=
  measurableSet_le (by fun_prop) measurable_const

/-- **Gaussian shell bound** (proof of Lemma A.34): for `0 ≤ ϑ ≤ min{1, R/2}`,
`N(0, vI){y : |‖y‖ − R| ≤ ϑ} ≤ 2nϑ vol(Bⁿ₂)(R+1)ⁿ⁻¹(2πv)^{-n/2} ≤ ϑ 𝓑^Gauss_n`. -/
theorem gaussLaw_shell_le {v R ϑ : ℝ} (hv : 0 < v) (hR : 0 < R) (hϑ : 0 ≤ ϑ)
    (hϑm : ϑ ≤ min 1 (R / 2)) :
    gaussLaw n v {y | |‖y‖ - R| ≤ ϑ} ≤ ENNReal.ofReal (ϑ * gaussFactor n R v) := by
  have hϑ1 : ϑ ≤ 1 := hϑm.trans (min_le_left _ _)
  have hϑR : ϑ < R := lt_of_le_of_lt (hϑm.trans (min_le_right _ _)) (by linarith)
  set c := (Real.sqrt (2 * Real.pi * v))⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  have hcm : c ^ n ≤ max 1 v⁻¹ ^ n := pow_le_pow_left₀ hc0 (gaussConst_le hv) n
  have hS : 0 ≤ 2 * n * ϑ * (R + 1) ^ (n - 1) := by
    have : 0 ≤ R + 1 := by linarith
    positivity
  calc gaussLaw n v {y | |‖y‖ - R| ≤ ϑ}
      ≤ ENNReal.ofReal (c ^ n) * volume {y : E n | |‖y‖ - R| ≤ ϑ} :=
        gaussLaw_le_volume hv (measurableSet_shell R ϑ)
    _ ≤ ENNReal.ofReal (c ^ n) *
          (ENNReal.ofReal (2 * n * ϑ * (R + 1) ^ (n - 1)) * ENNReal.ofReal (2 ^ n)) := by
        gcongr
        exact (shell_volume_le hϑ hϑ1 hϑR).trans (by gcongr; exact volume_unitBall_le)
    _ = ENNReal.ofReal (c ^ n * (2 * n * ϑ * (R + 1) ^ (n - 1) * 2 ^ n)) := by
        rw [← ENNReal.ofReal_mul hS, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (ϑ * gaussFactor n R v) := by
        apply ENNReal.ofReal_le_ofReal
        rw [gaussFactor]
        calc c ^ n * (2 * n * ϑ * (R + 1) ^ (n - 1) * 2 ^ n)
            ≤ max 1 v⁻¹ ^ n * (2 * n * ϑ * (R + 1) ^ (n - 1) * 2 ^ n) :=
              mul_le_mul_of_nonneg_right hcm (by positivity)
          _ = ϑ * (2 * n * 2 ^ n * (R + 1) ^ (n - 1) * max 1 v⁻¹ ^ n) := by ring

/-- `𝓑^Gauss_n ≥ 0` for `R ≥ 0`. -/
theorem gaussFactor_nonneg {R : ℝ} (hR : 0 ≤ R) (v : ℝ) : 0 ≤ gaussFactor n R v := by
  have h1 : 0 ≤ R + 1 := by linarith
  have h2 : 0 ≤ max 1 v⁻¹ := le_trans zero_le_one (le_max_left _ _)
  unfold gaussFactor
  positivity

end Gaussian

/-! ## The coupling: Lemma A.34 -/

section Coupling

/-- The law of the first accepted of the `K` proposals `Y(ω₁), …, Y(ω_K)` produced by a source map
`Y` from independent `μ`-inputs, and `0` if all fail (the reference sampler driven by a source:
the ideal one for an exact source, the finite one for a finite source). -/
def sourceRefLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → E n) (R : ℝ) (K : ℕ) : Measure (E n) :=
  (Measure.pi fun _ : Fin K => μ).map (fun ω => firstIn R K (fun j => Y (ω j)))

/-- With an exact source `Y` of law `γ`, the source-driven reference is `firstLaw γ`. -/
theorem sourceRefLaw_eq_firstLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Y : Ω → E n} (hY : Measurable Y) (γ : Measure (E n))
    [IsProbabilityMeasure γ] (hYlaw : μ.map Y = γ) (R : ℝ) (K : ℕ) :
    sourceRefLaw μ Y R K = firstLaw γ R K := by
  have : IsProbabilityMeasure (μ.map Y) := Measure.isProbabilityMeasure_map hY.aemeasurable
  have hmY : Measurable (fun (ω : Fin K → Ω) (j : Fin K) => Y (ω j)) :=
    measurable_pi_lambda _ fun j => hY.comp (measurable_pi_apply j)
  have hfac : (fun ω : Fin K → Ω => firstIn R K (fun j => Y (ω j))) =
      firstIn R K ∘ (fun ω j => Y (ω j)) := rfl
  rw [sourceRefLaw, hfac, ← Measure.map_map (measurable_firstIn R K) hmY,
    Measure.pi_map_pi (fun _ => hY.aemeasurable)]
  simp only [hYlaw]
  rfl

private lemma abs_toReal_sub_le' {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) {t : ℝ} (ht : 0 ≤ t)
    (h1 : a ≤ b + ENNReal.ofReal t) (h2 : b ≤ a + ENNReal.ofReal t) :
    |a.toReal - b.toReal| ≤ t := by
  have e1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hb, ENNReal.ofReal_ne_top⟩) h1
  have e2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ha, ENNReal.ofReal_ne_top⟩) h2
  rw [ENNReal.toReal_add hb ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht] at e1
  rw [ENNReal.toReal_add ha ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal ht] at e2
  rw [abs_le]
  constructor <;> linarith

/-- **Lemma A.34, core coupling bound.** Let `γ` be any proposal law whose shell
`{|‖y‖ − R| ≤ ϑ}` has mass at most `ϑ𝓑`. Let the ideal reference take the first of `K`
independent `γ`-proposals in `B(0,R)` (else `0`) and round it with (A.46) at scale `Mr`. Let the
finite reference use a source `Ŷ` coupled with an exact source `Y ∼ γ` as in Lemma A.31
(`‖Ŷ − Y‖ > ϑ` with probability `≤ ϑ`), decide membership exactly, return `0` if all fail, and
round with coins `rProb` within `ϑ` of (A.46). Then the two label laws differ on every label set
by at most `Kϑ(1 + 𝓑) + nϑ/(2Mr) + nϑ`. -/
theorem lemmaA34_core {Ω : Type*} [MeasurableSpace Ω] {R Mr ϑ 𝓑 : ℝ} (K : ℕ)
    (hMr : 0 < Mr) (hϑ : 0 ≤ ϑ) (h𝓑 : 0 ≤ 𝓑)
    (γ : Measure (E n)) [IsProbabilityMeasure γ]
    (hshell : γ {y | |‖y‖ - R| ≤ ϑ} ≤ ENNReal.ofReal (ϑ * 𝓑))
    -- Lemma A.31 coupling for each proposal
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y Yh : Ω → E n}
    (hY : Measurable Y) (hYh : Measurable Yh) (hYlaw : μ.map Y = γ)
    (hYerr : μ {ω | ϑ < ‖Yh ω - Y ω‖} ≤ ENNReal.ofReal ϑ)
    -- Lemma A.30 rounding coins
    (rProb : E n → Fin n → ℝ) (hrProb : ∀ y i, |roundProb Mr y i - rProb y i| ≤ ϑ)
    (ρ : Kernel (E n) (Fin n → Bool)) (hρ : ∀ y, ρ y = coinLaw (rProb y))
    (S : Set (Fin n → Bool)) :
    |(((firstLaw γ R K).bind (roundKernel Mr)) S).toReal -
        (((sourceRefLaw μ Yh R K).bind ρ) S).toReal| ≤
      K * ϑ * (1 + 𝓑) + n * ϑ / (2 * Mr) + n * ϑ := by
  have hS : MeasurableSet S := (Set.toFinite S).measurableSet
  have : IsMarkovKernel ρ := ⟨fun y => by rw [hρ y]; infer_instance⟩
  set P := Measure.pi fun _ : Fin K => μ with hP
  set Fi : (Fin K → Ω) → E n := fun ω => firstIn R K (fun j => Y (ω j)) with hFi
  set Ff : (Fin K → Ω) → E n := fun ω => firstIn R K (fun j => Yh (ω j)) with hFf
  have hFi_m : Measurable Fi := (measurable_firstIn R K).comp
    (measurable_pi_lambda _ fun j => hY.comp (measurable_pi_apply j))
  have hFf_m : Measurable Ff := (measurable_firstIn R K).comp
    (measurable_pi_lambda _ fun j => hYh.comp (measurable_pi_apply j))
  have hF : Measurable (fun ω => (Fi ω, Ff ω)) := hFi_m.prodMk hFf_m
  -- the coupling of the two reference outputs
  set π := P.map (fun ω => (Fi ω, Ff ω)) with hπ
  have : IsProbabilityMeasure π := Measure.isProbabilityMeasure_map hF.aemeasurable
  have : IsProbabilityMeasure (sourceRefLaw μ Yh R K) :=
    Measure.isProbabilityMeasure_map hFf_m.aemeasurable
  have hπ1 : π.map Prod.fst = firstLaw γ R K := by
    rw [hπ, Measure.map_map measurable_fst hF]
    exact sourceRefLaw_eq_firstLaw μ hY γ hYlaw R K
  have hπ2 : π.map Prod.snd = sourceRefLaw μ Yh R K := by
    rw [hπ, Measure.map_map measurable_snd hF]
    rfl
  set G : Set (E n × E n) := {z | ‖z.1 - z.2‖ ≤ ϑ} with hG
  have hGm : MeasurableSet G := measurableSet_le (by fun_prop) measurable_const
  -- one proposal fails: source failure or ideal proposal within `ϑ` of the sphere
  set bad : Set Ω := {ω | ϑ < ‖Yh ω - Y ω‖} ∪ Y ⁻¹' {y | |‖y‖ - R| ≤ ϑ} with hbad
  have hbad_le : μ bad ≤ ENNReal.ofReal (ϑ + ϑ * 𝓑) := by
    calc μ bad ≤ μ {ω | ϑ < ‖Yh ω - Y ω‖} + μ (Y ⁻¹' {y | |‖y‖ - R| ≤ ϑ}) :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal ϑ + ENNReal.ofReal (ϑ * 𝓑) := by
          gcongr
          rw [← Measure.map_apply hY (measurableSet_shell R ϑ), hYlaw]
          exact hshell
      _ = ENNReal.ofReal (ϑ + ϑ * 𝓑) := (ENNReal.ofReal_add hϑ (by positivity)).symm
  have hsub : (fun ω => (Fi ω, Ff ω)) ⁻¹' Gᶜ ⊆
      ⋃ j : Fin K, (fun ω : Fin K → Ω => ω j) ⁻¹' bad := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_preimage, not_exists] at hcon
    apply hω
    show ‖Fi ω - Ff ω‖ ≤ ϑ
    refine firstIn_close hϑ K _ _ fun j => ?_
    have hj := hcon j
    simp only [hbad, Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, not_or, not_lt,
      not_le] at hj
    exact ⟨mem_iff_of_far hj.1 hj.2, by rw [norm_sub_rev]; exact hj.1⟩
  have hπG : π Gᶜ ≤ ENNReal.ofReal (K * ϑ * (1 + 𝓑)) := by
    rw [hπ, Measure.map_apply hF hGm.compl]
    calc P ((fun ω => (Fi ω, Ff ω)) ⁻¹' Gᶜ)
        ≤ P (⋃ j : Fin K, (fun ω : Fin K → Ω => ω j) ⁻¹' bad) := measure_mono hsub
      _ ≤ ∑ j : Fin K, P ((fun ω : Fin K → Ω => ω j) ⁻¹' bad) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _j : Fin K, ENNReal.ofReal (ϑ + ϑ * 𝓑) := by
          refine Finset.sum_le_sum fun j _ => ?_
          calc P ((fun ω : Fin K → Ω => ω j) ⁻¹' bad)
              ≤ P.map (fun ω : Fin K → Ω => ω j) bad :=
                Measure.le_map_apply (measurable_pi_apply j).aemeasurable _
            _ = μ bad := by rw [hP, (measurePreserving_eval (fun _ : Fin K => μ) j).map_eq]
            _ ≤ _ := hbad_le
      _ = ENNReal.ofReal (K * ϑ * (1 + 𝓑)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          ring
  -- the rounding coupling of Lemma A.33 on matched outputs
  have hround : ∀ z ∈ G,
      roundKernel Mr z.1 S ≤ ρ z.2 S + ENNReal.ofReal (n * ϑ / (2 * Mr) + n * ϑ) ∧
        ρ z.2 S ≤ roundKernel Mr z.1 S + ENNReal.ofReal (n * ϑ / (2 * Mr) + n * ϑ) := by
    intro z hz
    rw [roundKernel_apply, hρ]
    exact coinLaw_round_le hMr (rProb z.2) (hrProb z.2) hz S
  have h1 := bind_fst_le π (roundKernel Mr) ρ G hGm hS _ (fun z hz => (hround z hz).1)
  have h2 := bind_snd_le π (roundKernel Mr) ρ G hGm hS _ (fun z hz => (hround z hz).2)
  rw [hπ1, hπ2] at h1 h2
  have htot : ENNReal.ofReal (n * ϑ / (2 * Mr) + n * ϑ) + π Gᶜ ≤
      ENNReal.ofReal (K * ϑ * (1 + 𝓑) + n * ϑ / (2 * Mr) + n * ϑ) := by
    calc ENNReal.ofReal (n * ϑ / (2 * Mr) + n * ϑ) + π Gᶜ
        ≤ ENNReal.ofReal (n * ϑ / (2 * Mr) + n * ϑ) + ENNReal.ofReal (K * ϑ * (1 + 𝓑)) := by
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  exact abs_toReal_sub_le' (measure_ne_top _ _) (measure_ne_top _ _) (by positivity)
    (h1.trans (add_le_add le_rfl htot)) (h2.trans (add_le_add le_rfl htot))

/-- **Lemma A.34 (finite Gaussian-reference simulation), abstract source.** For `v, R, Mr > 0`
and `0 ≤ ϑ ≤ min{1, R/2}`, let the ideal reference take the first of `K` independent
`N(0, v Iₙ)` proposals in `B(0,R)` (else `0`) and round with (A.46). Let the finite reference use
any source `Ŷ` with the coupling property of Lemma A.31 for `N(0, v Iₙ)` (`‖Ŷ − Y‖ > ϑ` with
probability `≤ ϑ`, `Y ∼ N(0, v Iₙ)`), decide membership exactly, return `0` if all fail, and round
with any coins within `ϑ` of (A.46). Then on every label set the two laws differ by at most (A.49),
`K ϑ (1 + 𝓑^Gauss_n) + nϑ/(2Mr) + nϑ`. -/
theorem lemmaA34_abstract {Ω : Type*} [MeasurableSpace Ω] {v R Mr ϑ : ℝ} (K : ℕ)
    (hv : 0 < v) (hR : 0 < R) (hMr : 0 < Mr) (hϑ : 0 ≤ ϑ) (hϑm : ϑ ≤ min 1 (R / 2))
    -- Lemma A.31 coupling for each proposal
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Y Yh : Ω → E n}
    (hY : Measurable Y) (hYh : Measurable Yh) (hYlaw : μ.map Y = gaussLaw n v)
    (hYerr : μ {ω | ϑ < ‖Yh ω - Y ω‖} ≤ ENNReal.ofReal ϑ)
    -- Lemma A.30 rounding coins
    (rProb : E n → Fin n → ℝ) (hrProb : ∀ y i, |roundProb Mr y i - rProb y i| ≤ ϑ)
    (ρ : Kernel (E n) (Fin n → Bool)) (hρ : ∀ y, ρ y = coinLaw (rProb y))
    (S : Set (Fin n → Bool)) :
    |(((refLaw n v R K).bind (roundKernel Mr)) S).toReal -
        (((sourceRefLaw μ Yh R K).bind ρ) S).toReal| ≤
      K * ϑ * (1 + gaussFactor n R v) + n * ϑ / (2 * Mr) + n * ϑ :=
  lemmaA34_core K hMr hϑ (gaussFactor_nonneg hR.le v) (gaussLaw n v)
    (gaussLaw_shell_le hv hR hϑ hϑm) μ hY hYh hYlaw hYerr rProb hrProb ρ hρ S

end Coupling

/-! ## Instantiation with the variance-`v` source of Lemma A.31 -/

section Instance

private lemma ms_roundU (q : ℕ) : Measurable (roundU q) := by
  have : roundU q = (fun m : ℕ => (⟨min (m - 1) (gridSize q - 1),
      by have : 0 < gridSize q := by positivity
         omega⟩ : Fin (gridSize q))) ∘
      (fun u : ℝ => ⌈(gridSize q : ℝ) * u⌉₊) := rfl
  rw [this]
  exact measurable_from_nat.comp (Measurable.nat_ceil (measurable_const_mul _))

private lemma ms_roundV (q : ℕ) : Measurable (roundV q) := by
  have : roundV q = (fun m : ℕ => (⟨min m (gridSize q - 1),
      by have : 0 < gridSize q := by positivity
         omega⟩ : Fin (gridSize q))) ∘
      (fun v : ℝ => ⌊(gridSize q : ℝ) * v⌋₊) := rfl
  rw [this]
  exact measurable_from_nat.comp (Measurable.nat_floor (measurable_const_mul _))

private lemma ms_tapeOf (q d : ℕ) : Measurable (tapeOf q d) :=
  measurable_pi_lambda _ (fun j =>
    ((ms_roundU q).comp (measurable_fst.comp (measurable_pi_apply j))).prodMk
      ((ms_roundV q).comp (measurable_snd.comp (measurable_pi_apply j))))

private lemma ms_bmRadius : Measurable bmRadius := by
  unfold bmRadius; fun_prop

private lemma ms_boxMuller : Measurable boxMuller := by
  unfold boxMuller
  have := ms_bmRadius
  fun_prop

private lemma ms_pairsToVec (d : ℕ) : Measurable (pairsToVec d) := by
  apply measurable_pi_lambda
  intro i
  unfold pairsToVec
  split_ifs
  · exact measurable_fst.comp (measurable_pi_apply _)
  · exact measurable_snd.comp (measurable_pi_apply _)

private lemma ms_boxMullerVec (d : ℕ) : Measurable (boxMullerVec d) :=
  (WithLp.measurable_toLp 2 _).comp ((ms_pairsToVec d).comp
    (measurable_pi_lambda _ (fun j => ms_boxMuller.comp (measurable_pi_apply j))))

/-- The finite tape of Lemma A.31 is a probability law. -/
instance tapeLaw_isProbability (q d : ℕ) : IsProbabilityMeasure (tapeLaw q d) := by
  unfold tapeLaw; infer_instance

/-- The finite reference sampler before rounding: `K` proposals `ŝ Ĝ`, each from its own tape of
the variance-`v` source of Lemma A.31 at precision `q` (`Ĝ = approx` of the rounded tape), with the
exact support test `‖ŷ‖² ≤ R²`, the first accepted, or `0` if all fail. -/
def finiteRefLaw (q : ℕ)
    (approx : (Fin (numPairs n) → Fin (gridSize q) × Fin (gridSize q)) → E n) (shat R : ℝ)
    (K : ℕ) : Measure (E n) :=
  sourceRefLaw (inputLaw n) (fun w => shat • approx (tapeOf q n w)) R K

/-- **Lemma A.34 (finite Gaussian-reference simulation)** with the variance-`v` source of
Lemma A.31. Let `ϑ = 2^{-k} ≤ min{1, R/2}` and `v, R, Mr > 0`. Each of the `K` proposals of the
finite reference is `ŝ Ĝ` from the Gaussian source at precision `gaussPrecision n k'`, with the
evaluator tolerances of `lemmaA31_variance` (`2^{-k'} · 2 max{1,v} ≤ 2^{-k}`, `Ĝ` within
`2^{-3q'}` per coordinate, `|ŝ − √v| · 2B₀ ≤ 2^{-k}`); the rounding coins are within `ϑ` of (A.46).
Then on every label set the ideal reference label law and the finite one differ by at most
(A.49), `K ϑ (1 + 𝓑^Gauss_n) + nϑ/(2Mr) + nϑ`. -/
theorem lemmaA34 {v R Mr : ℝ} (hv : 0 < v) (hR : 0 < R) (hMr : 0 < Mr) (k k' K : ℕ)
    (hϑm : 1 / (2 : ℝ) ^ k ≤ min 1 (R / 2))
    -- Lemma A.31 (variance `v`) evaluators
    (shat : ℝ) (hk' : 1 / (2 : ℝ) ^ k' * (2 * max 1 v) ≤ 1 / (2 : ℝ) ^ k)
    (approx : (Fin (numPairs n) → Fin (gridSize (gaussPrecision n k')) ×
      Fin (gridSize (gaussPrecision n k'))) → E n)
    (happrox : ∀ t i, |approx t i - finiteBoxMuller (gaussPrecision n k') n t i| ≤
      1 / (2 : ℝ) ^ (3 * gaussPrecision n k'))
    (hs : |shat - √v| * (2 * (4 * √((n : ℝ) * ((gaussPrecision n k' : ℝ) + 1)))) ≤
      1 / (2 : ℝ) ^ k)
    -- Lemma A.30 rounding coins
    (rProb : E n → Fin n → ℝ) (hrProb : ∀ y i, |roundProb Mr y i - rProb y i| ≤ 1 / (2 : ℝ) ^ k)
    (ρ : Kernel (E n) (Fin n → Bool)) (hρ : ∀ y, ρ y = coinLaw (rProb y))
    (S : Set (Fin n → Bool)) :
    |(((refLaw n v R K).bind (roundKernel Mr)) S).toReal -
        (((finiteRefLaw (gaussPrecision n k') approx shat R K).bind ρ) S).toReal| ≤
      K * (1 / (2 : ℝ) ^ k) * (1 + gaussFactor n R v) + n * (1 / (2 : ℝ) ^ k) / (2 * Mr) +
        n * (1 / (2 : ℝ) ^ k) := by
  obtain ⟨hlaw, herr⟩ := lemmaA31_variance n k k' v hv shat hk' approx happrox hs
  have hY : Measurable (fun w : Fin (numPairs n) → ℝ × ℝ => √v • boxMullerVec n w) :=
    (measurable_const_smul (√v)).comp (ms_boxMullerVec n)
  have hYh : Measurable (fun w : Fin (numPairs n) → ℝ × ℝ =>
      shat • approx (tapeOf (gaussPrecision n k') n w)) :=
    (measurable_const_smul shat).comp ((measurable_of_countable approx).comp (ms_tapeOf _ n))
  exact lemmaA34_abstract K hv hR hMr (by positivity) hϑm (inputLaw n) hY hYh hlaw herr
    rProb hrProb ρ hρ S

/-- **Lemma A.34 after canonicalization.** The bound (A.49) also holds for the image laws under
any map `c` of the labels (for example the canonicalization of labels), on every measurable set. -/
theorem lemmaA34_canonical {Ω' : Type*} [MeasurableSpace Ω'] (c : (Fin n → Bool) → Ω')
    {v R Mr : ℝ} (hv : 0 < v) (hR : 0 < R) (hMr : 0 < Mr) (k k' K : ℕ)
    (hϑm : 1 / (2 : ℝ) ^ k ≤ min 1 (R / 2))
    (shat : ℝ) (hk' : 1 / (2 : ℝ) ^ k' * (2 * max 1 v) ≤ 1 / (2 : ℝ) ^ k)
    (approx : (Fin (numPairs n) → Fin (gridSize (gaussPrecision n k')) ×
      Fin (gridSize (gaussPrecision n k'))) → E n)
    (happrox : ∀ t i, |approx t i - finiteBoxMuller (gaussPrecision n k') n t i| ≤
      1 / (2 : ℝ) ^ (3 * gaussPrecision n k'))
    (hs : |shat - √v| * (2 * (4 * √((n : ℝ) * ((gaussPrecision n k' : ℝ) + 1)))) ≤
      1 / (2 : ℝ) ^ k)
    (rProb : E n → Fin n → ℝ) (hrProb : ∀ y i, |roundProb Mr y i - rProb y i| ≤ 1 / (2 : ℝ) ^ k)
    (ρ : Kernel (E n) (Fin n → Bool)) (hρ : ∀ y, ρ y = coinLaw (rProb y))
    {T : Set Ω'} (hT : MeasurableSet T) :
    |((((refLaw n v R K).bind (roundKernel Mr)).map c) T).toReal -
        ((((finiteRefLaw (gaussPrecision n k') approx shat R K).bind ρ).map c) T).toReal| ≤
      K * (1 / (2 : ℝ) ^ k) * (1 + gaussFactor n R v) + n * (1 / (2 : ℝ) ^ k) / (2 * Mr) +
        n * (1 / (2 : ℝ) ^ k) := by
  have hc : Measurable c := measurable_of_countable c
  rw [Measure.map_apply hc hT, Measure.map_apply hc hT]
  exact lemmaA34 hv hR hMr k k' K hϑm shat hk' approx happrox hs rProb hrProb ρ hρ (c ⁻¹' T)

end Instance

/-! ## The finite reference reads a uniform finite tape -/

section Tape

/-- **The finite reference is a finite-randomness algorithm.** Its output law is the pushforward
of the uniform law on `K` independent A.31 tapes (one per proposal) under the deterministic map
"evaluate `ŝ Ĝ` on each tape, return the first in `B(0,R)`, else `0`". -/
theorem finiteRefLaw_eq_tape (q : ℕ)
    (approx : (Fin (numPairs n) → Fin (gridSize q) × Fin (gridSize q)) → E n) (shat R : ℝ)
    (K : ℕ) :
    finiteRefLaw q approx shat R K =
      (Measure.pi fun _ : Fin K => tapeLaw q n).map
        (fun t => firstIn R K (fun j => shat • approx (t j))) := by
  have : IsProbabilityMeasure ((inputLaw n).map (tapeOf q n)) :=
    Measure.isProbabilityMeasure_map (ms_tapeOf q n).aemeasurable
  have hT : Measurable (fun (ω : Fin K → (Fin (numPairs n) → ℝ × ℝ)) (j : Fin K) =>
      tapeOf q n (ω j)) :=
    measurable_pi_lambda _ fun j => (ms_tapeOf q n).comp (measurable_pi_apply j)
  have hG : Measurable (fun t : Fin K → (Fin (numPairs n) → Fin (gridSize q) × Fin (gridSize q)) =>
      firstIn R K (fun j => shat • approx (t j))) := measurable_of_countable _
  have hfac : (fun ω : Fin K → (Fin (numPairs n) → ℝ × ℝ) =>
      firstIn R K (fun j => (fun w => shat • approx (tapeOf q n w)) (ω j))) =
      (fun t => firstIn R K (fun j => shat • approx (t j))) ∘ (fun ω j => tapeOf q n (ω j)) := rfl
  rw [finiteRefLaw, sourceRefLaw, hfac, ← Measure.map_map hG hT,
    Measure.pi_map_pi (fun _ => (ms_tapeOf q n).aemeasurable)]
  simp only [tapeOf_law]

/-- **The finite reference with dyadic rounding coins is a finite-randomness algorithm.** If the
rounding coins are dyadic, `rProb y i = m y i / 2^{8c}`, the finite reference label law is the
pushforward of the uniform law on (`K` independent A.31 tapes) × (`n` independent `8c`-bit
integers) under the deterministic map "first accepted proposal `ŷ`, then labels `kᵢ < m ŷ i`". -/
theorem finiteRefLabel_eq_tape (q c : ℕ)
    (approx : (Fin (numPairs n) → Fin (gridSize q) × Fin (gridSize q)) → E n) (shat R : ℝ)
    (K : ℕ) (m : E n → Fin n → ℕ) (ρ : Kernel (E n) (Fin n → Bool))
    (hρ : ∀ y, ρ y = coinLaw (fun i => (m y i : ℝ) / gridSize c)) :
    (finiteRefLaw q approx shat R K).bind ρ =
      ((Measure.pi fun _ : Fin K => tapeLaw q n).prod
          (Measure.pi fun _ : Fin n => unifFin (gridSize c))).map
        (fun p i => decide ((p.2 i : ℕ) <
          m (firstIn R K (fun j => shat • approx (p.1 j))) i)) := by
  have hg : Measurable (fun t : Fin K → (Fin (numPairs n) → Fin (gridSize q) × Fin (gridSize q)) =>
      firstIn R K (fun j => shat • approx (t j))) := measurable_of_countable _
  have hH : Measurable (fun p : (Fin K → (Fin (numPairs n) → Fin (gridSize q) × Fin (gridSize q))) ×
      (Fin n → Fin (gridSize c)) => fun i => decide ((p.2 i : ℕ) <
        m (firstIn R K (fun j => shat • approx (p.1 j))) i)) := measurable_of_countable _
  ext s hs
  rw [finiteRefLaw_eq_tape, Measure.bind_apply hs ρ.measurable.aemeasurable,
    lintegral_map (ρ.measurable_coe hs) hg, Measure.map_apply hH hs, Measure.prod_apply (hH hs)]
  refine lintegral_congr fun t => ?_
  rw [hρ, coinLaw_dyadic c, Measure.map_apply (measurable_of_countable _) hs]
  rfl

end Tape

/-! ## The rounded reference of (A.53) -/

section Rounded

/-- **(A.53) after rounding.** The rounded reference is
`V_n = (1 − r) V_{0,n} + r · (labels of 0)`, where `V_{0,n}` rounds `N(0, vI)` conditioned on
`B(0,R)` with the same kernel and `r = (1 − p_R)^K`. -/
theorem refLabelLaw_eq_mixture (n : ℕ) (v R Mr : ℝ) (K : ℕ) :
    (refLaw n v R K).bind (roundKernel Mr) =
      (1 - (1 - gaussLaw n v (closedBall 0 R)) ^ K) •
          ((gaussLaw n v)[|closedBall 0 R]).bind (roundKernel Mr) +
        (1 - gaussLaw n v (closedBall 0 R)) ^ K • roundKernel Mr 0 := by
  rw [refLaw_eq_mixture]
  ext s hs
  have hk : ∀ ν : Measure (E n), AEMeasurable (roundKernel (n := n) Mr) ν :=
    fun _ => (roundKernel Mr).measurable.aemeasurable
  rw [Measure.bind_apply hs (hk _), Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.bind_apply hs (hk _), lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, smul_eq_mul, smul_eq_mul]

/-- The rounding probabilities (A.46) at the point `0` are all `1/2`. -/
theorem roundProb_zero (Mr : ℝ) (i : Fin n) : roundProb Mr 0 i = 1 / 2 := by
  simp [roundProb, KS1694Rounding.clip]

private lemma ms_coinLabels (p : Fin n → ℝ) : Measurable (coinLabels p) := by
  refine measurable_pi_lambda _ fun i => measurable_to_bool ?_
  have : (fun v : Fin n → ℝ => coinLabels p v i) ⁻¹' {true} = {v | v i ≤ p i} := by
    ext v; simp [coinLabels]
  rw [this]
  exact measurableSet_le (measurable_pi_apply i) measurable_const

private lemma unitUniform_half (b : Bool) :
    unitUniform {t : ℝ | decide (t ≤ 1 / 2) = b} = 2⁻¹ := by
  rw [unitUniform, Measure.restrict_apply' measurableSet_Ioc]
  cases b
  · have hset : {t : ℝ | decide (t ≤ 1 / 2) = false} ∩ Set.Ioc 0 1 = Set.Ioc (1 / 2) 1 := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, decide_eq_false_iff_not, not_le,
        Set.mem_Ioc]
      constructor
      · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨h1, by linarith, h3⟩
    rw [hset, Real.volume_Ioc, show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  · have hset : {t : ℝ | decide (t ≤ 1 / 2) = true} ∩ Set.Ioc 0 1 = Set.Ioc 0 (1 / 2) := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, decide_eq_true_eq, Set.mem_Ioc]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
    rw [hset, Real.volume_Ioc, show (1 / 2 : ℝ) - 0 = 2⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

/-- Rounding the point `0` produces uniform labels: every label vector has probability `2^{-n}`
(the law `U_{1,n}` of (A.53)). -/
theorem roundKernel_zero_singleton (Mr : ℝ) (x : Fin n → Bool) :
    roundKernel Mr 0 {x} = (2 : ℝ≥0∞)⁻¹ ^ n := by
  have hp : roundProb (n := n) Mr 0 = fun _ => 1 / 2 := funext (roundProb_zero Mr)
  rw [roundKernel_apply, hp, coinLaw,
    Measure.map_apply (ms_coinLabels _) (measurableSet_singleton x)]
  have hset : coinLabels (fun _ : Fin n => (1 : ℝ) / 2) ⁻¹' {x} =
      Set.univ.pi fun i => {t : ℝ | decide (t ≤ 1 / 2) = x i} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi, Set.mem_ofPred_eq]
    exact funext_iff
  rw [hset, coinSrc, Measure.pi_pi]
  simp only [unitUniform_half, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Rounded

/-! ## The paper's parameters: `v = σ²/(αn)`, `K_ref = 12n` -/

section Paper

/-- **Lemma A.34 for the reference of (A.53)**: `v = σ²/(αn)` and `K_ref = 12n`, with the
variance-`v` source of Lemma A.31. The label error is (A.49) with these values. -/
theorem lemmaA34_paper (hn : 1 ≤ n) {σ α R Mr : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hR : 0 < R)
    (hMr : 0 < Mr) (k k' : ℕ) (hϑm : 1 / (2 : ℝ) ^ k ≤ min 1 (R / 2))
    (shat : ℝ) (hk' : 1 / (2 : ℝ) ^ k' * (2 * max 1 (σ ^ 2 / (α * n))) ≤ 1 / (2 : ℝ) ^ k)
    (approx : (Fin (numPairs n) → Fin (gridSize (gaussPrecision n k')) ×
      Fin (gridSize (gaussPrecision n k'))) → E n)
    (happrox : ∀ t i, |approx t i - finiteBoxMuller (gaussPrecision n k') n t i| ≤
      1 / (2 : ℝ) ^ (3 * gaussPrecision n k'))
    (hs : |shat - √(σ ^ 2 / (α * n))| *
        (2 * (4 * √((n : ℝ) * ((gaussPrecision n k' : ℝ) + 1)))) ≤ 1 / (2 : ℝ) ^ k)
    (rProb : E n → Fin n → ℝ) (hrProb : ∀ y i, |roundProb Mr y i - rProb y i| ≤ 1 / (2 : ℝ) ^ k)
    (ρ : Kernel (E n) (Fin n → Bool)) (hρ : ∀ y, ρ y = coinLaw (rProb y))
    (S : Set (Fin n → Bool)) :
    |(((refLaw n (σ ^ 2 / (α * n)) R (12 * n)).bind (roundKernel Mr)) S).toReal -
        (((finiteRefLaw (gaussPrecision n k') approx shat R (12 * n)).bind ρ) S).toReal| ≤
      ((12 * n : ℕ) : ℝ) * (1 / (2 : ℝ) ^ k) * (1 + gaussFactor n R (σ ^ 2 / (α * n))) +
        n * (1 / (2 : ℝ) ^ k) / (2 * Mr) + n * (1 / (2 : ℝ) ^ k) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact lemmaA34 (div_pos (pow_pos hσ 2) (mul_pos hα hn')) hR hMr k k' (12 * n) hϑm shat hk'
    approx happrox hs rProb hrProb ρ hρ S

/-- **Exponentially small label error at polynomial precision.** At `ϑ = 2^{-k}` the bound (A.49)
equals `C 2^{-k}` with `C = K(1 + 𝓑) + n/(2Mr) + n`; it is at most `2^{-m}` as soon as
`k ≥ m + ⌈log₂ ⌈C⌉⌉`. With `K = 12n` and `v = σ²/(αn)`, `log C = O(n log n)` for fixed public
parameters, so the label error `2^{-n}` (or `2^{-m}` for any `m`) needs only `O(m + n log n)` bits
of precision. -/
theorem labelError_le_pow (K : ℕ) {𝓑 Mr : ℝ} (hMr : 0 < Mr) (h𝓑 : 0 ≤ 𝓑) (m k : ℕ)
    (hk : m + Nat.clog 2 ⌈(K : ℝ) * (1 + 𝓑) + n / (2 * Mr) + n⌉₊ ≤ k) :
    K * (1 / (2 : ℝ) ^ k) * (1 + 𝓑) + n * (1 / (2 : ℝ) ^ k) / (2 * Mr) + n * (1 / (2 : ℝ) ^ k) ≤
      1 / (2 : ℝ) ^ m := by
  set C : ℝ := (K : ℝ) * (1 + 𝓑) + n / (2 * Mr) + n with hC
  have hC0 : 0 ≤ C := by positivity
  have hceil : C ≤ (2 : ℝ) ^ (Nat.clog 2 ⌈C⌉₊) :=
    (Nat.le_ceil C).trans (by exact_mod_cast Nat.le_pow_clog one_lt_two _)
  have hk2 : (2 : ℝ) ^ m * (2 : ℝ) ^ (Nat.clog 2 ⌈C⌉₊) ≤ 2 ^ k := by
    rw [← pow_add]
    exact pow_le_pow_right₀ one_le_two hk
  have heq : (K : ℝ) * (1 / (2 : ℝ) ^ k) * (1 + 𝓑) + n * (1 / (2 : ℝ) ^ k) / (2 * Mr) +
      n * (1 / (2 : ℝ) ^ k) = C / 2 ^ k := by
    rw [hC]; field_simp
  rw [heq, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc C * 2 ^ m ≤ (2 : ℝ) ^ (Nat.clog 2 ⌈C⌉₊) * 2 ^ m :=
        mul_le_mul_of_nonneg_right hceil (by positivity)
    _ = (2 : ℝ) ^ m * (2 : ℝ) ^ (Nat.clog 2 ⌈C⌉₊) := mul_comm _ _
    _ ≤ 2 ^ k := hk2

private lemma lintegral_sq_gaussianReal {v : ℝ} (hv : 0 ≤ v) :
    ∫⁻ t, ENNReal.ofReal (t ^ 2) ∂gaussianReal 0 v.toNNReal = ENNReal.ofReal v := by
  have hint : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 v.toNNReal) :=
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun t => sq_nonneg t)]
  congr 1
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v.toNNReal)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa [Real.coe_toNNReal _ hv] using h

/-- `E‖y‖² = nv` under `N(0, v Iₙ)`, as a lower integral. -/
theorem lintegral_normSq_gaussLaw {v : ℝ} (hv : 0 ≤ v) :
    ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2) ∂gaussLaw n v = n * ENNReal.ofReal v := by
  have hf : Measurable (fun y : E n => ENNReal.ofReal (‖y‖ ^ 2)) := by fun_prop
  rw [gaussLaw, lintegral_map hf (WithLp.measurable_toLp 2 _)]
  have hpt : ∀ x : Fin n → ℝ,
      ENNReal.ofReal (‖WithLp.toLp 2 x‖ ^ 2) = ∑ i, ENNReal.ofReal (x i ^ 2) := by
    intro x
    rw [EuclideanSpace.real_norm_sq_eq, ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
  simp_rw [hpt]
  rw [lintegral_finsetSum _ (fun i _ => by fun_prop)]
  have hi : ∀ i : Fin n, ∫⁻ x, ENNReal.ofReal (x i ^ 2)
      ∂(Measure.pi fun _ : Fin n => gaussianReal 0 v.toNNReal) = ENNReal.ofReal v := fun i =>
    ((measurePreserving_eval (fun _ : Fin n => gaussianReal 0 v.toNNReal) i).lintegral_comp
      (by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal (t ^ 2))).trans
      (lintegral_sq_gaussianReal hv)
  rw [Finset.sum_congr rfl (fun i _ => hi i), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- Markov's inequality for `‖y‖²`: a proposal from `N(0, v Iₙ)` is rejected with probability at
most `nv/R²`. -/
theorem gaussLaw_compl_closedBall_le {v R : ℝ} (hv : 0 ≤ v) (hR : 0 < R) :
    gaussLaw n v (closedBall 0 R)ᶜ ≤ ENNReal.ofReal (n * v / R ^ 2) := by
  have hf : Measurable (fun y : E n => ENNReal.ofReal (‖y‖ ^ 2)) := by fun_prop
  have hM := mul_meas_ge_le_lintegral₀ (μ := gaussLaw n v) hf.aemeasurable
    (ENNReal.ofReal (R ^ 2))
  rw [lintegral_normSq_gaussLaw hv] at hM
  have hsub : (closedBall (0 : E n) R)ᶜ ⊆
      {y | ENNReal.ofReal (R ^ 2) ≤ ENNReal.ofReal (‖y‖ ^ 2)} := by
    intro y hy
    rw [Set.mem_compl_iff, mem_closedBall_zero_iff, not_le] at hy
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have h1 : gaussLaw n v (closedBall 0 R)ᶜ * ENNReal.ofReal (R ^ 2) ≤ ENNReal.ofReal (n * v) := by
    calc gaussLaw n v (closedBall 0 R)ᶜ * ENNReal.ofReal (R ^ 2)
        ≤ ENNReal.ofReal (R ^ 2) *
            gaussLaw n v {y | ENNReal.ofReal (R ^ 2) ≤ ENNReal.ofReal (‖y‖ ^ 2)} := by
          rw [mul_comm]; gcongr
      _ ≤ n * ENNReal.ofReal v := hM
      _ = ENNReal.ofReal (n * v) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne')
      (Or.inl ENNReal.ofReal_ne_top)]
  exact h1

/-- **The cutoff weight of (A.53).** If `nv ≤ R²/16` (the expected squared norm `E‖y‖² = nv` is
at most `R²/16`), each proposal is rejected with probability at most `1/16`, so the weight of the
point `0` is `r = (1 − p_R)^K ≤ 16^{-K}`. -/
theorem refReject_le {v R : ℝ} (hv : 0 ≤ v) (hR : 0 < R) (h16 : n * v ≤ R ^ 2 / 16) (K : ℕ) :
    (1 - gaussLaw n v (closedBall 0 R)) ^ K ≤ (16 : ℝ≥0∞)⁻¹ ^ K := by
  rw [← prob_compl_eq_one_sub measurableSet_closedBall]
  gcongr
  calc gaussLaw n v (closedBall 0 R)ᶜ ≤ ENNReal.ofReal (n * v / R ^ 2) :=
        gaussLaw_compl_closedBall_le hv hR
    _ ≤ ENNReal.ofReal 16⁻¹ := by
        apply ENNReal.ofReal_le_ofReal
        rw [div_le_iff₀ (by positivity)]
        linarith
    _ = 16⁻¹ := by rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

/-- **(A.53) with the paper's parameters.** For `v = σ²/(αn)`, `K_ref = 12n` and the radius
condition `R² ≥ 16(1 + σ²/α)` of (8.30) and (A.20) (so `E‖y‖² = σ²/α ≤ R²/16`), the cutoff weight
satisfies `r ≤ 16^{-12n}`; as a real number `r ≤ e^{-12n}` and `r ≤ 1/2`. -/
theorem refReject_paper (hn : 1 ≤ n) {σ α R : ℝ} (hα : 0 < α) (hR : 0 < R)
    (hrad : 16 * (1 + σ ^ 2 / α) ≤ R ^ 2) :
    (1 - gaussLaw n (σ ^ 2 / (α * n)) (closedBall 0 R)) ^ (12 * n) ≤
        (16 : ℝ≥0∞)⁻¹ ^ (12 * n) ∧
      ((1 - gaussLaw n (σ ^ 2 / (α * n)) (closedBall 0 R)) ^ (12 * n)).toReal ≤
        Real.exp (-(12 * n)) ∧
      ((1 - gaussLaw n (σ ^ 2 / (α * n)) (closedBall 0 R)) ^ (12 * n)).toReal ≤ 1 / 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hv : 0 ≤ σ ^ 2 / (α * n) := by positivity
  have hnv : (n : ℝ) * (σ ^ 2 / (α * n)) = σ ^ 2 / α := by field_simp
  have h16 : σ ^ 2 / α ≤ R ^ 2 / 16 := by linarith
  have h1 := refReject_le hv hR (by rw [hnv]; exact h16) (12 * n)
  have h2 := ENNReal.toReal_mono (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by norm_num))) h1
  have h3 : ((16 : ℝ≥0∞)⁻¹ ^ (12 * n)).toReal = (16 : ℝ)⁻¹ ^ (12 * n) := by
    rw [ENNReal.toReal_pow, ENNReal.toReal_inv]
    norm_num
  rw [h3] at h2
  have he : (16 : ℝ)⁻¹ ≤ Real.exp (-1) := by
    rw [Real.exp_neg, inv_le_inv₀ (by norm_num) (Real.exp_pos 1)]
    linarith [Real.exp_one_lt_d9]
  refine ⟨h1, h2.trans ?_, h2.trans ?_⟩
  · calc (16 : ℝ)⁻¹ ^ (12 * n) ≤ Real.exp (-1) ^ (12 * n) :=
          pow_le_pow_left₀ (by norm_num) he _
      _ = Real.exp (-(12 * n)) := by
          rw [← Real.exp_nat_mul]
          push_cast
          ring_nf
  · calc (16 : ℝ)⁻¹ ^ (12 * n) ≤ 16⁻¹ :=
          pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ 1 / 2 := by norm_num

end Paper

end

end PurePrivacy1694.KSRefSim
