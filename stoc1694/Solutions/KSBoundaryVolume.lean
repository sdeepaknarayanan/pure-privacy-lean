import Solutions.KSFiniteSources

set_option autoImplicit false

/-!
# Boundary-volume bound (Lemma A.32)

Submitted paper #1694, "Pure privacy for structured problems in polynomial time",
Lemma A.32 (Boundary-volume bound), printed p.243 (proof pp.243–244), with the constants of
Equation (A.45).

## Setting

Let `R, ℓ, h > 0` be the support radius, proposal radius and mesh spacing of the outer walk, and
let `κ` round every coordinate to the nearest multiple of `h` (any tie rule). The rounded `i`-th
coordinate can change only across the decision hyperplanes `{x : x_i = (k + 1/2) h}`, `k ∈ ℤ`
(`decisionHyperplane`). Put `r₀ = min{R, ℓ}`, `R̄ = R + ℓ + 1`,
`H_n = 2n(2R̄/h + 3)(2R̄)^{n−1}` (`boundarySlabFactor`) and
`𝓑_n = H_n (n/(2r₀))^n + 2n(R+1)^{n−1}/r₀^n` (`boundaryFactor`).
The rounding scale `M` of the label kernel does not enter Lemma A.32; the paper handles the label
coins in Lemma A.33 through the Lipschitz bound on `clip`, not through a boundary event.

## Main results

* `boundaryVolume_uniform`: for `0 < E ≤ min{1, R/2}`, a uniform point of `B^n_2(R)` lies within
  distance `E` of a decision hyperplane of `κ` or of `∂B^n_2(R)` with probability at most `E 𝓑_n`.
* `boundaryVolume_proposal`: the same bound for a proposal `y + U`, `y ∈ B^n_2(R)`,
  `U ∼ Unif(B^n_2(ℓ))`, uniformly in the centre `y`.
* `boundaryVolume_proposal_history`: the conditional form, for a centre that is any measurable
  function of an independent history.
* `mem_boundaryEvent_iff`: the event in coordinates, `|x_i − (k + 1/2)h| ≤ E` or `|‖x‖₂ − R| ≤ E`.
* `round_eq_of_not_mem_boundaryEvent`, `mem_closedBall_iff_of_not_mem_boundaryEvent`: off the
  event, every point within distance `E` has the same rounding (for every nearest-multiple rule
  `κ`) and the same support decision.
* `boundaryFactor_ratCast`: `𝓑_n` is rational for rational inputs.

## Conventions

* Points live in `EuclideanSpace ℝ (Fin n)`. Uniform laws are `ballUniform` (normalized Lebesgue
  measure on the closed ball, from `Solutions/KSFiniteSources.lean`); the proposal `y + U` has the
  law of `u ↦ y + u` under `ballUniform n ℓ`.
* "Within distance `E`" is `Metric.infDist x S ≤ E` (closed version, which is the larger event).
* The parameters are real; rational parameters are the special case, and `boundaryFactor` is
  defined over any linearly ordered field so that its rational value can be computed exactly.
* The dimension satisfies `1 ≤ n`. For `n = 0` the sphere is empty, its `infDist` is `0` by
  convention, and the event would be everything.

## Proof

As in the paper. Every point considered lies in `B(R + ℓ)`. For `E ≤ 1`, only the hyperplanes with
`|(k + 1/2)h| ≤ R̄` matter; in each coordinate these are at most `2⌊R̄/h⌋ + 2 ≤ 2R̄/h + 3`. Each
gives a slab of volume at most `2E(2R̄)^{n−1}` inside the cube `[−R̄, R̄]^n`, so the union has
volume at most `E H_n`. The shell `R − E ≤ ‖x‖₂ ≤ R + E` has volume
`vol(B^n_2)((R+E)^n − (R−E)^n) ≤ 2nE(R+1)^{n−1} vol(B^n_2)`. Both laws have density at most
`1/(vol(B^n_2) r₀^n)`, and `vol(B^n_2) ≥ (2/n)^n` because the cube `[−1/n, 1/n]^n` lies in the
unit ball.
-/

namespace PurePrivacy1694.KSFinite

open MeasureTheory Metric Set
open scoped ENNReal

/-! ### The constants of Equation (A.45) -/

section Factor

variable {K : Type*} [Field K] [LinearOrder K]

/-- The slab factor `H_n = 2n(2R̄/h + 3)(2R̄)^{n−1}` with `R̄ = R + ℓ + 1` of Equation (A.45). -/
def boundarySlabFactor (n : ℕ) (R ℓ h : K) : K :=
  2 * n * (2 * (R + ℓ + 1) / h + 3) * (2 * (R + ℓ + 1)) ^ (n - 1)

/-- The boundary factor `𝓑_n = H_n (n/(2r₀))^n + 2n(R+1)^{n−1}/r₀^n` with `r₀ = min{R, ℓ}` of
Equation (A.45). -/
def boundaryFactor (n : ℕ) (R ℓ h : K) : K :=
  boundarySlabFactor n R ℓ h * ((n : K) / (2 * min R ℓ)) ^ n +
    2 * n * (R + 1) ^ (n - 1) / min R ℓ ^ n

end Factor

/-- For rational inputs, `𝓑_n` is the cast of a rational number computed by the same formula. -/
theorem boundaryFactor_ratCast (n : ℕ) (R ℓ h : ℚ) :
    ((boundaryFactor n R ℓ h : ℚ) : ℝ) = boundaryFactor n (R : ℝ) ℓ h := by
  simp only [boundaryFactor, boundarySlabFactor]
  push_cast
  rfl

/-! ### Decision hyperplanes and the boundary event -/

/-- The decision hyperplane `{x : x_i = (k + 1/2) h}` of rounding the `i`-th coordinate to the
nearest multiple of `h`. -/
def decisionHyperplane (n : ℕ) (h : ℝ) (i : Fin n) (k : ℤ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x i = ((k : ℝ) + 1 / 2) * h}

/-- The event of Lemma A.32: the point lies within distance `E` of a decision hyperplane of `κ` or
of the sphere `∂B^n_2(R)`. -/
def boundaryEvent (n : ℕ) (R h E : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∃ i k, infDist x (decisionHyperplane n h i k) ≤ E) ∨ infDist x (sphere 0 R) ≤ E}

/-- A rounding rule `κ : ℝ → ℤ` to the nearest multiple of `h`, with an arbitrary tie rule. -/
def IsNearestRounding (h : ℝ) (κ : ℝ → ℤ) : Prop :=
  ∀ t, |t - κ t * h| ≤ h / 2

private lemma bv_nontrivial (n : ℕ) (hn : 1 ≤ n) : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; omega)

private lemma bv_abs_apply_le (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private lemma bv_infDist_hyperplane (n : ℕ) (h : ℝ) (i : Fin n) (k : ℤ)
    (x : EuclideanSpace ℝ (Fin n)) :
    infDist x (decisionHyperplane n h i k) = |x i - ((k : ℝ) + 1 / 2) * h| := by
  set c : ℝ := ((k : ℝ) + 1 / 2) * h with hc
  have hmem : x + (c - x i) • EuclideanSpace.single i (1 : ℝ) ∈ decisionHyperplane n h i k := by
    simp [decisionHyperplane, c]
  apply le_antisymm
  · refine (infDist_le_dist_of_mem hmem).trans (le_of_eq ?_)
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, PiLp.norm_single, norm_one,
      mul_one, Real.norm_eq_abs, abs_sub_comm]
  · rw [le_infDist ⟨_, hmem⟩]
    intro y hy
    have hyi : y i = c := hy
    rw [← hyi, dist_eq_norm]
    simpa using bv_abs_apply_le n (x - y) i

private lemma bv_infDist_sphere (n : ℕ) (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R)
    (x : EuclideanSpace ℝ (Fin n)) :
    infDist x (sphere 0 R) = |‖x‖ - R| := by
  have := bv_nontrivial n hn
  have hne : (sphere (0 : EuclideanSpace ℝ (Fin n)) R).Nonempty :=
    NormedSpace.sphere_nonempty.mpr hR
  apply le_antisymm
  · by_cases hx : x = 0
    · obtain ⟨y, hy⟩ := hne
      refine (infDist_le_dist_of_mem hy).trans (le_of_eq ?_)
      rw [hx, dist_zero_left, mem_sphere_zero_iff_norm.mp hy, norm_zero, zero_sub, abs_neg,
        abs_of_nonneg hR]
    · have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hmem : (R / ‖x‖) • x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) R := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg hR hx'.le), div_mul_cancel₀ _ hx'.ne']
      refine (infDist_le_dist_of_mem hmem).trans (le_of_eq ?_)
      have hxy : x - (R / ‖x‖) • x = ((‖x‖ - R) / ‖x‖) • x := by
        rw [sub_div, div_self hx'.ne', sub_smul, one_smul]
      rw [dist_eq_norm, hxy, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hx',
        div_mul_cancel₀ _ hx'.ne']
  · rw [le_infDist hne]
    intro y hy
    rw [mem_sphere_zero_iff_norm] at hy
    rw [← hy, dist_eq_norm]
    exact abs_norm_sub_norm_le x y

/-- The boundary event in coordinates: some `|x_i − (k + 1/2)h| ≤ E`, or `|‖x‖₂ − R| ≤ E`. -/
theorem mem_boundaryEvent_iff (n : ℕ) (hn : 1 ≤ n) {R h E : ℝ} (hR : 0 ≤ R)
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ boundaryEvent n R h E ↔
      (∃ (i : Fin n) (k : ℤ), |x i - ((k : ℝ) + 1 / 2) * h| ≤ E) ∨ |‖x‖ - R| ≤ E := by
  simp only [boundaryEvent, mem_ofPred_eq, bv_infDist_hyperplane, bv_infDist_sphere n hn hR]

/-- The boundary event is a Borel set. -/
theorem measurableSet_boundaryEvent (n : ℕ) (R h E : ℝ) :
    MeasurableSet (boundaryEvent n R h E) := by
  have hset : boundaryEvent n R h E =
      (⋃ i, ⋃ k, {x | infDist x (decisionHyperplane n h i k) ≤ E}) ∪
        {x | infDist x (sphere 0 R) ≤ E} := by
    ext x
    simp [boundaryEvent]
  rw [hset]
  refine MeasurableSet.union (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun k => ?_) ?_
  · exact measurableSet_le (continuous_infDist_pt _).measurable measurable_const
  · exact measurableSet_le (continuous_infDist_pt _).measurable measurable_const

/-- Off the boundary event, a point within distance `E` has the same rounding in every
coordinate, for every nearest-multiple rounding rule `κ`. -/
theorem round_eq_of_not_mem_boundaryEvent (n : ℕ) (hn : 1 ≤ n) {R h E : ℝ} (hR : 0 ≤ R)
    (hh : 0 < h) {κ : ℝ → ℤ} (hκ : IsNearestRounding h κ) {x x' : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ boundaryEvent n R h E) (hxx' : dist x x' ≤ E) (i : Fin n) :
    κ (x i) = κ (x' i) := by
  rw [mem_boundaryEvent_iff n hn hR] at hx
  push Not at hx
  have hfar : ∀ k : ℤ, E < |x i - ((k : ℝ) + 1 / 2) * h| := fun k => hx.1 i k
  have hclose : |x i - x' i| ≤ E := by
    have := bv_abs_apply_le n (x - x') i
    simp only [PiLp.sub_apply] at this
    exact this.trans (by rwa [← dist_eq_norm])
  have h1 := hκ (x i)
  have h2 := hκ (x' i)
  rw [abs_le] at h1 h2 hclose
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · -- The hyperplane with `k = κ (x i)` separates the two coordinates.
    have hle : (κ (x i) : ℝ) + 1 ≤ (κ (x' i) : ℝ) := by exact_mod_cast hlt
    have hmul : ((κ (x i) : ℝ) + 1) * h ≤ (κ (x' i) : ℝ) * h :=
      mul_le_mul_of_nonneg_right hle hh.le
    have hk := hfar (κ (x i))
    have hc1 : x i ≤ ((κ (x i) : ℝ) + 1 / 2) * h := by linarith
    rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hk
    linarith
  · -- The hyperplane with `k = κ (x i) − 1` separates the two coordinates.
    have hle : (κ (x' i) : ℝ) + 1 ≤ (κ (x i) : ℝ) := by exact_mod_cast hlt
    have hmul : ((κ (x' i) : ℝ) + 1) * h ≤ (κ (x i) : ℝ) * h :=
      mul_le_mul_of_nonneg_right hle hh.le
    have hk := hfar (κ (x i) - 1)
    push_cast at hk
    have hc1 : ((κ (x i) : ℝ) - 1 + 1 / 2) * h ≤ x i := by linarith
    rw [abs_of_nonneg (by linarith)] at hk
    linarith

/-- Off the boundary event, a point within distance `E` makes the same support decision. -/
theorem mem_closedBall_iff_of_not_mem_boundaryEvent (n : ℕ) (hn : 1 ≤ n) {R h E : ℝ}
    (hR : 0 ≤ R) {x x' : EuclideanSpace ℝ (Fin n)} (hx : x ∉ boundaryEvent n R h E)
    (hxx' : dist x x' ≤ E) :
    x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ↔
      x' ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
  rw [mem_boundaryEvent_iff n hn hR] at hx
  push Not at hx
  have hfar := hx.2
  have hclose : |‖x‖ - ‖x'‖| ≤ E := (abs_norm_sub_norm_le x x').trans (by rwa [← dist_eq_norm])
  rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff]
  rw [abs_le] at hclose
  constructor
  · intro h1
    have : ‖x‖ - R < -E := by
      rcases lt_abs.mp hfar with h | h
      · linarith
      · linarith
    linarith
  · intro h1
    by_contra h2
    push Not at h2
    rcases lt_abs.mp hfar with h | h
    · linarith
    · linarith

/-! ### Volume estimates -/

private lemma bv_volume_box (n : ℕ) (a b : Fin n → ℝ) :
    volume {x : EuclideanSpace ℝ (Fin n) | ∀ j, a j ≤ x j ∧ x j ≤ b j} =
      ∏ j, ENNReal.ofReal (b j - a j) := by
  have hset : {x : EuclideanSpace ℝ (Fin n) | ∀ j, a j ≤ x j ∧ x j ≤ b j} =
      WithLp.ofLp ⁻¹' Icc a b := by
    ext x
    simp [Pi.le_def, forall_and]
  rw [hset, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]

private lemma bv_slab_volume_le (n : ℕ) (i : Fin n) (c E S : ℝ) (hE : 0 ≤ E) (hS : 0 ≤ S) :
    volume {x : EuclideanSpace ℝ (Fin n) | |x i - c| ≤ E ∧ ∀ j, |x j| ≤ S} ≤
      ENNReal.ofReal (2 * E * (2 * S) ^ (n - 1)) := by
  classical
  let a : Fin n → ℝ := fun j => if j = i then c - E else -S
  let b : Fin n → ℝ := fun j => if j = i then c + E else S
  have hsub : {x : EuclideanSpace ℝ (Fin n) | |x i - c| ≤ E ∧ ∀ j, |x j| ≤ S} ⊆
      {x | ∀ j, a j ≤ x j ∧ x j ≤ b j} := by
    rintro x ⟨h1, h2⟩ j
    rw [abs_le] at h1
    by_cases hj : j = i
    · subst hj
      simp only [a, b, if_pos rfl]
      constructor <;> linarith
    · simp only [a, b, if_neg hj]
      exact abs_le.mp (h2 j)
  have hprod : ∏ j, ENNReal.ofReal (b j - a j) =
      ENNReal.ofReal (2 * E) * ENNReal.ofReal (2 * S) ^ (n - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : ∀ j ∈ Finset.univ.erase i,
        ENNReal.ofReal (b j - a j) = ENNReal.ofReal (2 * S) := by
      intro j hj
      have hj' : j ≠ i := Finset.ne_of_mem_erase hj
      simp only [a, b, if_neg hj']
      congr 1
      ring
    rw [Finset.prod_congr rfl hrest, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    simp only [a, b, if_pos rfl]
    congr 2
    ring
  calc volume {x : EuclideanSpace ℝ (Fin n) | |x i - c| ≤ E ∧ ∀ j, |x j| ≤ S}
      ≤ volume {x : EuclideanSpace ℝ (Fin n) | ∀ j, a j ≤ x j ∧ x j ≤ b j} := measure_mono hsub
    _ = ENNReal.ofReal (2 * E) * ENNReal.ofReal (2 * S) ^ (n - 1) := by
      rw [bv_volume_box, hprod]
    _ = ENNReal.ofReal (2 * E * (2 * S) ^ (n - 1)) := by
      rw [ENNReal.ofReal_mul (p := 2 * E) (by linarith), ENNReal.ofReal_pow (by linarith)]

private lemma bv_unitBall_volume_ge (n : ℕ) :
    ENNReal.ofReal ((2 / n) ^ n) ≤ volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [← Measure.addHaar_unitClosedBall_eq_addHaar_unitBall]
  have hsub : {x : EuclideanSpace ℝ (Fin n) | ∀ j, -(1 / (n : ℝ)) ≤ x j ∧ x j ≤ 1 / n} ⊆
      closedBall 0 1 := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    have hsq : ‖x‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ j, x j ^ 2 ≤ ∑ _j : Fin n, (1 / (n : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun j _ => sq_le_sq' (hx j).1 (hx j).2
        _ = n * (1 / (n : ℝ)) ^ 2 := by simp
        _ ≤ 1 := by
            rcases Nat.eq_zero_or_pos n with hn | hn
            · subst hn
              simp
            · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
              have hval : (n : ℝ) * (1 / (n : ℝ)) ^ 2 = 1 / n := by
                field_simp
              rw [hval, div_le_one (by linarith)]
              exact hn'
    nlinarith [norm_nonneg x]
  calc ENNReal.ofReal ((2 / n) ^ n)
      = volume {x : EuclideanSpace ℝ (Fin n) | ∀ j, -(1 / (n : ℝ)) ≤ x j ∧ x j ≤ 1 / n} := by
        rw [bv_volume_box, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          show (1 / (n : ℝ)) - -(1 / (n : ℝ)) = 2 / n by ring,
          ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 / n)]
    _ ≤ volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := measure_mono hsub

private lemma bv_shell_volume_le (n : ℕ) {R E : ℝ} (hE : 0 ≤ E) (hE1 : E ≤ 1) (hER : E < R) :
    volume {x : EuclideanSpace ℝ (Fin n) | |‖x‖ - R| ≤ E} ≤
      ENNReal.ofReal (2 * n * E * (R + 1) ^ (n - 1)) *
        volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have hsub : {x : EuclideanSpace ℝ (Fin n) | |‖x‖ - R| ≤ E} ⊆
      closedBall 0 (R + E) \ ball 0 (R - E) := by
    intro x hx
    rw [mem_ofPred_eq, abs_le] at hx
    refine ⟨mem_closedBall_zero_iff.mpr (by linarith), fun h => ?_⟩
    rw [mem_ball_zero_iff] at h
    linarith
  have hball : ball (0 : EuclideanSpace ℝ (Fin n)) (R - E) ⊆ closedBall 0 (R + E) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hfin : volume (ball (0 : EuclideanSpace ℝ (Fin n)) (R - E)) ≠ ∞ := measure_ball_lt_top.ne
  have hVtop : volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ∞ := measure_ball_lt_top.ne
  have hpow : (R + E) ^ n - (R - E) ^ n ≤ 2 * n * E * (R + 1) ^ (n - 1) := by
    have h1 := abs_pow_sub_pow_le (R + E) (R - E) n
    have hmax : max |R + E| |R - E| = R + E := by
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      exact max_eq_left (by linarith)
    rw [hmax, show R + E - (R - E) = 2 * E by ring,
      abs_of_nonneg (show (0 : ℝ) ≤ 2 * E by linarith)] at h1
    have h2 : (R + E) ^ (n - 1) ≤ (R + 1) ^ (n - 1) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    calc (R + E) ^ n - (R - E) ^ n ≤ |(R + E) ^ n - (R - E) ^ n| := le_abs_self _
      _ ≤ 2 * E * n * (R + E) ^ (n - 1) := h1
      _ ≤ 2 * E * n * (R + 1) ^ (n - 1) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * n * E * (R + 1) ^ (n - 1) := by ring
  calc volume {x : EuclideanSpace ℝ (Fin n) | |‖x‖ - R| ≤ E}
      ≤ volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + E) \ ball 0 (R - E)) :=
        measure_mono hsub
    _ = ENNReal.ofReal ((R + E) ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) -
          ENNReal.ofReal ((R - E) ^ n) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
        rw [measure_sdiff hball measurableSet_ball.nullMeasurableSet hfin,
          Measure.addHaar_closedBall volume (0 : EuclideanSpace ℝ (Fin n)) (r := R + E)
            (by linarith),
          Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin n)) (r := R - E)
            (by linarith), finrank_euclideanSpace_fin]
    _ = ENNReal.ofReal ((R + E) ^ n - (R - E) ^ n) *
          volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
        have hRE : 0 ≤ (R - E) ^ n := pow_nonneg (by linarith) _
        rw [ENNReal.ofReal_sub _ hRE, ENNReal.sub_mul (fun _ _ => hVtop)]
    _ ≤ ENNReal.ofReal (2 * n * E * (R + 1) ^ (n - 1)) *
          volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
        gcongr

private lemma bv_slabFactor_nonneg (n : ℕ) {R ℓ h : ℝ} (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ) (hh : 0 < h) :
    0 ≤ boundarySlabFactor n R ℓ h := by
  have hS : 0 ≤ R + ℓ + 1 := by linarith
  unfold boundarySlabFactor
  positivity

private lemma bv_hyperplane_volume_le (n : ℕ) {R ℓ h E : ℝ} (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ)
    (hh : 0 < h) (hE : 0 ≤ E) (hE1 : E ≤ 1) :
    volume {x : EuclideanSpace ℝ (Fin n) |
        ‖x‖ ≤ R + ℓ ∧ ∃ (i : Fin n) (k : ℤ), |x i - ((k : ℝ) + 1 / 2) * h| ≤ E} ≤
      ENNReal.ofReal (E * boundarySlabFactor n R ℓ h) := by
  set S : ℝ := R + ℓ + 1 with hS
  set m : ℤ := ⌊S / h⌋ with hm
  have hS0 : 0 < S := by linarith
  have hm0 : 0 ≤ m := Int.floor_nonneg.mpr (div_nonneg hS0.le hh.le)
  have hmS : (m : ℝ) ≤ S / h := Int.floor_le _
  set T : Finset ℤ := Finset.Icc (-m - 1) m with hTdef
  have hT : (T.card : ℝ) = 2 * m + 2 := by
    have h1 := Int.card_Icc_of_le (a := -m - 1) (b := m) (by linarith)
    have h2 : ((T.card : ℤ) : ℝ) = ((m + 1 - (-m - 1) : ℤ) : ℝ) := congrArg _ h1
    push_cast at h2
    linarith
  have hsub : {x : EuclideanSpace ℝ (Fin n) |
        ‖x‖ ≤ R + ℓ ∧ ∃ (i : Fin n) (k : ℤ), |x i - ((k : ℝ) + 1 / 2) * h| ≤ E} ⊆
      ⋃ i : Fin n, ⋃ k ∈ T,
        {x : EuclideanSpace ℝ (Fin n) | |x i - ((k : ℝ) + 1 / 2) * h| ≤ E ∧ ∀ j, |x j| ≤ S} := by
    rintro x ⟨hx, i, k, hk⟩
    have hxj : ∀ j, |x j| ≤ S := fun j => (bv_abs_apply_le n x j).trans (by linarith)
    have hc : |((k : ℝ) + 1 / 2) * h| ≤ S := by
      have h1 : |((k : ℝ) + 1 / 2) * h| ≤ |x i| + |x i - ((k : ℝ) + 1 / 2) * h| := by
        have := abs_sub_abs_le_abs_sub (((k : ℝ) + 1 / 2) * h) (x i)
        rw [abs_sub_comm (((k : ℝ) + 1 / 2) * h)] at this
        linarith
      have h2 := bv_abs_apply_le n x i
      linarith
    have hkT : k ∈ T := by
      rw [abs_le] at hc
      rw [hTdef, Finset.mem_Icc]
      constructor
      · have h1 : (-(k : ℝ) - 1) ≤ S / h := by
          rw [le_div_iff₀ hh]
          nlinarith
        have h2 : -k - 1 ≤ m := Int.le_floor.mpr (by push_cast; exact h1)
        omega
      · have h1 : (k : ℝ) ≤ S / h := by
          rw [le_div_iff₀ hh]
          nlinarith
        exact Int.le_floor.mpr h1
    exact mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨k, hkT, hk, hxj⟩⟩
  calc volume {x : EuclideanSpace ℝ (Fin n) |
        ‖x‖ ≤ R + ℓ ∧ ∃ (i : Fin n) (k : ℤ), |x i - ((k : ℝ) + 1 / 2) * h| ≤ E}
      ≤ volume (⋃ i : Fin n, ⋃ k ∈ T,
          {x : EuclideanSpace ℝ (Fin n) | |x i - ((k : ℝ) + 1 / 2) * h| ≤ E ∧ ∀ j, |x j| ≤ S}) :=
        measure_mono hsub
    _ ≤ ∑ i : Fin n, ∑ k ∈ T, volume
          {x : EuclideanSpace ℝ (Fin n) | |x i - ((k : ℝ) + 1 / 2) * h| ≤ E ∧ ∀ j, |x j| ≤ S} :=
        (measure_iUnion_fintype_le _ _).trans
          (Finset.sum_le_sum fun i _ => measure_biUnion_finset_le _ _)
    _ ≤ ∑ _i : Fin n, ∑ _k ∈ T, ENNReal.ofReal (2 * E * (2 * S) ^ (n - 1)) := by
        gcongr with i _ k _
        exact bv_slab_volume_le n i _ E S hE hS0.le
    _ = ENNReal.ofReal (n * (2 * m + 2) * (2 * E * (2 * S) ^ (n - 1))) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← hT, ENNReal.ofReal_mul (p := (n : ℝ) * T.card) (by positivity),
          ENNReal.ofReal_mul (p := (n : ℝ)) (by positivity), ENNReal.ofReal_natCast,
          ENNReal.ofReal_natCast]
        ring
    _ ≤ ENNReal.ofReal (E * boundarySlabFactor n R ℓ h) := by
        apply ENNReal.ofReal_le_ofReal
        simp only [boundarySlabFactor]
        rw [← hS]
        have h2m : 2 * (m : ℝ) + 2 ≤ 2 * S / h + 3 := by
          rw [mul_div_assoc]
          linarith
        have hP : 0 ≤ 2 * n * E * (2 * S) ^ (n - 1) := by positivity
        calc (n : ℝ) * (2 * m + 2) * (2 * E * (2 * S) ^ (n - 1))
            = (2 * n * E * (2 * S) ^ (n - 1)) * (2 * m + 2) := by ring
          _ ≤ (2 * n * E * (2 * S) ^ (n - 1)) * (2 * S / h + 3) :=
              mul_le_mul_of_nonneg_left h2m hP
          _ = E * (2 * n * (2 * S / h + 3) * (2 * S) ^ (n - 1)) := by ring

private lemma bv_volume_bad_le (n : ℕ) (hn : 1 ≤ n) {R ℓ h E : ℝ} (hR : 0 < R) (hℓ : 0 < ℓ)
    (hh : 0 < h) (hE : 0 < E) (hE1 : E ≤ 1) (hER : E ≤ R / 2) :
    volume (boundaryEvent n R h E ∩ closedBall 0 (R + ℓ)) ≤
      ENNReal.ofReal (E * boundarySlabFactor n R ℓ h) +
        ENNReal.ofReal (2 * n * E * (R + 1) ^ (n - 1)) *
          volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have hsub : boundaryEvent n R h E ∩ closedBall 0 (R + ℓ) ⊆
      {x : EuclideanSpace ℝ (Fin n) |
          ‖x‖ ≤ R + ℓ ∧ ∃ (i : Fin n) (k : ℤ), |x i - ((k : ℝ) + 1 / 2) * h| ≤ E} ∪
        {x | |‖x‖ - R| ≤ E} := by
    rintro x ⟨hx, hxB⟩
    rw [mem_boundaryEvent_iff n hn hR.le] at hx
    rw [mem_closedBall_zero_iff] at hxB
    rcases hx with hx | hx
    · exact Or.inl ⟨hxB, hx⟩
    · exact Or.inr hx
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (bv_hyperplane_volume_le n hR.le hℓ.le hh hE.le hE1)
      (bv_shell_volume_le n hE.le hE1 (by linarith))))

private lemma bv_density_bound (n : ℕ) (hn : 1 ≤ n) {R ℓ h E r : ℝ} (hR : 0 < R) (hℓ : 0 < ℓ)
    (hh : 0 < h) (hE : 0 < E) (hr : min R ℓ ≤ r) (W : ℝ≥0∞)
    (hW : W ≤ ENNReal.ofReal (E * boundarySlabFactor n R ℓ h) +
        ENNReal.ofReal (2 * n * E * (R + 1) ^ (n - 1)) *
          volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    (volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) r))⁻¹ * W ≤
      ENNReal.ofReal (E * boundaryFactor n R ℓ h) := by
  have hVtop : volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ∞ := measure_ball_lt_top.ne
  have hV0 : volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ 0 :=
    (measure_ball_pos volume 0 one_pos).ne'
  set v : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal with hvdef
  have hVv : volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) = ENNReal.ofReal v :=
    (ENNReal.ofReal_toReal hVtop).symm
  have hv : 0 < v := ENNReal.toReal_pos hV0 hVtop
  have hv2 : (2 / n : ℝ) ^ n ≤ v := by
    have h1 := bv_unitBall_volume_ge n
    rw [hVv] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hv.le).mp h1
  have hr0 : 0 < min R ℓ := lt_min hR hℓ
  have hrpos : 0 < r := hr0.trans_le hr
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hH := bv_slabFactor_nonneg n hR.le hℓ.le hh
  set H := boundarySlabFactor n R ℓ h with hHdef
  set C : ℝ := 2 * n * E * (R + 1) ^ (n - 1) with hCdef
  have hC : 0 ≤ C := by
    have : 0 ≤ R + 1 := by linarith
    rw [hCdef]
    positivity
  rw [hVv, ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_add (by positivity) (by positivity)] at hW
  rw [Measure.addHaar_closedBall volume 0 hrpos.le, finrank_euclideanSpace_fin, hVv,
    ← ENNReal.ofReal_mul (by positivity)]
  calc (ENNReal.ofReal (r ^ n * v))⁻¹ * W
      ≤ (ENNReal.ofReal (r ^ n * v))⁻¹ * ENNReal.ofReal (E * H + C * v) := by gcongr
    _ = ENNReal.ofReal ((r ^ n * v)⁻¹ * (E * H + C * v)) := by
        rw [ENNReal.ofReal_mul (p := (r ^ n * v)⁻¹) (by positivity),
          ENNReal.ofReal_inv_of_pos (x := r ^ n * v) (by positivity)]
    _ ≤ ENNReal.ofReal (E * boundaryFactor n R ℓ h) := by
        apply ENNReal.ofReal_le_ofReal
        set r₀ := min R ℓ with hr₀
        have hfac : ((n : ℝ) / (2 * r₀)) ^ n = (r₀ ^ n * (2 / n) ^ n)⁻¹ := by
          rw [← mul_pow, ← inv_pow]
          congr 1
          field_simp
        have hsplit : (r ^ n * v)⁻¹ * (E * H + C * v) =
            (E * H) * (r ^ n * v)⁻¹ + C * (r ^ n)⁻¹ := by
          field_simp
        have hB : E * boundaryFactor n R ℓ h =
            (E * H) * (r₀ ^ n * (2 / n) ^ n)⁻¹ + C * (r₀ ^ n)⁻¹ := by
          rw [boundaryFactor, ← hHdef, ← hr₀, hfac, hCdef]
          field_simp
        rw [hsplit, hB]
        have hpos0 : 0 < r₀ ^ n * (2 / n) ^ n := by positivity
        have hle1 : r₀ ^ n * (2 / n) ^ n ≤ r ^ n * v :=
          mul_le_mul (pow_le_pow_left₀ hr0.le hr _) hv2 (by positivity) (by positivity)
        have hle2 : r₀ ^ n ≤ r ^ n := pow_le_pow_left₀ hr0.le hr _
        gcongr

/-! ### Lemma A.32 -/

/-- **Lemma A.32**, initial point: a uniform point of `B^n_2(R)` lies within distance `E` of a
decision hyperplane of `κ` or of `∂B^n_2(R)` with probability at most `E 𝓑_n`. -/
theorem boundaryVolume_uniform (n : ℕ) (hn : 1 ≤ n) {R ℓ h E : ℝ} (hR : 0 < R) (hℓ : 0 < ℓ)
    (hh : 0 < h) (hE : 0 < E) (hEm : E ≤ min 1 (R / 2)) :
    ballUniform n R (boundaryEvent n R h E) ≤ ENNReal.ofReal (E * boundaryFactor n R ℓ h) := by
  have hE1 : E ≤ 1 := hEm.trans (min_le_left _ _)
  have hER : E ≤ R / 2 := hEm.trans (min_le_right _ _)
  rw [ballUniform, Measure.smul_apply, Measure.restrict_apply' measurableSet_closedBall,
    smul_eq_mul]
  refine bv_density_bound n hn hR hℓ hh hE (min_le_left _ _) _
    ((measure_mono ?_).trans (bv_volume_bad_le n hn hR hℓ hh hE hE1 hER))
  exact inter_subset_inter_right _ (closedBall_subset_closedBall (by linarith))

/-- **Lemma A.32**, fresh proposal: for every centre `y ∈ B^n_2(R)`, the proposal `y + U` with
`U ∼ Unif(B^n_2(ℓ))` lies within distance `E` of a decision hyperplane of `κ` or of `∂B^n_2(R)`
with probability at most `E 𝓑_n`. -/
theorem boundaryVolume_proposal (n : ℕ) (hn : 1 ≤ n) {R ℓ h E : ℝ} (hR : 0 < R) (hℓ : 0 < ℓ)
    (hh : 0 < h) (hE : 0 < E) (hEm : E ≤ min 1 (R / 2)) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ closedBall 0 R) :
    ballUniform n ℓ ((fun u => y + u) ⁻¹' boundaryEvent n R h E) ≤
      ENNReal.ofReal (E * boundaryFactor n R ℓ h) := by
  have hE1 : E ≤ 1 := hEm.trans (min_le_left _ _)
  have hER : E ≤ R / 2 := hEm.trans (min_le_right _ _)
  rw [ballUniform, Measure.smul_apply, Measure.restrict_apply' measurableSet_closedBall,
    smul_eq_mul]
  refine bv_density_bound n hn hR hℓ hh hE (min_le_right _ _) _ ?_
  have hsub : (fun u => y + u) ⁻¹' boundaryEvent n R h E ∩ closedBall 0 ℓ ⊆
      (fun u => y + u) ⁻¹' (boundaryEvent n R h E ∩ closedBall 0 (R + ℓ)) := by
    rintro u ⟨hu1, hu2⟩
    refine ⟨hu1, ?_⟩
    rw [mem_closedBall_zero_iff] at hu2 hy
    show y + u ∈ closedBall 0 (R + ℓ)
    rw [mem_closedBall_zero_iff]
    exact (norm_add_le y u).trans (add_le_add hy hu2)
  calc volume ((fun u => y + u) ⁻¹' boundaryEvent n R h E ∩ closedBall 0 ℓ)
      ≤ volume ((fun u => y + u) ⁻¹' (boundaryEvent n R h E ∩ closedBall 0 (R + ℓ))) :=
        measure_mono hsub
    _ = volume (boundaryEvent n R h E ∩ closedBall 0 (R + ℓ)) := measure_preimage_add _ _ _
    _ ≤ _ := bv_volume_bad_le n hn hR hℓ hh hE hE1 hER

/-- **Lemma A.32**, conditional form: if the centre is a measurable function of a history drawn
independently of `U ∼ Unif(B^n_2(ℓ))`, the proposal is near a boundary with probability at most
`E 𝓑_n`. -/
theorem boundaryVolume_proposal_history (n : ℕ) (hn : 1 ≤ n) {R ℓ h E : ℝ} (hR : 0 < R)
    (hℓ : 0 < ℓ) (hh : 0 < h) (hE : 0 < E) (hEm : E ≤ min 1 (R / 2)) {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {center : Ω → EuclideanSpace ℝ (Fin n)} (hc : Measurable center)
    (hcR : ∀ ω, center ω ∈ closedBall 0 R) :
    (μ.prod (ballUniform n ℓ)) {p | center p.1 + p.2 ∈ boundaryEvent n R h E} ≤
      ENNReal.ofReal (E * boundaryFactor n R ℓ h) := by
  set B := boundaryEvent n R h E with hB
  have hf : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin n) => center p.1 + p.2) :=
    (hc.comp measurable_fst).add measurable_snd
  have hmeas : MeasurableSet {p : Ω × EuclideanSpace ℝ (Fin n) | center p.1 + p.2 ∈ B} :=
    measurableSet_preimage hf (measurableSet_boundaryEvent n R h E)
  have : SFinite (ballUniform n ℓ) := by
    unfold ballUniform
    infer_instance
  have hpt : ∀ ω, ballUniform n ℓ
      (Prod.mk ω ⁻¹' {p : Ω × EuclideanSpace ℝ (Fin n) | center p.1 + p.2 ∈ B}) ≤
        ENNReal.ofReal (E * boundaryFactor n R ℓ h) := by
    intro ω
    have hset : Prod.mk ω ⁻¹' {p : Ω × EuclideanSpace ℝ (Fin n) | center p.1 + p.2 ∈ B} =
        (fun u => center ω + u) ⁻¹' B := rfl
    rw [hset]
    exact boundaryVolume_proposal n hn hR hℓ hh hE hEm (hcR ω)
  rw [Measure.prod_apply hmeas]
  calc ∫⁻ ω, ballUniform n ℓ
        (Prod.mk ω ⁻¹' {p : Ω × EuclideanSpace ℝ (Fin n) | center p.1 + p.2 ∈ B}) ∂μ
      ≤ ∫⁻ _ω, ENNReal.ofReal (E * boundaryFactor n R ℓ h) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal (E * boundaryFactor n R ℓ h) := by
        rw [lintegral_const, measure_univ, mul_one]

end PurePrivacy1694.KSFinite
