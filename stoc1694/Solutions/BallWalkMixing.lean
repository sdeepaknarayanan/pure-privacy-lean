import Solutions.BallWalkKernel
import Solutions.BallGeometry

set_option autoImplicit false

/-!
# Mixing of the lazy Metropolis ball walk

Source: STOC 2027 submission 1694, Appendix A.4.2, paragraph "Mixing for a fixed
approximate density" (printed p.224), used again in Lemma A.29 (p.239).

This file proves the target `BallWalkMixing` of `Solutions/KSBallWalk.lean` from the two
cited results `LV07Isoperimetry` and `LV07Mixing`. The argument is the
Lovász–Simonovits conductance bound.

* Acceptance (`ballMix_accept_ratio`): for `x, y ∈ B(0, R)` with `‖x - y‖ ≤ ℓ`,
  `w y ≥ e^{-5/2} w x`, as `L ℓ ≤ 1/2` and `ξ ≤ 1`.
* Overlap (`ballMix_overlap`): if `‖x - y‖ ≤ ℓ / (16 √d)` then the step measures from
  `x` and `y` share mass `c₃ = (3/32) e^{-5/2}`, in the form `P x Aᶜ + P y A ≥ c₃`.
  The geometric input is `ballMix_overlap_volume`, from the slab bound.
* Conductance (`ballMix_conductance`): for any reversible Markov kernel with this
  overlap property and a separated isoperimetric inequality with constant `κ ≤ 1`,
  `Φ(A) ≥ (c₃ κ / 32) π(A)` whenever `π(A) ≤ 1/2`.
* Isoperimetry (`ballMix_isoperimetry`): [LV07, Theorem 2.5] for `f`, transferred to
  `π_w` with the factor `e^{-6ξ}`, using the cross-ratio bound
  `d_B(u, v) ≥ ‖u - v‖ / R` (`ballMix_crossRatioDist_ge`).
* Mixing (`ballWalkMixing`): [LV07, Lemma 9.1] with `s = δ / (4 M)`.

The constants: `c₃ = (3/32) e^{-5/2}`, the conductance is
`Φ₀ = c₄ ℓ / (R √d)` with `c₄ = c₃ e^{-6} / 512`, and `C = 2 / c₄²`.
-/

open MeasureTheory ProbabilityTheory Metric Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace PurePrivacy1694.BallWalk

open PurePrivacy1694.Cited

variable {d : ℕ}

private lemma ballMix_one_le_sqrt (hd : 1 ≤ d) : 1 ≤ Real.sqrt d := by
  rw [Real.one_le_sqrt]
  exact_mod_cast hd

/-! ## Geometry -/

/-- Two balls of radius `ℓ` whose centres are at most `ℓ / (16 √d)` apart share at least
`15/16` of their volume. -/
theorem ballMix_ball_inter_ball_ge (hd : 1 ≤ d) {ℓ : ℝ} (hℓ : 0 < ℓ) {x y : E d}
    (hxy : dist x y ≤ ℓ / (16 * Real.sqrt d)) :
    ENNReal.ofReal (15 / 16) * volume (closedBall x ℓ) ≤
      volume (closedBall x ℓ ∩ closedBall y ℓ) := by
  have hsd := ballMix_one_le_sqrt hd
  have hsd0 : 0 < Real.sqrt d := by linarith
  have hV : volume (closedBall x ℓ) ≠ ∞ := measure_closedBall_lt_top.ne
  by_cases hxy0 : x = y
  · subst hxy0
    rw [Set.inter_self]
    calc ENNReal.ofReal (15 / 16) * volume (closedBall x ℓ)
        ≤ 1 * volume (closedBall x ℓ) := by
          gcongr
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by norm_num)
      _ = volume (closedBall x ℓ) := one_mul _
  set h := dist x y with hh
  have hpos : 0 < h := dist_pos.2 hxy0
  set u : E d := h⁻¹ • (y - x) with hu_def
  have hu : ‖u‖ = 1 := by
    rw [hu_def, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, ← dist_eq_norm, dist_comm,
      ← hh, inv_mul_cancel₀ hpos.ne']
  have hyx : y - x = h • u := by
    rw [hu_def, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have huu : ⟪u, u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hu]
    norm_num
  set σ := h / 2 with hσ
  have hσ0 : 0 ≤ σ := by positivity
  set A := {z ∈ closedBall x ℓ | σ < ⟪z - x, u⟫} with hA_def
  set A' := {z ∈ closedBall y ℓ | σ < ⟪z - y, -u⟫} with hA'_def
  have hzy : ∀ z : E d, z - y = (z - x) - h • u := by
    intro z
    rw [← hyx]
    abel
  have hA : A ⊆ closedBall x ℓ ∩ closedBall y ℓ := by
    rintro z ⟨hz1, hz2⟩
    refine ⟨hz1, ?_⟩
    rw [mem_closedBall, dist_eq_norm] at hz1 ⊢
    have hsq : ‖z - y‖ ^ 2 = ‖z - x‖ ^ 2 - 2 * h * ⟪z - x, u⟫ + h ^ 2 := by
      rw [hzy z, norm_sub_sq_real, real_inner_smul_right, norm_smul, hu,
        Real.norm_of_nonneg hpos.le]
      ring
    have : ‖z - y‖ ^ 2 ≤ ℓ ^ 2 := by nlinarith [norm_nonneg (z - x)]
    nlinarith [norm_nonneg (z - y)]
  have hA' : A' ⊆ closedBall x ℓ ∩ closedBall y ℓ := by
    rintro z ⟨hz1, hz2⟩
    refine ⟨?_, hz1⟩
    rw [mem_closedBall, dist_eq_norm] at hz1 ⊢
    have hzx : z - x = (z - y) - h • (-u) := by
      rw [hzy z, smul_neg, sub_neg_eq_add, sub_add_cancel]
    have hsq : ‖z - x‖ ^ 2 = ‖z - y‖ ^ 2 - 2 * h * ⟪z - y, -u⟫ + h ^ 2 := by
      rw [hzx, norm_sub_sq_real, real_inner_smul_right, norm_smul, norm_neg, hu,
        Real.norm_of_nonneg hpos.le]
      ring
    have : ‖z - x‖ ^ 2 ≤ ℓ ^ 2 := by nlinarith [norm_nonneg (z - y)]
    nlinarith [norm_nonneg (z - x)]
  have hdisj : Disjoint A A' := by
    rw [Set.disjoint_left]
    rintro z ⟨_, hz1⟩ ⟨_, hz2⟩
    have : ⟪z - y, -u⟫ = h - ⟪z - x, u⟫ := by
      rw [hzy z, inner_neg_right, inner_sub_left, real_inner_smul_left, huu]
      ring
    linarith
  have hcont : Continuous fun z : E d => ⟪z - y, -u⟫ := by fun_prop
  have hA'meas : MeasurableSet A' :=
    measurableSet_closedBall.inter (measurableSet_lt measurable_const hcont.measurable)
  have hVy : volume (closedBall y ℓ) = volume (closedBall x ℓ) := by
    rw [Measure.addHaar_closedBall_center volume y, Measure.addHaar_closedBall_center volume x]
  set q := 2 * σ * Real.sqrt d / ℓ with hq_def
  have h1 : volume (closedBall x ℓ) ≤ 2 * volume A + ENNReal.ofReal q * volume (closedBall x ℓ) :=
    ballGeom_halfball hd x u hu hℓ hσ0
  have h2 : volume (closedBall x ℓ) ≤ 2 * volume A' + ENNReal.ofReal q * volume (closedBall x ℓ) := by
    have := ballGeom_halfball hd y (-u) (by rw [norm_neg, hu]) hℓ hσ0
    rwa [hVy] at this
  have hq0 : 0 ≤ q := by positivity
  have hq : q ≤ 1 / 16 := by
    have h4 : h * (16 * Real.sqrt d) ≤ ℓ := (le_div_iff₀ (by positivity)).1 hxy
    rw [hq_def, div_le_iff₀ hℓ, hσ]
    nlinarith
  set V := volume (closedBall x ℓ) with hV_def
  set J := volume (closedBall x ℓ ∩ closedBall y ℓ) with hJ_def
  have hJ : volume A + volume A' ≤ J := by
    rw [← measure_union hdisj hA'meas]
    exact measure_mono (Set.union_subset hA hA')
  have hJfin : J ≠ ∞ := ne_top_of_le_ne_top hV (measure_mono Set.inter_subset_left)
  have hAfin : volume A ≠ ∞ :=
    ne_top_of_le_ne_top hJfin (le_trans le_self_add hJ)
  have hA'fin : volume A' ≠ ∞ :=
    ne_top_of_le_ne_top hJfin (le_trans le_add_self hJ)
  have r1 := ENNReal.toReal_mono (by finiteness) h1
  have r2 := ENNReal.toReal_mono (by finiteness) h2
  have rJ := ENNReal.toReal_mono hJfin hJ
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hq0] at r1 r2
  rw [ENNReal.toReal_add hAfin hA'fin] at rJ
  have h2r : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2r] at r1 r2
  rw [← ENNReal.ofReal_toReal hV, ← ENNReal.ofReal_toReal hJfin,
    ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have hV0 : 0 ≤ V.toReal := ENNReal.toReal_nonneg
  nlinarith

/-- For `x ∈ B(0, R)`, `ℓ ≤ R / (10 √d)` and `‖x - y‖ ≤ ℓ / (16 √d)`, the set of points of
`B(0, R)` within `ℓ` of both `x` and `y` has at least `3/16` of the volume of `B(x, ℓ)`. -/
theorem ballMix_overlap_volume (hd : 1 ≤ d) {R ℓ : ℝ} (hR : 0 < R) (hℓ : 0 < ℓ)
    (hℓR : ℓ ≤ R / (10 * Real.sqrt d)) {x y : E d} (hx : x ∈ closedBall (0 : E d) R)
    (hxy : dist x y ≤ ℓ / (16 * Real.sqrt d)) :
    ENNReal.ofReal (3 / 16) * volume (closedBall x ℓ) ≤
      volume ((closedBall x ℓ ∩ closedBall (0 : E d) R) ∩
        (closedBall x ℓ ∩ closedBall y ℓ)) := by
  have hV : volume (closedBall x ℓ) ≠ ∞ := measure_closedBall_lt_top.ne
  have h1 := ball_inter_support_ge hd hR hℓ hℓR hx
  have h2 := ballMix_ball_inter_ball_ge hd hℓ hxy
  have h3 := measure_union_add_inter (μ := volume) (closedBall x ℓ ∩ closedBall (0 : E d) R)
    (measurableSet_closedBall.inter measurableSet_closedBall :
      MeasurableSet (closedBall x ℓ ∩ closedBall y ℓ))
  have h4 : volume ((closedBall x ℓ ∩ closedBall (0 : E d) R) ∪
      (closedBall x ℓ ∩ closedBall y ℓ)) ≤ volume (closedBall x ℓ) :=
    measure_mono (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
  set V := volume (closedBall x ℓ) with hV_def
  set s1 := volume (closedBall x ℓ ∩ closedBall (0 : E d) R) with hs1
  set t1 := volume (closedBall x ℓ ∩ closedBall y ℓ) with ht1
  set u1 := volume ((closedBall x ℓ ∩ closedBall (0 : E d) R) ∪
      (closedBall x ℓ ∩ closedBall y ℓ)) with hu1
  set g := volume ((closedBall x ℓ ∩ closedBall (0 : E d) R) ∩
      (closedBall x ℓ ∩ closedBall y ℓ)) with hg
  have hu1f : u1 ≠ ∞ := ne_top_of_le_ne_top hV h4
  have hs1f : s1 ≠ ∞ := ne_top_of_le_ne_top hV (measure_mono Set.inter_subset_left)
  have ht1f : t1 ≠ ∞ := ne_top_of_le_ne_top hV (measure_mono Set.inter_subset_left)
  have hgf : g ≠ ∞ := ne_top_of_le_ne_top hs1f (measure_mono Set.inter_subset_left)
  have r1 := ENNReal.toReal_mono hs1f h1
  have r2 := ENNReal.toReal_mono ht1f h2
  have r3 := congrArg ENNReal.toReal h3
  have r4 := ENNReal.toReal_mono hV h4
  rw [ENNReal.toReal_mul] at r1 r2
  rw [ENNReal.toReal_add hu1f hgf, ENNReal.toReal_add hs1f ht1f] at r3
  norm_num at r1 r2
  rw [← ENNReal.ofReal_toReal hV, ← ENNReal.ofReal_toReal hgf,
    ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  linarith

/-! ## Acceptance and overlap -/

/-- Near-log-concave weights: for `x, y ∈ B(0, R)` at distance at most `ℓ ≤ 1/(2(1+L))`,
`w y ≥ e^{-5/2} w x`. -/
theorem ballMix_accept_ratio {R L ξ c ℓ : ℝ} {f w : E d → ℝ} (hξ1 : ξ ≤ 1) (hL : 0 ≤ L)
    (hsupp : {x | 0 < f x} = closedBall (0 : E d) R)
    (hlip : ∀ x ∈ closedBall (0 : E d) R, ∀ y ∈ closedBall (0 : E d) R,
      |Real.log (f x) - Real.log (f y)| ≤ L * dist x y)
    (hc : 0 < c) (hcw : ∀ x, Real.exp (-ξ) * f x ≤ c * w x ∧ c * w x ≤ Real.exp ξ * f x)
    (hℓL : ℓ ≤ 1 / (2 * (1 + L))) {x y : E d} (hx : x ∈ closedBall (0 : E d) R)
    (hy : y ∈ closedBall (0 : E d) R) (hxy : dist x y ≤ ℓ) :
    Real.exp (-(5 / 2)) * w x ≤ w y := by
  have hfx : 0 < f x := by
    have : x ∈ {x | 0 < f x} := hsupp ▸ hx
    exact this
  have hfy : 0 < f y := by
    have : y ∈ {x | 0 < f x} := hsupp ▸ hy
    exact this
  have hLℓ : L * ℓ ≤ 1 / 2 := by
    have h1 : ℓ * (2 * (1 + L)) ≤ 1 := (le_div_iff₀ (by positivity)).1 hℓL
    have hℓ0 : 0 ≤ ℓ := le_trans dist_nonneg hxy
    nlinarith
  have hlog : Real.log (f x) - Real.log (f y) ≤ 1 / 2 := by
    have h1 := (abs_le.1 (hlip x hx y hy)).2
    have h2 : L * dist x y ≤ L * ℓ := mul_le_mul_of_nonneg_left hxy hL
    linarith
  have hfy' : f x * Real.exp (-(1 / 2)) ≤ f y := by
    rw [← Real.exp_log hfx, ← Real.exp_add, ← Real.exp_log hfy]
    exact Real.exp_le_exp.2 (by linarith)
  have hfx' : Real.exp (-ξ) * (c * w x) ≤ f x := by
    have h := (hcw x).2
    have : Real.exp (-ξ) * Real.exp ξ = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (-ξ) * (c * w x) ≤ Real.exp (-ξ) * (Real.exp ξ * f x) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = f x := by rw [← mul_assoc, this, one_mul]
  have hwx : 0 ≤ c * w x := le_trans (mul_nonneg (Real.exp_pos _).le hfx.le) (hcw x).1
  have hexp : Real.exp (-(5 / 2)) ≤ Real.exp (-ξ) * Real.exp (-(1 / 2)) * Real.exp (-ξ) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have key : Real.exp (-(5 / 2)) * (c * w x) ≤ c * w y := by
    calc Real.exp (-(5 / 2)) * (c * w x)
        ≤ Real.exp (-ξ) * Real.exp (-(1 / 2)) * Real.exp (-ξ) * (c * w x) :=
          mul_le_mul_of_nonneg_right hexp hwx
      _ = Real.exp (-ξ) * (Real.exp (-ξ) * (c * w x) * Real.exp (-(1 / 2))) := by ring
      _ ≤ Real.exp (-ξ) * (f x * Real.exp (-(1 / 2))) := by
          gcongr
      _ ≤ Real.exp (-ξ) * f y := by gcongr
      _ ≤ c * w y := (hcw y).1
  have : c * (Real.exp (-(5 / 2)) * w x) ≤ c * w y := by linarith
  exact le_of_mul_le_mul_left this hc

private lemma ballMix_accept_ge {w : E d → ℝ} {R a : ℝ} (hw : GoodWeight w R) (ha1 : a ≤ 1)
    {x z : E d} (hx : x ∈ closedBall (0 : E d) R) (hz : z ∈ closedBall (0 : E d) R)
    (h : a * w x ≤ w z) : a ≤ accept w R x z := by
  unfold accept
  rw [if_pos hz]
  exact le_min ha1 ((le_div_iff₀ (hw.pos x hx)).2 (by linarith))

/-- The non-lazy part of a step from `x` dominates `a / (2 V)` times Lebesgue measure on any
measurable set `G ⊆ B(x, ℓ)` where the acceptance probability is at least `a`. -/
private lemma ballMix_stepMeasure_ge {R ℓ a : ℝ} {w : E d → ℝ} {x : E d} {G T : Set (E d)}
    (hG : MeasurableSet G) (hT : MeasurableSet T) (hGx : G ⊆ closedBall x ℓ)
    (hacc : ∀ z ∈ G, a ≤ accept w R x z) :
    2⁻¹ * ((volume (closedBall x ℓ))⁻¹ * (ENNReal.ofReal a * volume (G ∩ T))) ≤
      stepMeasure w R ℓ x T := by
  have h1 : 2⁻¹ * ∫⁻ z in T, ENNReal.ofReal (accept w R x z) ∂proposal ℓ x ≤
      stepMeasure w R ℓ x T := by
    simp only [stepMeasure, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      withDensity_apply _ hT]
    calc 2⁻¹ * ∫⁻ z in T, ENNReal.ofReal (accept w R x z) ∂proposal ℓ x
        ≤ 2⁻¹ * (∫⁻ z in T, ENNReal.ofReal (accept w R x z) ∂proposal ℓ x +
            ENNReal.ofReal (1 - moveMass w R ℓ x) * Measure.dirac x T) := by
          gcongr
          exact le_self_add
      _ ≤ _ := le_add_self
  have h2 : (volume (closedBall x ℓ))⁻¹ * (ENNReal.ofReal a * volume (G ∩ T)) ≤
      ∫⁻ z in T, ENNReal.ofReal (accept w R x z) ∂proposal ℓ x := by
    rw [proposal, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
      Measure.restrict_restrict hT]
    gcongr
    calc ENNReal.ofReal a * volume (G ∩ T)
        = ∫⁻ _ in G ∩ T, ENNReal.ofReal a := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ z in G ∩ T, ENNReal.ofReal (accept w R x z) :=
          setLIntegral_mono' (hG.inter hT)
            (fun z hz => ENNReal.ofReal_le_ofReal (hacc z hz.1))
      _ ≤ ∫⁻ z in T ∩ closedBall x ℓ, ENNReal.ofReal (accept w R x z) :=
          lintegral_mono_set (fun z hz => ⟨hz.2, hGx hz.1⟩)
  calc 2⁻¹ * ((volume (closedBall x ℓ))⁻¹ * (ENNReal.ofReal a * volume (G ∩ T)))
      ≤ 2⁻¹ * ∫⁻ z in T, ENNReal.ofReal (accept w R x z) ∂proposal ℓ x := by gcongr
    _ ≤ _ := h1

/-- Overlap of nearby steps: if `w y ≥ a w x` for all `x, y ∈ B(0, R)` at distance at most
`ℓ`, then for `x, y ∈ B(0, R)` at distance at most `ℓ / (16 √d)` and every measurable `A`,
`P x Aᶜ + P y A ≥ (3/32) a`. -/
theorem ballMix_overlap (hd : 1 ≤ d) {R ℓ a : ℝ} (hR : 0 < R) (hℓ : 0 < ℓ)
    (hℓR : ℓ ≤ R / (10 * Real.sqrt d)) {w : E d → ℝ} (hw : GoodWeight w R) (ha : 0 ≤ a)
    (ha1 : a ≤ 1)
    (hratio : ∀ x ∈ closedBall (0 : E d) R, ∀ y ∈ closedBall (0 : E d) R, dist x y ≤ ℓ →
      a * w x ≤ w y)
    {x y : E d} (hx : x ∈ closedBall (0 : E d) R) (hy : y ∈ closedBall (0 : E d) R)
    (hxy : dist x y ≤ ℓ / (16 * Real.sqrt d)) {A : Set (E d)} (hA : MeasurableSet A) :
    ENNReal.ofReal (3 / 32 * a) ≤ stepMeasure w R ℓ x Aᶜ + stepMeasure w R ℓ y A := by
  set G := (closedBall x ℓ ∩ closedBall (0 : E d) R) ∩ (closedBall x ℓ ∩ closedBall y ℓ)
    with hG_def
  have hGm : MeasurableSet G :=
    (measurableSet_closedBall.inter measurableSet_closedBall).inter
      (measurableSet_closedBall.inter measurableSet_closedBall)
  have hGx : G ⊆ closedBall x ℓ := fun z hz => hz.1.1
  have hGy : G ⊆ closedBall y ℓ := fun z hz => hz.2.2
  have hGB : G ⊆ closedBall (0 : E d) R := fun z hz => hz.1.2
  have haccx : ∀ z ∈ G, a ≤ accept w R x z := fun z hz =>
    ballMix_accept_ge hw ha1 hx (hGB hz)
      (hratio x hx z (hGB hz) (by rw [dist_comm]; exact mem_closedBall.1 (hGx hz)))
  have haccy : ∀ z ∈ G, a ≤ accept w R y z := fun z hz =>
    ballMix_accept_ge hw ha1 hy (hGB hz)
      (hratio y hy z (hGB hz) (by rw [dist_comm]; exact mem_closedBall.1 (hGy hz)))
  have hx1 := ballMix_stepMeasure_ge (R := R) hGm hA.compl hGx haccx
  have hy1 := ballMix_stepMeasure_ge (R := R) hGm hA hGy haccy
  have hVy : volume (closedBall y ℓ) = volume (closedBall x ℓ) := by
    rw [Measure.addHaar_closedBall_center volume y, Measure.addHaar_closedBall_center volume x]
  rw [hVy] at hy1
  have hvol := ballMix_overlap_volume hd hR hℓ hℓR hx hxy
  rw [← hG_def] at hvol
  set V := volume (closedBall x ℓ) with hV_def
  have hV0 : V ≠ 0 := (measure_closedBall_pos volume x hℓ).ne'
  have hVt : V ≠ ∞ := measure_closedBall_lt_top.ne
  have hsplit : volume (G ∩ Aᶜ) + volume (G ∩ A) = volume G := by
    rw [add_comm, ← Set.sdiff_eq, measure_inter_add_sdiff G hA]
  have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  calc ENNReal.ofReal (3 / 32 * a)
      = 2⁻¹ * ENNReal.ofReal a * ENNReal.ofReal (3 / 16) * (V⁻¹ * V) := by
        rw [ENNReal.inv_mul_cancel hV0 hVt, mul_one, h2, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ = 2⁻¹ * (V⁻¹ * (ENNReal.ofReal a * (ENNReal.ofReal (3 / 16) * V))) := by ring
    _ ≤ 2⁻¹ * (V⁻¹ * (ENNReal.ofReal a * volume G)) := by gcongr
    _ = 2⁻¹ * (V⁻¹ * (ENNReal.ofReal a * volume (G ∩ Aᶜ))) +
          2⁻¹ * (V⁻¹ * (ENNReal.ofReal a * volume (G ∩ A))) := by
        rw [← hsplit]
        ring
    _ ≤ stepMeasure w R ℓ x Aᶜ + stepMeasure w R ℓ y A := add_le_add hx1 hy1

/-! ## The cross-ratio distance in a ball -/

/-- For interior points `u ≠ v` of `B(0, R)`, the cross-ratio distance satisfies
`d_B(u, v) ≥ ‖u - v‖ / R`. -/
theorem ballMix_crossRatioDist_ge {R : ℝ} (hR : 0 < R) {u v : E d}
    (hu : u ∈ ball (0 : E d) R) (hv : v ∈ ball (0 : E d) R) (huv : u ≠ v) :
    dist u v / R ≤ crossRatioDist (closedBall (0 : E d) R) u v := by
  set T := {t : ℝ | u + t • (v - u) ∈ closedBall (0 : E d) R} with hT
  set h := ‖v - u‖ with hh
  have hpos : 0 < h := norm_pos_iff.2 (sub_ne_zero.2 huv.symm)
  rw [mem_ball_zero_iff] at hu hv
  have hbound : ∀ t ∈ T, |t| ≤ 2 * R / h := by
    intro t ht
    rw [hT, Set.mem_ofPred_eq, mem_closedBall_zero_iff] at ht
    rw [le_div_iff₀ hpos]
    have : ‖t • (v - u)‖ ≤ 2 * R := by
      calc ‖t • (v - u)‖ = ‖(u + t • (v - u)) - u‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖u + t • (v - u)‖ + ‖u‖ := norm_sub_le _ _
        _ ≤ 2 * R := by linarith
    rwa [norm_smul, Real.norm_eq_abs] at this
  have h0 : (0 : ℝ) ∈ T := by
    show u + (0 : ℝ) • (v - u) ∈ closedBall (0 : E d) R
    rw [zero_smul, add_zero, mem_closedBall_zero_iff]
    exact hu.le
  set ε := (R - ‖v‖) / h with hε_def
  have hε : 0 < ε := div_pos (by linarith) hpos
  have hεh : ε * h = R - ‖v‖ := by rw [hε_def]; field_simp
  have h1ε : 1 + ε ∈ T := by
    show u + (1 + ε) • (v - u) ∈ closedBall (0 : E d) R
    rw [mem_closedBall_zero_iff]
    have : u + (1 + ε) • (v - u) = v + ε • (v - u) := by
      rw [add_smul, one_smul]
      abel
    rw [this]
    calc ‖v + ε • (v - u)‖ ≤ ‖v‖ + ‖ε • (v - u)‖ := norm_add_le _ _
      _ = ‖v‖ + ε * h := by rw [norm_smul, Real.norm_of_nonneg hε.le]
      _ = R := by linarith
  set ε' := (R - ‖u‖) / h with hε'_def
  have hε' : 0 < ε' := div_pos (by linarith) hpos
  have hε'h : ε' * h = R - ‖u‖ := by rw [hε'_def]; field_simp
  have hmε' : -ε' ∈ T := by
    show u + (-ε') • (v - u) ∈ closedBall (0 : E d) R
    rw [mem_closedBall_zero_iff]
    calc ‖u + (-ε') • (v - u)‖ ≤ ‖u‖ + ‖(-ε') • (v - u)‖ := norm_add_le _ _
      _ = ‖u‖ + ε' * h := by rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hε']
      _ = R := by linarith
  have hne : T.Nonempty := ⟨0, h0⟩
  have hbddA : BddAbove T := ⟨2 * R / h, fun t ht => (le_abs_self t).trans (hbound t ht)⟩
  have hbddB : BddBelow T :=
    ⟨-(2 * R / h), fun t ht => by have := (neg_abs_le t); linarith [hbound t ht]⟩
  have hHi : chordHi (closedBall (0 : E d) R) u v = sSup T := rfl
  have hLo : chordLo (closedBall (0 : E d) R) u v = sInf T := rfl
  have hhi1 : 1 + ε ≤ sSup T := le_csSup hbddA h1ε
  have hhi2 : sSup T ≤ 2 * R / h :=
    csSup_le hne (fun t ht => (le_abs_self t).trans (hbound t ht))
  have hlo1 : sInf T ≤ -ε' := csInf_le hbddB hmε'
  have hlo2 : -(2 * R / h) ≤ sInf T :=
    le_csInf hne (fun t ht => by have := (neg_abs_le t); linarith [hbound t ht])
  unfold crossRatioDist
  rw [hHi, hLo]
  set a := -sInf T with ha_def
  set b := sSup T - 1 with hb_def
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  have hsum : sSup T - sInf T = a + b + 1 := by rw [ha_def, hb_def]; ring
  rw [hsum]
  have hs4 : (a + b + 1) * h ≤ 4 * R := by
    have : a + b + 1 ≤ 4 * R / h := by
      rw [← hsum]
      have : 4 * R / h = 2 * R / h + 2 * R / h := by ring
      linarith
    exact (le_div_iff₀ hpos).1 this
  have hdist : dist u v = h := by rw [dist_eq_norm, ← norm_neg, neg_sub]
  rw [hdist, div_le_div_iff₀ hR (mul_pos ha hb)]
  have h4ab : 4 * (a * b) ≤ (a + b + 1) * (a + b + 1) := by nlinarith [sq_nonneg (a - b)]
  nlinarith [mul_le_mul_of_nonneg_left h4ab hpos.le,
    mul_le_mul_of_nonneg_right hs4 (by linarith : (0 : ℝ) ≤ a + b + 1)]

/-! ## Conductance of a reversible kernel with overlapping nearby steps -/

private lemma ballMix_flow_ge {P : Kernel (E d) (E d)} [IsMarkovKernel P] {π : Measure (E d)}
    [IsFiniteMeasure π] {c₁ : ℝ} {X Y T : Set (E d)} (hY : MeasurableSet Y)
    (hT : MeasurableSet T) (hTX : T ⊆ X) (h : ∀ u ∈ T, ENNReal.ofReal c₁ ≤ P u Y) :
    c₁ * π.real T ≤ ∫ u in X, (P u Y).toReal ∂π := by
  have hint : Integrable (fun u => (P u Y).toReal) π := by
    refine (integrable_const (1 : ℝ)).mono'
      (P.measurable_coe hY).ennreal_toReal.aestronglyMeasurable (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact measureReal_le_one
  calc c₁ * π.real T ≤ ∫ u in T, (P u Y).toReal ∂π :=
        setIntegral_ge_of_const_le_real hT (measure_ne_top π T)
          (fun u hu => (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 (h u hu))
          hint.integrableOn
    _ ≤ ∫ u in X, (P u Y).toReal ∂π :=
        setIntegral_mono_set hint.integrableOn (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
          (Eventually.of_forall hTX)

/-- **Conductance (Lovász–Simonovits).** If a Markov kernel is reversible for a probability
`π` concentrated on `K`, steps from points of `K` at distance at most `δ₀` overlap
(`P x Aᶜ + P y A ≥ c₃`), and `δ₀`-separated measurable `S₁, S₂ ⊆ K` satisfy
`π(K ∖ (S₁ ∪ S₂)) ≥ κ π(S₁) π(S₂)` with `0 ≤ κ ≤ 1`, then `Φ(A) ≥ (c₃ κ / 32) π(A)`
whenever `π(A) ≤ 1/2`. -/
theorem ballMix_conductance {P : Kernel (E d) (E d)} [IsMarkovKernel P] {π : Measure (E d)}
    [IsProbabilityMeasure π] {K : Set (E d)} (hK : MeasurableSet K) (hπK : π Kᶜ = 0)
    (hrev : ∀ A B : Set (E d), MeasurableSet A → MeasurableSet B →
      ∫⁻ u in A, P u B ∂π = ∫⁻ u in B, P u A ∂π)
    {δ₀ c₃ κ : ℝ} (hc₃ : 0 < c₃) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hover : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ δ₀ → ∀ A : Set (E d), MeasurableSet A →
      ENNReal.ofReal c₃ ≤ P x Aᶜ + P y A)
    (hiso : ∀ S₁ S₂ : Set (E d), MeasurableSet S₁ → MeasurableSet S₂ → S₁ ⊆ K → S₂ ⊆ K →
      (∀ u ∈ S₁, ∀ v ∈ S₂, δ₀ < dist u v) →
      κ * π.real S₁ * π.real S₂ ≤ π.real (K \ (S₁ ∪ S₂)))
    {A : Set (E d)} (hA : MeasurableSet A) (hA2 : π.real A ≤ 1 / 2) :
    c₃ * κ / 32 * π.real A ≤ ergodicFlow P π A := by
  set c₁ := c₃ / 2 with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  set S₁ := {x | x ∈ K ∧ x ∈ A ∧ P x Aᶜ < ENNReal.ofReal c₁} with hS₁
  set S₂ := {x | x ∈ K ∧ x ∈ Aᶜ ∧ P x A < ENNReal.ofReal c₁} with hS₂
  set S₃ := K \ (S₁ ∪ S₂) with hS₃
  have hS₁m : MeasurableSet S₁ :=
    hK.inter (hA.inter (measurableSet_lt (P.measurable_coe hA.compl) measurable_const))
  have hS₂m : MeasurableSet S₂ :=
    hK.inter (hA.compl.inter (measurableSet_lt (P.measurable_coe hA) measurable_const))
  have hS₃m : MeasurableSet S₃ := hK.diff (hS₁m.union hS₂m)
  have hsep : ∀ u ∈ S₁, ∀ v ∈ S₂, δ₀ < dist u v := by
    intro u hu v hv
    by_contra hle
    push Not at hle
    have h := hover u hu.1 v hv.1 hle A hA
    have hlt : P u Aᶜ + P v A < ENNReal.ofReal c₃ := by
      calc P u Aᶜ + P v A < ENNReal.ofReal c₁ + ENNReal.ofReal c₁ :=
            ENNReal.add_lt_add hu.2.2 hv.2.2
        _ = ENNReal.ofReal c₃ := by
            rw [← ENNReal.ofReal_add hc₁0.le hc₁0.le]
            congr 1
            ring
    exact absurd h (not_le.2 hlt)
  have hiso' := hiso S₁ S₂ hS₁m hS₂m (fun x hx => hx.1) (fun x hx => hx.1) hsep
  have hF : ergodicFlow P π A = ∫ u in Aᶜ, (P u A).toReal ∂π := by
    unfold ergodicFlow
    rw [integral_toReal (P.measurable_coe hA.compl).aemeasurable
        (ae_of_all _ fun _ => measure_lt_top _ _),
      integral_toReal (P.measurable_coe hA).aemeasurable
        (ae_of_all _ fun _ => measure_lt_top _ _),
      hrev A Aᶜ hA hA.compl]
  -- the two lower bounds for the flow
  have ha : c₁ * π.real (A ∩ S₃) ≤ ergodicFlow P π A := by
    refine ballMix_flow_ge hA.compl (hA.inter hS₃m) Set.inter_subset_left ?_
    rintro u ⟨huA, huK, hu12⟩
    by_contra hlt
    push Not at hlt
    exact hu12 (Or.inl ⟨huK, huA, hlt⟩)
  have hb : c₁ * π.real (Aᶜ ∩ S₃) ≤ ergodicFlow P π A := by
    rw [hF]
    refine ballMix_flow_ge hA (hA.compl.inter hS₃m) Set.inter_subset_left ?_
    rintro u ⟨huA, huK, hu12⟩
    by_contra hlt
    push Not at hlt
    exact hu12 (Or.inr ⟨huK, huA, hlt⟩)
  have hKc : π.real Kᶜ = 0 := by rw [measureReal_def, hπK, ENNReal.toReal_zero]
  have hc : π.real A ≤ π.real S₁ + π.real (A ∩ S₃) := by
    have hsub : A ⊆ S₁ ∪ (A ∩ S₃) ∪ Kᶜ := by
      intro x hx
      by_cases hxK : x ∈ K
      · by_cases hx1 : x ∈ S₁
        · exact Or.inl (Or.inl hx1)
        · refine Or.inl (Or.inr ⟨hx, hxK, ?_⟩)
          rintro (h1 | h2)
          · exact hx1 h1
          · exact h2.2.1 hx
      · exact Or.inr hxK
    calc π.real A ≤ π.real (S₁ ∪ (A ∩ S₃) ∪ Kᶜ) := measureReal_mono hsub
      _ ≤ π.real (S₁ ∪ (A ∩ S₃)) + π.real Kᶜ := measureReal_union_le _ _
      _ ≤ π.real S₁ + π.real (A ∩ S₃) + π.real Kᶜ := by
          gcongr
          exact measureReal_union_le _ _
      _ = π.real S₁ + π.real (A ∩ S₃) := by rw [hKc, add_zero]
  have hd : π.real Aᶜ ≤ π.real S₂ + π.real (Aᶜ ∩ S₃) := by
    have hsub : Aᶜ ⊆ S₂ ∪ (Aᶜ ∩ S₃) ∪ Kᶜ := by
      intro x hx
      by_cases hxK : x ∈ K
      · by_cases hx2 : x ∈ S₂
        · exact Or.inl (Or.inl hx2)
        · refine Or.inl (Or.inr ⟨hx, hxK, ?_⟩)
          rintro (h1 | h2)
          · exact hx h1.2.1
          · exact hx2 h2
      · exact Or.inr hxK
    calc π.real Aᶜ ≤ π.real (S₂ ∪ (Aᶜ ∩ S₃) ∪ Kᶜ) := measureReal_mono hsub
      _ ≤ π.real (S₂ ∪ (Aᶜ ∩ S₃)) + π.real Kᶜ := measureReal_union_le _ _
      _ ≤ π.real S₂ + π.real (Aᶜ ∩ S₃) + π.real Kᶜ := by
          gcongr
          exact measureReal_union_le _ _
      _ = π.real S₂ + π.real (Aᶜ ∩ S₃) := by rw [hKc, add_zero]
  have he : π.real S₃ ≤ π.real (A ∩ S₃) + π.real (Aᶜ ∩ S₃) := by
    have hsub : S₃ ⊆ (A ∩ S₃) ∪ (Aᶜ ∩ S₃) := by
      intro x hx
      by_cases hxA : x ∈ A
      · exact Or.inl ⟨hxA, hx⟩
      · exact Or.inr ⟨hxA, hx⟩
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hf : π.real A + π.real Aᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hA, probReal_univ]
  have hpA := measureReal_nonneg (μ := π) (s := A)
  have hp1 := measureReal_nonneg (μ := π) (s := S₁)
  have hp2 := measureReal_nonneg (μ := π) (s := S₂)
  have hc₃e : c₃ * κ / 32 = c₁ * κ / 16 := by rw [hc₁]; ring
  rw [hc₃e]
  by_cases h1 : π.real S₁ ≤ π.real A / 2
  · have : c₁ * (π.real A / 2) ≤ c₁ * π.real (A ∩ S₃) :=
      mul_le_mul_of_nonneg_left (by linarith) hc₁0.le
    have : c₁ * κ / 16 * π.real A ≤ c₁ * (π.real A / 2) := by
      have := mul_nonneg hc₁0.le hpA
      nlinarith
    linarith
  by_cases h2 : π.real S₂ ≤ π.real Aᶜ / 2
  · have : c₁ * (π.real Aᶜ / 2) ≤ c₁ * π.real (Aᶜ ∩ S₃) :=
      mul_le_mul_of_nonneg_left (by linarith) hc₁0.le
    have : c₁ * κ / 16 * π.real A ≤ c₁ * (π.real Aᶜ / 2) := by
      have h3 : π.real A ≤ π.real Aᶜ := by linarith
      have := mul_nonneg hc₁0.le hpA
      have := mul_le_mul_of_nonneg_left h3 hc₁0.le
      nlinarith
    linarith
  push Not at h1 h2
  have hS₂q : 1 / 4 ≤ π.real S₂ := by linarith
  have hprod : π.real A / 2 * (1 / 4) ≤ π.real S₁ * π.real S₂ :=
    mul_le_mul h1.le hS₂q (by norm_num) hp1
  have hprod' : κ * (π.real A / 2 * (1 / 4)) ≤ κ * π.real S₁ * π.real S₂ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hprod hκ0
  have h3 : c₁ * (κ * (π.real A / 2 * (1 / 4))) ≤ c₁ * π.real S₃ :=
    mul_le_mul_of_nonneg_left (hprod'.trans hiso') hc₁0.le
  have h4 : c₁ * π.real S₃ ≤ c₁ * π.real (A ∩ S₃) + c₁ * π.real (Aᶜ ∩ S₃) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left he hc₁0.le
  nlinarith

/-! ## `s`-conductance -/

/-- A conductance bound `Φ(A) ≥ Φ₀ π(A)` for all `π(A) ≤ 1/2` bounds the `s`-conductance
from below, provided some measurable set has measure in `(s, 1/2]`. -/
theorem ballMix_sConductance_ge {P : Kernel (E d) (E d)} {π : Measure (E d)} {Φ₀ s : ℝ}
    (hΦ₀ : 0 ≤ Φ₀) (hs : 0 ≤ s)
    (hne : ∃ A : Set (E d), MeasurableSet A ∧ s < π.real A ∧ π.real A ≤ 1 / 2)
    (hcond : ∀ A : Set (E d), MeasurableSet A → π.real A ≤ 1 / 2 →
      Φ₀ * π.real A ≤ ergodicFlow P π A) :
    Φ₀ ≤ sConductance P π s := by
  obtain ⟨A₀, hA₀, h1, h2⟩ := hne
  have : Nonempty {A : Set (E d) // MeasurableSet A ∧ s < (π A).toReal ∧
      (π A).toReal ≤ 1 / 2} := ⟨⟨A₀, hA₀, h1, h2⟩⟩
  unfold sConductance
  refine le_ciInf fun A => ?_
  obtain ⟨A, hA, hsA, hA2⟩ := A
  have hpos : 0 < (π A).toReal - s := by linarith
  rw [le_div_iff₀ hpos]
  have h := hcond A hA hA2
  calc Φ₀ * ((π A).toReal - s) ≤ Φ₀ * (π A).toReal :=
        mul_le_mul_of_nonneg_left (by linarith) hΦ₀
    _ ≤ ergodicFlow P π A := h

private lemma ballMix_ergodicFlow_nonneg (P : Kernel (E d) (E d)) (π : Measure (E d))
    (A : Set (E d)) : 0 ≤ ergodicFlow P π A :=
  integral_nonneg fun _ => ENNReal.toReal_nonneg

/-- For a lazy Markov kernel, `s ≤ 1/4`, and a measurable set of measure exactly `1/2`, the
`s`-conductance is at most `1`. -/
theorem ballMix_sConductance_le_one {P : Kernel (E d) (E d)} [IsMarkovKernel P]
    {π : Measure (E d)} [IsProbabilityMeasure π] (hlazy : ∀ u, (1 / 2 : ℝ≥0∞) ≤ P u {u})
    {s : ℝ} (hs : s ≤ 1 / 4) {A₀ : Set (E d)} (hA₀ : MeasurableSet A₀)
    (hA₀2 : π.real A₀ = 1 / 2) :
    sConductance P π s ≤ 1 := by
  have hbdd : BddBelow (Set.range fun A : {A : Set (E d) // MeasurableSet A ∧
      s < (π A).toReal ∧ (π A).toReal ≤ 1 / 2} =>
        ergodicFlow P π A.1 / ((π A.1).toReal - s)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨⟨A, hA, hsA, hA2⟩, rfl⟩
    exact div_nonneg (ballMix_ergodicFlow_nonneg P π A) (by simp only; linarith)
  have hA₀' : (π A₀).toReal = 1 / 2 := hA₀2
  have hle := ciInf_le hbdd ⟨A₀, hA₀, by rw [hA₀']; linarith, by rw [hA₀']⟩
  refine hle.trans ?_
  simp only
  rw [hA₀', div_le_one (by linarith)]
  have hint : Integrable (fun u => (P u A₀ᶜ).toReal) π := by
    refine (integrable_const (1 : ℝ)).mono'
      (P.measurable_coe hA₀.compl).ennreal_toReal.aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact measureReal_le_one
  have hpt : ∀ u ∈ A₀, (P u A₀ᶜ).toReal ≤ 1 / 2 := by
    intro u hu
    have hdisj : Disjoint A₀ᶜ {u} := Set.disjoint_singleton_right.2 (fun h => h hu)
    have h1 : (P u).real A₀ᶜ + (P u).real {u} ≤ 1 := by
      rw [← measureReal_union hdisj (measurableSet_singleton u)]
      exact measureReal_le_one
    have h2 : 1 / 2 ≤ (P u).real {u} := by
      have := ENNReal.toReal_mono (measure_ne_top _ _) (hlazy u)
      rw [measureReal_def]
      convert this using 1
      norm_num
    have : (P u A₀ᶜ).toReal = (P u).real A₀ᶜ := rfl
    linarith
  calc ergodicFlow P π A₀ = ∫ u in A₀, (P u A₀ᶜ).toReal ∂π := rfl
    _ ≤ ∫ _ in A₀, (1 / 2 : ℝ) ∂π :=
        setIntegral_mono_on hint.integrableOn (integrableOn_const (measure_ne_top _ _)) hA₀ hpt
    _ = 1 / 4 := by
        rw [setIntegral_const, smul_eq_mul, hA₀2]
        norm_num
    _ ≤ 1 / 2 - s := by linarith

/-! ## The near-log-concave weight and its law -/

/-- Under the hypotheses of `BallWalkMixing`, the weight `w` is a `GoodWeight` on `B(0, R)`. -/
theorem ballMix_goodWeight {R ξ c : ℝ} {f w : E d → ℝ} (hf : LogConcave f)
    (hfi : Integrable f) (hwm : Measurable w) (hsupp : {x | 0 < f x} = closedBall (0 : E d) R)
    (hc : 0 < c) (hcw : ∀ x, Real.exp (-ξ) * f x ≤ c * w x ∧ c * w x ≤ Real.exp ξ * f x) :
    GoodWeight w R := by
  have hnn : ∀ x, 0 ≤ w x := by
    intro x
    have h1 : c * 0 ≤ c * w x := by
      rw [mul_zero]
      exact le_trans (mul_nonneg (Real.exp_pos _).le (hf.1 x)) (hcw x).1
    exact le_of_mul_le_mul_left h1 hc
  refine ⟨hwm, hnn, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have hfx : 0 < f x := by
      have : x ∈ {x | 0 < f x} := hsupp ▸ hx
      exact this
    have h1 : c * 0 < c * w x := by
      rw [mul_zero]
      exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hfx) (hcw x).1
    exact lt_of_mul_lt_mul_left h1 hc.le
  · have hfx : f x = 0 := by
      have : x ∉ {x | 0 < f x} := hsupp ▸ hx
      exact le_antisymm (not_lt.1 this) (hf.1 x)
    have h := (hcw x).2
    rw [hfx, mul_zero] at h
    have := hnn x
    exact le_antisymm (by nlinarith) this
  · refine (hfi.const_mul (Real.exp ξ / c)).mono' hwm.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (hnn x), div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith [(hcw x).2]

private lemma ballMix_weightLaw_real {R : ℝ} {w : E d → ℝ} (hw : GoodWeight w R)
    {S : Set (E d)} (hS : MeasurableSet S) :
    (weightLaw w).real S = (∫ x in S, w x) / ∫ x, w x := by
  rw [measureReal_def, weightLaw, Measure.smul_apply, withDensity_apply _ hS, smul_eq_mul,
    ← ofReal_integral_eq_lintegral_ofReal hw.integrable.integrableOn (ae_of_all _ hw.nonneg),
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (integral_nonneg hw.nonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg hS fun x _ => hw.nonneg x), div_eq_inv_mul]

private lemma ballMix_weightLaw_compl {R : ℝ} {w : E d → ℝ} (hw : GoodWeight w R) :
    weightLaw w (closedBall (0 : E d) R)ᶜ = 0 := by
  have h0 : ∫⁻ x in (closedBall (0 : E d) R)ᶜ, ENNReal.ofReal (w x) = 0 :=
    setLIntegral_eq_zero measurableSet_closedBall.compl (fun x hx => by simp [hw.zero x hx])
  rw [weightLaw, Measure.smul_apply, withDensity_apply _ measurableSet_closedBall.compl, h0,
    smul_eq_mul, mul_zero]

/-- The laws `π_w` and `π_f` agree up to the factor `e^{2ξ}` on every measurable set. -/
theorem ballMix_law_compare {R ξ c : ℝ} {f w : E d → ℝ} (hw : GoodWeight w R)
    (hf0 : ∀ x, 0 ≤ f x) (hfi : Integrable f) (hf1 : ∫ x, f x = 1) (hc : 0 < c)
    (hcw : ∀ x, Real.exp (-ξ) * f x ≤ c * w x ∧ c * w x ≤ Real.exp ξ * f x)
    {S : Set (E d)} (hS : MeasurableSet S) :
    (weightLaw w).real S ≤ Real.exp (2 * ξ) * ∫ x in S, f x ∧
      ∫ x in S, f x ≤ Real.exp (2 * ξ) * (weightLaw w).real S := by
  rw [ballMix_weightLaw_real hw hS]
  have hW1 : c * ∫ x in S, w x ≤ Real.exp ξ * ∫ x in S, f x := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact setIntegral_mono (hw.integrable.integrableOn.const_mul c)
      (hfi.integrableOn.const_mul _) (fun x => (hcw x).2)
  have hW2 : Real.exp (-ξ) * ∫ x in S, f x ≤ c * ∫ x in S, w x := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact setIntegral_mono (hfi.integrableOn.const_mul _)
      (hw.integrable.integrableOn.const_mul c) (fun x => (hcw x).1)
  have hZ1 : c * ∫ x, w x ≤ Real.exp ξ := by
    have : c * ∫ x, w x ≤ Real.exp ξ * ∫ x, f x := by
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_mono (hw.integrable.const_mul c) (hfi.const_mul _) (fun x => (hcw x).2)
    rwa [hf1, mul_one] at this
  have hZ2 : Real.exp (-ξ) ≤ c * ∫ x, w x := by
    have : Real.exp (-ξ) * ∫ x, f x ≤ c * ∫ x, w x := by
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_mono (hfi.const_mul _) (hw.integrable.const_mul c) (fun x => (hcw x).1)
    rwa [hf1, mul_one] at this
  have hab : Real.exp ξ * Real.exp (-ξ) = 1 := by rw [← Real.exp_add]; simp
  have h2 : Real.exp (2 * ξ) = Real.exp ξ * Real.exp ξ := by rw [← Real.exp_add]; ring_nf
  have hF0 : 0 ≤ ∫ x in S, f x := setIntegral_nonneg hS fun x _ => hf0 x
  have hW0 : 0 ≤ ∫ x in S, w x := setIntegral_nonneg hS fun x _ => hw.nonneg x
  set Z := ∫ x, w x with hZ
  set W := ∫ x in S, w x with hW
  set F := ∫ x in S, f x with hF
  set a := Real.exp ξ with ha_def
  set b := Real.exp (-ξ) with hb_def
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have hZ0 : 0 < Z := by
    by_contra hneg
    push Not at hneg
    have : c * Z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le hneg
    linarith
  rw [h2]
  constructor
  · rw [div_le_iff₀ hZ0]
    have h1 : 1 ≤ a * (c * Z) := by
      have := mul_le_mul_of_nonneg_left hZ2 ha.le
      linarith
    have h3 : c * W ≤ c * (a * a * F * Z) := by
      have : a * F ≤ a * F * (a * (c * Z)) := by
        have := mul_nonneg ha.le hF0
        nlinarith
      nlinarith
    exact le_of_mul_le_mul_left h3 hc
  · have h1 : F ≤ a * (c * W) := by
      have h4 := mul_le_mul_of_nonneg_left hW2 ha.le
      have h5 : a * (b * F) = F := by rw [← mul_assoc, hab, one_mul]
      linarith
    have h3 : c * W ≤ a * (W / Z) := by
      rw [mul_div_assoc', le_div_iff₀ hZ0]
      nlinarith [mul_le_mul_of_nonneg_left hZ1 hW0]
    nlinarith [mul_le_mul_of_nonneg_left h3 ha.le]

/-! ## Isoperimetry for the walk's stationary law -/

/-- [LV07, Theorem 2.5] for `f`, transferred to `π_w`: `δ₀`-separated measurable subsets
`S₁, S₂` of `B = B(0, R)` satisfy `π_w(B ∖ (S₁ ∪ S₂)) ≥ e^{-6ξ} (δ₀ / R) π_w(S₁) π_w(S₂)`. -/
theorem ballMix_isoperimetry (hLV : LV07Isoperimetry) (hd : 1 ≤ d) {R ξ c δ₀ : ℝ}
    (hR : 0 < R) {f w : E d → ℝ} (hf : LogConcave f) (hfi : Integrable f)
    (hf1 : ∫ x, f x = 1) (hsupp : {x | 0 < f x} = closedBall (0 : E d) R)
    (hw : GoodWeight w R) (hc : 0 < c)
    (hcw : ∀ x, Real.exp (-ξ) * f x ≤ c * w x ∧ c * w x ≤ Real.exp ξ * f x) (hδ₀ : 0 ≤ δ₀)
    {S₁ S₂ : Set (E d)} (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    (hS₁K : S₁ ⊆ closedBall (0 : E d) R) (hS₂K : S₂ ⊆ closedBall (0 : E d) R)
    (hsep : ∀ u ∈ S₁, ∀ v ∈ S₂, δ₀ < dist u v) :
    Real.exp (-(6 * ξ)) * (δ₀ / R) * (weightLaw w).real S₁ * (weightLaw w).real S₂ ≤
      (weightLaw w).real (closedBall (0 : E d) R \ (S₁ ∪ S₂)) := by
  have : Nontrivial (E d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hS₃m : MeasurableSet (closedBall (0 : E d) R \ (S₁ ∪ S₂)) :=
    measurableSet_closedBall.diff (hS₁.union hS₂)
  have hd12 : Disjoint S₁ S₂ := Set.disjoint_left.2 fun u hu hu2 => by
    have := hsep u hu u hu2
    rw [dist_self] at this
    linarith
  have hd13 : Disjoint S₁ (closedBall (0 : E d) R \ (S₁ ∪ S₂)) :=
    Set.disjoint_left.2 fun u hu hu3 => hu3.2 (Or.inl hu)
  have hd23 : Disjoint S₂ (closedBall (0 : E d) R \ (S₁ ∪ S₂)) :=
    Set.disjoint_left.2 fun u hu hu3 => hu3.2 (Or.inr hu)
  have hunion : S₁ ∪ S₂ ∪ (closedBall (0 : E d) R \ (S₁ ∪ S₂)) = {x | 0 < f x} := by
    rw [hsupp]
    ext x
    constructor
    · rintro ((h | h) | h)
      · exact hS₁K h
      · exact hS₂K h
      · exact h.1
    · intro hx
      by_cases h12 : x ∈ S₁ ∪ S₂
      · exact Or.inl h12
      · exact Or.inr ⟨hx, h12⟩
  have hbdd : Bornology.IsBounded {x | 0 < f x} := by
    rw [hsupp]
    exact isBounded_closedBall
  have hiso := hLV d f hf hfi hf1 hbdd S₁ S₂ _ hS₁ hS₂ hS₃m hd12 hd13 hd23 hunion
  rw [hsupp] at hiso
  have hF1 : 0 ≤ ∫ x in S₁, f x := setIntegral_nonneg hS₁ fun x _ => hf.1 x
  have hF2 : 0 ≤ ∫ x in S₂, f x := setIntegral_nonneg hS₂ fun x _ => hf.1 x
  have hF3 : 0 ≤ ∫ x in closedBall (0 : E d) R \ (S₁ ∪ S₂), f x :=
    setIntegral_nonneg hS₃m fun x _ => hf.1 x
  have hzero : ∀ S : Set (E d), S ⊆ closedBall (0 : E d) R →
      S ∩ interior (closedBall (0 : E d) R) = ∅ → ∫ x in S, f x = 0 := by
    intro S hSB hSi
    apply setIntegral_measure_zero
    refine measure_mono_null (fun x hx => ?_) (Measure.addHaar_sphere volume (0 : E d) R)
    rw [interior_closedBall _ hR.ne'] at hSi
    have h2 : x ∉ ball (0 : E d) R := fun h =>
      (Set.eq_empty_iff_forall_notMem.1 hSi) x ⟨hx, h⟩
    exact mem_sphere.2 (le_antisymm (mem_closedBall.1 (hSB hx))
      (not_lt.1 fun h => h2 (mem_ball.2 h)))
  have hiso2 : δ₀ / R * (∫ x in S₁, f x) * (∫ x in S₂, f x) ≤
      ∫ x in closedBall (0 : E d) R \ (S₁ ∪ S₂), f x := by
    by_cases hne₁ : (S₁ ∩ interior (closedBall (0 : E d) R)).Nonempty
    · by_cases hne₂ : (S₂ ∩ interior (closedBall (0 : E d) R)).Nonempty
      · have hD : δ₀ / R ≤ crossRatioSetDist (closedBall (0 : E d) R) S₁ S₂ := by
          unfold crossRatioSetDist
          have := hne₁.to_subtype
          have := hne₂.to_subtype
          refine le_ciInf fun u => le_ciInf fun v => ?_
          have hint : interior (closedBall (0 : E d) R) = ball (0 : E d) R :=
            interior_closedBall _ hR.ne'
          have hu : (u : E d) ∈ S₁ ∧ (u : E d) ∈ ball (0 : E d) R :=
            ⟨u.2.1, (Set.ext_iff.1 hint (u : E d)).1 u.2.2⟩
          have hv : (v : E d) ∈ S₂ ∧ (v : E d) ∈ ball (0 : E d) R :=
            ⟨v.2.1, (Set.ext_iff.1 hint (v : E d)).1 v.2.2⟩
          have huv : (u : E d) ≠ v := fun h => by
            have := hsep u hu.1 v hv.1
            rw [h, dist_self] at this
            linarith
          calc δ₀ / R ≤ dist (u : E d) v / R :=
                div_le_div_of_nonneg_right (hsep u hu.1 v hv.1).le hR.le
            _ ≤ crossRatioDist (closedBall (0 : E d) R) u v :=
                ballMix_crossRatioDist_ge hR hu.2 hv.2 huv
        calc δ₀ / R * (∫ x in S₁, f x) * (∫ x in S₂, f x)
            ≤ crossRatioSetDist (closedBall (0 : E d) R) S₁ S₂ * (∫ x in S₁, f x) *
                (∫ x in S₂, f x) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD hF1) hF2
          _ ≤ _ := hiso
      · rw [hzero S₂ hS₂K (Set.not_nonempty_iff_eq_empty.1 hne₂), mul_zero]
        exact hF3
    · rw [hzero S₁ hS₁K (Set.not_nonempty_iff_eq_empty.1 hne₁), mul_zero, zero_mul]
      exact hF3
  have hc1 := (ballMix_law_compare hw hf.1 hfi hf1 hc hcw hS₁).1
  have hc2 := (ballMix_law_compare hw hf.1 hfi hf1 hc hcw hS₂).1
  have hc3 := (ballMix_law_compare hw hf.1 hfi hf1 hc hcw hS₃m).2
  have h6 : Real.exp (-(6 * ξ)) *
      (Real.exp (2 * ξ) * Real.exp (2 * ξ) * Real.exp (2 * ξ)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
      show -(6 * ξ) + (2 * ξ + 2 * ξ + 2 * ξ) = 0 by ring, Real.exp_zero]
  have hk : 0 ≤ Real.exp (-(6 * ξ)) * (δ₀ / R) := by positivity
  have he : 0 < Real.exp (2 * ξ) := Real.exp_pos _
  have hp2 := measureReal_nonneg (μ := weightLaw w) (s := S₂)
  have hG : 0 ≤ Real.exp (-(6 * ξ)) * Real.exp (2 * ξ) * Real.exp (2 * ξ) := by positivity
  calc Real.exp (-(6 * ξ)) * (δ₀ / R) * (weightLaw w).real S₁ * (weightLaw w).real S₂
      ≤ Real.exp (-(6 * ξ)) * (δ₀ / R) * (Real.exp (2 * ξ) * ∫ x in S₁, f x) *
          (Real.exp (2 * ξ) * ∫ x in S₂, f x) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hc1 hk) hc2 hp2
          (mul_nonneg hk (mul_nonneg he.le hF1))
    _ = Real.exp (-(6 * ξ)) * Real.exp (2 * ξ) * Real.exp (2 * ξ) *
          (δ₀ / R * (∫ x in S₁, f x) * (∫ x in S₂, f x)) := by ring
    _ ≤ Real.exp (-(6 * ξ)) * Real.exp (2 * ξ) * Real.exp (2 * ξ) *
          ∫ x in closedBall (0 : E d) R \ (S₁ ∪ S₂), f x :=
        mul_le_mul_of_nonneg_left hiso2 hG
    _ ≤ Real.exp (-(6 * ξ)) * Real.exp (2 * ξ) * Real.exp (2 * ξ) *
          (Real.exp (2 * ξ) * (weightLaw w).real (closedBall (0 : E d) R \ (S₁ ∪ S₂))) :=
        mul_le_mul_of_nonneg_left hc3 hG
    _ = (Real.exp (-(6 * ξ)) * (Real.exp (2 * ξ) * Real.exp (2 * ξ) * Real.exp (2 * ξ))) *
          (weightLaw w).real (closedBall (0 : E d) R \ (S₁ ∪ S₂)) := by ring
    _ = _ := by rw [h6, one_mul]

/-! ## A set of stationary measure one half -/

/-- Some closed ball about the origin has `π_w`-measure exactly `1/2`. -/
theorem ballMix_exists_half (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) {w : E d → ℝ}
    (hw : GoodWeight w R) :
    ∃ A : Set (E d), MeasurableSet A ∧ (weightLaw w).real A = 1 / 2 := by
  have := weightLaw_isProbability hd hR hw
  have := weightLaw_nullSingleton w hd
  have : Nontrivial (E d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hac : weightLaw w ≪ volume := by
    unfold weightLaw
    exact (withDensity_absolutelyContinuous _ _).smul_left _
  set g : ℝ → ℝ := fun t => (weightLaw w).real (closedBall (0 : E d) t) with hg_def
  have hg : g = fun t =>
      ∫ x, (closedBall (0 : E d) t).indicator (1 : E d → ℝ) x ∂(weightLaw w) := by
    funext t
    exact (integral_indicator_one measurableSet_closedBall).symm
  have hcont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro t₀
    rw [hg]
    refine continuousAt_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
    · exact Eventually.of_forall fun t =>
        (measurable_one.indicator measurableSet_closedBall).aestronglyMeasurable
    · refine Eventually.of_forall fun t => ae_of_all _ fun x => ?_
      by_cases hx : x ∈ closedBall (0 : E d) t
      · rw [Set.indicator_of_mem hx]
        simp
      · rw [Set.indicator_of_notMem hx]
        simp
    · have hnull : weightLaw w (sphere (0 : E d) t₀) = 0 :=
        hac (Measure.addHaar_sphere volume 0 t₀)
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx
      rw [mem_sphere_zero_iff_norm] at hx
      rcases lt_or_gt_of_ne hx with h | h
      · refine Filter.EventuallyEq.continuousAt (y := (1 : ℝ)) ?_
        filter_upwards [lt_mem_nhds h] with t ht
        rw [Set.indicator_of_mem (mem_closedBall_zero_iff.2 ht.le)]
        rfl
      · refine Filter.EventuallyEq.continuousAt (y := (0 : ℝ)) ?_
        filter_upwards [gt_mem_nhds h] with t ht
        rw [Set.indicator_of_notMem (fun hm => (not_le.2 ht) (mem_closedBall_zero_iff.1 hm))]
  have hg0 : g 0 = 0 := by
    simp only [hg_def, closedBall_zero, measureReal_def, measure_singleton, ENNReal.toReal_zero]
  have hgR : g R = 1 := by
    have h1 : weightLaw w (closedBall (0 : E d) R) = 1 :=
      (prob_compl_eq_zero_iff measurableSet_closedBall).1 (ballMix_weightLaw_compl hw)
    simp only [hg_def, measureReal_def, h1, ENNReal.toReal_one]
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc hR.le hcont.continuousOn
    (show (1 / 2 : ℝ) ∈ Set.Icc (g 0) (g R) by
      rw [hg0, hgR]
      constructor <;> norm_num)
  exact ⟨closedBall (0 : E d) t, measurableSet_closedBall, ht⟩

/-! ## Conductance of the ball walk -/

/-- The conductance constant `c₄ = c₃ e^{-6} / 512`, where `c₃ = (3/32) e^{-5/2}`. -/
noncomputable def ballMix_c₄ : ℝ := 3 / 32 * Real.exp (-(5 / 2)) * Real.exp (-6) / 512

private lemma ballMix_c₄_pos : 0 < ballMix_c₄ := by
  unfold ballMix_c₄
  positivity

/-- **Conductance of the ball walk.** Under the hypotheses of `BallWalkMixing`, every
measurable `A` with `π_w(A) ≤ 1/2` has ergodic flow at least `c₄ (ℓ / (R √d)) π_w(A)`. -/
theorem ballMix_walk_conductance (hLV : LV07Isoperimetry) (hd : 1 ≤ d) {R L ξ c ℓ : ℝ}
    {f w : E d → ℝ} (hR : 0 < R) (hL : 0 ≤ L) (hξ1 : ξ ≤ 1)
    (hf : LogConcave f) (hfi : Integrable f) (hf1 : ∫ x, f x = 1) (hwm : Measurable w)
    (hsupp : {x | 0 < f x} = closedBall (0 : E d) R)
    (hlip : ∀ x ∈ closedBall (0 : E d) R, ∀ y ∈ closedBall (0 : E d) R,
      |Real.log (f x) - Real.log (f y)| ≤ L * dist x y)
    (hc : 0 < c) (hcw : ∀ x, Real.exp (-ξ) * f x ≤ c * w x ∧ c * w x ≤ Real.exp ξ * f x)
    (hℓ : 0 < ℓ) (hℓw : ℓ ≤ walkRadius d L R)
    {P : Kernel (E d) (E d)} [IsMarkovKernel P] (hP : ∀ x, P x = stepMeasure w R ℓ x)
    {A : Set (E d)} (hA : MeasurableSet A) (hA2 : (weightLaw w).real A ≤ 1 / 2) :
    ballMix_c₄ * (ℓ / (R * Real.sqrt d)) * (weightLaw w).real A ≤
      ergodicFlow P (weightLaw w) A := by
  have hw := ballMix_goodWeight hf hfi hwm hsupp hc hcw
  have := weightLaw_isProbability hd hR hw
  have hℓL : ℓ ≤ 1 / (2 * (1 + L)) := (le_min_iff.1 hℓw).1
  have hℓR : ℓ ≤ R / (10 * Real.sqrt d) := (le_min_iff.1 hℓw).2
  have hsd := ballMix_one_le_sqrt hd
  have hsd0 : 0 < Real.sqrt d := by linarith
  have hδ₀0 : 0 ≤ ℓ / (16 * Real.sqrt d) := by positivity
  have hδR : ℓ / (16 * Real.sqrt d) / R ≤ 1 := by
    rw [div_le_one hR, div_le_iff₀ (by positivity)]
    have h1 : ℓ * (10 * Real.sqrt d) ≤ R := (le_div_iff₀ (by positivity)).1 hℓR
    nlinarith
  have hκ0 : 0 ≤ Real.exp (-6) * (ℓ / (16 * Real.sqrt d) / R) := by positivity
  have hκ1 : Real.exp (-6) * (ℓ / (16 * Real.sqrt d) / R) ≤ 1 := by
    have h1 : Real.exp (-6) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    calc Real.exp (-6) * (ℓ / (16 * Real.sqrt d) / R) ≤ 1 * 1 :=
          mul_le_mul h1 hδR (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hratio : ∀ x ∈ closedBall (0 : E d) R, ∀ y ∈ closedBall (0 : E d) R, dist x y ≤ ℓ →
      Real.exp (-(5 / 2)) * w x ≤ w y :=
    fun x hx y hy hxy => ballMix_accept_ratio hξ1 hL hsupp hlip hc hcw hℓL hx hy hxy
  have hiso : ∀ S₁ S₂ : Set (E d), MeasurableSet S₁ → MeasurableSet S₂ →
      S₁ ⊆ closedBall (0 : E d) R → S₂ ⊆ closedBall (0 : E d) R →
      (∀ u ∈ S₁, ∀ v ∈ S₂, ℓ / (16 * Real.sqrt d) < dist u v) →
      Real.exp (-6) * (ℓ / (16 * Real.sqrt d) / R) * (weightLaw w).real S₁ *
        (weightLaw w).real S₂ ≤
        (weightLaw w).real (closedBall (0 : E d) R \ (S₁ ∪ S₂)) := by
    intro S₁ S₂ hS₁ hS₂ hS₁K hS₂K hsep
    have h := ballMix_isoperimetry hLV hd hR hf hfi hf1 hsupp hw hc hcw hδ₀0 hS₁ hS₂ hS₁K hS₂K
      hsep
    have he : Real.exp (-6) ≤ Real.exp (-(6 * ξ)) := Real.exp_le_exp.2 (by linarith)
    have hq : 0 ≤ ℓ / (16 * Real.sqrt d) / R * (weightLaw w).real S₁ * (weightLaw w).real S₂ :=
      mul_nonneg (mul_nonneg (by positivity) measureReal_nonneg) measureReal_nonneg
    calc Real.exp (-6) * (ℓ / (16 * Real.sqrt d) / R) * (weightLaw w).real S₁ *
          (weightLaw w).real S₂
        = Real.exp (-6) * (ℓ / (16 * Real.sqrt d) / R * (weightLaw w).real S₁ *
            (weightLaw w).real S₂) := by ring
      _ ≤ Real.exp (-(6 * ξ)) * (ℓ / (16 * Real.sqrt d) / R * (weightLaw w).real S₁ *
            (weightLaw w).real S₂) := mul_le_mul_of_nonneg_right he hq
      _ = Real.exp (-(6 * ξ)) * (ℓ / (16 * Real.sqrt d) / R) * (weightLaw w).real S₁ *
            (weightLaw w).real S₂ := by ring
      _ ≤ _ := h
  have hcond := ballMix_conductance (P := P) (π := weightLaw w) (K := closedBall (0 : E d) R)
    measurableSet_closedBall (ballMix_weightLaw_compl hw)
    (fun A B hA hB => by
      simp only [hP]
      exact stepMeasure_reversible hd hR hℓ hw A B hA hB)
    (c₃ := 3 / 32 * Real.exp (-(5 / 2))) (by positivity) hκ0 hκ1
    (fun x hx y hy hxy A hA => by
      rw [hP, hP]
      exact ballMix_overlap hd hR hℓ hℓR hw (Real.exp_pos _).le
        (Real.exp_le_one_iff.2 (by norm_num)) hratio hx hy hxy hA)
    hiso hA hA2
  have hsdne : Real.sqrt d ≠ 0 := hsd0.ne'
  have hRne : R ≠ 0 := hR.ne'
  have heq : 3 / 32 * Real.exp (-(5 / 2)) * (Real.exp (-6) * (ℓ / (16 * Real.sqrt d) / R)) /
      32 = ballMix_c₄ * (ℓ / (R * Real.sqrt d)) := by
    unfold ballMix_c₄
    field_simp
    ring
  rw [← heq]
  exact hcond

/-! ## Mixing -/

/-- **Mixing of the lazy Metropolis ball walk** (Appendix A.4.2, p.224): the target
`BallWalkMixing` holds, with the constant `C = 2 / c₄²`. -/
theorem ballWalkMixing : BallWalkMixing := by
  unfold BallWalkMixing
  intro hLV hMix
  have hc₄ := ballMix_c₄_pos
  refine ⟨2 / ballMix_c₄ ^ 2, by positivity, ?_⟩
  intro d R L ξ f w hd hR hL _hξ0 hξ1 hf hfi hf1 hwm hsupp hlip hcomp ℓ hℓ hℓw
  obtain ⟨c, hc, hcw⟩ := hcomp
  have hw := ballMix_goodWeight hf hfi hwm hsupp hc hcw
  obtain ⟨P, hPm, hP⟩ := exists_stepKernel hd hℓ hw
  refine ⟨P, hPm, hP, ?_⟩
  intro σ₀ M δ hσ₀ hM hδ hδ1 hwarm m hm S hS
  have := weightLaw_isProbability hd hR hw
  have hsd := ballMix_one_le_sqrt hd
  have hsd0 : 0 < Real.sqrt d := by linarith
  have hM0 : 0 < M := by linarith
  set Φ₀ := ballMix_c₄ * (ℓ / (R * Real.sqrt d)) with hΦ₀
  have hΦ₀0 : 0 ≤ Φ₀ := by positivity
  set s := δ / (4 * M) with hs
  have hs0 : 0 < s := by positivity
  have hs14 : s ≤ 1 / 4 := by
    rw [hs, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨A₀, hA₀, hA₀2⟩ := ballMix_exists_half hd hR hw
  have hlazy : ∀ u, (1 / 2 : ℝ≥0∞) ≤ P u {u} := fun u => by
    rw [hP]
    exact stepMeasure_lazy w u
  have hcond : ∀ A : Set (E d), MeasurableSet A → (weightLaw w).real A ≤ 1 / 2 →
      Φ₀ * (weightLaw w).real A ≤ ergodicFlow P (weightLaw w) A :=
    fun A hA hA2 => ballMix_walk_conductance hLV hd hR hL hξ1 hf hfi hf1 hwm hsupp hlip
      hc hcw hℓ hℓw hP hA hA2
  have hΦs : Φ₀ ≤ sConductance P (weightLaw w) s :=
    ballMix_sConductance_ge hΦ₀0 hs0.le
      ⟨A₀, hA₀, by rw [hA₀2]; linarith, by rw [hA₀2]⟩ hcond
  have hΦs1 : sConductance P (weightLaw w) s ≤ 1 :=
    ballMix_sConductance_le_one hlazy hs14 hA₀ hA₀2
  have hrev : ∀ A B : Set (E d), MeasurableSet A → MeasurableSet B →
      ∫⁻ u in A, P u B ∂(weightLaw w) = ∫⁻ u in B, P u A ∂(weightLaw w) :=
    fun A B hA hB => by
      simp only [hP]
      exact stepMeasure_reversible hd hR hℓ hw A B hA hB
  have hmix := hMix d P (weightLaw w) σ₀ hPm inferInstance hσ₀ (weightLaw_nullSingleton w hd)
    (stepKernel_stationary hd hR hℓ hw P hP) hrev hlazy s hs0 hs14 S hS m
  -- the starting error
  have hH : startError σ₀ (weightLaw w) s ≤ M * s := by
    unfold startError
    have : Nonempty {A : Set (E d) // MeasurableSet A ∧ (weightLaw w A).toReal ≤ s} :=
      ⟨⟨∅, MeasurableSet.empty, by rw [measure_empty, ENNReal.toReal_zero]; exact hs0.le⟩⟩
    refine ciSup_le fun A => ?_
    obtain ⟨A, hA, hAs⟩ := A
    have h1 := hwarm A hA
    have h2 : (σ₀ A).toReal ≤ M * (weightLaw w A).toReal := by
      have := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) h1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0.le] at this
    have h3 : 0 ≤ (σ₀ A).toReal := ENNReal.toReal_nonneg
    have h4 : 0 ≤ (weightLaw w A).toReal := ENNReal.toReal_nonneg
    show |(σ₀ A).toReal - (weightLaw w A).toReal| ≤ M * s
    rw [abs_le]
    constructor <;> nlinarith
  have hHs : startError σ₀ (weightLaw w) s / s ≤ M := (div_le_iff₀ hs0).2 hH
  -- the contraction factor
  set Φs := sConductance P (weightLaw w) s with hΦs_def
  have hΦs0 : 0 ≤ Φs := hΦ₀0.trans hΦs
  have hbase0 : 0 ≤ 1 - Φs ^ 2 / 2 := by nlinarith
  have hbase1 : 1 - Φs ^ 2 / 2 ≤ Real.exp (-(Φ₀ ^ 2 / 2)) := by
    have : Φ₀ ^ 2 ≤ Φs ^ 2 := pow_le_pow_left₀ hΦ₀0 hΦs 2
    linarith [Real.add_one_le_exp (-(Φ₀ ^ 2 / 2))]
  have hpow : (1 - Φs ^ 2 / 2) ^ m ≤ Real.exp (-(m * (Φ₀ ^ 2 / 2))) := by
    calc (1 - Φs ^ 2 / 2) ^ m ≤ Real.exp (-(Φ₀ ^ 2 / 2)) ^ m :=
          pow_le_pow_left₀ hbase0 hbase1 m
      _ = Real.exp (m * (-(Φ₀ ^ 2 / 2))) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp (-(m * (Φ₀ ^ 2 / 2))) := by
          congr 1
          ring
  -- the number of steps
  have hL₀0 : 0 ≤ Real.log (2 * M / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hΦsq : Φ₀ ^ 2 = ballMix_c₄ ^ 2 * ℓ ^ 2 / (R ^ 2 * d) := by
    rw [hΦ₀, mul_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    ring
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hdne : (d : ℝ) ≠ 0 := hdpos.ne'
  have hc₄ne : ballMix_c₄ ≠ 0 := hc₄.ne'
  have hℓne : ℓ ≠ 0 := hℓ.ne'
  have hRne : R ≠ 0 := hR.ne'
  have hMne : M ≠ 0 := hM0.ne'
  have hkey : 2 / ballMix_c₄ ^ 2 * (R ^ 2 * d / ℓ ^ 2) * (Φ₀ ^ 2 / 2) = 1 := by
    rw [hΦsq]
    field_simp
  have hmL : Real.log (2 * M / δ) ≤ m * (Φ₀ ^ 2 / 2) := by
    calc Real.log (2 * M / δ)
        = (2 / ballMix_c₄ ^ 2 * (R ^ 2 * d / ℓ ^ 2) * (Φ₀ ^ 2 / 2)) * Real.log (2 * M / δ) := by
          rw [hkey, one_mul]
      _ = 2 / ballMix_c₄ ^ 2 * (R ^ 2 * d / ℓ ^ 2) * Real.log (2 * M / δ) * (Φ₀ ^ 2 / 2) := by
          ring
      _ ≤ m * (Φ₀ ^ 2 / 2) := mul_le_mul_of_nonneg_right hm (by positivity)
  have hexp : Real.exp (-(m * (Φ₀ ^ 2 / 2))) ≤ δ / (2 * M) := by
    calc Real.exp (-(m * (Φ₀ ^ 2 / 2))) ≤ Real.exp (-Real.log (2 * M / δ)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = δ / (2 * M) := by
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hfin1 : M * s = δ / 4 := by
    rw [hs]
    field_simp
  have hfin2 : M * (δ / (2 * M)) = δ / 2 := by
    field_simp
  calc |(stepLaw P σ₀ m S).toReal - (weightLaw w S).toReal|
      ≤ startError σ₀ (weightLaw w) s +
          startError σ₀ (weightLaw w) s / s * (1 - Φs ^ 2 / 2) ^ m := hmix
    _ ≤ M * s + M * (1 - Φs ^ 2 / 2) ^ m :=
        add_le_add hH (mul_le_mul_of_nonneg_right hHs (pow_nonneg hbase0 m))
    _ ≤ M * s + M * (δ / (2 * M)) := by
        gcongr
        exact hpow.trans hexp
    _ ≤ δ := by
        rw [hfin1, hfin2]
        linarith

end PurePrivacy1694.BallWalk
