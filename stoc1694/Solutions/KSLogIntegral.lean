import Solutions.KSLemma8_14
import Solutions.CitedAlgorithms
import Solutions.KSMainStatement

set_option autoImplicit false

/-!
# Lemma A.28 ("A bounded finite log-integral oracle"), law-level content

This file proves the mathematical content of Lemma A.28 of submission 1694 (printed p.236),
which turns a volume algorithm for convex bodies into an estimator of `log J⁺_{G,T}(y)`.
Bit costs are not treated here.

## Main statements

* Lift identity (A.37)–(A.38). For a convex `g` on `B` with `0 ≤ g ≤ W` and `2W ≤ j`, the body
  `lift B g j = {(z, v) : z ∈ B, ‖v‖ + g(z)/j ≤ 1}` is convex (`lift_convex`), satisfies
  `B × B^j(1/2) ⊆ lift ⊆ B × B^j(1)` (`lift_sandwich`), and by Fubini
  `vol(lift) = vol(B^j) ∫_B (1 - g/j)^j` (`lift_volume`, `lift_volume_ratio`). If moreover
  `16 W² ≤ ζ j`, then `e^{-ζ/16} ∫_B e^{-g} ≤ ∫_B (1 - g/j)^j ≤ ∫_B e^{-g}`
  (`lift_volume_identity`). For the integrand of Lemma 8.14 this is (A.38)
  (`lift_volume_identity_J`).
* Weak membership. The paper's test (reject if `‖z - z̄‖² > r²/4`, else accept iff the
  computed `‖v‖ + g(z)/j` is at most `1 + δ/2`) is a valid weak-membership oracle in the sense
  of `Cited.WMEMValid` for the lift written in the coordinates of `ℝ^{m+j}` (`memTest_valid`).
  That body has the same volume as the lift in `ℝ^m × ℝ^j` (`volume_liftFin`).
* Median amplification. The median of `2k + 1` independent runs, each within `ζ` of the target
  with probability at least `7/8`, is within `ζ` with probability at least `1 - ϑ` as soon as
  `1 ≤ ϑ 2^k`; the paper's `k = ⌈log₂(1/ϑ)⌉` qualifies (`median_amplification`,
  `median_amplification_uniform`, `one_le_mul_two_pow_logReps`).
* Clamping to an interval containing the target never increases the error (`abs_clamp_sub_le`).
* Hypotheses of [LV06] for the lift in `ℝ^{m+j}`: convexity (`liftFin_convex`), compactness
  (`liftFin_isCompact`), inner ball of radius `min (r/2) (1/2)` and outer ball of radius
  `r/2 + 1` about `(z̄, 0)` (`liftFin_ball_sandwich`); after translating `(z̄, 0)` to the origin
  and scaling by `s = min (r/2) (1/2)`, the unit ball is inside and the body lies in the ball of
  radius `(r/2 + 1)/s` (`normBody_liftFin_balls`, `normBody_convex`, `normBody_isCompact`),
  weak membership transfers (`wmem_normBody`) and the volume scales by `s^{-(m+j)}`
  (`volume_normBody`).
* Clamping interval. `e^{C - W} vol(B) ≤ J(y) ≤ e^{C} vol(B)` (`J_bounds`); the cube comparison
  for `vol(B)` is not formalized.
* Assembly. A per-run volume estimate with relative error `ζ/32`, failing with probability at
  most `1/8` (the paper has `1/32` from [LV06] and `1/32` from the runtime cutoff), followed by a
  log evaluation with error `ζ/8`, clamping and the median of `2⌈log₂(1/ϑ)⌉ + 1` runs, is within
  `ζ` of `log J⁺(y)` with probability at least `1 - ϑ` (`logIntegral_median`,
  `logIntegral_median_uniform`, `logIntegral_median_J`).

The volume algorithm [LV06] itself enters only through the hypothesis on the per-run estimate.
-/

open MeasureTheory Metric Set
open scoped ENNReal

namespace PurePrivacy1694.KSLogInt

open PurePrivacy1694.Cited (E)

/-! ## Pointwise bounds on `(1 - g/j)^j` -/

/-- `exp (-(t + t²)) ≤ 1 - t ≤ exp (-t)` for `0 ≤ t ≤ 1/2`. -/
private lemma one_sub_bounds {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    Real.exp (-(t + t ^ 2)) ≤ 1 - t ∧ 1 - t ≤ Real.exp (-t) := by
  constructor
  · have hq := Real.quadratic_le_exp_of_nonneg (x := t + t ^ 2) (by positivity)
    have hpos : 0 ≤ 1 - t := by linarith
    have hpoly : 0 ≤ t ^ 2 * (1 - t - t ^ 2 - t ^ 3) :=
      mul_nonneg (sq_nonneg t) (by nlinarith)
    have key : 1 ≤ (1 - t) * Real.exp (t + t ^ 2) := by
      have h2 := mul_le_mul_of_nonneg_left hq hpos
      nlinarith
    have he : Real.exp (-(t + t ^ 2)) * Real.exp (t + t ^ 2) = 1 := by
      rw [← Real.exp_add]; simp
    have hne := Real.exp_pos (-(t + t ^ 2))
    calc Real.exp (-(t + t ^ 2)) = Real.exp (-(t + t ^ 2)) * 1 := (mul_one _).symm
      _ ≤ Real.exp (-(t + t ^ 2)) * ((1 - t) * Real.exp (t + t ^ 2)) :=
          mul_le_mul_of_nonneg_left key hne.le
      _ = 1 - t := by rw [mul_comm (1 - t), ← mul_assoc, he, one_mul]
  · have := Real.add_one_le_exp (-t)
    linarith

/-- For `0 ≤ g ≤ W`, `2W ≤ j` and `16 W² ≤ ζ j`, `e^{-ζ/16} e^{-g} ≤ (1 - g/j)^j ≤ e^{-g}`. -/
theorem pow_bounds {j : ℕ} {g W ζ : ℝ} (hj : 0 < j) (hg0 : 0 ≤ g) (hgW : g ≤ W)
    (h2W : 2 * W ≤ j) (h16 : 16 * W ^ 2 ≤ ζ * j) :
    Real.exp (-ζ / 16) * Real.exp (-g) ≤ (1 - g / j) ^ j ∧ (1 - g / j) ^ j ≤ Real.exp (-g) := by
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  set t := g / j with ht
  have ht0 : 0 ≤ t := div_nonneg hg0 hjpos.le
  have ht1 : t ≤ 1 / 2 := by
    rw [ht, div_le_iff₀ hjpos]; linarith
  obtain ⟨hlo, hhi⟩ := one_sub_bounds ht0 ht1
  have hjt : (j : ℝ) * t = g := by rw [ht]; field_simp
  constructor
  · have h1 : Real.exp (-(t + t ^ 2)) ^ j ≤ (1 - t) ^ j :=
      pow_le_pow_left₀ (Real.exp_pos _).le hlo j
    rw [← Real.exp_nat_mul] at h1
    refine le_trans ?_ h1
    rw [← Real.exp_add, Real.exp_le_exp]
    have hg2 : g ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ hg0 hgW 2
    have hjt2 : (j : ℝ) * (t + t ^ 2) = g + g ^ 2 / j := by rw [ht]; field_simp
    rw [mul_neg, hjt2]
    have : g ^ 2 / j ≤ ζ / 16 := by
      rw [div_le_iff₀ hjpos]; nlinarith
    linarith
  · have h1 : (1 - t) ^ j ≤ Real.exp (-t) ^ j := pow_le_pow_left₀ (by linarith) hhi j
    rw [← Real.exp_nat_mul] at h1
    refine h1.trans (le_of_eq ?_)
    congr 1
    rw [mul_neg, hjt]

/-! ## The lift of (A.37) in a product space -/

section Lift

variable {X V : Type*} [NormedAddCommGroup V]

/-- The lift `{(z, v) : z ∈ B, ‖v‖ + g(z)/j ≤ 1}` of (A.37). -/
def lift (B : Set X) (g : X → ℝ) (j : ℝ) : Set (X × V) :=
  {p | p.1 ∈ B ∧ ‖p.2‖ + g p.1 / j ≤ 1}

/-- The lift of a convex function on a convex set is convex. -/
theorem lift_convex [AddCommGroup X] [Module ℝ X] [NormedSpace ℝ V] {B : Set X} {g : X → ℝ}
    {j : ℝ} (hB : Convex ℝ B) (hg : ConvexOn ℝ B g) (hj : 0 ≤ j) :
    Convex ℝ (lift (V := V) B g j) := by
  have hB' : Convex ℝ (Prod.fst ⁻¹' B : Set (X × V)) := hB.linear_preimage (LinearMap.fst ℝ X V)
  have h1 : ConvexOn ℝ (Prod.fst ⁻¹' B : Set (X × V)) (fun p : X × V => ‖p.2‖) :=
    ((convexOn_norm convex_univ).comp_linearMap (LinearMap.snd ℝ X V)).subset
      (subset_univ _) hB'
  have h2 : ConvexOn ℝ (Prod.fst ⁻¹' B : Set (X × V)) (fun p : X × V => j⁻¹ • g p.1) :=
    (hg.comp_linearMap (LinearMap.fst ℝ X V)).smul (inv_nonneg.mpr hj)
  convert (h1.add h2).convex_le 1 using 1
  ext p
  simp only [lift, mem_ofPred_eq, mem_preimage, Pi.add_apply, smul_eq_mul]
  rw [div_eq_inv_mul]

/-- `B × B^j(1/2) ⊆ lift ⊆ B × B^j(1)` when `0 ≤ g ≤ W` on `B` and `2W ≤ j`. -/
theorem lift_sandwich [NormedSpace ℝ V] {B : Set X} {g : X → ℝ} {j W : ℝ} (hj : 0 < j)
    (hg : ∀ z ∈ B, 0 ≤ g z ∧ g z ≤ W) (hW : 2 * W ≤ j) :
    B ×ˢ closedBall (0 : V) (1 / 2) ⊆ lift B g j ∧ lift B g j ⊆ B ×ˢ closedBall (0 : V) 1 := by
  constructor
  · rintro ⟨z, v⟩ ⟨hz, hv⟩
    rw [mem_closedBall, dist_zero_right] at hv
    refine ⟨hz, ?_⟩
    have : g z / j ≤ 1 / 2 := by
      rw [div_le_iff₀ hj]; linarith [(hg z hz).2]
    simp only
    linarith
  · rintro ⟨z, v⟩ ⟨hz, hv⟩
    refine ⟨hz, ?_⟩
    rw [mem_closedBall, dist_zero_right]
    have : 0 ≤ g z / j := div_nonneg (hg z hz).1 hj.le
    simp only at hv
    linarith

/-- The slice of the lift over `z ∈ B` is the ball of radius `1 - g(z)/j`. -/
private lemma lift_slice {B : Set X} {g : X → ℝ} {j : ℝ} {z : X} (hz : z ∈ B) :
    Prod.mk z ⁻¹' lift (V := V) B g j = closedBall (0 : V) (1 - g z / j) := by
  ext v
  simp only [lift, mem_preimage, mem_ofPred_eq, mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨-, h⟩; linarith
  · intro h; exact ⟨hz, by linarith⟩

variable [MeasurableSpace X] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ V]

/-- **Fubini for the lift.** `vol(lift) = vol(B^j) ∫_B (1 - g/j)^j`, `j = dim V`. -/
theorem lift_volume (μ : Measure X) (ν : Measure V) [ν.IsAddHaarMeasure] {B : Set X}
    {g : X → ℝ} {j : ℝ} (hB : MeasurableSet B) (hL : MeasurableSet (lift (V := V) B g j))
    (hgj : ∀ z ∈ B, g z / j ≤ 1) :
    (μ.prod ν) (lift B g j) =
      ν (closedBall 0 1) * ∫⁻ z in B, ENNReal.ofReal ((1 - g z / j) ^ Module.finrank ℝ V) ∂μ := by
  rw [Measure.prod_apply hL]
  have hslice : ∀ z, ν (Prod.mk z ⁻¹' lift (V := V) B g j) =
      B.indicator (fun z => ν (closedBall 0 1) *
        ENNReal.ofReal ((1 - g z / j) ^ Module.finrank ℝ V)) z := by
    intro z
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz, lift_slice hz,
        Measure.addHaar_closedBall' ν 0 (by linarith [hgj z hz]), mul_comm]
    · rw [indicator_of_notMem hz]
      have : Prod.mk z ⁻¹' lift (V := V) B g j = ∅ := by
        ext v; simp [lift, hz]
      rw [this, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator hB, lintegral_const_mul' _ _ measure_closedBall_lt_top.ne]

/-- Real form of `lift_volume`: `vol(lift) / vol(B^j) = ∫_B (1 - g/j)^j`. -/
theorem lift_volume_ratio (μ : Measure X) (ν : Measure V) [ν.IsAddHaarMeasure] {B : Set X}
    {g : X → ℝ} {j : ℝ} (hB : MeasurableSet B) (hL : MeasurableSet (lift (V := V) B g j))
    (hgj : ∀ z ∈ B, g z / j ≤ 1)
    (hm : AEStronglyMeasurable (fun z => (1 - g z / j) ^ Module.finrank ℝ V) (μ.restrict B)) :
    ((μ.prod ν) (lift B g j)).toReal / (ν (closedBall 0 1)).toReal =
      ∫ z in B, (1 - g z / j) ^ Module.finrank ℝ V ∂μ := by
  rw [lift_volume μ ν hB hL hgj, ENNReal.toReal_mul]
  have hpos : 0 < (ν (closedBall (0 : V) 1)).toReal :=
    ENNReal.toReal_pos (measure_closedBall_pos ν 0 one_pos).ne' measure_closedBall_lt_top.ne
  rw [mul_div_cancel_left₀ _ hpos.ne']
  rw [integral_eq_lintegral_of_nonneg_ae _ hm]
  exact (ae_restrict_mem hB).mono fun z hz => pow_nonneg (by linarith [hgj z hz]) _

end Lift

/-! ## Median amplification -/

section Median

/-- `a` is a median of the `2k + 1` reals `x`: at least `k + 1` of them are `≤ a` and at least
`k + 1` are `≥ a`. -/
def IsMedian {k : ℕ} (x : Fin (2 * k + 1) → ℝ) (a : ℝ) : Prop :=
  k + 1 ≤ (Finset.univ.filter fun i => x i ≤ a).card ∧
    k + 1 ≤ (Finset.univ.filter fun i => a ≤ x i).card

/-- The values `x i` with at least `k + 1` values `≤ x i`. -/
private noncomputable def medianCands {k : ℕ} (x : Fin (2 * k + 1) → ℝ) : Finset ℝ :=
  (Finset.univ.filter fun i => k + 1 ≤ (Finset.univ.filter fun l => x l ≤ x i).card).image x

private lemma medianCands_nonempty {k : ℕ} (x : Fin (2 * k + 1) → ℝ) :
    (medianCands x).Nonempty := by
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  refine ⟨x i0, Finset.mem_image.mpr ⟨i0, ?_, rfl⟩⟩
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  have : (Finset.univ.filter fun l => x l ≤ x i0) = Finset.univ :=
    Finset.filter_true_of_mem (fun l _ => hi0 l (Finset.mem_univ l))
  rw [this, Finset.card_univ, Fintype.card_fin]
  omega

/-- The median of `2k + 1` reals: the least `x i` such that at least `k + 1` values are `≤ x i`. -/
noncomputable def median {k : ℕ} (x : Fin (2 * k + 1) → ℝ) : ℝ :=
  (medianCands x).min' (medianCands_nonempty x)

/-- `median x` is a median of `x`. -/
theorem median_isMedian {k : ℕ} (x : Fin (2 * k + 1) → ℝ) : IsMedian x (median x) := by
  have hmem := Finset.min'_mem (medianCands x) (medianCands_nonempty x)
  obtain ⟨i0, hi0, hxi0⟩ := Finset.mem_image.mp hmem
  rw [Finset.mem_filter] at hi0
  refine ⟨?_, ?_⟩
  · have : median x = x i0 := hxi0.symm
    rw [this]; exact hi0.2
  · by_contra hlt
    push Not at hlt
    set a := median x with ha
    have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => a ≤ x i)
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    set S := Finset.univ.filter fun i => ¬ a ≤ x i with hS
    have hScard : k + 1 ≤ S.card := by omega
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i1, hi1S, hi1⟩ := Finset.exists_max_image S x hSne
    have hi1lt : x i1 < a := by
      rw [hS, Finset.mem_filter] at hi1S; push Not at hi1S; exact hi1S.2
    have hsub : S ⊆ Finset.univ.filter fun l => x l ≤ x i1 := by
      intro l hl
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hi1 l hl⟩
    have hcand : x i1 ∈ medianCands x := by
      refine Finset.mem_image.mpr ⟨i1, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hScard.trans (Finset.card_le_card hsub)⟩
    have : a ≤ x i1 := Finset.min'_le (medianCands x) (x i1) hcand
    linarith

/-- A median is within `ζ` of `t` when at most `k` of the `2k + 1` values are `ζ`-far from `t`. -/
theorem IsMedian.abs_sub_le {k : ℕ} {x : Fin (2 * k + 1) → ℝ} {a t ζ : ℝ} (ha : IsMedian x a)
    (hbad : (Finset.univ.filter fun i => ζ < |x i - t|).card ≤ k) : |a - t| ≤ ζ := by
  by_contra hcon
  push Not at hcon
  rcases lt_abs.mp hcon with h | h
  · have hsub : (Finset.univ.filter fun i => a ≤ x i) ⊆
        Finset.univ.filter fun i => ζ < |x i - t| := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, lt_of_lt_of_le (by linarith [hi.2]) (le_abs_self _)⟩
    have := ha.2.trans (Finset.card_le_card hsub)
    omega
  · have hsub : (Finset.univ.filter fun i => x i ≤ a) ⊆
        Finset.univ.filter fun i => ζ < |x i - t| := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, lt_of_lt_of_le (by linarith [hi.2]) (neg_le_abs _)⟩
    have := ha.1.trans (Finset.card_le_card hsub)
    omega

/-- Union bound over the `(k+1)`-subsets of failing runs, for any outer measure on the runs. -/
private lemma median_bad_le {k : ℕ} {Ω F : Type*} [FunLike F (Set (Fin (2 * k + 1) → Ω)) ℝ≥0∞]
    [OuterMeasureClass F (Fin (2 * k + 1) → Ω)] (Q : F) (f : Ω → ℝ) (t ζ : ℝ) (p : ℝ≥0∞)
    (hQ : ∀ S : Finset (Fin (2 * k + 1)), S.card = k + 1 →
      Q {ω | ∀ i ∈ S, ζ < |f (ω i) - t|} ≤ p ^ (k + 1)) :
    Q {ω | ζ < |median (fun i => f (ω i)) - t|} ≤
      ((2 * k + 1).choose (k + 1) : ℝ≥0∞) * p ^ (k + 1) := by
  classical
  have hsub : {ω : Fin (2 * k + 1) → Ω | ζ < |median (fun i => f (ω i)) - t|} ⊆
      ⋃ S ∈ Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin (2 * k + 1))),
        {ω | ∀ i ∈ S, ζ < |f (ω i) - t|} := by
    intro ω hω
    simp only [mem_ofPred_eq] at hω
    have hcard : k + 1 ≤ (Finset.univ.filter fun i => ζ < |f (ω i) - t|).card := by
      by_contra h
      push Not at h
      have := (median_isMedian (fun i => f (ω i))).abs_sub_le (t := t) (ζ := ζ) (by omega)
      linarith
    obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq hcard
    simp only [mem_iUnion, mem_ofPred_eq]
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSc⟩, fun i hi => ?_⟩
    have := hS hi
    rw [Finset.mem_filter] at this
    exact this.2
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc ∑ S ∈ Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin (2 * k + 1))),
        Q {ω | ∀ i ∈ S, ζ < |f (ω i) - t|}
      ≤ ∑ S ∈ Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin (2 * k + 1))),
          p ^ (k + 1) := Finset.sum_le_sum fun S hS => hQ S (Finset.mem_powersetCard.mp hS).2
    _ = ((2 * k + 1).choose (k + 1) : ℝ≥0∞) * p ^ (k + 1) := by
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]

/-- `C(2k+1, k+1) 8^{-(k+1)} ≤ ϑ` when `1 ≤ ϑ 2^k`. -/
private lemma choose_eighth_le {k : ℕ} {ϑ : ℝ} (hk : 1 ≤ ϑ * 2 ^ k) :
    ((2 * k + 1).choose (k + 1) : ℝ) * (1 / 8) ^ (k + 1) ≤ ϑ / 4 := by
  have hc : ((2 * k + 1).choose (k + 1) : ℝ) ≤ 2 ^ (2 * k + 1) := by
    exact_mod_cast Nat.choose_le_two_pow _ _
  have h8 : ((1 : ℝ) / 8) ^ (k + 1) = 1 / (2 ^ (2 * k + 1) * 2 ^ (k + 2)) := by
    rw [div_pow, one_pow, ← pow_add]
    congr 1
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul]
    congr 1; ring
  rw [h8]
  have h2 : (0 : ℝ) < 2 ^ (2 * k + 1) := by positivity
  have h3 : (0 : ℝ) < 2 ^ (k + 2) := by positivity
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  have : (2 : ℝ) ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; ring
  rw [this]
  nlinarith

/-- From a failure bound to a success probability, for an outer measure of total mass one. -/
private lemma one_sub_le_of_bad {α F : Type*} [FunLike F (Set α) ℝ≥0∞] [OuterMeasureClass F α]
    (Q : F) (hQ : Q univ = 1) {good bad : Set α} (hcover : good ∪ bad = univ) {ϑ : ℝ}
    (hϑ : 0 ≤ ϑ) (hbad : Q bad ≤ ENNReal.ofReal ϑ) : 1 - ϑ ≤ (Q good).toReal := by
  have h1 : (1 : ℝ≥0∞) ≤ Q good + ENNReal.ofReal ϑ := by
    rw [← hQ, ← hcover]
    exact (measure_union_le _ _).trans (add_le_add le_rfl hbad)
  have hle : Q good ≤ 1 := hQ ▸ measure_mono (subset_univ _)
  have hfin : Q good ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩) h1
  rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hϑ,
    ENNReal.toReal_one] at h2
  linarith

/-- The core of the median trick for an outer measure of mass one on `2k + 1` runs. -/
private lemma median_core {k : ℕ} {Ω F : Type*} [FunLike F (Set (Fin (2 * k + 1) → Ω)) ℝ≥0∞]
    [OuterMeasureClass F (Fin (2 * k + 1) → Ω)] (Q : F) (hQ1 : Q univ = 1) (f : Ω → ℝ)
    {t ζ ϑ : ℝ} (hk : 1 ≤ ϑ * 2 ^ k)
    (hQ : ∀ S : Finset (Fin (2 * k + 1)), S.card = k + 1 →
      Q {ω | ∀ i ∈ S, ζ < |f (ω i) - t|} ≤ ENNReal.ofReal (1 / 8) ^ (k + 1)) :
    1 - ϑ ≤ (Q {ω | |median (fun i => f (ω i)) - t| ≤ ζ}).toReal := by
  have hϑ : 0 ≤ ϑ := by
    by_contra h; push Not at h
    have : ϑ * 2 ^ k < 0 := mul_neg_of_neg_of_pos h (by positivity)
    linarith
  refine one_sub_le_of_bad Q hQ1 (bad := {ω | ζ < |median (fun i => f (ω i)) - t|}) ?_ hϑ ?_
  · ext ω; simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_or_gt _ _
  · refine (median_bad_le Q f t ζ _ hQ).trans ?_
    rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((choose_eighth_le hk).trans (by linarith))

/-- **Median amplification, general probability space.** If one run is `ζ`-far from `t` with
probability at most `1/8`, the median of `2k + 1` independent runs is within `ζ` of `t` with
probability at least `1 - ϑ` whenever `1 ≤ ϑ 2^k`. -/
theorem median_amplification {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (f : Ω → ℝ) {t ζ ϑ : ℝ} (k : ℕ) (hk : 1 ≤ ϑ * 2 ^ k)
    (hfail : P {ω | ζ < |f ω - t|} ≤ ENNReal.ofReal (1 / 8)) :
    1 - ϑ ≤ (Measure.pi fun _ : Fin (2 * k + 1) => P).real
      {ω | |median (fun i => f (ω i)) - t| ≤ ζ} := by
  classical
  refine median_core (Measure.pi fun _ : Fin (2 * k + 1) => P) (by simp) f hk ?_
  intro S hS
  have hset : {ω : Fin (2 * k + 1) → Ω | ∀ i ∈ S, ζ < |f (ω i) - t|} =
      Set.univ.pi fun i => if i ∈ S then {ω | ζ < |f ω - t|} else univ := by
    ext ω
    simp only [mem_ofPred_eq, mem_pi, mem_univ, true_implies]
    refine ⟨fun h i => ?_, fun h i hi => ?_⟩
    · split_ifs with hi
      · exact h i hi
      · exact mem_univ _
    · have := h i; rw [if_pos hi] at this; exact this
  rw [hset, Measure.pi_pi]
  have : ∀ i, P (if i ∈ S then {ω | ζ < |f ω - t|} else univ) =
      if i ∈ S then P {ω | ζ < |f ω - t|} else 1 := by
    intro i; split_ifs <;> simp
  simp_rw [this]
  rw [Fintype.prod_ite_mem, Finset.prod_const, hS]
  exact pow_le_pow_left₀ zero_le hfail _

end Median

/-! ## Clamping -/

/-- Clamping `x` to `[lo, hi]`. -/
def clamp (lo hi x : ℝ) : ℝ := max lo (min hi x)

/-- A clamped value lies in `[lo, hi]` when `lo ≤ hi`. -/
theorem clamp_mem {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) : lo ≤ clamp lo hi x ∧ clamp lo hi x ≤ hi :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

/-- **Clamping never increases the error** when the target lies in `[lo, hi]`. -/
theorem abs_clamp_sub_le {lo hi x t : ℝ} (hlo : lo ≤ t) (hhi : t ≤ hi) :
    |clamp lo hi x - t| ≤ |x - t| := by
  unfold clamp
  rcases le_total x hi with h1 | h1
  · rw [min_eq_right h1]
    rcases le_total lo x with h2 | h2
    · rw [max_eq_right h2]
    · rw [max_eq_left h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  · rw [min_eq_left h1, max_eq_right (hlo.trans hhi), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith

/-! ## The integral comparison and (A.38) -/

section Identity

variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

/-- `e^{-ζ/16} ∫_B e^{-g} ≤ ∫_B (1 - g/j)^j ≤ ∫_B e^{-g}` under the hypotheses of `pow_bounds`. -/
theorem integral_pow_bounds (μ : Measure X) {B : Set X} {g : X → ℝ} {j : ℕ} {W ζ : ℝ}
    (hB : MeasurableSet B) (hBfin : μ B ≠ ⊤) (hgm : AEStronglyMeasurable g (μ.restrict B))
    (hj : 0 < j) (hg : ∀ z ∈ B, 0 ≤ g z ∧ g z ≤ W) (h2W : 2 * W ≤ j)
    (h16 : 16 * W ^ 2 ≤ ζ * j) :
    Real.exp (-ζ / 16) * ∫ z in B, Real.exp (-g z) ∂μ ≤ ∫ z in B, (1 - g z / j) ^ j ∂μ ∧
      ∫ z in B, (1 - g z / j) ^ j ∂μ ≤ ∫ z in B, Real.exp (-g z) ∂μ := by
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  have : IsFiniteMeasure (μ.restrict B) := isFiniteMeasure_restrict.mpr hBfin
  have hm1 : AEStronglyMeasurable (fun z => Real.exp (-g z)) (μ.restrict B) :=
    (Real.continuous_exp.comp continuous_neg).comp_aestronglyMeasurable hgm
  have hm2 : AEStronglyMeasurable (fun z => (1 - g z / j) ^ j) (μ.restrict B) :=
    ((continuous_const.sub (continuous_id.div_const _)).pow j).comp_aestronglyMeasurable hgm
  have hi1 : IntegrableOn (fun z => Real.exp (-g z)) B μ := by
    refine Integrable.of_bound hm1 1 ((ae_restrict_mem hB).mono fun z hz => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    linarith [(hg z hz).1]
  have hi2 : IntegrableOn (fun z => (1 - g z / j) ^ j) B μ := by
    refine Integrable.of_bound hm2 1 ((ae_restrict_mem hB).mono fun z hz => ?_)
    have h0 : 0 ≤ g z / j := div_nonneg (hg z hz).1 hjpos.le
    have h1 : g z / j ≤ 1 := by rw [div_le_iff₀ hjpos]; linarith [(hg z hz).2, (hg z hz).1]
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by linarith) _)]
    exact pow_le_one₀ (by linarith) (by linarith)
  constructor
  · rw [← integral_const_mul]
    exact setIntegral_mono_on (hi1.const_mul _) hi2 hB fun z hz =>
      (pow_bounds hj (hg z hz).1 (hg z hz).2 h2W h16).1
  · exact setIntegral_mono_on hi2 hi1 hB fun z hz =>
      (pow_bounds hj (hg z hz).1 (hg z hz).2 h2W h16).2

/-- **(A.38), general form.** With `j = dim V`, `0 ≤ g ≤ W` on `B`, `2W ≤ j` and `16 W² ≤ ζ j`:
`e^{-ζ/16} ∫_B e^{-g} ≤ vol(lift)/vol(B^j) ≤ ∫_B e^{-g}`. -/
theorem lift_volume_identity (μ : Measure X) (ν : Measure V) [ν.IsAddHaarMeasure] {B : Set X}
    {g : X → ℝ} {j : ℕ} {W ζ : ℝ} (hdim : Module.finrank ℝ V = j) (hB : MeasurableSet B)
    (hBfin : μ B ≠ ⊤) (hL : MeasurableSet (lift (V := V) B g j))
    (hgm : AEStronglyMeasurable g (μ.restrict B)) (hj : 0 < j)
    (hg : ∀ z ∈ B, 0 ≤ g z ∧ g z ≤ W) (h2W : 2 * W ≤ j) (h16 : 16 * W ^ 2 ≤ ζ * j) :
    Real.exp (-ζ / 16) * ∫ z in B, Real.exp (-g z) ∂μ ≤
        ((μ.prod ν) (lift B g j)).toReal / (ν (closedBall 0 1)).toReal ∧
      ((μ.prod ν) (lift B g j)).toReal / (ν (closedBall 0 1)).toReal ≤
        ∫ z in B, Real.exp (-g z) ∂μ := by
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  have hgj : ∀ z ∈ B, g z / (j : ℝ) ≤ 1 := fun z hz => by
    rw [div_le_iff₀ hjpos]; linarith [(hg z hz).2, (hg z hz).1]
  have hm2 : AEStronglyMeasurable (fun z => (1 - g z / j) ^ Module.finrank ℝ V) (μ.restrict B) :=
    ((continuous_const.sub (continuous_id.div_const _)).pow _).comp_aestronglyMeasurable hgm
  rw [lift_volume_ratio μ ν hB hL hgj hm2, hdim]
  exact integral_pow_bounds μ hB hBfin hgm hj hg h2W h16

end Identity

/-! ## Closedness and compactness of the lift -/

section Topology

variable {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V]

/-- A lift over a closed set of a function continuous on it is closed. -/
theorem lift_isClosed {B : Set X} {g : X → ℝ} {j : ℝ} (hB : IsClosed B)
    (hg : ContinuousOn g B) : IsClosed (lift (V := V) B g j) := by
  have hφ : ContinuousOn (fun p : X × V => ‖p.2‖ + g p.1 / j) (B ×ˢ univ) :=
    continuous_snd.norm.continuousOn.add
      ((hg.comp continuous_fst.continuousOn fun p hp => hp.1).div_const _)
  have h := hφ.preimage_isClosed_of_isClosed (hB.prod isClosed_univ) (isClosed_Iic (a := (1 : ℝ)))
  convert h using 1
  ext p
  simp [lift]

/-- A lift over a compact set is compact. -/
theorem lift_isCompact [NormedSpace ℝ V] [FiniteDimensional ℝ V] {B : Set X} {g : X → ℝ}
    {j : ℝ} (hB : IsCompact B) (hBc : IsClosed B) (hg : ContinuousOn g B)
    (hg0 : ∀ z ∈ B, 0 ≤ g z) (hj : 0 < j) :
    IsCompact (lift (V := V) B g j) := by
  refine (hB.prod (isCompact_closedBall (0 : V) 1)).of_isClosed_subset (lift_isClosed hBc hg) ?_
  rintro ⟨z, v⟩ ⟨hz, hv⟩
  refine ⟨hz, ?_⟩
  rw [mem_closedBall, dist_zero_right]
  have : 0 ≤ g z / j := div_nonneg (hg0 z hz) hj.le
  simp only at hv
  linarith

end Topology

/-! ## The integrand of Lemma 8.14 -/

section Component

open PurePrivacy1694.KSLogConcave (J psi)

variable {m n : ℕ}

/-- The function `g_y(z) = C - κ ψ(z, y)` of (A.34); the paper has `C = nβK` and `κ = n`. -/
noncomputable def gY (β σ κ C : ℝ) (F : E m → ℝ) (u : E m → E n) (y : E n) (z : E m) : ℝ :=
  C - κ * psi β σ F u (z, y)

/-- `g_y` is convex on `B(c, ρ)` when `ψ` is jointly concave (Lemma 8.14) and `κ ≥ 0`. -/
theorem gY_convexOn {c : E m} {ρ R β σ κ C : ℝ} {F : E m → ℝ} {u : E m → E n}
    (hψ : ConcaveOn ℝ (closedBall c ρ ×ˢ closedBall (0 : E n) (R + 1)) (psi β σ F u))
    (hκ : 0 ≤ κ) {y : E n} (hy : y ∈ closedBall (0 : E n) (R + 1)) :
    ConvexOn ℝ (closedBall c ρ) (gY β σ κ C F u y) := by
  refine ⟨convex_closedBall c ρ, fun z1 hz1 z2 hz2 a b ha hb hab => ?_⟩
  have hmid := hψ.2 (x := (z1, y)) ⟨hz1, hy⟩ (y := (z2, y)) ⟨hz2, hy⟩ ha hb hab
  have hpt : a • ((z1, y) : E m × E n) + b • (z2, y) = (a • z1 + b • z2, y) := by
    rw [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, ← add_smul, hab, one_smul]
  rw [hpt] at hmid
  simp only [smul_eq_mul] at hmid ⊢
  simp only [gY]
  have h1 := mul_le_mul_of_nonneg_left hmid hκ
  have h2 : (a + b) * C = 1 * C := by rw [hab]
  linarith

/-- `g_y` is continuous on `B(c, ρ)` when `F` and `u` are. -/
theorem gY_continuousOn {c : E m} {ρ β σ κ C : ℝ} {F : E m → ℝ} {u : E m → E n}
    (hF : ContinuousOn F (closedBall c ρ)) (hu : ContinuousOn u (closedBall c ρ)) (y : E n) :
    ContinuousOn (gY β σ κ C F u y) (closedBall c ρ) :=
  continuousOn_const.sub (continuousOn_const.mul ((continuousOn_const.mul hF).sub
    (((continuousOn_const.sub hu).norm.pow 2).div_const _)))

/-- `∫_{B(c, ρ)} e^{-g_y} = e^{-C} J(y)`. -/
theorem integral_exp_neg_gY (c : E m) (ρ β σ κ C : ℝ) (F : E m → ℝ) (u : E m → E n) (y : E n) :
    ∫ z in closedBall c ρ, Real.exp (-gY β σ κ C F u y z) =
      Real.exp (-C) * J β σ κ ρ c F u y := by
  unfold J
  rw [← integral_const_mul]
  congr 1
  funext z
  rw [← Real.exp_add]
  congr 1
  simp only [gY]
  ring

/-- **(A.38).** If `0 ≤ g_y ≤ W` on `B(c, ρ)`, `2W ≤ j` and `16 W² ≤ ζ j`, then
`e^{-ζ/16} e^{-C} J(y) ≤ vol(𝓛_y)/vol(B^j) ≤ e^{-C} J(y)`. -/
theorem lift_volume_identity_J {j : ℕ} {c : E m} {ρ β σ κ C W ζ : ℝ} {F : E m → ℝ}
    {u : E m → E n} (y : E n) (hF : ContinuousOn F (closedBall c ρ))
    (hu : ContinuousOn u (closedBall c ρ)) (hj : 0 < j)
    (hg : ∀ z ∈ closedBall c ρ, 0 ≤ gY β σ κ C F u y z ∧ gY β σ κ C F u y z ≤ W)
    (h2W : 2 * W ≤ j) (h16 : 16 * W ^ 2 ≤ ζ * j) :
    Real.exp (-ζ / 16) * (Real.exp (-C) * J β σ κ ρ c F u y) ≤
        (volume (lift (V := E j) (closedBall c ρ) (gY β σ κ C F u y) j)).toReal /
          (volume (closedBall (0 : E j) 1)).toReal ∧
      (volume (lift (V := E j) (closedBall c ρ) (gY β σ κ C F u y) j)).toReal /
          (volume (closedBall (0 : E j) 1)).toReal ≤ Real.exp (-C) * J β σ κ ρ c F u y := by
  have hgc := gY_continuousOn (β := β) (σ := σ) (κ := κ) (C := C) hF hu y
  have hL : MeasurableSet (lift (V := E j) (closedBall c ρ) (gY β σ κ C F u y) j) :=
    (lift_isClosed isClosed_closedBall hgc).measurableSet
  rw [← integral_exp_neg_gY, Measure.volume_eq_prod]
  exact lift_volume_identity volume volume finrank_euclideanSpace_fin measurableSet_closedBall
    measure_closedBall_lt_top.ne hL (hgc.aestronglyMeasurable measurableSet_closedBall) hj hg h2W
    h16

/-- `e^{C - W} vol(B) ≤ J(y) ≤ e^{C} vol(B)` when `0 ≤ g_y ≤ W` on `B = B(c, ρ)`; these give the
public clamping interval of Lemma A.28. -/
theorem J_bounds {c : E m} {ρ β σ κ C W : ℝ} {F : E m → ℝ} {u : E m → E n} (y : E n)
    (hF : ContinuousOn F (closedBall c ρ)) (hu : ContinuousOn u (closedBall c ρ))
    (hg : ∀ z ∈ closedBall c ρ, 0 ≤ gY β σ κ C F u y z ∧ gY β σ κ C F u y z ≤ W) :
    Real.exp (C - W) * volume.real (closedBall c ρ) ≤ J β σ κ ρ c F u y ∧
      J β σ κ ρ c F u y ≤ Real.exp C * volume.real (closedBall c ρ) := by
  have hgc := gY_continuousOn (β := β) (σ := σ) (κ := κ) (C := C) hF hu y
  have hint : IntegrableOn (fun z => Real.exp (-gY β σ κ C F u y z)) (closedBall c ρ) :=
    (hgc.neg.rexp).integrableOn_compact (isCompact_closedBall c ρ)
  have hJ : J β σ κ ρ c F u y =
      Real.exp C * ∫ z in closedBall c ρ, Real.exp (-gY β σ κ C F u y z) := by
    rw [integral_exp_neg_gY, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hlo : ∫ z in closedBall c ρ, Real.exp (-W) ≤
      ∫ z in closedBall c ρ, Real.exp (-gY β σ κ C F u y z) :=
    setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne) hint
      measurableSet_closedBall fun z hz => Real.exp_le_exp.mpr (by linarith [(hg z hz).2])
  have hhi : ∫ z in closedBall c ρ, Real.exp (-gY β σ κ C F u y z) ≤
      ∫ z in closedBall c ρ, (1 : ℝ) :=
    setIntegral_mono_on hint (integrableOn_const measure_closedBall_lt_top.ne)
      measurableSet_closedBall fun z hz => Real.exp_le_one_iff.mpr (by linarith [(hg z hz).1])
  rw [setIntegral_const, smul_eq_mul] at hlo hhi
  rw [hJ]
  have hC := Real.exp_pos C
  constructor
  · rw [sub_eq_add_neg, Real.exp_add, mul_assoc, mul_comm (Real.exp (-W))]
    exact mul_le_mul_of_nonneg_left hlo hC.le
  · rw [mul_one] at hhi
    exact mul_le_mul_of_nonneg_left hhi hC.le

end Component

/-! ## The lift in the coordinates of `ℝ^{m+j}` and its weak-membership oracle -/

section FinCoordinates

variable {m j : ℕ}

/-- The `z`-block `(x₀, …, x_{m-1})` of a point of `ℝ^{m+j}`. -/
noncomputable def zBlock (x : Fin (m + j) → ℝ) : E m := WithLp.toLp 2 fun i => x (Fin.castAdd j i)

/-- The `v`-block `(x_m, …, x_{m+j-1})` of a point of `ℝ^{m+j}`. -/
noncomputable def vBlock (x : Fin (m + j) → ℝ) : E j := WithLp.toLp 2 fun i => x (Fin.natAdd m i)

/-- The lift (A.37) as a subset of `ℝ^{m+j}`, the form in which [LV06] receives it. -/
def liftFin (m j : ℕ) (B : Set (E m)) (g : E m → ℝ) : Set (Fin (m + j) → ℝ) :=
  {x | zBlock x ∈ B ∧ ‖vBlock x‖ + g (zBlock x) / j ≤ 1}

/-- The rational center `z̄` as a point of `ℝ^m`. -/
noncomputable def zCenter (zbar : Fin m → ℚ) : E m := WithLp.toLp 2 fun i => (zbar i : ℝ)

/-- The weak-membership test of Lemma A.28 on a rational query `x` with tolerance `δ`: reject
if `‖z - z̄‖² > r²/4` (exact rational arithmetic); otherwise accept iff the supplied rational
evaluation `hhat` of `‖v‖ + g(z)/j` is at most `1 + δ/2`. -/
def memTest (zbar : Fin m → ℚ) (r : ℚ) (x : Fin (m + j) → ℚ) (hhat δ : ℚ) : Bool :=
  decide (∑ i, (x (Fin.castAdd j i) - zbar i) ^ 2 ≤ r ^ 2 / 4) && decide (hhat ≤ 1 + δ / 2)

private lemma norm_vBlock (x : Fin (m + j) → ℝ) :
    ‖vBlock x‖ = Real.sqrt (∑ i, x (Fin.natAdd m i) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [vBlock, Real.norm_eq_abs, sq_abs]

private lemma norm_zBlock_sub (x : Fin (m + j) → ℝ) (zbar : Fin m → ℚ) :
    ‖zBlock x - zCenter zbar‖ = Real.sqrt (∑ i, (x (Fin.castAdd j i) - zbar i) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [zBlock, zCenter, Real.norm_eq_abs, sq_abs]

/-- The rejection test is exactly membership of `z` in `B(z̄, r/2)`. -/
private lemma ballTest_iff (zbar : Fin m → ℚ) {r : ℚ} (hr : 0 ≤ r) (x : Fin (m + j) → ℚ) :
    (∑ i, (x (Fin.castAdd j i) - zbar i) ^ 2 ≤ r ^ 2 / 4) ↔
      zBlock (Cited.toReal x) ∈ closedBall (zCenter zbar) ((r : ℝ) / 2) := by
  rw [mem_closedBall, dist_eq_norm, norm_zBlock_sub,
    Real.sqrt_le_left (by positivity : (0 : ℝ) ≤ (r : ℝ) / 2)]
  have hcast : ((∑ i, (x (Fin.castAdd j i) - zbar i) ^ 2 : ℚ) : ℝ) =
      ∑ i, (Cited.toReal x (Fin.castAdd j i) - (zbar i : ℝ)) ^ 2 := by
    push_cast; rfl
  rw [← hcast, div_pow, show ((2 : ℝ) ^ 2) = 4 by norm_num]
  exact_mod_cast Iff.rfl

/-- **Weak membership (Lemma A.28).** If `g ≤ j` on `B = B(z̄, r/2)` and the supplied evaluation
`hhat` is within `δ/2` of `‖v‖ + g(z)/j` whenever `z ∈ B`, then `memTest` answers the weak
membership problem for the lift correctly, in the sense of `Cited.WMEMValid`. -/
theorem memTest_valid (hj : 0 < j) (zbar : Fin m → ℚ) {r : ℚ} (hr : 0 ≤ r) {g : E m → ℝ}
    (hgj : ∀ z ∈ closedBall (zCenter zbar) ((r : ℝ) / 2), g z ≤ j)
    (x : Fin (m + j) → ℚ) {δ : ℚ} (hδ : 0 < δ) (hhat : ℚ)
    (hev : zBlock (Cited.toReal x) ∈ closedBall (zCenter zbar) ((r : ℝ) / 2) →
      |(hhat : ℝ) - (‖vBlock (Cited.toReal x)‖ + g (zBlock (Cited.toReal x)) / j)| ≤
        (δ : ℝ) / 2) :
    Cited.WMEMValid (liftFin m j (closedBall (zCenter zbar) ((r : ℝ) / 2)) g) x δ
      (memTest zbar r x hhat δ) := by
  set K := liftFin m j (closedBall (zCenter zbar) ((r : ℝ) / 2)) g with hK
  set xr := Cited.toReal x with hxr
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  have hδr : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hacc : memTest zbar r x hhat δ = true ↔
      zBlock xr ∈ closedBall (zCenter zbar) ((r : ℝ) / 2) ∧ (hhat : ℝ) ≤ 1 + (δ : ℝ) / 2 := by
    rw [memTest, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, ballTest_iff zbar hr]
    exact and_congr Iff.rfl (by exact_mod_cast Iff.rfl)
  have hin : xr ∈ K → memTest zbar r x hhat δ = true := by
    rintro ⟨hz, hv⟩
    rw [hacc]
    refine ⟨hz, ?_⟩
    have := (abs_le.mp (hev hz)).2
    linarith
  constructor
  · intro hb
    obtain ⟨hz, hh⟩ := hacc.mp hb
    have hsum : ‖vBlock xr‖ + g (zBlock xr) / j ≤ 1 + δ := by
      have := (abs_le.mp (hev hz)).1
      linarith
    set ρ' := 1 - g (zBlock xr) / j with hρ'
    have hρ'0 : 0 ≤ ρ' := by
      rw [hρ', sub_nonneg, div_le_one hjpos]; exact hgj _ hz
    by_cases hle : ‖vBlock xr‖ ≤ ρ'
    · refine ⟨xr, ⟨hz, by linarith⟩, ?_⟩
      show Cited.eNorm (xr - xr) ≤ δ
      rw [sub_self]
      simp [Cited.eNorm]
      exact_mod_cast hδr.le
    · push Not at hle
      have hvpos : 0 < ‖vBlock xr‖ := lt_of_le_of_lt hρ'0 hle
      set lam := ρ' / ‖vBlock xr‖ with hlam
      have hlam0 : 0 ≤ lam := div_nonneg hρ'0 hvpos.le
      have hlam1 : lam ≤ 1 := (div_le_one hvpos).mpr hle.le
      set w : Fin (m + j) → ℝ :=
        Fin.append (fun i => xr (Fin.castAdd j i)) (fun i => lam * xr (Fin.natAdd m i)) with hw
      have hzw : zBlock w = zBlock xr := by
        simp only [zBlock, hw, Fin.append_left]
      have hvw : ‖vBlock w‖ = lam * ‖vBlock xr‖ := by
        rw [norm_vBlock, norm_vBlock]
        simp only [hw, Fin.append_right, mul_pow]
        rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam0]
      refine ⟨w, ⟨hzw ▸ hz, ?_⟩, ?_⟩
      · rw [hvw, hzw, hlam, div_mul_cancel₀ _ hvpos.ne', hρ']
        linarith
      · have hd : Cited.eNorm (xr - w) = (1 - lam) * ‖vBlock xr‖ := by
          rw [Cited.eNorm, norm_vBlock, Fin.sum_univ_add]
          simp only [Pi.sub_apply, hw, Fin.append_left, Fin.append_right, sub_self]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            Finset.sum_const_zero, zero_add]
          have : ∀ i : Fin j, (xr (Fin.natAdd m i) - lam * xr (Fin.natAdd m i)) ^ 2 =
              (1 - lam) ^ 2 * xr (Fin.natAdd m i) ^ 2 := fun i => by ring
          simp_rw [this]
          rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
        rw [hd, sub_mul, one_mul, hlam, div_mul_cancel₀ _ hvpos.ne']
        linarith
  · intro hb hinner
    have hxK : xr ∈ K := hinner xr (by
      show Cited.eNorm (xr - xr) ≤ δ
      rw [sub_self]
      simp [Cited.eNorm]
      exact_mod_cast hδr.le)
    have := hin hxK
    rw [hb] at this
    exact Bool.false_ne_true this

/-- The coordinate split `x ↦ (zBlock x, vBlock x)` preserves volume. -/
private lemma measurePreserving_split :
    MeasurePreserving (fun x : Fin (m + j) → ℝ => (zBlock x, vBlock x)) volume volume := by
  have h1 := (volume_measurePreserving_piCongrLeft (fun _ : Fin (m + j) => ℝ)
    (finSumFinEquiv (m := m) (n := j))).symm
  have h2 := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin j => ℝ)
  have h3 := (PiLp.volume_preserving_toLp (Fin m)).prod (PiLp.volume_preserving_toLp (Fin j))
  have h := h3.comp (h2.comp h1)
  have hfun : (fun x : Fin (m + j) → ℝ => (zBlock x, vBlock x)) =
      Prod.map (WithLp.toLp 2) (WithLp.toLp 2) ∘
        (⇑(MeasurableEquiv.sumPiEquivProdPi fun _ : Fin m ⊕ Fin j => ℝ) ∘
          ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin (m + j) => ℝ)
            (finSumFinEquiv (m := m) (n := j))).symm) := by
    funext x
    simp [zBlock, vBlock, MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
      MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_symm_apply]
  rw [hfun]
  exact h

/-- The lift in `ℝ^{m+j}` has the volume of the lift in `ℝ^m × ℝ^j`. -/
theorem volume_liftFin (B : Set (E m)) (g : E m → ℝ)
    (hL : MeasurableSet (lift (V := E j) B g j)) :
    volume (liftFin m j B g) = volume (lift (V := E j) B g j) :=
  measurePreserving_split.measure_preimage hL.nullMeasurableSet

end FinCoordinates

/-! ## Geometry of the lift in `ℝ^{m+j}` (the hypotheses of [LV06]) -/

section FinGeometry

variable {m j : ℕ}

/-- `liftFin` is the preimage of `lift` under `x ↦ (zBlock x, vBlock x)`. -/
theorem liftFin_eq_preimage (B : Set (E m)) (g : E m → ℝ) :
    liftFin m j B g =
      (fun x : Fin (m + j) → ℝ => (zBlock x, vBlock x)) ⁻¹' lift (V := E j) B g j :=
  rfl

/-- The coordinate split as a linear map. -/
private noncomputable def splitL : (Fin (m + j) → ℝ) →ₗ[ℝ] E m × E j :=
  ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap ∘ₗ
      LinearMap.funLeft ℝ ℝ (Fin.castAdd j)).prod
    ((WithLp.linearEquiv 2 ℝ (Fin j → ℝ)).symm.toLinearMap ∘ₗ
      LinearMap.funLeft ℝ ℝ (Fin.natAdd m))

private lemma coe_splitL :
    ⇑(splitL (m := m) (j := j)) = fun x => (zBlock x, vBlock x) := rfl

private lemma continuous_split : Continuous fun x : Fin (m + j) → ℝ => (zBlock x, vBlock x) := by
  rw [← coe_splitL]
  exact LinearMap.continuous_of_finiteDimensional _

/-- The lift in `ℝ^{m+j}` of a convex function on a convex set is convex. -/
theorem liftFin_convex {B : Set (E m)} {g : E m → ℝ} (hB : Convex ℝ B) (hg : ConvexOn ℝ B g) :
    Convex ℝ (liftFin m j B g) := by
  have h := (lift_convex (V := E j) hB hg (Nat.cast_nonneg j)).linear_preimage splitL
  rw [coe_splitL] at h
  exact h

private lemma norm_zBlock (x : Fin (m + j) → ℝ) :
    ‖zBlock x‖ = Real.sqrt (∑ i, x (Fin.castAdd j i) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [zBlock, Real.norm_eq_abs, sq_abs]

/-- `|x|² = |z|² + |v|²` in `ℝ^{m+j}`. -/
private lemma eNorm_sq (x : Fin (m + j) → ℝ) :
    Cited.eNorm x ^ 2 = ‖zBlock x‖ ^ 2 + ‖vBlock x‖ ^ 2 := by
  rw [Cited.eNorm, norm_zBlock, norm_vBlock,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), Fin.sum_univ_add]

/-- The lift in `ℝ^{m+j}` over a closed ball is compact. -/
theorem liftFin_isCompact {c : E m} {ρ : ℝ} {g : E m → ℝ} (hg : ContinuousOn g (closedBall c ρ))
    (hg0 : ∀ z ∈ closedBall c ρ, 0 ≤ g z) (hj : 0 < j) :
    IsCompact (liftFin m j (closedBall c ρ) g) := by
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  refine Metric.isCompact_of_isClosed_isBounded
    ((lift_isClosed isClosed_closedBall hg).preimage continuous_split) ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr
    ⟨Real.sqrt ((‖c‖ + ρ) ^ 2 + 1), fun x hx => ?_⟩
  obtain ⟨hz, hv⟩ := hx
  have hρ : 0 ≤ ρ := le_trans dist_nonneg (mem_closedBall.mp hz)
  have hzn : ‖zBlock x‖ ≤ ‖c‖ + ρ := norm_le_of_mem_closedBall hz
  have hvn : ‖vBlock x‖ ≤ 1 := by
    have : 0 ≤ g (zBlock x) / j := div_nonneg (hg0 _ hz) hjpos.le
    linarith
  have he : Cited.eNorm x ^ 2 ≤ (‖c‖ + ρ) ^ 2 + 1 := by
    rw [eNorm_sq]
    have h1 : ‖zBlock x‖ ^ 2 ≤ (‖c‖ + ρ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzn 2
    have h2 : ‖vBlock x‖ ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hvn 2
      rwa [one_pow] at this
    linarith
  have he0 : 0 ≤ Cited.eNorm x := Real.sqrt_nonneg _
  have heN : Cited.eNorm x ≤ Real.sqrt ((‖c‖ + ρ) ^ 2 + 1) :=
    (pow_le_pow_iff_left₀ he0 (Real.sqrt_nonneg _) two_ne_zero).mp
      (by rw [Real.sq_sqrt (by positivity)]; exact he)
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  refine le_trans ?_ heN
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_univ i))

/-- The center `(z̄, 0)` of the lift in `ℝ^{m+j}`. -/
noncomputable def liftCenter (zbar : Fin m → ℚ) : Fin (m + j) → ℝ :=
  Fin.append (fun i => (zbar i : ℝ)) 0

/-- **Inner and outer balls (Lemma A.28).** The lift over `B(z̄, r/2)` contains the Euclidean
ball of radius `min (r/2) (1/2)` about `(z̄, 0)` and lies in the ball of radius `r/2 + 1`. -/
theorem liftFin_ball_sandwich (zbar : Fin m → ℚ) {r W : ℝ} {g : E m → ℝ} (hj : 0 < j)
    (hg : ∀ z ∈ closedBall (zCenter zbar) (r / 2), 0 ≤ g z ∧ g z ≤ W) (h2W : 2 * W ≤ j)
    (x : Fin (m + j) → ℝ) :
    (Cited.eNorm (x - liftCenter zbar) ≤ min (r / 2) (1 / 2) →
        x ∈ liftFin m j (closedBall (zCenter zbar) (r / 2)) g) ∧
      (x ∈ liftFin m j (closedBall (zCenter zbar) (r / 2)) g →
        Cited.eNorm (x - liftCenter zbar) ≤ r / 2 + 1) := by
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  have hz : ‖zBlock (x - liftCenter zbar)‖ = ‖zBlock x - zCenter zbar‖ := by
    rw [norm_zBlock, norm_zBlock_sub]
    simp [liftCenter, Fin.append_left]
  have hv : ‖vBlock (x - liftCenter zbar)‖ = ‖vBlock x‖ := by
    rw [norm_vBlock, norm_vBlock]
    simp [liftCenter, Fin.append_right]
  have he := eNorm_sq (x - liftCenter zbar)
  rw [hz, hv] at he
  have he0 : 0 ≤ Cited.eNorm (x - liftCenter zbar) := Real.sqrt_nonneg _
  have ha0 := norm_nonneg (zBlock x - zCenter zbar)
  have hb0 := norm_nonneg (vBlock x)
  obtain ⟨hin, hout⟩ := lift_sandwich (V := E j) (B := closedBall (zCenter zbar) (r / 2))
    hjpos hg h2W
  constructor
  · intro hs
    have ha : ‖zBlock x - zCenter zbar‖ ≤ Cited.eNorm (x - liftCenter zbar) :=
      (pow_le_pow_iff_left₀ ha0 he0 two_ne_zero).mp (by rw [he]; linarith [sq_nonneg ‖vBlock x‖])
    have hb : ‖vBlock x‖ ≤ Cited.eNorm (x - liftCenter zbar) :=
      (pow_le_pow_iff_left₀ hb0 he0 two_ne_zero).mp
        (by rw [he]; linarith [sq_nonneg ‖zBlock x - zCenter zbar‖])
    have hmem : (zBlock x, vBlock x) ∈ closedBall (zCenter zbar) (r / 2) ×ˢ
        closedBall (0 : E j) (1 / 2) := by
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall, dist_eq_norm]
        exact ha.trans (hs.trans (min_le_left _ _))
      · rw [mem_closedBall, dist_zero_right]
        exact hb.trans (hs.trans (min_le_right _ _))
    have hL : (zBlock x, vBlock x) ∈ lift (V := E j) (closedBall (zCenter zbar) (r / 2)) g j :=
      hin hmem
    exact hL
  · intro hx
    have hx' : (zBlock x, vBlock x) ∈ lift (V := E j) (closedBall (zCenter zbar) (r / 2)) g j :=
      hx
    obtain ⟨h1, h2⟩ := hout hx'
    rw [mem_closedBall, dist_eq_norm] at h1
    rw [mem_closedBall, dist_zero_right] at h2
    have hs0 : 0 ≤ r / 2 + 1 := by linarith
    have hab2 : (‖zBlock x - zCenter zbar‖ + ‖vBlock x‖) ^ 2 ≤ (r / 2 + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hsq : Cited.eNorm (x - liftCenter zbar) ^ 2 ≤ (r / 2 + 1) ^ 2 := by
      rw [he]; nlinarith
    exact (pow_le_pow_iff_left₀ he0 hs0 two_ne_zero).mp hsq

end FinGeometry

/-! ## Normalization for [LV06]: translation and scaling -/

section Normalize

variable {N : ℕ}

/-- The body `{y : p₀ + s y ∈ K}`: `K` translated by `-p₀` and scaled by `1/s`. -/
def normBody (K : Set (Fin N → ℝ)) (p0 : Fin N → ℝ) (s : ℝ) : Set (Fin N → ℝ) :=
  {y | p0 + s • y ∈ K}

private lemma eNorm_smul (s : ℝ) (v : Fin N → ℝ) :
    Cited.eNorm (s • v) = |s| * Cited.eNorm v := by
  unfold Cited.eNorm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq_eq_abs]

private lemma toReal_affine (p0 y : Fin N → ℚ) (s : ℚ) :
    Cited.toReal (p0 + s • y) = Cited.toReal p0 + (s : ℝ) • Cited.toReal y := by
  funext i
  simp [Cited.toReal]

/-- **Weak membership after normalization.** A valid weak-membership answer for the query
`(p₀ + s y, s δ)` on `K` is a valid answer for `(y, δ)` on `normBody K p₀ s`. -/
theorem wmem_normBody {K : Set (Fin N → ℝ)} (p0 : Fin N → ℚ) {s : ℚ} (hs : 0 < s)
    (y : Fin N → ℚ) (δ : ℚ) (b : Bool) (h : Cited.WMEMValid K (p0 + s • y) (s * δ) b) :
    Cited.WMEMValid (normBody K (Cited.toReal p0) s) y δ b := by
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have key : ∀ w : Fin N → ℝ, Cited.eNorm (Cited.toReal y - (s : ℝ)⁻¹ • (w - Cited.toReal p0)) =
      (s : ℝ)⁻¹ * Cited.eNorm (Cited.toReal (p0 + s • y) - w) := by
    intro w
    have : Cited.toReal y - (s : ℝ)⁻¹ • (w - Cited.toReal p0) =
        (s : ℝ)⁻¹ • (Cited.toReal (p0 + s • y) - w) := by
      have hs0 : (s : ℝ) ≠ 0 := hsr.ne'
      rw [toReal_affine]
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      field_simp
      ring
    rw [this, eNorm_smul, abs_of_pos (inv_pos.mpr hsr)]
  have hback : ∀ w : Fin N → ℝ,
      Cited.toReal p0 + (s : ℝ) • ((s : ℝ)⁻¹ • (w - Cited.toReal p0)) = w := by
    intro w
    rw [smul_smul, mul_inv_cancel₀ hsr.ne', one_smul, add_sub_cancel]
  obtain ⟨h1, h2⟩ := h
  constructor
  · intro hb
    obtain ⟨w, hwK, hw⟩ := h1 hb
    refine ⟨(s : ℝ)⁻¹ • (w - Cited.toReal p0), ?_, ?_⟩
    · show Cited.toReal p0 + (s : ℝ) • ((s : ℝ)⁻¹ • (w - Cited.toReal p0)) ∈ K
      rw [hback]; exact hwK
    · rw [key, inv_mul_le_iff₀ hsr]
      push_cast at hw
      exact hw
  · intro hb hin
    refine h2 hb fun w hw => ?_
    have hmem := hin ((s : ℝ)⁻¹ • (w - Cited.toReal p0)) (by
      rw [key, inv_mul_le_iff₀ hsr]
      push_cast at hw
      exact hw)
    have : Cited.toReal p0 + (s : ℝ) • ((s : ℝ)⁻¹ • (w - Cited.toReal p0)) ∈ K := hmem
    rwa [hback] at this

/-- `vol(normBody K p₀ s) = s^{-N} vol(K)` for `s > 0`. -/
theorem volume_normBody (K : Set (Fin N → ℝ)) (p0 : Fin N → ℝ) {s : ℝ} (hs : 0 < s) :
    volume (normBody K p0 s) = ENNReal.ofReal ((s ^ N)⁻¹) * volume K := by
  have : normBody K p0 s = (fun y => s • y) ⁻¹' ((fun x => p0 + x) ⁻¹' K) := rfl
  rw [this, Measure.addHaar_preimage_smul volume hs.ne', measure_preimage_add,
    Module.finrank_fin_fun, abs_of_pos (by positivity)]

/-- Normalization preserves convexity. -/
theorem normBody_convex {K : Set (Fin N → ℝ)} (hK : Convex ℝ K) (p0 : Fin N → ℝ) (s : ℝ) :
    Convex ℝ (normBody K p0 s) := by
  have h := (hK.translate_preimage_left p0).smul_preimage s
  have heq : normBody K p0 s = (fun z => s • z) ⁻¹' ((fun x => x + p0) ⁻¹' K) := by
    ext y
    show p0 + s • y ∈ K ↔ s • y + p0 ∈ K
    rw [add_comm]
  rw [heq]
  exact h

/-- Normalization by `s ≠ 0` preserves compactness. -/
theorem normBody_isCompact {K : Set (Fin N → ℝ)} (hK : IsCompact K) (p0 : Fin N → ℝ) {s : ℝ}
    (hs : s ≠ 0) : IsCompact (normBody K p0 s) := by
  have h := ((Homeomorph.smulOfNeZero s hs).trans (Homeomorph.addLeft p0)).isCompact_preimage
    (s := K)
  exact h.mpr hK

/-- **The normalized lift satisfies the ball hypotheses of [LV06].** With
`s = min (r/2) (1/2)`, the unit ball lies in `normBody (liftFin …) (z̄, 0) s`, which lies in the
ball of radius `(r/2 + 1)/s`. -/
theorem normBody_liftFin_balls {m j : ℕ} (zbar : Fin m → ℚ) {r W : ℝ} (hr : 0 < r)
    {g : E m → ℝ} (hj : 0 < j)
    (hg : ∀ z ∈ closedBall (zCenter zbar) (r / 2), 0 ≤ g z ∧ g z ≤ W) (h2W : 2 * W ≤ j) :
    Cited.eBall (m + j) 1 ⊆ normBody (liftFin m j (closedBall (zCenter zbar) (r / 2)) g)
        (liftCenter zbar) (min (r / 2) (1 / 2)) ∧
      normBody (liftFin m j (closedBall (zCenter zbar) (r / 2)) g) (liftCenter zbar)
          (min (r / 2) (1 / 2)) ⊆ Cited.eBall (m + j) ((r / 2 + 1) / min (r / 2) (1 / 2)) := by
  have hs : 0 < min (r / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
  have hdiff : ∀ y : Fin (m + j) → ℝ,
      liftCenter zbar + min (r / 2) (1 / 2) • y - liftCenter zbar = min (r / 2) (1 / 2) • y :=
    fun y => add_sub_cancel_left _ _
  constructor
  · intro y hy
    refine (liftFin_ball_sandwich zbar hj hg h2W _).1 ?_
    rw [hdiff, eNorm_smul, abs_of_pos hs]
    have : Cited.eNorm y ≤ 1 := hy
    calc min (r / 2) (1 / 2) * Cited.eNorm y ≤ min (r / 2) (1 / 2) * 1 :=
          mul_le_mul_of_nonneg_left this hs.le
      _ = min (r / 2) (1 / 2) := mul_one _
  · intro y hy
    have h := (liftFin_ball_sandwich zbar hj hg h2W _).2 hy
    rw [hdiff, eNorm_smul, abs_of_pos hs] at h
    show Cited.eNorm y ≤ (r / 2 + 1) / min (r / 2) (1 / 2)
    rw [le_div_iff₀ hs, mul_comm]
    exact h

end Normalize

/-! ## Median amplification on uniform random tapes -/

section UniformTapes

open PurePrivacy1694.KSMain (eventProb)

/-- Independent uniform tapes: the probability that the tapes indexed by `S` all lie in `A`. -/
private lemma uniform_pi_toOuterMeasure {N : ℕ} {T : Type*} [Fintype T] [Nonempty T]
    (S : Finset (Fin N)) (A : Set T) :
    (PMF.uniformOfFintype (Fin N → T)).toOuterMeasure {τ | ∀ i ∈ S, τ i ∈ A} =
      ((PMF.uniformOfFintype T).toOuterMeasure A) ^ S.card := by
  classical
  set c : ℝ≥0∞ := (Fintype.card T : ℝ≥0∞)⁻¹ with hc
  have hcard : (Fintype.card T : ℝ≥0∞) * c = 1 :=
    ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
  set h : Fin N → T → ℝ≥0∞ := fun i t => if i ∈ S then A.indicator (fun _ => c) t else c with hh
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, tsum_fintype, tsum_fintype]
  have hpt : ∀ τ : Fin N → T, {τ : Fin N → T | ∀ i ∈ S, τ i ∈ A}.indicator
      (PMF.uniformOfFintype (Fin N → T)) τ = ∏ i, h i (τ i) := by
    intro τ
    have hu : (PMF.uniformOfFintype (Fin N → T)) τ = c ^ N := by
      rw [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
        ENNReal.inv_pow]
    by_cases hτ : ∀ i ∈ S, τ i ∈ A
    · rw [indicator_of_mem (show τ ∈ {τ : Fin N → T | ∀ i ∈ S, τ i ∈ A} from hτ), hu]
      have : ∀ i, h i (τ i) = c := fun i => by
        simp only [hh]
        split_ifs with hi
        · exact indicator_of_mem (hτ i hi) _
        · rfl
      simp_rw [this]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · rw [indicator_of_notMem (show τ ∉ {τ : Fin N → T | ∀ i ∈ S, τ i ∈ A} from hτ)]
      push Not at hτ
      obtain ⟨i, hi, hiA⟩ := hτ
      refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
      simp only [hh, if_pos hi]
      exact indicator_of_notMem hiA _
  simp_rw [hpt]
  rw [← Fintype.prod_sum]
  have hsum : ∀ i, ∑ t, h i t =
      if i ∈ S then ∑ t, A.indicator (PMF.uniformOfFintype T) t else 1 := by
    intro i
    simp only [hh]
    split_ifs
    · congr 1; funext t; simp [PMF.uniformOfFintype_apply, hc, indicator]
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  simp_rw [hsum]
  rw [Fintype.prod_ite_mem, Finset.prod_const]

/-- Total mass one. -/
private lemma toOuterMeasure_univ {α : Type*} (p : PMF α) : p.toOuterMeasure univ = 1 :=
  (p.toOuterMeasure_apply_eq_one_iff univ).mpr (subset_univ _)

/-- **Median amplification on uniform tapes.** If one run on a uniform tape is `ζ`-far from `t`
with probability at most `1/8`, the median of `2k + 1` runs on independent uniform tapes is
within `ζ` of `t` with probability at least `1 - ϑ` whenever `1 ≤ ϑ 2^k`. -/
theorem median_amplification_uniform {T : Type*} [Fintype T] [Nonempty T] (f : T → ℝ)
    {t ζ ϑ : ℝ} (k : ℕ) (hk : 1 ≤ ϑ * 2 ^ k)
    (hfail : eventProb (PMF.uniformOfFintype T) {τ | ζ < |f τ - t|} ≤ 1 / 8) :
    1 - ϑ ≤ eventProb (PMF.uniformOfFintype (Fin (2 * k + 1) → T))
      {τ | |median (fun i => f (τ i)) - t| ≤ ζ} := by
  have hA : (PMF.uniformOfFintype T).toOuterMeasure {τ | ζ < |f τ - t|} ≤
      ENNReal.ofReal (1 / 8) := by
    have hne : (PMF.uniformOfFintype T).toOuterMeasure {τ | ζ < |f τ - t|} ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top
        ((measure_mono (subset_univ _)).trans (toOuterMeasure_univ _).le)
    exact (ENNReal.le_ofReal_iff_toReal_le hne (by norm_num)).mpr hfail
  refine median_core (PMF.uniformOfFintype (Fin (2 * k + 1) → T)).toOuterMeasure
    (toOuterMeasure_univ _) f hk fun S hS => ?_
  have := uniform_pi_toOuterMeasure S {τ | ζ < |f τ - t|}
  simp only [mem_ofPred_eq] at this
  rw [this, hS]
  exact pow_le_pow_left₀ zero_le hA _

end UniformTapes

/-! ## Assembly: one run, clamping and the median -/

section Assembly

open PurePrivacy1694.KSMain (eventProb)

/-- The repetition parameter `k = ⌈log₂(1/ϑ)⌉` of Lemma A.28; the paper takes the median of
`2k + 1` runs. -/
noncomputable def logReps (ϑ : ℝ) : ℕ := ⌈Real.logb 2 ϑ⁻¹⌉₊

/-- The paper's count qualifies: `1 ≤ ϑ 2^{⌈log₂(1/ϑ)⌉}`. -/
theorem one_le_mul_two_pow_logReps {ϑ : ℝ} (hϑ : 0 < ϑ) : 1 ≤ ϑ * 2 ^ logReps ϑ := by
  have h1 : Real.logb 2 ϑ⁻¹ ≤ (logReps ϑ : ℝ) := Nat.le_ceil _
  have h2 : (2 : ℝ) ^ Real.logb 2 ϑ⁻¹ ≤ (2 : ℝ) ^ (logReps ϑ : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  rw [Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr hϑ), Real.rpow_natCast] at h2
  calc (1 : ℝ) = ϑ * ϑ⁻¹ := (mul_inv_cancel₀ hϑ.ne').symm
    _ ≤ ϑ * 2 ^ logReps ϑ := mul_le_mul_of_nonneg_left h2 hϑ.le

/-- **One truncated run.** A volume estimate with relative error `ζ/32`, the lift identity
(A.38) and a log evaluation with error `ζ/8` give an estimate of `log (C_σ J)` with error `ζ/4`. -/
theorem one_run_log_error {Vol volBall Jv Cσ C ζ Vhat L : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hVol : 0 < Vol) (hball : 0 < volBall) (hJ : 0 < Jv) (hCσ : 0 < Cσ)
    (h38 : Real.exp (-ζ / 16) * (Real.exp (-C) * Jv) ≤ Vol / volBall ∧
      Vol / volBall ≤ Real.exp (-C) * Jv)
    (hV : |Vhat - Vol| ≤ ζ / 32 * Vol)
    (hL : |L - (Real.log Vhat - Real.log volBall + C + Real.log Cσ)| ≤ ζ / 8) :
    |L - Real.log (Cσ * Jv)| ≤ ζ / 4 := by
  have hVlo : (1 - ζ / 32) * Vol ≤ Vhat := by have := (abs_le.mp hV).1; linarith
  have hVhi : Vhat ≤ (1 + ζ / 32) * Vol := by have := (abs_le.mp hV).2; linarith
  have hVhat : 0 < Vhat := lt_of_lt_of_le (mul_pos (by linarith) hVol) hVlo
  have hup : Real.log Vhat - Real.log Vol ≤ ζ / 32 := by
    rw [← Real.log_div hVhat.ne' hVol.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hVhat hVol)
    have h2 : Vhat / Vol ≤ 1 + ζ / 32 := by rw [div_le_iff₀ hVol]; linarith
    linarith
  have hlow : -(ζ / 16) ≤ Real.log Vhat - Real.log Vol := by
    rw [← Real.log_div hVhat.ne' hVol.ne']
    have ht := (one_sub_bounds (t := ζ / 32) (by positivity) (by linarith)).1
    have h1 : 1 - ζ / 32 ≤ Vhat / Vol := by rw [le_div_iff₀ hVol]; linarith
    have h2 : -(ζ / 32 + (ζ / 32) ^ 2) ≤ Real.log (Vhat / Vol) := by
      rw [Real.le_log_iff_exp_le (div_pos hVhat hVol)]; linarith
    have h3 : (ζ / 32) ^ 2 ≤ ζ / 32 := by nlinarith
    linarith
  have hratio : Real.log (Vol / volBall) = Real.log Vol - Real.log volBall :=
    Real.log_div hVol.ne' hball.ne'
  have hAhi : Real.log (Vol / volBall) ≤ -C + Real.log Jv := by
    have := Real.log_le_log (div_pos hVol hball) h38.2
    rwa [Real.log_mul (Real.exp_pos _).ne' hJ.ne', Real.log_exp] at this
  have hAlo : -ζ / 16 + (-C + Real.log Jv) ≤ Real.log (Vol / volBall) := by
    have := Real.log_le_log (by positivity) h38.1
    rwa [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
      Real.log_mul (Real.exp_pos _).ne' hJ.ne', Real.log_exp] at this
  rw [Real.log_mul hCσ.ne' hJ.ne']
  rw [abs_le] at hL ⊢
  constructor <;> linarith [hL.1, hL.2]

/-- Per-run accuracy after clamping: on the success event of the volume estimate, the clamped
log estimate is within `ζ` of `log (C_σ J)`. -/
private lemma clamped_run {Vol volBall Jv Cσ C ζ lo hi Vhat L : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hVol : 0 < Vol) (hball : 0 < volBall) (hJ : 0 < Jv) (hCσ : 0 < Cσ)
    (h38 : Real.exp (-ζ / 16) * (Real.exp (-C) * Jv) ≤ Vol / volBall ∧
      Vol / volBall ≤ Real.exp (-C) * Jv)
    (hlo : lo ≤ Real.log (Cσ * Jv)) (hhi : Real.log (Cσ * Jv) ≤ hi)
    (hL : |Vhat - Vol| ≤ ζ / 32 * Vol →
      |L - (Real.log Vhat - Real.log volBall + C + Real.log Cσ)| ≤ ζ / 8)
    (hbad : ζ < |clamp lo hi L - Real.log (Cσ * Jv)|) : ζ / 32 * Vol < |Vhat - Vol| := by
  by_contra hV
  push Not at hV
  have h1 := one_run_log_error hζ0 hζ1 hVol hball hJ hCσ h38 hV (hL hV)
  have h2 := abs_clamp_sub_le (x := L) hlo hhi
  linarith

/-- **Lemma A.28, law level, general probability space.** If one run's volume estimate `Vhat`
misses relative accuracy `ζ/32` with probability at most `1/8` and on success its log value `L`
is within `ζ/8` of `log Vhat - log vol(B^j) + C + log C_σ`, then under (A.38) the median of
`2⌈log₂(1/ϑ)⌉ + 1` independent runs clamped to `[lo, hi] ∋ log (C_σ J)` is within `ζ` of
`log (C_σ J)` with probability at least `1 - ϑ`. -/
theorem logIntegral_median {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Vol volBall Jv Cσ C ζ ϑ lo hi : ℝ} (Vhat L : Ω → ℝ)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hϑ : 0 < ϑ) (hVol : 0 < Vol) (hball : 0 < volBall)
    (hJ : 0 < Jv) (hCσ : 0 < Cσ)
    (h38 : Real.exp (-ζ / 16) * (Real.exp (-C) * Jv) ≤ Vol / volBall ∧
      Vol / volBall ≤ Real.exp (-C) * Jv)
    (hlo : lo ≤ Real.log (Cσ * Jv)) (hhi : Real.log (Cσ * Jv) ≤ hi)
    (hrun : P {ω | ζ / 32 * Vol < |Vhat ω - Vol|} ≤ ENNReal.ofReal (1 / 8))
    (hL : ∀ ω, |Vhat ω - Vol| ≤ ζ / 32 * Vol →
      |L ω - (Real.log (Vhat ω) - Real.log volBall + C + Real.log Cσ)| ≤ ζ / 8) :
    1 - ϑ ≤ (Measure.pi fun _ : Fin (2 * logReps ϑ + 1) => P).real
      {ω | |median (fun i => clamp lo hi (L (ω i))) - Real.log (Cσ * Jv)| ≤ ζ} := by
  refine median_amplification P (fun ω => clamp lo hi (L ω)) (logReps ϑ)
    (one_le_mul_two_pow_logReps hϑ) ((measure_mono fun ω hω => ?_).trans hrun)
  exact clamped_run hζ0 hζ1 hVol hball hJ hCσ h38 hlo hhi (hL ω) hω

/-- **Lemma A.28, law level, uniform tapes.** The statement of `logIntegral_median` for runs
driven by independent uniform random tapes, in the `eventProb` form of the main statement. -/
theorem logIntegral_median_uniform {T : Type*} [Fintype T] [Nonempty T]
    {Vol volBall Jv Cσ C ζ ϑ lo hi : ℝ} (Vhat L : T → ℝ)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hϑ : 0 < ϑ) (hVol : 0 < Vol) (hball : 0 < volBall)
    (hJ : 0 < Jv) (hCσ : 0 < Cσ)
    (h38 : Real.exp (-ζ / 16) * (Real.exp (-C) * Jv) ≤ Vol / volBall ∧
      Vol / volBall ≤ Real.exp (-C) * Jv)
    (hlo : lo ≤ Real.log (Cσ * Jv)) (hhi : Real.log (Cσ * Jv) ≤ hi)
    (hrun : eventProb (PMF.uniformOfFintype T) {τ | ζ / 32 * Vol < |Vhat τ - Vol|} ≤ 1 / 8)
    (hL : ∀ τ, |Vhat τ - Vol| ≤ ζ / 32 * Vol →
      |L τ - (Real.log (Vhat τ) - Real.log volBall + C + Real.log Cσ)| ≤ ζ / 8) :
    1 - ϑ ≤ eventProb (PMF.uniformOfFintype (Fin (2 * logReps ϑ + 1) → T))
      {τ | |median (fun i => clamp lo hi (L (τ i))) - Real.log (Cσ * Jv)| ≤ ζ} := by
  refine median_amplification_uniform (fun τ => clamp lo hi (L τ)) (logReps ϑ)
    (one_le_mul_two_pow_logReps hϑ) (le_trans ?_ hrun)
  have hne : (PMF.uniformOfFintype T).toOuterMeasure {τ | ζ / 32 * Vol < |Vhat τ - Vol|} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((measure_mono (subset_univ _)).trans (toOuterMeasure_univ _).le)
  exact ENNReal.toReal_mono hne (measure_mono fun τ hτ =>
    clamped_run hζ0 hζ1 hVol hball hJ hCσ h38 hlo hhi (hL τ) hτ)

end Assembly

/-! ## Assembly for the component `J` of Lemma 8.14 -/

section AssemblyJ

open PurePrivacy1694.KSLogConcave (J psi)
open PurePrivacy1694.KSMain (eventProb)

variable {m n : ℕ}

/-- The lift has positive finite volume when `ρ > 0`, `0 ≤ g_y ≤ W` and `2W ≤ j`. -/
private lemma volume_lift_pos {j : ℕ} {c : E m} {ρ β σ κ C W : ℝ} {F : E m → ℝ}
    {u : E m → E n} (y : E n) (hρ : 0 < ρ) (hj : 0 < j)
    (hg : ∀ z ∈ closedBall c ρ, 0 ≤ gY β σ κ C F u y z ∧ gY β σ κ C F u y z ≤ W)
    (h2W : 2 * W ≤ j) :
    0 < (volume (lift (V := E j) (closedBall c ρ) (gY β σ κ C F u y) j)).toReal := by
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  obtain ⟨hin, hout⟩ := lift_sandwich (V := E j) hjpos hg h2W
  rw [Measure.volume_eq_prod]
  refine ENNReal.toReal_pos ?_ ?_
  · refine (lt_of_lt_of_le ?_ (measure_mono hin)).ne'
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos (measure_closedBall_pos _ _ hρ).ne'
      (measure_closedBall_pos _ _ (by norm_num)).ne'
  · refine ne_top_of_le_ne_top ?_ (measure_mono hout)
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne

/-- **Lemma A.28 for the component `J` (law level).** If `0 ≤ g_y ≤ W` on `B(c, ρ)`,
`2W ≤ j`, `16 W² ≤ ζ j`, and one run on a uniform tape estimates `vol(𝓛_y)` to relative error
`ζ/32` except with probability `1/8` and then evaluates the log formula to within `ζ/8`, the
median of `2⌈log₂(1/ϑ)⌉ + 1` runs clamped to `[lo, hi] ∋ log (C_σ J(y))` is within `ζ` of
`log (C_σ J(y))` with probability at least `1 - ϑ`. -/
theorem logIntegral_median_J {j : ℕ} {c : E m} {ρ β σ κ C W ζ ϑ Cσ lo hi : ℝ}
    {F : E m → ℝ} {u : E m → E n} (y : E n) (hρ : 0 < ρ)
    (hF : ContinuousOn F (closedBall c ρ)) (hu : ContinuousOn u (closedBall c ρ)) (hj : 0 < j)
    (hg : ∀ z ∈ closedBall c ρ, 0 ≤ gY β σ κ C F u y z ∧ gY β σ κ C F u y z ≤ W)
    (h2W : 2 * W ≤ j) (h16 : 16 * W ^ 2 ≤ ζ * j) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hϑ : 0 < ϑ)
    (hCσ : 0 < Cσ) (hlo : lo ≤ Real.log (Cσ * J β σ κ ρ c F u y))
    (hhi : Real.log (Cσ * J β σ κ ρ c F u y) ≤ hi)
    {T : Type*} [Fintype T] [Nonempty T] (Vhat L : T → ℝ)
    (hrun : eventProb (PMF.uniformOfFintype T)
      {τ | ζ / 32 * (volume (lift (V := E j) (closedBall c ρ) (gY β σ κ C F u y) j)).toReal <
        |Vhat τ - (volume (lift (V := E j) (closedBall c ρ) (gY β σ κ C F u y) j)).toReal|} ≤
          1 / 8)
    (hL : ∀ τ, |Vhat τ - (volume (lift (V := E j) (closedBall c ρ) (gY β σ κ C F u y) j)).toReal|
        ≤ ζ / 32 * (volume (lift (V := E j) (closedBall c ρ) (gY β σ κ C F u y) j)).toReal →
      |L τ - (Real.log (Vhat τ) - Real.log (volume (closedBall (0 : E j) 1)).toReal + C +
        Real.log Cσ)| ≤ ζ / 8) :
    1 - ϑ ≤ eventProb (PMF.uniformOfFintype (Fin (2 * logReps ϑ + 1) → T))
      {τ | |median (fun i => clamp lo hi (L (τ i))) - Real.log (Cσ * J β σ κ ρ c F u y)| ≤ ζ} := by
  have h38 := lift_volume_identity_J y hF hu hj hg h2W h16
  have hVol := volume_lift_pos y hρ hj hg h2W
  have hball : 0 < (volume (closedBall (0 : E j) 1)).toReal :=
    ENNReal.toReal_pos (measure_closedBall_pos _ 0 one_pos).ne' measure_closedBall_lt_top.ne
  have hJ : 0 < J β σ κ ρ c F u y := by
    by_contra h
    push Not at h
    have h1 := h38.2
    have h2 : 0 < (volume (lift (V := E j) (closedBall c ρ) (gY β σ κ C F u y) j)).toReal /
        (volume (closedBall (0 : E j) 1)).toReal := div_pos hVol hball
    nlinarith [Real.exp_pos (-C)]
  exact logIntegral_median_uniform Vhat L hζ0 hζ1 hϑ hVol hball hJ hCσ h38 hlo hhi hrun hL

end AssemblyJ

end PurePrivacy1694.KSLogInt
