import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Convex.Basic

/-!
# Counting grid points in a convex body ([HKMN23, Fact 4.6], `fact:hkmn-grid`)

Let `K ⊆ ℝ^D` be bounded and convex with `ball x₀ r ⊆ K`, and `γ > 0`.  Each grid point `p` of
`γℤ^D` gets the cell `p + [0, γ)^D` (volume `γ^D`, norms `< γ√D`); the cells partition space.
With `ε = γ√D / r`:

* the cells of the grid points of `K` lie in the dilation of `K` by `1 + ε` about `x₀`;
* the dilation of `K` by `1 - ε` about `x₀` is covered by these cells.

Dilations scale volume by `t^D` (`Measure.addHaar_image_homothety`).  Main results:

* `grid_count_sharp`: if `γ√D ≤ r`, then `N = #(γℤ^D ∩ K)` is finite and
  `(1 - γ√D/r)^D vol(K) ≤ N γ^D ≤ (1 + γ√D/r)^D vol(K)`.
* `grid_count`: if `0 < γ ≤ r / (2D³)` (the paper's hypothesis), then
  `(1 - γD²/r) vol(K)/γ^D ≤ N ≤ (1 + 2γD²/r) vol(K)/γ^D`.

We work in `EuclideanSpace ℝ (Fin D)` with its volume; `volume_ofLp_image` identifies it with the
product Lebesgue measure on `Fin D → ℝ`.  We assume `D ≥ 1`.  The abstract part (section
`Abstract`) holds for any finite-dimensional normed space with an additive Haar measure.
-/

open MeasureTheory Metric Module Set
open scoped ENNReal

noncomputable section

namespace SparseMean.Bit.GridCount

/-- A set whose finite subsets have uniformly bounded `μ(C)`-weighted size is finite. -/
lemma finite_of_card_mul_le {α : Type*} {S : Set α} {c M : ℝ≥0∞} (hc : c ≠ 0) (hM : M ≠ ∞)
    (h : ∀ T : Finset α, ↑T ⊆ S → T.card * c ≤ M) : S.Finite := by
  by_contra hS
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hc hM
  obtain ⟨T, hTS, hTn⟩ := Set.Infinite.exists_subset_card_eq hS n
  have := h T hTS
  rw [hTn] at this
  exact absurd hn (not_lt.2 this)

section Abstract

variable {E : Type*} [NormedAddCommGroup E]

/-- The cell of `p`: the translate `p + C`, written as a preimage. -/
def cell (C : Set E) (p : E) : Set E := (fun x => -p + x) ⁻¹' C

lemma mem_cell {C : Set E} {p x : E} : x ∈ cell C p ↔ -p + x ∈ C := Iff.rfl

variable [NormedSpace ℝ E]

/-- Convexity step: `(1 - a) k + a x₀ + w ∈ K` when `k ∈ K`, `ball x₀ r ⊆ K`, `0 < a ≤ 1` and
`‖w‖ < a r`. -/
lemma convex_comb_mem {K : Set E} (hK : Convex ℝ K) {x₀ : E} {r : ℝ} (hball : ball x₀ r ⊆ K)
    {k : E} (hk : k ∈ K) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) {w : E} (hw : ‖w‖ < a * r) :
    (1 - a) • k + a • x₀ + w ∈ K := by
  have hb : x₀ + a⁻¹ • w ∈ K := by
    apply hball
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 ha0), inv_mul_lt_iff₀ ha0]
    exact hw
  have h := hK hk hb (sub_nonneg.2 ha1) ha0.le (by ring)
  have he : (1 - a) • k + a • (x₀ + a⁻¹ • w) = (1 - a) • k + a • x₀ + w := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ ha0.ne', one_smul, add_assoc]
  rwa [he] at h

/-- Inner inclusion: the dilation of `K` by `1 - ε` about `x₀` is covered by the cells of the
grid points in `K`. -/
lemma homothety_sub_subset {K C G : Set E} (hK : Convex ℝ K) {x₀ : E} {r ε : ℝ}
    (hball : ball x₀ r ⊆ K) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hcover : ∀ x, ∃ p ∈ G, x ∈ cell C p) (hC : ∀ y ∈ C, ‖y‖ < ε * r) :
    AffineMap.homothety x₀ (1 - ε) '' K ⊆ ⋃ p ∈ G ∩ K, cell C p := by
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨p, hpG, hp⟩ := hcover (AffineMap.homothety x₀ (1 - ε) k)
  refine mem_iUnion₂.2 ⟨p, ⟨hpG, ?_⟩, hp⟩
  have hw : ‖p - AffineMap.homothety x₀ (1 - ε) k‖ < ε * r := by
    have := hC _ (mem_cell.1 hp)
    rwa [← norm_neg, neg_add, neg_neg, ← sub_eq_add_neg] at this
  have h := convex_comb_mem hK hball hk hε0 hε1 hw
  have he : (1 - ε) • k + ε • x₀ + (p - AffineMap.homothety x₀ (1 - ε) k) = p := by
    rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
    module
  rwa [he] at h

/-- Outer inclusion: the cell of a grid point of `K` lies in the dilation of `K` by `1 + ε`
about `x₀`. -/
lemma cell_subset_homothety_add {K C : Set E} (hK : Convex ℝ K) {x₀ : E} {r ε : ℝ}
    (hball : ball x₀ r ⊆ K) (hε0 : 0 < ε) (hC : ∀ y ∈ C, ‖y‖ < ε * r) {p : E} (hp : p ∈ K) :
    cell C p ⊆ AffineMap.homothety x₀ (1 + ε) '' K := by
  intro x hx
  set s : ℝ := (1 + ε)⁻¹ with hs_def
  have h1ε : (0 : ℝ) < 1 + ε := by linarith
  have hs0 : 0 < s := inv_pos.2 h1ε
  have hs : s + ε * s = 1 := by
    rw [hs_def, ← one_add_mul, mul_inv_cancel₀ h1ε.ne']
  have ha1 : ε * s ≤ 1 := by nlinarith
  have hw : ‖s • (x - p)‖ < ε * s * r := by
    have := hC _ (mem_cell.1 hx)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0, sub_eq_neg_add]
    calc s * ‖-p + x‖ < s * (ε * r) := mul_lt_mul_of_pos_left this hs0
      _ = ε * s * r := by ring
  have hk := convex_comb_mem hK hball hp (mul_pos hε0 hs0) ha1 hw
  refine ⟨x₀ + s • (x - x₀), ?_, ?_⟩
  · have he : (1 - ε * s) • p + (ε * s) • x₀ + s • (x - p) = x₀ + s • (x - x₀) := by
      linear_combination (norm := module) hs • (x₀ - p)
    rwa [he] at hk
  · rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, smul_smul,
      hs_def, mul_inv_cancel₀ h1ε.ne', one_smul, sub_add_cancel]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma measure_cell (C : Set E) (p : E) : μ (cell C p) = μ C := measure_preimage_add μ (-p) C

/-- Lower bound: `(1 - ε)^n μ(K) ≤ N μ(C)`, where `n = dim E` and `N = #(G ∩ K)`. -/
lemma lower_bound {K C G : Set E} (hK : Convex ℝ K) {x₀ : E} {r ε : ℝ}
    (hball : ball x₀ r ⊆ K) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hcover : ∀ x, ∃ p ∈ G, x ∈ cell C p) (hC : ∀ y ∈ C, ‖y‖ < ε * r) (hS : (G ∩ K).Finite) :
    ENNReal.ofReal ((1 - ε) ^ finrank ℝ E) * μ K ≤ hS.toFinset.card * μ C := by
  have h := Measure.addHaar_image_homothety μ x₀ (1 - ε) K
  rw [abs_of_nonneg (pow_nonneg (sub_nonneg.2 hε1) _)] at h
  rw [← h]
  calc μ (AffineMap.homothety x₀ (1 - ε) '' K) ≤ μ (⋃ p ∈ hS.toFinset, cell C p) := by
        apply measure_mono
        simpa only [Set.Finite.mem_toFinset] using
          homothety_sub_subset hK hball hε0 hε1 hcover hC
    _ ≤ ∑ p ∈ hS.toFinset, μ (cell C p) := measure_biUnion_finset_le _ _
    _ = hS.toFinset.card * μ C := by simp [measure_cell]

/-- Upper bound for every finite set `T` of grid points of `K`:
`#T μ(C) ≤ (1 + ε)^n μ(K)`. -/
lemma upper_bound_finset {K C G : Set E} (hK : Convex ℝ K) {x₀ : E} {r ε : ℝ}
    (hball : ball x₀ r ⊆ K) (hε0 : 0 < ε) (hC : ∀ y ∈ C, ‖y‖ < ε * r)
    (hCm : MeasurableSet C)
    (hdisj : ∀ p ∈ G, ∀ q ∈ G, ∀ x, x ∈ cell C p → x ∈ cell C q → p = q)
    (T : Finset E) (hT : ↑T ⊆ G ∩ K) :
    T.card * μ C ≤ ENNReal.ofReal ((1 + ε) ^ finrank ℝ E) * μ K := by
  have hpd : PairwiseDisjoint (↑T) (cell C) := fun p hp q hq hpq =>
    Set.disjoint_left.2 fun x hxp hxq => hpq (hdisj p (hT hp).1 q (hT hq).1 x hxp hxq)
  calc (T.card : ℝ≥0∞) * μ C = ∑ p ∈ T, μ (cell C p) := by simp [measure_cell]
    _ = μ (⋃ p ∈ T, cell C p) :=
        (measure_biUnion_finset hpd fun p _ => hCm.preimage (measurable_const_add (-p))).symm
    _ ≤ μ (AffineMap.homothety x₀ (1 + ε) '' K) :=
        measure_mono (iUnion₂_subset fun p hp =>
          cell_subset_homothety_add hK hball hε0 hC (hT hp).2)
    _ = ENNReal.ofReal ((1 + ε) ^ finrank ℝ E) * μ K := by
        rw [Measure.addHaar_image_homothety, abs_of_nonneg (pow_nonneg (by linarith) _)]

end Abstract

section Powers

/-- `(1 + ε)^n (1 - n ε) ≤ 1` for `ε ≥ 0`. -/
lemma one_add_pow_mul_one_sub_le {ε : ℝ} (hε : 0 ≤ ε) : ∀ n : ℕ, (1 + ε) ^ n * (1 - n * ε) ≤ 1
  | 0 => by simp
  | n + 1 => by
    have ih := one_add_pow_mul_one_sub_le hε n
    have hp : 0 ≤ (1 + ε) ^ n := by positivity
    have hq : 0 ≤ (1 + ε) ^ n * (((n : ℝ) + 1) * ε ^ 2) := by positivity
    push_cast
    rw [pow_succ]
    nlinarith

/-- `(1 + ε)^n ≤ 1 + 2 n ε` for `ε ≥ 0` and `n ε ≤ 1/2`. -/
lemma one_add_pow_le {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ} (hn : n * ε ≤ 1 / 2) :
    (1 + ε) ^ n ≤ 1 + 2 * n * ε := by
  have h := one_add_pow_mul_one_sub_le hε n
  have hp : 0 ≤ (1 + ε) ^ n := by positivity
  have hx : 0 ≤ (n : ℝ) * ε := by positivity
  have h1 : 0 ≤ (1 + ε) ^ n * ((n * ε) * (1 - 2 * (n * ε))) :=
    mul_nonneg hp (mul_nonneg hx (by linarith))
  have h2 := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ 1 + 2 * (n * ε))
  nlinarith

end Powers

section Grid

variable {D : ℕ} {γ : ℝ}

/-- The grid `γ ℤ^D` in `EuclideanSpace ℝ (Fin D)`. -/
def grid (D : ℕ) (γ : ℝ) : Set (EuclideanSpace ℝ (Fin D)) := {p | ∀ i, ∃ z : ℤ, p i = γ * z}

/-- The half-open cube `[0, γ)^D`. -/
def cube (D : ℕ) (γ : ℝ) : Set (EuclideanSpace ℝ (Fin D)) := {y | ∀ i, 0 ≤ y i ∧ y i < γ}

lemma cube_eq : cube D γ = WithLp.ofLp ⁻¹' (Set.univ.pi fun _ : Fin D => Ico (0 : ℝ) γ) := by
  ext y
  simp [cube, Set.mem_pi]

lemma measurableSet_cube : MeasurableSet (cube D γ) := by
  rw [cube_eq]
  exact (PiLp.volume_preserving_ofLp (Fin D)).measurable
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico)

lemma volume_cube : volume (cube D γ) = ENNReal.ofReal γ ^ D := by
  rw [cube_eq, (PiLp.volume_preserving_ofLp (Fin D)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  simp

/-- The volume of `EuclideanSpace ℝ (Fin D)` is the product Lebesgue measure on `Fin D → ℝ`:
for every set `K`, `vol(ofLp '' K) = vol(K)`. -/
lemma volume_ofLp_image (K : Set (EuclideanSpace ℝ (Fin D))) :
    volume (WithLp.ofLp '' K : Set (Fin D → ℝ)) = volume K := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin D)).measure_preimage_equiv (WithLp.ofLp '' K)
  rw [← h]
  congr 1
  exact Set.preimage_image_eq K (WithLp.ofLp_injective 2)

/-- Every point lies in the cell of some grid point (its coordinatewise floor). -/
lemma grid_cover (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin D)) :
    ∃ p ∈ grid D γ, x ∈ cell (cube D γ) p := by
  refine ⟨WithLp.toLp 2 (fun i => γ * ⌊x i / γ⌋), fun i => ⟨⌊x i / γ⌋, rfl⟩, fun i => ?_⟩
  simp only [PiLp.add_apply, PiLp.neg_apply]
  have h1 : (⌊x i / γ⌋ : ℝ) ≤ x i / γ := Int.floor_le _
  have h2 : x i / γ < ⌊x i / γ⌋ + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hγ] at h1
  rw [div_lt_iff₀ hγ] at h2
  constructor <;> nlinarith

/-- Two integers whose `γ`-windows `[γ a, γ a + γ)` share a point are equal. -/
lemma int_eq_of_window (hγ : 0 < γ) {t : ℝ} {a b : ℤ} (ha : γ * a ≤ t ∧ t < γ * a + γ)
    (hb : γ * b ≤ t ∧ t < γ * b + γ) : a = b := by
  have h1 : (a : ℝ) < b + 1 := lt_of_mul_lt_mul_left (by nlinarith) hγ.le
  have h2 : (b : ℝ) < a + 1 := lt_of_mul_lt_mul_left (by nlinarith) hγ.le
  have h1' : a < b + 1 := by exact_mod_cast h1
  have h2' : b < a + 1 := by exact_mod_cast h2
  omega

/-- The cells of distinct grid points are disjoint. -/
lemma grid_disj (hγ : 0 < γ) :
    ∀ p ∈ grid D γ, ∀ q ∈ grid D γ, ∀ x,
      x ∈ cell (cube D γ) p → x ∈ cell (cube D γ) q → p = q := by
  intro p hp q hq x hxp hxq
  ext i
  obtain ⟨a, ha⟩ := hp i
  obtain ⟨b, hb⟩ := hq i
  have hpi := hxp i
  have hqi := hxq i
  simp only [PiLp.add_apply, PiLp.neg_apply] at hpi hqi
  rw [ha] at hpi ⊢
  rw [hb] at hqi ⊢
  rw [int_eq_of_window hγ (t := x i) (a := a) (b := b) ⟨by linarith [hpi.1], by linarith [hpi.2]⟩
    ⟨by linarith [hqi.1], by linarith [hqi.2]⟩]

/-- Points of the cube `[0, γ)^D` have Euclidean norm `< γ √D` (for `D ≥ 1`). -/
lemma norm_lt_of_mem_cube (hD : 0 < D) (hγ : 0 < γ) {y : EuclideanSpace ℝ (Fin D)}
    (hy : y ∈ cube D γ) : ‖y‖ < γ * √(D : ℝ) := by
  have hne : (Finset.univ : Finset (Fin D)).Nonempty := ⟨⟨0, hD⟩, Finset.mem_univ _⟩
  have hsq : ‖y‖ ^ 2 < (γ * √(D : ℝ)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ i, y i ^ 2 < ∑ _i : Fin D, γ ^ 2 :=
          Finset.sum_lt_sum_of_nonempty hne fun i _ => by nlinarith [hy i]
      _ = γ ^ 2 * D := by simp [mul_comm]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

/-- Fact 4.6 of [HKMN23], sharp exponential form, in `ENNReal`.  Here `ε = γ √D / r`. -/
theorem grid_count_ennreal (hD : 0 < D) {K : Set (EuclideanSpace ℝ (Fin D))} (hK : Convex ℝ K)
    (hKb : Bornology.IsBounded K) {x₀ : EuclideanSpace ℝ (Fin D)} {r : ℝ} (hγ : 0 < γ)
    (hball : ball x₀ r ⊆ K) (hγr : γ * √(D : ℝ) ≤ r) :
    ∃ hS : (grid D γ ∩ K).Finite,
      ENNReal.ofReal ((1 - γ * √(D : ℝ) / r) ^ D) * volume K ≤
        hS.toFinset.card * ENNReal.ofReal γ ^ D ∧
      (hS.toFinset.card : ℝ≥0∞) * ENNReal.ofReal γ ^ D ≤
        ENNReal.ofReal ((1 + γ * √(D : ℝ) / r) ^ D) * volume K := by
  have hsD : 0 < √(D : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hD)
  have hδ : 0 < γ * √(D : ℝ) := mul_pos hγ hsD
  have hr : 0 < r := hδ.trans_le hγr
  set ε := γ * √(D : ℝ) / r with hε
  have hε0 : 0 < ε := div_pos hδ hr
  have hε1 : ε ≤ 1 := (div_le_one hr).2 hγr
  have hC : ∀ y ∈ cube D γ, ‖y‖ < ε * r := fun y hy => by
    rw [hε, div_mul_cancel₀ _ hr.ne']
    exact norm_lt_of_mem_cube hD hγ hy
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin D)) = D := finrank_euclideanSpace_fin
  have hup := upper_bound_finset volume hK hball hε0 hC measurableSet_cube (grid_disj hγ)
  rw [hfin, volume_cube] at hup
  have hS : (grid D γ ∩ K).Finite :=
    finite_of_card_mul_le (pow_ne_zero _ (ENNReal.ofReal_pos.2 hγ).ne')
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKb.measure_lt_top.ne) hup
  refine ⟨hS, ?_, hup hS.toFinset (by simp)⟩
  have hlow := lower_bound volume hK hball hε0 hε1 (grid_cover hγ) hC hS
  rwa [hfin, volume_cube] at hlow

/-- Fact 4.6 of [HKMN23], sharp exponential form, with `N = #(γℤ^D ∩ K)` and real volume:
`(1 - γ√D/r)^D vol(K) ≤ N γ^D ≤ (1 + γ√D/r)^D vol(K)` whenever `γ√D ≤ r`. -/
theorem grid_count_sharp (hD : 0 < D) {K : Set (EuclideanSpace ℝ (Fin D))} (hK : Convex ℝ K)
    (hKb : Bornology.IsBounded K) {x₀ : EuclideanSpace ℝ (Fin D)} {r : ℝ} (hγ : 0 < γ)
    (hball : ball x₀ r ⊆ K) (hγr : γ * √(D : ℝ) ≤ r) :
    (grid D γ ∩ K).Finite ∧
      (1 - γ * √(D : ℝ) / r) ^ D * (volume K).toReal ≤ (grid D γ ∩ K).ncard * γ ^ D ∧
      ((grid D γ ∩ K).ncard : ℝ) * γ ^ D ≤ (1 + γ * √(D : ℝ) / r) ^ D * (volume K).toReal := by
  obtain ⟨hS, hlow, hup⟩ := grid_count_ennreal hD hK hKb hγ hball hγr
  have hr : 0 < r := (mul_pos hγ (Real.sqrt_pos.2 (by exact_mod_cast hD))).trans_le hγr
  have hε1 : γ * √(D : ℝ) / r ≤ 1 := (div_le_one hr).2 hγr
  have hε0 : 0 ≤ γ * √(D : ℝ) / r := by positivity
  have hKt : volume K ≠ ∞ := hKb.measure_lt_top.ne
  refine ⟨hS, ?_, ?_⟩
  · have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) hlow
    rw [Set.ncard_eq_toFinset_card _ hS]
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hγ.le,
      ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.2 hε1) D)] using h
  · have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKt) hup
    rw [Set.ncard_eq_toFinset_card _ hS]
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hγ.le,
      ENNReal.toReal_ofReal (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + γ * √(D : ℝ) / r) D)]
      using h

/-- **Fact 4.6 of [HKMN23]** (`fact:hkmn-grid`).  Let `K ⊆ ℝ^D` (`D ≥ 1`) be a bounded
convex set containing an open ball of radius `r`, and let `0 < γ ≤ r / (2 D³)`.  Then
`N = #(γℤ^D ∩ K)` is finite and
`(1 - γ D² / r) vol(K) / γ^D ≤ N ≤ (1 + 2 γ D² / r) vol(K) / γ^D`. -/
theorem grid_count (hD : 0 < D) {K : Set (EuclideanSpace ℝ (Fin D))} (hK : Convex ℝ K)
    (hKb : Bornology.IsBounded K) {x₀ : EuclideanSpace ℝ (Fin D)} {r : ℝ} (hγ : 0 < γ)
    (hball : ball x₀ r ⊆ K) (hγr : 2 * (D : ℝ) ^ 3 * γ ≤ r) :
    (grid D γ ∩ K).Finite ∧
      (1 - γ * D ^ 2 / r) * (volume K).toReal / γ ^ D ≤ (grid D γ ∩ K).ncard ∧
      ((grid D γ ∩ K).ncard : ℝ) ≤ (1 + 2 * γ * D ^ 2 / r) * (volume K).toReal / γ ^ D := by
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hsD : √(D : ℝ) ≤ D := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hr : 0 < r := by
    have : 0 < 2 * (D : ℝ) ^ 3 * γ := by positivity
    linarith
  -- `γ D √D ≤ γ D² ≤ r / 2`
  have hD2 : γ * D * √(D : ℝ) ≤ γ * D ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsD (by positivity : (0 : ℝ) ≤ γ * D)
    nlinarith
  have hD3 : γ * (D : ℝ) ^ 2 ≤ r / 2 := by
    have : γ * (D : ℝ) ^ 2 ≤ γ * D ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD1 (by norm_num)) hγ.le
    linarith
  have hγr' : γ * √(D : ℝ) ≤ r := by
    have : γ * √(D : ℝ) ≤ γ * D * √(D : ℝ) := by
      have h0 : 0 ≤ γ * √(D : ℝ) := by positivity
      nlinarith
    linarith
  obtain ⟨hS, hlow, hup⟩ := grid_count_sharp hD hK hKb hγ hball hγr'
  set ε := γ * √(D : ℝ) / r with hε
  have hε0 : 0 ≤ ε := by positivity
  have hDε : (D : ℝ) * ε ≤ γ * D ^ 2 / r := by
    rw [hε, mul_div_assoc', div_le_div_iff_of_pos_right hr]
    linarith
  have hDε2 : (D : ℝ) * ε ≤ 1 / 2 := by
    have : γ * (D : ℝ) ^ 2 / r ≤ 1 / 2 := by
      rw [div_le_iff₀ hr]
      linarith
    linarith
  have hvol : 0 ≤ (volume K).toReal := ENNReal.toReal_nonneg
  have hγD : 0 < γ ^ D := pow_pos hγ D
  refine ⟨hS, ?_, ?_⟩
  · -- Bernoulli: `1 - D ε ≤ (1 - ε)^D`.
    have hεD : ε ≤ D * ε := le_mul_of_one_le_left hε0 hD1
    have hb : 1 + (D : ℝ) * (-ε) ≤ (1 + -ε) ^ D :=
      one_add_mul_le_pow (by linarith) D
    have hlin : 1 - γ * D ^ 2 / r ≤ (1 - ε) ^ D := by
      rw [← sub_eq_add_neg] at hb
      linarith
    rw [div_le_iff₀ hγD]
    exact (mul_le_mul_of_nonneg_right hlin hvol).trans hlow
  · have hlin : (1 + ε) ^ D ≤ 1 + 2 * γ * D ^ 2 / r := by
      have := one_add_pow_le hε0 hDε2
      have h2 : 2 * (D : ℝ) * ε ≤ 2 * γ * D ^ 2 / r := by
        rw [mul_assoc 2 γ, mul_div_assoc]
        linarith
      linarith
    rw [le_div_iff₀ hγD]
    exact hup.trans (mul_le_mul_of_nonneg_right hlin hvol)

end Grid

end SparseMean.Bit.GridCount
