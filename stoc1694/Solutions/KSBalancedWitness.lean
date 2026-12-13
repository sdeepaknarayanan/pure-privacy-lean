import Solutions.KSEquivariance
import Solutions.KSSBMSymmetry
import Solutions.KSSBMTools
import Solutions.KSSBMHybrid
import Solutions.KSBalancing

set_option autoImplicit false

/-!
# Lemma 8.8, first part: the walk witness under every balanced labelling

Source: STOC 2027 submission 1694, Lemma 8.8 and (8.15), printed pp.68-69.

Lemma 8.6 gives the walk witness `σᵀ W_G H_G W_G σ / n ≥ α_w` with probability
tending to one under UNIFORMLY RANDOM labels. This file transfers it to every
BALANCED labelling, with `α_w / 2` in place of `α_w`.

The argument, for a matrix-valued map `F` of graphs with the row, column and
edge-sensitivity bounds of Lemma 8.7 and with permutation equivariance:

1. Chebyshev and averaging give one labelling `σ₀` with imbalance at most
   `4 √n` at which the witness has probability at least `1 / 2`.
2. The upper tail of Lemma 8.4 then bounds the MEAN of the witness at `σ₀`
   from below by `α_w - τ`.
3. Flipping at most `2 √n` labels of `σ₀` gives a balanced `τ₀`. The mean moves
   by `O(1 / √n)`: the quadratic form by the row and column bounds, the law of
   the graph by the hybrid bound over the edges.
4. All balanced labellings have the same mean, by equivariance.
5. The lower tail of Lemma 8.4 at the balanced labelling finishes the proof.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators
open PurePrivacy1694.KSMain

namespace PurePrivacy1694.KSCert

variable {n : ℕ}

/-! ## Deterministic facts about the signed quadratic form -/

private theorem abs_sign_one (b : Bool) : |sign b| = 1 := by
  cases b <;> simp [sign]

private theorem abs_sign_sub_sign (a b : Bool) :
    |sign a - sign b| = if a ≠ b then 2 else 0 := by
  cases a <;> cases b <;> norm_num [sign]

/-- `|σᵀ M σ| ≤ ‖M‖_{1,1}`. -/
private theorem abs_signQuadForm_le (M : Matrix (Fin n) (Fin n) ℝ) (y : Label n) :
    |signQuadForm M y| ≤ l1 M := by
  unfold signQuadForm l1
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul, abs_sign_one, abs_sign_one, one_mul, mul_one]

private theorem signQuadForm_sub (M N : Matrix (Fin n) (Fin n) ℝ) (y : Label n) :
    signQuadForm (M - N) y = signQuadForm M y - signQuadForm N y := by
  unfold signQuadForm
  simp only [Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

/-- (F1) The normalized quadratic form has edge sensitivity `L / n`. -/
private theorem witness_sens {F : Graph n → Matrix (Fin n) (Fin n) ℝ} {K L : ℝ}
    (hF : LocalBounds F K L) (y : Label n) (G G' : Graph n) (h : EdgeAdjacent G G') :
    |(1 / (n : ℝ)) * signQuadForm (F G) y - (1 / (n : ℝ)) * signQuadForm (F G') y| ≤ L / n := by
  have h0 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have hL : L / n = 1 / (n : ℝ) * L := by ring
  rw [← mul_sub, ← signQuadForm_sub, abs_mul, abs_of_nonneg h0, hL]
  exact mul_le_mul_of_nonneg_left ((abs_signQuadForm_le _ y).trans (hF.sens G G' h)) h0

/-- (F2) Changing `k` labels changes the quadratic form by at most `4 K k`. -/
private theorem signQuadForm_label_sub_le {M : Matrix (Fin n) (Fin n) ℝ} {K : ℝ}
    (hrow : ∀ i, ∑ j, |M i j| ≤ K) (hcol : ∀ j, ∑ i, |M i j| ≤ K) (y y' : Label n) :
    |signQuadForm M y - signQuadForm M y'| ≤
      4 * K * ((Finset.univ.filter fun i => y i ≠ y' i).card : ℝ) := by
  have hδ : ∑ i, |sign (y i) - sign (y' i)| =
      2 * ((Finset.univ.filter fun i => y i ≠ y' i).card : ℝ) := by
    simp only [abs_sign_sub_sign]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  have hsplit : signQuadForm M y - signQuadForm M y' =
      ∑ i, ∑ j, (sign (y i) - sign (y' i)) * M i j * sign (y j) +
      ∑ i, ∑ j, sign (y' i) * M i j * (sign (y j) - sign (y' j)) := by
    unfold signQuadForm
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h1 : |∑ i, ∑ j, (sign (y i) - sign (y' i)) * M i j * sign (y j)| ≤
      K * ∑ i, |sign (y i) - sign (y' i)| := by
    calc |∑ i, ∑ j, (sign (y i) - sign (y' i)) * M i j * sign (y j)|
        ≤ ∑ i, ∑ j, |sign (y i) - sign (y' i)| * |M i j| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul, abs_mul, abs_sign_one, mul_one]
      _ = ∑ i, |sign (y i) - sign (y' i)| * ∑ j, |M i j| := by
          simp only [Finset.mul_sum]
      _ ≤ ∑ i, |sign (y i) - sign (y' i)| * K :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (abs_nonneg _)
      _ = K * ∑ i, |sign (y i) - sign (y' i)| := by
          rw [← Finset.sum_mul, mul_comm]
  have h2 : |∑ i, ∑ j, sign (y' i) * M i j * (sign (y j) - sign (y' j))| ≤
      K * ∑ j, |sign (y j) - sign (y' j)| := by
    calc |∑ i, ∑ j, sign (y' i) * M i j * (sign (y j) - sign (y' j))|
        ≤ ∑ i, ∑ j, |M i j| * |sign (y j) - sign (y' j)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul, abs_mul, abs_sign_one, one_mul]
      _ = ∑ j, (∑ i, |M i j|) * |sign (y j) - sign (y' j)| := by
          rw [Finset.sum_comm]
          simp only [Finset.sum_mul]
      _ ≤ ∑ j, K * |sign (y j) - sign (y' j)| :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j) (abs_nonneg _)
      _ = K * ∑ j, |sign (y j) - sign (y' j)| := by
          rw [Finset.mul_sum]
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [hδ] at h1 h2
  linarith

/-! ## Invariance of the mean over balanced labellings -/

/-- (F3) For an equivariant `F`, all balanced labellings give the same mean. -/
private theorem integral_witness_balanced (d γ : ℝ) {F : Graph n → Matrix (Fin n) (Fin n) ℝ}
    (hEq : MatEquivariant F) {x y : Label n} (hx : PurePrivacy1694.KSMain.Balanced x)
    (hy : PurePrivacy1694.KSMain.Balanced y) :
    ∫ G, (1 / (n : ℝ)) * signQuadForm (F G) y ∂sbmMeasure d γ y =
      ∫ G, (1 / (n : ℝ)) * signQuadForm (F G) x ∂sbmMeasure d γ x := by
  obtain ⟨π, rfl⟩ := exists_perm_of_balanced hx hy
  have hmap := sbmMeasure_map_relabel d γ x π.symm
  rw [Equiv.symm_symm] at hmap
  rw [← hmap, integral_map (measurable_of_finite _).aemeasurable
    (measurable_of_finite _).aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun G => ?_)
  have hcomp : (x ∘ π) ∘ π.symm = x := by
    funext i
    simp
  show (1 / (n : ℝ)) * signQuadForm (F (relabel π.symm G)) (x ∘ π) =
    (1 / (n : ℝ)) * signQuadForm (F G) x
  rw [signQuadForm_relabel hEq π.symm G (x ∘ π), hcomp]

/-! ## A labelling with small imbalance and a likely witness -/

/-- Averaging against Chebyshev: if the average of `a ≤ 1` over all labellings is
at least `7 / 8`, some labelling with squared imbalance at most `16 n` has
`a ≥ 1 / 2`. -/
private theorem exists_good_label (a : Label n → ℝ) (ha : ∀ σ, a σ ≤ 1)
    (hA : 7 / 8 ≤ (1 / (2 : ℝ) ^ n) * ∑ σ, a σ) :
    ∃ σ₀ : Label n, 1 / 2 ≤ a σ₀ ∧ (∑ i, sign (σ₀ i)) ^ 2 ≤ 16 * n := by
  by_contra hcon
  have hpt : ∀ σ : Label n, a σ ≤
      1 / 2 + 1 / 2 * (if 16 * (n : ℝ) < (∑ i, sign (σ i)) ^ 2 then (1 : ℝ) else 0) := by
    intro σ
    split_ifs with h
    · linarith [ha σ]
    · by_contra h'
      have h'' := not_le.mp h'
      exact hcon ⟨σ, by linarith, not_lt.mp h⟩
  have hsum : ∑ σ, a σ ≤ ∑ σ : Label n,
      (1 / 2 + 1 / 2 * (if 16 * (n : ℝ) < (∑ i, sign (σ i)) ^ 2 then (1 : ℝ) else 0)) :=
    Finset.sum_le_sum fun σ _ => hpt σ
  have hcard := card_imbalanced_le n (C := 16) (by norm_num)
  have hcardL : (Fintype.card (Label n) : ℝ) = 2 ^ n := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rfl
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.sum_boole,
    Finset.card_univ, nsmul_eq_mul, hcardL] at hsum
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h3 : 7 / 8 * (2 : ℝ) ^ n ≤ ∑ σ, a σ := by
    have := mul_le_mul_of_nonneg_left hA h2.le
    rw [← mul_assoc, mul_one_div_cancel h2.ne', one_mul] at this
    linarith
  linarith

/-! ## The mean at one labelling, and its change under relabelling -/

/-- If the event `α ≤ f` has probability at least `1 / 2` and the upper tail at
distance `τ` has probability below `1 / 2`, then the mean exceeds `α - τ`. -/
private theorem mean_gt_of_half (hn : 0 < n) {d γ : ℝ} (hd : 0 < d)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (σ : Label n) (hsize : d * (1 + γ) ≤ n) (f : Graph n → ℝ)
    {Λ τ α : ℝ} (hΛ : 0 < Λ) (hτ : 0 < τ)
    (hf : ∀ G G' : Graph n, EdgeAdjacent G G' → |f G - f G'| ≤ Λ / n)
    (hhalf : 1 / 2 ≤ (sbmMeasure d γ σ).real {G | α ≤ f G})
    (hexp : Real.exp (-(n : ℝ) * τ ^ 2 / (2 * (d * Λ ^ 2 + Λ * τ / 3))) < 1 / 2) :
    α - τ < ∫ G, f G ∂sbmMeasure d γ σ := by
  by_contra hcon
  have hcon' := not_lt.mp hcon
  have hsub : {G | α ≤ f G} ⊆ {G | (∫ G', f G' ∂sbmMeasure d γ σ) + τ ≤ f G} := by
    intro G hG
    have hG' : α ≤ f G := hG
    show (∫ G', f G' ∂sbmMeasure d γ σ) + τ ≤ f G
    linarith
  have h1 := measureReal_mono (μ := sbmMeasure d γ σ) hsub
  have h2 := sbm_upper_tail hn hd hγ σ hsize f hΛ hτ hf
  linarith

/-- The means at two labellings that differ in `k` coordinates differ by at
most `(4 K + 2 d γ L) k / n`. -/
private theorem mean_sub_le (hn : 0 < n) {d γ : ℝ} (hd : 0 ≤ d) (hγ : 0 ≤ γ)
    {F : Graph n → Matrix (Fin n) (Fin n) ℝ} {K L : ℝ} (hF : LocalBounds F K L)
    (σ τ : Label n) :
    |(∫ G, (1 / (n : ℝ)) * signQuadForm (F G) σ ∂sbmMeasure d γ σ) -
        ∫ G, (1 / (n : ℝ)) * signQuadForm (F G) τ ∂sbmMeasure d γ τ| ≤
      (4 * K + 2 * d * γ * L) * ((Finset.univ.filter fun i => σ i ≠ τ i).card : ℝ) / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have h1 : |(∫ G, (1 / (n : ℝ)) * signQuadForm (F G) σ ∂sbmMeasure d γ σ) -
      ∫ G, (1 / (n : ℝ)) * signQuadForm (F G) τ ∂sbmMeasure d γ σ| ≤
      1 / (n : ℝ) * (4 * K * ((Finset.univ.filter fun i => σ i ≠ τ i).card : ℝ)) := by
    rw [← integral_sub Integrable.of_finite Integrable.of_finite]
    have hb := norm_integral_le_of_norm_le_const (μ := sbmMeasure d γ σ)
      (C := 1 / (n : ℝ) * (4 * K * ((Finset.univ.filter fun i => σ i ≠ τ i).card : ℝ)))
      (f := fun G => (1 / (n : ℝ)) * signQuadForm (F G) σ - (1 / (n : ℝ)) * signQuadForm (F G) τ)
      (Filter.Eventually.of_forall fun G => by
        rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg h0]
        exact mul_le_mul_of_nonneg_left
          (signQuadForm_label_sub_le (hF.row G) (hF.col G) σ τ) h0)
    rw [Real.norm_eq_abs, probReal_univ, mul_one] at hb
    exact hb
  have hc : (0 : ℝ) ≤ L / n := div_nonneg hF.L_nonneg hnR.le
  have h2 : |(∫ G, (1 / (n : ℝ)) * signQuadForm (F G) τ ∂sbmMeasure d γ σ) -
      ∫ G, (1 / (n : ℝ)) * signQuadForm (F G) τ ∂sbmMeasure d γ τ| ≤
      L / n * (2 * d * γ * ((Finset.univ.filter fun i => σ i ≠ τ i).card : ℝ)) := by
    refine (sbm_integral_sub_le d γ σ τ _ hc (witness_sens hF τ)).trans ?_
    exact mul_le_mul_of_nonneg_left (sum_abs_edgeProb_sub_le hn hd hγ σ τ _ le_rfl) hc
  refine (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  ring

/-! ## One fixed size -/

/-- The transfer at one size `n`, with all the largeness conditions on `n`
written as hypotheses. -/
private theorem balanced_witness_fixed (hn : 0 < n) (heven : Even n) {d γ : ℝ} (hd : 0 < d)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (hsize : d * (1 + γ) ≤ n)
    {F : Graph n → Matrix (Fin n) (Fin n) ℝ} {K L : ℝ} (hF : LocalBounds F K L)
    (hEq : MatEquivariant F) {αw ε : ℝ} (hαw : 0 < αw)
    (hA : 7 / 8 ≤ (1 / (2 : ℝ) ^ n) * ∑ σ : Label n,
      (sbmMeasure d γ σ).real {G | αw ≤ (1 / (n : ℝ)) * signQuadForm (F G) σ})
    (hexp : Real.exp (-(n : ℝ) * (αw / 8) ^ 2 /
      (2 * (d * (L + 1) ^ 2 + (L + 1) * (αw / 8) / 3))) < 1 / 2)
    (hexpε : Real.exp (-(n : ℝ) * (αw / 8) ^ 2 /
      (2 * (d * (L + 1) ^ 2 + (L + 1) * (αw / 8) / 3))) ≤ ε)
    (hsqrt : (8 * K + 4 * d * γ * L) / Real.sqrt n ≤ αw / 4)
    (x : Label n) (hx : PurePrivacy1694.KSMain.Balanced x) :
    1 - ε ≤ (sbmMeasure d γ x).real {G | αw / 2 ≤ (1 / (n : ℝ)) * signQuadForm (F G) x} := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
  have hτ : 0 < αw / 8 := by positivity
  have hΛ : 0 < L + 1 := by linarith [hF.L_nonneg]
  have hsens : ∀ (y : Label n) (G G' : Graph n), EdgeAdjacent G G' →
      |(1 / (n : ℝ)) * signQuadForm (F G) y - (1 / (n : ℝ)) * signQuadForm (F G') y| ≤
        (L + 1) / n := by
    intro y G G' h
    refine (witness_sens hF y G G' h).trans ?_
    exact div_le_div_of_nonneg_right (by linarith) hnR.le
  -- A labelling with imbalance at most `4 √n` and a likely witness.
  obtain ⟨σ₀, hhalf, himb⟩ := exists_good_label
    (fun σ : Label n =>
      (sbmMeasure d γ σ).real {G | αw ≤ (1 / (n : ℝ)) * signQuadForm (F G) σ})
    (fun σ => measureReal_le_one) hA
  have habs : |∑ i, sign (σ₀ i)| ≤ 4 * Real.sqrt n := by
    have h := Real.abs_le_sqrt himb
    have h16 : Real.sqrt (16 * (n : ℝ)) = 4 * Real.sqrt n := by
      rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rwa [h16] at h
  -- Its mean is large.
  have hm0 := mean_gt_of_half hn hd hγ σ₀ hsize
    (fun G => (1 / (n : ℝ)) * signQuadForm (F G) σ₀) hΛ hτ (hsens σ₀) hhalf hexp
  -- Balance it.
  obtain ⟨τ₀, hτ₀, hk⟩ := exists_balanced_near heven σ₀
  have hk' : ((Finset.univ.filter fun i => σ₀ i ≠ τ₀ i).card : ℝ) ≤ 2 * Real.sqrt n := by
    linarith
  have hC : 0 ≤ 4 * K + 2 * d * γ * L := by
    have h1 := hF.C_nonneg
    have h2 := hF.L_nonneg
    have h3 := hγ.1
    positivity
  have hcmp : |(∫ G, (1 / (n : ℝ)) * signQuadForm (F G) σ₀ ∂sbmMeasure d γ σ₀) -
      ∫ G, (1 / (n : ℝ)) * signQuadForm (F G) τ₀ ∂sbmMeasure d γ τ₀| ≤
      (8 * K + 4 * d * γ * L) / Real.sqrt n := by
    refine (mean_sub_le hn hd.le hγ.1 hF σ₀ τ₀).trans ?_
    rw [div_le_div_iff₀ hnR hsq]
    have hnn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnR.le
    calc (4 * K + 2 * d * γ * L) * ((Finset.univ.filter fun i => σ₀ i ≠ τ₀ i).card : ℝ) *
          Real.sqrt n
        ≤ (4 * K + 2 * d * γ * L) * (2 * Real.sqrt n) * Real.sqrt n := by
          gcongr
      _ = (8 * K + 4 * d * γ * L) * (Real.sqrt n * Real.sqrt n) := by ring
      _ = (8 * K + 4 * d * γ * L) * n := by rw [hnn]
  -- Transfer to `x`.
  have hinv := integral_witness_balanced d γ hEq hτ₀ hx
  have hmx : αw - αw / 8 - αw / 4 <
      ∫ G, (1 / (n : ℝ)) * signQuadForm (F G) x ∂sbmMeasure d γ x := by
    have h1 := (abs_le.mp hcmp).2
    rw [hinv]
    linarith
  -- The lower tail at `x`.
  have htail := sbm_lower_tail hn hd hγ x hsize
    (fun G => (1 / (n : ℝ)) * signQuadForm (F G) x) hΛ hτ (hsens x)
  have hsub : {G | (1 / (n : ℝ)) * signQuadForm (F G) x ≤
      (∫ G', (1 / (n : ℝ)) * signQuadForm (F G') x ∂sbmMeasure d γ x) - αw / 8}ᶜ ⊆
      {G | αw / 2 ≤ (1 / (n : ℝ)) * signQuadForm (F G) x} := by
    intro G hG
    have hG' : ¬ ((1 / (n : ℝ)) * signQuadForm (F G) x ≤
      (∫ G', (1 / (n : ℝ)) * signQuadForm (F G') x ∂sbmMeasure d γ x) - αw / 8) := hG
    show αw / 2 ≤ (1 / (n : ℝ)) * signQuadForm (F G) x
    linarith
  have hmono := measureReal_mono (μ := sbmMeasure d γ x) hsub
  rw [probReal_compl_eq_one_sub (Set.toFinite _).measurableSet] at hmono
  linarith

/-! ## All large sizes -/

/-- The transfer for a family `F` with constants independent of `n`. -/
private theorem balanced_witness_aux {d γ : ℝ} (hd : 0 < d) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (F : ∀ n : ℕ, Graph n → Matrix (Fin n) (Fin n) ℝ) {K L : ℝ}
    (hF : ∀ n, LocalBounds (F n) K L) (hEq : ∀ n, MatEquivariant (F n))
    {αw : ℝ} (hαw : 0 < αw)
    (hrand : Filter.Tendsto
      (fun n : ℕ => eventProb (randomLabelSBM d γ n)
        {p : Label n × Graph n | αw ≤ (1 / (n : ℝ)) * signQuadForm (F n p.2) p.1})
      Filter.atTop (nhds 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ∀ x : Label n, PurePrivacy1694.KSMain.Balanced x →
      1 - ε ≤ (sbmMeasure d γ x).real
        {G | αw / 2 ≤ (1 / (n : ℝ)) * signQuadForm (F n G) x} := by
  have hL : 0 ≤ L := (hF 0).L_nonneg
  have hc : 0 < (αw / 8) ^ 2 / (2 * (d * (L + 1) ^ 2 + (L + 1) * (αw / 8) / 3)) := by
    positivity
  have hexp_t : Filter.Tendsto
      (fun n : ℕ => Real.exp (-(n : ℝ) * (αw / 8) ^ 2 /
        (2 * (d * (L + 1) ^ 2 + (L + 1) * (αw / 8) / 3))))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto
        (fun n : ℕ => (αw / 8) ^ 2 / (2 * (d * (L + 1) ^ 2 + (L + 1) * (αw / 8) / 3)) * (n : ℝ))
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).congr fun n => ?_
    simp only [Function.comp_apply]
    congr 1
    ring
  have hsqrt_t : Filter.Tendsto (fun n : ℕ => (8 * K + 4 * d * γ * L) / Real.sqrt n)
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have e1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  have e2 : ∀ᶠ n : ℕ in Filter.atTop, d * (1 + γ) ≤ n :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have e3 := hrand.eventually (lt_mem_nhds (show (7 / 8 : ℝ) < 1 by norm_num))
  have e4 := hexp_t.eventually (gt_mem_nhds (show (0 : ℝ) < min (1 / 2) ε by positivity))
  have e5 := hsqrt_t.eventually (gt_mem_nhds (show (0 : ℝ) < αw / 4 by positivity))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (e1.and (e2.and (e3.and (e4.and e5))))
  refine ⟨N, fun n hn heven x hx => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hN n hn
  rw [eventProb_randomLabelSBM] at h3
  exact balanced_witness_fixed (by omega) heven hd hγ h2 (hF n) (hEq n) hαw h3.le
    (h4.trans_le (min_le_left _ _)) (h4.le.trans (min_le_right _ _)) h5.le x hx

/-- Lemma 8.8, first part (8.15): a walk witness of size `α_w` under uniformly
random labels gives a walk witness of size `α_w / 2` under every balanced
labelling, with probability at least `1 - ε` for all large even `n`. -/
theorem balanced_witness {d γ : ℝ} (hd : 0 < d) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (B ℓ : ℕ) (t αw : ℝ) (hαw : 0 < αw)
    (hrand : Filter.Tendsto
      (fun n : ℕ => eventProb (randomLabelSBM d γ n)
        {p : Label n × Graph n |
          αw ≤ (1 / (n : ℝ)) *
            signQuadForm
              (walkMatrix B ℓ p.2 * filteredBetheHessian B t p.2 * walkMatrix B ℓ p.2) p.1})
      Filter.atTop (nhds 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ∀ x : Label n, PurePrivacy1694.KSMain.Balanced x →
      1 - ε ≤ (sbmMeasure d γ x).real
        {G | αw / 2 ≤ (1 / (n : ℝ)) *
          signQuadForm
            (walkMatrix B ℓ G * filteredBetheHessian B t G * walkMatrix B ℓ G) x} :=
  balanced_witness_aux hd hγ
    (fun _ G => walkMatrix B ℓ G * filteredBetheHessian B t G * walkMatrix B ℓ G)
    (fun _ => ((walkMatrix_localBounds B ℓ (truncAdjMatrix_localBounds B)).mul
      (filteredBetheHessian_localBounds B t)).mul
      (walkMatrix_localBounds B ℓ (truncAdjMatrix_localBounds B)))
    (fun _ => walkWitness_equivariant B ℓ t) hαw hrand hε

end PurePrivacy1694.KSCert
