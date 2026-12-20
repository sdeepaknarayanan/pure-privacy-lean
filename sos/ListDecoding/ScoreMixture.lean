module

public import ListDecoding.Statement

/-!
# The finite score mixture

Theorem A69 (`app:formal:listdecoding`) writes the discretized certificate-score density as a
positive mixture over the accepted grids of its threshold oracles. This file proves the
telescoping and multiplicative error bounds for that mixture.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace ListDecoding.ScoreMixture

/-- Lower and upper bounds with logarithmic errors `a` and `b`. -/
def ExpBounds (a b actual target : ℝ) : Prop :=
  Real.exp (-a) * target ≤ actual ∧ actual ≤ Real.exp b * target

namespace ExpBounds

theorem trans {a b c d x y z : ℝ} (hxy : ExpBounds a b x y)
    (hyz : ExpBounds c d y z) : ExpBounds (a + c) (b + d) x z := by
  constructor
  · rw [neg_add, Real.exp_add, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hyz.1 (Real.exp_nonneg _)).trans hxy.1
  · rw [Real.exp_add, mul_assoc]
    exact hxy.2.trans (mul_le_mul_of_nonneg_left hyz.2 (Real.exp_nonneg _))

theorem mul {a b c d x y u v : ℝ} (hxy : ExpBounds a b x y)
    (huv : ExpBounds c d u v) (hy : 0 ≤ y) (hv : 0 ≤ v) :
    ExpBounds (a + c) (b + d) (x * u) (y * v) := by
  have hx : 0 ≤ x := (mul_nonneg (Real.exp_nonneg _) hy).trans hxy.1
  have hu : 0 ≤ u := (mul_nonneg (Real.exp_nonneg _) hv).trans huv.1
  constructor
  · rw [neg_add, Real.exp_add, mul_mul_mul_comm]
    exact mul_le_mul hxy.1 huv.1 (mul_nonneg (Real.exp_nonneg _) hv) hx
  · rw [Real.exp_add, mul_mul_mul_comm]
    exact mul_le_mul hxy.2 huv.2 hu (mul_nonneg (Real.exp_nonneg _) hy)

theorem sum {ι : Type*} {s : Finset ι} {a b : ℝ} {x y : ι → ℝ}
    (h : ∀ i ∈ s, ExpBounds a b (x i) (y i)) :
    ExpBounds a b (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  constructor
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => (h i hi).1
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => (h i hi).2

theorem div {a b c d x y u v : ℝ} (hxy : ExpBounds a b x y)
    (huv : ExpBounds c d u v) (hy : 0 ≤ y) (hv : 0 < v) :
    ExpBounds (a + d) (b + c) (x / u) (y / v) := by
  have hu : 0 < u := (mul_pos (Real.exp_pos _) hv).trans_le huv.1
  have hrecip : ExpBounds d c u⁻¹ v⁻¹ := by
    constructor
    · simpa only [mul_inv, ← Real.exp_neg] using inv_anti₀ hu huv.2
    · simpa only [mul_inv, ← Real.exp_neg, neg_neg] using
        inv_anti₀ (mul_pos (Real.exp_pos _) hv) huv.1
  simpa only [div_eq_mul_inv] using hxy.mul hrecip hy (inv_nonneg.mpr hv.le)

theorem mono {a b c d x y : ℝ} (h : ExpBounds a b x y) (hy : 0 ≤ y)
    (hac : a ≤ c) (hbd : b ≤ d) : ExpBounds c d x y := by
  exact ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hac)) hy).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hbd) hy)⟩

end ExpBounds

/-- The differences in A69's mixture, including its final coefficient. -/
def tailCoefficient (f : ℕ → ℝ) (last j : ℕ) : ℝ :=
  if j < last then f j - f (j + 1) else f last

private theorem sum_consecutive_differences (f : ℕ → ℝ) {first last : ℕ}
    (h : first ≤ last) :
    ∑ j ∈ Finset.Ico first last, (f j - f (j + 1)) = f first - f last := by
  induction last, h using Nat.le_induction with
  | base => simp
  | succ last h ih =>
    rw [Finset.sum_Ico_succ_top h, ih]
    ring

/-- For a point first accepted at `first`, the tail of the mixture has its target mass. -/
theorem sum_tailCoefficient (f : ℕ → ℝ) {first last : ℕ} (h : first ≤ last) :
    ∑ j ∈ Finset.Ico first (last + 1), tailCoefficient f last j = f first := by
  rw [Finset.sum_Ico_succ_top h]
  have heq : (∑ j ∈ Finset.Ico first last, tailCoefficient f last j) =
      ∑ j ∈ Finset.Ico first last, (f j - f (j + 1)) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [tailCoefficient, ite_eq_left (Finset.mem_Ico.mp hj).2]
  rw [heq, sum_consecutive_differences f h, tailCoefficient, ite_eq_right (lt_irrefl last)]
  ring

/-- Express the telescoping identity using the oracle's indicator on all thresholds. -/
theorem sum_accepted_tail (f : ℕ → ℝ) (accept : ℕ → Prop) [DecidablePred accept]
    {first last : ℕ} (h : first ≤ last)
    (haccept : ∀ j < last + 1, accept j ↔ first ≤ j) :
    ∑ j ∈ Finset.range (last + 1), (if accept j then tailCoefficient f last j else 0) =
      f first := by
  rw [← Finset.sum_filter]
  have hset : (Finset.range (last + 1)).filter accept = Finset.Ico first (last + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    exact ⟨fun ⟨hj, ha⟩ => ⟨(haccept j hj).1 ha, hj⟩,
      fun ⟨hf, hj⟩ => ⟨hj, (haccept j hj).2 hf⟩⟩
  rw [hset, sum_tailCoefficient f h]

/-- The coefficients assigned to distinct increasing thresholds are strictly positive. -/
theorem tailCoefficient_pos {f : ℕ → ℝ} (hf : StrictAnti f) (hpos : ∀ j, 0 < f j)
    (last j : ℕ) : 0 < tailCoefficient f last j := by
  by_cases h : j < last
  · rw [tailCoefficient, ite_eq_left h]
    exact sub_pos.mpr (hf (Nat.lt_succ_self j))
  · rw [tailCoefficient, ite_eq_right h]
    exact hpos last

/-- Unnormalized bounds for the exponential score of a rounded deficit. -/
theorem rounded_deficit_bounds {ε₀ s γ ζ k σ T : ℝ}
    (hε₀ : 0 ≤ ε₀) (hζ : ε₀ * s = ζ) (hγ : γ ≤ s)
    (hlo : σ - γ ≤ T) (hhi : T ≤ σ + 2 * s) :
    ExpBounds (2 * ζ) ζ (Real.exp (ε₀ * (k - T))) (Real.exp (ε₀ * (k - σ))) := by
  constructor
  · rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hhi hε₀, hζ]
  · rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hlo hε₀, mul_le_mul_of_nonneg_left hγ hε₀, hζ]

/-- Pointwise unnormalized bounds give pointwise bounds for the normalized laws. -/
theorem normalized_bounds {ι : Type*} {s : Finset ι} {a b : ℝ} {actual target : ι → ℝ}
    (h : ∀ i ∈ s, ExpBounds a b (actual i) (target i))
    (htotal : 0 < ∑ i ∈ s, target i) {z : ι} (hz : z ∈ s) (hn : 0 ≤ target z) :
    ExpBounds (a + b) (b + a) (actual z / ∑ i ∈ s, actual i)
      (target z / ∑ i ∈ s, target i) :=
  (h z hz).div (ExpBounds.sum h) hn htotal

/-- Conditional mixture bounds for approximations to the weights, categorical law and
    the law inside each accepted grid. -/
theorem weighted_mixture_bounds {ι : Type*} {s : Finset ι} {a b c : ℝ}
    {actualWeight weight select actualLocal localLaw : ι → ℝ}
    (hweight : ∀ i ∈ s, ExpBounds a a (actualWeight i) (weight i))
    (hw : ∀ i ∈ s, 0 ≤ weight i)
    (htotal : 0 < ∑ i ∈ s, weight i)
    (hselect : ∀ i ∈ s, ExpBounds b b (select i) (actualWeight i / ∑ j ∈ s, actualWeight j))
    (hlocal : ∀ i ∈ s, ExpBounds c c (actualLocal i) (localLaw i))
    (hl : ∀ i ∈ s, 0 ≤ localLaw i) :
    ExpBounds (b + (a + a) + c) (b + (a + a) + c)
      (∑ i ∈ s, select i * actualLocal i)
      ((∑ i ∈ s, weight i * localLaw i) / ∑ i ∈ s, weight i) := by
  rw [Finset.sum_div]
  apply ExpBounds.sum
  intro i hi
  have hs := (hselect i hi).trans (normalized_bounds hweight htotal hi (hw i hi))
  have hw' : 0 ≤ weight i / ∑ j ∈ s, weight j := div_nonneg (hw i hi) htotal.le
  simpa only [div_mul_eq_mul_div] using hs.mul (hlocal i hi) hw' (hl i hi)

/-- The conditional approximation factor in the proof of Theorem A69. -/
theorem conditional_bounds {ζ γ₆ actual ideal rounded : ℝ}
    (hγ : γ₆ ≤ ζ / 4) (h : ExpBounds (ζ / 4 + (ζ + ζ / 8 + (ζ + ζ / 8)) + 2 * γ₆)
      (ζ / 4 + (ζ + ζ / 8 + (ζ + ζ / 8)) + 2 * γ₆) actual rounded)
    (hround : ExpBounds (3 * ζ) (3 * ζ) rounded ideal) (hi : 0 ≤ ideal) :
    ExpBounds (6 * ζ) (6 * ζ) actual ideal :=
  (h.trans hround).mono hi (by linarith) (by linarith)

private theorem exp_neg_two_mul_le_one_sub {γ : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2) :
    Real.exp (-(2 * γ)) ≤ 1 - γ := by
  rw [Real.exp_neg, ← one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * γ))
    (show 0 ≤ 1 - γ by linarith)
  have hm := mul_le_mul_of_nonneg_left hγ' hγ
  nlinarith only [ht, hm]

/-- Relative error of the accepted-grid sampler in logarithmic form. -/
theorem relative_bounds {γ actual target : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1 / 2)
    (hp : 0 ≤ target) (hl : (1 - γ) * target ≤ actual) (hu : actual ≤ (1 + γ) * target) :
    ExpBounds (2 * γ) (2 * γ) actual target := by
  refine ⟨(mul_le_mul_of_nonneg_right (exp_neg_two_mul_le_one_sub hγ hγ') hp).trans hl, ?_⟩
  exact hu.trans (mul_le_mul_of_nonneg_right
    (le_trans (by linarith) (Real.add_one_le_exp (2 * γ))) hp)

/-- The constant term representing all scores at nonpositive levels. -/
noncomputable def baseline (lam : ℝ) : ℝ := (1 - Real.exp (-lam))⁻¹

theorem baseline_pos {lam : ℝ} (hlam : 0 < lam) : 0 < baseline lam :=
  inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hlam)))

private theorem baseline_shift {lam : ℝ} (hlam : 0 < lam) :
    baseline lam + Real.exp lam = Real.exp lam * baseline lam := by
  have hden : 0 < 1 - Real.exp (-lam) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hlam))
  have hv : baseline lam * (1 - Real.exp (-lam)) = 1 := inv_mul_cancel₀ hden.ne'
  have he : Real.exp lam * (1 - Real.exp (-lam)) = Real.exp lam - 1 := by
    rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    baseline lam + Real.exp lam = baseline lam + Real.exp lam *
        (baseline lam * (1 - Real.exp (-lam))) := by rw [hv, mul_one]
    _ = baseline lam + baseline lam * (Real.exp lam * (1 - Real.exp (-lam))) := by ring
    _ = Real.exp lam * baseline lam := by rw [he]; ring

/-- Unnormalized density on one point of the grid from its scores at levels `1,…,m`. -/
noncomputable def density (lam : ℝ) (m : ℕ) (score : ℕ → ℝ) : ℝ :=
  baseline lam + ∑ i ∈ Finset.range m, Real.exp (lam * score (i + 1))

/-- The single-point privacy comparison of the unnormalized density. The first level is
    paid for by the geometric baseline, and the other levels use the shifted comparison. -/
theorem density_shift {lam : ℝ} (hlam : 0 < lam) (m : ℕ) (score neighbor : ℕ → ℝ)
    (hfirst : score 1 ≤ 1)
    (hshift : ∀ j, j + 1 < m → score (j + 2) ≤ neighbor (j + 1) + 1) :
    density lam m score ≤ Real.exp lam * density lam m neighbor := by
  cases m with
  | zero =>
    simpa only [density, Finset.range_zero, Finset.sum_empty, add_zero, one_mul] using
      mul_le_mul_of_nonneg_right (Real.one_le_exp hlam.le) (baseline_pos hlam).le
  | succ m =>
    have hf : Real.exp (lam * score 1) ≤ Real.exp lam := by
      simpa only [mul_one] using Real.exp_monotone (mul_le_mul_of_nonneg_left hfirst hlam.le)
    have hs : (∑ i ∈ Finset.range m, Real.exp (lam * score (i + 2))) ≤
        Real.exp lam * ∑ i ∈ Finset.range m, Real.exp (lam * neighbor (i + 1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      rw [← Real.exp_add]
      apply Real.exp_monotone
      have h := mul_le_mul_of_nonneg_left (hshift i (by simpa using hi)) hlam.le
      nlinarith only [h]
    have hsubset : (∑ i ∈ Finset.range m, Real.exp (lam * neighbor (i + 1))) ≤
        ∑ i ∈ Finset.range (m + 1), Real.exp (lam * neighbor (i + 1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ m))
        (fun _ _ _ => Real.exp_nonneg _)
    unfold density
    rw [Finset.sum_range_succ' (fun i => Real.exp (lam * score (i + 1))) m]
    change baseline lam + ((∑ i ∈ Finset.range m, Real.exp (lam * score (i + 2))) +
      Real.exp (lam * score 1)) ≤ _
    calc
      _ ≤ baseline lam + Real.exp lam +
          Real.exp lam * ∑ i ∈ Finset.range m, Real.exp (lam * neighbor (i + 1)) := by linarith
      _ = Real.exp lam * (baseline lam +
          ∑ i ∈ Finset.range m, Real.exp (lam * neighbor (i + 1))) := by
        rw [baseline_shift hlam, mul_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right hsubset _) (Real.exp_nonneg _)

private theorem exponential_sum_le {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    (∑ i ∈ Finset.range m, Real.exp (lam * ((i : ℝ) + 1))) ≤
      baseline lam * Real.exp (lam * (m : ℝ)) := by
  induction m with
  | zero =>
    simpa only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, mul_zero,
      Real.exp_zero, mul_one] using (baseline_pos hlam).le
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hsucc : Real.exp (lam * (m : ℝ)) * Real.exp lam = Real.exp (lam * ((m : ℝ) + 1)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ ≤ baseline lam * Real.exp (lam * (m : ℝ)) + Real.exp (lam * ((m : ℝ) + 1)) :=
        add_le_add_left ih _
      _ = Real.exp (lam * (m : ℝ)) * (baseline lam + Real.exp lam) := by rw [← hsucc]; ring
      _ = _ := by rw [baseline_shift hlam, ← mul_assoc, hsucc, mul_comm]

/-- Bounds used to control the smallest ideal atom in the proof of Theorem A69. -/
theorem density_bounds {lam : ℝ} (hlam : 0 < lam) (m : ℕ) (score : ℕ → ℝ)
    (hscore : ∀ i < m, score (i + 1) ≤ (i : ℝ) + 1) :
    baseline lam ≤ density lam m score ∧
      density lam m score ≤ 2 * baseline lam * Real.exp (lam * (m : ℝ)) := by
  constructor
  · exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => Real.exp_nonneg _))
  · have hsum : (∑ i ∈ Finset.range m, Real.exp (lam * score (i + 1))) ≤
        ∑ i ∈ Finset.range m, Real.exp (lam * ((i : ℝ) + 1)) :=
      Finset.sum_le_sum (fun i hi =>
        Real.exp_monotone (mul_le_mul_of_nonneg_left (hscore i (Finset.mem_range.mp hi)) hlam.le))
    have hcompare : baseline lam ≤ baseline lam * Real.exp (lam * (m : ℝ)) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity))
        (baseline_pos hlam).le
    unfold density
    nlinarith only [hsum.trans (exponential_sum_le hlam m), hcompare]

/-- The baseline provides a data-independent lower bound on every atom of the ideal law. -/
theorem ideal_atom_lower {ι : Type*} {grid : Finset ι} {point : ι}
    {lam gridBound : ℝ} (hlam : 0 < lam) (m : ℕ) (score : ι → ℕ → ℝ)
    (hp : point ∈ grid) (hcard : (grid.card : ℝ) ≤ gridBound)
    (hscore : ∀ x ∈ grid, ∀ i < m, score x (i + 1) ≤ (i : ℝ) + 1) :
    1 / (2 * gridBound * Real.exp (lam * (m : ℝ))) ≤
      density lam m (score point) / ∑ x ∈ grid, density lam m (score x) := by
  have hb := baseline_pos hlam
  have hn : 0 < gridBound := (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨point, hp⟩)).trans_le hcard
  have hlo : ∀ x ∈ grid, baseline lam ≤ density lam m (score x) :=
    fun x hx => (density_bounds hlam m (score x) (hscore x hx)).1
  have hpos : 0 < ∑ x ∈ grid, density lam m (score x) :=
    (hb.trans_le (hlo point hp)).trans_le
      (Finset.single_le_sum (fun x hx => hb.le.trans (hlo x hx)) hp)
  have hup : (∑ x ∈ grid, density lam m (score x)) ≤
      gridBound * (2 * baseline lam * Real.exp (lam * (m : ℝ))) := calc
    _ ≤ ∑ _x ∈ grid, 2 * baseline lam * Real.exp (lam * (m : ℝ)) :=
      Finset.sum_le_sum (fun x hx => (density_bounds hlam m (score x) (hscore x hx)).2)
    _ = grid.card * (2 * baseline lam * Real.exp (lam * (m : ℝ))) := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  calc
    _ = baseline lam / (gridBound * (2 * baseline lam * Real.exp (lam * (m : ℝ)))) := by
      field_simp
    _ ≤ baseline lam / ∑ x ∈ grid, density lam m (score x) :=
      div_le_div_of_nonneg_left hb.le hpos hup
    _ ≤ _ := div_le_div_of_nonneg_right (hlo point hp) hpos.le

/-- Bad-event mass in A69 can be absorbed pointwise into the exponential error. -/
theorem absorb_failure {ζ β actual target : ℝ} (hζ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1)
    (hp : 0 ≤ target) (hp₁ : target ≤ 1) (hβ : β ≤ ζ * target / 2)
    (hlo : (1 - β) * Real.exp (-(6 * ζ)) * target ≤ actual)
    (hhi : actual ≤ Real.exp (6 * ζ) * target + β) :
    ExpBounds (7 * ζ) (7 * ζ) actual target := by
  have hβ₁ : β ≤ ζ / 2 := by nlinarith only [hβ, mul_le_mul_of_nonneg_left hp₁ hζ]
  have hsmall : Real.exp (-ζ) ≤ 1 - β := by
    have heq : 2 * (ζ / 2) = ζ := by ring
    have h := exp_neg_two_mul_le_one_sub (by linarith : 0 ≤ ζ / 2)
      (by linarith : ζ / 2 ≤ 1 / 2)
    rw [heq] at h
    exact h.trans (by linarith)
  have hlarge : Real.exp (6 * ζ) + ζ / 2 ≤ Real.exp (7 * ζ) := by
    rw [show 7 * ζ = 6 * ζ + ζ by ring, Real.exp_add]
    have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ζ) (Real.exp_nonneg (6 * ζ))
    have he : 1 ≤ Real.exp (6 * ζ) := Real.one_le_exp (by linarith)
    have he' := mul_le_mul_of_nonneg_right he hζ
    nlinarith only [ht, he', hζ]
  constructor
  · rw [show -(7 * ζ) = -ζ + -(6 * ζ) by ring, Real.exp_add]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsmall (Real.exp_nonneg _)) hp).trans hlo
  · calc
      actual ≤ Real.exp (6 * ζ) * target + β := hhi
      _ ≤ (Real.exp (6 * ζ) + ζ / 2) * target := by
        have heq : (Real.exp (6 * ζ) + ζ / 2) * target =
            Real.exp (6 * ζ) * target + ζ * target / 2 := by ring
        rw [heq]
        linarith only [hβ]
      _ ≤ Real.exp (7 * ζ) * target := mul_le_mul_of_nonneg_right hlarge hp

/-- Convert the pointwise envelope of the finite sampler to pure privacy.
Only the shifted level comparison is needed, because the baseline handles level one. -/
theorem private_of_shiftedScores {D Z : Type} {adj : D → D → Prop}
    (hSym : Std.Symm adj) {grid : Finset Z} (hn : grid.Nonempty)
    {lam err ε : ℝ} (hlam : 0 < lam) (hmul : 2 * lam + 2 * err ≤ ε)
    (m : ℕ) (scores : D → Z → ℕ → ℝ) (P : D → PMF Z)
    (head : ∀ X z, z ∈ grid → scores X z 1 ≤ 1)
    (shift : ∀ ⦃X Y⦄, adj X Y → ∀ z ∈ grid, ∀ k, k + 1 < m →
      scores X z (k + 2) ≤ scores Y z (k + 1) + 1)
    (support : ∀ X, (P X).support ⊆ (grid : Set Z))
    (approx : ∀ X z, z ∈ grid → ExpBounds err err (P X z).toReal
      (density lam m (scores X z) / ∑ w ∈ grid, density lam m (scores X w))) :
    Cslib.Privacy.DifferentiallyPrivate adj P ε 0 := by
  classical
  apply Cslib.Privacy.DifferentiallyPrivate.of_apply_le
  intro X Y hXY z
  by_cases hz : z ∈ grid
  · let mass := fun (W : D) w => density lam m (scores W w)
    have hPos (W : D) (w : Z) : 0 < mass W w :=
      (baseline_pos hlam).trans_le (le_add_of_nonneg_right
        (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _))
    have hPoint (w : Z) (hw : w ∈ grid) : ExpBounds lam lam (mass X w) (mass Y w) := by
      have hf := density_shift hlam m (scores X w) (scores Y w)
        (head X w hw) (shift hXY w hw)
      have hr := density_shift hlam m (scores Y w) (scores X w)
        (head Y w hw) (shift (hSym.symm _ _ hXY) w hw)
      exact ⟨by
        calc
          Real.exp (-lam) * mass Y w ≤ Real.exp (-lam) * (Real.exp lam * mass X w) :=
            mul_le_mul_of_nonneg_left hr (Real.exp_nonneg _)
          _ = mass X w := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul],
        hf⟩
    have hnorm := normalized_bounds hPoint
      (Finset.sum_pos (fun w _ => hPos Y w) hn) hz (hPos Y z).le
    let x := mass X z / ∑ w ∈ grid, mass X w
    let y := mass Y z / ∑ w ∈ grid, mass Y w
    have hf : x ≤ Real.exp (lam + lam) * y := hnorm.2
    have hy₀ : Real.exp (-err) * y ≤ (P Y z).toReal := (approx Y z hz).1
    have hy : y ≤ Real.exp err * (P Y z).toReal := by
      calc
        y = Real.exp err * (Real.exp (-err) * y) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hy₀ (Real.exp_nonneg _)
    have hfactor : (P X z).toReal ≤ Real.exp ε * (P Y z).toReal := by
      calc
        (P X z).toReal ≤ Real.exp err * x := (approx X z hz).2
        _ ≤ Real.exp err * (Real.exp (lam + lam) * (Real.exp err * (P Y z).toReal)) := by
          gcongr
          exact hf.trans (mul_le_mul_of_nonneg_left hy (Real.exp_nonneg _))
        _ = Real.exp (2 * lam + 2 * err) * (P Y z).toReal := by
          rw [← mul_assoc (Real.exp (lam + lam)), ← mul_assoc, ← mul_assoc, ← Real.exp_add,
            ← Real.exp_add]
          rw [show err + (lam + lam) + err = 2 * lam + 2 * err by ring]
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hmul) ENNReal.toReal_nonneg
    have hfactor' := ENNReal.ofReal_le_ofReal hfactor
    rwa [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ENNReal.ofReal_mul (Real.exp_nonneg _),
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)] at hfactor'
  · have hzero : P X z = 0 := by
      by_contra hnzero
      exact hz (support X (((P X).mem_support_iff z).mpr hnzero))
    simp [hzero]

end ListDecoding.ScoreMixture
