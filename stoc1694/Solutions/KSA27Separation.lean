import Solutions.KSA27Lift

set_option autoImplicit false

/-! Correctness of the base, epigraph cap and tangent cuts for the A.27 lift. -/

namespace PurePrivacy1694.KST81.A27

open Set Metric

variable {N : ℕ}

theorem mem_of_all_outerNbhd {K : Set (Fin N → ℝ)} (hK : IsClosed K) (q : Fin N → ℚ)
    (h : ∀ δ : ℚ, 0 < δ → Cited.toReal q ∈ Cited.outerNbhd K δ) :
    Cited.toReal q ∈ K := by
  rw [← hK.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := exists_rat_btwn hε
  obtain ⟨x, hx, hd⟩ := h δ (by exact_mod_cast hδ)
  refine ⟨x, hx, ?_⟩
  rw [dist_pi_lt_iff hε]
  intro i
  rw [Real.dist_eq]
  exact (abs_coord_le_eNorm (Cited.toReal q - x) i).trans_lt (hd.trans_lt hδε)

theorem basePoint_mem_innerNbhd {K : Set (Fin N → ℝ)} {f : (Fin N → ℝ) → ℝ} {U δ : ℝ}
    (hδ : 0 ≤ δ) {x : Fin (N + 1) → ℝ} (hx : x ∈ Cited.innerNbhd (liftBody K f U) δ) :
    basePoint x ∈ Cited.innerNbhd K δ := by
  intro y hy
  let v : Fin (N + 1) → ℝ := Fin.snoc y (height x)
  have ebase : basePoint (x - v) = basePoint x - y := by
    change basePoint x - basePoint v = _
    rw [show basePoint v = y from basePoint_snoc _ _]
  have eheight : height (x - v) = 0 := by
    change height x - height v = 0
    rw [show height v = height x from height_snoc _ _, sub_self]
  have hdist : Cited.eNorm (x - v) ≤ δ := by
    rw [← sq_le_sq₀ (eNorm_nonneg _) hδ, eNorm_sq_split, ebase, eheight, zero_pow (by decide), add_zero]
    exact (sq_le_sq₀ (eNorm_nonneg _) hδ).mpr hy
  have hv := (hx v hdist).1
  simpa only [v, basePoint_snoc] using hv

theorem pairing_snoc (a : Fin N → ℚ) (b : ℚ) (x : Fin (N + 1) → ℝ) :
    Cited.pairing (Fin.snoc a b) x = Cited.pairing a (basePoint x) + (b : ℝ) * height x := by
  unfold Cited.pairing
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, basePoint, height]

/-- A valid weak cut of the base remains valid with zero last coordinate. -/
theorem wsep_lift_base {K : Set (Fin N → ℝ)} {f : (Fin N → ℝ) → ℝ} {U : ℝ}
    {q : Fin (N + 1) → ℚ} {δ : ℚ} (hδ : 0 ≤ δ) {a : Fin N → ℚ}
    (ha : Cited.WSEPValid K (basePoint q) δ (some a)) :
    Cited.WSEPValid (liftBody K f U) q δ (some (Fin.snoc a 0)) := by
  obtain ⟨⟨hbound, i, hmax⟩, hcut⟩ := ha
  refine ⟨⟨?_, i.castSucc, by simpa using hmax⟩, ?_⟩
  · intro j
    induction j using Fin.lastCases with
    | last => simp
    | cast i => simpa using hbound i
  · intro x hx
    rw [pairing_snoc, pairing_snoc]
    simp only [Rat.cast_zero, zero_mul, add_zero]
    exact hcut (basePoint x) (basePoint_mem_innerNbhd (by exact_mod_cast hδ) hx)

theorem wsep_lift_none {K : Set (Fin N → ℝ)} {f : (Fin N → ℝ) → ℝ} {U : ℝ}
    {q : Fin (N + 1) → ℚ} {δ : ℚ} (hδ : 0 ≤ δ)
    (hq : Cited.toReal q ∈ liftBody K f U) :
    Cited.WSEPValid (liftBody K f U) q δ none := by
  refine ⟨Cited.toReal q, hq, ?_⟩
  simpa only [sub_self, Cited.eNorm, Pi.zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero,
    Real.sqrt_zero] using (show (0 : ℝ) ≤ δ by exact_mod_cast hδ)

/-- The coordinate direction for a point above the epigraph cap. -/
def capDirection (N : ℕ) : Fin (N + 1) → ℚ := Fin.snoc 0 1

theorem wsep_lift_cap {K : Set (Fin N → ℝ)} {f : (Fin N → ℝ) → ℝ} {U : ℝ}
    {q : Fin (N + 1) → ℚ} {δ : ℚ} (hδ : 0 ≤ δ)
    (hq : U < height (Cited.toReal q)) :
    Cited.WSEPValid (liftBody K f U) q δ (some (capDirection N)) := by
  have he (x : Fin (N + 1) → ℝ) : Cited.pairing (capDirection N) x = height x := by
    rw [capDirection, pairing_snoc]
    simp [Cited.pairing]
  refine ⟨⟨?_, Fin.last N, by simp [capDirection]⟩, ?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simp [capDirection]
    | cast i => simp [capDirection]
  · intro x hx
    have hz : Cited.eNorm (x - x) ≤ (δ : ℝ) := by
      rw [sub_self]
      simpa [Cited.eNorm] using (show (0 : ℝ) ≤ δ by exact_mod_cast hδ)
    rw [he x, he (Cited.toReal q)]
    have hcap : height x ≤ U := (hx x hz).2.2
    have hδR : (0 : ℝ) ≤ δ := by exact_mod_cast hδ
    linarith

private theorem pairing_neg (a : Fin N → ℚ) (x : Fin N → ℝ) :
    Cited.pairing (-a) x = -Cited.pairing a x := by
  simp only [Cited.pairing, Pi.neg_apply, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]

/-- A rational tangent to the convex residual yields a strong cut below the epigraph. -/
theorem wsep_lift_tangent {K : Set (Fin N → ℝ)} {f : (Fin N → ℝ) → ℝ} {U : ℝ}
    (hK : (liftBody K f U).Nonempty)
    {q : Fin (N + 1) → ℚ} {δ v : ℚ} (hδ : 0 ≤ δ) (a : Fin N → ℚ)
    (hvalue : (v : ℝ) = f (basePoint (Cited.toReal q)))
    (hbad : height (Cited.toReal q) < (v : ℝ))
    (htan : ∀ x ∈ K, Cited.pairing a x - Cited.pairing a (basePoint (Cited.toReal q)) ≤
      f x - (v : ℝ)) :
    Cited.WSEPValid (liftBody K f U) q δ (some (A24.normalizeQ (-Fin.snoc (-a) 1))) := by
  let α : Fin (N + 1) → ℚ := Fin.snoc (-a) 1
  let β : ℚ := (∑ i, a i * basePoint q i) - v
  have hβ : (β : ℝ) = Cited.pairing a (basePoint (Cited.toReal q)) - (v : ℝ) := by
    simp only [β, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, Cited.pairing, basePoint, Cited.toReal]
  have hα (x : Fin (N + 1) → ℝ) :
      Cited.pairing α x = -Cited.pairing a (basePoint x) + height x := by
    change Cited.pairing (Fin.snoc (-a) 1) x = _
    rw [pairing_snoc, pairing_neg]
    ring
  apply A24.wsep_of_cut hK q δ hδ (α, β)
  constructor
  · intro x hx
    change 0 ≤ Cited.pairing α x + (β : ℝ)
    rw [hα, hβ]
    linarith [htan (basePoint x) hx.1, hx.2.1]
  · change Cited.pairing α (Cited.toReal q) + (β : ℝ) < 0
    rw [hα, hβ]
    linarith

end PurePrivacy1694.KST81.A27
