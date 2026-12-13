import SparseMean.Deficit.Defs
import SumOfSquares.PseudoExpectation
import SumOfSquares.Norms

/-!
# Shifting one constraint by a constant

`SparseMean/Bit/DEFICIT.md` §3.1 (Lemma M) and §3.6 (Lemma L), with the norm facts N3–N4 of §1.6.
-/

open MvPolynomial SoS
open scoped BigOperators

noncomputable section

namespace SparseMean.Deficit

/-! ### The generic shift lemma -/

section Generic

variable {σ : Type*} {ℓ : ℕ}

/-- The expansion `Ẽ (s (p + δ) R) = Ẽ (s p R) + δ Ẽ (s R)`. -/
theorem shift_expand (E : PseudoExpectation σ ℓ) (s p R : MvPolynomial σ ℝ) (δ : ℝ) :
    E (s * ((p + C δ) * R)) = E (s * (p * R)) + δ * E (s * R) := by
  have h : s * ((p + C δ) * R) = s * (p * R) + C δ * (s * R) := by ring
  rw [h, map_add, E.map_C_mul]

/-- **Shifting one inequality by a constant.** Replacing `p ∈ A.ineq` by `p' = p + δ`, `δ ≥ 0`,
turns approximate satisfaction up to `a` into approximate satisfaction up to `a'` whenever
`a (‖p‖ + δ) ≤ a' ‖p'‖` and `a ≤ a'`. -/
theorem approxSatisfies_shift {A A' : System σ} {E : PseudoExpectation σ ℓ}
    {p p' : MvPolynomial σ ℝ} {δ a a' : ℝ} (hp : p ∈ A.ineq) (hδ : 0 ≤ δ)
    (hp' : p' = p + C δ) (hineq : A'.ineq ⊆ insert p' (A.ineq \ {p})) (heq : A'.eq ⊆ A.eq)
    (hdeg : p.totalDegree ≤ p'.totalDegree) (haa : a ≤ a')
    (hslack : a * (coeffNorm p + δ) ≤ a' * coeffNorm p') (hE : E.ApproxSatisfies A a) :
    E.ApproxSatisfies A' a' := by
  classical
  refine ⟨fun S hS s hs hd ↦ ?_, fun h hh r hd ↦ ?_⟩
  · by_cases hpS : p' ∈ S
    · set rest := S.erase p' with hrest
      have hrestA : ((rest : Finset _) : Set (MvPolynomial σ ℝ)) ⊆ A.ineq \ {p} := by
        intro x hx
        have hx' := Finset.mem_erase.1 hx
        rcases hineq (hS hx'.2) with h | h
        · exact absurd h hx'.1
        · exact h
      have hpr : p ∉ rest := fun h ↦ (hrestA h).2 rfl
      have hprod : ∏ q ∈ S, q = p' * ∏ q ∈ rest, q := (Finset.mul_prod_erase S _ hpS).symm
      have hnorm : ∏ q ∈ S, coeffNorm q = coeffNorm p' * ∏ q ∈ rest, coeffNorm q :=
        (Finset.mul_prod_erase S _ hpS).symm
      have hdsum : ∑ q ∈ S, q.totalDegree = p'.totalDegree + ∑ q ∈ rest, q.totalDegree :=
        (Finset.add_sum_erase S _ hpS).symm
      set P0 := ∏ q ∈ rest, coeffNorm q
      have hPi : 0 ≤ P0 := Finset.prod_nonneg fun _ _ ↦ coeffNorm_nonneg _
      have hs0 : 0 ≤ coeffNorm s := coeffNorm_nonneg s
      -- The first term: the product over `insert p rest`.
      have h1 : -(a * coeffNorm s * (coeffNorm p * P0)) ≤ E (s * (p * ∏ q ∈ rest, q)) := by
        have hsub : ((insert p rest : Finset _) : Set (MvPolynomial σ ℝ)) ⊆ A.ineq := by
          rw [Finset.coe_insert]
          exact Set.insert_subset hp (hrestA.trans Set.sdiff_subset)
        have := hE.1 (insert p rest) hsub s hs (by
          rw [Finset.sum_insert hpr]; omega)
        rwa [Finset.prod_insert hpr, Finset.prod_insert hpr] at this
      -- The second term: the product over `rest`.
      have h2 : -(a * coeffNorm s * P0) ≤ E (s * ∏ q ∈ rest, q) :=
        hE.1 rest (hrestA.trans Set.sdiff_subset) s hs (by omega)
      rw [hprod, hnorm, hp', shift_expand, ← hp']
      have h3 : a * coeffNorm s * (coeffNorm p * P0) + δ * (a * coeffNorm s * P0) =
          (a * (coeffNorm p + δ)) * (coeffNorm s * P0) := by ring
      have h4 : (a * (coeffNorm p + δ)) * (coeffNorm s * P0) ≤
          (a' * coeffNorm p') * (coeffNorm s * P0) :=
        mul_le_mul_of_nonneg_right hslack (mul_nonneg hs0 hPi)
      have h5 := mul_le_mul_of_nonneg_left h2 hδ
      nlinarith
    · have hSA : (S : Set (MvPolynomial σ ℝ)) ⊆ A.ineq := by
        intro x hx
        rcases hineq (hS hx) with h | h
        · exact absurd (h ▸ hx) hpS
        · exact h.1
      have := hE.1 S hSA s hs hd
      have hPi : 0 ≤ coeffNorm s * ∏ q ∈ S, coeffNorm q :=
        mul_nonneg (coeffNorm_nonneg s) (Finset.prod_nonneg fun _ _ ↦ coeffNorm_nonneg _)
      have := mul_le_mul_of_nonneg_right haa hPi
      linarith [mul_assoc a (coeffNorm s) (∏ q ∈ S, coeffNorm q),
        mul_assoc a' (coeffNorm s) (∏ q ∈ S, coeffNorm q)]
  · have := hE.2 h (heq hh) r hd
    have hPi : 0 ≤ coeffNorm r * coeffNorm h :=
      mul_nonneg (coeffNorm_nonneg r) (coeffNorm_nonneg h)
    have := mul_le_mul_of_nonneg_right haa hPi
    linarith [mul_assoc a (coeffNorm r) (coeffNorm h), mul_assoc a' (coeffNorm r) (coeffNorm h)]

theorem coeff_add' (m : σ →₀ ℕ) (p q : MvPolynomial σ ℝ) :
    (p + q).coeff m = p.coeff m + q.coeff m := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

theorem coeff_sub' (m : σ →₀ ℕ) (p q : MvPolynomial σ ℝ) :
    (p - q).coeff m = p.coeff m - q.coeff m := by
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]

/-- Adding a constant does not lower the total degree. -/
theorem totalDegree_le_add_C (p : MvPolynomial σ ℝ) (c : ℝ) :
    p.totalDegree ≤ (p + C c).totalDegree := by
  classical
  rcases Nat.eq_zero_or_pos p.totalDegree with h | h
  · rw [h]; exact Nat.zero_le _
  have hne : p.support.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro he
    simp [totalDegree, he] at h
  obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup p.support hne (fun s ↦ s.sum fun _ e ↦ e)
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [totalDegree, hmeq] at h
    simp at h
  have hmem : m ∈ (p + C c).support := by
    rw [mem_support_iff, coeff_add', coeff_C_of_ne_zero hm0, add_zero]
    exact mem_support_iff.1 hm
  calc p.totalDegree = m.sum fun _ e ↦ e := hmeq
    _ ≤ _ := le_totalDegree hmem

/-- A polynomial supported away from `v` has no `v`-coefficient. -/
theorem coeff_single_eq_zero_of_mem_supported {q : MvPolynomial σ ℝ} {v : σ}
    (hq : q ∈ supported ℝ {u | u ≠ v}) : q.coeff (Finsupp.single v 1) = 0 := by
  by_contra h
  have hv : v ∈ q.vars :=
    (mem_vars_iff_mem_support v).2 ⟨_, mem_support_iff.2 h, by simp⟩
  exact (mem_supported.1 hq hv : v ≠ v) rfl

theorem C_mem_supported' (c : ℝ) (s : Set σ) : (C c : MvPolynomial σ ℝ) ∈ supported ℝ s := by
  rw [← algebraMap_eq]
  exact Subalgebra.algebraMap_mem _ c

end Generic

/-- Closes `q ∈ supported ℝ s` for a polynomial built by ring operations from constants and
variables whose membership in `s` `simp` decides. -/
macro "supp_tac" : tactic => `(tactic| (
  repeat' first
    | exact C_mem_supported' _ _
    | exact one_mem _
    | with_reducible refine sub_mem ?_ ?_
    | with_reducible refine add_mem ?_ ?_
    | with_reducible refine mul_mem ?_ ?_
    | with_reducible refine pow_mem ?_ _
    | with_reducible refine sum_mem fun _ _ ↦ ?_
    | (refine X_mem_supported.2 ?_; simp)))

/-! ### The program's constraints -/

section Program

variable {n d m : ℕ} {ι : Type}

/-- The variable `wᵢ`. -/
abbrev wVar (i : Fin n) : DVar n d ι := Sum.inl (Sum.inl i)

/-- The variable `sⱼ`. -/
abbrev sVar (j : Fin d) : DVar n d ι := Sum.inr (Sum.inl (1, j))

/-- The coefficient of `wᵢ` in `cardD T` is `1`. -/
theorem coeff_cardD_w (T : ℝ) (i : Fin n) :
    (cardD (n := n) (d := d) (ι := ι) T).coeff (Finsupp.single (wVar i) 1) = 1 := by
  classical
  rw [cardD, coeff_add', coeff_C_of_ne_zero (by simp), add_zero, coeff_sum]
  simp [wD, coeff_X, Finsupp.single_left_inj]

/-- The constant coefficient of `cardD T` is `T - n`. -/
theorem coeff_cardD_zero (T : ℝ) :
    (cardD (n := n) (d := d) (ι := ι) T).coeff 0 = T - n := by
  classical
  simp [cardD, wD]

/-- The coefficient of `sⱼ` in `gL L` is `-1`. -/
theorem coeff_gL_s (L : ℝ) (j : Fin d) :
    (gL (n := n) (ι := ι) L).coeff (Finsupp.single (sVar j) 1) = -1 := by
  classical
  rw [gL, coeff_sub', coeff_C_of_ne_zero (by simp), zero_sub, coeff_sum]
  simp [sV, cand, coeff_X, Finsupp.single_left_inj]

/-- The constant coefficient of `gL L` is `L`. -/
theorem coeff_gL_zero (L : ℝ) : (gL (n := n) (d := d) (ι := ι) L).coeff 0 = L := by
  classical
  simp [gL, sV, cand]

/-- The ball has no degree-one coefficients. -/
theorem coeff_ballP_single [Fintype ι] (B : ℝ) (v : DVar n d ι) :
    (ballP (n := n) (d := d) (ι := ι) B).coeff (Finsupp.single v 1) = 0 := by
  classical
  rw [ballP, coeff_sub', coeff_C_of_ne_zero (by simp), coeff_sum]
  simp [coeff_X_pow, Finsupp.single_eq_single_iff]

/-- The members of `ineqs P T` other than `cardD T` and the ball, the box and the `ℓ₁`
constraints do not involve `w`. -/
theorem coeff_w_eq_zero_of_mem [Fintype ι] {P : Params d m} {T : ℝ}
    {x : MvPolynomial (DVar n d ι) ℝ} (hx : x ∈ ineqs P T) (i₀ : Fin n)
    (h : x.coeff (Finsupp.single (wVar i₀) 1) ≠ 0) :
    x = cardD T ∨ (∃ i, x = wD i) ∨ ∃ i, x = 1 - wD i := by
  simp only [ineqs, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_range] at hx
  have hz : ∀ q : MvPolynomial (DVar n d ι) ℝ, q ∈ supported ℝ {u | u ≠ wVar i₀} →
      q.coeff (Finsupp.single (wVar i₀) 1) = 0 := fun q hq ↦
    coeff_single_eq_zero_of_mem_supported hq
  rcases hx with (((((((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨j, rfl⟩) |
      ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
  · exact absurd (coeff_ballP_single _ _) h
  · exact Or.inl rfl
  · exact absurd (hz _ (by unfold gL sV cand; supp_tac)) h
  · exact absurd (hz _ (by unfold normR muT cand; supp_tac)) h
  · exact absurd (hz _ (by unfold normA sketchP muT cand; supp_tac)) h
  · exact absurd (hz _ (by unfold topK lamV tV cand; supp_tac)) h
  · exact Or.inr (Or.inl ⟨i, rfl⟩)
  · exact Or.inr (Or.inr ⟨i, rfl⟩)
  · exact absurd (hz _ (by unfold sV muT cand; supp_tac)) h
  · exact absurd (hz _ (by unfold sV muT cand; supp_tac)) h
  · exact absurd (hz _ (by unfold yT muT meanD yD cand; supp_tac)) h
  · exact absurd (hz _ (by unfold tV cand; supp_tac)) h
  · exact absurd (hz _ (by unfold tV yT lamV cand; supp_tac)) h

/-- **Identification of the cardinality constraint.** For `n ≥ 2`, the only member of
`ineqs P T` whose coefficients at `w₀` and `w₁` are both `1` is `cardD T`. -/
theorem eq_cardD_of_coeff [Fintype ι] (hn : 2 ≤ n) {P : Params d m} {T : ℝ}
    {x : MvPolynomial (DVar n d ι) ℝ} (hx : x ∈ ineqs P T)
    (h0 : x.coeff (Finsupp.single (wVar ⟨0, by omega⟩) 1) = 1)
    (h1 : x.coeff (Finsupp.single (wVar ⟨1, by omega⟩) 1) = 1) : x = cardD T := by
  classical
  rcases coeff_w_eq_zero_of_mem hx _ (h0 ▸ one_ne_zero) with h | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact h
  · rw [wD, coeff_X] at h0 h1
    split_ifs at h0 h1 with e0 e1
    · rw [Finsupp.single_left_inj one_ne_zero, Sum.inl.injEq, Sum.inl.injEq] at e0 e1
      exact absurd (e0.symm.trans e1) (by simp [Fin.ext_iff])
    all_goals linarith
  · rw [coeff_sub', ← C_1, coeff_C_of_ne_zero (by simp), wD, coeff_X] at h0
    split_ifs at h0 <;> norm_num at h0

/-- `cardD T` is a member of `ineqs P T'` only for `T' = T`. -/
theorem eq_of_cardD_mem [Fintype ι] (hn : 2 ≤ n) {P : Params d m} {T T' : ℝ}
    (h : cardD (n := n) (d := d) (ι := ι) T ∈ ineqs P T') : T = T' := by
  have e := congrArg (fun q : MvPolynomial (DVar n d ι) ℝ ↦ q.coeff 0) (eq_cardD_of_coeff hn h (coeff_cardD_w _ _) (coeff_cardD_w _ _))
  rw [coeff_cardD_zero, coeff_cardD_zero] at e
  linarith

theorem cardD_not_mem_ineqs [Fintype ι] (hn : 2 ≤ n) {P : Params d m} {T T' : ℝ}
    (hT : T ≠ T') : cardD (n := n) (d := d) (ι := ι) T ∉ ineqs P T' :=
  fun h ↦ hT (eq_of_cardD_mem hn h)

/-- **Identification of the `ℓ₁` constraint.** The only member of `ineqs P T` with coefficient
`-1` at `s_{j₀}` is `gL P.L`. -/
theorem eq_gL_of_coeff [Fintype ι] {P : Params d m} {T : ℝ} {x : MvPolynomial (DVar n d ι) ℝ}
    (hx : x ∈ ineqs P T) (j₀ : Fin d) (h : x.coeff (Finsupp.single (sVar j₀) 1) = -1) :
    x = gL P.L := by
  classical
  simp only [ineqs, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_range] at hx
  have hz : ∀ q : MvPolynomial (DVar n d ι) ℝ, q ∈ supported ℝ {u | u ≠ sVar j₀} →
      q.coeff (Finsupp.single (sVar j₀) 1) = 0 := fun q hq ↦
    coeff_single_eq_zero_of_mem_supported hq
  have hne : (0 : ℝ) ≠ -1 := by norm_num
  rcases hx with (((((((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨j, rfl⟩) |
      ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
  · exact absurd ((coeff_ballP_single _ _).symm.trans h) hne
  · exact absurd ((hz _ (by unfold cardD wD; supp_tac)).symm.trans h) hne
  · rfl
  · exact absurd ((hz _ (by unfold normR muT cand; supp_tac)).symm.trans h) hne
  · exact absurd ((hz _ (by unfold normA sketchP muT cand; supp_tac)).symm.trans h) hne
  · exact absurd ((hz _ (by unfold topK lamV tV cand; supp_tac)).symm.trans h) hne
  · exact absurd ((hz _ (by unfold wD; supp_tac)).symm.trans h) hne
  · exact absurd ((hz _ (by unfold wD; supp_tac)).symm.trans h) hne
  · rw [coeff_sub', hz (muT j) (by unfold muT cand; supp_tac), sV, cand, coeff_X] at h
    split_ifs at h <;> norm_num at h
  · rw [coeff_add', hz (muT j) (by unfold muT cand; supp_tac), sV, cand, coeff_X] at h
    split_ifs at h <;> norm_num at h
  · exact absurd ((hz _ (by unfold yT muT meanD yD cand; supp_tac)).symm.trans h) hne
  · exact absurd ((hz _ (by unfold tV cand; supp_tac)).symm.trans h) hne
  · exact absurd ((hz _ (by unfold tV yT lamV cand; supp_tac)).symm.trans h) hne

/-- For `d ≥ 1`, `gL L` is a member of `ineqs P T` only for `L = P.L`. -/
theorem eq_of_gL_mem [Fintype ι] (hd : 1 ≤ d) {P : Params d m} {T L : ℝ}
    (h : gL (n := n) (ι := ι) L ∈ ineqs P T) : L = P.L := by
  have e := congrArg (fun q : MvPolynomial (DVar n d ι) ℝ ↦ q.coeff 0) (eq_gL_of_coeff h ⟨0, hd⟩ (coeff_gL_s _ _))
  rwa [coeff_gL_zero, coeff_gL_zero] at e

theorem gL_not_mem_ineqs [Fintype ι] (hd : 1 ≤ d) {P : Params d m} {T L : ℝ} (hL : L ≠ P.L) :
    gL (n := n) (ι := ι) L ∉ ineqs P T :=
  fun h ↦ hL (eq_of_gL_mem hd h)

/-- The members of `ineqs P T'` other than `cardD T'` are members of `ineqs P T`. -/
theorem mem_ineqs_of_ne_cardD [Fintype ι] {P : Params d m} {T T' : ℝ}
    {x : MvPolynomial (DVar n d ι) ℝ} (hx : x ∈ ineqs P T') (hne : x ≠ cardD T') :
    x ∈ ineqs P T := by
  simp only [ineqs, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_range] at hx ⊢
  rcases hx with (((((((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨j, rfl⟩) |
      ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
  all_goals first | exact absurd rfl hne | simp

/-- The members of `ineqs {P with L := L'} T` other than `gL L'` are members of `ineqs P T`. -/
theorem mem_ineqs_of_ne_gL [Fintype ι] {P : Params d m} {T L' : ℝ}
    {x : MvPolynomial (DVar n d ι) ℝ} (hx : x ∈ ineqs { P with L := L' } T) (hne : x ≠ gL L') :
    x ∈ ineqs P T := by
  simp only [ineqs, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_range] at hx ⊢
  rcases hx with (((((((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨j, rfl⟩) |
      ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
  all_goals first | exact absurd rfl hne | simp

/-! ### Norm facts (N3, N4) -/

/-- `cardD T = cardD T' + (T - T')`. -/
theorem cardD_eq_add (T T' : ℝ) :
    cardD (n := n) (d := d) (ι := ι) T = cardD T' + C (T - T') := by
  unfold cardD
  rw [add_assoc, ← C_add]
  congr 2
  ring

/-- **N3, lower bound.** `‖cardD T‖₂ ≥ √n`: the coefficients at `w₁, …, wₙ` are `1`. -/
theorem sqrt_le_coeffNorm_cardD (T : ℝ) :
    Real.sqrt n ≤ coeffNorm (cardD (n := n) (d := d) (ι := ι) T) := by
  classical
  set U := (Finset.univ : Finset (Fin n)).image
    (fun i ↦ Finsupp.single (wVar (d := d) (ι := ι) i) 1)
  have hinj : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ j ∈ (Finset.univ : Finset (Fin n)),
      Finsupp.single (wVar (d := d) (ι := ι) i) 1 = Finsupp.single (wVar j) 1 → i = j := by
    intro i _ j _ h
    rw [Finsupp.single_left_inj one_ne_zero, Sum.inl.injEq, Sum.inl.injEq] at h
    exact h
  have hU : ∑ x ∈ U, (cardD (n := n) (d := d) (ι := ι) T).coeff x ^ 2 = n := by
    rw [Finset.sum_image hinj]
    simp [coeff_cardD_w]
  rw [coeffNorm_eq_of_support_subset
    (Finset.subset_union_left : (cardD (n := n) (d := d) (ι := ι) T).support ⊆ _ ∪ U)]
  refine Real.sqrt_le_sqrt ?_
  rw [← hU]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
    fun _ _ _ ↦ sq_nonneg _

/-- **N3, shift.** `‖cardD T‖₂ ≤ ‖cardD T'‖₂ + |T - T'|`. -/
theorem coeffNorm_cardD_le (T T' : ℝ) :
    coeffNorm (cardD (n := n) (d := d) (ι := ι) T) ≤
      coeffNorm (cardD (n := n) (d := d) (ι := ι) T') + |T - T'| := by
  rw [cardD_eq_add T T']
  exact (coeffNorm_add_le _ _).trans (by rw [coeffNorm_C])

/-- `gL L' = gL L + (L' - L)`. -/
theorem gL_eq_add (L L' : ℝ) : gL (n := n) (d := d) (ι := ι) L' = gL L + C (L' - L) := by
  unfold gL
  rw [sub_add_eq_add_sub, ← C_add]
  congr 2
  ring

open Classical in
/-- The support of `gL L` lies in `{0} ∪ {s₁, …, s_d}`. -/
theorem support_gL_subset (L : ℝ) :
    (gL (n := n) (d := d) (ι := ι) L).support ⊆
      insert 0 ((Finset.univ : Finset (Fin d)).image
        (fun j ↦ Finsupp.single (sVar (n := n) (ι := ι) j) 1)) := by
  classical
  intro x hx
  by_contra hxU
  rw [Finset.mem_insert, Finset.mem_image, not_or, not_exists] at hxU
  apply mem_support_iff.1 hx
  rw [gL, coeff_sub', coeff_C_of_ne_zero hxU.1, coeff_sum, zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [sV, cand, coeff_X, ite_eq_right fun h ↦ hxU.2 j ⟨Finset.mem_univ _, h⟩]

/-- **N4.** `‖gL L‖₂ = √(d + L²)`. -/
theorem coeffNorm_gL (L : ℝ) :
    coeffNorm (gL (n := n) (d := d) (ι := ι) L) = Real.sqrt (d + L ^ 2) := by
  classical
  rw [coeffNorm_eq_of_support_subset (support_gL_subset L)]
  have h0 : (0 : DVar n d ι →₀ ℕ) ∉ (Finset.univ : Finset (Fin d)).image
      (fun j ↦ Finsupp.single (sVar (n := n) (ι := ι) j) 1) := by
    simp
  have hinj : ∀ i ∈ (Finset.univ : Finset (Fin d)), ∀ j ∈ (Finset.univ : Finset (Fin d)),
      Finsupp.single (sVar (n := n) (ι := ι) i) 1 = Finsupp.single (sVar j) 1 → i = j := by
    intro i _ j _ h
    rw [Finsupp.single_left_inj one_ne_zero] at h
    simpa using h
  rw [Finset.sum_insert h0, Finset.sum_image hinj, coeff_gL_zero]
  simp [coeff_gL_s]
  ring_nf

/-- **N4, consequence.** For `0 ≤ L ≤ L'`: `‖gL L‖₂ + (L' - L) ≤ √2 ‖gL L'‖₂`, since
`(a + Δ)² ≤ 2 (a² + Δ²) ≤ 2 (d + L'²)`. -/
theorem coeffNorm_gL_add_le {L L' : ℝ} (hL : 0 ≤ L) (hLL : L ≤ L') :
    coeffNorm (gL (n := n) (d := d) (ι := ι) L) + (L' - L) ≤
      Real.sqrt 2 * coeffNorm (gL (n := n) (d := d) (ι := ι) L') := by
  rw [coeffNorm_gL, coeffNorm_gL, ← Real.sqrt_mul (by norm_num)]
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ d + L ^ 2 by positivity)
  nlinarith [sq_nonneg (Real.sqrt (d + L ^ 2) - (L' - L)), mul_nonneg hL (sub_nonneg.2 hLL)]

/-! ### Lemma M and Lemma L -/

section Lemmas

variable [Fintype ι] {ℓ : ℕ} {E : PseudoExpectation (DVar n d ι) ℓ} {P : Params d m}
  {eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)} {Xs : Fin n → Vec d}

/-- The inclusion hypothesis of the shift lemma for `T ↦ T + δ`. -/
theorem ineqs_add_subset (hn : 2 ≤ n) (T δ : ℝ) :
    ineqs (n := n) (ι := ι) P (T + δ) ⊆ insert (cardD (T + δ)) (ineqs P T \ {cardD T}) := by
  intro x hx
  by_cases hxe : x = cardD (T + δ)
  · exact Or.inl hxe
  · refine Or.inr ⟨mem_ineqs_of_ne_cardD hx hxe, fun h ↦ hxe ?_⟩
    rw [Set.mem_singleton_iff] at h
    subst h
    exact eq_cardD_of_coeff hn hx (coeff_cardD_w _ _) (coeff_cardD_w _ _)

omit [Fintype ι] in
/-- The slack inequality of Lemma M: `‖cardD T‖₂ + δ ≤ (1 + 2δ/√n) ‖cardD (T + δ)‖₂`. -/
theorem coeffNorm_cardD_add_le (hn : 2 ≤ n) {T δ : ℝ} (hδ : 0 ≤ δ) :
    coeffNorm (cardD (n := n) (d := d) (ι := ι) T) + δ ≤
      (1 + 2 * δ / Real.sqrt n) * coeffNorm (cardD (n := n) (d := d) (ι := ι) (T + δ)) := by
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < n))
  have h1 := coeffNorm_cardD_le (n := n) (d := d) (ι := ι) T (T + δ)
  have h2 := sqrt_le_coeffNorm_cardD (n := n) (d := d) (ι := ι) (T + δ)
  rw [show T - (T + δ) = -δ by ring, abs_neg, abs_of_nonneg hδ] at h1
  have h3 : 2 * δ ≤ 2 * δ / Real.sqrt n * coeffNorm (cardD (n := n) (d := d) (ι := ι) (T + δ)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hsq]
    nlinarith
  nlinarith

/-- **Lemma M** (`DEFICIT.md` §3.1). Raising the threshold from `T` to `T + δ`, `δ ≥ 0`,
multiplies the slack by at most `1 + 2δ/√n`. -/
theorem approxSatisfies_sys_add (hn : 2 ≤ n) {T δ a : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (hE : E.ApproxSatisfies (sys P eqs Xs T) a) :
    E.ApproxSatisfies (sys P eqs Xs (T + δ)) (a * (1 + 2 * δ / Real.sqrt n)) := by
  have hp' : cardD (n := n) (d := d) (ι := ι) (T + δ) = cardD T + C δ := by
    rw [cardD_eq_add (T + δ) T]
    congr 2
    ring
  have hfac : 0 ≤ 2 * δ / Real.sqrt n := by positivity
  refine approxSatisfies_shift (A := sys P eqs Xs T) (A' := sys P eqs Xs (T + δ))
    (p := cardD T) (δ := δ)
    (show cardD T ∈ ineqs P T by simp [ineqs]) hδ hp' (ineqs_add_subset (P := P) hn T δ)
    (fun _ h ↦ h) (hp' ▸ totalDegree_le_add_C _ _)
    (le_mul_of_one_le_right ha (by linarith)) ?_ hE
  calc a * (coeffNorm (cardD T) + δ)
      ≤ a * ((1 + 2 * δ / Real.sqrt n) * coeffNorm (cardD (T + δ))) :=
        mul_le_mul_of_nonneg_left (coeffNorm_cardD_add_le hn hδ) ha
    _ = _ := by ring

/-- The inclusion hypothesis of the shift lemma for `L ↦ L'`. -/
theorem ineqs_L_subset (hd : 1 ≤ d) (T L' : ℝ) :
    ineqs (n := n) (ι := ι) { P with L := L' } T ⊆ insert (gL L') (ineqs P T \ {gL P.L}) := by
  intro x hx
  by_cases hxe : x = gL L'
  · exact Or.inl hxe
  · refine Or.inr ⟨mem_ineqs_of_ne_gL hx hxe, fun h ↦ hxe ?_⟩
    rw [Set.mem_singleton_iff] at h
    subst h
    exact eq_gL_of_coeff hx ⟨0, hd⟩ (coeff_gL_s _ _)

/-- **Lemma L** (`DEFICIT.md` §3.6). Raising the `ℓ₁` radius from `P.L ≥ 0` to `L' ≥ P.L`
multiplies the slack by at most `√2`. -/
theorem approxSatisfies_sys_L (hd : 1 ≤ d) {T a L' : ℝ} (hL : 0 ≤ P.L) (hLL : P.L ≤ L')
    (ha : 0 ≤ a) (hE : E.ApproxSatisfies (sys P eqs Xs T) a) :
    E.ApproxSatisfies (sys { P with L := L' } eqs Xs T) (Real.sqrt 2 * a) := by
  have hp' : gL (n := n) (d := d) (ι := ι) L' = gL P.L + C (L' - P.L) := gL_eq_add _ _
  have h2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  refine approxSatisfies_shift (A := sys P eqs Xs T) (A' := sys { P with L := L' } eqs Xs T)
    (p := gL P.L) (δ := L' - P.L)
    (show gL P.L ∈ ineqs P T by simp [ineqs]) (sub_nonneg.2 hLL) hp'
    (ineqs_L_subset (P := P) hd T L')
    (fun _ h ↦ h) (hp' ▸ totalDegree_le_add_C _ _) (le_mul_of_one_le_left ha h2) ?_ hE
  calc a * (coeffNorm (gL P.L) + (L' - P.L))
      ≤ a * (Real.sqrt 2 * coeffNorm (gL L')) :=
        mul_le_mul_of_nonneg_left (coeffNorm_gL_add_le hL hLL) ha
    _ = _ := by ring

end Lemmas

end Program

end SparseMean.Deficit
