import SparseMean.Deficit.Defs

/-!
# Sensitivity of the deficit program (Lemma S)

`SparseMean/Bit/DEFICIT.md` §3.2 (Lemma S), with the norm facts N1, N2, N5 of §1.6.

For neighbors `X, X'` differing only in record `j`, let `φ = aeval (substJ j)` substitute
`w_j ↦ 0` and `Ẽ' = pEJ E j = Ẽ ∘ φ` (`pESubst`).

* `coeffNorm_aeval_substJ_le` (N1): `‖φ q‖₂ ≤ ‖q‖₂`; `coeffNorm_wD_sq_mul` (N2):
  `‖w_j² q‖₂ = ‖q‖₂` (for every `q`).
* `pEJ_muT`, `meanT_pEJ`, `pEJ_apply_of_not_mem_vars`: `Ẽ'` agrees with `Ẽ` on `μ̃` and on every
  polynomial without `w_j`.
* `approxSatisfies_pEJ` (**Lemma S**, satisfaction part): for `n ≥ 6` and `a ≥ 0`, if `Ẽ`
  satisfies `𝒫^L_T(X)` up to `a` then `Ẽ'` satisfies `𝒫^L_{T+1}(X')` up to `4a`.

The inequality part first removes `w_j` (the product vanishes) and `1 - w_j` (`φ(1 - w_j) = 1`,
and `‖1 - w_j‖₂ = √2 ≥ 1`), then (`ineq_core`) splits off the ball `b` and `c_{T+1}`; the other
members are fixed by `φ` and lie in `ineqs P T` (`ineqs_cases`). With `φ b = b + w_j²` and
`φ c_{T+1} = c_T + (1 - w_j)` the product expands into at most four terms over subsets of
`ineqs P T` without repetition (the members fixed by `φ` differ from `b`, `c_T`, `1 - w_j`, which
are not fixed; `b` differs from `c_T` and `1 - w_j` by degree).
-/

open MvPolynomial SoS
open scoped BigOperators

noncomputable section

namespace SparseMean.Deficit

open Classical

variable {n d m : ℕ} {ι : Type}

/-! ### The substitution `w_j ↦ 0` -/

/-- The variable `w_j`. -/
abbrev vJ (j : Fin n) : DVar n d ι := Sum.inl (Sum.inl j)

/-- The substitution `w_j ↦ 0`, fixing every other indeterminate. -/
def substJ (j : Fin n) (v : DVar n d ι) : MvPolynomial (DVar n d ι) ℝ :=
  if v = Sum.inl (Sum.inl j) then 0 else X v

@[simp] theorem substJ_apply (j : Fin n) (v : DVar n d ι) :
    substJ j v = if v = Sum.inl (Sum.inl j) then 0 else X v := rfl

theorem substJ_deg (j : Fin n) (v : DVar n d ι) : (substJ j v).totalDegree ≤ 1 := by
  unfold substJ; split_ifs <;> simp

@[simp] theorem aeval_substJ_X (j : Fin n) (v : DVar n d ι) :
    aeval (substJ j) (X v : MvPolynomial (DVar n d ι) ℝ) =
      if v = Sum.inl (Sum.inl j) then 0 else X v := by
  simp [substJ]

theorem aeval_substJ_monomial (j : Fin n) (s : DVar n d ι →₀ ℕ) (c : ℝ) :
    aeval (substJ j) (monomial s c) = if s (vJ j) = 0 then monomial s c else 0 := by
  rw [aeval_monomial]
  split_ifs with h
  · rw [monomial_eq, algebraMap_eq]
    congr 1
    refine Finset.prod_congr rfl fun v hv => ?_
    have : v ≠ vJ j := by
      rintro rfl; exact (Finsupp.mem_support_iff.1 hv) h
    simp [substJ, this]
  · have hv : vJ j ∈ s.support := Finsupp.mem_support_iff.2 h
    rw [Finsupp.prod, Finset.prod_eq_zero hv (by simp [substJ, zero_pow h]), mul_zero]

/-- The coefficients of `φ q`: those of `q` at monomials without `w_j`, and `0` elsewhere. -/
theorem coeff_aeval_substJ (j : Fin n) (q : MvPolynomial (DVar n d ι) ℝ)
    (s : DVar n d ι →₀ ℕ) :
    (aeval (substJ j) q).coeff s = if s (vJ j) = 0 then q.coeff s else 0 := by
  induction q using MvPolynomial.induction_on' with
  | monomial t c =>
    rw [aeval_substJ_monomial]
    rcases eq_or_ne t s with rfl | hts
    · by_cases ht : t (vJ j) = 0 <;> simp [ht, coeff_monomial]
    · by_cases ht : t (vJ j) = 0 <;> simp [ht, coeff_monomial, hts]
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, hp, hq]
    split_ifs <;> simp

/-- **(N1)** `‖φ q‖₂ ≤ ‖q‖₂`. -/
theorem coeffNorm_aeval_substJ_le (j : Fin n) (q : MvPolynomial (DVar n d ι) ℝ) :
    coeffNorm (aeval (substJ j) q) ≤ coeffNorm q := by
  have hsupp : (aeval (substJ j) q).support ⊆ q.support := by
    intro s hs
    rw [mem_support_iff, coeff_aeval_substJ] at hs
    rw [mem_support_iff]
    split_ifs at hs
    · exact hs
    · exact absurd rfl hs
  rw [coeffNorm_eq_of_support_subset hsupp, coeffNorm]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun s _ => ?_)
  rw [coeff_aeval_substJ]
  split_ifs <;> simp [sq_nonneg]

/-- `φ` fixes every polynomial without `w_j`. -/
theorem aeval_substJ_of_not_mem_vars (j : Fin n) {q : MvPolynomial (DVar n d ι) ℝ}
    (hq : vJ j ∉ q.vars) : aeval (substJ j) q = q := by
  ext s
  rw [coeff_aeval_substJ]
  split_ifs with h
  · rfl
  · by_contra hne
    exact hq ((mem_vars_iff_mem_support _).2
      ⟨s, mem_support_iff.2 (Ne.symm hne), Finsupp.mem_support_iff.2 h⟩)

/-- **(N2)** `‖w_j² q‖₂ = ‖q‖₂`. -/
theorem coeffNorm_wD_sq_mul (j : Fin n) (q : MvPolynomial (DVar n d ι) ℝ) :
    coeffNorm (wD j ^ 2 * q) = coeffNorm q := by
  rw [wD, X_pow_eq_monomial, coeffNorm_monomial_mul]

theorem aeval_substJ_wD (j i : Fin n) :
    aeval (substJ (d := d) (ι := ι) j) (wD i) = if i = j then 0 else wD i := by
  by_cases h : i = j
  · subst h; simp [wD]
  · simp [wD, h]

theorem aeval_substJ_one_sub_wD (j : Fin n) :
    aeval (substJ (d := d) (ι := ι) j) (1 - wD j) = 1 := by
  simp [wD]

theorem sum_eq_sub_of_eq_zero {α M : Type*} [Fintype α] [AddCommGroup M] (f g : α → M) (a : α)
    (ha : g a = 0) (h : ∀ x, x ≠ a → g x = f x) : ∑ x, g x = ∑ x, f x - f a := by
  rw [← Finset.add_sum_erase _ g (Finset.mem_univ a), ← Finset.add_sum_erase _ f (Finset.mem_univ a),
    ha, Finset.sum_congr rfl (fun x hx => h x (Finset.ne_of_mem_erase hx))]
  abel

theorem aeval_substJ_cardD (j : Fin n) (T : ℝ) :
    aeval (substJ (d := d) (ι := ι) j) (cardD T) = cardD T - wD j := by
  have h := sum_eq_sub_of_eq_zero (fun i : Fin n => (wD i : MvPolynomial (DVar n d ι) ℝ))
    (fun i => aeval (substJ j) (wD i)) j (by simp [aeval_substJ_wD])
    (fun i hi => by simp [aeval_substJ_wD, hi])
  unfold cardD
  rw [map_add, map_sum, aeval_C, algebraMap_eq, h]
  ring

theorem cardD_add_one (T : ℝ) :
    (cardD (T + 1) : MvPolynomial (DVar n d ι) ℝ) = cardD T + 1 := by
  unfold cardD
  rw [show T + 1 - (n : ℝ) = (T - n) + 1 by ring, C_add, C_1]
  ring

/-! ### The images of the inequalities -/

section Ineqs

variable [Fintype ι]

theorem aeval_substJ_ballP (j : Fin n) (B : ℝ) :
    aeval (substJ (d := d) (ι := ι) j) (ballP B) = ballP B + wD j ^ 2 := by
  have h := sum_eq_sub_of_eq_zero (fun v : DVar n d ι => (X v : MvPolynomial _ ℝ) ^ 2)
    (fun v => aeval (substJ j) ((X v : MvPolynomial _ ℝ) ^ 2)) (vJ j) (by simp)
    (fun v hv => by simp [hv])
  unfold ballP
  rw [map_sub, map_sum, aeval_C, algebraMap_eq, h]
  simp only [wD]
  ring

/-- The members of `ineqs P T`: the ball, the cardinality constraint, `w_j`, `1 - w_j`, and
members fixed by `φ` that lie in `ineqs P T'` for every `T'`. -/
theorem ineqs_cases (P : Params d m) {T : ℝ} {p : MvPolynomial (DVar n d ι) ℝ}
    (hp : p ∈ ineqs P T) (j : Fin n) :
    p = ballP P.ball ∨ p = cardD T ∨ p = wD j ∨ p = 1 - wD j ∨
      (aeval (substJ j) p = p ∧ ∀ T', p ∈ ineqs P T') := by
  simp only [ineqs, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_range] at hp
  rcases hp with ((((((hA | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩) | ⟨k, rfl⟩) |
    ⟨k, rfl⟩) | ⟨k, rfl⟩
  · rcases hA with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, fun T' => by simp [ineqs]⟩)))
      simp [gL, sV, cand]
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, fun T' => by simp [ineqs]⟩)))
      simp [normR, muT, cand]
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, fun T' => by simp [ineqs]⟩)))
      simp [normA, sketchP, muT, cand]
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, fun T' => by simp [ineqs]⟩)))
      simp [topK, lamV, tV, cand]
  · by_cases hij : i = j
    · subst hij; exact Or.inr (Or.inr (Or.inl rfl))
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, fun T' => by simp [ineqs]⟩)))
      simp [aeval_substJ_wD, hij]
  · by_cases hij : i = j
    · subst hij; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, fun T' => by simp [ineqs]⟩)))
      simp [aeval_substJ_wD, hij]
  all_goals refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, fun T' => by simp [ineqs]⟩)))
  · simp [sV, muT, cand]
  · simp [sV, muT, cand]
  · simp [yT, muT, meanD, yD, cand]
  · simp [tV, cand]
  · simp [tV, yT, lamV, cand]

end Ineqs

theorem aeval_substJ_cardD_succ (j : Fin n) (T : ℝ) :
    aeval (substJ (d := d) (ι := ι) j) (cardD (T + 1)) = cardD T + (1 - wD j) := by
  rw [aeval_substJ_cardD, cardD_add_one]; ring

/-! ### Norms and degrees -/

theorem coeffNorm_one_sub_wD (j : Fin n) :
    coeffNorm (1 - wD j : MvPolynomial (DVar n d ι) ℝ) = Real.sqrt 2 := by
  have hne : (0 : DVar n d ι →₀ ℕ) ≠ Finsupp.single (vJ j) 1 := by
    intro h; have := congrArg (fun f => f (vJ j)) h; simp at this
  have hsupp : (1 - wD j : MvPolynomial (DVar n d ι) ℝ).support ⊆
      {0, Finsupp.single (vJ j) 1} := by
    intro s hs
    rw [mem_support_iff] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h
    push Not at h
    apply hs
    simp [wD, coeff_X, coeff_one, Ne.symm h.1, Ne.symm h.2]
  rw [coeffNorm_eq_of_support_subset hsupp, Finset.sum_pair hne]
  congr 1
  simp [wD, coeff_X, coeff_one, hne, Ne.symm hne]
  norm_num

theorem totalDegree_one_sub_wD_le (j : Fin n) :
    (1 - wD j : MvPolynomial (DVar n d ι) ℝ).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (max_le (by simp) (by simp [wD]))

theorem totalDegree_cardD_le (T : ℝ) :
    (cardD T : MvPolynomial (DVar n d ι) ℝ).totalDegree ≤ 1 := by
  unfold cardD
  refine (totalDegree_add _ _).trans (max_le ?_ (by rw [totalDegree_C]; omega))
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  simp [wD]

theorem zero_ne_single {σ : Type*} (v : σ) {k : ℕ} (hk : k ≠ 0) :
    (0 : σ →₀ ℕ) ≠ Finsupp.single v k := by
  intro h; have := congrArg (fun f => f v) h; simp at this; exact hk this.symm

theorem coeff_cardD_single (T : ℝ) (i : Fin n) :
    (cardD T : MvPolynomial (DVar n d ι) ℝ).coeff (Finsupp.single (vJ i) 1) = 1 := by
  simp [cardD, wD, coeff_X, coeff_C, Finsupp.single_left_inj (one_ne_zero (α := ℕ)),
    zero_ne_single _ (one_ne_zero (α := ℕ))]

theorem one_le_totalDegree_cardD (T : ℝ) (i : Fin n) :
    1 ≤ (cardD T : MvPolynomial (DVar n d ι) ℝ).totalDegree := by
  have h : Finsupp.single (vJ i) 1 ∈ (cardD T : MvPolynomial (DVar n d ι) ℝ).support := by
    rw [mem_support_iff, coeff_cardD_single]; exact one_ne_zero
  simpa using le_totalDegree h

theorem sqrt_le_coeffNorm_cardD_S (T : ℝ) :
    Real.sqrt n ≤ coeffNorm (cardD T : MvPolynomial (DVar n d ι) ℝ) := by
  set W := (Finset.univ : Finset (Fin n)).image
    (fun i => Finsupp.single (vJ (d := d) (ι := ι) i) 1)
  have hW : W ⊆ (cardD T : MvPolynomial (DVar n d ι) ℝ).support := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    rw [mem_support_iff, coeff_cardD_single]; exact one_ne_zero
  have hinj : ∀ a ∈ (Finset.univ : Finset (Fin n)), ∀ b ∈ (Finset.univ : Finset (Fin n)),
      Finsupp.single (vJ (d := d) (ι := ι) a) 1 = Finsupp.single (vJ b) 1 → a = b := by
    intro a _ b _ h
    simpa using (Finsupp.single_left_inj one_ne_zero).1 h
  unfold coeffNorm
  apply Real.sqrt_le_sqrt
  calc (n : ℝ) = ∑ s ∈ W, (cardD T : MvPolynomial (DVar n d ι) ℝ).coeff s ^ 2 := by
        rw [Finset.sum_image hinj]; simp [coeff_cardD_single]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hW (fun _ _ _ => sq_nonneg _)

theorem coeffNorm_cardD_le_succ (T : ℝ) :
    coeffNorm (cardD T : MvPolynomial (DVar n d ι) ℝ) ≤
      coeffNorm (cardD (T + 1) : MvPolynomial (DVar n d ι) ℝ) + 1 := by
  have e : (cardD T : MvPolynomial (DVar n d ι) ℝ) = cardD (T + 1) + -1 := by
    rw [cardD_add_one]; ring
  rw [e]
  exact (coeffNorm_add_le _ _).trans (by simp)

/-- `‖c_T‖ + √2 ≤ 2 ‖c_{T+1}‖` for `n ≥ 6`. -/
theorem coeffNorm_cardD_add_sqrt_two_le (hn : 6 ≤ n) (T : ℝ) :
    coeffNorm (cardD T : MvPolynomial (DVar n d ι) ℝ) + Real.sqrt 2 ≤
      2 * coeffNorm (cardD (T + 1) : MvPolynomial (DVar n d ι) ℝ) := by
  have h1 := coeffNorm_cardD_le_succ (n := n) (d := d) (ι := ι) T
  have h2 := sqrt_le_coeffNorm_cardD_S (n := n) (d := d) (ι := ι) (T + 1)
  have h6 : Real.sqrt 6 ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have h3 : 1 + Real.sqrt 2 ≤ Real.sqrt 6 := by
    rw [Real.le_sqrt (by positivity) (by norm_num)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  linarith

section Ball

variable [Fintype ι]

theorem coeff_ballP_single_S (B : ℝ) (j : Fin n) :
    (ballP B : MvPolynomial (DVar n d ι) ℝ).coeff (Finsupp.single (vJ j) 2) = -1 := by
  simp [ballP, X_pow_eq_monomial, coeff_monomial, coeff_C,
    Finsupp.single_left_inj (two_ne_zero (α := ℕ)), zero_ne_single _ (two_ne_zero (α := ℕ))]

theorem one_le_coeffNorm_ballP (B : ℝ) (j : Fin n) :
    1 ≤ coeffNorm (ballP B : MvPolynomial (DVar n d ι) ℝ) := by
  have := abs_coeff_le_coeffNorm (ballP B : MvPolynomial (DVar n d ι) ℝ)
    (Finsupp.single (vJ j) 2)
  rwa [coeff_ballP_single_S, abs_neg, abs_one] at this

theorem two_le_totalDegree_ballP (B : ℝ) (j : Fin n) :
    2 ≤ (ballP B : MvPolynomial (DVar n d ι) ℝ).totalDegree := by
  have h : Finsupp.single (vJ j) 2 ∈ (ballP B : MvPolynomial (DVar n d ι) ℝ).support := by
    rw [mem_support_iff, coeff_ballP_single_S]; norm_num
  simpa using le_totalDegree h

end Ball

/-! ### Splitting a product at two members -/

theorem prod_split {α M : Type*} [DecidableEq α] [CommMonoid M] (S : Finset α) (b c : α)
    (f : α → M) : ∏ x ∈ S, f x = (if b ∈ S then f b else 1) *
      ((if c ∈ S.erase b then f c else 1) * ∏ x ∈ (S.erase b).erase c, f x) := by
  have h1 : ∏ x ∈ S, f x = (if b ∈ S then f b else 1) * ∏ x ∈ S.erase b, f x := by
    split_ifs with h
    · exact (Finset.mul_prod_erase S f h).symm
    · rw [Finset.erase_eq_of_notMem h, one_mul]
  have h2 : ∏ x ∈ S.erase b, f x = (if c ∈ S.erase b then f c else 1) *
      ∏ x ∈ (S.erase b).erase c, f x := by
    split_ifs with h
    · exact (Finset.mul_prod_erase _ f h).symm
    · rw [Finset.erase_eq_of_notMem h, one_mul]
  rw [h1, h2]

theorem sum_split {α M : Type*} [DecidableEq α] [AddCommMonoid M] (S : Finset α) (b c : α)
    (f : α → M) : ∑ x ∈ S, f x = (if b ∈ S then f b else 0) +
      ((if c ∈ S.erase b then f c else 0) + ∑ x ∈ (S.erase b).erase c, f x) := by
  have h1 : ∑ x ∈ S, f x = (if b ∈ S then f b else 0) + ∑ x ∈ S.erase b, f x := by
    split_ifs with h
    · exact (Finset.add_sum_erase S f h).symm
    · rw [Finset.erase_eq_of_notMem h, zero_add]
  have h2 : ∑ x ∈ S.erase b, f x = (if c ∈ S.erase b then f c else 0) +
      ∑ x ∈ (S.erase b).erase c, f x := by
    split_ifs with h
    · exact (Finset.add_sum_erase _ f h).symm
    · rw [Finset.erase_eq_of_notMem h, zero_add]
  rw [h1, h2]

/-! ### The inequalities: the core case (no `w_j`, no `1 - w_j`) -/

section Core

variable [Fintype ι] {ℓ : ℕ}

theorem ineq_core (P : Params d m) (eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ))
    (Xs : Fin n → Vec d) (T : ℝ) (hn : 6 ≤ n) {E : PseudoExpectation (DVar n d ι) ℓ} {a : ℝ}
    (ha : 0 ≤ a) (hE : E.ApproxSatisfies (sys P eqs Xs T) a) (j : Fin n)
    (S : Finset (MvPolynomial (DVar n d ι) ℝ)) (hS : (↑S : Set (MvPolynomial (DVar n d ι) ℝ)) ⊆ ineqs P (T + 1))
    (hw : wD j ∉ S) (hu : 1 - wD j ∉ S) (s : MvPolynomial (DVar n d ι) ℝ) (hs : IsSumSq s)
    (hd : s.totalDegree + ∑ p ∈ S, p.totalDegree ≤ ℓ) :
    -(4 * a * coeffNorm s * ∏ p ∈ S, coeffNorm p) ≤
      E (aeval (substJ j) s * ∏ p ∈ S, aeval (substJ j) p) := by
  -- notation: `b` ball, `c` = `c_{T+1}`, `cT` = `c_T`, `u = 1 - w_j`, `w = w_j`
  have hφs : IsSumSq (aeval (substJ j) s) := isSumSq_map (aeval (substJ j)).toRingHom hs
  have hφdeg : (aeval (substJ j) s).totalDegree ≤ s.totalDegree :=
    totalDegree_aeval_le_one (substJ_deg j) s
  have hφn : coeffNorm (aeval (substJ j) s) ≤ coeffNorm s := coeffNorm_aeval_substJ_le j s
  set S0 := (S.erase (ballP P.ball)).erase (cardD (T + 1)) with hS0_def
  have hS0 : ∀ p ∈ S0, aeval (substJ j) p = p ∧ p ∈ ineqs P T := by
    intro p hp
    have hp2 := Finset.mem_of_mem_erase hp
    have hpc := Finset.ne_of_mem_erase hp
    have hpb := Finset.ne_of_mem_erase hp2
    have hpS := Finset.mem_of_mem_erase hp2
    rcases ineqs_cases P (hS hpS) j with h | h | h | h | ⟨h1, h2⟩
    · exact absurd h hpb
    · exact absurd h hpc
    · exact absurd (h ▸ hpS) hw
    · exact absurd (h ▸ hpS) hu
    · exact ⟨h1, h2 T⟩
  have hS0sub : ((S0 : Set (MvPolynomial (DVar n d ι) ℝ))) ⊆ ineqs P T :=
    fun p hp => (hS0 p hp).2
  have hprod0 : ∏ p ∈ S0, aeval (substJ j) p = ∏ p ∈ S0, p :=
    Finset.prod_congr rfl fun p hp => (hS0 p hp).1
  have hw0 : (wD j : MvPolynomial (DVar n d ι) ℝ) ≠ 0 := X_ne_zero _
  have hbS0 : ballP P.ball ∉ S0 := fun h => by
    have := (hS0 _ h).1
    rw [aeval_substJ_ballP] at this
    exact pow_ne_zero 2 hw0 (by linear_combination this)
  have hcT0 : cardD T ∉ S0 := fun h => by
    have := (hS0 _ h).1
    rw [aeval_substJ_cardD] at this
    exact hw0 (by linear_combination -this)
  have hu0 : 1 - wD j ∉ S0 := fun h => by
    have := (hS0 _ h).1
    rw [aeval_substJ_one_sub_wD] at this
    exact hw0 (by linear_combination this)
  have hbdeg := two_le_totalDegree_ballP (d := d) (ι := ι) P.ball j
  have hcdeg := one_le_totalDegree_cardD (d := d) (ι := ι) (T + 1) j
  have hcTdeg := totalDegree_cardD_le (n := n) (d := d) (ι := ι) T
  have hudeg := totalDegree_one_sub_wD_le (d := d) (ι := ι) j
  have hbcT : ballP P.ball ≠ cardD T := fun h => by rw [h] at hbdeg; omega
  have hbu : ballP P.ball ≠ 1 - wD j := fun h => by rw [h] at hbdeg; omega
  have hbT : ballP P.ball ∈ ineqs (n := n) (ι := ι) P T := by simp [ineqs]
  have hcTT : cardD T ∈ ineqs (n := n) (ι := ι) P T := by simp [ineqs]
  have huT : 1 - wD j ∈ ineqs (n := n) (ι := ι) P T := by simp [ineqs]
  have hnb := one_le_coeffNorm_ballP (d := d) (ι := ι) P.ball j
  have hnu := coeffNorm_one_sub_wD (d := d) (ι := ι) j
  have hncc := coeffNorm_cardD_add_sqrt_two_le (d := d) (ι := ι) hn T
  have hPi : 0 ≤ ∏ p ∈ S0, coeffNorm p := Finset.prod_nonneg fun p _ => coeffNorm_nonneg p
  have hs' : IsSumSq (aeval (substJ j) s * wD j ^ 2) :=
    hφs.mul (by rw [sq]; exact IsSumSq.mul_self _)
  have hs'n : coeffNorm (aeval (substJ j) s * wD j ^ 2) = coeffNorm (aeval (substJ j) s) := by
    rw [mul_comm]; exact coeffNorm_wD_sq_mul j _
  have hs'deg : (aeval (substJ j) s * wD j ^ 2).totalDegree ≤
      (aeval (substJ j) s).totalDegree + 2 :=
    (totalDegree_mul _ _).trans (by rw [wD, totalDegree_X_pow])
  have hφn0 := coeffNorm_nonneg (aeval (substJ j) s)
  have hsn0 := coeffNorm_nonneg s
  have hnc0 := coeffNorm_nonneg (cardD (T + 1) : MvPolynomial (DVar n d ι) ℝ)
  have hncT0 := coeffNorm_nonneg (cardD T : MvPolynomial (DVar n d ι) ℝ)
  have hs20 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  rw [prod_split S (ballP P.ball) (cardD (T + 1)) (fun p => aeval (substJ j) p),
    prod_split S (ballP P.ball) (cardD (T + 1)) coeffNorm, ← hS0_def, hprod0]
  rw [sum_split S (ballP P.ball) (cardD (T + 1)) totalDegree, ← hS0_def] at hd
  by_cases hbS : ballP P.ball ∈ S <;> by_cases hcS : cardD (T + 1) ∈ S.erase (ballP P.ball) <;>
    simp only [hbS, hcS, ↓reduceIte, one_mul, zero_add] at hd ⊢
  · -- both the ball and the cardinality constraint: four terms
    rw [aeval_substJ_ballP, aeval_substJ_cardD_succ]
    have e : aeval (substJ j) s * ((ballP P.ball + wD j ^ 2) *
        ((cardD T + (1 - wD j)) * ∏ p ∈ S0, p)) =
        aeval (substJ j) s * (ballP P.ball * (cardD T * ∏ p ∈ S0, p)) +
        aeval (substJ j) s * (ballP P.ball * ((1 - wD j) * ∏ p ∈ S0, p)) +
        (aeval (substJ j) s * wD j ^ 2) * (cardD T * ∏ p ∈ S0, p) +
        (aeval (substJ j) s * wD j ^ 2) * ((1 - wD j) * ∏ p ∈ S0, p) := by ring
    rw [e, map_add, map_add, map_add]
    have hb1 : ballP P.ball ∉ insert (cardD T) S0 := by simp [hbcT, hbS0]
    have hb2 : ballP P.ball ∉ insert (1 - wD j) S0 := by simp [hbu, hbS0]
    have t1 := hE.1 (insert (ballP P.ball) (insert (cardD T) S0))
      (by rw [Finset.coe_insert, Finset.coe_insert]
          exact Set.insert_subset hbT (Set.insert_subset hcTT hS0sub))
      _ hφs (by rw [Finset.sum_insert hb1, Finset.sum_insert hcT0]; omega)
    have t2 := hE.1 (insert (ballP P.ball) (insert (1 - wD j) S0))
      (by rw [Finset.coe_insert, Finset.coe_insert]
          exact Set.insert_subset hbT (Set.insert_subset huT hS0sub))
      _ hφs (by rw [Finset.sum_insert hb2, Finset.sum_insert hu0]; omega)
    have t3 := hE.1 (insert (cardD T) S0)
      (by rw [Finset.coe_insert]; exact Set.insert_subset hcTT hS0sub)
      _ hs' (by rw [Finset.sum_insert hcT0]; omega)
    have t4 := hE.1 (insert (1 - wD j) S0)
      (by rw [Finset.coe_insert]; exact Set.insert_subset huT hS0sub)
      _ hs' (by rw [Finset.sum_insert hu0]; omega)
    simp only [Finset.prod_insert hb1, Finset.prod_insert hb2, Finset.prod_insert hcT0,
      Finset.prod_insert hu0, hs'n, hnu] at t1 t2 t3 t4
    have key : a * coeffNorm (aeval (substJ j) s) * (∏ p ∈ S0, coeffNorm p) *
        ((coeffNorm (ballP P.ball : MvPolynomial (DVar n d ι) ℝ) + 1) *
          (coeffNorm (cardD T : MvPolynomial (DVar n d ι) ℝ) + Real.sqrt 2)) ≤
        a * coeffNorm s * (∏ p ∈ S0, coeffNorm p) *
        ((2 * coeffNorm (ballP P.ball : MvPolynomial (DVar n d ι) ℝ)) *
          (2 * coeffNorm (cardD (T + 1) : MvPolynomial (DVar n d ι) ℝ))) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφn ha) hPi)
        (mul_le_mul (by linarith) hncc (by positivity) (by linarith)) (by positivity)
        (by positivity)
    linarith
  · -- the ball only: two terms
    rw [aeval_substJ_ballP]
    have e : aeval (substJ j) s * ((ballP P.ball + wD j ^ 2) * ∏ p ∈ S0, p) =
        aeval (substJ j) s * (ballP P.ball * ∏ p ∈ S0, p) +
        (aeval (substJ j) s * wD j ^ 2) * ∏ p ∈ S0, p := by ring
    rw [e, map_add]
    have t1 := hE.1 (insert (ballP P.ball) S0)
      (by rw [Finset.coe_insert]; exact Set.insert_subset hbT hS0sub)
      _ hφs (by rw [Finset.sum_insert hbS0]; omega)
    have t3 := hE.1 S0 hS0sub _ hs' (by omega)
    simp only [Finset.prod_insert hbS0, hs'n] at t1 t3
    have key : a * coeffNorm (aeval (substJ j) s) * (∏ p ∈ S0, coeffNorm p) *
        (coeffNorm (ballP P.ball : MvPolynomial (DVar n d ι) ℝ) + 1) ≤
        a * coeffNorm s * (∏ p ∈ S0, coeffNorm p) *
        (4 * coeffNorm (ballP P.ball : MvPolynomial (DVar n d ι) ℝ)) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφn ha) hPi)
        (by linarith) (by positivity) (by positivity)
    linarith
  · -- the cardinality constraint only: two terms
    rw [aeval_substJ_cardD_succ]
    have e : aeval (substJ j) s * ((cardD T + (1 - wD j)) * ∏ p ∈ S0, p) =
        aeval (substJ j) s * (cardD T * ∏ p ∈ S0, p) +
        aeval (substJ j) s * ((1 - wD j) * ∏ p ∈ S0, p) := by ring
    rw [e, map_add]
    have t1 := hE.1 (insert (cardD T) S0)
      (by rw [Finset.coe_insert]; exact Set.insert_subset hcTT hS0sub)
      _ hφs (by rw [Finset.sum_insert hcT0]; omega)
    have t2 := hE.1 (insert (1 - wD j) S0)
      (by rw [Finset.coe_insert]; exact Set.insert_subset huT hS0sub)
      _ hφs (by rw [Finset.sum_insert hu0]; omega)
    simp only [Finset.prod_insert hcT0, Finset.prod_insert hu0, hnu] at t1 t2
    have key : a * coeffNorm (aeval (substJ j) s) * (∏ p ∈ S0, coeffNorm p) *
        (coeffNorm (cardD T : MvPolynomial (DVar n d ι) ℝ) + Real.sqrt 2) ≤
        a * coeffNorm s * (∏ p ∈ S0, coeffNorm p) *
        (4 * coeffNorm (cardD (T + 1) : MvPolynomial (DVar n d ι) ℝ)) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφn ha) hPi)
        (by linarith) (by positivity) (by positivity)
    linarith
  · -- neither: one term
    have t := hE.1 S0 hS0sub _ hφs (by omega)
    have key : a * coeffNorm (aeval (substJ j) s) * (∏ p ∈ S0, coeffNorm p) ≤
        4 * a * coeffNorm s * (∏ p ∈ S0, coeffNorm p) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφn ha) hPi
      nlinarith [mul_nonneg (mul_nonneg ha hsn0) hPi]
    linarith

end Core

/-! ### The pseudoexpectation `Ẽ' = Ẽ ∘ φ` -/

section PE

variable {ℓ : ℕ}

/-- `Ẽ' = Ẽ ∘ φ`, for the substitution `φ : w_j ↦ 0`. -/
def pEJ (E : PseudoExpectation (DVar n d ι) ℓ) (j : Fin n) : PseudoExpectation (DVar n d ι) ℓ :=
  pESubst E (substJ j) (substJ_deg j)

theorem pEJ_apply (E : PseudoExpectation (DVar n d ι) ℓ) (j : Fin n)
    (f : MvPolynomial (DVar n d ι) ℝ) : pEJ E j f = E (aeval (substJ j) f) := rfl

/-- `Ẽ' p = Ẽ p` for every `p` without `w_j`. -/
theorem pEJ_apply_of_not_mem_vars (E : PseudoExpectation (DVar n d ι) ℓ) (j : Fin n)
    {f : MvPolynomial (DVar n d ι) ℝ} (hf : vJ j ∉ f.vars) : pEJ E j f = E f := by
  rw [pEJ_apply, aeval_substJ_of_not_mem_vars j hf]

/-- `Ẽ'[μ̃ₖ] = Ẽ[μ̃ₖ]`. -/
theorem pEJ_muT (E : PseudoExpectation (DVar n d ι) ℓ) (j : Fin n) (k : Fin d) :
    pEJ E j (muT k) = E (muT k) := by
  simp [pEJ_apply, muT, cand]

theorem meanT_pEJ (E : PseudoExpectation (DVar n d ι) ℓ) (j : Fin n) :
    meanT (pEJ E j) = meanT E := by
  funext k; exact pEJ_muT E j k

end PE

/-! ### The equations -/

/-- Every equation of the `X'`-system is mapped by `φ` to `0`, or is fixed by `φ` and is an
equation of the `X`-system. -/
theorem sys_eq_cases [Fintype ι] (P : Params d m)
    (eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)) {Xs Xs' : Fin n → Vec d} (j : Fin n)
    (hX : ∀ i, i ≠ j → Xs i = Xs' i) (T T' : ℝ) {h : MvPolynomial (DVar n d ι) ℝ}
    (hh : h ∈ (sys P eqs Xs' T').eq) :
    aeval (substJ j) h = 0 ∨ (aeval (substJ j) h = h ∧ h ∈ (sys P eqs Xs T).eq) := by
  simp only [sys, progSystem, Set.mem_image, Set.mem_union, Set.mem_range] at hh
  obtain ⟨h0, (⟨i, rfl⟩ | ⟨⟨i, a⟩, rfl⟩) | ⟨e, he, rfl⟩, rfl⟩ := hh
  · by_cases hij : i = j
    · left; subst hij; simp [wP]
    · right
      refine ⟨by simp [wP, hij], ?_⟩
      simp only [sys, progSystem, Set.mem_image, Set.mem_union, Set.mem_range]
      exact ⟨_, Or.inl (Or.inl ⟨i, rfl⟩), rfl⟩
  · by_cases hij : i = j
    · left; subst hij; simp [wP, yP]
    · right
      refine ⟨by simp [wP, yP, hij], ?_⟩
      simp only [sys, progSystem, Set.mem_image, Set.mem_union, Set.mem_range]
      exact ⟨_, Or.inl (Or.inr ⟨(i, a), rfl⟩), by simp [hX i hij]⟩
  · right
    refine ⟨?_, ?_⟩
    · rw [rename_rename, aeval_rename]
      have : substJ (d := d) (ι := ι) j ∘ (Sum.inl ∘ Sum.inr) = X ∘ (Sum.inl ∘ Sum.inr) := by
        funext v; simp
      rw [this, ← rename_eq_aeval]
    · simp only [sys, progSystem, Set.mem_image, Set.mem_union, Set.mem_range]
      exact ⟨_, Or.inr ⟨e, he, rfl⟩, rfl⟩

/-! ### Lemma S -/

section Main

variable [Fintype ι] {ℓ : ℕ}

/-- The inequalities of `𝒫^L_{T+1}(X')` under `Ẽ'`, up to `4a`. -/
theorem pEJ_ineq (P : Params d m) (eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ))
    (Xs : Fin n → Vec d) (T : ℝ) (hn : 6 ≤ n) {E : PseudoExpectation (DVar n d ι) ℓ} {a : ℝ}
    (ha : 0 ≤ a) (hE : E.ApproxSatisfies (sys P eqs Xs T) a) (j : Fin n)
    (S : Finset (MvPolynomial (DVar n d ι) ℝ))
    (hS : (↑S : Set (MvPolynomial (DVar n d ι) ℝ)) ⊆ ineqs P (T + 1))
    (s : MvPolynomial (DVar n d ι) ℝ) (hs : IsSumSq s)
    (hd : s.totalDegree + ∑ p ∈ S, p.totalDegree ≤ ℓ) :
    -(4 * a * coeffNorm s * ∏ p ∈ S, coeffNorm p) ≤ pEJ E j (s * ∏ p ∈ S, p) := by
  rw [pEJ_apply, map_mul, map_prod]
  have hsn := coeffNorm_nonneg s
  by_cases hw : wD j ∈ S
  · rw [Finset.prod_eq_zero (f := fun p => aeval (substJ j) p) hw (by simp [wD]), mul_zero,
      map_zero]
    have : 0 ≤ 4 * a * coeffNorm s * ∏ p ∈ S, coeffNorm p :=
      mul_nonneg (by positivity) (Finset.prod_nonneg fun p _ => coeffNorm_nonneg p)
    linarith
  · have hP : ∏ p ∈ S, aeval (substJ j) p =
        ∏ p ∈ S.erase (1 - wD j), aeval (substJ j) p := by
      by_cases hu : 1 - wD j ∈ S
      · rw [← Finset.mul_prod_erase S _ hu, aeval_substJ_one_sub_wD, one_mul]
      · rw [Finset.erase_eq_of_notMem hu]
    have hN : ∏ p ∈ S.erase (1 - wD j), coeffNorm p ≤ ∏ p ∈ S, coeffNorm p := by
      by_cases hu : 1 - wD j ∈ S
      · rw [← Finset.mul_prod_erase S _ hu, coeffNorm_one_sub_wD]
        refine le_mul_of_one_le_left (Finset.prod_nonneg fun p _ => coeffNorm_nonneg p) ?_
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_le_sqrt (by norm_num)
      · rw [Finset.erase_eq_of_notMem hu]
    have hD : ∑ p ∈ S.erase (1 - wD j), p.totalDegree ≤ ∑ p ∈ S, p.totalDegree :=
      Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    have core := ineq_core P eqs Xs T hn ha hE j (S.erase (1 - wD j))
      ((Finset.coe_subset.2 (Finset.erase_subset _ _)).trans hS)
      (fun h => hw (Finset.mem_of_mem_erase h)) (Finset.notMem_erase _ _) s hs (by omega)
    rw [hP]
    have : 4 * a * coeffNorm s * ∏ p ∈ S.erase (1 - wD j), coeffNorm p ≤
        4 * a * coeffNorm s * ∏ p ∈ S, coeffNorm p :=
      mul_le_mul_of_nonneg_left hN (by positivity)
    linarith

/-- **Lemma S** (`DEFICIT.md` §3.2), the satisfaction part: for neighbors `X, X'` differing only
in record `j` and `n ≥ 6`, if `Ẽ` satisfies `𝒫^L_T(X)` up to `a ≥ 0`, then `Ẽ' = Ẽ ∘ φ`
(`φ : w_j ↦ 0`) satisfies `𝒫^L_{T+1}(X')` up to `4a`. -/
theorem approxSatisfies_pEJ (P : Params d m) (eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ))
    {Xs Xs' : Fin n → Vec d} (j : Fin n) (hX : ∀ i, i ≠ j → Xs i = Xs' i) (hn : 6 ≤ n)
    {a : ℝ} (ha : 0 ≤ a) (T : ℝ) {E : PseudoExpectation (DVar n d ι) ℓ}
    (hE : E.ApproxSatisfies (sys P eqs Xs T) a) :
    (pEJ E j).ApproxSatisfies (sys P eqs Xs' (T + 1)) (4 * a) := by
  refine ⟨fun S hS s hs hd => pEJ_ineq P eqs Xs T hn ha hE j S hS s hs hd,
    fun h hh r hd => ?_⟩
  rw [pEJ_apply, map_mul]
  have hrn := coeffNorm_aeval_substJ_le j r
  have hrdeg := totalDegree_aeval_le_one (substJ_deg j) r
  have hhn := coeffNorm_nonneg h
  have hr0 := coeffNorm_nonneg r
  have h0 : 0 ≤ a * coeffNorm r * coeffNorm h := by positivity
  rcases sys_eq_cases P eqs j hX T (T + 1) hh with h1 | ⟨h1, h2⟩
  · rw [h1, mul_zero, map_zero, abs_zero]; linarith
  · rw [h1]
    have t := hE.2 h h2 (aeval (substJ j) r) (by omega)
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrn ha) hhn
    linarith

end Main

end SparseMean.Deficit
