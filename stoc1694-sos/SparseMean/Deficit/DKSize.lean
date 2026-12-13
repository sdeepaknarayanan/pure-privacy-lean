import SparseMean.SoS.DK

/-!
# (P2) with a size bound uniform in the direction `u`

`dk_derive` proves `𝒱_Y ⊢₂ {uᵀ Σ_Y u ≤ 1 + η log(1/η)}` for every `k`-sparse unit vector `u`,
with a size depending on `u`. Its certificate is `∑ₘ f^m (b - h)ₘ + ∑ⱼ qⱼ(f)² + g(f) ∑ⱼ q'ⱼ(f)²`
at `f = (u, 𝟙_{supp u})`. Every entry of `f` has absolute value at most `1`, and `0 ≤ g(f) ≤ k`,
so the size is at most

`Zdk = ∑ₘ ‖(b - h)ₘ‖₁ + |Mon 2|³ + k |Mon ((4 - deg g)/2)|³`,

which does not depend on `u` (`dk_derive_sized`). The first sum is the `ℓ₁` norm `tnorm` of all
coefficients of `b - h`, a polynomial in `v, z` with coefficients polynomials in `Y` and the
auxiliaries. It is bounded through the structure of `b` and `h` (`tnorm_resPoly_le`), which gives

`Zdk ≤ |1 + η log(1/η)| + 4d² + (5d + 1)(2d + 1)⁴ + (d + 2k + 2)(2d + 1)⁶`

(`Zdk_le`, `dk_derive_poly`), a bound free of `n` and of the data.
-/

open MvPolynomial SoS
open scoped BigOperators

noncomputable section

namespace SparseMean

/-! ### The `ℓ₁` norm of all coefficients of a polynomial with polynomial coefficients -/

section TNorm

variable {σ τ : Type*}

/-- `∑ₘ ‖Pₘ‖₁`, the sum of the `ℓ₁` norms of the (polynomial) coefficients of `P`. -/
def tnorm (P : MvPolynomial σ (MvPolynomial τ ℝ)) : ℝ :=
  ∑ m ∈ P.support, coeffNorm1 (P.coeff m)

theorem tnorm_nonneg (P : MvPolynomial σ (MvPolynomial τ ℝ)) : 0 ≤ tnorm P :=
  Finset.sum_nonneg fun _ _ => coeffNorm1_nonneg _

theorem tnorm_eq_of_support_subset {P : MvPolynomial σ (MvPolynomial τ ℝ)}
    {U : Finset (σ →₀ ℕ)} (h : P.support ⊆ U) : tnorm P = ∑ m ∈ U, coeffNorm1 (P.coeff m) := by
  unfold tnorm
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [notMem_support_iff.1 hm, coeffNorm1_zero]

theorem tnorm_add_le (P Q : MvPolynomial σ (MvPolynomial τ ℝ)) :
    tnorm (P + Q) ≤ tnorm P + tnorm Q := by
  classical
  set U := P.support ∪ Q.support
  rw [tnorm_eq_of_support_subset (support_add.trans le_rfl : (P + Q).support ⊆ U),
    tnorm_eq_of_support_subset (Finset.subset_union_left : P.support ⊆ U),
    tnorm_eq_of_support_subset (Finset.subset_union_right : Q.support ⊆ U),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp]
  exact coeffNorm1_add_le _ _

theorem tnorm_neg (P : MvPolynomial σ (MvPolynomial τ ℝ)) : tnorm (-P) = tnorm P := by
  unfold tnorm
  rw [support_neg]
  simp only [show ∀ m, (-P).coeff m = -P.coeff m from fun m => by simp, coeffNorm1_neg]

theorem tnorm_sub_le (P Q : MvPolynomial σ (MvPolynomial τ ℝ)) :
    tnorm (P - Q) ≤ tnorm P + tnorm Q := by
  rw [sub_eq_add_neg, ← tnorm_neg Q]
  exact tnorm_add_le _ _

theorem tnorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ (MvPolynomial τ ℝ)) :
    tnorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, tnorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tnorm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (tnorm_add_le _ _).trans (add_le_add_right ih _)

theorem tnorm_monomial_mul_le (α : σ →₀ ℕ) (c : MvPolynomial τ ℝ)
    (Q : MvPolynomial σ (MvPolynomial τ ℝ)) :
    tnorm (monomial α c * Q) ≤ coeffNorm1 c * tnorm Q := by
  classical
  have hsupp : (monomial α c * Q).support ⊆ Q.support.image (α + ·) := by
    intro m hm
    have := support_mul (monomial α c) Q hm
    rw [Finset.mem_add] at this
    obtain ⟨x, hx, y, hy, rfl⟩ := this
    rw [Finset.mem_singleton.1 (support_monomial_subset hx)]
    exact Finset.mem_image_of_mem _ hy
  rw [tnorm_eq_of_support_subset hsupp,
    Finset.sum_image (fun _ _ _ _ h => add_left_cancel h), tnorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [coeff_monomial_mul]
  exact coeffNorm1_mul_le _ _

theorem tnorm_mul_le (P Q : MvPolynomial σ (MvPolynomial τ ℝ)) :
    tnorm (P * Q) ≤ tnorm P * tnorm Q := by
  conv_lhs => rw [P.as_sum, Finset.sum_mul]
  refine (tnorm_sum_le _ _).trans ?_
  rw [tnorm, Finset.sum_mul]
  exact Finset.sum_le_sum fun α _ => tnorm_monomial_mul_le _ _ _

theorem tnorm_C_mul_le (c : MvPolynomial τ ℝ) (Q : MvPolynomial σ (MvPolynomial τ ℝ)) :
    tnorm (C c * Q) ≤ coeffNorm1 c * tnorm Q := by
  rw [C_apply]
  exact tnorm_monomial_mul_le _ _ _

theorem tnorm_pow_le (P : MvPolynomial σ (MvPolynomial τ ℝ)) (j : ℕ) :
    tnorm (P ^ j) ≤ tnorm P ^ j := by
  classical
  induction j with
  | zero =>
    rw [pow_zero, pow_zero, ← C_1, C_apply]
    rw [tnorm_eq_of_support_subset support_monomial_subset, Finset.sum_singleton,
      coeff_monomial, ite_eq_left (rfl : (0 : σ →₀ ℕ) = 0), coeffNorm1_one]
  | succ j ih =>
    rw [pow_succ, pow_succ]
    exact (tnorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (tnorm_nonneg _))

theorem tnorm_monomial (s : σ →₀ ℕ) (c : MvPolynomial τ ℝ) :
    tnorm (monomial s c) = coeffNorm1 c := by
  classical
  rw [tnorm_eq_of_support_subset support_monomial_subset, Finset.sum_singleton]
  simp [coeff_monomial]

theorem tnorm_C (c : MvPolynomial τ ℝ) : tnorm (C c : MvPolynomial σ (MvPolynomial τ ℝ)) =
    coeffNorm1 c := by
  rw [C_apply, tnorm_monomial]

theorem tnorm_X (i : σ) : tnorm (X i : MvPolynomial σ (MvPolynomial τ ℝ)) = 1 := by
  rw [X, tnorm_monomial, coeffNorm1_one]

theorem tnorm_map_C (p : MvPolynomial σ ℝ) :
    tnorm (map C p : MvPolynomial σ (MvPolynomial τ ℝ)) = coeffNorm1 p := by
  rw [tnorm_eq_of_support_subset (support_map_subset _ _), coeffNorm1]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_map, coeffNorm1_C]

end TNorm

/-! ### Bounds at the point `(u, 𝟙_{supp u})` -/

variable {n d k : ℕ}

theorem abs_fPoint_le {u : Vec d} (hu : ‖u‖ = 1) (i : FVar d) : |fPoint u i| ≤ 1 := by
  rcases i with j | j
  · simp only [fPoint, Sum.elim_inl]
    have h := norm_sq_eq_sum u
    rw [hu, one_pow] at h
    have hj : u j ^ 2 ≤ ∑ i, u i ^ 2 :=
      Finset.single_le_sum (f := fun i => u i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    exact (sq_le_one_iff_abs_le_one _).1 (h ▸ hj)
  · simp only [fPoint, Sum.elim_inr]
    split_ifs <;> simp

theorem abs_prod_pow_le_one {σ : Type*} {f : σ → ℝ} (hf : ∀ i, |f i| ≤ 1) (m : σ →₀ ℕ) :
    |∏ i ∈ m.support, f i ^ m i| ≤ 1 := by
  rw [Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (hf i)

theorem abs_eval_monomial_le_one {σ : Type*} {f : σ → ℝ} (hf : ∀ i, |f i| ≤ 1) (s : σ →₀ ℕ) :
    |eval f (monomial s 1)| ≤ 1 := by
  rw [eval_monomial, one_mul]
  exact abs_prod_pow_le_one hf s

theorem eval_gPoly_fPoint_le {u : Vec d} : eval (fPoint u) (gPoly d k) ≤ k := by
  classical
  simp only [gPoly, zX, map_sub, map_sum, eval_C, eval_X, fPoint, Sum.elim_inr]
  have : 0 ≤ ∑ i, (if u i = 0 then (0 : ℝ) else 1) :=
    Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  linarith

theorem card_mon_eq (t : ℕ) : ((Finset.univ : Finset (Mon d t)).card : ℝ) = (monSet d t).card := by
  rw [Finset.card_univ, Fintype.card_coe]

theorem coeffNorm1_evF_linComb_le {u : Vec d} (hu : ‖u‖ = 1) {t : ℕ} (x : Mon d t → DKAux d k) :
    coeffNorm1 (evF n k u (linComb n d k fun a => auxV n d k (x a))) ≤ (monSet d t).card := by
  simp only [linComb, map_sum, map_mul, evF_monomial]
  refine (coeffNorm1_sum_le _ _).trans ?_
  calc ∑ a : Mon d t, coeffNorm1 (evF n k u (C (auxV n d k (x a))) *
          C (eval (fPoint u) (monomial a.1 1)))
      ≤ ∑ _a : Mon d t, (1 : ℝ) := Finset.sum_le_sum fun a _ => by
        rw [show evF n k u (C (auxV n d k (x a))) = auxV n d k (x a) from eval_C _, mul_comm,
          coeffNorm1_C_mul, auxV, coeffNorm1_X, mul_one]
        exact abs_eval_monomial_le_one (abs_fPoint_le hu) _
    _ = (monSet d t).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_mon_eq]

theorem coeffNorm1_sum_evF_sq_le {u : Vec d} (hu : ‖u‖ = 1) {t s : ℕ}
    (x : Mon d s → Mon d t → DKAux d k) :
    coeffNorm1 (∑ j, evF n k u (linComb n d k fun a => auxV n d k (x j a)) ^ 2) ≤
      (monSet d s).card * ((monSet d t).card : ℝ) ^ 2 := by
  have := coeffNorm1_sum_le_card_mul (Finset.univ : Finset (Mon d s))
    (fun j => evF n k u (linComb n d k fun a => auxV n d k (x j a)) ^ 2)
    (b := ((monSet d t).card : ℝ) ^ 2) fun j _ =>
      coeffNorm1_pow_le_of_le (coeffNorm1_evF_linComb_le hu (x j)) 2
  rwa [card_mon_eq] at this

/-! ### The bound on `‖b - h‖` -/

theorem coeffNorm1_meanV_le {ι : Type*} (a : Fin d) :
    coeffNorm1 (meanV (n := n) (ι := ι) a) ≤ 1 := by
  have hn : (1 / n : ℝ) * n ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · rw [one_div_mul_cancel (by exact_mod_cast h.ne')]
  rw [meanV, coeffNorm1_C_mul, abs_of_nonneg (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hn
  have := coeffNorm1_sum_le_card_mul (Finset.univ : Finset (Fin n))
    (fun i => yV (n := n) (ι := ι) i a) (b := 1) fun i _ => by simp [yV]
  simpa using this

theorem coeffNorm1_covV_le {ι : Type*} (a b : Fin d) :
    coeffNorm1 (covV (n := n) (ι := ι) a b) ≤ 4 := by
  have hlin : ∀ i : Fin n, ∀ c : Fin d,
      coeffNorm1 (yV (n := n) (ι := ι) i c - meanV c) ≤ 2 := fun i c => by
    have := coeffNorm1_sub_le_of_le (p := yV (n := n) (ι := ι) i c) (a := 1) (by simp [yV])
      (coeffNorm1_meanV_le (n := n) (ι := ι) c)
    linarith
  have hn : (1 / n : ℝ) * (n * 4) ≤ 4 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · rw [← mul_assoc, one_div_mul_cancel (by exact_mod_cast h.ne'), one_mul]
  rw [covV, coeffNorm1_C_mul, abs_of_nonneg (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hn
  have := coeffNorm1_sum_le_card_mul (Finset.univ : Finset (Fin n))
    (fun i => (yV (n := n) (ι := ι) i a - meanV a) * (yV i b - meanV b)) (b := 4) fun i _ => by
      have := coeffNorm1_mul_le_of_le (hlin i a) (hlin i b)
      linarith
  simpa using this

theorem tnorm_bPoly_le (η : ℝ) :
    tnorm (bPoly n d k η) ≤ |1 + η * Real.log (1 / η)| + 4 * (d : ℝ) ^ 2 := by
  rw [bPoly]
  refine (tnorm_sub_le _ _).trans (add_le_add (by rw [tnorm_C, coeffNorm1_C]) ?_)
  refine (tnorm_sum_le _ _).trans ?_
  calc ∑ a : Fin d, tnorm (∑ b : Fin d, C (covV (n := n) (ι := DKAux d k) a b) *
          (X (Sum.inl a) * X (Sum.inl b)) : DKRing n d k)
      ≤ ∑ _a : Fin d, ∑ _b : Fin d, (4 : ℝ) := Finset.sum_le_sum fun a _ =>
        (tnorm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => by
          refine (tnorm_C_mul_le _ _).trans ?_
          have h1 := coeffNorm1_covV_le (n := n) (ι := DKAux d k) a b
          have h2 : tnorm (X (Sum.inl a) * X (Sum.inl b) : DKRing n d k) ≤ 1 :=
            (tnorm_mul_le _ _).trans (by rw [tnorm_X, tnorm_X, one_mul])
          calc coeffNorm1 (covV (n := n) (ι := DKAux d k) a b) *
                tnorm (X (Sum.inl a) * X (Sum.inl b) : DKRing n d k)
              ≤ 4 * 1 := mul_le_mul h1 h2 (tnorm_nonneg _) (by norm_num)
            _ = 4 := mul_one 4)
    _ = 4 * (d : ℝ) ^ 2 := by simp; ring

theorem tnorm_linComb_le {t : ℕ} (x : Mon d t → DKAux d k) :
    tnorm (linComb n d k fun a => auxV n d k (x a)) ≤ (monSet d t).card := by
  rw [linComb]
  refine (tnorm_sum_le _ _).trans ?_
  calc ∑ a : Mon d t, tnorm (C (auxV n d k (x a)) * monomial a.1 1 : DKRing n d k)
      ≤ ∑ _a : Mon d t, (1 : ℝ) := Finset.sum_le_sum fun a _ =>
        (tnorm_C_mul_le _ _).trans (by rw [tnorm_monomial, auxV, coeffNorm1_X, coeffNorm1_one,
          one_mul])
    _ = (monSet d t).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_mon_eq]

theorem tnorm_sum_linComb_sq_le {t s : ℕ} (x : Mon d s → Mon d t → DKAux d k) :
    tnorm (∑ j, (linComb n d k fun a => auxV n d k (x j a)) ^ 2) ≤
      (monSet d s).card * ((monSet d t).card : ℝ) ^ 2 := by
  refine (tnorm_sum_le _ _).trans ?_
  calc ∑ j : Mon d s, tnorm ((linComb n d k fun a => auxV n d k (x j a)) ^ 2)
      ≤ ∑ _j : Mon d s, ((monSet d t).card : ℝ) ^ 2 := Finset.sum_le_sum fun j _ =>
        (tnorm_pow_le _ 2).trans (pow_le_pow_left₀ (tnorm_nonneg _) (tnorm_linComb_le _) 2)
    _ = (monSet d s).card * ((monSet d t).card : ℝ) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, card_mon_eq]

theorem coeffNorm1_axPoly_sum_le :
    ∑ l : AxIdx d, coeffNorm1 (axPoly l) ≤ 5 * (d : ℝ) + 1 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∀ i : Fin d, coeffNorm1 (axPoly (Sum.inl i : AxIdx d)) ≤ 2 := fun i => by
    rw [axPoly]
    have := coeffNorm1_sub_le_of_le (p := zX i ^ 2) (q := zX i) (a := 1) (b := 1)
      (by simp [zX]) (by simp [zX])
    linarith
  have h2 : ∀ i : Fin d, coeffNorm1 (axPoly (Sum.inr (Sum.inl i) : AxIdx d)) ≤ 2 := fun i => by
    rw [axPoly]
    have := coeffNorm1_sub_le_of_le (p := vX i * zX i) (q := vX i) (a := 1 * 1) (b := 1)
      (coeffNorm1_mul_le_of_le (by simp [vX]) (by simp [zX])) (by simp [vX])
    linarith
  have h3 : coeffNorm1 (axPoly (Sum.inr (Sum.inr ()) : AxIdx d)) ≤ d + 1 := by
    rw [axPoly]
    refine coeffNorm1_sub_le_of_le ?_ (by simp)
    have := coeffNorm1_sum_le_card_mul (Finset.univ : Finset (Fin d)) (fun i => vX i ^ 2)
      (b := 1) fun i _ => by simp [vX]
    simpa using this
  have s1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
  have s2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s1 s2
  simp only [Finset.univ_unique, Finset.sum_singleton]
  have : (PUnit.unit : Unit) = () := rfl
  linarith

theorem coeffNorm1_gPoly_le : coeffNorm1 (gPoly d k) ≤ k + d := by
  rw [gPoly]
  refine coeffNorm1_sub_le_of_le (by rw [coeffNorm1_C, abs_of_nonneg (Nat.cast_nonneg _)]) ?_
  have := coeffNorm1_sum_le_card_mul (Finset.univ : Finset (Fin d)) (fun i => zX i)
    (b := 1) fun i _ => by simp [zX]
  simpa using this

theorem card_monSet_le_real {t e : ℕ} (ht : t ≤ e) : ((monSet d t).card : ℝ) ≤ (2 * d + 1) ^ e := by
  have h : (monSet d t).card ≤ (2 * d + 1) ^ e :=
    (card_monSet_le t).trans (pow_le_pow_right₀ (by omega) ht)
  exact_mod_cast h

theorem qdeg'_le : qdeg' d k ≤ 2 := by unfold qdeg'; omega

theorem tnorm_hPoly_le :
    tnorm (hPoly n d k) ≤ (5 * d + 1) * (2 * d + 1 : ℝ) ^ 4 + (2 * d + 1 : ℝ) ^ 6 +
      (k + d) * (2 * d + 1 : ℝ) ^ 6 := by
  have hb : (0 : ℝ) ≤ 2 * d + 1 := by positivity
  have c6 : ∀ {s t : ℕ}, s ≤ 2 → t ≤ 2 →
      ((monSet d s).card : ℝ) * ((monSet d t).card : ℝ) ^ 2 ≤ (2 * d + 1 : ℝ) ^ 6 := by
    intro s t hs ht
    calc ((monSet d s).card : ℝ) * ((monSet d t).card : ℝ) ^ 2
        ≤ (2 * d + 1 : ℝ) ^ 2 * ((2 * d + 1 : ℝ) ^ 2) ^ 2 := by
          gcongr
          · exact card_monSet_le_real hs
          · exact card_monSet_le_real ht
      _ = (2 * d + 1 : ℝ) ^ 6 := by ring
  rw [hPoly]
  refine (tnorm_add_le _ _).trans (add_le_add ((tnorm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · refine (tnorm_sum_le _ _).trans ?_
    calc ∑ l : AxIdx d, tnorm (liftP n d k (axPoly l) * pPoly n d k l)
        ≤ ∑ l : AxIdx d, coeffNorm1 (axPoly l) * (2 * d + 1 : ℝ) ^ 4 :=
          Finset.sum_le_sum fun l _ => by
            refine (tnorm_mul_le _ _).trans ?_
            rw [liftP, tnorm_map_C]
            exact mul_le_mul_of_nonneg_left ((tnorm_linComb_le _).trans
              (card_monSet_le_real (by omega))) (coeffNorm1_nonneg _)
      _ = (∑ l : AxIdx d, coeffNorm1 (axPoly l)) * (2 * d + 1 : ℝ) ^ 4 := by
          rw [Finset.sum_mul]
      _ ≤ (5 * d + 1) * (2 * d + 1 : ℝ) ^ 4 :=
          mul_le_mul_of_nonneg_right coeffNorm1_axPoly_sum_le (by positivity)
  · exact (tnorm_sum_linComb_sq_le (n := n) (k := k)
      (fun j a => Sum.inr (Sum.inl (j, a)))).trans (c6 le_rfl le_rfl)
  · refine (tnorm_mul_le _ _).trans ?_
    rw [liftP, tnorm_map_C]
    refine mul_le_mul coeffNorm1_gPoly_le ?_ (tnorm_nonneg _) (by positivity)
    exact (tnorm_sum_linComb_sq_le (n := n) (k := k)
      (fun j a => Sum.inr (Sum.inr (j, a)))).trans (c6 qdeg'_le qdeg'_le)

theorem tnorm_resPoly_le (η : ℝ) :
    tnorm (resPoly n d k η) ≤ |1 + η * Real.log (1 / η)| + 4 * (d : ℝ) ^ 2 +
      (5 * d + 1) * (2 * d + 1 : ℝ) ^ 4 + (2 * d + 1 : ℝ) ^ 6 +
      (k + d) * (2 * d + 1 : ℝ) ^ 6 := by
  rw [resPoly]
  have := add_le_add (tnorm_bPoly_le (n := n) (d := d) (k := k) η)
    (tnorm_hPoly_le (n := n) (d := d) (k := k))
  exact (tnorm_sub_le _ _).trans (by linarith)

/-! ### The uniform size -/

/-- **The size of (P2), uniform in `u`**: `∑ₘ ‖(b - h)ₘ‖₁ + |Mon 2|³ + k |Mon ((4 - deg g)/2)|³`. -/
def Zdk (n d k : ℕ) (η : ℝ) : ℝ :=
  tnorm (resPoly n d k η) + ((monSet d 2).card : ℝ) ^ 3 +
    k * ((monSet d (qdeg' d k)).card : ℝ) ^ 3

theorem Zdk_nonneg (η : ℝ) : 0 ≤ Zdk n d k η := by
  unfold Zdk
  have := tnorm_nonneg (resPoly n d k η)
  positivity

/-- **(P2) with a size uniform in `u`**: for every `k`-sparse unit vector `u`, `𝒱_Y` proves
`uᵀ Σ_Y u ≤ 1 + η log(1/η)` in degree `2` with size at most `Zdk n d k η`. -/
theorem dk_derive_sized (η : ℝ) (u : Vec d) (hu : ‖u‖ = 1) (hs : IsSparse k u) :
    Derives ⟨∅, dkEqs n d k η⟩ 2 0 (Zdk n d k η) (targetPoly η u) := by
  set ev := evF n k u
  set G := eval (fPoint u) (gPoly d k)
  have hG : 0 ≤ G := eval_gPoly_fPoint_nonneg hs
  have hGk : G ≤ k := eval_gPoly_fPoint_le
  set sq := ∑ j, ev (qPoly n d k j) ^ 2 + C G * ∑ j, ev (q'Poly n d k j) ^ 2
  have key : targetPoly η u = ev (resPoly n d k η) + sq := by
    rw [← evF_bPoly (n := n) (k := k) u η]
    have : bPoly n d k η = resPoly n d k η + hPoly n d k := by rw [resPoly]; ring
    rw [this, map_add]
    congr 1
    simp only [hPoly, map_add, map_sum, map_mul, map_pow, evF_liftP,
      eval_axPoly_fPoint hu, map_zero, zero_mul, Finset.sum_const_zero, zero_add]
    rfl
  -- the combination of the equations, with constant multipliers of norm at most `1`
  have D1 : Derives (⟨∅, dkEqs n d k η⟩ : System (DKVar n d k)) 2 0
      (∑ m ∈ (resPoly n d k η).support,
        coeffNorm1 (C (∏ i ∈ m.support, fPoint u i ^ m i) : MvPolynomial (DKVar n d k) ℝ) *
          coeffNorm1 ((resPoly n d k η).coeff m))
      (ev (resPoly n d k η)) := by
    rw [evF_resPoly]
    refine Derives.sum _ fun m _ => Derives.ideal (show _ ∈ dkEqs n d k η from ⟨m, rfl⟩) _ ?_
    rw [totalDegree_C, zero_add]
    exact coeffDegLE_resPoly η m
  have D1' := D1.mono_size (Z' := tnorm (resPoly n d k η)) (Finset.sum_le_sum fun m _ => by
    rw [coeffNorm1_C]
    exact mul_le_of_le_one_left (coeffNorm1_nonneg _) (abs_prod_pow_le_one (abs_fPoint_le hu) m))
  -- the squares
  have hsq : IsSumSq sq :=
    (IsSumSq.sum_sq _ _).add (isSumSq_C_mul hG (IsSumSq.sum_sq _ _))
  have hdeg_sq : ∀ {t : ℕ} (x : Mon d t → DKAux d k),
      (ev (linComb n d k fun a => auxV n d k (x a)) ^ 2).totalDegree ≤ 2 := fun x =>
    (totalDegree_pow _ 2).trans ((Nat.mul_le_mul_left 2
      (totalDegree_evF_linComb_le (n := n) (k := k) u x)).trans (by norm_num))
  have hsqdeg : sq.totalDegree ≤ 2 := by
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => hdeg_sq _)
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => hdeg_sq _)
  have hsqZ : coeffNorm1 sq ≤ ((monSet d 2).card : ℝ) ^ 3 +
      k * ((monSet d (qdeg' d k)).card : ℝ) ^ 3 := by
    refine coeffNorm1_add_le_of_le ?_ ?_
    · have := coeffNorm1_sum_evF_sq_le (n := n) (k := k) hu
        (fun (j : Mon d 2) a => Sum.inr (Sum.inl (j, a)))
      exact this.trans (le_of_eq (by ring))
    · rw [coeffNorm1_C_mul, abs_of_nonneg hG]
      have := coeffNorm1_sum_evF_sq_le (n := n) (k := k) hu
        (fun (j : Mon d (qdeg' d k)) a => Sum.inr (Sum.inr (j, a)))
      calc G * coeffNorm1 (∑ j, ev (q'Poly n d k j) ^ 2)
          ≤ k * (((monSet d (qdeg' d k)).card : ℝ) * ((monSet d (qdeg' d k)).card : ℝ) ^ 2) :=
            mul_le_mul hGk this (coeffNorm1_nonneg _) (Nat.cast_nonneg _)
        _ = k * ((monSet d (qdeg' d k)).card : ℝ) ^ 3 := by ring
  have D2 := Derives.of_isSumSq (⟨∅, dkEqs n d k η⟩ : System (DKVar n d k)) (q := 0) hsq hsqdeg
    hsqZ
  have := (D1'.add D2).congr key.symm
  unfold Zdk
  rwa [add_assoc]

/-- **The explicit bound on `Zdk`**, free of `n` and of the data. -/
theorem Zdk_le (η : ℝ) :
    Zdk n d k η ≤ |1 + η * Real.log (1 / η)| + 4 * (d : ℝ) ^ 2 +
      (5 * d + 1) * (2 * d + 1 : ℝ) ^ 4 + (d + 2 * k + 2) * (2 * d + 1 : ℝ) ^ 6 := by
  have h1 := tnorm_resPoly_le (n := n) (d := d) (k := k) η
  have h2 : ((monSet d 2).card : ℝ) ^ 3 ≤ (2 * d + 1 : ℝ) ^ 6 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (card_monSet_le_real le_rfl) 3).trans
      (le_of_eq (by ring))
  have h3 : ((monSet d (qdeg' d k)).card : ℝ) ^ 3 ≤ (2 * d + 1 : ℝ) ^ 6 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (card_monSet_le_real qdeg'_le) 3).trans
      (le_of_eq (by ring))
  have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg k)
  unfold Zdk
  nlinarith

/-- (P2) with the explicit polynomial size bound. -/
theorem dk_derive_poly (η : ℝ) (u : Vec d) (hu : ‖u‖ = 1) (hs : IsSparse k u) :
    Derives ⟨∅, dkEqs n d k η⟩ 2 0
      (|1 + η * Real.log (1 / η)| + 4 * (d : ℝ) ^ 2 + (5 * d + 1) * (2 * d + 1 : ℝ) ^ 4 +
        (d + 2 * k + 2) * (2 * d + 1 : ℝ) ^ 6) (targetPoly η u) :=
  (dk_derive_sized η u hu hs).mono_size (Zdk_le η)

end SparseMean
