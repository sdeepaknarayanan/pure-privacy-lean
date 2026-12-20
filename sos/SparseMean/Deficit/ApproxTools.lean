import SparseMean.Deficit.ProgA
import SparseMean.Robust.Chain

/-!
# Soundness tools for approximate satisfaction (`DEFICIT.md` §5.3)

The exact proof (`SparseMean.Robust.Tools`, `SparseMean.Robust.Chain`) proves the steps of Lemma 10.6 for a
degree-`8` pseudoexpectation `Ẽ` that satisfies `𝒫_{X,T}` exactly. Here `Ẽ` satisfies
`progSystemA eqs X T` only up to `a ≥ 0` in sos-lean's sense (`PseudoExpectation.ApproxSatisfies`).
Each exact lemma that uses the constraints gets a counterpart with the prefix `pEA_` whose conclusion
holds up to an additive error `a * K`, with `K` an explicit nonnegative expression in coefficient
norms (`coeffNorm`) of the polynomials involved. Equalities `Ẽ[r h] = 0` become
`|Ẽ[r h]| ≤ a * K`. The Boolean facts are used through the inequalities `wᵢ ≥ 0`, `1 - wᵢ ≥ 0` of
`progSystemA`, and products of two inequalities, instead of `wᵢ² = wᵢ`.

Throughout, `κ_T := coeffNorm (cardPolyR T)` (at most `n + |T - n|`, `coeffNorm_cardPolyR_le`).

| Exact | here | error `a * K` |
| --- | --- | --- |
| `pE_W` | `pEA_W` | `a ‖r‖ ‖wᵢ² - wᵢ‖` |
| `pE_WY` | `pEA_WY` | `a ‖r‖ ‖wᵢ(Y_{i,b} - X_{i,b})‖` |
| `pE_card` | `pEA_card` | `a ‖s‖ κ_T` |
| `pE_bb` | `pEA_bb` | `2 a ‖r‖` |
| `pE_null` | `pEA_null` | `a ‖r‖ ∑_b |u_b| (1 + |X_{i,b}|)` |
| `pE_sq_mul_b` | `pEA_sq_mul_b` | `2 a ‖p²‖` |
| `pE_sq_mul_w` | `pEA_sq_mul_w` | `a ‖p²‖` |
| `pE_sq_mul_one_sub_w` | `pEA_sq_mul_one_sub_w` | `2 a ‖p²‖` |
| `pE_sq_mul_one_sub_b` | `pEA_sq_mul_one_sub_b` | `a ‖p²‖` |
| `pE_sq_mul_slack` | `pEA_sq_mul_slack` | `a ‖p²‖ (κ_T + 2n)` |
| `pE_bb_sq` | `pEA_bb_sq` | `4 a ‖g²‖` |
| `pE_cauchySchwarz` | `pEA_cauchySchwarz` | `2 a ∑ᵢ∑ⱼ ‖(fᵢ - fⱼ)²‖` |
| `pE_selector` | `pEA_selector` | `a (∑ᵢ cᵢ)(κ_T + 4n + 1)` |
| (step of `pE_weighted`) | `pEA_slack_mul_b` | `2 a ‖p²‖ (κ_T + 2n)` |
| `pE_null_sum` | `pEA_null_sum` | `a ‖r‖ ∑ᵢ∑_b |u_b| (1 + |X_{i,b}|)` |
| `pE_weighted` | `pEA_weighted` | `2a ∑ᵢ∑ⱼ ‖(fᵢ - fⱼ)²‖ + 2a (κ_T + 2n) ∑ᵢ ‖fᵢ²‖`, and `2a ∑ᵢ ‖fᵢ²‖` |

Lemmas of the exact proof that do not use the constraints (`DegLE`, `pE_sq_nonneg`, `bP_sq_sub`,
`exists_top_finset`, the `wStar` facts, `mP_eq_avg`, `avg_xL_sq`) are reused. `slack_eq` and the
Cauchy–Schwarz identity inside `pE_cauchySchwarz` are restated (`slackA_eq` for a real `T`,
`cs_identity` as a standalone identity). In `pEA_selector` the integer `q` only needs
`T + ∑ᵢ (1 - w⋆ᵢ) ≤ q` instead of equality, since `T` is real.
-/

open MvPolynomial SoS
open scoped BigOperators

noncomputable section

namespace SparseMean.Deficit

variable {n d : ℕ} {ι : Type}

/-! ### Coefficient norms -/

theorem coeffNorm_sub_le' (p q : MvPolynomial (PVar n d ι) ℝ) :
    coeffNorm (p - q) ≤ coeffNorm p + coeffNorm q := by
  rw [sub_eq_add_neg]
  exact (coeffNorm_add_le _ _).trans (by rw [coeffNorm_neg])

theorem coeffNorm_wP (i : Fin n) : coeffNorm (wP (d := d) (ι := ι) i) = 1 := coeffNorm_X _

theorem coeffNorm_one_sub_wP_le (i : Fin n) : coeffNorm (1 - wP (d := d) (ι := ι) i) ≤ 2 :=
  (coeffNorm_sub_le' _ _).trans (by rw [coeffNorm_one, coeffNorm_wP]; norm_num)

theorem coeffNorm_mul_C (r : MvPolynomial (PVar n d ι) ℝ) (c : ℝ) :
    coeffNorm (r * C c) = |c| * coeffNorm r := by
  rw [mul_comm, C_mul', coeffNorm_smul]

theorem coeffNorm_wP_mul (i : Fin n) (q : MvPolynomial (PVar n d ι) ℝ) :
    coeffNorm (wP i * q) = coeffNorm q := by
  rw [wP, X, coeffNorm_monomial_mul]

theorem coeffNorm_W_le (i : Fin n) : coeffNorm (wP (d := d) (ι := ι) i ^ 2 - wP i) ≤ 2 := by
  have e : (wP (d := d) (ι := ι) i ^ 2 - wP i) = wP i * (wP i - 1) := by ring
  rw [e, coeffNorm_wP_mul]
  exact (coeffNorm_sub_le' _ _).trans (by rw [coeffNorm_one, coeffNorm_wP]; norm_num)

theorem coeffNorm_WY_le (i : Fin n) (b : Fin d) (c : ℝ) :
    coeffNorm (wP (ι := ι) i * (yP i b - C c)) ≤ 1 + |c| := by
  rw [coeffNorm_wP_mul]
  exact (coeffNorm_sub_le' _ _).trans (by rw [yP, coeffNorm_X, coeffNorm_C])

theorem coeffNorm_cardPolyR_le (T : ℝ) :
    coeffNorm (cardPolyR (n := n) (d := d) (ι := ι) T) ≤ n + |T - n| := by
  unfold cardPolyR
  refine (coeffNorm_add_le _ _).trans (add_le_add ?_ (by rw [coeffNorm_C]))
  refine (coeffNorm_sum_le _ _).trans ?_
  simp [coeffNorm_wP]

/-! ### The constraints of `progSystemA` -/

section Mem

variable {eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)} {X : Fin n → Vec d} {T : ℝ}

theorem progA_mem_card : cardPolyR T ∈ (progSystemA eqs X T).ineq :=
  Or.inl (Or.inl rfl)

theorem progA_mem_w (i : Fin n) : wP i ∈ (progSystemA eqs X T).ineq :=
  Or.inl (Or.inr ⟨i, rfl⟩)

theorem progA_mem_one_sub_w (i : Fin n) : 1 - wP i ∈ (progSystemA eqs X T).ineq :=
  Or.inr ⟨i, rfl⟩

theorem progA_mem_W (i : Fin n) : wP i ^ 2 - wP i ∈ (progSystemA eqs X T).eq :=
  Or.inl (Or.inl ⟨i, rfl⟩)

theorem progA_mem_WY (i : Fin n) (b : Fin d) :
    wP i * (yP i b - C (X i b)) ∈ (progSystemA eqs X T).eq :=
  Or.inl (Or.inr ⟨(i, b), rfl⟩)

end Mem

theorem degLE_one_sub_wP (i : Fin n) : DegLE 1 (1 - wP (d := d) (ι := ι) i) :=
  DegLE.one.sub (DegLE.wP i)

theorem degLE_cardPolyR (T : ℝ) : DegLE 1 (cardPolyR (n := n) (d := d) (ι := ι) T) :=
  (DegLE.sum _ fun i _ => DegLE.wP i).add (DegLE.C _)

/-! ### Approximate satisfaction: one and two inequalities -/

section Approx

variable {eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)} {X Xs : Fin n → Vec d} {T a : ℝ}
  {E : PseudoExpectation (PVar n d ι) 8}

/-- One inequality `f ≥ 0` of `progSystemA` times a sum of squares `s`:
`Ẽ[s f] ≥ -a ‖s‖ ‖f‖`. -/
theorem approx_ineq_one (hE : E.ApproxSatisfies (progSystemA eqs X T) a)
    {f s : MvPolynomial (PVar n d ι) ℝ} (hf : f ∈ (progSystemA eqs X T).ineq) (hs : IsSumSq s)
    (hd : s.totalDegree + f.totalDegree ≤ 8) :
    -(a * coeffNorm s * coeffNorm f) ≤ E (s * f) := by
  simpa using hE.1 {f} (by simpa using hf) s hs (by simpa using hd)

/-- Two inequalities `f, g ≥ 0` of `progSystemA` times a sum of squares `s`:
`Ẽ[s f g] ≥ -a ‖s‖ ‖f‖ ‖g‖` (for `f = g` the product is a sum of squares). -/
theorem approx_ineq_two (hE : E.ApproxSatisfies (progSystemA eqs X T) a) (ha : 0 ≤ a)
    {f g s : MvPolynomial (PVar n d ι) ℝ} (hf : f ∈ (progSystemA eqs X T).ineq)
    (hg : g ∈ (progSystemA eqs X T).ineq) (hs : IsSumSq s)
    (hd : s.totalDegree + f.totalDegree + g.totalDegree ≤ 8) :
    -(a * coeffNorm s * coeffNorm f * coeffNorm g) ≤ E (s * (f * g)) := by
  classical
  by_cases hfg : f = g
  · subst hfg
    have h0 : 0 ≤ E (s * (f * f)) := E.nonneg_of_isSumSq (hs.mul (IsSumSq.mul_self f)) (by
      have h1 := totalDegree_mul s (f * f)
      have h2 := totalDegree_mul f f
      omega)
    have : 0 ≤ a * coeffNorm s * coeffNorm f * coeffNorm f :=
      mul_nonneg (mul_nonneg (mul_nonneg ha (coeffNorm_nonneg _)) (coeffNorm_nonneg _))
        (coeffNorm_nonneg _)
    linarith
  · have hS : ((({f, g} : Finset _) : Set (MvPolynomial (PVar n d ι) ℝ))) ⊆
        (progSystemA eqs X T).ineq := by
      intro p hp
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · exact hf
      · exact hg
    have := hE.1 {f, g} hS s hs (by rw [Finset.sum_pair hfg]; omega)
    rw [Finset.prod_pair hfg, Finset.prod_pair hfg] at this
    simpa [mul_assoc] using this

/-- `a ‖s‖ c ≤ a ‖s‖ c'` for `c ≤ c'`, to replace a norm by its bound. -/
theorem err_mono (ha : 0 ≤ a) (s : MvPolynomial (PVar n d ι) ℝ) {c c' : ℝ} (h : c ≤ c') :
    a * coeffNorm s * c ≤ a * coeffNorm s * c' :=
  mul_le_mul_of_nonneg_left h (mul_nonneg ha (coeffNorm_nonneg _))

end Approx

/-! ### Equalities and the basic inequalities -/

section PEA

variable {eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)} {X Xs : Fin n → Vec d} {T a : ℝ}
  {E : PseudoExpectation (PVar n d ι) 8}

/-- `bᵢ = 1 - w⋆ᵢ wᵢ` is `1 - wᵢ` (if `w⋆ᵢ = 1`) or `1` (if `w⋆ᵢ = 0`). -/
theorem bP_cases (X Xs : Fin n → Vec d) (i : Fin n) :
    (wStar X Xs i = 1 ∧ bP (d := d) (ι := ι) (wStar X Xs) i = 1 - wP i) ∨
      (wStar X Xs i = 0 ∧ bP (d := d) (ι := ι) (wStar X Xs) i = 1) := by
  unfold bP wStar
  split_ifs <;> simp

/-- `pE_W`: `|Ẽ[r (wᵢ² - wᵢ)]| ≤ a ‖r‖ ‖wᵢ² - wᵢ‖`. -/
theorem pEA_W (hE : E.ApproxSatisfies (progSystemA eqs X T) a) {r : MvPolynomial (PVar n d ι) ℝ}
    (hr : DegLE 6 r) (i : Fin n) :
    |E (r * (wP i ^ 2 - wP i))| ≤ a * coeffNorm r * coeffNorm (wP (d := d) (ι := ι) i ^ 2 - wP i) :=
  hE.2 _ (progA_mem_W i) r (by
    have : DegLE 2 (wP (d := d) (ι := ι) i ^ 2 - wP i) :=
      ((DegLE.wP i).sq.mono (by norm_num)).sub ((DegLE.wP i).mono (by norm_num))
    unfold DegLE at hr this; omega)

/-- `pE_WY`: `|Ẽ[r wᵢ (Y_{i,b} - X_{i,b})]| ≤ a ‖r‖ ‖wᵢ (Y_{i,b} - X_{i,b})‖`. -/
theorem pEA_WY (hE : E.ApproxSatisfies (progSystemA eqs X T) a) {r : MvPolynomial (PVar n d ι) ℝ}
    (hr : DegLE 6 r) (i : Fin n) (b : Fin d) :
    |E (r * (wP i * (yP i b - C (X i b))))| ≤
      a * coeffNorm r * coeffNorm (wP (ι := ι) i * (yP i b - C (X i b))) :=
  hE.2 _ (progA_mem_WY i b) r (by
    have : DegLE 2 (wP (d := d) (ι := ι) i * (yP i b - C (X i b))) :=
      (DegLE.wP i).mul ((DegLE.yP i b).sub (DegLE.C _))
    unfold DegLE at hr this; omega)

/-- `pE_card`: `Ẽ[s (∑ wᵢ - n + T)] ≥ -a ‖s‖ κ_T` for a sum of squares `s` of degree `≤ 7`. -/
theorem pEA_card (hE : E.ApproxSatisfies (progSystemA eqs X T) a)
    {s : MvPolynomial (PVar n d ι) ℝ} (hs : IsSumSq s) (hd : DegLE 7 s) :
    -(a * coeffNorm s * coeffNorm (cardPolyR (n := n) (d := d) (ι := ι) T)) ≤
      E (s * cardPolyR T) :=
  approx_ineq_one hE progA_mem_card hs (by
    have := degLE_cardPolyR (n := n) (d := d) (ι := ι) T
    unfold DegLE at hd this; omega)

/-- `pE_bb` (Lemma 10.22, part 2): `|Ẽ[r (bᵢ² - bᵢ)]| ≤ 2 a ‖r‖`. -/
theorem pEA_bb (hE : E.ApproxSatisfies (progSystemA eqs X T) a) (ha : 0 ≤ a)
    {r : MvPolynomial (PVar n d ι) ℝ} (hr : DegLE 6 r) (i : Fin n) :
    |E (r * (bP (wStar X Xs) i ^ 2 - bP (wStar X Xs) i))| ≤ 2 * a * coeffNorm r := by
  rw [bP_sq_sub]
  have e : r * (C (wStar X Xs i) * (wP i ^ 2 - wP i)) =
      C (wStar X Xs i) * (r * (wP i ^ 2 - wP i)) := by ring
  rw [e, PseudoExpectation.map_C_mul, abs_mul, abs_of_nonneg (wStar_nonneg X Xs i)]
  have h1 := pEA_W hE hr i
  have h2 := err_mono ha r (coeffNorm_W_le (d := d) (ι := ι) i)
  have h3 := wStar_le_one X Xs i
  have h4 := abs_nonneg (E (r * (wP i ^ 2 - wP i)))
  have h5 : wStar X Xs i * |E (r * (wP i ^ 2 - wP i))| ≤ |E (r * (wP i ^ 2 - wP i))| :=
    mul_le_of_le_one_left h4 h3
  linarith

/-- `pE_null` (Lemma 10.22, part 1): `|Ẽ[r w⋆ᵢ wᵢ (⟨Yᵢ - μ⋆, u⟩ - ⟨X⋆ᵢ - μ⋆, u⟩)]| ≤
a ‖r‖ ∑_b |u_b| (1 + |X_{i,b}|)`. -/
theorem pEA_null (hE : E.ApproxSatisfies (progSystemA eqs X T) a) (ha : 0 ≤ a)
    {r : MvPolynomial (PVar n d ι) ℝ} (hr : DegLE 6 r) (u μs : Vec d) (i : Fin n) :
    |E (r * (C (wStar X Xs i) * (wP i * (xL u μs i - C (inner ℝ (Xs i - μs) u)))))| ≤
      a * coeffNorm r * ∑ b, |u b| * (1 + |X i b|) := by
  classical
  have hK : 0 ≤ a * coeffNorm r * ∑ b, |u b| * (1 + |X i b|) :=
    mul_nonneg (mul_nonneg ha (coeffNorm_nonneg _))
      (Finset.sum_nonneg fun b _ => mul_nonneg (abs_nonneg _) (by positivity))
  unfold wStar
  split_ifs with h
  · have e : xL (ι := ι) u μs i - C (inner ℝ (Xs i - μs) u) =
        ∑ b, C (u b) * (yP i b - C (X i b)) := by
      rw [xL, h]
      simp only [inner_eq_sum, PiLp.sub_apply, map_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [C_mul, C_sub]; ring
    rw [e, map_one, one_mul, Finset.mul_sum, Finset.mul_sum, map_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    have : r * (wP i * (C (u b) * (yP i b - C (X i b)))) =
        (r * C (u b)) * (wP i * (yP i b - C (X i b))) := by ring
    rw [this]
    refine (pEA_WY hE (DegLE.mul hr (DegLE.C (k := 0) _) |>.mono (by norm_num)) i b).trans ?_
    rw [coeffNorm_mul_C]
    have := coeffNorm_WY_le (ι := ι) i b (X i b)
    have h0 : 0 ≤ a * (|u b| * coeffNorm r) :=
      mul_nonneg ha (mul_nonneg (abs_nonneg _) (coeffNorm_nonneg _))
    calc a * (|u b| * coeffNorm r) * coeffNorm (wP (ι := ι) i * (yP i b - C (X i b)))
        ≤ a * (|u b| * coeffNorm r) * (1 + |X i b|) := mul_le_mul_of_nonneg_left this h0
      _ = a * coeffNorm r * (|u b| * (1 + |X i b|)) := by ring
  · simpa using hK

/-- `pE_sq_mul_w`: `Ẽ[p² wᵢ] ≥ -a ‖p²‖`. -/
theorem pEA_sq_mul_w (hE : E.ApproxSatisfies (progSystemA eqs X T) a)
    {p : MvPolynomial (PVar n d ι) ℝ} (hp : DegLE 3 p) (i : Fin n) :
    -(a * coeffNorm (p ^ 2)) ≤ E (p ^ 2 * wP i) := by
  have := approx_ineq_one hE (progA_mem_w i) (IsSumSq.sq p) (by
    have h1 := hp.sq
    have h2 := DegLE.wP (d := d) (ι := ι) i
    unfold DegLE at h1 h2; omega)
  rwa [coeffNorm_wP, mul_one] at this

/-- `pE_sq_mul_one_sub_w`: `Ẽ[p² (1 - wᵢ)] ≥ -2 a ‖p²‖`. -/
theorem pEA_sq_mul_one_sub_w (hE : E.ApproxSatisfies (progSystemA eqs X T) a) (ha : 0 ≤ a)
    {p : MvPolynomial (PVar n d ι) ℝ} (hp : DegLE 3 p) (i : Fin n) :
    -(2 * a * coeffNorm (p ^ 2)) ≤ E (p ^ 2 * (1 - wP i)) := by
  have := approx_ineq_one hE (progA_mem_one_sub_w i) (IsSumSq.sq p) (by
    have h1 := hp.sq
    have h2 := degLE_one_sub_wP (d := d) (ι := ι) i
    unfold DegLE at h1 h2; omega)
  have h2 := err_mono ha (p ^ 2) (coeffNorm_one_sub_wP_le (d := d) (ι := ι) i)
  linarith

/-- `pE_sq_mul_b` (Lemma 10.22, part 3, times a square): `Ẽ[p² bᵢ] ≥ -2 a ‖p²‖`. -/
theorem pEA_sq_mul_b (hE : E.ApproxSatisfies (progSystemA eqs X T) a) (ha : 0 ≤ a)
    {p : MvPolynomial (PVar n d ι) ℝ} (hp : DegLE 3 p) (i : Fin n) :
    -(2 * a * coeffNorm (p ^ 2)) ≤ E (p ^ 2 * bP (wStar X Xs) i) := by
  rcases bP_cases (ι := ι) X Xs i with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
  · exact pEA_sq_mul_one_sub_w hE ha hp i
  · rw [mul_one]
    have := pE_sq_nonneg (E := E) (hp.mono (by norm_num))
    have : 0 ≤ 2 * a * coeffNorm (p ^ 2) := by
      have := coeffNorm_nonneg (p ^ 2); positivity
    linarith

/-- `pE_sq_mul_one_sub_b` (Lemma 10.22, part 3): `Ẽ[p² (1 - bᵢ)] ≥ -a ‖p²‖`. -/
theorem pEA_sq_mul_one_sub_b (hE : E.ApproxSatisfies (progSystemA eqs X T) a) (ha : 0 ≤ a)
    {p : MvPolynomial (PVar n d ι) ℝ} (hp : DegLE 3 p) (i : Fin n) :
    -(a * coeffNorm (p ^ 2)) ≤ E (p ^ 2 * (1 - bP (wStar X Xs) i)) := by
  have e : p ^ 2 * (1 - bP (wStar X Xs) i) = C (wStar X Xs i) * (p ^ 2 * wP i) := by
    unfold bP; ring
  rw [e, PseudoExpectation.map_C_mul]
  have h1 := pEA_sq_mul_w hE hp i
  have h2 := wStar_nonneg X Xs i
  have h3 := wStar_le_one X Xs i
  have h4 : 0 ≤ a * coeffNorm (p ^ 2) := mul_nonneg ha (coeffNorm_nonneg _)
  nlinarith

end PEA

/-! ### The slack, products of two selectors, and Cauchy–Schwarz -/

section Slack

variable {eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)} {X Xs : Fin n → Vec d} {T a : ℝ}
  {E : PseudoExpectation (PVar n d ι) 8}

/-- `slack_eq` for a real threshold: with `q = T + ∑ᵢ (1 - w⋆ᵢ)`,
`q - ∑ᵢ bᵢ = (∑ᵢ wᵢ - n + T) + ∑ᵢ (1 - w⋆ᵢ)(1 - wᵢ)`. -/
theorem slackA_eq (T : ℝ) (X Xs : Fin n → Vec d) :
    (C (T + ∑ i, (1 - wStar X Xs i)) - ∑ i, bP (d := d) (ι := ι) (wStar X Xs) i) =
      cardPolyR T + ∑ i, C (1 - wStar X Xs i) * (1 - wP i) := by
  have L : (C (T + ∑ i, (1 - wStar X Xs i)) - ∑ i, bP (d := d) (ι := ι) (wStar X Xs) i) =
      C T + ∑ i, (C (1 - wStar X Xs i) - bP (wStar X Xs) i) := by
    rw [C_add, map_sum, Finset.sum_sub_distrib]; ring
  have R : cardPolyR (n := n) (d := d) (ι := ι) T + ∑ i, C (1 - wStar X Xs i) * (1 - wP i) =
      C T + ∑ i, (wP i - 1 + C (1 - wStar X Xs i) * (1 - wP i)) := by
    unfold cardPolyR
    rw [C_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      map_natCast]
    ring
  rw [L, R]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold bP
  rw [C_sub, C_1]
  ring

/-- `pE_sq_mul_slack` (Lemma 10.22, part 4, times a square): with `q = T + ∑ᵢ (1 - w⋆ᵢ)`,
`Ẽ[p² (q - ∑ᵢ bᵢ)] ≥ -a ‖p²‖ (κ_T + 2n)`. -/
theorem pEA_sq_mul_slack (hE : E.ApproxSatisfies (progSystemA eqs X T) a) (ha : 0 ≤ a)
    {p : MvPolynomial (PVar n d ι) ℝ} (hp : DegLE 3 p) :
    -(a * coeffNorm (p ^ 2) * (coeffNorm (cardPolyR (n := n) (d := d) (ι := ι) T) + 2 * n)) ≤
      E (p ^ 2 * (C (T + ∑ i, (1 - wStar X Xs i)) - ∑ i, bP (wStar X Xs) i)) := by
  rw [slackA_eq, mul_add (p ^ 2), map_add, Finset.mul_sum, map_sum]
  have h1 := pEA_card hE (IsSumSq.sq p) (hp.sq.mono (by norm_num))
  have hc : 0 ≤ a * coeffNorm (p ^ 2) := mul_nonneg ha (coeffNorm_nonneg _)
  have h2 : ∀ i, -(2 * a * coeffNorm (p ^ 2)) ≤
      E (p ^ 2 * (C (1 - wStar X Xs i) * (1 - wP i))) := fun i => by
    have e : p ^ 2 * (C (1 - wStar X Xs i) * (1 - wP i)) =
        C (1 - wStar X Xs i) * (p ^ 2 * (1 - wP i)) := by ring
    rw [e, PseudoExpectation.map_C_mul]
    have h3 := pEA_sq_mul_one_sub_w hE ha hp i
    have h4 := wStar_nonneg X Xs i
    have h5 := wStar_le_one X Xs i
    nlinarith [mul_nonneg (sub_nonneg.2 h5) (by linarith : 0 ≤ E (p ^ 2 * (1 - wP i)) +
      2 * a * coeffNorm (p ^ 2)), mul_nonneg h4 hc]
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  linarith

/-- `pE_bb_sq`: `Ẽ[bᵢ bⱼ g²] ≥ -4 a ‖g²‖` for `deg g ≤ 1`. -/
theorem pEA_bb_sq (hE : E.ApproxSatisfies (progSystemA eqs X T) a) (ha : 0 ≤ a)
    {g : MvPolynomial (PVar n d ι) ℝ} (hg : DegLE 1 g) (i j : Fin n) :
    -(4 * a * coeffNorm (g ^ 2)) ≤ E (bP (wStar X Xs) i * bP (wStar X Xs) j * g ^ 2) := by
  have hc : 0 ≤ a * coeffNorm (g ^ 2) := mul_nonneg ha (coeffNorm_nonneg _)
  have hg3 : DegLE 3 g := hg.mono (by norm_num)
  rcases bP_cases (ι := ι) X Xs i with ⟨-, hi⟩ | ⟨-, hi⟩ <;>
    rcases bP_cases (ι := ι) X Xs j with ⟨-, hj⟩ | ⟨-, hj⟩ <;> rw [hi, hj]
  · have e : (1 - wP i) * (1 - wP j) * g ^ 2 = g ^ 2 * ((1 - wP i) * (1 - wP j)) := by ring
    rw [e]
    have h1 := approx_ineq_two hE ha (progA_mem_one_sub_w i) (progA_mem_one_sub_w j)
      (IsSumSq.sq g) (by
        have h1 := hg.sq
        have h2 := degLE_one_sub_wP (d := d) (ι := ι) i
        have h3 := degLE_one_sub_wP (d := d) (ι := ι) j
        unfold DegLE at h1 h2 h3; omega)
    have hi2 := coeffNorm_one_sub_wP_le (d := d) (ι := ι) i
    have hj2 := coeffNorm_one_sub_wP_le (d := d) (ι := ι) j
    have hprod : coeffNorm (1 - wP (d := d) (ι := ι) i) * coeffNorm (1 - wP (d := d) (ι := ι) j)
        ≤ 4 := by
      nlinarith [coeffNorm_nonneg (1 - wP (d := d) (ι := ι) i),
        coeffNorm_nonneg (1 - wP (d := d) (ι := ι) j)]
    have := mul_le_mul_of_nonneg_left hprod hc
    linarith
  · have e : (1 - wP i) * 1 * g ^ 2 = g ^ 2 * (1 - wP i) := by ring
    rw [e]
    have := pEA_sq_mul_one_sub_w hE ha hg3 i
    linarith
  · have e : 1 * (1 - wP j) * g ^ 2 = g ^ 2 * (1 - wP j) := by ring
    rw [e]
    have := pEA_sq_mul_one_sub_w hE ha hg3 j
    linarith
  · rw [one_mul, one_mul]
    have := pE_sq_nonneg (E := E) (hg.mono (by norm_num))
    linarith

/-- The identity behind the sum-of-squares Cauchy–Schwarz inequality:
`(∑ bᵢ)(∑ bᵢ fᵢ²) - (∑ bᵢ fᵢ)² = ½ ∑ᵢ∑ⱼ bᵢ bⱼ (fᵢ - fⱼ)²`. -/
theorem cs_identity (b f : Fin n → MvPolynomial (PVar n d ι) ℝ) :
    (∑ i, b i) * (∑ i, b i * f i ^ 2) - (∑ i, b i * f i) ^ 2 =
      C (1 / 2 : ℝ) * ∑ i, ∑ j, b i * b j * (f i - f j) ^ 2 := by
  have h2 : (C (1 / 2 : ℝ) : MvPolynomial (PVar n d ι) ℝ) * 2 = 1 := by
    rw [mul_comm, two_mul, ← C_add]; norm_num
  have A1 : (∑ i, b i) * (∑ i, b i * f i ^ 2) = ∑ i, ∑ j, b i * (b j * f j ^ 2) :=
    Finset.sum_mul_sum _ _ _ _
  have A2 : (∑ i, b i) * (∑ i, b i * f i ^ 2) = ∑ i, ∑ j, (b i * f i ^ 2) * b j := by
    rw [mul_comm, Finset.sum_mul_sum]
  have A3 : (∑ i, b i * f i) ^ 2 = ∑ i, ∑ j, (b i * f i) * (b j * f j) := by
    rw [sq, Finset.sum_mul_sum]
  have key : C (1 / 2 : ℝ) * ∑ i, ∑ j, b i * b j * (f i - f j) ^ 2 =
      ∑ i, ∑ j, (C (1 / 2 : ℝ) * (b i * (b j * f j ^ 2)) +
        C (1 / 2 : ℝ) * ((b i * f i ^ 2) * b j) -
          (C (1 / 2 : ℝ) * 2) * ((b i * f i) * (b j * f j))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [key]
  have step : (∑ i, b i) * (∑ i, b i * f i ^ 2) - (∑ i, b i * f i) ^ 2 =
      C (1 / 2 : ℝ) * ((∑ i, b i) * (∑ i, b i * f i ^ 2)) +
        C (1 / 2 : ℝ) * ((∑ i, b i) * (∑ i, b i * f i ^ 2)) -
          (C (1 / 2 : ℝ) * 2) * (∑ i, b i * f i) ^ 2 := by
    linear_combination ((∑ i, b i * f i) ^ 2 - (∑ i, b i) * ∑ i, b i * f i ^ 2) * h2
  rw [step]
  nth_rewrite 1 [A1]
  rw [A2, A3, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]

/-- `pE_cauchySchwarz`: `Ẽ[(∑ bᵢ fᵢ)²] ≤ Ẽ[(∑ bᵢ)(∑ bᵢ fᵢ²)] + 2 a ∑ᵢ∑ⱼ ‖(fᵢ - fⱼ)²‖` for
`deg fᵢ ≤ 1`. -/
theorem pEA_cauchySchwarz (hE : E.ApproxSatisfies (progSystemA eqs X T) a) (ha : 0 ≤ a)
    (f : Fin n → MvPolynomial (PVar n d ι) ℝ) (hf : ∀ i, DegLE 1 (f i)) :
    E ((∑ i, bP (wStar X Xs) i * f i) ^ 2) ≤
      E ((∑ i, bP (wStar X Xs) i) * ∑ i, bP (wStar X Xs) i * f i ^ 2) +
        2 * a * ∑ i, ∑ j, coeffNorm ((f i - f j) ^ 2) := by
  have hsum : -(4 * a * ∑ i, ∑ j, coeffNorm ((f i - f j) ^ 2)) ≤
      E (∑ i, ∑ j, bP (wStar X Xs) i * bP (wStar X Xs) j * (f i - f j) ^ 2) := by
    rw [map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ => pEA_bb_sq hE ha ((hf i).sub (hf j)) i j
  have h := PseudoExpectation.map_C_mul E (1 / 2 : ℝ)
    (∑ i, ∑ j, bP (d := d) (ι := ι) (wStar X Xs) i * bP (wStar X Xs) j * (f i - f j) ^ 2)
  rw [← cs_identity, map_sub] at h
  linarith

end Slack

/-! ### The chain and the selector -/

section Chain

variable {eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)} {X Xs : Fin n → Vec d} {T a : ℝ}
  {E : PseudoExpectation (PVar n d ι) 8}

/-- `pE_null_sum`: `|Ẽ[r ∑ᵢ w⋆ᵢ wᵢ (⟨Yᵢ - μ⋆, u⟩ - ⟨X⋆ᵢ - μ⋆, u⟩)]| ≤
a ‖r‖ ∑ᵢ ∑_b |u_b| (1 + |X_{i,b}|)`. -/
theorem pEA_null_sum (hE : E.ApproxSatisfies (progSystemA eqs X T) a) (ha : 0 ≤ a)
    {r : MvPolynomial (PVar n d ι) ℝ} (hr : DegLE 6 r) (u μs : Vec d) :
    |E (r * ∑ i, C (wStar X Xs i) * (wP i * (xL u μs i - C (inner ℝ (Xs i - μs) u))))| ≤
      a * coeffNorm r * ∑ i, ∑ b, |u b| * (1 + |X i b|) := by
  rw [Finset.mul_sum, map_sum, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => pEA_null hE ha hr u μs i)

/-- The slack times one weighted square: with `q = T + ∑ⱼ (1 - w⋆ⱼ)`,
`Ẽ[(q - ∑ⱼ bⱼ) bᵢ p²] ≥ -2 a ‖p²‖ (κ_T + 2n)` for `deg p ≤ 3`. In the exact proof this is the step
`Ẽ[(q - ∑ⱼ bⱼ)(bᵢ p)²] ≥ 0` together with `bᵢ² = bᵢ`. -/
theorem pEA_slack_mul_b (hE : E.ApproxSatisfies (progSystemA eqs X T) a) (ha : 0 ≤ a)
    {p : MvPolynomial (PVar n d ι) ℝ} (hp : DegLE 3 p) (i : Fin n) :
    -(2 * a * coeffNorm (p ^ 2) * (coeffNorm (cardPolyR (n := n) (d := d) (ι := ι) T) + 2 * n)) ≤
      E ((C (T + ∑ j, (1 - wStar X Xs j)) - ∑ j, bP (wStar X Xs) j) *
        (bP (wStar X Xs) i * p ^ 2)) := by
  have hc : 0 ≤ a * coeffNorm (p ^ 2) := mul_nonneg ha (coeffNorm_nonneg _)
  have hκ := coeffNorm_nonneg (cardPolyR (n := n) (d := d) (ι := ι) T)
  have hdeg : ∀ f g : MvPolynomial (PVar n d ι) ℝ, DegLE 1 f → DegLE 1 g →
      (p ^ 2).totalDegree + f.totalDegree + g.totalDegree ≤ 8 := fun f g hf hg => by
    have h1 := hp.sq
    unfold DegLE at h1 hf hg; omega
  rcases bP_cases (ι := ι) X Xs i with ⟨-, h⟩ | ⟨-, h⟩
  · rw [slackA_eq, h]
    have e : (cardPolyR T + ∑ j, C (1 - wStar X Xs j) * (1 - wP j)) * ((1 - wP i) * p ^ 2) =
        p ^ 2 * (cardPolyR T * (1 - wP i)) +
          ∑ j, C (1 - wStar X Xs j) * (p ^ 2 * ((1 - wP j) * (1 - wP i))) := by
      rw [add_mul, Finset.sum_mul]
      exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun j _ => by ring)
    rw [e, map_add, map_sum]
    have h1 := approx_ineq_two hE ha progA_mem_card (progA_mem_one_sub_w i) (IsSumSq.sq p)
      (hdeg _ _ (degLE_cardPolyR T) (degLE_one_sub_wP i))
    have hci := coeffNorm_one_sub_wP_le (d := d) (ι := ι) i
    have h1' := mul_le_mul_of_nonneg_left hci (mul_nonneg hc hκ)
    have h2 : ∀ j, -(4 * a * coeffNorm (p ^ 2)) ≤
        E (C (1 - wStar X Xs j) * (p ^ 2 * ((1 - wP j) * (1 - wP i)))) := fun j => by
      rw [PseudoExpectation.map_C_mul]
      have h3 := approx_ineq_two hE ha (progA_mem_one_sub_w j) (progA_mem_one_sub_w i)
        (IsSumSq.sq p) (hdeg _ _ (degLE_one_sub_wP j) (degLE_one_sub_wP i))
      have hcj := coeffNorm_one_sub_wP_le (d := d) (ι := ι) j
      have hprod : coeffNorm (1 - wP (d := d) (ι := ι) j) *
          coeffNorm (1 - wP (d := d) (ι := ι) i) ≤ 4 := by
        nlinarith [coeffNorm_nonneg (1 - wP (d := d) (ι := ι) i),
          coeffNorm_nonneg (1 - wP (d := d) (ι := ι) j)]
      have h4 := mul_le_mul_of_nonneg_left hprod hc
      have hx : -(4 * a * coeffNorm (p ^ 2)) ≤ E (p ^ 2 * ((1 - wP j) * (1 - wP i))) := by
        linarith
      have h5 := wStar_nonneg X Xs j
      have h6 := wStar_le_one X Xs j
      nlinarith [mul_nonneg (sub_nonneg.2 h6) (by linarith : 0 ≤ E (p ^ 2 * ((1 - wP j) *
        (1 - wP i))) + 4 * a * coeffNorm (p ^ 2)), mul_nonneg h5 hc]
    have h3 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h2 j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    linarith
  · rw [h, one_mul, mul_comm _ (p ^ 2)]
    have h1 := pEA_sq_mul_slack (Xs := Xs) hE ha hp
    have : 0 ≤ a * coeffNorm (p ^ 2) *
        (coeffNorm (cardPolyR (n := n) (d := d) (ι := ι) T) + 2 * n) :=
      mul_nonneg hc (by positivity)
    linarith

/-- `pE_weighted`: with `q = T + ∑ᵢ (1 - w⋆ᵢ)` and `deg fᵢ ≤ 1`,
`Ẽ[(∑ bᵢ fᵢ)²] ≤ q Ẽ[∑ bᵢ fᵢ²] + 2a ∑ᵢ∑ⱼ ‖(fᵢ - fⱼ)²‖ + 2a (κ_T + 2n) ∑ᵢ ‖fᵢ²‖`, and
`Ẽ[∑ bᵢ fᵢ²] ≥ -2a ∑ᵢ ‖fᵢ²‖`. -/
theorem pEA_weighted (hE : E.ApproxSatisfies (progSystemA eqs X T) a) (ha : 0 ≤ a)
    (f : Fin n → MvPolynomial (PVar n d ι) ℝ) (hf : ∀ i, DegLE 1 (f i)) :
    E ((∑ i, bP (wStar X Xs) i * f i) ^ 2) ≤
        (T + ∑ i, (1 - wStar X Xs i)) * E (∑ i, bP (wStar X Xs) i * f i ^ 2) +
          (2 * a * ∑ i, ∑ j, coeffNorm ((f i - f j) ^ 2) +
            2 * a * (coeffNorm (cardPolyR (n := n) (d := d) (ι := ι) T) + 2 * n) *
              ∑ i, coeffNorm (f i ^ 2)) ∧
      -(2 * a * ∑ i, coeffNorm (f i ^ 2)) ≤ E (∑ i, bP (wStar X Xs) i * f i ^ 2) := by
  have hnn : -(2 * a * ∑ i, coeffNorm (f i ^ 2)) ≤ E (∑ i, bP (wStar X Xs) i * f i ^ 2) := by
    rw [map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := pEA_sq_mul_b (Xs := Xs) hE ha ((hf i).mono (by norm_num)) i
    rwa [mul_comm (f i ^ 2)] at this
  refine ⟨?_, hnn⟩
  have hcs := pEA_cauchySchwarz (Xs := Xs) hE ha f hf
  have hslack : -(2 * a * (coeffNorm (cardPolyR (n := n) (d := d) (ι := ι) T) + 2 * n) *
      ∑ i, coeffNorm (f i ^ 2)) ≤
      E ((C (T + ∑ j, (1 - wStar X Xs j)) - ∑ j, bP (wStar X Xs) j) *
        ∑ i, bP (wStar X Xs) i * f i ^ 2) := by
    have hs : E ((C (T + ∑ j, (1 - wStar X Xs j)) - ∑ j, bP (wStar X Xs) j) *
          ∑ i, bP (wStar X Xs) i * f i ^ 2) =
        ∑ i, E ((C (T + ∑ j, (1 - wStar X Xs j)) - ∑ j, bP (wStar X Xs) j) *
          (bP (wStar X Xs) i * f i ^ 2)) := by
      rw [Finset.mul_sum, map_sum]
    rw [hs, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := pEA_slack_mul_b (Xs := Xs) hE ha ((hf i).mono (by norm_num)) i
    linarith
  have h : E ((C (T + ∑ j, (1 - wStar X Xs j)) - ∑ j, bP (wStar X Xs) j) *
        ∑ i, bP (wStar X Xs) i * f i ^ 2) =
      (T + ∑ j, (1 - wStar X Xs j)) * E (∑ i, bP (wStar X Xs) i * f i ^ 2) -
        E ((∑ j, bP (wStar X Xs) j) * ∑ i, bP (wStar X Xs) i * f i ^ 2) := by
    rw [sub_mul, map_sub, PseudoExpectation.map_C_mul]
  linarith

/-- **Lemma 10.23** (`pE_selector`) for approximate satisfaction. With `cᵢ ≥ 0`, an integer
`q ≥ T + ∑ᵢ (1 - w⋆ᵢ)` with `q < n` (for an integer `T` one may take equality, as in the exact proof), and
`∑_{i ∈ B} cᵢ ≤ κ` for every `|B| ≤ q`: `Ẽ[∑ᵢ cᵢ bᵢ] ≤ κ + a (∑ᵢ cᵢ)(κ_T + 4n + 1)`. -/
theorem pEA_selector (hE : E.ApproxSatisfies (progSystemA eqs X T) a) (ha : 0 ≤ a)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (κ : ℝ) (q : ℕ)
    (hq : T + ∑ i, (1 - wStar X Xs i) ≤ q) (hqn : q < n)
    (hκ : ∀ B : Finset (Fin n), B.card ≤ q → ∑ i ∈ B, c i ≤ κ) :
    E (∑ i, C (c i) * bP (wStar X Xs) i) ≤
      κ + a * (∑ i, c i) * (coeffNorm (cardPolyR (n := n) (d := d) (ι := ι) T) + 4 * n + 1) := by
  classical
  -- the three inequalities, at `p = 1`
  have h1 := pEA_sq_mul_slack (Xs := Xs) hE ha (p := 1) DegLE.one
  rw [one_pow, one_mul, coeffNorm_one, mul_one, map_sub, PseudoExpectation.map_C, map_sum] at h1
  have h2 : ∀ i, -a ≤ 1 - E (bP (wStar X Xs) i) := fun i => by
    have := pEA_sq_mul_one_sub_b (Xs := Xs) hE ha (p := 1) DegLE.one i
    rwa [one_pow, one_mul, coeffNorm_one, mul_one, map_sub, PseudoExpectation.map_one] at this
  have h3 : ∀ i, -(2 * a) ≤ E (bP (wStar X Xs) i) := fun i => by
    have := pEA_sq_mul_b (Xs := Xs) hE ha (p := 1) DegLE.one i
    rwa [one_pow, one_mul, coeffNorm_one, mul_one] at this
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = T + ∑ i, (1 - wStar X Xs i) := ⟨_, rfl⟩
  rw [← hQ] at h1 hq
  set κT := coeffNorm (cardPolyR (n := n) (d := d) (ι := ι) T)
  have hκT : 0 ≤ κT := coeffNorm_nonneg _
  set S := ∑ i, c i
  -- the dominating set
  obtain ⟨B, hBc, hBtop⟩ := exists_top_finset c q (by simpa using hqn.le)
  have hne : (Finset.univ \ B).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro h
    have := Finset.card_le_card h
    simp [hBc] at this
    omega
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (Finset.univ \ B) c hne
  set t := c j₀
  have ht0 : 0 ≤ t := hc j₀
  have htS : t ≤ S := Finset.single_le_sum (fun i _ => hc i) (Finset.mem_univ j₀)
  have hBt : ∀ i ∈ B, t ≤ c i := fun i hi =>
    hBtop i hi j₀ (Finset.mem_sdiff.1 hj₀).2
  have hBct : ∀ j ∉ B, c j ≤ t := fun j hj =>
    hmax j (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hj⟩)
  have hκB : ∑ i ∈ B, c i ≤ κ := hκ B hBc.le
  have hBS : ∑ i ∈ B, c i ≤ S :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hc i
  -- the identity (10.13)
  have hlin : E (∑ i, C (c i) * bP (wStar X Xs) i) = ∑ i, c i * E (bP (wStar X Xs) i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => PseudoExpectation.map_C_mul _ _ _
  have hsplit : ∀ F : Fin n → ℝ, ∑ i, F i = ∑ i ∈ B, F i + ∑ i ∈ Finset.univ \ B, F i :=
    fun F => by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have key : κ - ∑ i, c i * E (bP (wStar X Xs) i) =
      t * (Q - ∑ i, E (bP (wStar X Xs) i)) + t * (q - Q) +
        ∑ i ∈ B, (c i - t) * (1 - E (bP (wStar X Xs) i)) +
          ∑ j ∈ Finset.univ \ B, (t - c j) * E (bP (wStar X Xs) j) + (κ - ∑ i ∈ B, c i) := by
    rw [hsplit (fun i => c i * E (bP (wStar X Xs) i)), hsplit (fun i => E (bP (wStar X Xs) i))]
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_one, ← Finset.mul_sum]
    rw [Finset.sum_const, hBc, nsmul_eq_mul]
    ring
  -- lower bounds for the terms
  have hA := mul_le_mul_of_nonneg_left h1 ht0
  have hB : 0 ≤ t * (q - Q) := mul_nonneg ht0 (by linarith)
  have hC : -(a * S) ≤ ∑ i ∈ B, (c i - t) * (1 - E (bP (wStar X Xs) i)) := by
    have : ∑ i ∈ B, -(a * c i) ≤ ∑ i ∈ B, (c i - t) * (1 - E (bP (wStar X Xs) i)) :=
      Finset.sum_le_sum fun i hi => by
        have := h2 i
        nlinarith [mul_nonneg (sub_nonneg.2 (hBt i hi))
          (by linarith : 0 ≤ 1 - E (bP (wStar X Xs) i) + a), mul_nonneg ha ht0]
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at this
    nlinarith [mul_le_mul_of_nonneg_left hBS ha]
  have hD : -(2 * a * t * n) ≤ ∑ j ∈ Finset.univ \ B, (t - c j) * E (bP (wStar X Xs) j) := by
    have : ∑ j ∈ Finset.univ \ B, -(2 * a * t) ≤
        ∑ j ∈ Finset.univ \ B, (t - c j) * E (bP (wStar X Xs) j) :=
      Finset.sum_le_sum fun j hj => by
        have := h3 j
        have hj' := hBct j (Finset.mem_sdiff.1 hj).2
        nlinarith [mul_nonneg (sub_nonneg.2 hj')
          (by linarith : 0 ≤ E (bP (wStar X Xs) j) + 2 * a), mul_nonneg ha (hc j)]
    rw [Finset.sum_const, nsmul_eq_mul] at this
    have hcard : ((Finset.univ \ B).card : ℝ) ≤ n := by
      have := Finset.card_le_univ (Finset.univ \ B)
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    nlinarith [mul_le_mul_of_nonneg_right hcard (by positivity : (0 : ℝ) ≤ 2 * a * t)]
  have hE' : 0 ≤ κ - ∑ i ∈ B, c i := by linarith
  have hT1 : a * t * (κT + 2 * n) ≤ a * S * (κT + 2 * n) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htS ha) (by positivity)
  have hT2 : 2 * a * t * n ≤ 2 * a * S * n :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htS (by linarith)) (by positivity)
  rw [hlin]
  nlinarith

end Chain

end SparseMean.Deficit
