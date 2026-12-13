module

public import MaxCut.PE
public import SumOfSquares.Soundness
public import SumOfSquares.Toolkit.Nonnegativity.Duality.Cube

/-!
# From an approximate pseudo-expectation to an exactly valid one

sos-lean's solver returns a degree-`ℓ` pseudo-expectation `Ẽ` (exactly positive semidefinite) that
satisfies `xᵢ² = 1` only up to `η'`. Its **repair**

`L = (1 - θ) · (Ẽ ∘ cubeReduce) + θ · U`,

with `U` the uniform distribution on `{±1}ⁿ` and `cubeReduce` the reduction modulo `xᵢ² = 1`, is
valid in degree `ℓ` (`valid_repair`) as soon as `θ ≥ η' ℓ N`, where `N` is the number of
multilinear monomials of degree at most `ℓ/2`.

**Proof of positivity.** For `2 deg g ≤ ℓ`, let `h = cubeReduce g = ∑_S c_S x_S`. Then `g²` and `h²`
agree on the cube, so `cubeReduce (g²) = cubeReduce (h²)` and `U(g²) = U(h²) = ∑_S c_S²`
(orthonormality of the monomials, sos-lean's `uniform_sq_sum`). The equality
`h² = cubeReduce(h²)` is derived from `xᵢ² = 1` in degree `deg h² ≤ ℓ` and size
`ℓ ‖h²‖₁ ≤ ℓ ‖h‖₁²` (sos-lean's `sub_cubeReduce`), so `|Ẽ(h²) - Ẽ(cubeReduce (h²))| ≤ η' ℓ ‖h‖₁²`,
and `‖h‖₁² ≤ N ∑_S c_S²`. With `Ẽ(h²) ≥ 0`, `L(g²) ≥ (θ - η' ℓ N) ∑_S c_S² ≥ 0`.

**Equalities.** A multiple of `xᵢ² - 1` vanishes on the cube; its reduction is multilinear and
vanishes on the cube, hence is `0`, and `U` vanishes on it.
-/

@[expose] public section

open MvPolynomial Finset

namespace MaxCut

open SoS SoS.Duality.CubePM

variable {n : ℕ}

/-! ### The reduction as a linear map -/

theorem degreeOf_cubeReduce_lt' (p : Poly n) (i : Fin n) : (cubeReduce p).degreeOf i < 2 := by
  classical
  refine (degreeOf_lt_iff (by norm_num)).2 fun m' hm' ↦ ?_
  obtain ⟨m, -, hm⟩ := mem_biUnion.1 (support_sum hm')
  rw [mem_singleton.1 (support_monomial_subset hm), parityExp_apply]
  exact Nat.mod_lt _ two_pos

theorem eval_cubeReduce {x : Fin n → ℝ} (hx : ∀ i, x i ^ 2 = 1) (p : Poly n) :
    eval x (cubeReduce p) = eval x p := by
  have h2 := (DerivesEq.sub_cubeReduce p).eval_eq_zero (eval_eq_zero_of_mem hx)
  rw [eval_sub, sub_eq_zero] at h2
  exact h2.symm

/-- A polynomial that vanishes on `{±1}ⁿ` reduces to `0`. -/
theorem cubeReduce_eq_zero {e : Poly n} (he : ∀ x : Fin n → ℝ, (∀ i, x i ^ 2 = 1) → eval x e = 0) :
    cubeReduce e = 0 := by
  refine eq_zero_of_eval_zero_at_prod_finset _ (fun _ ↦ {-1, 1})
    (fun i ↦ (degreeOf_cubeReduce_lt' e i).trans_eq (card_pair (by norm_num)).symm) fun x hx ↦ ?_
  have hx' : ∀ i, x i ^ 2 = 1 := fun i ↦ by
    rcases mem_insert.1 (hx i) with h | h
    · rw [h]; norm_num
    · rw [mem_singleton.1 h, one_pow]
  rw [eval_cubeReduce hx', he x hx']

/-- Two polynomials of degree at most `1` in every variable that agree on `{±1}ⁿ` are equal. -/
theorem multilinear_ext {p q : Poly n} (hp : ∀ i, p.degreeOf i < 2) (hq : ∀ i, q.degreeOf i < 2)
    (h : ∀ x : Fin n → ℝ, (∀ i, x i ^ 2 = 1) → eval x p = eval x q) : p = q := by
  rw [← sub_eq_zero]
  refine eq_zero_of_eval_zero_at_prod_finset _ (fun _ ↦ {-1, 1})
    (fun i ↦ ?_) fun x hx ↦ ?_
  · refine lt_of_le_of_lt (degreeOf_sub_le i p q) ?_
    rw [card_pair (by norm_num)]
    exact max_lt (hp i) (hq i)
  · have hx' : ∀ i, x i ^ 2 = 1 := fun i ↦ by
      rcases mem_insert.1 (hx i) with h | h
      · rw [h]; norm_num
      · rw [mem_singleton.1 h, one_pow]
    rw [eval_sub, h x hx', sub_self]

theorem cubeReduce_congr {p q : Poly n}
    (h : ∀ x : Fin n → ℝ, (∀ i, x i ^ 2 = 1) → eval x p = eval x q) :
    cubeReduce p = cubeReduce q :=
  multilinear_ext (degreeOf_cubeReduce_lt' _) (degreeOf_cubeReduce_lt' _)
    (fun x hx ↦ by rw [eval_cubeReduce hx, eval_cubeReduce hx, h x hx])

theorem cubeReduce_add (p q : Poly n) : cubeReduce (p + q) = cubeReduce p + cubeReduce q :=
  multilinear_ext (degreeOf_cubeReduce_lt' _)
    (fun i ↦ lt_of_le_of_lt (degreeOf_add_le i _ _)
      (max_lt (degreeOf_cubeReduce_lt' p i) (degreeOf_cubeReduce_lt' q i)))
    (fun x hx ↦ by simp [eval_cubeReduce hx])

theorem cubeReduce_smul (c : ℝ) (p : Poly n) : cubeReduce (c • p) = c • cubeReduce p :=
  multilinear_ext (degreeOf_cubeReduce_lt' _)
    (fun i ↦ lt_of_le_of_lt (by rw [smul_eq_C_mul]; exact degreeOf_C_mul_le _ _ _)
      (degreeOf_cubeReduce_lt' p i))
    (fun x hx ↦ by simp [eval_cubeReduce hx, smul_eq_C_mul])

theorem cubeReduce_one : cubeReduce (1 : Poly n) = 1 :=
  multilinear_ext (degreeOf_cubeReduce_lt' _) (fun i ↦ by simp)
    (fun x hx ↦ by rw [eval_cubeReduce hx])

/-- `cubeReduce` as a linear map. -/
noncomputable def cubeRed : Poly n →ₗ[ℝ] Poly n where
  toFun := cubeReduce
  map_add' := cubeReduce_add
  map_smul' := cubeReduce_smul

theorem cubeRed_apply (p : Poly n) : cubeRed p = cubeReduce p := rfl

/-! ### The multilinear representation -/

open Duality.Boolean (levels mem_levels) in
/-- The reduction of `p` of degree at most `k` is `∑_{|S| ≤ k} c_S x_S`. -/
theorem cubeReduce_eq_sum {k : ℕ} {p : Poly n} (hp : p.totalDegree ≤ k) :
    ∃ c : Poly n → ℝ, cubeReduce p = ∑ b ∈ (levels k).map monomialEmb, C (c b) * b := by
  classical
  set g : (Fin n →₀ ℕ) → Poly n := fun m ↦ monomialEmb (parityExp m).support
  have hg : ∀ m ∈ p.support, g m ∈ (levels k).map monomialEmb := fun m hm ↦ by
    refine mem_map_of_mem _ (mem_levels.2 ?_)
    calc (parityExp m).support.card ≤ m.support.card := card_le_card Finsupp.support_mapRange
      _ = ∑ _i ∈ m.support, 1 := card_eq_sum_ones _
      _ ≤ ∑ i ∈ m.support, m i :=
          sum_le_sum fun _ hi ↦ Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
      _ = m.degree := rfl
      _ ≤ k := (le_totalDegree hm).trans hp
  refine ⟨fun b ↦ ∑ m ∈ p.support with g m = b, p.coeff m, ?_⟩
  rw [cubeReduce, ← sum_fiberwise_of_maps_to hg]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [map_sum, sum_mul]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [monomial_parityExp, ← (mem_filter.1 hm).2]

open Duality.Boolean (levels mem_levels) in
theorem totalDegree_sum_levels (k : ℕ) (c : Poly n → ℝ) :
    (∑ b ∈ (levels k : Finset (Finset (Fin n))).map monomialEmb, C (c b) * b).totalDegree ≤ k := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb ↦ ?_)
  obtain ⟨S, hS, rfl⟩ := mem_map.1 hb
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, monomialEmb_apply]
  refine (totalDegree_finsetProd _ _).trans ?_
  simp only [totalDegree_X, sum_const, smul_eq_mul, mul_one]
  exact mem_levels.1 hS

open Duality.Boolean (levels) in
theorem coeffNorm1_sum_levels (k : ℕ) (c : Poly n → ℝ) :
    coeffNorm1 (∑ b ∈ (levels k : Finset (Finset (Fin n))).map monomialEmb, C (c b) * b) ≤
      ∑ b ∈ (levels k : Finset (Finset (Fin n))).map monomialEmb, |c b| := by
  refine (coeffNorm1_sum_le _ _).trans (sum_le_sum fun b hb ↦ ?_)
  obtain ⟨S, -, rfl⟩ := mem_map.1 hb
  refine (coeffNorm1_mul_le _ _).trans (le_of_eq ?_)
  rw [monomialEmb_apply, coeffNorm1_prod_X, mul_one]
  rw [coeffNorm1_eq_of_support_subset (U := {0}) (by
    rw [← monomial_zero']; exact support_monomial_subset), sum_singleton, coeff_zero_C]

/-! ### The repair -/

/-- The uniform distribution on `{±1}ⁿ`, as a functional. -/
noncomputable def unifFnl (ℓ : ℕ) : Fnl n := (PseudoExpectation.uniform ℓ point).toLinearMap

theorem unifFnl_apply (ℓ : ℕ) (f : Poly n) :
    unifFnl ℓ f = (2 ^ n : ℝ)⁻¹ * ∑ a : Fin n → Bool, eval (point a) f := by
  simp [unifFnl, PseudoExpectation.uniform_apply, Fintype.card_fun]

theorem point_sq (a : Fin n → Bool) (i : Fin n) : point a i ^ 2 = 1 := by
  simp [point, Cube.sgn_sq]

theorem unifFnl_congr (ℓ : ℕ) {p q : Poly n}
    (h : ∀ x : Fin n → ℝ, (∀ i, x i ^ 2 = 1) → eval x p = eval x q) :
    unifFnl ℓ p = unifFnl ℓ q := by
  rw [unifFnl_apply, unifFnl_apply]
  congr 1
  exact sum_congr rfl fun a _ ↦ h _ (point_sq a)

/-- The repair `(1 - θ) · (Ẽ ∘ cubeReduce) + θ · U`. -/
noncomputable def repair {ℓ : ℕ} (E : PseudoExpectation (Fin n) ℓ) (θ : ℝ) : Fnl n :=
  (1 - θ) • (E.toLinearMap ∘ₗ cubeRed) + θ • unifFnl ℓ

theorem repair_apply {ℓ : ℕ} (E : PseudoExpectation (Fin n) ℓ) (θ : ℝ) (f : Poly n) :
    repair E θ f = (1 - θ) * E (cubeReduce f) + θ * unifFnl ℓ f := by
  simp only [repair, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    smul_eq_mul, PseudoExpectation.coe_toLinearMap]
  rfl

open Duality.Boolean (levels) in
/-- **The repair is valid** in degree `ℓ`, for `η' ℓ N ≤ θ ≤ 1`. -/
theorem valid_repair {ℓ : ℕ} (E : PseudoExpectation (Fin n) ℓ) {η' θ : ℝ} (hη : 0 ≤ η')
    (hE : E.ApproxSatisfies (cubeSystem (Fin n)) η')
    (hθ : η' * ℓ * ((levels (ℓ / 2) : Finset (Finset (Fin n))).card) ≤ θ) (hθ1 : θ ≤ 1) :
    Valid (repair E θ) ℓ := by
  classical
  have hθ0 : 0 ≤ θ := le_trans (by positivity) hθ
  refine ⟨?_, fun g hg ↦ ?_, fun i r _ ↦ ?_⟩
  · -- `L 1 = 1`
    rw [repair_apply]
    have h1 : cubeReduce (1 : Poly n) = 1 := cubeReduce_one
    rw [h1, E.map_one, unifFnl_apply]
    simp [Fintype.card_fun]
  · -- positivity
    set k := ℓ / 2
    have hgk : g.totalDegree ≤ k := by omega
    obtain ⟨c, hc⟩ := cubeReduce_eq_sum (k := k) hgk
    set h := cubeReduce g
    set F := (levels k : Finset (Finset (Fin n))).map monomialEmb
    have hdeg_h : h.totalDegree ≤ k := by rw [hc]; exact totalDegree_sum_levels k c
    have hsq : ∀ x : Fin n → ℝ, (∀ i, x i ^ 2 = 1) → eval x (g * g) = eval x (h * h) := by
      intro x hx; simp [h, eval_cubeReduce hx]
    -- the uniform part
    have hU : unifFnl ℓ (g * g) = ∑ b ∈ F, c b ^ 2 := by
      rw [unifFnl_congr ℓ hsq, show h * h = h ^ 2 from (sq h).symm, hc]
      exact uniform_sq_sum ℓ (levels k) c
    -- the reduced part
    have hred : cubeReduce (g * g) = cubeReduce (h * h) := cubeReduce_congr hsq
    have hEhh : 0 ≤ E (h * h) := E.map_mul_self_nonneg (by omega)
    have hdeg2 : (h * h).totalDegree ≤ ℓ :=
      (totalDegree_mul _ _).trans (by omega)
    have hder := DerivesEq.sub_cubeReduce (h * h)
    have habs := hder.abs_apply_le hη hE hdeg2
    have hnorm : coeffNorm1 (h * h) ≤ (∑ b ∈ F, |c b|) ^ 2 := by
      refine (coeffNorm1_mul_le _ _).trans ?_
      have := coeffNorm1_sum_levels k c
      rw [← hc] at this
      rw [sq]
      exact mul_le_mul this this (coeffNorm1_nonneg _) (sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hcs : (∑ b ∈ F, |c b|) ^ 2 ≤ F.card * ∑ b ∈ F, c b ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := F) (f := fun b ↦ |c b|)
      simpa [sq_abs] using this
    have hFcard : (F.card : ℝ) = (levels k : Finset (Finset (Fin n))).card := by
      simp [F, card_map]
    have hsum0 : 0 ≤ ∑ b ∈ F, c b ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
    have hlow : -(η' * ℓ * F.card * ∑ b ∈ F, c b ^ 2) ≤ E (cubeReduce (h * h)) := by
      rw [map_sub] at habs
      have hZ : (h * h).totalDegree * coeffNorm1 (h * h) ≤ ℓ * (F.card * ∑ b ∈ F, c b ^ 2) := by
        refine mul_le_mul (by exact_mod_cast hdeg2) (hnorm.trans hcs) (coeffNorm1_nonneg _)
          (Nat.cast_nonneg _)
      have := (abs_le.1 habs).2
      nlinarith [mul_le_mul_of_nonneg_left hZ hη]
    rw [repair_apply, hred, hU]
    rw [hFcard] at hlow
    have h1θ : 0 ≤ 1 - θ := by linarith
    set Xv := η' * ℓ * ((levels k : Finset (Finset (Fin n))).card : ℝ) * ∑ b ∈ F, c b ^ 2
    have hX0 : 0 ≤ Xv := by positivity
    have ha := mul_le_mul_of_nonneg_left hlow h1θ
    have hb : -Xv ≤ (1 - θ) * -Xv := by nlinarith
    have hc' := mul_le_mul_of_nonneg_right hθ hsum0
    have : Xv = η' * ℓ * ((levels k : Finset (Finset (Fin n))).card : ℝ) * ∑ b ∈ F, c b ^ 2 :=
      rfl
    linarith
  · -- equalities
    have hvan : ∀ x : Fin n → ℝ, (∀ i, x i ^ 2 = 1) → eval x (r * (X i ^ 2 - 1)) = 0 := by
      intro x hx; simp [hx i]
    rw [repair_apply, cubeReduce_eq_zero hvan, map_zero, mul_zero, zero_add,
      unifFnl_congr ℓ (q := 0) (fun x hx ↦ by rw [hvan x hx, map_zero]), map_zero, mul_zero]

end MaxCut
