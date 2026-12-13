module

public import MaxCut.SolverBridge

/-!
# Multilinear moment tables

The concrete algorithm stores a functional on the hypercube as its **table** `T : Finset (Fin n) → ℚ`
of multilinear moments, `T S = L(x_S)`. The functional `ofTab T` sends a monomial `xᵅ` to `T` of the
odd support of `α`, the set of `i` with `αᵢ` odd (sos-lean's `parityExp`); it is sos-lean's Riesz
functional of these moments.

* `cond_ofTab`: conditioning commutes with tables, exactly: `cond (ofTab T) j c = ofTab (condTab T j c)`
  with `condTab T j c S = (T S + c T (S ∆ {j})) / (T ∅ + c T {j})` (and `T` when the denominator
  vanishes);
* `prob_ofTab`, `mean_ofTab`: the sign probabilities and the means are table entries;
* `repair_eq_ofTab`: the repair of a solver output `out` agrees in degree `ℓ` with the table
  `repTab θ (outTab n ℓ out)`, computed from `out` in `ℚ`; `valid_ofTab_repTab` transfers validity.
-/

@[expose] public section

open MvPolynomial SoS SoS.Solver SoS.Duality.CubePM

namespace MaxCut

variable {n : ℕ}

/-- Multilinear moment tables. -/
abbrev Tab (n : ℕ) := Finset (Fin n) → ℚ

/-- The odd support of an exponent. -/
noncomputable def oddSet (α : Fin n →₀ ℕ) : Finset (Fin n) := (parityExp α).support

theorem mem_oddSet {α : Fin n →₀ ℕ} {i : Fin n} : i ∈ oddSet α ↔ α i % 2 = 1 := by
  rw [oddSet, Finsupp.mem_support_iff, parityExp_apply]
  omega

theorem oddSet_add_single (α : Fin n →₀ ℕ) (j : Fin n) :
    oddSet (α + Finsupp.single j 1) = symmDiff (oddSet α) {j} := by
  classical
  ext i
  rw [Finset.mem_symmDiff, mem_oddSet, mem_oddSet, Finset.mem_singleton, Finsupp.add_apply,
    Finsupp.single_apply]
  by_cases h : j = i
  · subst h
    simp only [if_true, true_and, not_true_eq_false, and_false, false_or]
    rcases Nat.mod_two_eq_zero_or_one (α j) with h | h <;> simp [h, Nat.add_mod]
  · have h' : i ≠ j := Ne.symm h
    simp [h, h']

theorem oddSet_zero : oddSet (0 : Fin n →₀ ℕ) = ∅ := by
  ext i; simp [mem_oddSet]

theorem oddSet_single (j : Fin n) : oddSet (Finsupp.single j 1) = {j} := by
  have := oddSet_add_single 0 j
  rw [zero_add, oddSet_zero] at this
  rw [this]; simp

/-- The functional of a table. -/
noncomputable def ofTab (T : Tab n) : Fnl n := riesz fun α ↦ (T (oddSet α) : ℝ)

theorem ofTab_monomial (T : Tab n) (α : Fin n →₀ ℕ) (c : ℝ) :
    ofTab T (monomial α c) = c * T (oddSet α) := by
  rw [ofTab, riesz_monomial]

theorem ofTab_one (T : Tab n) : ofTab T 1 = T ∅ := by
  rw [← C_1, C_apply, ofTab_monomial, oddSet_zero, one_mul]

theorem ofTab_X (T : Tab n) (j : Fin n) : ofTab T (X j) = T {j} := by
  rw [X, ofTab_monomial, oddSet_single, one_mul]

/-- Two functionals agree when they agree on monomials. -/
theorem fnl_ext {L L' : Fnl n} (h : ∀ α : Fin n →₀ ℕ, L (monomial α 1) = L' (monomial α 1)) :
    L = L' := by
  refine (basisMonomials (Fin n) ℝ).ext fun α ↦ ?_
  rw [coe_basisMonomials]
  exact h α

/-- Two functionals agree in degree `d` when they agree on the monomials of degree at most `d`. -/
theorem fnl_eq_of_monomial {L L' : Fnl n} {d : ℕ}
    (h : ∀ α : Fin n →₀ ℕ, α.degree ≤ d → L (monomial α 1) = L' (monomial α 1))
    {p : Poly n} (hp : p.totalDegree ≤ d) : L p = L' p := by
  rw [p.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hdeg : α.degree ≤ d := (le_totalDegree hα).trans hp
  rw [show monomial α (p.coeff α) = p.coeff α • monomial α 1 by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, map_smul, h α hdeg]

/-- Validity transfers along agreement in degree `d`. -/
theorem Valid.of_agree {L L' : Fnl n} {d : ℕ} (hL : Valid L d)
    (h : ∀ p : Poly n, p.totalDegree ≤ d → L p = L' p) : Valid L' d := by
  refine ⟨?_, fun g hg ↦ ?_, fun i r hr ↦ ?_⟩
  · rw [← h 1 (by simp), hL.1]
  · rw [← h _ ((totalDegree_mul g g).trans (by omega))]
    exact hL.2.1 g hg
  · have h2 : (X i ^ 2 - 1 : Poly n).totalDegree ≤ 2 := by
      rw [totalDegree_X_sq_sub_one]
    rw [← h _ ((totalDegree_mul _ _).trans (by omega))]
    exact hL.2.2 i r hr

/-! ### Multiplication by a variable -/

/-- The table of `f ↦ T(xⱼ f)`. -/
def shiftTab (T : Tab n) (j : Fin n) : Tab n := fun S ↦ T (symmDiff S {j})

theorem ofTab_X_mul (T : Tab n) (j : Fin n) (p : Poly n) :
    ofTab T (X j * p) = ofTab (shiftTab T j) p := by
  have : ofTab T ∘ₗ LinearMap.mulLeft ℝ (X j) = ofTab (shiftTab T j) := by
    refine fnl_ext fun α ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, X, monomial_mul_monomial, one_mul, ofTab_monomial,
      ofTab_monomial, add_comm, oddSet_add_single, shiftTab]
  exact LinearMap.congr_fun this p

theorem shiftTab_shiftTab (T : Tab n) (j : Fin n) : shiftTab (shiftTab T j) j = T := by
  funext S
  simp [shiftTab, symmDiff_symmDiff_cancel_right]

theorem apply_C_mul (L : Fnl n) (a : ℝ) (p : Poly n) : L (C a * p) = a * L p := by
  rw [C_mul', map_smul, smul_eq_mul]

/-! ### Conditioning -/

/-- The sign `±1` in `ℚ`. -/
def sgnQ (c : Bool) : ℚ := if c then 1 else -1

theorem sgnQ_cast (c : Bool) : ((sgnQ c : ℚ) : ℝ) = sgn c := by cases c <;> simp [sgnQ, sgn]

/-- The probability of the sign `c` at `j`. -/
def probTab (T : Tab n) (j : Fin n) (c : Bool) : ℚ := (T ∅ + sgnQ c * T {j}) / 2

/-- The table of the functional conditioned on `xⱼ = c`. -/
def condTab (T : Tab n) (j : Fin n) (c : Bool) : Tab n :=
  if probTab T j c = 0 then T else fun S ↦ (T S + sgnQ c * T (symmDiff S {j})) / 2 / probTab T j c

theorem indic_mul_indic_mul (j : Fin n) (c : Bool) (f : Poly n) :
    indic j c * indic j c * f =
      C (1 / 4) * f + C (sgn c / 2) * (X j * f) + C (sgn c ^ 2 / 4) * (X j * (X j * f)) := by
  have e1 : (C (1 / 4) : Poly n) = C (1 / 2) * C (1 / 2) := by rw [← C_mul]; norm_num
  have e2 : (C (sgn c / 2) : Poly n) = 2 * (C (1 / 2) * C (1 / 2) * C (sgn c)) := by
    rw [← C_mul, ← C_mul, show (2 : Poly n) = C 2 from rfl, ← C_mul]; congr 1; ring
  have e3 : (C (sgn c ^ 2 / 4) : Poly n) = C (1 / 2) * C (1 / 2) * C (sgn c) * C (sgn c) := by
    rw [← C_mul, ← C_mul, ← C_mul]; congr 1; ring
  rw [e1, e2, e3, indic]
  ring

/-- The weighted functional `f ↦ T(p_c² f)` as a table expression. -/
theorem ofTab_indic_mul (T : Tab n) (j : Fin n) (c : Bool) (f : Poly n) :
    ofTab T (indic j c * indic j c * f) =
      (ofTab T f + sgn c * ofTab (shiftTab T j) f) / 2 := by
  rw [indic_mul_indic_mul, map_add, map_add, apply_C_mul, apply_C_mul, apply_C_mul,
    ofTab_X_mul T j (X j * f), ofTab_X_mul (shiftTab T j) j f, shiftTab_shiftTab,
    ofTab_X_mul T j f, sgn_sq]
  ring

theorem prob_ofTab (T : Tab n) (j : Fin n) (c : Bool) :
    prob (ofTab T) j c = probTab T j c := by
  have := ofTab_indic_mul T j c 1
  rw [mul_one] at this
  have hs : symmDiff (∅ : Finset (Fin n)) {j} = {j} := by ext; simp [Finset.mem_symmDiff]
  rw [prob, this, ofTab_one, ofTab_one, probTab]
  simp [shiftTab, sgnQ_cast, hs]

theorem mean_ofTab (T : Tab n) (i : Fin n) : mean (ofTab T) i = T {i} := ofTab_X T i

theorem cond_ofTab (T : Tab n) (j : Fin n) (c : Bool) :
    cond (ofTab T) j c = ofTab (condTab T j c) := by
  have hp : prob (ofTab T) j c = 0 ↔ probTab T j c = 0 := by
    rw [prob_ofTab]; exact_mod_cast Iff.rfl
  unfold cond condTab
  by_cases h : probTab T j c = 0
  · rw [if_pos (hp.2 h), if_pos h]
  rw [if_neg (fun h' ↦ h (hp.1 h')), if_neg h]
  refine fnl_ext fun α ↦ ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, ofTab_indic_mul,
    prob_ofTab, ofTab_monomial, ofTab_monomial, ofTab_monomial, shiftTab, smul_eq_mul]
  push_cast
  rw [sgnQ_cast]
  field_simp

/-! ### Reading the solver's output -/

/-- The sum of the coefficients of the terms of `out` with exponent `α` (on the first `n`
variables). -/
def coeffQ (n : ℕ) (out : RawPoly) (α : Fin n → ℕ) : ℚ :=
  ((out.filter fun t ↦ decide (∀ i : Fin n, t.1.getD i 0 = α i)).map Prod.snd).sum

theorem prod_X_pow_eq_monomial (e : Fin n → ℕ) :
    (∏ i : Fin n, X i ^ e i : Poly n) = monomial (Finsupp.equivFunOnFinite.symm e) 1 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun i ↦ pow_zero _)]
  rfl

theorem coeff_toPoly (out : RawPoly) (α : Fin n →₀ ℕ) :
    (out.toPoly n).coeff α = coeffQ n out α := by
  classical
  induction out with
  | nil => simp [RawPoly.toPoly, coeffQ]
  | cons t rest ih =>
    have e : RawPoly.toPoly n (t :: rest) =
        C (t.2 : ℝ) * ∏ i : Fin n, X i ^ t.1.getD i 0 + RawPoly.toPoly n rest := by
      simp [RawPoly.toPoly]
    rw [e, MvPolynomial.coeff_add, ih, prod_X_pow_eq_monomial, C_mul_monomial, mul_one, coeff_monomial]
    simp only [coeffQ, List.filter_cons]
    by_cases h : ∀ i : Fin n, t.1.getD i 0 = α i
    · have hα : Finsupp.equivFunOnFinite.symm (fun i : Fin n ↦ t.1.getD i 0) = α := by
        ext i; simpa using h i
      rw [if_pos hα, if_pos (by simpa using h)]
      simp
    · have hα : Finsupp.equivFunOnFinite.symm (fun i : Fin n ↦ t.1.getD i 0) ≠ α := by
        intro h'; apply h; intro i; rw [← h']; simp
      rw [if_neg hα, if_neg (by simpa using h)]
      simp

/-- The indicator exponent of a set. -/
noncomputable def indExp (S : Finset (Fin n)) : Fin n →₀ ℕ := ∑ i ∈ S, Finsupp.single i 1

theorem parityExp_eq_indExp (α : Fin n →₀ ℕ) : parityExp α = indExp (oddSet α) := by
  classical
  ext i
  rw [parityExp_apply, indExp, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  by_cases h : α i % 2 = 1
  · rw [if_pos (mem_oddSet.2 h), h]
  · rw [if_neg (fun h' ↦ h (mem_oddSet.1 h'))]; omega

/-- The table of the solver output `out`, in degree `ℓ`. -/
def outTab (n ℓ : ℕ) (out : RawPoly) : Tab n :=
  fun S ↦ if S.card ≤ ℓ then coeffQ n out (fun i ↦ if i ∈ S then 1 else 0) else 0

/-- The table of the repair. -/
def repTab (θ : ℚ) (T : Tab n) : Tab n := fun S ↦ (1 - θ) * T S + θ * if S = ∅ then 1 else 0

theorem card_oddSet_le (α : Fin n →₀ ℕ) : (oddSet α).card ≤ α.degree := by
  classical
  calc (oddSet α).card ≤ α.support.card := Finset.card_le_card Finsupp.support_mapRange
    _ = ∑ _i ∈ α.support, 1 := Finset.card_eq_sum_ones _
    _ ≤ ∑ i ∈ α.support, α i :=
        Finset.sum_le_sum fun _ hi ↦ Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
    _ = α.degree := rfl

theorem cubeReduce_monomial_one (α : Fin n →₀ ℕ) :
    cubeReduce (monomial α (1 : ℝ)) = monomial (parityExp α) 1 := by
  classical
  rw [cubeReduce, support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial,
    if_pos rfl]

theorem unifFnl_monomial (ℓ : ℕ) (α : Fin n →₀ ℕ) :
    unifFnl ℓ (monomial α 1) = if oddSet α = ∅ then 1 else 0 := by
  classical
  have hc : unifFnl ℓ (monomial α (1 : ℝ)) = unifFnl ℓ (cubeReduce (monomial α 1)) :=
    unifFnl_congr ℓ fun x hx ↦ (eval_cubeReduce hx _).symm
  rw [hc, cubeReduce_monomial_one, monomial_parityExp, C_1, one_mul, unifFnl_apply]
  simp only [eval_point_monomialEmb]
  rw [Cube.sum_chi, Fintype.card_fin]
  rw [show (parityExp α).support = oddSet α from rfl]
  split_ifs <;> simp

/-- **The repair as a table**: in degree `ℓ`, the repair of a pseudo-expectation with moments
`out` is the functional of `repTab θ (outTab n ℓ out)`. -/
theorem repair_eq_ofTab {ℓ : ℕ} {E : PseudoExpectation (Fin n) ℓ} {out : RawPoly}
    (hE : HasMoments E (out.toPoly n)) (θ : ℚ) {p : Poly n} (hp : p.totalDegree ≤ ℓ) :
    repair E θ p = ofTab (repTab θ (outTab n ℓ out)) p := by
  refine fnl_eq_of_monomial (fun α hα ↦ ?_) hp
  have hdeg : (parityExp α).degree ≤ ℓ := by
    rw [parityExp_eq_indExp]
    refine le_trans ?_ ((card_oddSet_le α).trans hα)
    classical
    rw [indExp, map_sum]
    simp
  rw [repair_apply, cubeReduce_monomial_one, hE.1 _ hdeg, coeff_toPoly, unifFnl_monomial,
    ofTab_monomial, one_mul, repTab, outTab, if_pos ((card_oddSet_le α).trans hα)]
  have e : (parityExp α : Fin n → ℕ) = fun i ↦ if i ∈ oddSet α then 1 else 0 := by
    funext i
    rw [parityExp_apply]
    by_cases h : α i % 2 = 1
    · rw [if_pos (mem_oddSet.2 h), h]
    · rw [if_neg (fun h' ↦ h (mem_oddSet.1 h'))]; omega
  rw [show coeffQ n out (parityExp α) = coeffQ n out (fun i ↦ if i ∈ oddSet α then 1 else 0)
    from congrArg _ e]
  push_cast
  split_ifs <;> simp

end MaxCut
