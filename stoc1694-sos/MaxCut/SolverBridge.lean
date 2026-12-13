module

public import MaxCut.RawEnc
public import MaxCut.Repair
public import SumOfSquares.PseudoBounds

/-!
# The MaxCut programs as problems of sos-lean's solver

`cubeProblem n ℓ q₀ qs` is the problem with the hypercube equalities `xᵢ² = 1`, the ball
`n - ∑ᵢ xᵢ² ≥ 0` (which the solver requires, and which every point of `{±1}ⁿ` satisfies with
equality), and the objective `Ẽ[q₀] + ∑ⱼ Ẽ[qⱼ]²`.

* `cubeProblem_valid`: the problem meets the solver's conditions, for even `ℓ ≥ 2`, `n ≥ 1`, and
  objective terms of degree at most `ℓ`.
* `toPE_satisfies`: every functional valid in degree `ℓ` is a degree-`ℓ` pseudo-expectation that
  satisfies the problem's system exactly, hence a competitor of the solver.
* `approxSatisfies_cube`: the solver's output satisfies `xᵢ² = 1` up to its accuracy, the input of
  the repair.
* `abs_repair_sub_le`: the repair changes the value of a polynomial `f` of degree at most `ℓ` by at
  most `η' deg f ‖f‖₁ + θ (‖f‖₁ + |Ẽ f|)`.
-/

@[expose] public section

open MvPolynomial SoS SoS.Solver

namespace MaxCut

variable {n : ℕ}

/-- The problem `(n, ℓ, ([n - ∑ xᵢ²], [xᵢ² - 1]ᵢ), (q₀, qs))`. -/
def cubeProblem (n ℓ : ℕ) (q₀ : RawPoly) (qs : List RawPoly) : Problem :=
  (n, ℓ, ([rawBall n], (List.finRange n).map rawCube), (q₀, qs))

theorem ineqList_cubeProblem (ℓ : ℕ) (q₀ : RawPoly) (qs : List RawPoly) :
    (cubeProblem n ℓ q₀ qs).ineqList = [C (n : ℝ) - ∑ i : Fin n, X i ^ 2] := by
  show List.map (RawPoly.toPoly n) [rawBall n] = _
  rw [List.map_singleton, toPoly_rawBall]
  rfl

theorem eqList_cubeProblem (ℓ : ℕ) (q₀ : RawPoly) (qs : List RawPoly) :
    (cubeProblem n ℓ q₀ qs).eqList = (List.finRange n).map fun i ↦ (X i ^ 2 - 1 : Poly n) := by
  show List.map (RawPoly.toPoly n) (List.map rawCube (List.finRange n)) = _
  rw [List.map_map]
  exact List.map_congr_left fun i _ ↦ toPoly_rawCube i

theorem zero_ne_single_two (i : Fin n) : (0 : Fin n →₀ ℕ) ≠ Finsupp.single i 2 := fun h ↦ by
  have := congrArg (· i) h
  simp at this

/-- The coefficient of `xᵢ²` in `xᵢ² - 1` is `1`, so its degree is `2`. -/
theorem totalDegree_X_sq_sub_one (i : Fin n) : (X i ^ 2 - 1 : Poly n).totalDegree = 2 := by
  refine le_antisymm ?_ ?_
  · refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
    exact (totalDegree_pow _ _).trans (by simp [totalDegree_X])
  · have hmem : Finsupp.single i 2 ∈ (X i ^ 2 - 1 : Poly n).support := by
      rw [mem_support_iff, MvPolynomial.coeff_sub, coeff_X_pow, coeff_one, if_pos rfl,
        if_neg (zero_ne_single_two i)]
      norm_num
    have := le_totalDegree hmem
    simpa using this

theorem two_le_totalDegree_ball (hn : 0 < n) :
    2 ≤ (C (n : ℝ) - ∑ i : Fin n, X i ^ 2 : Poly n).totalDegree := by
  classical
  set i0 : Fin n := ⟨0, hn⟩
  have hmem : Finsupp.single i0 2 ∈ (C (n : ℝ) - ∑ i : Fin n, X i ^ 2 : Poly n).support := by
    rw [mem_support_iff, MvPolynomial.coeff_sub, coeff_C, coeff_sum]
    simp only [coeff_X_pow]
    rw [Finset.sum_eq_single i0]
    · simp [zero_ne_single_two i0]
    · intro j _ hj
      rw [if_neg]
      intro h
      exact hj (Finsupp.single_left_injective (by norm_num) h)
    · simp
  have := le_totalDegree hmem
  simpa using this

/-- The problem meets the solver's conditions. -/
theorem cubeProblem_valid {ℓ : ℕ} (hℓ : Even ℓ) (hℓ2 : 2 ≤ ℓ) (hn : 0 < n) {q₀ : RawPoly}
    {qs : List RawPoly} (hq : ∀ q ∈ q₀ :: qs, (q.toPoly n).totalDegree ≤ ℓ) :
    (cubeProblem n ℓ q₀ qs).Valid where
  even_degree := hℓ
  two_le_degree := hℓ2
  totalDegree_objective_le := hq
  ball := ⟨n, by rw [ineqList_cubeProblem]; exact List.mem_singleton_self _⟩
  nodup := by rw [ineqList_cubeProblem]; exact List.nodup_singleton _
  const_nonneg := by
    intro f hf _
    rw [ineqList_cubeProblem, List.mem_singleton] at hf
    subst hf
    change 0 ≤ (C (n : ℝ) - ∑ i : Fin n, X i ^ 2 : Poly n).coeff 0
    simp [coeff_sum, coeff_X_pow, coeff_C, zero_ne_single_two]
  numVars_pos := hn

/-- A valid functional, as a pseudo-expectation. -/
def toPE {L : Fnl n} {ℓ : ℕ} (h : Valid L ℓ) : PseudoExpectation (Fin n) ℓ := ⟨L, h.1, h.2.1⟩

@[simp] theorem toPE_apply {L : Fnl n} {ℓ : ℕ} (h : Valid L ℓ) (f : Poly n) : toPE h f = L f := rfl

/-- A valid functional satisfies the problem's system exactly. -/
theorem toPE_satisfies (hn : 0 < n) {L : Fnl n} {ℓ : ℕ} (h : Valid L ℓ) (q₀ : RawPoly)
    (qs : List RawPoly) : (toPE h).Satisfies (cubeProblem n ℓ q₀ qs).system := by
  classical
  refine ⟨fun S hS s hs hd ↦ ?_, fun g hg r hr ↦ ?_⟩
  · have hS' : S ⊆ {C (n : ℝ) - ∑ i : Fin n, X i ^ 2} := by
      intro p hp
      have := hS hp
      simp only [Problem.system, ineqList_cubeProblem] at this
      rw [Finset.mem_singleton]
      exact List.mem_singleton.1 this
    rcases Finset.subset_singleton_iff.1 hS' with rfl | rfl
    · simp only [Finset.prod_empty, mul_one, Finset.sum_empty, add_zero] at hd ⊢
      exact h.2.1.nonneg_of_isSumSq hs hd
    · simp only [Finset.prod_singleton, Finset.sum_singleton] at hd ⊢
      have h2 := two_le_totalDegree_ball hn
      have hs2 : s.totalDegree + 2 ≤ ℓ := by omega
      -- `s (n - ∑ xᵢ²) = -∑ᵢ s (xᵢ² - 1)`
      have e : s * (C (n : ℝ) - ∑ i : Fin n, X i ^ 2) = -∑ i : Fin n, s * (X i ^ 2 - 1) := by
        have hC : (C (n : ℝ) : Poly n) = ∑ _i : Fin n, (1 : Poly n) := by simp
        rw [hC, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [toPE_apply, e, map_neg, map_sum, Finset.sum_eq_zero fun i _ ↦ h.2.2 i s hs2, neg_zero]
  · simp only [Problem.system, eqList_cubeProblem] at hg
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hg
    rw [totalDegree_X_sq_sub_one] at hr
    exact h.2.2 i r hr

/-- The hypercube equalities are among the problem's constraints. -/
theorem cubeSystem_subset (ℓ : ℕ) (q₀ : RawPoly) (qs : List RawPoly) :
    cubeSystem (Fin n) ⊆ (cubeProblem n ℓ q₀ qs).system := by
  refine ⟨by simp [cubeSystem, System.eqs], ?_⟩
  rintro _ ⟨i, rfl⟩
  show _ ∈ (cubeProblem n ℓ q₀ qs).eqList
  rw [eqList_cubeProblem]
  exact List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩

theorem approxSatisfies_cube {ℓ : ℕ} {q₀ : RawPoly} {qs : List RawPoly}
    {E : PseudoExpectation (Fin n) ℓ} {η : ℝ}
    (hE : E.ApproxSatisfies (cubeProblem n ℓ q₀ qs).system η) :
    E.ApproxSatisfies (cubeSystem (Fin n)) η :=
  hE.of_subset (cubeSystem_subset ℓ q₀ qs)

/-! ### The repair moves values by little -/

open SoS.Duality.CubePM in
theorem abs_unifFnl_le (ℓ : ℕ) (f : Poly n) : |unifFnl ℓ f| ≤ coeffNorm1 f := by
  have hy : ∀ (a : Fin n → Bool) (i : Fin n), |point a i| ≤ 1 := fun a i ↦ by
    have := point_sq a i
    nlinarith [abs_nonneg (point a i), sq_abs (point a i)]
  rw [abs_le]
  constructor
  · have := PseudoExpectation.uniform_le_coeffNorm1 (ℓ := ℓ) hy (-f)
    rw [map_neg] at this
    have hn : coeffNorm1 (-f) = coeffNorm1 f := by simp [coeffNorm1]
    simp only [unifFnl, PseudoExpectation.coe_toLinearMap]
    linarith
  · exact PseudoExpectation.uniform_le_coeffNorm1 hy f

theorem abs_repair_sub_le {ℓ : ℕ} (E : PseudoExpectation (Fin n) ℓ) {η' θ : ℝ} (hη : 0 ≤ η')
    (hE : E.ApproxSatisfies (cubeSystem (Fin n)) η') (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {f : Poly n}
    (hf : f.totalDegree ≤ ℓ) :
    |repair E θ f - E f| ≤
      η' * (f.totalDegree * coeffNorm1 f) + θ * (coeffNorm1 f + |E f|) := by
  have hder := (DerivesEq.sub_cubeReduce f).abs_apply_le hη hE hf
  rw [map_sub] at hder
  have hU := abs_unifFnl_le ℓ f
  rw [repair_apply]
  have e : (1 - θ) * E (cubeReduce f) + θ * unifFnl ℓ f - E f =
      -(1 - θ) * (E f - E (cubeReduce f)) + θ * (unifFnl ℓ f - E f) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ 1 - θ), abs_of_nonneg hθ0]
  have h1 : (1 - θ) * |E f - E (cubeReduce f)| ≤ η' * (f.totalDegree * coeffNorm1 f) :=
    (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hder
  have h2 : |unifFnl ℓ f - E f| ≤ coeffNorm1 f + |E f| :=
    (abs_sub _ _).trans (add_le_add hU le_rfl)
  nlinarith [mul_le_mul_of_nonneg_left h2 hθ0]

end MaxCut
