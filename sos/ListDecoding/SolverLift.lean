module

public import MaxCut.SolverBridge
public import MaxCut.Tab
public import SumOfSquaresSolver.Main
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Affine matrix constraints in the degree-two solver

Factor each matrix constraint as a Gram matrix. Minimize the sum of squared expected
entry residuals using the verified solver in fixed degree. The expected Gram matrix
of its output is PSD by nonnegativity of squares of linear forms.
-/

@[expose] public section

open Finset Matrix MvPolynomial SoS SoS.Solver

namespace ListDecoding.SolverLift

/-- Ball constraint enclosing the moment coordinates and the factor variables. -/
def rawBallBound (n : ℕ) (B : ℚ) : RawPoly :=
  MaxCut.rawTerm (fun _ : Fin n => 0) B ::
    (List.finRange n).map fun i => MaxCut.rawTerm (MaxCut.expSq i) (-1)

theorem toPoly_rawBallBound (n : ℕ) (B : ℚ) :
    (rawBallBound n B).toPoly n = C (B : ℝ) - ∑ i : Fin n, X i ^ 2 := by
  unfold rawBallBound
  rw [MaxCut.toPoly_cons, MaxCut.toPoly_rawTerm]
  have hs : RawPoly.toPoly n ((List.finRange n).map fun i => MaxCut.rawTerm
      (MaxCut.expSq i) (-1)) = ∑ i : Fin n, -(X i ^ 2 : MvPolynomial (Fin n) ℝ) := by
    rw [MaxCut.toPoly_map, Fin.sum_univ_def]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp [MaxCut.toPoly_rawTerm, MaxCut.prod_pow_expSq]
  rw [hs, Finset.sum_neg_distrib]
  simp [sub_eq_add_neg]

/-- A degree-two problem that minimizes the sum of squared expected residuals. -/
def problem (n : ℕ) (B : ℚ) (residuals : List RawPoly) : Problem :=
  (n, 2, ([rawBallBound n B], []), ([], residuals))

theorem problem_valid {n : ℕ} (hn : 0 < n) {B : ℚ} (hB : 0 ≤ B) (residuals : List RawPoly)
    (hdeg : ∀ q ∈ residuals, (q.toPoly n).totalDegree ≤ 2) :
    (problem n B residuals).Valid where
  even_degree := ⟨1, rfl⟩
  two_le_degree := Nat.le_refl 2
  totalDegree_objective_le := by
    intro q hq
    change q ∈ [] :: residuals at hq
    rcases List.mem_cons.mp hq with rfl | hq
    · simp [MaxCut.toPoly_nil]
    · exact hdeg q hq
  ball := by
    refine ⟨(B : ℝ), ?_⟩
    change _ ∈ [(rawBallBound n B).toPoly n]
    rw [toPoly_rawBallBound]
    exact List.mem_singleton_self _
  nodup := List.nodup_singleton _
  const_nonneg := by
    intro f hf _
    change f ∈ [(rawBallBound n B).toPoly n] at hf
    obtain rfl := List.mem_singleton.mp hf
    rw [toPoly_rawBallBound]
    change 0 ≤ (C (B : ℝ) - ∑ i : Fin n, X i ^ 2 : MvPolynomial (Fin n) ℝ).coeff 0
    have hBR : 0 ≤ (B : ℝ) := by exact_mod_cast hB
    simpa [AddMonoidAlgebra.coeff_sub, coeff_sum, coeff_X_pow, MaxCut.zero_ne_single_two] using hBR
  numVars_pos := hn

/-- An exact point within the explicit ball is a zero-objective competitor. -/
theorem point_competitor {n : ℕ} {B : ℚ} {residuals : List RawPoly} {x : Fin n → ℝ}
    (hx : ∑ i, x i ^ 2 ≤ (B : ℝ)) (hzero : ∀ q ∈ residuals, eval x (q.toPoly n) = 0)
    {η : ℝ} (hη : 0 ≤ η) :
    (PseudoExpectation.ofPoint 2 x).ApproxSatisfies (problem n B residuals).system η ∧
      (problem n B residuals).objective (PseudoExpectation.ofPoint 2 x) = 0 := by
  constructor
  · apply (PseudoExpectation.Satisfies.approxSatisfies ?_).weaken hη
    apply PseudoExpectation.satisfies_ofPoint
    · intro f hf
      change f ∈ [(rawBallBound n B).toPoly n] at hf
      obtain rfl := List.mem_singleton.mp hf
      rw [toPoly_rawBallBound]
      simpa [map_sum] using sub_nonneg.mpr hx
    · change ∀ h ∈ ([] : List (MvPolynomial (Fin n) ℝ)), eval x h = 0
      simp
  · change PseudoExpectation.ofPoint 2 x (RawPoly.toPoly n []) +
      (residuals.map fun r => PseudoExpectation.ofPoint 2 x (r.toPoly n) ^ 2).sum = 0
    rw [MaxCut.toPoly_nil, map_zero, zero_add]
    refine List.sum_eq_zero ?_
    intro a ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    simp [hzero q hq]

/-- Each expected residual is bounded by the square root of the objective. -/
theorem abs_residual_le {n : ℕ} {B : ℚ} {residuals : List RawPoly}
    {E : PseudoExpectation (Fin n) 2} {δ : ℝ} (hδ : 0 ≤ δ)
    (hobj : (problem n B residuals).objective E ≤ δ ^ 2) {q : RawPoly}
    (hq : q ∈ residuals) : |E (q.toPoly n)| ≤ δ := by
  change E (RawPoly.toPoly n []) +
    (residuals.map fun r => E (r.toPoly n) ^ 2).sum ≤ δ ^ 2 at hobj
  rw [MaxCut.toPoly_nil, map_zero, zero_add] at hobj
  have hsq : (E (q.toPoly n)) ^ 2 ≤
      (residuals.map fun r => E (r.toPoly n) ^ 2).sum := by
    apply List.single_le_sum
    · intro _ hr
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hr
      exact sq_nonneg _
    · exact List.mem_map_of_mem hq
  rw [abs_le]
  constructor <;> nlinarith [hsq.trans hobj]


/-- Applying a degree-two pseudo-expectation entry by entry to a Gram matrix preserves PSD. -/
theorem gram_posSemidef {σ I J : Type*} [Fintype I] [Fintype J]
    (E : PseudoExpectation σ 2) (a : I → J → σ) :
    (show Matrix I I ℝ from fun i j => ∑ k, E (X (a i k) * X (a j k))).PosSemidef := by
  classical
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    change ∑ k, E (X (a j k) * X (a i k)) = ∑ k, E (X (a i k) * X (a j k))
    exact Finset.sum_congr rfl fun k _ => congrArg E (mul_comm _ _)
  · intro x
    let L : J → MvPolynomial σ ℝ := fun k => ∑ i, C (x i) * X (a i k)
    have hL (k : J) : (L k).totalDegree ≤ 1 := by
      unfold L
      apply totalDegree_finsetSum_le
      intro i _
      calc
        (C (x i) * X (a i k)).totalDegree ≤ (C (x i)).totalDegree + (X (a i k)).totalDegree :=
          totalDegree_mul _ _
        _ = 1 := by simp
    have hnon : 0 ≤ ∑ k, E (L k * L k) :=
      Finset.sum_nonneg fun k _ => E.map_mul_self_nonneg (by have := hL k; omega : 2 * (L k).totalDegree ≤ 2)
    convert hnon using 1
    simp only [star_trivial, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold L
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
    let term (i j : I) (k : J) := x i * (E (X (a i k) * X (a j k)) * x j)
    calc
      (∑ j, ∑ i, ∑ k, term i j k) = ∑ j, ∑ k, ∑ i, term i j k :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k, ∑ j, ∑ i, term i j k := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        rw [show (C (x i) * X (a i k)) * (C (x j) * X (a j k)) =
          C (x i) * (C (x j) * (X (a i k) * X (a j k))) by ring]
        rw [E.map_C_mul, E.map_C_mul]
        simp [term, mul_left_comm, mul_comm]


/-- A correct solver result must expose a rational moment vector with small residuals
whenever the lifted equations have an exact solution in the ball. -/
theorem returned_moments {n : ℕ} {B : ℚ} {residuals : List RawPoly}
    {x : Fin n → ℝ} (hx : ∑ i, x i ^ 2 ≤ (B : ℝ))
    (hzero : ∀ q ∈ residuals, eval x (q.toPoly n) = 0)
    {η γ : ℚ} (hη : 0 ≤ η) {δ : ℝ} (hδ : 0 ≤ δ) (hγ : (γ : ℝ) ≤ δ ^ 2)
    {out : Output} (hout : Correct (problem n B residuals) η γ out) :
    ∃ M : RawPoly, out = some M ∧ ∃ E : PseudoExpectation (Fin n) 2,
      HasMoments E (M.toPoly n) ∧ ∀ q ∈ residuals, |E (q.toPoly n)| ≤ δ := by
  have hη' : 0 ≤ (η : ℝ) := by exact_mod_cast hη
  obtain ⟨hvs, hv0⟩ := point_competitor (residuals := residuals) hx hzero hη'
  cases out with
  | none => exact (hout (PseudoExpectation.ofPoint 2 x) hvs).elim
  | some M =>
    obtain ⟨E, hM, _, hopt⟩ := hout
    have hobj := hopt (PseudoExpectation.ofPoint 2 x) hvs
    change (problem n B residuals).objective E ≤
      (problem n B residuals).objective (PseudoExpectation.ofPoint 2 x) + (γ : ℝ) at hobj
    rw [hv0, zero_add] at hobj
    exact ⟨M, rfl, E, hM, fun _ hq => abs_residual_le hδ (hobj.trans hγ) hq⟩


/-- Residual of one affine matrix entry and its proposed Gram factor. Each pair of indices
selects one product from the corresponding rows of the factor. -/
def rawGramResidual {n : ℕ} (constant : ℚ) (linear : Fin n → ℚ)
    (pairs : List (Fin n × Fin n)) : RawPoly :=
  MaxCut.rawTerm (fun _ : Fin n => 0) constant ::
    ((List.finRange n).map (fun i => MaxCut.rawTerm (fun j => if j = i then 1 else 0)
      (linear i)) ++ pairs.map (fun (i, j) => MaxCut.rawTerm (MaxCut.expPair i j) (-1)))

theorem toPoly_rawGramResidual {n : ℕ} (constant : ℚ) (linear : Fin n → ℚ)
    (pairs : List (Fin n × Fin n)) :
    (rawGramResidual constant linear pairs).toPoly n =
      C (constant : ℝ) + ∑ i, C ((linear i : ℚ) : ℝ) * X i -
        (pairs.map fun (i, j) => (X i * X j : MvPolynomial (Fin n) ℝ)).sum := by
  unfold rawGramResidual
  rw [MaxCut.toPoly_cons, MaxCut.toPoly_rawTerm, MaxCut.toPoly_append']
  have hlin : RawPoly.toPoly n ((List.finRange n).map (fun i =>
      MaxCut.rawTerm (fun j => if j = i then 1 else 0) (linear i))) =
      ∑ i, C ((linear i : ℚ) : ℝ) * X i := by
    rw [MaxCut.toPoly_map, Fin.sum_univ_def]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    rw [MaxCut.toPoly_rawTerm]
    simp [pow_ite]
  have hquad : RawPoly.toPoly n (pairs.map (fun (i, j) =>
      MaxCut.rawTerm (MaxCut.expPair i j) (-1))) =
      - (pairs.map fun (i, j) => (X i * X j : MvPolynomial (Fin n) ℝ)).sum := by
    induction pairs with
    | nil => simp [MaxCut.toPoly_nil]
    | cons a pairs ih =>
      obtain ⟨i, j⟩ := a
      rw [List.map_cons, MaxCut.toPoly_cons, MaxCut.toPoly_rawTerm,
        MaxCut.prod_pow_expPair, ih, List.map_cons, List.sum_cons]
      simp [add_comm]
  rw [hlin, hquad]
  simp [sub_eq_add_neg, add_assoc]

theorem expected_gram_residual {n j : ℕ} (E : PseudoExpectation (Fin n) 2)
    (constant : ℚ) (linear : Fin n → ℚ) (left right : Fin j → Fin n) :
    E ((rawGramResidual constant linear ((List.finRange j).map
      fun k => (left k, right k))).toPoly n) =
      (constant : ℝ) + ∑ i, (linear i : ℝ) * E (X i) -
        ∑ k, E (X (left k) * X (right k)) := by
  rw [toPoly_rawGramResidual, map_sub, map_add, E.map_C, map_sum]
  simp [List.map_map, Function.comp_def, ← Fin.sum_univ_def]

/-- An entrywise residual bound at most δ yields a quadratic-form residual at most
δ times the dimension times the squared length of the test vector. -/
theorem matrix_residual_form {I : Type*} [Fintype I] {A G : Matrix I I ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hA : ∀ i j, |A i j - G i j| ≤ δ) (hG : G.PosSemidef) (x : I → ℝ) :
    -(δ * Fintype.card I * ∑ i, x i ^ 2) ≤ x ⬝ᵥ (A *ᵥ x) := by
  have hsub : - (δ * (∑ i, |x i|) ^ 2) ≤ x ⬝ᵥ ((A - G) *ᵥ x) := by
    have hterm (i j : I) : -(δ * |x i| * |x j|) ≤ x i * ((A - G) i j * x j) := by
      have habs : |x i * ((A - G) i j * x j)| ≤ δ * |x i| * |x j| := by
        rw [abs_mul, abs_mul]
        have hh := hA i j
        change |(A - G) i j| ≤ δ at hh
        calc
          |x i| * (|(A - G) i j| * |x j|) ≤ |x i| * (δ * |x j|) := by gcongr
          _ = _ := by ring
      exact (abs_le.mp habs).1
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_le_sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) => hterm i j
    have hf : (∑ i, ∑ j, -(δ * |x i| * |x j|)) = -(δ * (∑ i, |x i|) ^ 2) := by
      simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul, pow_two]
      ring
    rw [hf] at hsum
    simpa [dotProduct, mulVec, Finset.mul_sum] using hsum
  have hc : (∑ i, |x i|) ^ 2 ≤ (Fintype.card I : ℝ) * ∑ i, x i ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ (fun _ : I => 1)
      (fun i : I => |x i|)
  have hp : 0 ≤ x ⬝ᵥ (G *ᵥ x) := by simpa using hG.dotProduct_mulVec_nonneg x
  have hdiff : x ⬝ᵥ ((A - G) *ᵥ x) = x ⬝ᵥ (A *ᵥ x) - x ⬝ᵥ (G *ᵥ x) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
  rw [hdiff] at hsub
  have hh := mul_le_mul_of_nonneg_left hc hδ
  rw [mul_assoc]
  linarith


/-- Evaluate a raw polynomial at the rational moments returned by the verified solver. -/
def evalRawMoments (n : ℕ) (out poly : RawPoly) : ℚ :=
  (poly.map (fun c => c.2 * MaxCut.coeffQ n out (fun i => c.1.getD i 0))).sum

theorem evalRawMoments_correct {n ℓ : ℕ} {E : PseudoExpectation (Fin n) ℓ}
    {out : RawPoly} (hM : HasMoments E (out.toPoly n)) (poly : RawPoly)
    (hdeg : ∀ c ∈ poly, (Finsupp.equivFunOnFinite.symm (fun i : Fin n => c.1.getD i 0)).degree ≤ ℓ) :
    (evalRawMoments n out poly : ℝ) = E (poly.toPoly n) := by
  induction poly with
  | nil => simp [evalRawMoments, MaxCut.toPoly_nil]
  | cons c poly ih =>
    have htail : ∀ s ∈ poly, (Finsupp.equivFunOnFinite.symm
      (fun i : Fin n => s.1.getD i 0)).degree ≤ ℓ :=
      fun s hs => hdeg s (List.mem_cons_of_mem _ hs)
    have hc := hdeg c List.mem_cons_self
    rw [MaxCut.toPoly_cons, map_add, MaxCut.toPoly_single, E.map_C_mul,
      MaxCut.prod_X_pow_eq_monomial, hM.1 _ hc, MaxCut.coeff_toPoly]
    simp only [evalRawMoments, List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_mul]
    rw [← ih htail]
    rfl

/-- Verify the entrywise residual tolerance against the actual rational solver output. -/
def checkResiduals (n : ℕ) (residuals : List RawPoly) (tol : ℚ) (out : RawPoly) : Bool :=
  residuals.all fun q => decide (|evalRawMoments n out q| ≤ tol)

theorem checkResiduals_spec {n ℓ : ℕ} {E : PseudoExpectation (Fin n) ℓ}
    {out : RawPoly} (hM : HasMoments E (out.toPoly n)) (residuals : List RawPoly) (tol : ℚ)
    (hdeg : ∀ q ∈ residuals, ∀ c ∈ q,
      (Finsupp.equivFunOnFinite.symm (fun i : Fin n => c.1.getD i 0)).degree ≤ ℓ) :
    checkResiduals n residuals tol out = true ↔
      ∀ q ∈ residuals, |E (q.toPoly n)| ≤ (tol : ℝ) := by
  simp only [checkResiduals, List.all_eq_true, decide_eq_true_eq]
  apply forall_congr'
  intro q
  apply imp_congr_right
  intro hq
  rw [← evalRawMoments_correct hM q (hdeg q hq)]
  exact_mod_cast (Iff.rfl : _ ↔ _)

/-- Check the solved affine feasibility problem using only rational solver output. -/
def testLifted (solve : Input → Output) (n : ℕ) (B : ℚ) (residuals : List RawPoly)
    (tol : ℚ) : Option RawPoly :=
  (solve (problem n B residuals, tol ^ 2, tol ^ 2)).filter
    (checkResiduals n residuals tol)


theorem testLifted_complete {solve : Input → Output} {n : ℕ} {B tol : ℚ} {residuals : List RawPoly}
    (htol : 0 ≤ tol)
    (hsolve : Correct (problem n B residuals) (tol ^ 2) (tol ^ 2)
      (solve (problem n B residuals, tol ^ 2, tol ^ 2)))
    (hdeg : ∀ q ∈ residuals, ∀ c ∈ q,
      (Finsupp.equivFunOnFinite.symm (fun i : Fin n => c.1.getD i 0)).degree ≤ 2)
    {x : Fin n → ℝ} (hx : ∑ i, x i ^ 2 ≤ (B : ℝ))
    (hzero : ∀ q ∈ residuals, eval x (q.toPoly n) = 0) :
    (testLifted solve n B residuals tol).isSome := by
  have ht : (0 : ℝ) ≤ tol := by exact_mod_cast htol
  obtain ⟨out, hout, E, hM, hopt⟩ := returned_moments hx hzero (sq_nonneg tol) ht
    (by push_cast; rfl) hsolve
  rw [testLifted, hout]
  have hcheck := (checkResiduals_spec hM residuals tol hdeg).2 hopt
  simp [Option.filter, hcheck]

theorem testLifted_sound {solve : Input → Output} {n : ℕ} {B tol : ℚ} {residuals : List RawPoly}
    (hsolve : Correct (problem n B residuals) (tol ^ 2) (tol ^ 2)
      (solve (problem n B residuals, tol ^ 2, tol ^ 2)))
    (hdeg : ∀ q ∈ residuals, ∀ c ∈ q,
      (Finsupp.equivFunOnFinite.symm (fun i : Fin n => c.1.getD i 0)).degree ≤ 2)
    {out : RawPoly} (hout : testLifted solve n B residuals tol = some out) :
    ∃ E : PseudoExpectation (Fin n) 2,
      HasMoments E (out.toPoly n) ∧ ∀ q ∈ residuals, |E (q.toPoly n)| ≤ (tol : ℝ) := by
  unfold testLifted at hout
  cases hcase : solve (problem n B residuals, tol ^ 2, tol ^ 2) with
  | none => simp [hcase] at hout
  | some out' =>
    rw [hcase] at hout hsolve
    have hfilter := Option.filter_eq_some_iff.mp hout
    obtain rfl := Option.some.inj hfilter.1
    obtain ⟨E, hM, _, _⟩ := hsolve
    exact ⟨E, hM, (checkResiduals_spec hM _ _ hdeg).mp hfilter.2⟩

end ListDecoding.SolverLift
