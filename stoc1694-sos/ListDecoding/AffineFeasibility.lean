module

public import ListDecoding.CertificateProgram
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Feasibility of the affine Gram lift

A positive semidefinite affine block admits a real square factor. The explicit
outer radius of the degree-two solver contains the moment vector and all such
factors. The reverse direction reads the rational moments and bounds every
block quadratic form by the tested residual tolerance.
-/

@[expose] public section

open Finset Matrix MvPolynomial SoS SoS.Solver

namespace ListDecoding

def evalAffineBlock {n d : ℕ} (A : AffineBlock n d) (y : Fin n → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j => (A.constant i j : ℝ) + ∑ r, (A.linear r i j : ℝ) * y r

theorem evalAffineBlock_pad {n D : ℕ} (A : SizedBlock n) (y : Fin n → ℝ) (i j : Fin D) :
    evalAffineBlock (padAffineBlock D A) y i j =
      if hi : i.val < A.1 then
        if hj : j.val < A.1 then evalAffineBlock A.2 y ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else 0 := by
  unfold evalAffineBlock padAffineBlock
  by_cases hi : i.val < A.1 <;> by_cases hj : j.val < A.1 <;> simp [hi, hj]

theorem exists_psd_factor {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) :
    ∃ F : Matrix (Fin d) (Fin d) ℝ, F * Fᵀ = A := by
  let U := MaxCut.eigU hA.isHermitian
  let D := diagonal fun i => Real.sqrt (hA.isHermitian.eigenvalues i)
  refine ⟨U * D, ?_⟩
  have hD : Dᵀ = D := Matrix.diagonal_transpose _
  have hDD : D * D = diagonal hA.isHermitian.eigenvalues := by
    change diagonal _ * diagonal _ = diagonal _
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← pow_two, Real.sq_sqrt (hA.eigenvalues_nonneg i)]
  rw [Matrix.transpose_mul, hD, ← Matrix.mul_assoc, Matrix.mul_assoc U D D, hDD]
  exact MaxCut.specFun_id hA.isHermitian

/-- The squared entries of a square factor sum to the trace of its Gram block. -/
theorem factor_sq_length {d : ℕ} (F A : Matrix (Fin d) (Fin d) ℝ) (hF : F * Fᵀ = A) :
    (∑ i, ∑ j, F i j ^ 2) = Matrix.trace A := by
  rw [← hF, Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  simp [Matrix.mul_apply, pow_two]

private theorem rawTerm_degree {n : ℕ} (e : Fin n → ℕ) (c : ℚ) :
    (Finsupp.equivFunOnFinite.symm (fun i : Fin n => (MaxCut.rawTerm e c).1.getD i 0)).degree =
      ∑ i, e i := by
  rw [Finsupp.degree_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [MaxCut.rawTerm, List.getD_eq_getElem?_getD]

theorem rawGramResidual_degree {n : ℕ} (constant : ℚ) (linear : Fin n → ℚ)
    (pairs : List (Fin n × Fin n)) :
    ∀ c ∈ SolverLift.rawGramResidual constant linear pairs,
      (Finsupp.equivFunOnFinite.symm (fun i : Fin n => c.1.getD i 0)).degree ≤ 2 := by
  intro a ha
  simp only [SolverLift.rawGramResidual, List.mem_cons, List.mem_append] at ha
  rcases ha with rfl | ha | ha
  · rw [rawTerm_degree]
    simp
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    rw [rawTerm_degree]
    simp
  · obtain ⟨⟨i, j⟩, _, rfl⟩ := List.mem_map.mp ha
    rw [rawTerm_degree]
    simp [MaxCut.expPair, Finset.sum_add_distrib]

theorem liftResiduals_degree {n b d : ℕ} (A : Fin b → AffineBlock n d) :
    ∀ q ∈ liftResiduals A, ∀ c ∈ q,
      (Finsupp.equivFunOnFinite.symm (fun i : Fin (liftSize n b d) => c.1.getD i 0)).degree ≤ 2 := by
  intro q hq
  simp only [liftResiduals, List.mem_flatMap, List.mem_map] at hq
  obtain ⟨i, _, j, _, k, _, rfl⟩ := hq
  exact rawGramResidual_degree _ _ _

/-- Every exact PSD solution inside the lift ball is accepted by the verified solver. -/
theorem testAffine_complete {solve : SoS.Solver.Input → SoS.Solver.Output} {n b d : ℕ} (A : Fin b → AffineBlock n d)
    {B tol : ℚ} (htol : 0 ≤ tol)
    (hsolve : Correct (SolverLift.problem (liftSize n b d) B (liftResiduals A)) (tol ^ 2) (tol ^ 2)
      (solve (SolverLift.problem (liftSize n b d) B (liftResiduals A), tol ^ 2, tol ^ 2)))
    {y : Fin n → ℝ} (hPSD : ∀ i, (evalAffineBlock (A i) y).PosSemidef)
    (hB : (∑ i, y i ^ 2) + ∑ i, Matrix.trace (evalAffineBlock (A i) y) ≤ (B : ℝ)) :
    (testAffine solve A B tol).isSome := by
  choose F hF using fun i => exists_psd_factor (hPSD i)
  apply SolverLift.testLifted_complete htol hsolve (liftResiduals_degree A)
    (x := liftAssignment y F)
  · rw [liftAssignment_sq_length]
    simpa only [factor_sq_length _ _ (hF _)] using hB
  · intro q hq
    simp only [liftResiduals, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨i, _, j, _, k, _, rfl⟩ := hq
    apply liftEntry_eval_of_factor
    change evalAffineBlock (A i) y j k = _
    rw [← hF i, Matrix.mul_apply]
    rfl

private theorem toPoly_degree_of_terms {n degree : ℕ} (p : RawPoly)
    (h : ∀ t ∈ p, (Finsupp.equivFunOnFinite.symm (fun i : Fin n => t.1.getD i 0)).degree ≤ degree) :
    (p.toPoly n).totalDegree ≤ degree := by
  induction p with
  | nil => simp [MaxCut.toPoly_nil]
  | cons t p ih =>
    rw [MaxCut.toPoly_cons, MaxCut.toPoly_single, MaxCut.prod_X_pow_eq_monomial, C_mul_monomial]
    have hhead := h t List.mem_cons_self
    have htail := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    apply (totalDegree_add _ _).trans
    apply max_le
    · exact (totalDegree_monomial_le _ _).trans hhead
    · exact htail

/-- The allowed degree-two solver applies to each lifted feasibility test. -/
theorem affineSolver_correct {solve : SoS.Solver.Input → SoS.Solver.Output} {n b d : ℕ}
    (A : Fin b → AffineBlock n d) {B tol : ℚ}
    (hn : 0 < liftSize n b d) (hB : 0 ≤ B) (htol : 0 < tol)
    (hsolve : ∀ P : Problem, P.Valid → ∀ η γ : ℚ, 0 < η → 0 < γ → Correct P η γ (solve (P, η, γ))) :
    Correct (SolverLift.problem (liftSize n b d) B (liftResiduals A)) (tol ^ 2) (tol ^ 2)
      (solve (SolverLift.problem (liftSize n b d) B (liftResiduals A), tol ^ 2, tol ^ 2)) := by
  have hd := fun q hq => toPoly_degree_of_terms q (liftResiduals_degree A q hq)
  exact hsolve _ (SolverLift.problem_valid hn hB _ hd) _ _ (by positivity) (by positivity)

/-- Read the lifted first moments and bound the quadratic forms of every test block. -/
theorem testAffine_sound {solve : SoS.Solver.Input → SoS.Solver.Output} {n b d : ℕ}
    (A : Fin b → AffineBlock n d) {B tol : ℚ} (htol : 0 ≤ tol)
    (hsolve : Correct (SolverLift.problem (liftSize n b d) B (liftResiduals A)) (tol ^ 2) (tol ^ 2)
      (solve (SolverLift.problem (liftSize n b d) B (liftResiduals A), tol ^ 2, tol ^ 2)))
    {out : RawPoly} (hout : testAffine solve A B tol = some out) :
    ∃ E : PseudoExpectation (Fin (liftSize n b d)) 2,
      HasMoments E (out.toPoly (liftSize n b d)) ∧
      ∀ i x, -(tol * d * ∑ j, (x j) ^ 2) ≤ x ⬝ᵥ
        ((evalAffineBlock (A i) (fun r => E (X (liftMoment (blocks := b) (size := d) r)))) *ᵥ x) := by
  obtain ⟨E, hM, hres⟩ := SolverLift.testLifted_sound hsolve (liftResiduals_degree A) hout
  exact ⟨E, hM, fun i x => affine_form_of_residuals A E (by exact_mod_cast htol) hres i x⟩

theorem readAffineMoment {n : ℕ} {E : PseudoExpectation (Fin n) 2} {out : RawPoly}
    (hM : HasMoments E (out.toPoly n)) (i : Fin n) :
    (SolverLift.evalRawMoments n out (RawCertificate.indeterminate n i.val) : ℝ) = E (X i) := by
  let ex := fun j : Fin n => if j = i then 1 else 0
  have hl : (List.range n).map (fun j => if j = i.val then 1 else 0) = List.ofFn ex := by
    apply List.ext_getElem
    · simp
    · intro k hk hk'
      simp [ex, List.getElem_range, Fin.ext_iff]
  have hr : RawCertificate.indeterminate n i.val = [MaxCut.rawTerm ex 1] := by
    unfold RawCertificate.indeterminate MaxCut.rawTerm
    rw [hl]
  have hpoly : (RawCertificate.indeterminate n i.val).toPoly n = X i := by
    rw [hr, MaxCut.toPoly_rawTerm]
    simp [ex, pow_ite]
  rw [← hpoly]
  apply SolverLift.evalRawMoments_correct hM
  intro t ht
  rw [hr] at ht
  obtain rfl := List.mem_singleton.mp ht
  rw [rawTerm_degree]
  simp [ex]

private theorem affineBlockWidth_pos {n : ℕ} (B : List (SizedBlock n)) :
    0 < affineBlockWidth B := by
  have h (B : List (SizedBlock n)) (start : ℕ) :
      start ≤ B.foldl (fun m A => max m A.1) start := by
    induction B generalizing start with
    | nil => simp
    | cons A B ih =>
      rw [List.foldl_cons]
      exact le_trans (le_max_left _ _) (ih _)
  exact lt_of_lt_of_le (by decide : 0 < 1) (h B 1)

private theorem liftBallBound_pos {n : ℕ} (radius : ℚ) (B : List (SizedBlock n))
    (hR : 0 ≤ radius) : 0 < liftBallBound radius B := by
  have hsum : ∀ V : List (SizedBlock n),
      0 ≤ (V.map fun ⟨k, A⟩ => ((List.finRange k).map fun i =>
        |A.constant i i| + radius * ((List.finRange n).map fun r => |A.linear r i i|).sum).sum).sum := by
    intro V
    apply List.sum_nonneg
    intro x hx
    obtain ⟨⟨k, A⟩, _, rfl⟩ := List.mem_map.mp hx
    apply List.sum_nonneg
    intro a ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    refine add_nonneg (abs_nonneg _) (mul_nonneg hR ?_)
    apply List.sum_nonneg
    intro t ht
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp ht
    exact abs_nonneg _
  unfold liftBallBound
  exact add_pos_of_pos_of_nonneg (by positivity) (hsum B)

/-- The executable call returns a rational moment vector with an operator-norm
defect at most the requested tolerance in every padded PSD constraint. -/
theorem solveAffineBlocks_sound {n : ℕ} (solve : SoS.Solver.Input → SoS.Solver.Output)
    (hsolve : ∀ P : Problem, P.Valid → ∀ η γ : ℚ, 0 < η → 0 < γ →
      Correct P η γ (solve (P, η, γ)))
    (radius tolerance : ℚ) (B : List (SizedBlock n)) (hR : 0 ≤ radius) (hT : 0 < tolerance)
    (hB : 0 < B.length) {y : Fin n → ℚ} (hy : solveAffineBlocks solve radius tolerance B = some y) :
    ∀ (i : Fin B.length) (x : Fin (affineBlockWidth B) → ℝ),
      -(tolerance * ∑ j, (x j) ^ 2) ≤ x ⬝ᵥ ((evalAffineBlock
        (padAffineBlock (affineBlockWidth B) B[i.val]) (fun j => (y j : ℝ))) *ᵥ x) := by
  let width := affineBlockWidth B
  let padded : Fin B.length → AffineBlock n width := fun i => padAffineBlock width B[i.val]
  let ball := liftBallBound radius B
  let tol := tolerance / width
  let m := liftSize n B.length width
  have hw : 0 < width := affineBlockWidth_pos B
  have hw' : (0 : ℚ) < width := by exact_mod_cast hw
  have ht : 0 < tol := div_pos hT hw'
  have hm : 0 < m := by unfold m liftSize; positivity
  have hball : 0 ≤ ball := (liftBallBound_pos radius B hR).le
  have hcorrect := affineSolver_correct padded hm hball ht hsolve
  change (testAffine solve padded ball tol).bind (fun out => some fun i =>
    SolverLift.evalRawMoments m out (RawCertificate.indeterminate m
      (liftMoment (blocks := B.length) (size := width) i).val)) = some y at hy
  rcases Option.bind_eq_some_iff.mp hy with ⟨out, hout, hy⟩
  obtain ⟨E, hE, hform⟩ := testAffine_sound padded ht.le hcorrect hout
  have hread (j : Fin n) : (y j : ℝ) = E (MvPolynomial.X
      (liftMoment (blocks := B.length) (size := width) j)) := by
    have hj := congrFun (Option.some.inj hy) j
    rw [← hj]
    exact readAffineMoment hE _
  intro i x
  simp_rw [hread]
  have hx := hform i x
  have he : (tol : ℝ) * width = tolerance := by
    dsimp [tol]
    push_cast
    field_simp
  rwa [he] at hx

private theorem affineBlockWidth_ge {n : ℕ} {B : List (SizedBlock n)} {A : SizedBlock n}
    (h : A ∈ B) : A.1 ≤ affineBlockWidth B := by
  unfold affineBlockWidth
  generalize (1 : ℕ) = start
  have hl (V : List (SizedBlock n)) (k : ℕ) :
      k ≤ V.foldl (fun m A => max m A.1) k := by
    induction V generalizing k with
    | nil => rfl
    | cons v vs ih =>
      rw [List.foldl_cons]
      exact le_trans (le_max_left _ _) (ih _)
  induction B generalizing start with
  | nil => simp at h
  | cons a rest ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_trans (le_max_right _ _) (hl rest _)
    · exact ih h _

private noncomputable def shiftedSymmetric {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (A + Aᵀ) + δ • 1

private theorem shiftedSymmetric_form {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ)
    (x : Fin d → ℝ) :
    x ⬝ᵥ (shiftedSymmetric A δ *ᵥ x) = x ⬝ᵥ (A *ᵥ x) + δ * ∑ j, (x j) ^ 2 := by
  unfold shiftedSymmetric
  rw [add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, one_mulVec,
    dotProduct_smul, dotProduct_smul, add_mulVec, dotProduct_add,
    Matrix.dotProduct_transpose_mulVec]
  have h : x ⬝ᵥ x = ∑ i, (x i) ^ 2 := by simp [dotProduct, pow_two]
  rw [h]
  simp only [smul_eq_mul]
  ring

private theorem shiftedSymmetric_psd {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (δ : ℝ)
    (h : ∀ x : Fin d → ℝ, -(δ * ∑ j, (x j) ^ 2) ≤ x ⬝ᵥ (A *ᵥ x)) :
    (shiftedSymmetric A δ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [Matrix.transpose_apply, shiftedSymmetric, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm] <;> ring
  · intro x
    rw [star_trivial, shiftedSymmetric_form]
    linarith [h x]

private theorem quadraticForm_pad_lower {n d : ℕ} (A : SizedBlock n) (hd : A.1 ≤ d)
    (y : Fin n → ℝ) (δ : ℝ)
    (h : ∀ x : Fin d → ℝ, -(δ * ∑ j, (x j) ^ 2) ≤ x ⬝ᵥ ((evalAffineBlock (padAffineBlock d A) y) *ᵥ x))
    (x : Fin A.1 → ℝ) :
    -(δ * ∑ j, (x j) ^ 2) ≤ x ⬝ᵥ ((evalAffineBlock A.2 y) *ᵥ x) := by
  let a := evalAffineBlock (padAffineBlock d A) y
  let e : Fin A.1 → Fin d := Fin.castLE hd
  have hsub := (shiftedSymmetric_psd a δ h).submatrix e
  have he : (shiftedSymmetric a δ).submatrix e e = shiftedSymmetric (evalAffineBlock A.2 y) δ := by
    ext i j
    simp only [shiftedSymmetric, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.transpose_apply, Matrix.one_apply, a]
    rw [evalAffineBlock_pad, evalAffineBlock_pad]
    have hi : (e i).val < A.1 := i.isLt
    have hj : (e j).val < A.1 := j.isLt
    simp only [dite_eq_left hi, dite_eq_left hj]
    have heq : e i = e j ↔ i = j := ⟨fun h => Fin.ext (congrArg (fun x : Fin d => x.val) h), congrArg e⟩
    simp [heq, e]
  rw [he, Matrix.posSemidef_iff_dotProduct_mulVec] at hsub
  have hh := hsub.2 x
  rw [star_trivial, shiftedSymmetric_form] at hh
  linarith

/-- Every row of the original, possibly smaller affine blocks satisfies the same
quadratic-form tolerance after removing the all-zero padding. -/
theorem solveAffineBlocks_mem_sound {n : ℕ} (solve : SoS.Solver.Input → SoS.Solver.Output)
    (hsolve : ∀ P : Problem, P.Valid → ∀ η γ : ℚ, 0 < η → 0 < γ →
      Correct P η γ (solve (P, η, γ)))
    (radius tolerance : ℚ) (B : List (SizedBlock n)) (hR : 0 ≤ radius) (hT : 0 < tolerance)
    {y : Fin n → ℚ} (hy : solveAffineBlocks solve radius tolerance B = some y)
    {A : SizedBlock n} (hA : A ∈ B) (x : Fin A.1 → ℝ) :
    -(tolerance * ∑ j, (x j) ^ 2) ≤ x ⬝ᵥ ((evalAffineBlock A.2 (fun j => (y j : ℝ))) *ᵥ x) := by
  have hd := affineBlockWidth_ge hA
  have hB : 0 < B.length := List.length_pos_of_mem hA
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hA
  apply quadraticForm_pad_lower _ hd _ _
  exact solveAffineBlocks_sound solve hsolve radius tolerance B hR hT hB hy ⟨i, hi⟩

private theorem paddedAffine_psd {n d : ℕ} (A : SizedBlock n) (y : Fin n → ℝ)
    (hA : (evalAffineBlock A.2 y).PosSemidef) :
    (evalAffineBlock (padAffineBlock d A) y).PosSemidef := by
  obtain ⟨F, hF⟩ := exists_psd_factor hA
  let E : Matrix (Fin d) (Fin A.1) ℝ := fun i j =>
    if hi : i.val < A.1 then F ⟨i.val, hi⟩ j else 0
  have he : E * Eᵀ = evalAffineBlock (padAffineBlock d A) y := by
    ext i j
    rw [evalAffineBlock_pad, Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    by_cases hi : i.val < A.1 <;> by_cases hj : j.val < A.1
    · simp only [hi, hj, dite_true]
      rw [← hF, Matrix.mul_apply]
      simp [E, hi, hj, Matrix.transpose_apply]
    · simp [E, hi, hj]
    · simp [E, hi]
    · simp [E, hi]
  rw [← he, ← conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose E

private theorem trace_padAffine {n d : ℕ} (A : SizedBlock n) (hd : A.1 ≤ d) (y : Fin n → ℝ) :
    Matrix.trace (evalAffineBlock (padAffineBlock d A) y) = Matrix.trace (evalAffineBlock A.2 y) := by
  classical
  let e : Fin A.1 → Fin d := Fin.castLE hd
  have he : Function.Injective e := fun _ _ h => Fin.ext (congrArg (fun x : Fin d => x.val) h)
  simp only [Matrix.trace, Matrix.diag_apply]
  have hsubset : (Finset.univ.image e : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsubset (f := fun j : Fin d => evalAffineBlock (padAffineBlock d A) y j j)]
  · rw [Finset.sum_image he.injOn]
    apply Finset.sum_congr rfl
    intro i _
    rw [evalAffineBlock_pad]
    have hi : (e i).val < A.1 := i.isLt
    simp only [dite_eq_left hi]
    rfl
  · intro j _ hj
    rw [evalAffineBlock_pad]
    have hnot : ¬ j.val < A.1 := by
      intro hj'
      exact hj (Finset.mem_image.mpr ⟨⟨j.val, hj'⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp only [dite_eq_right hnot]

private theorem trace_evalAffine_le {n d : ℕ} (A : AffineBlock n d)
    {radius : ℝ} (y : Fin n → ℝ) (hy : ∀ i, |y i| ≤ radius) :
    Matrix.trace (evalAffineBlock A y) ≤ ∑ i,
      (|(A.constant i i : ℝ)| + radius * ∑ j, |(A.linear j i i : ℝ)|) := by
  apply Finset.sum_le_sum
  intro i _
  unfold evalAffineBlock
  apply add_le_add (le_abs_self _)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  calc
    _ ≤ |(A.linear j i i : ℝ) * y j| := le_abs_self _
    _ = |(A.linear j i i : ℝ)| * |y j| := abs_mul _ _
    _ ≤ _ := by
      rw [mul_comm radius]
      exact mul_le_mul_of_nonneg_left (hy j) (abs_nonneg _)

private theorem liftBallBound_ge_trace {n : ℕ} (B : List (SizedBlock n)) (radius : ℚ)
    (hR : 0 ≤ radius) (y : Fin n → ℝ) (hy : ∑ i, (y i) ^ 2 ≤ (radius : ℝ) ^ 2) :
    (∑ i, (y i) ^ 2) + ∑ i : Fin B.length,
      Matrix.trace (evalAffineBlock (padAffineBlock (affineBlockWidth B) B[i.val]) y)
      ≤ (liftBallBound radius B : ℝ) := by
  have habs (i : Fin n) : |y i| ≤ (radius : ℝ) := by
    have h := (Finset.single_le_sum (f := fun j : Fin n => (y j) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans hy
    have hR' : (0 : ℝ) ≤ radius := by exact_mod_cast hR
    nlinarith only [sq_abs (y i), abs_nonneg (y i), h, hR']
  have htrace := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin B.length)))
    fun i _ => trace_evalAffine_le (B[i.val]).2 y habs
  have hbound : ∑ i : Fin B.length,
      Matrix.trace (evalAffineBlock (padAffineBlock (affineBlockWidth B) B[i.val]) y) ≤
      ((B.map fun ⟨k, A⟩ => ((List.finRange k).map fun i =>
        |A.constant i i| + radius * ((List.finRange n).map fun r => |A.linear r i i|).sum).sum).sum : ℚ) := by
    simp_rw [trace_padAffine _ (affineBlockWidth_ge (List.getElem_mem _))]
    refine htrace.trans ?_
    have hrepr : B = List.ofFn (fun i : Fin B.length => B[i.val]) := List.ofFn_getElem.symm
    conv_rhs => rw [hrepr]
    simp only [List.map_ofFn, List.sum_ofFn, Rat.cast_sum, ← List.ofFn_eq_map,
      Function.comp_def, Rat.cast_add, Rat.cast_abs, Rat.cast_mul]
    exact le_rfl
  unfold liftBallBound
  push_cast at hbound ⊢
  linarith only [hy, hbound]

/-- An exact feasible moment vector in the stated moment ball passes the executable test. -/
theorem solveAffineBlocks_complete {n : ℕ} (solve : SoS.Solver.Input → SoS.Solver.Output)
    (hsolve : ∀ P : Problem, P.Valid → ∀ η γ : ℚ, 0 < η → 0 < γ →
      Correct P η γ (solve (P, η, γ)))
    (radius tolerance : ℚ) (B : List (SizedBlock n)) (hR : 0 ≤ radius) (hT : 0 < tolerance)
    (hB : 0 < B.length) (y : Fin n → ℝ) (hy : ∑ i, (y i) ^ 2 ≤ (radius : ℝ) ^ 2)
    (hPSD : ∀ A ∈ B, (evalAffineBlock A.2 y).PosSemidef) :
    (solveAffineBlocks solve radius tolerance B).isSome := by
  let width := affineBlockWidth B
  let padded : Fin B.length → AffineBlock n width := fun i => padAffineBlock width B[i.val]
  let ball := liftBallBound radius B
  let tol := tolerance / width
  have hw : 0 < width := affineBlockWidth_pos B
  have hw' : (0 : ℚ) < width := by exact_mod_cast hw
  have ht : 0 < tol := div_pos hT hw'
  have hm : 0 < liftSize n B.length width := by unfold liftSize; positivity
  have hball := (liftBallBound_pos radius B hR).le
  have hc := affineSolver_correct padded hm hball ht hsolve
  have hex := testAffine_complete padded ht.le hc
    (fun i => paddedAffine_psd _ y (hPSD _ (List.getElem_mem i.isLt)))
    (liftBallBound_ge_trace B radius hR y hy)
  change ((testAffine solve padded ball tol).bind fun out => some
    (fun i : Fin n => SolverLift.evalRawMoments (liftSize n B.length width) out
      (RawCertificate.indeterminate (liftSize n B.length width)
        (liftMoment (blocks := B.length) (size := width) i).val))).isSome = true
  change (testAffine solve padded ball tol).isSome = true at hex
  obtain ⟨out, hout⟩ := Option.isSome_iff_exists.mp hex
  rw [hout]
  rfl

end ListDecoding
