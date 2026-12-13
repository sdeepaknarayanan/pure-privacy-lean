module

public import ListDecoding.SolverLift
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# A finite affine PSD feasibility test

A finite list of affine matrix constraints can share a dimension by padding with zero
rows and columns. The raw solver program uses one moment coordinate per input variable
and one fresh square Gram factor per constraint.
-/

@[expose] public section

open Finset Matrix MvPolynomial SoS SoS.Solver

namespace ListDecoding

/-- The affine matrix block `c + ∑ᵢ coefficientᵢ yᵢ`. -/
structure AffineBlock (n size : ℕ) where
  constant : Matrix (Fin size) (Fin size) ℚ
  linear : Fin n → Matrix (Fin size) (Fin size) ℚ

def liftSize (n blocks size : ℕ) : ℕ := n + blocks * (size * size)

def liftMoment {n blocks size : ℕ} (i : Fin n) : Fin (liftSize n blocks size) :=
  Fin.castAdd (blocks * (size * size)) i

def liftFactor {n blocks size : ℕ} (b : Fin blocks) (i j : Fin size) :
    Fin (liftSize n blocks size) :=
  Fin.natAdd n (finProdFinEquiv (b, finProdFinEquiv (i, j)))

def liftIndex {n blocks size : ℕ} : Fin n ⊕ (Fin blocks × (Fin size × Fin size)) ≃
    Fin (liftSize n blocks size) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans
    finProdFinEquiv)).trans finSumFinEquiv

theorem liftIndex_left {n blocks size : ℕ} (i : Fin n) :
    (liftIndex (blocks := blocks) (size := size)) (Sum.inl i) = liftMoment i := rfl

theorem liftIndex_right {n blocks size : ℕ} (b : Fin blocks) (i j : Fin size) :
    (liftIndex (n := n)) (Sum.inr (b, (i, j))) = liftFactor b i j := rfl

/-- The linear coefficients of an entry on the combined index space. -/
def liftCoefficient {n blocks size : ℕ} (A : Fin blocks → AffineBlock n size)
    (b : Fin blocks) (i j : Fin size) (v : Fin (liftSize n blocks size)) : ℚ :=
  match liftIndex.symm v with
  | .inl w => (A b).linear w i j
  | .inr _ => 0

/-- One polynomial residual per entry. -/
def liftEntry {n blocks size : ℕ} (A : Fin blocks → AffineBlock n size)
    (b : Fin blocks) (i j : Fin size) : RawPoly :=
  SolverLift.rawGramResidual ((A b).constant i j) (liftCoefficient A b i j)
    ((List.finRange size).map fun k => (liftFactor b i k, liftFactor b j k))

def liftResiduals {n blocks size : ℕ} (A : Fin blocks → AffineBlock n size) : List RawPoly :=
  (List.finRange blocks).flatMap fun b => (List.finRange size).flatMap fun i =>
    (List.finRange size).map fun j => liftEntry A b i j

theorem liftEntry_mem {n blocks size : ℕ} (A : Fin blocks → AffineBlock n size)
    (b : Fin blocks) (i j : Fin size) :
    liftEntry A b i j ∈ liftResiduals A := by
  simp only [liftResiduals, List.mem_flatMap, List.mem_map]
  exact ⟨b, List.mem_finRange _, i, List.mem_finRange _, j, List.mem_finRange _, rfl⟩

/-- The concrete A.57 feasibility call returns the verified solver output only when all
its rational residuals pass. -/
def testAffine {n blocks size : ℕ} (solve : Input → Output) (A : Fin blocks → AffineBlock n size)
    (B tol : ℚ) : Option RawPoly :=
  SolverLift.testLifted solve (liftSize n blocks size) B (liftResiduals A) tol

theorem sum_liftCoefficient_mul {n blocks size : ℕ} (A : Fin blocks → AffineBlock n size)
    (b : Fin blocks) (i j : Fin size) (y : Fin (liftSize n blocks size) → ℝ) :
    (∑ v, (liftCoefficient A b i j v : ℝ) * y v) =
      ∑ w : Fin n, ((A b).linear w i j : ℝ) * y (liftMoment (blocks := blocks) (size := size) w) := by
  rw [← (liftIndex (n := n) (blocks := blocks) (size := size)).sum_comp]
  rw [Fintype.sum_sum_type]
  have hleft (w : Fin n) : liftIndex.symm (liftMoment (blocks := blocks) (size := size) w) =
      Sum.inl w := by rw [← liftIndex_left, Equiv.symm_apply_apply]
  simp [liftCoefficient, liftIndex_left, hleft]

/-- On reading the first moments, every affine matrix is within the scalar slack in
quadratic form of a positive semidefinite Gram matrix. -/
theorem affine_form_of_residuals {n blocks size : ℕ} (A : Fin blocks → AffineBlock n size)
    (E : PseudoExpectation (Fin (liftSize n blocks size)) 2)
    {tol : ℝ} (htol : 0 ≤ tol)
    (hres : ∀ q ∈ liftResiduals A, |E (q.toPoly (liftSize n blocks size))| ≤ tol)
    (b : Fin blocks) (x : Fin size → ℝ) :
    let C : Matrix (Fin size) (Fin size) ℝ := fun i j =>
      ((A b).constant i j : ℝ) + ∑ r : Fin n, ((A b).linear r i j : ℝ) *
        E (X (liftMoment (blocks := blocks) (size := size) r));
    -(tol * size * ∑ i, (x i) ^ 2) ≤ x ⬝ᵥ (C *ᵥ x) := by
  dsimp only
  let G : Matrix (Fin size) (Fin size) ℝ := fun i j =>
    ∑ w : Fin size, E (X (liftFactor (n := n) b i w) * X (liftFactor (n := n) b j w))
  have hG : G.PosSemidef := SolverLift.gram_posSemidef E (fun i k => liftFactor (n := n) b i k)
  simpa only [Fintype.card_fin] using
    (SolverLift.matrix_residual_form (G := G) htol (fun i j => by
      have hr := hres _ (liftEntry_mem A b i j)
      rw [liftEntry, SolverLift.expected_gram_residual, sum_liftCoefficient_mul] at hr
      exact hr) hG x)


/-- Combine a moment vector with one real factor per affine block. -/
def liftAssignment {n blocks size : ℕ} (y : Fin n → ℝ)
    (Q : Fin blocks → Matrix (Fin size) (Fin size) ℝ) : Fin (liftSize n blocks size) → ℝ :=
  fun i => match liftIndex.symm i with
    | .inl w => y w
    | .inr (b, (j, k)) => Q b j k

theorem liftAssignment_moment {n blocks size : ℕ} (y : Fin n → ℝ)
    (Q : Fin blocks → Matrix (Fin size) (Fin size) ℝ) (r : Fin n) :
    liftAssignment y Q (liftMoment r) = y r := by
  rw [← liftIndex_left, liftAssignment, Equiv.symm_apply_apply]

theorem liftAssignment_factor {n blocks size : ℕ} (y : Fin n → ℝ)
    (Q : Fin blocks → Matrix (Fin size) (Fin size) ℝ) (b : Fin blocks) (i j : Fin size) :
    liftAssignment y Q (liftFactor b i j) = Q b i j := by
  rw [← liftIndex_right, liftAssignment, Equiv.symm_apply_apply]

theorem liftEntry_eval_of_factor {n blocks size : ℕ} (A : Fin blocks → AffineBlock n size)
    (y : Fin n → ℝ) (Q : Fin blocks → Matrix (Fin size) (Fin size) ℝ)
    (b : Fin blocks) (i j : Fin size)
    (hf : ((A b).constant i j : ℝ) + ∑ r, ((A b).linear r i j : ℝ) * y r =
      ∑ w, Q b i w * Q b j w) :
    eval (liftAssignment y Q) ((liftEntry A b i j).toPoly (liftSize n blocks size)) = 0 := by
  rw [liftEntry, SolverLift.toPoly_rawGramResidual, map_sub, map_add, eval_C, map_sum]
  simp only [eval_mul, eval_C, eval_X]
  rw [sum_liftCoefficient_mul]
  simp [List.map_map, Function.comp_def, ← Fin.sum_univ_def, liftAssignment_moment,
    liftAssignment_factor, hf]

/-- The squared length of the lifted witness counts the moment vector and all factor entries. -/
theorem liftAssignment_sq_length {n blocks size : ℕ} (y : Fin n → ℝ)
    (Q : Fin blocks → Matrix (Fin size) (Fin size) ℝ) :
    (∑ v, liftAssignment y Q v ^ 2) =
      (∑ r, y r ^ 2) + ∑ b, ∑ i, ∑ j, Q b i j ^ 2 := by
  rw [← (liftIndex (n := n) (blocks := blocks) (size := size)).sum_comp,
    Fintype.sum_sum_type]
  simp [liftAssignment, Fintype.sum_prod_type]

end ListDecoding
