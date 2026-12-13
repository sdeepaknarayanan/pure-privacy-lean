module

public import MaxCut.PE
public import SumOfSquaresSolver.Spec

/-!
# Encoding the MaxCut programs for sos-lean's solver

sos-lean's solver reads polynomials as lists of terms (`SoS.Solver.RawPoly`). We encode:

* `rawTerm f c`: the term `c ∏ⱼ xⱼ^{f j}`;
* `rawCube i`: `xᵢ² - 1`; `rawBall`: `n - ∑ᵢ xᵢ²`;
* `rawQuad a c`: `∑ᵢⱼ aᵢⱼ xᵢ xⱼ + c`, for rational `a` and `c`;

and prove what they stand for (`toPoly_rawCube`, `toPoly_rawBall`, `toPoly_rawQuad`).
-/

@[expose] public section

open MvPolynomial SoS.Solver

namespace MaxCut

variable {n : ℕ}

/-- The term `c ∏ⱼ xⱼ^{f j}`. -/
def rawTerm (f : Fin n → ℕ) (c : ℚ) : List ℕ × ℚ := (List.ofFn f, c)

theorem toPoly_single (t : List ℕ × ℚ) :
    RawPoly.toPoly n [t] = C (t.2 : ℝ) * ∏ i : Fin n, X i ^ t.1.getD i 0 := by
  simp [RawPoly.toPoly]

theorem toPoly_cons (t : List ℕ × ℚ) (p : RawPoly) :
    RawPoly.toPoly n (t :: p) = RawPoly.toPoly n [t] + RawPoly.toPoly n p := by
  simp [RawPoly.toPoly]

theorem toPoly_append' (p q : RawPoly) :
    RawPoly.toPoly n (p ++ q) = RawPoly.toPoly n p + RawPoly.toPoly n q := by
  simp [RawPoly.toPoly]

theorem toPoly_nil : RawPoly.toPoly n [] = 0 := by simp [RawPoly.toPoly]

theorem toPoly_rawTerm (f : Fin n → ℕ) (c : ℚ) :
    RawPoly.toPoly n [rawTerm f c] = C (c : ℝ) * ∏ i : Fin n, X i ^ f i := by
  rw [toPoly_single]
  simp only [rawTerm]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [List.getD_eq_getElem?_getD]

theorem toPoly_flatMap {α : Type*} (l : List α) (g : α → RawPoly) :
    RawPoly.toPoly n (l.flatMap g) = (l.map fun a ↦ RawPoly.toPoly n (g a)).sum := by
  induction l with
  | nil => simp [toPoly_nil]
  | cons a l ih => simp [List.flatMap_cons, toPoly_append', ih]

theorem toPoly_map {α : Type*} (l : List α) (g : α → List ℕ × ℚ) :
    RawPoly.toPoly n (l.map g) = (l.map fun a ↦ RawPoly.toPoly n [g a]).sum := by
  induction l with
  | nil => simp [toPoly_nil]
  | cons a l ih => rw [List.map_cons, toPoly_cons, ih]; simp

/-! ### Monomials of degree at most two -/

/-- The exponent vector of `xᵢ xⱼ`. -/
def expPair (i j : Fin n) : Fin n → ℕ :=
  fun k ↦ (if k = i then 1 else 0) + (if k = j then 1 else 0)

theorem prod_pow_expPair (i j : Fin n) :
    ∏ k : Fin n, (X k : Poly n) ^ expPair i j k = X i * X j := by
  simp only [expPair, pow_add, Finset.prod_mul_distrib]
  congr 1 <;> simp [pow_ite]

/-- The exponent vector of `xᵢ²`. -/
def expSq (i : Fin n) : Fin n → ℕ := fun k ↦ if k = i then 2 else 0

theorem prod_pow_expSq (i : Fin n) : ∏ k : Fin n, (X k : Poly n) ^ expSq i k = X i ^ 2 := by
  simp [expSq, pow_ite]

/-! ### The constraints and objectives -/

/-- `xᵢ² - 1`. -/
def rawCube (i : Fin n) : RawPoly := [rawTerm (expSq i) 1, rawTerm (fun _ : Fin n ↦ 0) (-1)]

theorem toPoly_rawCube (i : Fin n) : RawPoly.toPoly n (rawCube i) = X i ^ 2 - 1 := by
  rw [rawCube, toPoly_cons, toPoly_rawTerm, toPoly_rawTerm, prod_pow_expSq]
  simp [sub_eq_add_neg]

/-- `n - ∑ᵢ xᵢ²`. -/
def rawBall (n : ℕ) : RawPoly :=
  rawTerm (fun _ : Fin n ↦ 0) n :: (List.finRange n).map fun i ↦ rawTerm (expSq i) (-1)

theorem toPoly_rawBall : RawPoly.toPoly n (rawBall n) = C (n : ℝ) - ∑ i : Fin n, X i ^ 2 := by
  rw [rawBall, toPoly_cons, toPoly_rawTerm]
  have : RawPoly.toPoly n ((List.finRange n).map fun i ↦ rawTerm (expSq i) (-1)) =
      ∑ i : Fin n, -(X i ^ 2 : Poly n) := by
    rw [toPoly_map, Fin.sum_univ_def]
    congr 1
    refine List.map_congr_left fun i _ ↦ ?_
    simp [toPoly_rawTerm, prod_pow_expSq]
  rw [this, Finset.sum_neg_distrib]
  simp [sub_eq_add_neg]

/-- `∑ᵢⱼ aᵢⱼ xᵢ xⱼ + c`. -/
def rawQuad (a : Fin n → Fin n → ℚ) (c : ℚ) : RawPoly :=
  ((List.finRange n).flatMap fun i ↦ (List.finRange n).map fun j ↦ rawTerm (expPair i j) (a i j)) ++
    [rawTerm (fun _ : Fin n ↦ 0) c]

theorem toPoly_rawQuad (a : Fin n → Fin n → ℚ) (c : ℚ) :
    RawPoly.toPoly n (rawQuad a c) =
      ∑ i, ∑ j, C (a i j : ℝ) * (X i * X j) + C (c : ℝ) := by
  rw [rawQuad, toPoly_append', toPoly_rawTerm, toPoly_flatMap, Fin.sum_univ_def]
  simp only [Finset.prod_const_one, pow_zero, mul_one]
  congr 1
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  rw [toPoly_map, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun j _ ↦ ?_
  simp [toPoly_rawTerm, prod_pow_expPair]

end MaxCut
