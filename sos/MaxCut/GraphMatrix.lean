module

public import MaxCut.Statement
public import MaxCut.Spectral
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Matrices of a graph (Section 9.4, first paragraph)

For a graph `G` on `Fin n`:

* `adjM G` is the adjacency matrix `A`, `sqrtDeg G = D^{1/2}`, and `normAdj G = N` (from the
  statement file);
* `adjM_eq`: `A = D^{1/2} N D^{1/2}`;
* `sum_degree`: `∑ᵢ dᵢ = 2m`;
* `abs_quad_normAdj_le`: `|yᵀ N y| ≤ ‖y‖²`, the paper's `‖N‖_op ≤ 1`.
-/

@[expose] public section

open Matrix

namespace MaxCut

open Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- The adjacency matrix `A`. -/
noncomputable def adjM : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ if G.Adj i j then 1 else 0

/-- `D^{1/2}`, the diagonal matrix of the square roots of the degrees. -/
noncomputable def sqrtDeg : Matrix (Fin n) (Fin n) ℝ :=
  diagonal fun i ↦ Real.sqrt (G.degree i)

theorem adjM_isSymm : (adjM G).IsSymm := by
  classical
  ext i j
  simp [adjM, G.adj_comm]

theorem normAdj_isSymm : (normAdj G).IsSymm := by
  have h := normAdj_isHermitian G
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h

theorem degree_pos_of_adj {i j : Fin n} (h : G.Adj i j) : 0 < (G.degree i : ℝ) := by
  classical
  exact_mod_cast G.degree_pos_iff_exists_adj i |>.2 ⟨j, h⟩

/-- `A = D^{1/2} N D^{1/2}`. -/
theorem adjM_eq : adjM G = sqrtDeg G * normAdj G * sqrtDeg G := by
  classical
  ext i j
  simp only [sqrtDeg, diagonal_mul, mul_diagonal, adjM, normAdj]
  split_ifs with h
  · have hi := degree_pos_of_adj G h
    have hj := degree_pos_of_adj G h.symm
    rw [Real.sqrt_mul hi.le, one_div, mul_inv]
    field_simp
  · simp

theorem sum_row_adjM (i : Fin n) : ∑ j, adjM G i j = G.degree i := by
  classical
  simp only [adjM]
  rw [Finset.sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]

/-- `∑ᵢ dᵢ = 2m`. -/
theorem sum_degree : ∑ i, (G.degree i : ℝ) = 2 * numEdges G := by
  classical
  have := G.sum_degrees_eq_twice_card_edges
  rw [numEdges]
  exact_mod_cast this

theorem degree_nonneg (i : Fin n) : 0 ≤ (G.degree i : ℝ) := Nat.cast_nonneg _

/-- `|yᵀ N y| ≤ ‖y‖²`. -/
theorem abs_quad_normAdj_le (y : Fin n → ℝ) : |y ⬝ᵥ (normAdj G *ᵥ y)| ≤ y ⬝ᵥ y := by
  classical
  -- termwise bound `|Nᵢⱼ yᵢ yⱼ| ≤ Aᵢⱼ (yᵢ²/dᵢ + yⱼ²/dⱼ)/2`
  have term : ∀ i j, |y i * (normAdj G i j * y j)| ≤
      adjM G i j * (y i ^ 2 / G.degree i + y j ^ 2 / G.degree j) / 2 := by
    intro i j
    simp only [normAdj, adjM]
    split_ifs with h
    · have hi := degree_pos_of_adj G h
      have hj := degree_pos_of_adj G h.symm
      set u := y i / Real.sqrt (G.degree i)
      set u' := y j / Real.sqrt (G.degree j)
      have hsi := Real.sqrt_pos.2 hi
      have hsj := Real.sqrt_pos.2 hj
      have e : y i * (1 / Real.sqrt ((G.degree i : ℝ) * G.degree j) * y j) = u * u' := by
        rw [Real.sqrt_mul hi.le]
        simp only [u, u']
        field_simp
      have eu : u ^ 2 = y i ^ 2 / G.degree i := by
        simp only [u, div_pow, Real.sq_sqrt hi.le]
      have eu' : u' ^ 2 = y j ^ 2 / G.degree j := by
        simp only [u', div_pow, Real.sq_sqrt hj.le]
      rw [e, one_mul, ← eu, ← eu', abs_mul]
      nlinarith [sq_nonneg (|u| - |u'|), sq_abs u, sq_abs u']
    · simp
  have hsum : ∑ i, ∑ j, adjM G i j * (y i ^ 2 / G.degree i + y j ^ 2 / G.degree j) / 2 =
      ∑ i, ∑ j, adjM G i j * (y i ^ 2 / G.degree i) := by
    have hsplit : ∀ i j, adjM G i j * (y i ^ 2 / G.degree i + y j ^ 2 / G.degree j) / 2 =
        (adjM G i j * (y i ^ 2 / G.degree i) + adjM G j i * (y j ^ 2 / G.degree j)) / 2 := by
      intro i j
      rw [show adjM G j i = adjM G i j from ((adjM_isSymm G).apply j i).symm]
      ring
    simp_rw [hsplit, ← Finset.sum_div, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j ↦ adjM G j i * (y j ^ 2 / G.degree j))]
    ring
  have hrow : ∀ i, ∑ j, adjM G i j * (y i ^ 2 / G.degree i) ≤ y i ^ 2 := by
    intro i
    rw [← Finset.sum_mul, sum_row_adjM]
    rcases (degree_nonneg G i).eq_or_lt with h0 | hpos
    · rw [← h0]; simp; positivity
    · rw [mul_div_cancel₀ _ hpos.ne']
  calc |y ⬝ᵥ (normAdj G *ᵥ y)| = |∑ i, ∑ j, y i * (normAdj G i j * y j)| := by
        simp [dotProduct, mulVec, Finset.mul_sum]
    _ ≤ ∑ i, ∑ j, |y i * (normAdj G i j * y j)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, adjM G i j * (y i ^ 2 / G.degree i + y j ^ 2 / G.degree j) / 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ term i j
    _ = ∑ i, ∑ j, adjM G i j * (y i ^ 2 / G.degree i) := hsum
    _ ≤ ∑ i, y i ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = y ⬝ᵥ y := by simp [dotProduct, sq]

end MaxCut
