import SparseMean.Statement
import Mathlib.Algebra.Order.Chebyshev

/-!
# Basic facts on restrictions, supports, `ℓ₁` and `‖·‖_{2,k}`

Elementary facts of Section 6.5.2 (`sec:rip-vectors`) used throughout Section 10.
-/

open scoped BigOperators

noncomputable section

namespace SparseMean

variable {d m : ℕ}

@[simp] theorem restrictTo_apply (S : Finset (Fin d)) (x : Vec d) (i : Fin d) :
    restrictTo S x i = if i ∈ S then x i else 0 := by
  simp [restrictTo]

theorem norm_sq_eq_sum (x : Vec d) : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp

theorem inner_eq_sum (x y : Vec d) : inner ℝ x y = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

theorem sum_restrictTo_eq (S : Finset (Fin d)) (x : Vec d) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ i, f (restrictTo S x i) = ∑ i ∈ S, f (x i) := by
  have : ∀ i, f (restrictTo S x i) = if i ∈ S then f (x i) else 0 := by
    intro i; by_cases h : i ∈ S <;> simp [h, hf]
  simp_rw [this]
  rw [Finset.sum_ite_mem]
  simp

theorem norm_restrictTo_sq (S : Finset (Fin d)) (x : Vec d) :
    ‖restrictTo S x‖ ^ 2 = ∑ i ∈ S, x i ^ 2 := by
  rw [norm_sq_eq_sum]
  exact sum_restrictTo_eq S x (fun t => t ^ 2) (by simp)

@[simp] theorem restrictTo_univ (x : Vec d) : restrictTo Finset.univ x = x := by
  ext i; simp

@[simp] theorem restrictTo_empty (x : Vec d) : restrictTo ∅ x = 0 := by
  ext i; simp

theorem restrictTo_add (S : Finset (Fin d)) (x y : Vec d) :
    restrictTo S (x + y) = restrictTo S x + restrictTo S y := by
  ext i; by_cases h : i ∈ S <;> simp [h]

theorem restrictTo_sub (S : Finset (Fin d)) (x y : Vec d) :
    restrictTo S (x - y) = restrictTo S x - restrictTo S y := by
  ext i; by_cases h : i ∈ S <;> simp [h]

theorem restrictTo_smul (S : Finset (Fin d)) (c : ℝ) (x : Vec d) :
    restrictTo S (c • x) = c • restrictTo S x := by
  ext i; by_cases h : i ∈ S <;> simp [h]

theorem restrictTo_restrictTo (S T : Finset (Fin d)) (x : Vec d) :
    restrictTo S (restrictTo T x) = restrictTo (S ∩ T) x := by
  ext i; by_cases h : i ∈ S <;> by_cases h' : i ∈ T <;> simp [h, h']

theorem restrictTo_union {S T : Finset (Fin d)} (h : Disjoint S T) (x : Vec d) :
    restrictTo (S ∪ T) x = restrictTo S x + restrictTo T x := by
  ext i
  by_cases hS : i ∈ S
  · have hT : i ∉ T := Finset.disjoint_left.1 h hS
    simp [hS, hT]
  · by_cases hT : i ∈ T <;> simp [hS, hT]

/-- `x = x_S + x_{S^c}`. -/
theorem restrictTo_add_compl (S : Finset (Fin d)) (x : Vec d) :
    restrictTo S x + restrictTo Sᶜ x = x := by
  ext i; by_cases h : i ∈ S <;> simp [h]

theorem restrictTo_of_supp_subset {S : Finset (Fin d)} {x : Vec d} (h : supp x ⊆ S) :
    restrictTo S x = x := by
  ext i
  by_cases hi : i ∈ S
  · simp [hi]
  · have : x i = 0 := by
      by_contra hx
      exact hi (h (by simp [supp, hx]))
    simp [hi, this]

theorem supp_subset_iff {S : Finset (Fin d)} {x : Vec d} : supp x ⊆ S ↔ ∀ i, i ∉ S → x i = 0 := by
  constructor
  · intro h i hi
    by_contra hx
    exact hi (h (by simp [supp, hx]))
  · intro h i hi
    by_contra hS
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi (h i hS)

theorem supp_restrictTo_subset (S : Finset (Fin d)) (x : Vec d) : supp (restrictTo S x) ⊆ S :=
  supp_subset_iff.2 fun i hi => by simp [hi]

theorem isSparse_of_supp_subset {k : ℕ} {S : Finset (Fin d)} {x : Vec d} (h : supp x ⊆ S)
    (hS : S.card ≤ k) : IsSparse k x :=
  (Finset.card_le_card h).trans hS

theorem isSparse_restrictTo {k : ℕ} {S : Finset (Fin d)} (hS : S.card ≤ k) (x : Vec d) :
    IsSparse k (restrictTo S x) :=
  isSparse_of_supp_subset (supp_restrictTo_subset S x) hS

theorem isSparse_mono {k k' : ℕ} (h : k ≤ k') {x : Vec d} (hx : IsSparse k x) :
    IsSparse k' x := le_trans hx h

theorem supp_add_subset (x y : Vec d) : supp (x + y) ⊆ supp x ∪ supp y :=
  supp_subset_iff.2 fun i hi => by
    simp only [Finset.mem_union, supp, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
      not_not] at hi
    simp [hi.1, hi.2]

theorem supp_sub_subset (x y : Vec d) : supp (x - y) ⊆ supp x ∪ supp y :=
  supp_subset_iff.2 fun i hi => by
    simp only [Finset.mem_union, supp, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
      not_not] at hi
    simp [hi.1, hi.2]

theorem supp_smul_subset (c : ℝ) (x : Vec d) : supp (c • x) ⊆ supp x :=
  supp_subset_iff.2 fun i hi => by
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    simp [hi]

/-- Vectors with disjoint supports are orthogonal. -/
theorem inner_eq_zero_of_disjoint {x y : Vec d} (h : Disjoint (supp x) (supp y)) :
    inner ℝ x y = 0 := by
  rw [inner_eq_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hx : x i = 0
  · simp [hx]
  · have : i ∈ supp x := by simp [supp, hx]
    have hy : y i = 0 := by
      by_contra hy
      exact Finset.disjoint_left.1 h this (by simp [supp, hy])
    simp [hy]

/-! ### `ℓ₁` -/

theorem l1Norm_nonneg (x : Vec d) : 0 ≤ l1Norm x := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem l1Norm_restrictTo (S : Finset (Fin d)) (x : Vec d) :
    l1Norm (restrictTo S x) = ∑ i ∈ S, |x i| :=
  sum_restrictTo_eq S x (fun t => |t|) (by simp)

theorem l1Norm_eq_add_compl (S : Finset (Fin d)) (x : Vec d) :
    l1Norm x = l1Norm (restrictTo S x) + l1Norm (restrictTo Sᶜ x) := by
  rw [l1Norm_restrictTo, l1Norm_restrictTo, l1Norm, ← Finset.sum_add_sum_compl S]

theorem l1Norm_add_le (x y : Vec d) : l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  unfold l1Norm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by simpa using abs_add_le (x i) (y i)

theorem l1Norm_sub_le (x y : Vec d) : l1Norm (x - y) ≤ l1Norm x + l1Norm y := by
  unfold l1Norm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by simpa using abs_sub (x i) (y i)

theorem l1Norm_neg (x : Vec d) : l1Norm (-x) = l1Norm x := by simp [l1Norm]

theorem l1Norm_smul (c : ℝ) (x : Vec d) : l1Norm (c • x) = |c| * l1Norm x := by
  simp [l1Norm, abs_mul, Finset.mul_sum]

theorem l1Norm_restrictTo_le (S : Finset (Fin d)) (x : Vec d) :
    l1Norm (restrictTo S x) ≤ l1Norm x := by
  rw [l1Norm_eq_add_compl S x]
  linarith [l1Norm_nonneg (restrictTo Sᶜ x)]

/-- Cauchy–Schwarz on a coordinate set: `‖x_S‖₁ ≤ √|S| ‖x_S‖₂`. -/
theorem sum_abs_le_sqrt_card_mul_norm (S : Finset (Fin d)) (x : Vec d) :
    ∑ i ∈ S, |x i| ≤ Real.sqrt S.card * ‖restrictTo S x‖ := by
  have h1 : (∑ i ∈ S, |x i|) ^ 2 ≤ S.card * ∑ i ∈ S, |x i| ^ 2 := sq_sum_le_card_mul_sum_sq
  have h2 : ∑ i ∈ S, |x i| ^ 2 = ‖restrictTo S x‖ ^ 2 := by
    rw [norm_restrictTo_sq]; simp
  rw [h2] at h1
  have h3 : (∑ i ∈ S, |x i|) ≤ Real.sqrt (S.card * ‖restrictTo S x‖ ^ 2) :=
    Real.le_sqrt_of_sq_le h1
  rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)] at h3

/-- Entries bounded by `a` on `S`: `‖x_S‖₂ ≤ √|S| a`. -/
theorem norm_restrictTo_le_of_abs_le (S : Finset (Fin d)) (x : Vec d) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i ∈ S, |x i| ≤ a) : ‖restrictTo S x‖ ≤ Real.sqrt S.card * a := by
  have h1 : ‖restrictTo S x‖ ^ 2 ≤ (Real.sqrt S.card * a) ^ 2 := by
    rw [norm_restrictTo_sq, mul_pow, Real.sq_sqrt (by positivity)]
    calc ∑ i ∈ S, x i ^ 2 ≤ ∑ _i ∈ S, a ^ 2 :=
          Finset.sum_le_sum fun i hi => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i hi) 2
      _ = S.card * a ^ 2 := by simp
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1

/-! ### `‖·‖_{2,k}` -/

instance (k : ℕ) : Nonempty {S : Finset (Fin d) // S.card ≤ k} := ⟨⟨∅, by simp⟩⟩

theorem bddAbove_sparseNorm (k : ℕ) (x : Vec d) :
    BddAbove (Set.range fun S : {S : Finset (Fin d) // S.card ≤ k} => ‖restrictTo S.1 x‖) :=
  (Set.finite_range _).bddAbove

theorem norm_restrictTo_le_sparseNorm {k : ℕ} {S : Finset (Fin d)} (hS : S.card ≤ k)
    (x : Vec d) : ‖restrictTo S x‖ ≤ sparseNorm k x :=
  le_ciSup (bddAbove_sparseNorm k x) (⟨S, hS⟩ : {S : Finset (Fin d) // S.card ≤ k})

theorem sparseNorm_nonneg (k : ℕ) (x : Vec d) : 0 ≤ sparseNorm k x :=
  (norm_nonneg _).trans (norm_restrictTo_le_sparseNorm (S := ∅) (by simp) x)

/-- `‖·‖_{2,k}` satisfies the triangle inequality. -/
theorem sparseNorm_add_le (k : ℕ) (x y : Vec d) :
    sparseNorm k (x + y) ≤ sparseNorm k x + sparseNorm k y := by
  apply ciSup_le
  intro S
  rw [restrictTo_add]
  exact (norm_add_le _ _).trans (add_le_add (norm_restrictTo_le_sparseNorm S.2 x)
    (norm_restrictTo_le_sparseNorm S.2 y))

theorem sparseNorm_smul (k : ℕ) (c : ℝ) (x : Vec d) :
    sparseNorm k (c • x) = |c| * sparseNorm k x := by
  unfold sparseNorm
  simp_rw [restrictTo_smul, norm_smul, Real.norm_eq_abs]
  exact (Real.mul_iSup_of_nonneg (abs_nonneg c) _).symm

theorem sparseNorm_neg (k : ℕ) (x : Vec d) : sparseNorm k (-x) = sparseNorm k x := by
  have := sparseNorm_smul k (-1) x
  simpa using this

end SparseMean
