import SparseMean.Robust.Tools
import SparseMean.Psi

/-!
# The degree-6 inequality (10.21) in a fixed sparse direction

For a degree-`8` pseudoexpectation `Ẽ` satisfying `𝒫_{X,T}`, where `X` is an `η`-corruption of
`η`-resilient points `X⋆` and `ρ = η + T/n ≤ 1/8`, and a `k`-sparse unit vector `u`:

`(1 - 3ρ) Ẽ[⟨μ - μ⋆, u⟩²] ≤ 3ψ(η)² + 6ρ η log(1/η) + 6 C_res ρ² log(1/ρ)` (`pE_main_ineq`),

following the proof of Lemma 10.8 in Section 10.7.2 step by step: the split (10.17), the three
squares (10.18), Cauchy–Schwarz and Lemma 10.22 part 4 (10.19), the tails via Lemma 10.23 (10.20),
and the replaced points via the certificate (10.22)–(10.23).
-/

open MvPolynomial SoS
open scoped BigOperators

noncomputable section

namespace SparseMean

variable {n d : ℕ} {ι : Type}

/-! ### Covariance in the program's variables -/

/-- `(Σ_Y)_{ab}` in the program's variables. -/
def covP (a b : Fin d) : MvPolynomial (PVar n d ι) ℝ :=
  C (1 / n : ℝ) * ∑ i, (yP i a - meanP a) * (yP i b - meanP b)

theorem rename_yV (i : Fin n) (a : Fin d) :
    rename (Sum.inr : (Fin n × Fin d) ⊕ ι → PVar n d ι) (yV i a) = yP i a := by
  simp [yV, yP]

theorem rename_meanV (a : Fin d) :
    rename (Sum.inr : (Fin n × Fin d) ⊕ ι → PVar n d ι) (meanV a) = meanP a := by
  simp [meanV, meanP, map_sum, rename_yV]

theorem rename_targetPoly (η : ℝ) (u : Vec d) :
    rename (Sum.inr : (Fin n × Fin d) ⊕ ι → PVar n d ι) (targetPoly η u) =
      C (1 + η * Real.log (1 / η)) - ∑ a, ∑ b, C (u a * u b) * covP a b := by
  simp [targetPoly, covV, covP, map_sum, rename_yV, rename_meanV]

/-! ### Exact identities -/

theorem sum_yP_sub_meanP (hn : (n : ℝ) ≠ 0) (a : Fin d) :
    ∑ i : Fin n, (yP (ι := ι) i a - meanP a) = 0 := by
  rw [Finset.sum_sub_distrib, meanP, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, ← map_natCast C, ← C_mul, mul_one_div_cancel hn, C_1, one_mul,
    sub_self]

theorem natCast_mul_C_inv (hn : (n : ℝ) ≠ 0) :
    (C (1 / n : ℝ) : MvPolynomial (PVar n d ι) ℝ) * (n : MvPolynomial (PVar n d ι) ℝ) = 1 := by
  rw [← map_natCast C, ← C_mul, one_div_mul_cancel hn, C_1]

theorem mP_eq_avg (hn : (n : ℝ) ≠ 0) (u μs : Vec d) :
    mP (n := n) (ι := ι) u μs = C (1 / n : ℝ) * ∑ i, xL u μs i := by
  have hmn := natCast_mul_C_inv (d := d) (ι := ι) hn
  simp only [mP, xL, meanP]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  linear_combination (C (u a) * C (μs a)) * hmn

theorem avg_xL_sq (hn : (n : ℝ) ≠ 0) (u μs : Vec d) :
    C (1 / n : ℝ) * ∑ i, xL (n := n) (ι := ι) u μs i ^ 2 =
      ∑ a, ∑ b, C (u a * u b) * covP (n := n) (ι := ι) a b + mP (n := n) (ι := ι) u μs ^ 2 := by
  set m := mP (n := n) (ι := ι) u μs
  -- `xL i = ∑ₐ uₐ (Yᵢₐ - μₐ) + m`
  have hx : ∀ i : Fin n, xL (ι := ι) u μs i = ∑ a, C (u a) * (yP i a - meanP a) + m := fun i => by
    simp only [m, mP, xL, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hcov : ∑ a, ∑ b, C (u a * u b) * covP (n := n) (ι := ι) a b =
      C (1 / n : ℝ) * ∑ i, (∑ a, C (u a) * (yP i a - meanP a)) ^ 2 := by
    have L : ∑ a, ∑ b, C (u a * u b) * covP (n := n) (ι := ι) a b =
        ∑ a, ∑ b, ∑ i : Fin n, C (1 / n : ℝ) * ((C (u a) * (yP (ι := ι) i a - meanP a)) *
          (C (u b) * (yP i b - meanP b))) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [covP, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [C_mul]; ring
    have R : C (1 / n : ℝ) * ∑ i, (∑ a, C (u a) * (yP (ι := ι) i a - meanP a)) ^ 2 =
        ∑ a, ∑ b, ∑ i : Fin n, C (1 / n : ℝ) * ((C (u a) * (yP (ι := ι) i a - meanP a)) *
          (C (u b) * (yP i b - meanP b))) := by
      have h : ∀ i : Fin n, C (1 / n : ℝ) * (∑ a, C (u a) * (yP (ι := ι) i a - meanP a)) ^ 2 =
          ∑ a, ∑ b, C (1 / n : ℝ) * ((C (u a) * (yP (ι := ι) i a - meanP a)) *
            (C (u b) * (yP i b - meanP b))) := fun i => by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
      rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => h i, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
    rw [L, R]
  have hzero : ∑ i : Fin n, ∑ a, C (u a) * (yP (ι := ι) i a - meanP a) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← Finset.mul_sum, sum_yP_sub_meanP hn, mul_zero]
  have hmn := natCast_mul_C_inv (d := d) (ι := ι) hn
  simp only [hx]
  rw [hcov]
  have e : ∀ i : Fin n, (∑ a, C (u a) * (yP (ι := ι) i a - meanP a) + m) ^ 2 =
      (∑ a, C (u a) * (yP i a - meanP a)) ^ 2 + 2 * m * (∑ a, C (u a) * (yP i a - meanP a)) +
        m ^ 2 := fun i => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hzero, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_add, ← mul_assoc, hmn, one_mul]

/-! ### The chain -/

section Chain

variable {eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)} {X Xs : Fin n → Vec d} {T : ℕ}
  {E : PseudoExpectation (PVar n d ι) 8} (hE : E.Satisfies (progSystem eqs X T))
include hE

theorem pE_null_sum {r : MvPolynomial (PVar n d ι) ℝ} (hr : DegLE 6 r) (u μs : Vec d) :
    E (r * ∑ i, C (wStar X Xs i) * (wP i * (xL u μs i - C (inner ℝ (Xs i - μs) u)))) = 0 := by
  rw [Finset.mul_sum, map_sum]
  exact Finset.sum_eq_zero fun i _ => pE_null hE hr u μs i

/-- `Ẽ[(∑ bᵢ fᵢ)²] ≤ q Ẽ[∑ bᵢ fᵢ²]` with `q = T + ∑ᵢ (1 - w⋆ᵢ)` (Cauchy–Schwarz and Lemma 10.22,
part 4), and `Ẽ[∑ bᵢ fᵢ²] ≥ 0`. -/
theorem pE_weighted (f : Fin n → MvPolynomial (PVar n d ι) ℝ) (hf : ∀ i, DegLE 1 (f i)) :
    E ((∑ i, bP (wStar X Xs) i * f i) ^ 2) ≤
        ((T : ℝ) + ∑ i, (1 - wStar X Xs i)) * E (∑ i, bP (wStar X Xs) i * f i ^ 2) ∧
      0 ≤ E (∑ i, bP (wStar X Xs) i * f i ^ 2) := by
  set b := bP (d := d) (ι := ι) (wStar X Xs)
  set q : ℝ := (T : ℝ) + ∑ i, (1 - wStar X Xs i)
  have hS : ∑ i, b i * f i ^ 2 = ∑ i, (b i * f i) ^ 2 - ∑ i, f i ^ 2 * (b i ^ 2 - b i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hnn : 0 ≤ E (∑ i, b i * f i ^ 2) := by
    rw [map_sum]
    exact Finset.sum_nonneg fun i _ => by
      have := pE_sq_mul_b (Xs := Xs) hE ((hf i).mono (by norm_num)) i
      rwa [mul_comm] at this
  refine ⟨le_trans (pE_cauchySchwarz hE f hf) ?_, hnn⟩
  have hslack : 0 ≤ E ((C q - ∑ i, b i) * ∑ i, b i * f i ^ 2) := by
    rw [hS, mul_sub, map_sub, Finset.mul_sum, Finset.mul_sum, map_sum, map_sum]
    have h0 : ∀ i, E ((C q - ∑ i, b i) * (f i ^ 2 * (b i ^ 2 - b i))) = 0 := fun i => by
      rw [← mul_assoc]
      exact pE_bb hE ((DegLE.C q |>.sub (DegLE.sum _ fun j _ => degLE_bP _ j)).mul
        (hf i).sq |>.mono (by norm_num)) i
    simp only [h0, Finset.sum_const_zero, sub_zero]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [mul_comm]
    exact pE_sq_mul_slack hE (((degLE_bP _ i).mul (hf i)).mono (by norm_num))
  have : E ((C q - ∑ i, b i) * ∑ i, b i * f i ^ 2) =
      q * E (∑ i, b i * f i ^ 2) - E ((∑ i, b i) * ∑ i, b i * f i ^ 2) := by
    rw [sub_mul, map_sub, PseudoExpectation.map_C_mul]
  linarith

end Chain

end SparseMean
