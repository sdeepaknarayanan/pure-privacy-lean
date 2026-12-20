import SparseMean.SoS.Encoding
import SparseMean.Basic

/-!
# (P2) for the encoding: the degree-`2` consequence at a fixed sparse direction

The analogue of DKKPP22, Fact 40, for the extended system. Fix a `k`-sparse unit vector `u` and
the point `f = (u, 𝟙_{supp u})` of the free variables, which satisfies the axioms of `𝒜_k`.
Evaluating `b = (b - h) + h` at `f` gives
`1 + η log(1/η) - uᵀ Σ_Y u = ∑ₘ f^m (b - h)ₘ + ∑ⱼ qⱼ(f)² + g(f) ∑ⱼ q'ⱼ(f)²`:
the first sum is a combination of the equations `𝒱_Y` with constant multipliers, the `qⱼ(f)`,
`q'ⱼ(f)` are linear in the auxiliaries, and `g(f) = k - |supp u| ≥ 0`.
-/

open MvPolynomial SoS
open scoped BigOperators

noncomputable section

namespace SparseMean

variable {n d k : ℕ}

/-- The point `(u, 𝟙_{supp u})` of the free variables. -/
def fPoint (u : Vec d) : FVar d → ℝ := Sum.elim (fun i => u i) (fun i => if u i = 0 then 0 else 1)

theorem eval_axPoly_fPoint {u : Vec d} (hu : ‖u‖ = 1) (l : AxIdx d) :
    eval (fPoint u) (axPoly l) = 0 := by
  rcases l with i | i | _
  · simp only [axPoly, zX, map_sub, map_pow, eval_X, fPoint, Sum.elim_inr]
    split_ifs <;> norm_num
  · simp only [axPoly, vX, zX, map_sub, map_mul, eval_X, fPoint, Sum.elim_inl, Sum.elim_inr]
    split_ifs with h <;> simp [h]
  · simp only [axPoly, vX, map_sub, map_sum, map_pow, eval_X, fPoint, Sum.elim_inl, map_one]
    have := norm_sq_eq_sum u
    rw [hu] at this
    linarith

theorem eval_gPoly_fPoint_nonneg {u : Vec d} (hs : IsSparse k u) :
    0 ≤ eval (fPoint u) (gPoly d k) := by
  classical
  simp only [gPoly, zX, map_sub, map_sum, eval_C, eval_X, fPoint, Sum.elim_inr]
  have : ∑ i, (if u i = 0 then (0 : ℝ) else 1) = (supp u).card := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp [supp]
  rw [this]
  have : ((supp u).card : ℝ) ≤ k := by exact_mod_cast hs
  linarith

variable (n k) in
/-- Evaluation of the free variables at `(u, 𝟙_{supp u})`, keeping the coefficients. -/
def evF (u : Vec d) : DKRing n d k →+* MvPolynomial (DKVar n d k) ℝ :=
  eval fun i => C (fPoint u i)

theorem evF_liftP (u : Vec d) (p : MvPolynomial (FVar d) ℝ) :
    evF n k u (liftP n d k p) = C (eval (fPoint u) p) := by
  rw [evF, liftP, eval_map, eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]
  rfl

theorem evF_monomial (u : Vec d) (a : FVar d →₀ ℕ) :
    evF n k u (monomial a 1) = C (eval (fPoint u) (monomial a 1)) := by
  have : (monomial a 1 : DKRing n d k) = liftP n d k (monomial a 1) := by
    simp [liftP, map_monomial]
  rw [this, evF_liftP]

theorem totalDegree_evF_linComb_le (u : Vec d) {t : ℕ} (x : Mon d t → DKAux d k) :
    (evF n k u (linComb n d k fun a => auxV n d k (x a))).totalDegree ≤ 1 := by
  simp only [linComb, map_sum, map_mul, evF_monomial]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  simp [evF, auxV]

theorem evF_bPoly (u : Vec d) (η : ℝ) :
    evF n k u (bPoly n d k η) = targetPoly (ι := DKAux d k) η u := by
  have h1 : evF n k u (C (C (1 + η * Real.log (1 / η)))) = C (1 + η * Real.log (1 / η)) :=
    eval_C _
  have h2 : ∀ a b : Fin d, evF n k u (C (covV (n := n) (ι := DKAux d k) a b) *
      (X (Sum.inl a) * X (Sum.inl b))) = C (u a * u b) * covV a b := by
    intro a b
    rw [map_mul, map_mul, evF, eval_C, eval_X, eval_X]
    simp only [fPoint, Sum.elim_inl, C_mul]
    ring
  rw [bPoly, targetPoly, map_sub, h1, map_sum]
  simp only [map_sum, h2]

theorem evF_resPoly (u : Vec d) (η : ℝ) :
    evF n k u (resPoly n d k η) = ∑ m ∈ (resPoly n d k η).support,
      C (∏ i ∈ m.support, fPoint u i ^ m i) * (resPoly n d k η).coeff m := by
  rw [evF, eval_eq]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_comm, map_prod]
  simp [map_pow]

/-- **(P2)**: for every `k`-sparse unit vector `u`, `𝒱_Y` proves
`uᵀ Σ_Y u ≤ 1 + η log(1/η)` with a sum-of-squares proof of degree `2`. -/
theorem dk_derive (η : ℝ) (u : Vec d) (hu : ‖u‖ = 1) (hs : IsSparse k u) :
    ∃ Z : ℝ, Derives ⟨∅, dkEqs n d k η⟩ 2 0 Z (targetPoly η u) := by
  set ev := evF n k u
  set G := eval (fPoint u) (gPoly d k)
  have hG : 0 ≤ G := eval_gPoly_fPoint_nonneg hs
  set sq := ∑ j, ev (qPoly n d k j) ^ 2 + C G * ∑ j, ev (q'Poly n d k j) ^ 2
  have key : targetPoly η u = ev (resPoly n d k η) + sq := by
    rw [← evF_bPoly (n := n) (k := k) u η]
    have : bPoly n d k η = resPoly n d k η + hPoly n d k := by rw [resPoly]; ring
    rw [this, map_add]
    congr 1
    simp only [hPoly, map_add, map_sum, map_mul, map_pow, evF_liftP,
      eval_axPoly_fPoint hu, map_zero, zero_mul, Finset.sum_const_zero, zero_add]
    rfl
  -- the combination of the equations
  have D1 : Derives (⟨∅, dkEqs n d k η⟩ : System (DKVar n d k)) 2 0
      (∑ m ∈ (resPoly n d k η).support,
        coeffNorm1 (C (∏ i ∈ m.support, fPoint u i ^ m i) : MvPolynomial (DKVar n d k) ℝ) *
          coeffNorm1 ((resPoly n d k η).coeff m))
      (ev (resPoly n d k η)) := by
    rw [evF_resPoly]
    refine Derives.sum _ fun m _ => Derives.ideal (show _ ∈ dkEqs n d k η from ⟨m, rfl⟩) _ ?_
    rw [totalDegree_C, zero_add]
    exact coeffDegLE_resPoly η m
  -- the squares
  have hsq : IsSumSq sq :=
    (IsSumSq.sum_sq _ _).add (isSumSq_C_mul hG (IsSumSq.sum_sq _ _))
  have hdeg_sq : ∀ {t : ℕ} (x : Mon d t → DKAux d k),
      (ev (linComb n d k fun a => auxV n d k (x a)) ^ 2).totalDegree ≤ 2 := fun x =>
    (totalDegree_pow _ 2).trans ((Nat.mul_le_mul_left 2
      (totalDegree_evF_linComb_le (n := n) (k := k) u x)).trans (by norm_num))
  have hsqdeg : sq.totalDegree ≤ 2 := by
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => hdeg_sq _)
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => hdeg_sq _)
  have D2 := Derives.of_isSumSq (⟨∅, dkEqs n d k η⟩ : System (DKVar n d k)) (q := 0) hsq hsqdeg
    le_rfl
  exact ⟨_, (D1.add D2).congr key.symm⟩

end SparseMean
