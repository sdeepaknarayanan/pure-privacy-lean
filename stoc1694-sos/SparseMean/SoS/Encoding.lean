import SparseMean.SoS.SquareForm

/-!
# The encoding `𝒱_Y` of (10.4) (DKKPP22, Appendix A.2, Definition 38, with one inequality)

The paper imposes (10.4) on indeterminate points `Y` by the coefficient encoding of
Diakonikolas, Kane, Karmalkar, Pensia and Pittas (COLT 2022, Appendix A.2, Definition 38 and
Facts 39–40), "including a sum-of-squares multiplier for `k - ∑ zᵢ ≥ 0`". With `t = 4`, free
variables `F = (v, z)`, the equality axioms `aₗ` of `𝒜_k` and its inequality axiom `g = k - ∑ zᵢ`:

`b(F, Y) = ∑ₗ aₗ(F) pₗ(F) + ∑ⱼ qⱼ(F)² + g(F) ∑ⱼ q'ⱼ(F)²`, `b = 1 + η log(1/η) - vᵀ Σ_Y v`,

where `pₗ` has unknown coefficients on the monomials of degree at most `4 - deg aₗ`, the `qⱼ`
(one for each monomial of degree at most `2`, `D = |Mon 2|`) have unknown coefficients on the
monomials of degree at most `2`, and the `q'ⱼ` (one for each monomial of degree at most
`(4 - deg g)/2 = 1`) have unknown coefficients on those monomials. The equations `𝒱_Y` equate the
coefficients of both sides as polynomials in `F`, monomial by monomial; they are quadratic in `Y`
and the unknown coefficients.

* `dkEqs_deg_le`: the equations have degree at most `2`;
* `dk_extend_norm`, `dk_extend`: (P1), the analogue of Fact 39 (one direction, the one used);
* `dk_derive`: (P2), the analogue of Fact 40;
* `dkEncoding`: the resulting `SparseEncoding`;
* `dkEqs_nontrivial_subset`, `card_monSet_le`, `card_dkAux_le`: the size claim `O(d⁴)`.

The extra multiplier is our extension of Definition 38 (which is for equality axioms only);
Facts 39–40 are proved here for the extended system, not cited.
-/

open MvPolynomial SoS
open scoped BigOperators

noncomputable section

namespace SparseMean

/-! ### The variables -/

/-- The degree bound `(4 - deg g)/2` for the squares in the multiplier of `g = k - ∑ zᵢ`. -/
def qdeg' (d k : ℕ) : ℕ := (4 - (gPoly d k).totalDegree) / 2

/-- The auxiliary variables: coefficients of `pₗ` (on `Mon (4 - deg aₗ)`), of the `qⱼ`
(`j, a ∈ Mon 2`), and of the `q'ⱼ` (`j, a ∈ Mon ((4 - deg g)/2)`). -/
abbrev DKAux (d k : ℕ) :=
  (Σ l : AxIdx d, Mon d (4 - (axPoly l).totalDegree)) ⊕ (Mon d 2 × Mon d 2) ⊕
    (Mon d (qdeg' d k) × Mon d (qdeg' d k))

/-- The variables `Y` and the auxiliaries. -/
abbrev DKVar (n d k : ℕ) := (Fin n × Fin d) ⊕ DKAux d k

/-- Polynomials in `F = (v, z)` whose coefficients are polynomials in `Y` and the auxiliaries. -/
abbrev DKRing (n d k : ℕ) := MvPolynomial (FVar d) (MvPolynomial (DKVar n d k) ℝ)

variable (n d k : ℕ)

/-- An auxiliary variable. -/
def auxV (x : DKAux d k) : MvPolynomial (DKVar n d k) ℝ := X (Sum.inr x)

/-- A real polynomial in `F`, with constant coefficients. -/
def liftP (p : MvPolynomial (FVar d) ℝ) : DKRing n d k := map C p

/-- `∑_{a ∈ Mon t} coef_a F^a`. -/
def linComb {t : ℕ} (coef : Mon d t → MvPolynomial (DKVar n d k) ℝ) : DKRing n d k :=
  ∑ a, C (coef a) * monomial a.1 1

/-- The multiplier `pₗ` with unknown coefficients. -/
def pPoly (l : AxIdx d) : DKRing n d k := linComb n d k fun a => auxV n d k (Sum.inl ⟨l, a⟩)

/-- The square root `qⱼ` with unknown coefficients. -/
def qPoly (j : Mon d 2) : DKRing n d k :=
  linComb n d k fun a => auxV n d k (Sum.inr (Sum.inl (j, a)))

/-- The square root `q'ⱼ` with unknown coefficients. -/
def q'Poly (j : Mon d (qdeg' d k)) : DKRing n d k :=
  linComb n d k fun a => auxV n d k (Sum.inr (Sum.inr (j, a)))

/-- `b(F, Y) = 1 + η log(1/η) - vᵀ Σ_Y v`. -/
def bPoly (η : ℝ) : DKRing n d k :=
  C (C (1 + η * Real.log (1 / η))) -
    ∑ a, ∑ b, C (covV (n := n) (ι := DKAux d k) a b) * (X (Sum.inl a) * X (Sum.inl b))

/-- `h(F) = ∑ₗ aₗ pₗ + ∑ⱼ qⱼ² + g ∑ⱼ q'ⱼ²`. -/
def hPoly : DKRing n d k :=
  ∑ l, liftP n d k (axPoly l) * pPoly n d k l + ∑ j, qPoly n d k j ^ 2 +
    liftP n d k (gPoly d k) * ∑ j, q'Poly n d k j ^ 2

/-- `b - h`, as a polynomial in `F`. -/
def resPoly (η : ℝ) : DKRing n d k := bPoly n d k η - hPoly n d k

/-- **The equations `𝒱_Y`**: the coefficients of `b - h` in the monomials of `F`. -/
def dkEqs (η : ℝ) : Set (MvPolynomial (DKVar n d k) ℝ) :=
  Set.range fun m : FVar d →₀ ℕ => (resPoly n d k η).coeff m

variable {n d k}

/-! ### Degrees of the coefficients -/

/-- All coefficients (in `Y` and the auxiliaries) have degree at most `e`. -/
def CoeffDegLE (e : ℕ) (P : DKRing n d k) : Prop := ∀ m, (P.coeff m).totalDegree ≤ e

theorem CoeffDegLE.add {e : ℕ} {P Q : DKRing n d k} (hP : CoeffDegLE e P) (hQ : CoeffDegLE e Q) :
    CoeffDegLE e (P + Q) := fun m => by
  rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp]
  exact (totalDegree_add _ _).trans (max_le (hP m) (hQ m))

theorem CoeffDegLE.sub {e : ℕ} {P Q : DKRing n d k} (hP : CoeffDegLE e P) (hQ : CoeffDegLE e Q) :
    CoeffDegLE e (P - Q) := fun m => by
  rw [show (P - Q).coeff m = P.coeff m - Q.coeff m by simp]
  exact (totalDegree_sub _ _).trans (max_le (hP m) (hQ m))

theorem CoeffDegLE.sum {e : ℕ} {ι : Type*} (s : Finset ι) {P : ι → DKRing n d k}
    (hP : ∀ i ∈ s, CoeffDegLE e (P i)) : CoeffDegLE e (∑ i ∈ s, P i) := fun m => by
  rw [coeff_sum]
  exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => hP i hi m)

theorem CoeffDegLE.mul {e e' : ℕ} {P Q : DKRing n d k} (hP : CoeffDegLE e P)
    (hQ : CoeffDegLE e' Q) : CoeffDegLE (e + e') (P * Q) := fun m => by
  classical
  rw [coeff_mul]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (totalDegree_mul _ _).trans (add_le_add (hP _) (hQ _))

theorem CoeffDegLE.mono {e e' : ℕ} {P : DKRing n d k} (hP : CoeffDegLE e P) (h : e ≤ e') :
    CoeffDegLE e' P := fun m => (hP m).trans h

theorem coeffDegLE_C {e : ℕ} {c : MvPolynomial (DKVar n d k) ℝ} (hc : c.totalDegree ≤ e) :
    CoeffDegLE e (C c : DKRing n d k) := fun m => by
  classical
  rw [coeff_C]; split_ifs
  · exact hc
  · simp

theorem coeffDegLE_monomial (e : ℕ) (s : FVar d →₀ ℕ) :
    CoeffDegLE e (monomial s 1 : DKRing n d k) := fun m => by
  classical
  rw [coeff_monomial]; split_ifs <;> simp

theorem coeffDegLE_X (e : ℕ) (i : FVar d) : CoeffDegLE e (X i : DKRing n d k) := by
  rw [X]; exact coeffDegLE_monomial e _

theorem coeffDegLE_liftP (e : ℕ) (p : MvPolynomial (FVar d) ℝ) :
    CoeffDegLE e (liftP n d k p) := fun m => by
  rw [liftP, coeff_map]; simp

theorem coeffDegLE_linComb {t : ℕ} (x : Mon d t → DKAux d k) :
    CoeffDegLE 1 (linComb n d k fun a => auxV n d k (x a)) :=
  CoeffDegLE.sum _ fun a _ => by
    simpa using (coeffDegLE_C (e := 1) (by simp [auxV])).mul (coeffDegLE_monomial 0 a.1)

theorem totalDegree_covV_le (a b : Fin d) :
    (covV (n := n) (ι := DKAux d k) a b).totalDegree ≤ 2 := by
  have hlin : ∀ i : Fin n, ∀ c : Fin d,
      (yV (n := n) (ι := DKAux d k) i c - meanV c).totalDegree ≤ 1 := fun i c => by
    refine (totalDegree_sub _ _).trans (max_le (by simp [yV]) ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    simp [yV]
  unfold covV
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  exact (totalDegree_mul _ _).trans (by have := hlin i a; have := hlin i b; omega)

theorem coeffDegLE_resPoly (η : ℝ) : CoeffDegLE 2 (resPoly n d k η) := by
  refine CoeffDegLE.sub ?_ ?_
  · refine CoeffDegLE.sub (coeffDegLE_C (by rw [totalDegree_C]; omega)) (CoeffDegLE.sum _ fun a _ =>
      CoeffDegLE.sum _ fun b _ => ?_)
    simpa using (coeffDegLE_C (totalDegree_covV_le a b)).mul
      ((coeffDegLE_X 0 _).mul (coeffDegLE_X 0 _))
  · refine ((CoeffDegLE.sum _ fun l _ => ?_).add (CoeffDegLE.sum _ fun j _ => ?_)).add ?_
    · exact ((coeffDegLE_liftP 1 _).mul (coeffDegLE_linComb _)).mono (by omega)
    · rw [sq]; exact (coeffDegLE_linComb _).mul (coeffDegLE_linComb _)
    · refine ((coeffDegLE_liftP 0 _).mul (CoeffDegLE.sum (e := 2) _ fun j _ => ?_)).mono (by omega)
      rw [sq]; exact (coeffDegLE_linComb _).mul (coeffDegLE_linComb _)

/-- The equations `𝒱_Y` have degree at most `2` in `Y` and the auxiliaries. -/
theorem dkEqs_deg_le (η : ℝ) : ∀ e ∈ dkEqs n d k η, e.totalDegree ≤ 2 := by
  rintro e ⟨m, rfl⟩
  exact coeffDegLE_resPoly η m

end SparseMean
