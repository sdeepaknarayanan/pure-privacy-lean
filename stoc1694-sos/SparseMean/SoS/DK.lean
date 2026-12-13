import SparseMean.SoS.Extension
import SparseMean.SoS.Derivation
import SparseMean.SoS.Family
import SparseMean.Main

/-!
# The paper's family of certifiable means

* `dkEncoding`: the encoding `𝒱_Y` of Section 10.2 (DKKPP22, Definition 38 with `t = 4`, plus the
  sum-of-squares multiplier of `k - ∑ zᵢ`), with (P1)–(P3).
* `paperFamily := sosFamily dkEncoding`: the certifiable means `𝓜_T(X)` of Definition 10.3.
* `theorem10_1_law_paper`: the ideal law of Theorem 10.1 for this family.
* Size: the nonzero equations are coefficients of monomials of degree at most `4`
  (`dkEqs_mem_monSet`), so there are at most `(2d + 1)⁴` of them (`card_monSet_le`), and
  `card_dkAux_le` bounds the number of auxiliary coefficients.
-/

open MvPolynomial SoS
open scoped BigOperators

noncomputable section

namespace SparseMean

/-- **The encoding `𝒱_Y`** of (10.4) used by the paper (Section 10.2), with its properties. -/
def dkEncoding (n d k : ℕ) (η : ℝ) : SparseEncoding n d k η where
  Aux := DKAux d k
  eqs := dkEqs n d k η
  deg_le := dkEqs_deg_le η
  extend y h := dk_extend y h
  extend_norm y c := dk_extend_norm y c
  derive u hu hs := dk_derive η u hu hs

/-- **The certifiable means of the paper** (Definition 10.3 with the encoding of Section 10.2). -/
def paperFamily : CertFamily := sosFamily dkEncoding

/-- Theorem 10.1 at law level for the paper's family of certifiable means, from Lemma 10.6 for
this family and Fact 6.26. -/
theorem theorem10_1_law_paper (hS : SparseSound paperFamily) (hR : SparseRIP) :
    Theorem10_1_Law paperFamily :=
  theorem10_1_law paperFamily hS hR

/-! ### Size of the encoding -/

variable {n d k : ℕ}

theorem card_monSet_le (t : ℕ) : (monSet d t).card ≤ (2 * d + 1) ^ t := by
  have := Finsupp.card_le_of_degree_le (monSet d t) (d := t) fun m hm => mem_monSet.1 hm
  simpa [Fintype.card_sum, two_mul] using this

theorem totalDegree_liftP_le (p : MvPolynomial (FVar d) ℝ) :
    (liftP n d k p).totalDegree ≤ p.totalDegree := by
  classical
  unfold totalDegree liftP
  exact Finset.sup_mono (support_map_subset _ _)

theorem totalDegree_linComb_le {t : ℕ} (coef : Mon d t → MvPolynomial (DKVar n d k) ℝ) :
    (linComb n d k coef).totalDegree ≤ t := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_monomial_le _ _).trans ?_
  have := mem_monSet.1 a.2
  rw [degree_eq_sum] at this
  exact this

theorem totalDegree_resPoly_le (η : ℝ) : (resPoly n d k η).totalDegree ≤ 4 := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_C]; omega) ?_)
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => ?_)
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (totalDegree_mul _ _).trans (by simp)
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
      refine (totalDegree_mul _ _).trans ?_
      have h1 := totalDegree_liftP_le (n := n) (k := k) (axPoly l)
      have h2 := totalDegree_linComb_le (n := n) (k := k)
        (fun a : Mon d (4 - (axPoly l).totalDegree) => auxV n d k (Sum.inl ⟨l, a⟩))
      have h3 := totalDegree_axPoly_le l
      unfold pPoly
      omega
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
      refine (totalDegree_pow _ _).trans ?_
      have := totalDegree_linComb_le (n := n) (k := k)
        (fun a : Mon d 2 => auxV n d k (Sum.inr (Sum.inl (j, a))))
      unfold qPoly
      omega
    · refine (totalDegree_mul _ _).trans ?_
      have h1 := totalDegree_liftP_le (n := n) (k := k) (gPoly d k)
      have h2 : (∑ j, q'Poly n d k j ^ 2).totalDegree ≤ 2 * qdeg' d k := by
        refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
        refine (totalDegree_pow _ _).trans ?_
        have := totalDegree_linComb_le (n := n) (k := k)
          (fun a : Mon d (qdeg' d k) => auxV n d k (Sum.inr (Sum.inr (j, a))))
        unfold q'Poly
        exact Nat.mul_le_mul_left 2 this
      have h3 := totalDegree_gPoly_le (d := d) k
      refine (add_le_add h1 h2).trans ?_
      unfold qdeg'
      omega

/-- Every nonzero equation of `𝒱_Y` is the coefficient of a monomial of degree at most `4`, so
`𝒱_Y` has at most `|monSet d 4| ≤ (2d + 1)⁴` nontrivial equations. -/
theorem dkEqs_mem_monSet (η : ℝ) {e : MvPolynomial (DKVar n d k) ℝ} (he : e ∈ dkEqs n d k η)
    (hne : e ≠ 0) : ∃ m ∈ monSet d 4, e = (resPoly n d k η).coeff m := by
  obtain ⟨m, rfl⟩ := he
  refine ⟨m, mem_monSet.2 ?_, rfl⟩
  by_contra h
  push Not at h
  exact hne (coeff_eq_zero_of_totalDegree_lt ((totalDegree_resPoly_le η).trans_lt h))

/-- The number of auxiliary coefficients:
`∑ₗ |Mon (4 - deg aₗ)| + |Mon 2|² + |Mon ((4 - deg g)/2)|²`, each `|Mon t| ≤ (2d + 1)^t`. -/
theorem card_dkAux_eq :
    Fintype.card (DKAux d k) = ∑ l : AxIdx d, (monSet d (4 - (axPoly l).totalDegree)).card +
      (monSet d 2).card ^ 2 + (monSet d (qdeg' d k)).card ^ 2 := by
  simp [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, sq, add_assoc]

/-- For `d ≥ 1` every equality axiom of `𝒜_k` has degree exactly `2` (`totalDegree_axPoly_le`
gives the upper bound). -/
theorem two_le_totalDegree_axPoly {d : ℕ} (hd : 1 ≤ d) (l : AxIdx d) : 2 ≤ (axPoly l).totalDegree := by
  classical
  rcases l with i | i | _
  · have h : (axPoly (Sum.inl i : AxIdx d)).coeff (Finsupp.single (Sum.inr i) 2) = 1 := by
      simp [axPoly, zX, coeff_X_pow, coeff_X, Finsupp.single_eq_single_iff]
    have := le_totalDegree (p := axPoly (Sum.inl i : AxIdx d)) (s := Finsupp.single (Sum.inr i) 2)
      (by rw [mem_support_iff, h]; norm_num)
    simpa using this
  · have h : (axPoly (Sum.inr (Sum.inl i) : AxIdx d)).coeff
        (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1) = 1 := by
      simp [axPoly, vX, zX, coeff_X]
    have := le_totalDegree (p := axPoly (Sum.inr (Sum.inl i) : AxIdx d))
      (s := Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1)
      (by rw [mem_support_iff, h]; norm_num)
    have e : (Finsupp.single (Sum.inl i : FVar d) 1 + Finsupp.single (Sum.inr i) 1).sum
        (fun _ e => e) = 2 := by
      rw [← degree_eq_sum, map_add]; simp
    exact (le_of_eq e.symm).trans this
  · have h : (axPoly (Sum.inr (Sum.inr ()) : AxIdx d)).coeff
        (Finsupp.single (Sum.inl ⟨0, hd⟩) 2) = 1 := by
      have h1 : (1 : MvPolynomial (FVar d) ℝ).coeff (Finsupp.single (Sum.inl ⟨0, hd⟩) 2) = 0 := by
        rw [← C_1, coeff_C, ite_eq_right_iff]; intro h
        exact absurd h.symm (Finsupp.single_ne_zero.2 two_ne_zero)
      simp [axPoly, vX, coeff_X_pow, Finsupp.single_eq_single_iff, h1]
    have := le_totalDegree (p := axPoly (Sum.inr (Sum.inr ()) : AxIdx d))
      (s := Finsupp.single (Sum.inl ⟨0, hd⟩) 2) (by rw [mem_support_iff, h]; norm_num)
    simpa using this

/-- **Size of `𝒱_Y`** (Section 10.2: `O(d⁴)` auxiliary coefficients): for `d ≥ 1`, at most
`(2d+1)³ + 2 (2d+1)⁴` auxiliary coefficients. -/
theorem card_dkAux_le (hd : 1 ≤ d) :
    Fintype.card (DKAux d k) ≤ (2 * d + 1) ^ 3 + (2 * d + 1) ^ 4 + (2 * d + 1) ^ 4 := by
  rw [card_dkAux_eq]
  have hb : 1 ≤ 2 * d + 1 := by omega
  have h1 : ∑ l : AxIdx d, (monSet d (4 - (axPoly l).totalDegree)).card ≤ (2 * d + 1) ^ 3 := by
    calc ∑ l : AxIdx d, (monSet d (4 - (axPoly l).totalDegree)).card
        ≤ ∑ _l : AxIdx d, (2 * d + 1) ^ 2 := Finset.sum_le_sum fun l _ =>
          (card_monSet_le _).trans (pow_le_pow_right₀ hb (by
            have := two_le_totalDegree_axPoly hd l; omega))
      _ = (2 * d + 1) ^ 3 := by
          simp [Finset.card_univ, Fintype.card_sum]; ring
  have h2 : (monSet d 2).card ^ 2 ≤ (2 * d + 1) ^ 4 := by
    calc (monSet d 2).card ^ 2 ≤ ((2 * d + 1) ^ 2) ^ 2 :=
          Nat.pow_le_pow_left (card_monSet_le 2) 2
      _ = (2 * d + 1) ^ 4 := by ring
  have h3 : (monSet d (qdeg' d k)).card ^ 2 ≤ (2 * d + 1) ^ 4 := by
    calc (monSet d (qdeg' d k)).card ^ 2 ≤ ((2 * d + 1) ^ 2) ^ 2 :=
          Nat.pow_le_pow_left ((card_monSet_le _).trans (pow_le_pow_right₀ hb (by
            unfold qdeg'; omega))) 2
      _ = (2 * d + 1) ^ 4 := by ring
  omega

end SparseMean
