module

public import SumOfSquares.PseudoExpectation

/-!
# Zeroing a selection variable in a certificate

Substituting zero for a variable deletes all monomials which contain that variable.
It contracts both the test-polynomial coefficient norm and the moment-vector norm,
which is the algebraic step used in the sensitivity proof of the certificate scores.
-/

@[expose] public section

open MvPolynomial SoS Finset

namespace ListDecoding

/-- Substitution by zero at one variable, acting identically on all others. -/
noncomputable def zeroAt {σ : Type*} [DecidableEq σ] (j : σ) :
    MvPolynomial σ ℝ →ₐ[ℝ] MvPolynomial σ ℝ :=
  aeval (fun i => if i = j then 0 else X i)

@[simp] theorem zeroAt_X_same {σ : Type*} [DecidableEq σ] (j : σ) :
    zeroAt j (X j) = 0 := by simp [zeroAt]

theorem zeroAt_X_other {σ : Type*} [DecidableEq σ] {i j : σ} (h : i ≠ j) :
    zeroAt j (X i) = X i := by simp [zeroAt, h]

theorem zeroAt_monomial {σ : Type*} [DecidableEq σ] (j : σ)
    (m : σ →₀ ℕ) (c : ℝ) :
    zeroAt j (monomial m c) = if m j = 0 then monomial m c else 0 := by
  by_cases hz : m j = 0
  · rw [ite_eq_left hz, zeroAt, aeval_monomial, MvPolynomial.monomial_eq]
    simp only [algebraMap_eq, Finsupp.prod]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    have hij : i ≠ j := by
      intro h
      subst i
      exact Finsupp.mem_support_iff.mp hi hz
    simp [hij]
  · rw [ite_eq_right hz, zeroAt, aeval_monomial]
    unfold Finsupp.prod
    rw [Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hz), mul_zero]
    simp [zero_pow (Nat.pos_of_ne_zero hz).ne']

theorem coeff_zeroAt {σ : Type*} [DecidableEq σ] (j : σ) (m : σ →₀ ℕ)
    (f : MvPolynomial σ ℝ) :
    (zeroAt j f).coeff m = if m j = 0 then f.coeff m else 0 := by
  induction f using MvPolynomial.induction_on' with
  | monomial n c =>
    by_cases h : n = m
    · subst n
      by_cases h' : m j = 0 <;> simp [zeroAt_monomial, h']
    · by_cases hn : n j = 0 <;> by_cases hm : m j = 0 <;>
        simp [zeroAt_monomial, hn, hm, coeff_monomial, h]
  | add f g hf hg =>
    rw [map_add]
    change (zeroAt j f).coeff m + (zeroAt j g).coeff m =
      (if m j = 0 then f.coeff m + g.coeff m else 0)
    rw [hf, hg]
    split <;> simp

theorem zeroAt_support {σ : Type*} [DecidableEq σ] (j : σ) (f : MvPolynomial σ ℝ) :
    (zeroAt j f).support ⊆ f.support := by
  intro m hm
  rw [mem_support_iff, coeff_zeroAt] at hm
  split at hm
  · exact mem_support_iff.mpr hm
  · exact (hm rfl).elim

theorem zeroAt_totalDegree_le {σ : Type*} [DecidableEq σ] (j : σ)
    (f : MvPolynomial σ ℝ) : (zeroAt j f).totalDegree ≤ f.totalDegree :=
  totalDegree_le_of_support_subset (zeroAt_support j f)

theorem zeroAt_coeffNorm_le {σ : Type*} [DecidableEq σ] (j : σ)
    (f : MvPolynomial σ ℝ) : coeffNorm (zeroAt j f) ≤ coeffNorm f := by
  rw [coeffNorm_eq_of_support_subset (zeroAt_support j f)]
  unfold coeffNorm
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum fun m _ => by
    rw [coeff_zeroAt]
    split <;> simp [sq_nonneg]

/-- The new moment vector has all the old coordinates except the deleted monomials. -/
theorem zeroAt_moment_norm_le {σ : Type*} [DecidableEq σ] (j : σ)
    (m : Finset (σ →₀ ℕ)) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    (∑ a ∈ m, L (zeroAt j (monomial a 1)) ^ 2) ≤ ∑ a ∈ m, L (monomial a 1) ^ 2 := by
  apply Finset.sum_le_sum
  intro a _
  rw [zeroAt_monomial]
  split <;> simp [sq_nonneg]


/-- A local matrix condition in A.52, written as a lower bound for every test polynomial.
The quadratic coefficient norm makes the condition homogeneous in the test. -/
def LocalCertificate {σ : Type*} (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (D : ℕ) (g : MvPolynomial σ ℝ) (slack : ℝ) : Prop :=
  ∀ h : MvPolynomial σ ℝ, g.totalDegree + 2 * h.totalDegree ≤ D →
    -(slack * coeffNorm h ^ 2) ≤ L (g * h ^ 2)

private theorem localCertificate_value_after_zeroAt {σ : Type*} [DecidableEq σ]
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {D : ℕ} {j : σ}
    {g h : MvPolynomial σ ℝ} {slack : ℝ} (hs : 0 ≤ slack)
    (cert : LocalCertificate L D g slack) (hdeg : g.totalDegree + 2 * h.totalDegree ≤ D) :
    -(slack * coeffNorm h ^ 2) ≤ L (g * (zeroAt j h) ^ 2) := by
  have hh := zeroAt_totalDegree_le j h
  have hp := cert (zeroAt j h) (by omega)
  have hn := pow_le_pow_left₀ (coeffNorm_nonneg _) (zeroAt_coeffNorm_le j h) 2
  linarith [mul_le_mul_of_nonneg_left hn hs]

/-- A matrix constraint that is independent of the removed variable inherits the same slack. -/
theorem LocalCertificate.zeroAt {σ : Type*} [DecidableEq σ]
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {D : ℕ} {j : σ} {g g' : MvPolynomial σ ℝ}
    {slack : ℝ} (cert : LocalCertificate L D g slack) (hs : 0 ≤ slack)
    (hsub : ListDecoding.zeroAt j g' = g) (hdeg : g.totalDegree ≤ g'.totalDegree) :
    LocalCertificate (L.comp (ListDecoding.zeroAt j).toLinearMap) D g' slack := by
  intro h hh
  change _ ≤ L (ListDecoding.zeroAt j (g' * h ^ 2))
  rw [map_mul, map_pow, hsub]
  exact localCertificate_value_after_zeroAt hs cert (by omega)

/-- A cardinality row after zeroing a weight is the old row plus one selection row.
The old slack and the selection slack add. -/
theorem LocalCertificate.zeroAt_add {σ : Type*} [DecidableEq σ]
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {D : ℕ} {j : σ}
    {g₁ g₂ g' : MvPolynomial σ ℝ} {s₁ s₂ : ℝ}
    (h₁ : LocalCertificate L D g₁ s₁) (h₂ : LocalCertificate L D g₂ s₂)
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hsub : ListDecoding.zeroAt j g' = g₁ + g₂)
    (hd₁ : g₁.totalDegree ≤ g'.totalDegree) (hd₂ : g₂.totalDegree ≤ g'.totalDegree) :
    LocalCertificate (L.comp (ListDecoding.zeroAt j).toLinearMap) D g' (s₁ + s₂) := by
  intro h hh
  change _ ≤ L (ListDecoding.zeroAt j (g' * h ^ 2))
  rw [map_mul, map_pow, hsub, add_mul g₁ g₂ _, map_add]
  have ha := localCertificate_value_after_zeroAt (j := j) hs₁ h₁
    (by omega : g₁.totalDegree + 2 * h.totalDegree ≤ D)
  have hb := localCertificate_value_after_zeroAt (j := j) hs₂ h₂
    (by omega : g₂.totalDegree + 2 * h.totalDegree ≤ D)
  linarith

theorem LocalCertificate.zeroAt_vanishes {σ : Type*} [DecidableEq σ]
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {D : ℕ} {j : σ} {g : MvPolynomial σ ℝ} {s : ℝ}
    (h : ListDecoding.zeroAt j g = 0) (hs : 0 ≤ s) :
    LocalCertificate (L.comp (ListDecoding.zeroAt j).toLinearMap) D g s := by
  intro q _
  change _ ≤ L (ListDecoding.zeroAt j (g * q ^ 2))
  rw [map_mul, h, zero_mul, map_zero]
  exact neg_nonpos.mpr (mul_nonneg hs (sq_nonneg _))

end ListDecoding
