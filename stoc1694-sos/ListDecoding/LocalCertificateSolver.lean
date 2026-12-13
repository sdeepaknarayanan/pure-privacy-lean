module

public import ListDecoding.ScoreGeometry
public import ListDecoding.AffineFeasibility

/-!
# Local certificates from the rational moment vector

The finite test basis contains every monomial up to the prescribed degree.
An operator-norm defect of an affine row adds the same scalar slack to every
test polynomial's coefficient norm squared.
-/

@[expose] public section

open SoS SoS.Solver MvPolynomial Finset Matrix

namespace ListDecoding

private theorem allBasis_length (n D : ℕ) (i : Fin (Mono.all n D).length) :
    ((Mono.all n D)[i.val]).length = n :=
  (Mono.mem_all.mp (List.getElem_mem i.isLt)).1

private theorem allBasis_injective (n D : ℕ) :
    Function.Injective (fun i : Fin (Mono.all n D).length => Mono.toFinsupp n (Mono.all n D)[i.val]) := by
  intro i j h
  apply Fin.ext
  apply ((Mono.nodup_all n D).getElem_inj_iff).mp
  exact Mono.toFinsupp_inj (allBasis_length n D i) (allBasis_length n D j) h

/-- Coefficient readout represents every polynomial of the test's maximum degree. -/
theorem allBasis_polynomial_eq {n D : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ D) :
    let m := fun i : Fin (Mono.all n D).length => Mono.toFinsupp n (Mono.all n D)[i.val]
    basisPolynomial m (fun i => p.coeff (m i)) = p := by
  classical
  let m := fun i : Fin (Mono.all n D).length => Mono.toFinsupp n (Mono.all n D)[i.val]
  have hsub : p.support ⊆ Finset.univ.image m := by
    intro a ha
    have hd : a.degree ≤ D := (le_totalDegree ha).trans hp
    have hsum : (List.ofFn a).sum ≤ D := by
      rw [List.sum_ofFn, ← Finsupp.degree_eq_sum]
      exact hd
    have hmem : List.ofFn a ∈ Mono.all n D := Mono.mem_all.mpr ⟨by simp, hsum⟩
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hmem
    apply Finset.mem_image.mpr
    refine ⟨⟨i, hi⟩, Finset.mem_univ _, ?_⟩
    change Mono.toFinsupp n (Mono.all n D)[i] = a
    rw [he]
    ext j
    simp [Mono.toFinsupp_apply, List.getD_eq_getElem?_getD]
  change basisPolynomial m (fun i => p.coeff (m i)) = p
  unfold basisPolynomial
  simp only [C_mul_monomial, mul_one]
  have hsum : (∑ a ∈ Finset.univ.image m, monomial a (p.coeff a)) =
      ∑ i, monomial (m i) (p.coeff (m i)) :=
    Finset.sum_image (allBasis_injective n D).injOn
  rw [← hsum]
  calc
    _ = ∑ a ∈ p.support, monomial a (p.coeff a) := by
      symm
      apply Finset.sum_subset hsub
      intro a _ ha
      rw [notMem_support_iff.mp ha, monomial_zero]
    _ = _ := (p.as_sum).symm

/-- One computed localizing row yields the corresponding A.52 local inequality. -/
theorem localizingProgram_lower {n D : ℕ} (g : RawPoly) (slack : ℚ) (δ : ℝ)
    (y : Fin (momentDimension n D) → ℝ)
    (hrow : ∀ x : Fin (testDimension n D g) → ℝ,
      -(δ * ∑ i, (x i) ^ 2) ≤ x ⬝ᵥ ((evalAffineBlock (localizingProgram n D g slack) y) *ᵥ x)) :
    LocalCertificate (normalizedMomentMap n D y) D (g.toPoly n) ((slack : ℝ) + δ) := by
  intro p hp
  let degree := (D - SoS.Solver.Poly.degree n g) / 2
  have hdeg : p.totalDegree ≤ degree := by
    unfold degree
    rw [SoS.Solver.Poly.degree_eq_totalDegree]
    omega
  let m := fun i : Fin (testDimension n D g) => Mono.toFinsupp n (testExponent n D g i)
  let x := fun i => p.coeff (m i)
  have hrepr : basisPolynomial m x = p := allBasis_polynomial_eq p hdeg
  have hinj : Function.Injective m := allBasis_injective n degree
  have hnorm := coeffNorm_basisPolynomial m hinj x
  rw [hrepr] at hnorm
  have h := hrow x
  have he :
      evalAffineBlock (localizingProgram n D g slack) y =
        localizingMatrix m (normalizedMomentMap n D y) (g.toPoly n) + (slack : ℝ) • 1 :=
    localizingProgram_correct n D g slack y
  rw [he, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, localizingMatrix_form,
    hrepr] at h
  have hsq : x ⬝ᵥ x = ∑ i, (x i) ^ 2 := by simp [dotProduct, pow_two]
  rw [hsq, ← hnorm, smul_eq_mul] at h
  nlinarith only [h]

theorem normalizedMomentMap_one (n D : ℕ) (y : Fin (momentDimension n D) → ℝ) :
    normalizedMomentMap n D y 1 = 1 := by
  have hn (r : Fin (momentDimension n D)) : Mono.toFinsupp n (momentExponents n D)[r.val] ≠ 0 := by
    have hm := List.getElem_mem (l := momentExponents n D) r.isLt
    have hlen := (Mono.mem_all.mp (List.mem_filter.mp hm).1).1
    intro he
    have h0 : Mono.toFinsupp n (List.replicate n 0) = 0 := by
      ext i
      simp
    have he' := Mono.toFinsupp_inj hlen (by simp) (he.trans h0.symm)
    simpa [he'] using (List.mem_filter.mp hm).2
  simp only [normalizedMomentMap, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    MvPolynomial.lcoeff_apply, coeff_one, ite_true, smul_eq_mul]
  simp [fun i => Ne.symm (hn i)]

/-- The nonconstant degree-bounded monomials are read in exactly the solver's order. -/
noncomputable def momentIndex (n D : ℕ) (r : Fin (momentDimension n D)) : Fin n →₀ ℕ :=
  Mono.toFinsupp n (momentExponents n D)[r.val]

theorem momentIndex_nonzero {n D : ℕ} (r : Fin (momentDimension n D)) : momentIndex n D r ≠ 0 := by
  have hm := List.getElem_mem (l := momentExponents n D) r.isLt
  have hlen := (Mono.mem_all.mp (List.mem_filter.mp hm).1).1
  intro he
  have h0 : Mono.toFinsupp n (List.replicate n 0) = 0 := by
    ext i
    simp
  have he' := Mono.toFinsupp_inj hlen (by simp) (he.trans h0.symm)
  simpa [he'] using (List.mem_filter.mp hm).2

theorem momentIndex_injective (n D : ℕ) : Function.Injective (momentIndex n D) := by
  have hnodup : (momentExponents n D).Nodup := (Mono.nodup_all n D).filter _
  intro i j h
  have hi := (Mono.mem_all.mp (List.mem_filter.mp
    (List.getElem_mem (l := momentExponents n D) i.isLt)).1).1
  have hj := (Mono.mem_all.mp (List.mem_filter.mp
    (List.getElem_mem (l := momentExponents n D) j.isLt)).1).1
  apply Fin.ext
  exact hnodup.getElem_inj_iff.mp (Mono.toFinsupp_inj hi hj h)

theorem momentIndex_exists {n D : ℕ} {m : Fin n →₀ ℕ} (hm : m ≠ 0) (hd : m.degree ≤ D) :
    ∃ r : Fin (momentDimension n D), momentIndex n D r = m := by
  have hsum : (List.ofFn m).sum ≤ D := by
    rw [List.sum_ofFn, ← Finsupp.degree_eq_sum]
    exact hd
  have hneq : List.ofFn m ≠ List.replicate n 0 := by
    intro h
    apply hm
    ext i
    have he := congrArg (fun l : List ℕ => l.getD i.val 0) h
    simpa [List.getD_eq_getElem?_getD] using he
  have hmem : List.ofFn m ∈ momentExponents n D := by
    unfold momentExponents
    apply List.mem_filter.mpr
    exact ⟨Mono.mem_all.mpr ⟨by simp, hsum⟩, by simpa using hneq⟩
  obtain ⟨i, hi, hi'⟩ := List.mem_iff_getElem.mp hmem
  refine ⟨⟨i, hi⟩, ?_⟩
  unfold momentIndex
  rw [hi']
  ext j
  simp [Mono.toFinsupp_apply, List.getD_eq_getElem?_getD]

theorem normalizedMomentMap_moment (n D : ℕ) (y : Fin (momentDimension n D) → ℝ)
    (r : Fin (momentDimension n D)) :
    normalizedMomentMap n D y (monomial (momentIndex n D r) 1) = y r := by
  classical
  have hi (j : Fin (momentDimension n D)) :
      Mono.toFinsupp n (momentExponents n D)[j.val] = momentIndex n D j := rfl
  simp only [normalizedMomentMap, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    MvPolynomial.lcoeff_apply, hi, coeff_monomial, smul_eq_mul]
  rw [ite_eq_right (momentIndex_nonzero r), zero_add, Finset.sum_eq_single r]
  · simp
  · intro j _ hj
    rw [ite_eq_right (fun h => hj ((momentIndex_injective n D h).symm)), mul_zero]
  · simp

/-- Reading a normalized real functional on the finite monomial list faithfully
represents its action on every polynomial of the analysis degree. -/
theorem normalizedMomentMap_read {n D : ℕ}
    (L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) (h1 : L 1 = 1)
    (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree ≤ D) :
    normalizedMomentMap n D (fun r => L (monomial (momentIndex n D r) 1)) p = L p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have he : monomial a (p.coeff a) = C (p.coeff a) * monomial a 1 := by
    rw [C_mul_monomial, mul_one]
  rw [he, C_mul', map_smul, map_smul]
  congr 1
  by_cases haz : a = 0
  · subst a
    simp [monomial_zero', normalizedMomentMap_one, h1]
  · obtain ⟨i, rfl⟩ := momentIndex_exists haz ((le_totalDegree ha).trans hp)
    exact normalizedMomentMap_moment n D _ i

end ListDecoding
