module

public import ListDecoding.LocalCertificateSolver

/-!
# The exact affine localizer criterion
-/

@[expose] public section

open SoS SoS.Solver MvPolynomial Matrix Finset

namespace ListDecoding

theorem localizingProgram_of_localCertificate {n D : ℕ} (g : RawPoly) (s : ℚ)
    (y : Fin (momentDimension n D) → ℝ) (hg : (g.toPoly n).totalDegree ≤ D)
    (h : LocalCertificate (normalizedMomentMap n D y) D (g.toPoly n) (s : ℝ)) :
    (evalAffineBlock (localizingProgram n D g s) y).PosSemidef := by
  classical
  let d := (D - SoS.Solver.Poly.degree n g) / 2
  let m (i : Fin (testDimension n D g)) := Mono.toFinsupp n (testExponent n D g i)
  have hm (i : Fin (testDimension n D g)) : (m i).degree ≤ d := by
    have hmi := Mono.mem_all.mp (List.getElem_mem (l := Mono.all n d) i.isLt)
    change (Mono.toFinsupp n (Mono.all n d)[i.val]).degree ≤ d
    exact (Mono.degree_toFinsupp hmi.1).le.trans hmi.2
  have hi : Function.Injective m := by
    intro i j h
    apply Fin.ext
    change i.val = j.val
    apply (Mono.nodup_all n d).getElem_inj_iff.mp
    exact Mono.toFinsupp_inj
      (Mono.mem_all.mp (List.getElem_mem (l := Mono.all n d) i.isLt)).1
      (Mono.mem_all.mp (List.getElem_mem (l := Mono.all n d) j.isLt)).1 h
  have hd (x : Fin (testDimension n D g) → ℝ) : (basisPolynomial m x).totalDegree ≤ d := by
    unfold basisPolynomial
    apply totalDegree_finsetSum_le
    intro i _
    rw [C_mul_monomial, mul_one]
    exact (totalDegree_monomial_le _ _).trans (by exact hm i)
  have he : evalAffineBlock (localizingProgram n D g s) y =
      localizingMatrix m (normalizedMomentMap n D y) (g.toPoly n) + (s : ℝ) • 1 :=
    localizingProgram_correct n D g s y
  rw [he, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp [localizingMatrix, Matrix.one_apply, eq_comm, mul_comm]
  · intro x
    rw [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
      localizingMatrix_form, smul_eq_mul]
    have hsq : x ⬝ᵥ x = ∑ i, (x i) ^ 2 := by simp [dotProduct, pow_two]
    rw [hsq, ← coeffNorm_basisPolynomial m hi]
    have hdegree : (g.toPoly n).totalDegree + 2 * (basisPolynomial m x).totalDegree ≤ D := by
      have hdz := hd x
      dsimp [d] at hdz
      rw [SoS.Solver.Poly.degree_eq_totalDegree] at hdz
      omega
    linarith only [h (basisPolynomial m x) hdegree]

end ListDecoding
