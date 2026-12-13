import Solutions.KSCertificateAt

set_option autoImplicit false

/-!
# Exact rational formula for the graph certificate

The certificate uses only rational operations when its public scalar inputs
are rational. This module interprets it without changing any of the real
matrix definitions in the canonical project.
-/

namespace PurePrivacy1694.PolyCertificate

open KSMain
open scoped BigOperators

variable {n : ℕ}

/-- Rational version of the filtered Bethe–Hessian, given its graph matrices. -/
def certH (t : ℚ) (A D : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  t • A - 1 - t ^ 2 • (D - 1)

/-- Rational version of the matrix used in the pivot power. -/
def certUFormula (t K : ℚ) (A D : Matrix (Fin n) (Fin n) ℚ) :
    Matrix (Fin n) (Fin n) ℚ :=
  1 + (1 / K) • certH t A D

private def rankOneQuotRat (v : Fin n → ℚ) (μ : ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => v i * v j / μ

/-- Exact certificate arithmetic, from the truncated adjacency, retained
degrees, and nonbacktracking walk matrices. -/
def certFormula (k : ℕ) (t K s : ℚ) (A D W : Matrix (Fin n) (Fin n) ℚ) :
    Matrix (Fin n) (Fin n) ℚ :=
  let H := certH t A D
  let P := certUFormula t K A D ^ k
  let F := W * H * P
  let N := P.transpose * H * P
  let v : Fin n → ℚ := fun i => ∑ j, F i j
  let μ : ℚ := max ((n : ℚ) * K / (2 * (k : ℚ))) (∑ i, ∑ j, N i j)
  W * H * W - rankOneQuotRat v μ - s • 1

/-- The truncated adjacency matrix over the rationals. -/
def truncAdjRat (B : ℕ) (G : Graph n) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => if truncAdj B G i j then 1 else 0

/-- The diagonal of original degrees of vertices retained by the truncation. -/
def retainedDegreesRat (B : ℕ) (G : Graph n) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.diagonal fun i => if degree G i ≤ B then (degree G i : ℚ) else 0

/-- The exact walk counts over the rationals. -/
def walkMatrixRat (B ℓ : ℕ) (G : Graph n) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => (nbWalks B ℓ G i j : ℚ)

/-- The rational value of the row bound used in the pivot. -/
def certK0Rat (B : ℕ) (t : ℚ) : ℚ := |t| * B + 1 + t ^ 2 * (B + 1)

private noncomputable def castMat : Matrix (Fin n) (Fin n) ℚ →+* Matrix (Fin n) (Fin n) ℝ :=
  (Rat.castHom ℝ).mapMatrix

private theorem castMat_apply (M : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    castMat M i j = (M i j : ℝ) := rfl

private theorem castMat_smul (t : ℚ) (M : Matrix (Fin n) (Fin n) ℚ) :
    castMat (t • M) = (t : ℝ) • castMat M := by
  ext i j
  simp only [castMat_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul]

private theorem castMat_transpose (M : Matrix (Fin n) (Fin n) ℚ) :
    castMat M.transpose = (castMat M).transpose := rfl

private theorem castMat_rankOneQuot (v : Fin n → ℚ) (μ : ℚ) :
    castMat (rankOneQuotRat v μ) =
      KSCert.rankOneQuot (fun i => (v i : ℝ)) (μ : ℝ) := by
  ext i j
  simp only [castMat_apply, rankOneQuotRat, KSCert.rankOneQuot, Rat.cast_div, Rat.cast_mul]

private theorem certFormula_castMat_of (B ℓ k : ℕ) (t K s : ℚ) (G : Graph n)
    (A D W : Matrix (Fin n) (Fin n) ℚ)
    (hA : castMat A = truncAdjMatrix B G) (hD : castMat D = retainedDegrees B G)
    (hW : castMat W = walkMatrix B ℓ G) :
    castMat (certFormula k t K s A D W) = KSCert.certQ B ℓ k (t : ℝ) (K : ℝ) (s : ℝ) G := by
  let H := certH t A D
  let P := certUFormula t K A D ^ k
  let F := W * H * P
  let N := P.transpose * H * P
  let v : Fin n → ℚ := fun i => ∑ j, F i j
  let μ : ℚ := max ((n : ℚ) * K / (2 * (k : ℚ))) (∑ i, ∑ j, N i j)
  have hH : castMat H = filteredBetheHessian B (t : ℝ) G := by
    simp only [H, certH, map_sub, map_one, castMat_smul, hA, hD,
      Rat.cast_pow, filteredBetheHessian]
  have hU : castMat (certUFormula t K A D) = KSCert.certU B (t : ℝ) (K : ℝ) G := by
    have hH' : castMat (certH t A D) = filteredBetheHessian B (t : ℝ) G := hH
    simp only [certUFormula, map_add, map_one, castMat_smul, hH',
      Rat.cast_div, Rat.cast_one, KSCert.certU]
  have hP : castMat P = KSCert.certU B (t : ℝ) (K : ℝ) G ^ k := by
    simp only [P, map_pow, hU]
  have hF : castMat F = KSCert.certF B ℓ k (t : ℝ) (K : ℝ) G := by
    simp only [F, map_mul, hW, hH, hP, KSCert.certF]
  have hN : castMat N = KSCert.certN B k (t : ℝ) (K : ℝ) G := by
    simp only [N, map_mul, castMat_transpose, hP, hH, KSCert.certN]
  have hv : (fun i => (v i : ℝ)) = KSCert.certVec B ℓ k (t : ℝ) (K : ℝ) G := by
    rw [KSCert.certVec_eq, ← hF]
    funext i
    simp only [v, KSCert.rowSums, Rat.cast_sum, castMat_apply]
  have hμ : (μ : ℝ) = KSCert.certDen B k (t : ℝ) (K : ℝ) G := by
    rw [KSCert.certDen, KSCert.certForm_eq, ← hN]
    simp only [μ, Rat.cast_max, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat,
      Rat.cast_natCast, Rat.cast_sum, KSCert.total, castMat_apply]
  change castMat (W * H * W - rankOneQuotRat v μ - s • 1) = _
  simp only [map_sub, map_mul, hW, hH, castMat_rankOneQuot, hv, hμ,
    castMat_smul, map_one, KSCert.certQ]

/-- Entrywise casting of the rational formula gives the canonical certificate
whenever its three graph matrices agree with the canonical ones. -/
theorem certFormula_cast_of (B ℓ k : ℕ) (t K s : ℚ) (G : Graph n)
    (A D W : Matrix (Fin n) (Fin n) ℚ)
    (hA : ∀ i j, (A i j : ℝ) = truncAdjMatrix B G i j)
    (hD : ∀ i j, (D i j : ℝ) = retainedDegrees B G i j)
    (hW : ∀ i j, (W i j : ℝ) = walkMatrix B ℓ G i j)
    (i j : Fin n) :
    (certFormula k t K s A D W i j : ℝ) = KSCert.certQ B ℓ k (t : ℝ) (K : ℝ) (s : ℝ) G i j := by
  have h := certFormula_castMat_of B ℓ k t K s G A D W
    (Matrix.ext hA) (Matrix.ext hD) (Matrix.ext hW)
  exact congrArg (fun (M : Matrix (Fin n) (Fin n) ℝ) => M i j) h

/-- The exact rational formula for graph inputs casts to the published
certificate matrix with the canonical row bound. -/
theorem certFormula_cast (B ℓ k : ℕ) (t s : ℚ) (G : Graph n) (i j : Fin n) :
    (certFormula k t (certK0Rat B t) s (truncAdjRat B G) (retainedDegreesRat B G)
       (walkMatrixRat B ℓ G) i j : ℝ) =
      KSCert.certQ B ℓ k (t : ℝ) (KSCert.certK₀ B (t : ℝ)) (s : ℝ) G i j := by
  rw [KSCert.certK₀_ratCast]
  refine certFormula_cast_of B ℓ k t (certK0Rat B t) s G _ _ _ ?_ ?_ ?_ i j
  · intro r q
    unfold truncAdjRat truncAdjMatrix
    split <;> simp
  · intro r q
    simp only [retainedDegreesRat, retainedDegrees, Matrix.diagonal_apply]
    split_ifs <;> simp
  · intro r q
    simp [walkMatrixRat, walkMatrix]

end PurePrivacy1694.PolyCertificate
