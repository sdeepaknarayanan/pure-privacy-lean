import Solutions.KSA27ScoreGeometry
import Solutions.KSA27Separation

set_option autoImplicit false

/-! Rational evaluation of the sketch residual and its affine tangent. -/

namespace PurePrivacy1694.KST81.A27

open KS1694RIP
open scoped BigOperators

variable {m s : ℕ}

/-- Apply the row-major matrix of a sketch to the entries of a matrix. -/
def applySketchMatrix {F : Type} [Field F]
    (S : Matrix (Fin s) (Fin (A24.dimA m)) F)
    (X : Matrix (Fin (m + 1)) (Fin (m + 1)) F) : Fin s → F :=
  fun k => ∑ i, ∑ j, S k (A24.slot m i j) * X i j

def residualVector {F : Type} [Field F] (S : Matrix (Fin s) (Fin (A24.dimA m)) F)
    (z : Fin s → F) (x : Fin (A24.dimA m) → F) : Fin s → F :=
  applySketchMatrix S (A24.matOf x) - z

def residualQ (S : Matrix (Fin s) (Fin (A24.dimA m)) ℚ)
    (z : Fin s → ℚ) (q : Fin (A24.dimA m) → ℚ) : ℚ :=
  ∑ k, residualVector S z q k ^ 2

/-- The adjoint sketch applied to a residual vector, arranged as a square matrix. -/
def residualMatrix {F : Type} [Field F]
    (S : Matrix (Fin s) (Fin (A24.dimA m)) F) (r : Fin s → F) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  Matrix.of fun i j => ∑ k, r k * S k (A24.slot m i j)

/-- The rational linear coefficients of the tangent to the squared residual. -/
def residualTangent (S : Matrix (Fin s) (Fin (A24.dimA m)) ℚ)
    (z : Fin s → ℚ) (q : Fin (A24.dimA m) → ℚ) : Fin (A24.dimA m) → ℚ :=
  fun j => 2 * A24.coef (residualMatrix S (residualVector S z q)) j

private theorem inner_applySketchMatrix (S : Matrix (Fin s) (Fin (A24.dimA m)) ℝ)
    (r : Fin s → ℝ) (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    ∑ k, r k * applySketchMatrix S X k =
      ∑ i, ∑ j, residualMatrix S r i j * X i j := by
  simp only [applySketchMatrix, residualMatrix, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul,
    mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem residualVector_cast (S : Matrix (Fin s) (Fin (A24.dimA m)) ℚ)
    (z : Fin s → ℚ) (q : Fin (A24.dimA m) → ℚ) (k : Fin s) :
    (residualVector (F := ℚ) S z q k : ℝ) =
      residualVector (S.map (fun a : ℚ => (a : ℝ))) (Cited.toReal z) (Cited.toReal q) k := by
  simp only [residualVector, Pi.sub_apply, applySketchMatrix, Rat.cast_sub, Rat.cast_sum,
    Rat.cast_mul, Matrix.map_apply, A24.matOf_cast, Cited.toReal]

private theorem residualMatrix_cast (S : Matrix (Fin s) (Fin (A24.dimA m)) ℚ)
    (z : Fin s → ℚ) (q : Fin (A24.dimA m) → ℚ) :
    (residualMatrix S (residualVector S z q)).map (fun a : ℚ => (a : ℝ)) =
      residualMatrix (S.map (fun a : ℚ => (a : ℝ)))
        (residualVector (S.map (fun a : ℚ => (a : ℝ))) (Cited.toReal z) (Cited.toReal q)) := by
  ext i j
  simp only [residualMatrix, Matrix.of_apply, Matrix.map_apply, Rat.cast_sum, Rat.cast_mul,
    residualVector_cast]

theorem residual_eq_sum (S : Matrix (Fin s) (Fin (A24.dimA m)) ℚ)
    (A : EuclideanSpace ℝ (Fin (m + 1) × Fin (m + 1)) →L[ℝ] Cited.E s)
    (hA : ∀ (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (k : Fin s),
      (A (flat X)) k = applySketchMatrix (S.map (fun a : ℚ => (a : ℝ))) X k)
    (z : Fin s → ℚ) (x : Fin (A24.dimA m) → ℝ) :
    residual A (ratPoint z) x =
      ∑ k, residualVector (S.map (fun a : ℚ => (a : ℝ))) (Cited.toReal z) x k ^ 2 := by
  rw [residual, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro k _
  change ((A (flat (A24.matOf x))) k - (z k : ℝ)) ^ 2 = _
  rw [hA]
  rfl

theorem residualQ_correct (S : Matrix (Fin s) (Fin (A24.dimA m)) ℚ)
    (A : EuclideanSpace ℝ (Fin (m + 1) × Fin (m + 1)) →L[ℝ] Cited.E s)
    (hA : ∀ (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (k : Fin s),
      (A (flat X)) k = applySketchMatrix (S.map (fun a : ℚ => (a : ℝ))) X k)
    (z : Fin s → ℚ) (q : Fin (A24.dimA m) → ℚ) :
    (residualQ S z q : ℝ) = residual A (ratPoint z) (Cited.toReal q) := by
  rw [residual_eq_sum S A hA]
  simp only [residualQ, Rat.cast_sum, Rat.cast_pow, residualVector_cast]

theorem residualTangent_valid (S : Matrix (Fin s) (Fin (A24.dimA m)) ℚ)
    (A : EuclideanSpace ℝ (Fin (m + 1) × Fin (m + 1)) →L[ℝ] Cited.E s)
    (hA : ∀ (X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (k : Fin s),
      (A (flat X)) k = applySketchMatrix (S.map (fun a : ℚ => (a : ℝ))) X k)
    (z : Fin s → ℚ) (q : Fin (A24.dimA m) → ℚ) (x : Fin (A24.dimA m) → ℝ) :
    Cited.pairing (residualTangent S z q) x - Cited.pairing (residualTangent S z q) (Cited.toReal q) ≤
      residual A (ratPoint z) x - (residualQ S z q : ℝ) := by
  let Sr := S.map (fun a : ℚ => (a : ℝ))
  let r := residualVector Sr (Cited.toReal z) (Cited.toReal q)
  let v := residualVector Sr (Cited.toReal z) x
  let W := residualMatrix Sr r
  have hc (i : Fin (A24.dimA m)) : (residualTangent S z q i : ℝ) = 2 * A24.coef W i := by
    unfold residualTangent
    push_cast
    rw [← A24.coef_cast, residualMatrix_cast]
  have hp (y : Fin (A24.dimA m) → ℝ) : Cited.pairing (residualTangent S z q) y =
      2 * ((∑ k, r k * applySketchMatrix Sr (A24.matOf y) k) -
        W (Fin.last m) (Fin.last m)) := by
    rw [inner_applySketchMatrix]
    change Cited.pairing (residualTangent S z q) y = 2 *
      ((∑ i, ∑ j, W i j * A24.matOf y i j) - W (Fin.last m) (Fin.last m))
    rw [A24.pair_matOf]
    simp only [Cited.pairing, hc, add_sub_cancel_left, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hlin : (∑ k, r k * applySketchMatrix Sr (A24.matOf x) k) -
      (∑ k, r k * applySketchMatrix Sr (A24.matOf (Cited.toReal q)) k) =
      ∑ k, r k * (v k - r k) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by
      dsimp only [v, r, residualVector, Pi.sub_apply]
      ring
  have hsq : (∑ k, v k ^ 2) - (∑ k, r k ^ 2) - 2 * (∑ k, r k * (v k - r k)) =
      ∑ k, (v k - r k) ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hb : 0 ≤ ∑ k, (v k - r k) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  rw [hp x, hp (Cited.toReal q), residualQ_correct S A hA, residual_eq_sum S A hA,
    residual_eq_sum S A hA]
  change _ ≤ (∑ k, v k ^ 2) - (∑ k, r k ^ 2)
  rw [← hsq] at hb
  linarith

end PurePrivacy1694.KST81.A27
