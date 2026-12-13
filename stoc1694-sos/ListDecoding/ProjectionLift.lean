module

public import ListDecoding.Statement
public import Mathlib.Data.Matrix.Mul

/-!
# Exact lifting of projected rational centers

The final matrix multiplication preserves lengths in the returned orthonormal frame.
The subspace bias and aggregation error then give the stated constant 91.
-/

@[expose] public section

open Matrix

namespace ListDecoding

/-- Lift a rational coordinate vector through the rational frame. -/
def liftRationalCenter {d q : ℕ} (U : Matrix (Fin d) (Fin q) ℚ) (c : QPoint q) : QPoint d :=
  U *ᵥ c

/-- The real Euclidean map represented by a rectangular matrix. -/
noncomputable def frameMul {d q : ℕ} (U : Matrix (Fin d) (Fin q) ℝ) (x : Vec q) : Vec d :=
  WithLp.toLp 2 (U *ᵥ fun i => x i)

theorem ofRat_liftRationalCenter {d q : ℕ} (U : Matrix (Fin d) (Fin q) ℚ) (c : QPoint q) :
    ofRat (liftRationalCenter U c) = frameMul (U.map Rat.cast) (ofRat c) := by
  ext i
  simp [ofRat, liftRationalCenter, frameMul, mulVec, dotProduct]

theorem frameMul_sub {d q : ℕ} (U : Matrix (Fin d) (Fin q) ℝ) (x y : Vec q) :
    frameMul U (x - y) = frameMul U x - frameMul U y := by
  ext i
  change (U *ᵥ fun j => (x - y) j) i =
    (U *ᵥ fun j => x j) i - (U *ᵥ fun j => y j) i
  have he : (fun j => (x - y) j) = (fun j => x j) - (fun j => y j) := by
    funext j
    rfl
  rw [he, Matrix.mulVec_sub, Pi.sub_apply]

private theorem frameMul_norm_sq {d q : ℕ} (U : Matrix (Fin d) (Fin q) ℝ) (x : Vec q) :
    ‖frameMul U x‖ ^ 2 = (U *ᵥ fun i => x i) ⬝ᵥ (U *ᵥ fun i => x i) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [frameMul, dotProduct, pow_two]

theorem frameMul_norm {d q : ℕ} (U : Matrix (Fin d) (Fin q) ℝ) (hU : Uᵀ * U = 1)
    (x : Vec q) : ‖frameMul U x‖ = ‖x‖ := by
  have hx : ‖frameMul U x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [frameMul_norm_sq, dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      hU, Matrix.one_mulVec, EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, pow_two]
  nlinarith [norm_nonneg (frameMul U x), norm_nonneg x]

/-- The final lifted error in A.80, with the exact target constant. -/
theorem liftedError_le {d q : ℕ} (U : Matrix (Fin d) (Fin q) ℝ) (hU : Uᵀ * U = 1)
    {c : Vec q} {μ : Vec d} {F : ℝ} (hF : 0 ≤ F)
    (hprojection : ‖frameMul U (frameMul Uᵀ μ) - μ‖ ≤ 8 * F)
    (hc : ‖c - frameMul Uᵀ μ‖ ≤ (2 + 1 / 1000 : ℝ) * (41 * F)) :
    ‖frameMul U c - μ‖ ≤ 91 * F := by
  calc
    _ ≤ ‖frameMul U c - frameMul U (frameMul Uᵀ μ)‖ +
        ‖frameMul U (frameMul Uᵀ μ) - μ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖c - frameMul Uᵀ μ‖ + ‖frameMul U (frameMul Uᵀ μ) - μ‖ := by
      rw [← frameMul_sub, frameMul_norm U hU]
    _ ≤ _ := by linarith

end ListDecoding
