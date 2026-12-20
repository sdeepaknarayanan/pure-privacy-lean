import Solutions.KSA24Oracle

/-! Exact strong cuts for rational affine semidefinite constraints. -/

namespace PurePrivacy1694.SBMPartial

open scoped BigOperators Matrix
open Matrix
open KST81

/-- An affine matrix pencil, with rational coefficients in the oracle. -/
def psdPencil {R : Type*} [CommRing R] {n m : ℕ}
    (B : Matrix (Fin m) (Fin m) R) (L : Fin n → Matrix (Fin m) (Fin m) R)
    (x : Fin n → R) : Matrix (Fin m) (Fin m) R :=
  B + ∑ k, x k • L k

theorem psdPencil_isSymm {R : Type*} [CommRing R] {n m : ℕ}
    (B : Matrix (Fin m) (Fin m) R) (L : Fin n → Matrix (Fin m) (Fin m) R)
    (hB : B.IsSymm) (hL : ∀ k, (L k).IsSymm) (x : Fin n → R) :
    (psdPencil B L x).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [psdPencil, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply]
  rw [hB.apply i j]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [(hL k).apply i j]

theorem psdPencil_ratCast {n m : ℕ} (B : Matrix (Fin m) (Fin m) ℚ)
    (L : Fin n → Matrix (Fin m) (Fin m) ℚ) (x : Fin n → ℚ) :
    (psdPencil B L x).map (Rat.castHom ℝ) =
      psdPencil (B.map (Rat.castHom ℝ)) (fun k => (L k).map (Rat.castHom ℝ)) (Cited.toReal x) := by
  ext i j
  simp only [psdPencil, Matrix.map_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Cited.toReal]
  simp only [map_add, map_sum, map_mul]
  rfl

private def pencilEval {R : Type*} [CommRing R] {m : ℕ} (v : Fin m → R) :
    Matrix (Fin m) (Fin m) R →ₗ[R] R where
  toFun M := A24.qf M v
  map_add' M N := by
    simp only [A24.qf, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' a M := by
    simp only [A24.qf, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

private theorem pencilEval_apply {R : Type*} [CommRing R] {m : ℕ}
    (v : Fin m → R) (M : Matrix (Fin m) (Fin m) R) :
    pencilEval v M = A24.qf M v := rfl

/-- A negative direction defines an affine cut by evaluating each coefficient. -/
def psdPencilCut {n m : ℕ} (B : Matrix (Fin m) (Fin m) ℚ)
    (L : Fin n → Matrix (Fin m) (Fin m) ℚ) (v : Fin m → ℚ) :
    (Fin n → ℚ) × ℚ :=
  (fun k => A24.qf (L k) v, A24.qf B v)

private theorem qf_cast {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (v : Fin m → ℚ) :
    A24.qf (M.map (Rat.castHom ℝ)) (Cited.toReal v) = ((A24.qf M v : ℚ) : ℝ) := by
  simp only [A24.qf, Matrix.map_apply, Cited.toReal, Rat.cast_sum, Rat.cast_mul]
  rfl

theorem psdPencilCut_value {n m : ℕ} (B : Matrix (Fin m) (Fin m) ℚ)
    (L : Fin n → Matrix (Fin m) (Fin m) ℚ) (v : Fin m → ℚ) (x : Fin n → ℝ) :
    Cited.pairing (psdPencilCut B L v).1 x + (psdPencilCut B L v).2 =
      A24.qf (psdPencil (B.map (Rat.castHom ℝ)) (fun k => (L k).map (Rat.castHom ℝ)) x)
        (Cited.toReal v) := by
  rw [← pencilEval_apply]
  simp only [psdPencil, map_add, map_sum, LinearMap.map_smul, pencilEval_apply, qf_cast,
    smul_eq_mul, psdPencilCut, Cited.pairing]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- Use the exact symmetric elimination witness, if one exists. -/
def psdPencilSeparate {n m : ℕ} (B : Matrix (Fin m) (Fin m) ℚ)
    (L : Fin n → Matrix (Fin m) (Fin m) ℚ) (y : Fin n → ℚ) :
    Option ((Fin n → ℚ) × ℚ) :=
  (A24.witnessOf (Elim.eliminate (psdPencil B L y))).map (psdPencilCut B L)

/-- A query passes this affine PSD constraint, or produces an exact cut for
any body satisfying the constraint. -/
theorem psdPencilSeparate_spec {n m : ℕ} (B : Matrix (Fin m) (Fin m) ℚ)
    (L : Fin n → Matrix (Fin m) (Fin m) ℚ)
    (hB : B.IsSymm) (hL : ∀ k, (L k).IsSymm) (y : Fin n → ℚ)
    {K : Set (Fin n → ℝ)}
    (hK : ∀ x ∈ K,
      (psdPencil (B.map (Rat.castHom ℝ)) (fun k => (L k).map (Rat.castHom ℝ)) x).PosSemidef) :
    match psdPencilSeparate B L y with
    | none => (psdPencil (B.map (Rat.castHom ℝ)) (fun k => (L k).map (Rat.castHom ℝ))
        (Cited.toReal y)).PosSemidef
    | some cut => A24.CutValid K y cut := by
  let M := psdPencil B L y
  have hM := psdPencil_isSymm B L hB hL y
  rcases Elim.eliminate_correct M hM with ⟨hp, _⟩ | ⟨v, hv, hn⟩
  · have he : psdPencilSeparate B L y = none := by
      change (A24.witnessOf (Elim.eliminate M)).map _ = none
      rw [hp]
      rfl
    rw [he]
    dsimp only
    rw [← psdPencil_ratCast]
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · exact Matrix.IsHermitian.ext fun i j => by
        simp only [Matrix.map_apply, star_trivial]
        rw [hM.apply i j]
    · intro z
      have h := Elim.eliminate_psd_real M hM hp z
      simpa [A24.qf, dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum, mul_assoc] using h
  · have he : psdPencilSeparate B L y = some (psdPencilCut B L v) := by
      change (A24.witnessOf (Elim.eliminate M)).map _ = some _
      rw [hv]
      rfl
    rw [he]
    dsimp only
    constructor
    · intro x hx
      rw [psdPencilCut_value]
      have h := (hK x hx).dotProduct_mulVec_nonneg (Cited.toReal v)
      simpa [A24.qf, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using h
    · rw [psdPencilCut_value, ← psdPencil_ratCast, qf_cast]
      change A24.qf M v < 0 at hn
      exact_mod_cast hn

end PurePrivacy1694.SBMPartial
