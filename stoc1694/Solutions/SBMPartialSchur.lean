import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic
import Solutions.CitedAlgorithms

/-! The exact rational arrow matrix for the scaled residual constraint of A.18. -/

namespace PurePrivacy1694.SBMPartial

open Matrix
open scoped Matrix BigOperators

/-- The symmetric block matrix with diagonal blocks `p*t` and `t*I` and
off-diagonal blocks given by a residual vector. -/
def normalizedSchur {R : Type*} [CommRing R] {p : ℕ} (t : R) (v : Fin p → R) :
    Matrix (Unit ⊕ Fin p) (Unit ⊕ Fin p) R :=
  Matrix.fromBlocks (fun _ _ => (p : R) * t) (fun _ j => v j) (fun i _ => v i)
    (Matrix.diagonal fun _ => t)

@[simp] theorem normalizedSchur_ratCast {p : ℕ} (t : ℚ) (v : Fin p → ℚ) :
    (normalizedSchur t v).map (Rat.castHom ℝ) = normalizedSchur (t : ℝ) (Cited.toReal v) := by
  ext i j
  rcases i with a | i <;> rcases j with b | j <;>
    simp [normalizedSchur, Matrix.fromBlocks, Matrix.map_apply, Cited.toReal,
      Matrix.diagonal_apply, apply_ite]
  split_ifs with h <;> simp [h]

private theorem normalizedSchur_hermitian {p : ℕ} (t : ℝ) (v : Fin p → ℝ) :
    (normalizedSchur t v).IsHermitian := by
  ext i j
  rcases i with a | i <;> rcases j with b | j <;>
    simp [normalizedSchur, Matrix.fromBlocks, Matrix.diagonal_apply, eq_comm]

private theorem normalizedSchur_quad {p : ℕ} (t : ℝ) (v : Fin p → ℝ)
    (s : ℝ) (u : Fin p → ℝ) :
    let w : Unit ⊕ Fin p → ℝ := Sum.elim (fun _ => s) u
    w ⬝ᵥ (normalizedSchur t v *ᵥ w) =
      (p : ℝ) * t * s ^ 2 + 2 * s * (∑ i, v i * u i) + t * (∑ i, u i ^ 2) := by
  let w : Unit ⊕ Fin p → ℝ := Sum.elim (fun _ => s) u
  change w ⬝ᵥ (normalizedSchur t v *ᵥ w) = _
  have hleft : (normalizedSchur t v *ᵥ w) (.inl ()) = (p : ℝ) * t * s + ∑ i, v i * u i := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, normalizedSchur, Matrix.fromBlocks, w]
  have hright (i : Fin p) : (normalizedSchur t v *ᵥ w) (.inr i) = v i * s + t * u i := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, normalizedSchur,
      Matrix.fromBlocks, Matrix.diagonal_apply, w]
  have hsum : (∑ i, u i * (v i * s + t * u i)) =
      s * (∑ i, v i * u i) + t * (∑ i, u i ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, w, Sum.elim_inl, Sum.elim_inr,
    hleft, hright, hsum]
  ring

private theorem normalizedSchur_square {p : ℕ} {t : ℝ} (ht : 0 < t)
    (v u : Fin p → ℝ) (s : ℝ) :
    (p : ℝ) * t * s ^ 2 + 2 * s * (∑ i, v i * u i) + t * (∑ i, u i ^ 2) =
      ((p : ℝ) * t ^ 2 - (∑ i, v i ^ 2)) / t * s ^ 2 +
        t * (∑ i, (u i + s / t * v i) ^ 2) := by
  have hsum : (∑ i, (u i + s / t * v i) ^ 2) = (∑ i, u i ^ 2) +
      (2 * s / t) * (∑ i, v i * u i) + (s / t) ^ 2 * (∑ i, v i ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  field_simp
  ring

/-- The squared form of the exact Schur constraint, including the boundary `t=0`. -/
theorem normalizedSchur_psd_iff_sq {p : ℕ} (hp : 0 < p) (t : ℝ) (v : Fin p → ℝ) :
    (normalizedSchur t v).PosSemidef ↔ 0 ≤ t ∧ (∑ i, v i ^ 2) ≤ (p : ℝ) * t ^ 2 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  constructor
  · intro h
    have htQ := h.diag_nonneg (i := Sum.inl ())
    have ht : 0 ≤ t := by
      change 0 ≤ (p : ℝ) * t at htQ
      exact nonneg_of_mul_nonneg_right htQ hpR
    refine ⟨ht, ?_⟩
    have hq (s : ℝ) (u : Fin p → ℝ) :
        0 ≤ (p : ℝ) * t * s ^ 2 + 2 * s * (∑ i, v i * u i) + t * (∑ i, u i ^ 2) := by
      rw [← normalizedSchur_quad t v s u]
      simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2
        (Sum.elim (fun _ => s) u)
    rcases ht.eq_or_lt with ht | ht
    · have hz := hq 1 (fun i => -v i)
      simp only [← ht, mul_zero, zero_mul, zero_add, add_zero, mul_neg, Finset.sum_neg_distrib,
        mul_one, one_pow, ← pow_two] at hz ⊢
      linarith
    · have hz := hq 1 (fun i => -(1 / t) * v i)
      rw [normalizedSchur_square ht] at hz
      simp only [neg_mul, neg_add_cancel, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero,
        mul_zero, add_zero, one_pow, mul_one] at hz
      have h := (le_div_iff₀ ht).mp hz
      exact sub_nonneg.mp (by simpa only [zero_mul] using h)
  · rintro ⟨ht, hsum⟩
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (normalizedSchur_hermitian t v)
    intro w
    let s := w (.inl ())
    let u := fun i => w (.inr i)
    have hw : Sum.elim (fun _ : Unit => s) u = w := by
      funext i
      rcases i with ⟨⟩ | i <;> rfl
    simp only [star_trivial]
    rw [← hw, normalizedSchur_quad]
    rcases ht.eq_or_lt with ht | ht
    · have hv (i : Fin p) : v i = 0 := by
        have hsingle : v i ^ 2 ≤ ∑ j, v j ^ 2 :=
          Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        rw [← ht] at hsum
        nlinarith
      simp [← ht, hv]
    · rw [normalizedSchur_square ht]
      exact add_nonneg
        (mul_nonneg (div_nonneg (sub_nonneg.mpr hsum) ht.le) (sq_nonneg _))
        (mul_nonneg ht.le (Finset.sum_nonneg fun i _ => sq_nonneg _))

/-- The exact normalized residual constraint with no square root on the matrix side. -/
theorem normalizedSchur_psd_iff {p : ℕ} (hp : 0 < p) (t : ℝ) (v : Fin p → ℝ) :
    (normalizedSchur t v).PosSemidef ↔ Cited.eNorm v / Real.sqrt p ≤ t := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hpS : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.2 hpR
  unfold Cited.eNorm
  rw [normalizedSchur_psd_iff_sq hp, div_le_iff₀ hpS]
  constructor
  · rintro ⟨ht, hs⟩
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg ht hpS.le)).mp
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), mul_pow, Real.sq_sqrt hpR.le,
      mul_comm (t ^ 2)]
    exact hs
  · intro hs
    have ht : 0 ≤ t := nonneg_of_mul_nonneg_left ((Real.sqrt_nonneg _).trans hs) hpS
    have h := (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg ht hpS.le)).mpr hs
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), mul_pow, Real.sq_sqrt hpR.le,
      mul_comm (t ^ 2)] at h
    exact ⟨ht, h⟩

private def schurIndex (p : ℕ) : Fin (1 + p) ≃ Unit ⊕ Fin p :=
  (Equiv.sumCongr finOneEquiv.symm (Equiv.refl (Fin p))).trans finSumFinEquiv |>.symm

/-- The same Schur matrix in the finite index format accepted by rational elimination. -/
def normalizedSchurFin {R : Type*} [CommRing R] {p : ℕ} (t : R) (v : Fin p → R) :
    Matrix (Fin (1 + p)) (Fin (1 + p)) R :=
  (normalizedSchur t v).submatrix (schurIndex p) (schurIndex p)

theorem normalizedSchurFin_psd_iff {p : ℕ} (hp : 0 < p) (t : ℝ) (v : Fin p → ℝ) :
    (normalizedSchurFin t v).PosSemidef ↔ Cited.eNorm v / Real.sqrt p ≤ t := by
  rw [normalizedSchurFin, Matrix.posSemidef_submatrix_equiv]
  exact normalizedSchur_psd_iff hp t v

@[simp] theorem normalizedSchurFin_ratCast {p : ℕ} (t : ℚ) (v : Fin p → ℚ) :
    (normalizedSchurFin t v).map (Rat.castHom ℝ) =
      normalizedSchurFin (t : ℝ) (Cited.toReal v) := by
  ext i j
  exact congrFun (congrFun (normalizedSchur_ratCast t v) (schurIndex p i)) (schurIndex p j)

theorem normalizedSchurFin_isSymm {R : Type*} [CommRing R] {p : ℕ} (t : R) (v : Fin p → R) :
    (normalizedSchurFin t v).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  change normalizedSchur t v (schurIndex p j) (schurIndex p i) =
    normalizedSchur t v (schurIndex p i) (schurIndex p j)
  generalize schurIndex p i = a, schurIndex p j = b
  rcases a with a | a <;> rcases b with b | b <;>
    simp [normalizedSchur, Matrix.fromBlocks, Matrix.diagonal_apply, eq_comm]

end PurePrivacy1694.SBMPartial
