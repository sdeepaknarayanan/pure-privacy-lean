module

public import MaxCut.Transfer
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Sketches and the restricted isometry property

* `sketch Z Y = (⟨Z₁, Y⟩, …, ⟨Z_k, Y⟩)`, a vector of `EuclideanSpace ℝ (Fin k)`.
* `RIP Z R δ`: `(1 - δ) ‖X‖_F² ≤ ‖sketch Z X‖² ≤ (1 + δ) ‖X‖_F²` for every symmetric `X` of rank at
  most `R` (Section 6 of the paper, at rank `R` with constant `δ`).
* `abs_inner_sketch_le`: restricted orthogonality. If `X = U diag(c) Uᵀ` and `Y = U diag(c') Uᵀ`
  have disjoint supports whose union has at most `R` elements, then
  `|⟨sketch X, sketch Y⟩| ≤ δ ‖X‖_F ‖Y‖_F`.
-/

@[expose] public section

open Matrix

namespace MaxCut

variable {n k : ℕ}

/-- The sketch `(⟨Z₁, Y⟩, …, ⟨Z_k, Y⟩)`. -/
noncomputable def sketch (Z : Fin k → Matrix (Fin n) (Fin n) ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun l ↦ frob (Z l) Y

theorem sketch_add (Z : Fin k → Matrix (Fin n) (Fin n) ℝ) (X Y : Matrix (Fin n) (Fin n) ℝ) :
    sketch Z (X + Y) = sketch Z X + sketch Z Y := by
  simp only [sketch, frob_add_right]
  rfl

theorem sketch_sub (Z : Fin k → Matrix (Fin n) (Fin n) ℝ) (X Y : Matrix (Fin n) (Fin n) ℝ) :
    sketch Z (X - Y) = sketch Z X - sketch Z Y := by
  simp only [sketch, frob_sub_right]
  rfl

theorem sketch_smul (Z : Fin k → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    sketch Z (t • Y) = t • sketch Z Y := by
  simp only [sketch, frob_comm (Z _) (t • Y), frob_smul_left, frob_comm Y]
  rfl

theorem sketch_sum (Z : Fin k → Matrix (Fin n) (Fin n) ℝ) {ι : Type*} (s : Finset ι)
    (Y : ι → Matrix (Fin n) (Fin n) ℝ) : sketch Z (∑ i ∈ s, Y i) = ∑ i ∈ s, sketch Z (Y i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    ext l
    simp [sketch, frob]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sketch_add, ih]

/-- The restricted isometry property at rank `R` with constant `δ`. -/
def RIP (Z : Fin k → Matrix (Fin n) (Fin n) ℝ) (R : ℕ) (δ : ℝ) : Prop :=
  ∀ X : Matrix (Fin n) (Fin n) ℝ, X.IsSymm → X.rank ≤ R →
    (1 - δ) * frob X X ≤ ‖sketch Z X‖ ^ 2 ∧ ‖sketch Z X‖ ^ 2 ≤ (1 + δ) * frob X X

/-- **Restricted orthogonality.** -/
theorem abs_inner_sketch_le {Z : Fin k → Matrix (Fin n) (Fin n) ℝ} {R : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hRIP : RIP Z R δ) {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) (c c' : Fin n → ℝ)
    (hdisj : ∀ j, c j * c' j = 0)
    (hcard : (Finset.univ.filter fun j ↦ c j ≠ 0 ∨ c' j ≠ 0).card ≤ R) :
    |inner ℝ (sketch Z (specIdx hM c)) (sketch Z (specIdx hM c'))| ≤
      δ * frobNorm (specIdx hM c) * frobNorm (specIdx hM c') := by
  set X := specIdx hM c
  set Y := specIdx hM c'
  have hXY : frob X Y = 0 := by
    rw [frob_specIdx]; exact Finset.sum_eq_zero fun j _ ↦ hdisj j
  -- RIP for `X + t Y` and `X - t Y`
  have hrip : ∀ t : ℝ, ∀ e : ℝ, e = 1 ∨ e = -1 →
      (1 - δ) * (frob X X + t ^ 2 * frob Y Y) ≤ ‖sketch Z X + (e * t) • sketch Z Y‖ ^ 2 ∧
      ‖sketch Z X + (e * t) • sketch Z Y‖ ^ 2 ≤ (1 + δ) * (frob X X + t ^ 2 * frob Y Y) := by
    intro t e he
    have hsum : X + (e * t) • Y = specIdx hM (c + (e * t) • c') := by
      rw [← specIdx_add]
      congr 1
      simp only [Y, specIdx, Matrix.mul_assoc]
      rw [diagonal_smul]
      simp
    have hsymm : (X + (e * t) • Y).IsSymm := by rw [hsum]; exact specIdx_isSymm hM _
    have hrank : (X + (e * t) • Y).rank ≤ R := by
      rw [hsum]
      refine (rank_specIdx_le hM _).trans (le_trans (Finset.card_le_card ?_) hcard)
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hj ⊢
      by_contra h
      push Not at h
      exact hj (by rw [h.1, h.2, mul_zero, add_zero])
    have hnorm : frob (X + (e * t) • Y) (X + (e * t) • Y) = frob X X + t ^ 2 * frob Y Y := by
      have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
      rw [frob_add_left, frob_add_right, frob_add_right, frob_smul_left, frob_smul_left,
        frob_comm (X) ((e * t) • Y), frob_smul_left, frob_comm Y X, hXY]
      rw [frob_comm Y ((e * t) • Y), frob_smul_left]
      have : (e * t) * ((e * t) * frob Y Y) = e ^ 2 * t ^ 2 * frob Y Y := by ring
      rw [this, he2]
      ring
    have := hRIP _ hsymm hrank
    rw [hnorm, sketch_add, sketch_smul] at this
    exact this
  -- polarization
  have hpol : ∀ t : ℝ, 0 < t →
      |inner ℝ (sketch Z X) (sketch Z Y)| ≤ (t * (δ * frob Y Y) + δ * frob X X / t) / 2 := by
    intro t ht
    have h1 := hrip t 1 (Or.inl rfl)
    have h2 := hrip t (-1) (Or.inr rfl)
    have e1 : ‖sketch Z X + (1 * t) • sketch Z Y‖ ^ 2 =
        ‖sketch Z X‖ ^ 2 + 2 * t * inner ℝ (sketch Z X) (sketch Z Y) +
          t ^ 2 * ‖sketch Z Y‖ ^ 2 := by
      rw [one_mul, norm_add_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs, mul_pow,
        sq_abs]
      ring
    have e2 : ‖sketch Z X + (-1 * t) • sketch Z Y‖ ^ 2 =
        ‖sketch Z X‖ ^ 2 - 2 * t * inner ℝ (sketch Z X) (sketch Z Y) +
          t ^ 2 * ‖sketch Z Y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [e1] at h1
    rw [e2] at h2
    rw [abs_le]
    constructor
    · rw [neg_le, ← sub_nonneg]
      have : 0 ≤ (t * (δ * frob Y Y) + δ * frob X X / t) / 2 +
          inner ℝ (sketch Z X) (sketch Z Y) := by
        have key : 4 * t * inner ℝ (sketch Z X) (sketch Z Y) ≥
            -(2 * δ * (frob X X + t ^ 2 * frob Y Y)) := by nlinarith [h1.1, h2.2]
        have : (t * (δ * frob Y Y) + δ * frob X X / t) / 2 =
            δ * (frob X X + t ^ 2 * frob Y Y) / (2 * t) := by
          field_simp
          ring
        rw [this]
        have h4t : 0 < 4 * t := by positivity
        rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
        nlinarith
      linarith
    · have key : 4 * t * inner ℝ (sketch Z X) (sketch Z Y) ≤
          2 * δ * (frob X X + t ^ 2 * frob Y Y) := by nlinarith [h1.1, h2.2, h1.2, h2.1]
      have : (t * (δ * frob Y Y) + δ * frob X X / t) / 2 =
          δ * (frob X X + t ^ 2 * frob Y Y) / (2 * t) := by
        field_simp
        ring
      rw [this, le_div_iff₀ (by positivity)]
      nlinarith
  have h := le_sqrt_mul_sqrt_of_forall (mul_nonneg hδ (frob_self_nonneg Y))
    (mul_nonneg hδ (frob_self_nonneg X)) hpol
  calc |inner ℝ (sketch Z X) (sketch Z Y)|
      ≤ Real.sqrt (δ * frob Y Y) * Real.sqrt (δ * frob X X) := h
    _ = δ * frobNorm X * frobNorm Y := by
      rw [Real.sqrt_mul hδ, Real.sqrt_mul hδ, frobNorm, frobNorm,
        show Real.sqrt δ * Real.sqrt (frob Y Y) * (Real.sqrt δ * Real.sqrt (frob X X)) =
          (Real.sqrt δ * Real.sqrt δ) * Real.sqrt (frob X X) * Real.sqrt (frob Y Y) by ring,
        Real.mul_self_sqrt hδ]

end MaxCut
