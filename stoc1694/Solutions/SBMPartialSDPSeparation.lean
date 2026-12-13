import Solutions.SBMPartialSDPChart

/-! An exact separation oracle for the two normalized A.18 bodies. -/

namespace PurePrivacy1694.SBMPartial.A18

open KST81
open scoped BigOperators

variable {N n p : ℕ}

/-- Separate the lower and upper rational bounds on the lifted height. -/
def heightCut (H : ℚ) (y : Fin (N + 1) → ℚ) :
    Option ((Fin (N + 1) → ℚ) × ℚ) :=
  if height y < 0 then some (A24.unitQ (Fin.last N), 0)
  else if H < height y then some (-A24.unitQ (Fin.last N), H)
  else none

private theorem pairing_height (x : Fin (N + 1) → ℝ) :
    Cited.pairing (A24.unitQ (Fin.last N)) x = height x := by
  unfold Cited.pairing A24.unitQ
  rw [Finset.sum_eq_single (Fin.last N) (fun i _ hi => by simp [hi])
    (fun h => absurd (Finset.mem_univ (Fin.last N)) h)]
  simp [height]

private theorem pairing_height_neg (x : Fin (N + 1) → ℝ) :
    Cited.pairing (-A24.unitQ (Fin.last N)) x = -height x := by
  rw [← pairing_height]
  simp only [Cited.pairing, Pi.neg_apply, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]

private theorem height_cast (y : Fin (N + 1) → ℚ) :
    height (Cited.toReal y) = ((height y : ℚ) : ℝ) := rfl

private theorem heightCut_spec (index : Fin N ≃ KSMain.Edge n)
    (T : Fin p → Fin n → Fin n → ℝ) (w : Fin p → ℝ) (shift : ℝ)
    (H : ℚ) (y : Fin (N + 1) → ℚ) :
    match heightCut H y with
    | none => 0 ≤ height (Cited.toReal y) ∧ height (Cited.toReal y) ≤ (H : ℝ)
    | some c => A24.CutValid (body index T w shift H) y c := by
  by_cases hlo : height y < 0
  · simp only [heightCut, if_pos hlo]
    constructor
    · intro x hx
      change 0 ≤ Cited.pairing (A24.unitQ (Fin.last N)) x + ((0 : ℚ) : ℝ)
      rw [pairing_height, Rat.cast_zero, add_zero]
      exact hx.2.1
    · change Cited.pairing (A24.unitQ (Fin.last N)) (Cited.toReal y) + ((0 : ℚ) : ℝ) < 0
      rw [pairing_height, Rat.cast_zero, add_zero, height_cast]
      exact_mod_cast hlo
  by_cases hhi : H < height y
  · simp only [heightCut, if_neg hlo, if_pos hhi]
    constructor
    · intro x hx
      change 0 ≤ Cited.pairing (-A24.unitQ (Fin.last N)) x + (H : ℝ)
      rw [pairing_height_neg]
      linarith [hx.2.2.1]
    · change Cited.pairing (-A24.unitQ (Fin.last N)) (Cited.toReal y) + (H : ℝ) < 0
      rw [pairing_height_neg, height_cast]
      have h : (H : ℝ) < ((height y : ℚ) : ℝ) := Rat.cast_lt.mpr hhi
      linarith
  · simp only [heightCut, if_neg hlo, if_neg hhi, height_cast]
    exact ⟨Rat.cast_nonneg.mpr (le_of_not_gt hlo), Rat.cast_le.mpr (le_of_not_gt hhi)⟩

/-- First violated scalar or PSD constraint, using exact rational elimination
for each PSD test. -/
def bodyStrongSep (index : Fin N ≃ KSMain.Edge n)
    (T : Fin p → Fin n → Fin n → ℚ) (w : Fin p → ℚ) (shift H : ℚ)
    (y : Fin (N + 1) → ℚ) : Option ((Fin (N + 1) → ℚ) × ℚ) :=
  (heightCut H y).orElse fun _ =>
    (psdPencilSeparate (1 : Matrix (Fin n) (Fin n) ℚ) (corrCoefficients index) y).orElse fun _ =>
      psdPencilSeparate (coneConstant T w shift) (coneCoefficients index T) y

theorem bodyStrongSep_spec (index : Fin N ≃ KSMain.Edge n)
    (T : Fin p → Fin n → Fin n → ℚ) (w : Fin p → ℚ) (shift H : ℚ)
    (y : Fin (N + 1) → ℚ) :
    match bodyStrongSep index T w shift H y with
    | none => Cited.toReal y ∈ body index (realSketch T) (Cited.toReal w) (shift : ℝ) (H : ℝ)
    | some c => A24.CutValid
        (body index (realSketch T) (Cited.toReal w) (shift : ℝ) (H : ℝ)) y c := by
  have h0 := heightCut_spec index (realSketch T) (Cited.toReal w) (shift : ℝ) H y
  have h1 := corrCut_spec index (realSketch T) (Cited.toReal w) (shift : ℝ) (H : ℝ) y
  have h2 := coneCut_spec index T w shift H y
  cases e0 : heightCut H y with
  | some a =>
    simpa only [bodyStrongSep, e0, Option.orElse] using h0
  | none =>
    rw [e0] at h0
    cases e1 : psdPencilSeparate (1 : Matrix (Fin n) (Fin n) ℚ) (corrCoefficients index) y with
    | some a =>
      simpa only [bodyStrongSep, e0, e1, Option.orElse] using h1
    | none =>
      rw [e1] at h1
      cases e2 : psdPencilSeparate (coneConstant T w shift) (coneCoefficients index T) y with
      | some a =>
        simpa only [bodyStrongSep, e0, e1, e2, Option.orElse] using h2
      | none =>
        rw [e2] at h2
        simp only [bodyStrongSep, e0, e1, e2, Option.orElse]
        exact ⟨h1, h0.1, h0.2, h2⟩

/-- The same exact oracle in the cited weak separation output convention. -/
def bodyWeakSep (index : Fin N ≃ KSMain.Edge n)
    (T : Fin p → Fin n → Fin n → ℚ) (w : Fin p → ℚ) (shift H : ℚ)
    (y : Fin (N + 1) → ℚ) : Option (Fin (N + 1) → ℚ) :=
  (bodyStrongSep index T w shift H y).map (fun c => A24.normalizeQ (-c.1))

theorem bodyWeakSep_valid (index : Fin N ≃ KSMain.Edge n)
    (T : Fin p → Fin n → Fin n → ℚ) (w : Fin p → ℚ) (shift H : ℚ)
    (hK : (body index (realSketch T) (Cited.toReal w) (shift : ℝ) (H : ℝ)).Nonempty)
    (y : Fin (N + 1) → ℚ) (δ : ℚ) (hδ : 0 ≤ δ) :
    Cited.WSEPValid (body index (realSketch T) (Cited.toReal w) (shift : ℝ) (H : ℝ)) y δ
      (bodyWeakSep index T w shift H y) := by
  have h := bodyStrongSep_spec index T w shift H y
  unfold bodyWeakSep
  cases e : bodyStrongSep index T w shift H y with
  | some a =>
    rw [e] at h
    exact A24.wsep_of_cut hK y δ hδ a h
  | none =>
    rw [e] at h
    exact ⟨Cited.toReal y, h, by simp [Cited.eNorm, Rat.cast_nonneg.mpr hδ]⟩

end PurePrivacy1694.SBMPartial.A18
