import Solutions.SBMPartialPSDCut
import Solutions.SBMPartialSchur

/-! The two affine PSD constraints in the normalized high-accuracy SDP bodies. -/

namespace PurePrivacy1694.SBMPartial.A18

open Matrix KST81
open scoped BigOperators Matrix

variable {R : Type*} [CommRing R] {N n p : ℕ}

private def offCoordinate (index : Fin N ≃ KSMain.Edge n) (i j : Fin n) : Option (Fin N) :=
  if h : i < j then some (index.symm ⟨(i, j), h⟩)
  else if h : j < i then some (index.symm ⟨(j, i), h⟩)
  else none

private theorem offCoordinate_symm (index : Fin N ≃ KSMain.Edge n) (i j : Fin n) :
    offCoordinate index i j = offCoordinate index j i := by
  by_cases h : i < j
  · simp [offCoordinate, h, not_lt_of_ge h.le]
  · simp [offCoordinate, h]

/-- Off-diagonal coordinates of a symmetric unit-diagonal matrix, followed by
one height coordinate for the residual constraint. -/
private def corrLinear (index : Fin N ≃ KSMain.Edge n) :
    (Fin (N + 1) → R) →ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun z := Matrix.of fun i j => ((offCoordinate index i j).map (fun k => z k.castSucc)).getD 0
  map_add' z w := by
    ext i j
    cases h : offCoordinate index i j <;> simp [h]
  map_smul' a z := by
    ext i j
    cases h : offCoordinate index i j <;> simp [h]

/-- The elliptope chart inserts a unit diagonal exactly. -/
def corrMatrix (index : Fin N ≃ KSMain.Edge n) (z : Fin (N + 1) → R) :
    Matrix (Fin n) (Fin n) R := 1 + corrLinear index z

theorem corrMatrix_diag (index : Fin N ≃ KSMain.Edge n) (z : Fin (N + 1) → R) (i : Fin n) :
    corrMatrix index z i i = 1 := by
  simp [corrMatrix, corrLinear, offCoordinate]

theorem corrMatrix_isSymm (index : Fin N ≃ KSMain.Edge n) (z : Fin (N + 1) → R) :
    (corrMatrix index z).IsSymm := by
  apply IsSymm.ext
  intro i j
  simp [corrMatrix, corrLinear, offCoordinate_symm index j i, Matrix.one_apply, eq_comm]

/-- The exact rational signs or any other linear sketch coefficients. -/
def sketch (T : Fin p → Fin n → Fin n → R) :
    Matrix (Fin n) (Fin n) R →ₗ[R] (Fin p → R) where
  toFun X l := ∑ i, ∑ j, T l i j * X i j
  map_add' X Y := by
    ext l
    simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib, Pi.add_apply]
  map_smul' c X := by
    ext l
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Pi.smul_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def height {N : ℕ} : (Fin (N + 1) → R) →ₗ[R] R where
  toFun z := z (Fin.last N)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem normalizedSchur_add {p : ℕ} (s t : R) (v w : Fin p → R) :
    normalizedSchur (s + t) (v + w) = normalizedSchur s v + normalizedSchur t w := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [normalizedSchur, Matrix.fromBlocks, Matrix.diagonal_apply, mul_add]
  split_ifs <;> simp_all

private theorem normalizedSchur_smul {p : ℕ} (a t : R) (v : Fin p → R) :
    normalizedSchur (a * t) (a • v) = a • normalizedSchur t v := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [normalizedSchur, Matrix.fromBlocks, Matrix.diagonal_apply, mul_left_comm]

private theorem schurFin_add {p : ℕ} (s t : R) (v w : Fin p → R) :
    normalizedSchurFin (s + t) (v + w) = normalizedSchurFin s v + normalizedSchurFin t w := by
  unfold normalizedSchurFin
  rw [normalizedSchur_add]
  rfl

private theorem schurFin_smul {p : ℕ} (a t : R) (v : Fin p → R) :
    normalizedSchurFin (a * t) (a • v) = a • normalizedSchurFin t v := by
  unfold normalizedSchurFin
  rw [normalizedSchur_smul]
  rfl

private def schurLinear {p : ℕ} :
    (R × (Fin p → R)) →ₗ[R] Matrix (Fin (1 + p)) (Fin (1 + p)) R where
  toFun v := normalizedSchurFin v.1 v.2
  map_add' v w := schurFin_add v.1 w.1 v.2 w.2
  map_smul' a v := schurFin_smul a v.1 v.2

private def residualLinear (index : Fin N ≃ KSMain.Edge n)
    (T : Fin p → Fin n → Fin n → R) :
    (Fin (N + 1) → R) →ₗ[R] Matrix (Fin (1 + p)) (Fin (1 + p)) R :=
  schurLinear.comp (height.prod ((sketch T).comp (corrLinear index)))

/-- The cone with zero shift implements decoding. A shift of one half
implements the positive-part penalty in the score evaluator. -/
def coneMatrix (index : Fin N ≃ KSMain.Edge n) (T : Fin p → Fin n → Fin n → R)
    (w : Fin p → R) (shift : R) (z : Fin (N + 1) → R) :
    Matrix (Fin (1 + p)) (Fin (1 + p)) R :=
  normalizedSchurFin (height z + shift) (sketch T (corrMatrix index z) - w)

private theorem sum_stdBasis {d : ℕ} (z : Fin d → R) :
    ∑ k, z k • (Pi.single k (1 : R) : Fin d → R) = z := by
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
  simp

private theorem pencil_basis {d m : ℕ} (B : Matrix (Fin m) (Fin m) R)
    (F : (Fin d → R) →ₗ[R] Matrix (Fin m) (Fin m) R) (z : Fin d → R) :
    psdPencil B (fun k => F (Pi.single k 1)) z = B + F z := by
  unfold psdPencil
  simp only [← map_smul, ← map_sum, sum_stdBasis]

/-- Coefficient matrices in the affine elliptope constraint. -/
def corrCoefficients (index : Fin N ≃ KSMain.Edge n) (k : Fin (N + 1)) :
    Matrix (Fin n) (Fin n) R := corrLinear index (Pi.single k 1)

/-- Coefficient matrices in the affine residual cone constraint. -/
def coneCoefficients (index : Fin N ≃ KSMain.Edge n) (T : Fin p → Fin n → Fin n → R)
    (k : Fin (N + 1)) : Matrix (Fin (1 + p)) (Fin (1 + p)) R :=
  residualLinear index T (Pi.single k 1)

/-- Constant matrix in the affine residual cone constraint. -/
def coneConstant (T : Fin p → Fin n → Fin n → R) (w : Fin p → R) (shift : R) :
    Matrix (Fin (1 + p)) (Fin (1 + p)) R :=
  normalizedSchurFin shift (sketch T 1 - w)

theorem corrPencil_eq (index : Fin N ≃ KSMain.Edge n) (z : Fin (N + 1) → R) :
    psdPencil 1 (corrCoefficients index) z = corrMatrix index z :=
  pencil_basis 1 (corrLinear index) z

theorem conePencil_eq (index : Fin N ≃ KSMain.Edge n) (T : Fin p → Fin n → Fin n → R)
    (w : Fin p → R) (shift : R) (z : Fin (N + 1) → R) :
    psdPencil (coneConstant T w shift) (coneCoefficients index T) z =
      coneMatrix index T w shift z := by
  change psdPencil (coneConstant T w shift)
    (fun k => residualLinear index T (Pi.single k 1)) z = _
  rw [pencil_basis]
  change normalizedSchurFin shift (sketch T 1 - w) +
    normalizedSchurFin (height z) (sketch T (corrLinear index z)) = _
  rw [← schurFin_add]
  unfold coneMatrix corrMatrix
  rw [map_add]
  congr 1
  · ring
  · abel

theorem corrCoefficients_isSymm (index : Fin N ≃ KSMain.Edge n) (k : Fin (N + 1)) :
    (corrCoefficients (R := R) index k).IsSymm := by
  apply IsSymm.ext
  intro i j
  simp [corrCoefficients, corrLinear, offCoordinate_symm index j i]

theorem coneCoefficients_isSymm (index : Fin N ≃ KSMain.Edge n) (T : Fin p → Fin n → Fin n → R)
    (k : Fin (N + 1)) : (coneCoefficients index T k).IsSymm :=
  normalizedSchurFin_isSymm _ _

theorem coneConstant_isSymm (T : Fin p → Fin n → Fin n → R) (w : Fin p → R) (shift : R) :
    (coneConstant T w shift).IsSymm := normalizedSchurFin_isSymm _ _

/-- Both semidefinite bodies of the finite algorithm use this definition.
The score uses `shift = 1/2` and the decoder uses `shift = 0`. -/
def body (index : Fin N ≃ KSMain.Edge n) (T : Fin p → Fin n → Fin n → ℝ)
    (w : Fin p → ℝ) (shift H : ℝ) : Set (Fin (N + 1) → ℝ) :=
  {z | (corrMatrix index z).PosSemidef ∧ 0 ≤ height z ∧ height z ≤ H ∧
    (coneMatrix index T w shift z).PosSemidef}

theorem mem_body_iff (hp : 0 < p) (index : Fin N ≃ KSMain.Edge n) (T : Fin p → Fin n → Fin n → ℝ)
    (w : Fin p → ℝ) (shift H : ℝ) (z : Fin (N + 1) → ℝ) :
    z ∈ body index T w shift H ↔
      (corrMatrix index z).PosSemidef ∧ 0 ≤ height z ∧ height z ≤ H ∧
      Cited.eNorm (sketch T (corrMatrix index z) - w) / Real.sqrt p ≤ height z + shift := by
  simp only [body, Set.mem_ofPred_eq, coneMatrix, normalizedSchurFin_psd_iff hp]

/-- Lift a unit-diagonal matrix to its off-diagonal coordinates and a chosen height. -/
def pointOf (index : Fin N ≃ KSMain.Edge n) (X : Matrix (Fin n) (Fin n) R) (t : R) :
    Fin (N + 1) → R :=
  Fin.lastCases t (fun k => X (index k).val.1 (index k).val.2)

@[simp] theorem height_pointOf (index : Fin N ≃ KSMain.Edge n)
    (X : Matrix (Fin n) (Fin n) R) (t : R) : height (pointOf index X t) = t := by
  simp [height, pointOf]

theorem corrMatrix_off (index : Fin N ≃ KSMain.Edge n) (z : Fin (N + 1) → R)
    {i j : Fin n} (h : i < j) :
    corrMatrix index z i j = z (index.symm ⟨(i, j), h⟩).castSucc := by
  simp [corrMatrix, corrLinear, offCoordinate, h, h.ne]

theorem corrMatrix_pointOf (index : Fin N ≃ KSMain.Edge n)
    (X : Matrix (Fin n) (Fin n) R) (hX : X.IsSymm) (hdiag : ∀ i, X i i = 1) (t : R) :
    corrMatrix index (pointOf index X t) = X := by
  ext i j
  rcases lt_trichotomy i j with h | h | h
  · rw [corrMatrix_off index _ h]
    simp [pointOf]
  · subst j
    rw [corrMatrix_diag, hdiag]
  · calc
      _ = corrMatrix index (pointOf index X t) j i :=
        (corrMatrix_isSymm index (pointOf index X t)).apply j i
      _ = X j i := by rw [corrMatrix_off index _ h]; simp [pointOf]
      _ = X i j := hX.apply i j

private theorem cast_identity {m : ℕ} :
    (1 : Matrix (Fin m) (Fin m) ℚ).map (Rat.castHom ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.map_apply, Matrix.one_apply, h]

private theorem cast_single {m : ℕ} (k : Fin m) :
    Cited.toReal (Pi.single k (1 : ℚ)) = Pi.single k (1 : ℝ) := by
  funext i
  by_cases h : i = k <;> simp [Cited.toReal, h]

private theorem corrLinear_ratCast (index : Fin N ≃ KSMain.Edge n) (z : Fin (N + 1) → ℚ) :
    (corrLinear index z).map (Rat.castHom ℝ) = corrLinear index (Cited.toReal z) := by
  ext i j
  cases h : offCoordinate index i j <;> simp [corrLinear, Matrix.map_apply, h, Cited.toReal]

theorem corrCoefficients_ratCast (index : Fin N ≃ KSMain.Edge n) (k : Fin (N + 1)) :
    (corrCoefficients (R := ℚ) index k).map (Rat.castHom ℝ) = corrCoefficients (R := ℝ) index k := by
  change (corrLinear index (Pi.single k (1 : ℚ))).map (Rat.castHom ℝ) =
    corrLinear index (Pi.single k (1 : ℝ))
  rw [corrLinear_ratCast, cast_single]

/-- The real coefficients of a rational sketch. -/
def realSketch (T : Fin p → Fin n → Fin n → ℚ) : Fin p → Fin n → Fin n → ℝ :=
  fun l i j => (T l i j : ℝ)

theorem sketch_ratCast (T : Fin p → Fin n → Fin n → ℚ) (X : Matrix (Fin n) (Fin n) ℚ) :
    Cited.toReal (sketch T X) = sketch (realSketch T) (X.map (Rat.castHom ℝ)) := by
  funext l
  change (((∑ i, ∑ j, T l i j * X i j) : ℚ) : ℝ) = _
  push_cast
  rfl

theorem coneCoefficients_ratCast (index : Fin N ≃ KSMain.Edge n)
    (T : Fin p → Fin n → Fin n → ℚ) (k : Fin (N + 1)) :
    (coneCoefficients index T k).map (Rat.castHom ℝ) =
      coneCoefficients index (realSketch T) k := by
  let z : Fin (N + 1) → ℚ := Pi.single k 1
  have hz : Cited.toReal z = Pi.single k (1 : ℝ) := cast_single k
  have hh : ((height z : ℚ) : ℝ) = height (Pi.single k (1 : ℝ)) :=
    congrFun hz (Fin.last N)
  change (normalizedSchurFin (height z) (sketch T (corrLinear index z))).map (Rat.castHom ℝ) =
    normalizedSchurFin (height (Pi.single k (1 : ℝ)))
      (sketch (realSketch T) (corrLinear index (Pi.single k (1 : ℝ))))
  rw [normalizedSchurFin_ratCast, hh, sketch_ratCast, corrLinear_ratCast, hz]

theorem coneConstant_ratCast (T : Fin p → Fin n → Fin n → ℚ) (w : Fin p → ℚ) (shift : ℚ) :
    (coneConstant T w shift).map (Rat.castHom ℝ) =
      coneConstant (realSketch T) (Cited.toReal w) (shift : ℝ) := by
  unfold coneConstant
  rw [normalizedSchurFin_ratCast]
  congr 1
  funext l
  have hsk := congrFun (sketch_ratCast T 1) l
  rw [cast_identity] at hsk
  change (((sketch T 1 l - w l) : ℚ) : ℝ) =
    sketch (realSketch T) 1 l - (w l : ℝ)
  rw [Rat.cast_sub]
  exact congrArg (fun z : ℝ => z - (w l : ℝ)) hsk

/-- Exact rational separation for the elliptope constraint of either lifted body. -/
theorem corrCut_spec (index : Fin N ≃ KSMain.Edge n)
    (T : Fin p → Fin n → Fin n → ℝ) (w : Fin p → ℝ) (shift H : ℝ) (y : Fin (N + 1) → ℚ) :
    match psdPencilSeparate (1 : Matrix (Fin n) (Fin n) ℚ) (corrCoefficients index) y with
    | none => (corrMatrix index (Cited.toReal y)).PosSemidef
    | some c => A24.CutValid (body index T w shift H) y c := by
  have h := psdPencilSeparate_spec (1 : Matrix (Fin n) (Fin n) ℚ)
    (corrCoefficients index) isSymm_one (corrCoefficients_isSymm index) y
    (K := body index T w shift H) (fun z hz => by
      simp only [cast_identity, corrCoefficients_ratCast, corrPencil_eq]
      exact hz.1)
  cases e : psdPencilSeparate (1 : Matrix (Fin n) (Fin n) ℚ) (corrCoefficients index) y <;>
    simpa only [e, cast_identity, corrCoefficients_ratCast, corrPencil_eq] using h

/-- Exact rational separation for the residual constraint. This is the score
cone at `shift=1/2` and the decoder cone at `shift=0`. -/
theorem coneCut_spec (index : Fin N ≃ KSMain.Edge n)
    (T : Fin p → Fin n → Fin n → ℚ) (w : Fin p → ℚ) (shift H : ℚ) (y : Fin (N + 1) → ℚ) :
    match psdPencilSeparate (coneConstant T w shift) (coneCoefficients index T) y with
    | none => (coneMatrix index (realSketch T) (Cited.toReal w) (shift : ℝ) (Cited.toReal y)).PosSemidef
    | some c => A24.CutValid
        (body index (realSketch T) (Cited.toReal w) (shift : ℝ) (H : ℝ)) y c := by
  have h := psdPencilSeparate_spec (coneConstant T w shift) (coneCoefficients index T)
    (coneConstant_isSymm T w shift) (coneCoefficients_isSymm index T) y
    (K := body index (realSketch T) (Cited.toReal w) (shift : ℝ) (H : ℝ))
    (fun z hz => by
      simp only [coneConstant_ratCast, coneCoefficients_ratCast, conePencil_eq]
      exact hz.2.2.2)
  cases e : psdPencilSeparate (coneConstant T w shift) (coneCoefficients index T) y <;>
    simpa only [e, coneConstant_ratCast, coneCoefficients_ratCast, conePencil_eq] using h

end PurePrivacy1694.SBMPartial.A18
