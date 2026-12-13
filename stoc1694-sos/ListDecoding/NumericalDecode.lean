module

public import ListDecoding.Recovery
public import ListDecoding.StableRecovery
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Numerical decoding on the omitted subspace

Algorithm A.48 uses the degree-four recovery program and exact rational plane
rotations. For Lemma A.49 (`lem:approxdecoding`), an elementary dimension
argument compares the largest discarded diagonal entry with the corresponding
eigenvalue of the reference matrix.
-/

@[expose] public section

open Matrix Finset MaxCut
open scoped BigOperators

namespace ListDecoding.NumericalDecode

open ListDecoding.SpectralDecode
open ListDecoding.Recovery
open ListDecoding.StableRecovery

variable {d k : ℕ}

/-- A Rayleigh form is bounded in absolute value by the Frobenius norm times the
vector's squared Euclidean norm. -/
theorem abs_quad_le_frob (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    |x ⬝ᵥ (A *ᵥ x)| ≤ frobNorm A * (x ⬝ᵥ x) := by
  let X := Matrix.vecMulVec x x
  have hquad : frob A X = x ⬝ᵥ (A *ᵥ x) := by
    simp only [frob, X, Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hXX : frob X X = (x ⬝ᵥ x) ^ 2 := by
    simp only [frob, X, Matrix.vecMulVec_apply, dotProduct, pow_two, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hX : frobNorm X = x ⬝ᵥ x := by
    rw [frobNorm, hXX, Real.sqrt_sq (dot_self_nonneg x)]
  rw [← hquad, ← hX]
  exact abs_frob_le _ _

private theorem bound_quad_difference (A B : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ)
    (hx : x ⬝ᵥ x = 1) {ε : ℝ} (hF : frobNorm (A - B) ≤ ε) :
    x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x) + ε ∧
    x ⬝ᵥ (B *ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) + ε := by
  have h := abs_quad_le_frob (A - B) x
  rw [Matrix.sub_mulVec, dotProduct_sub, hx, mul_one] at h
  have hh := abs_le.mp (h.trans hF)
  constructor <;> linarith [hh.1, hh.2]

private theorem dot_mulVec_preserved (U : Matrix (Fin d) (Fin d) ℝ)
    (hU : Uᵀ * U = 1) (x : Fin d → ℝ) :
    (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = x ⬝ᵥ x := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]

private theorem quad_in_frame (A U : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    x ⬝ᵥ ((Uᵀ * A * U) *ᵥ x) = (U *ᵥ x) ⬝ᵥ (A *ᵥ (U *ᵥ x)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.transpose_transpose]

private theorem diagonal_quad (a x : Fin d → ℝ) :
    x ⬝ᵥ (Matrix.diagonal a *ᵥ x) = ∑ i, a i * (x i) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem diagonal_quad_le {a x : Fin d → ℝ} (I : Finset (Fin d)) {c : ℝ}
    (hx : x ⬝ᵥ x = 1) (hzero : ∀ i ∈ I, x i = 0) (hle : ∀ i ∉ I, a i ≤ c) :
    x ⬝ᵥ (Matrix.diagonal a *ᵥ x) ≤ c := by
  rw [diagonal_quad]
  have hs : (∑ i, x i ^ 2) = 1 := by simpa only [sq, dotProduct] using hx
  have h : (∑ i, c * x i ^ 2) = c := by
    rw [← Finset.mul_sum, hs, mul_one]
  rw [← h]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ I
  · simp [hzero i hi]
  · exact mul_le_mul_of_nonneg_right (hle i hi) (sq_nonneg _)

private theorem le_diagonal_quad {a x : Fin d → ℝ} (I : Finset (Fin d)) {c : ℝ}
    (hx : x ⬝ᵥ x = 1) (hzero : ∀ i ∉ I, x i = 0) (hle : ∀ i ∈ I, c ≤ a i) :
    c ≤ x ⬝ᵥ (Matrix.diagonal a *ᵥ x) := by
  rw [diagonal_quad]
  have hs : (∑ i, x i ^ 2) = 1 := by simpa only [sq, dotProduct] using hx
  have h : (∑ i, c * x i ^ 2) = c := by
    rw [← Finset.mul_sum, hs, mul_one]
  rw [← h]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ I
  · exact mul_le_mul_of_nonneg_right (hle i hi) (sq_nonneg _)
  · simp [hzero i hi]

private theorem dot_self_pos {x : Fin d → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  have hex : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i, hi⟩ := hex
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

private theorem exists_unit_ker_supported {r : ℕ} (A : Matrix (Fin r) (Fin d) ℝ)
    (I : Finset (Fin d)) (hI : r < I.card) :
    ∃ x : Fin d → ℝ, x ⬝ᵥ x = 1 ∧ (∀ i ∉ I, x i = 0) ∧ A *ᵥ x = 0 := by
  let B : Matrix (Fin r) I ℝ := A.submatrix id Subtype.val
  let L := B.mulVecLin
  have hnot : ¬ Function.Injective L := by
    intro h
    have hdim := LinearMap.finrank_le_finrank_of_injective h
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] at hdim
    omega
  have hker : LinearMap.ker L ≠ ⊥ := fun h => hnot (LinearMap.ker_eq_bot.mp h)
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp hker
  let x₀ (i : Fin d) : ℝ := if hi : i ∈ I then y ⟨i, hi⟩ else 0
  have hx₀ : x₀ ≠ 0 := by
    intro h
    apply hy0
    funext i
    simpa [x₀, i.property] using congrFun h i.val
  have hx₀L : A *ᵥ x₀ = 0 := by
    have hy' : B *ᵥ y = 0 := LinearMap.mem_ker.mp hy
    ext j
    have he := congrFun hy' j
    change (∑ i, A j i.val * y i) = 0 at he
    change (∑ i, A j i * x₀ i) = 0
    have hsum : (∑ i, A j i * x₀ i) = ∑ i ∈ I, A j i * x₀ i := by
      exact Finset.sum_subset (Finset.subset_univ I) (fun i _ hi => by simp [x₀, hi]) |>.symm
    rw [hsum]
    rw [← Finset.sum_attach] 
    change (∑ i : I, A j i.val * x₀ i.val) = 0
    simpa [x₀] using he
  let q := Real.sqrt (x₀ ⬝ᵥ x₀)
  have hq : 0 < q := Real.sqrt_pos.mpr (dot_self_pos hx₀)
  refine ⟨q⁻¹ • x₀, ?_, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul]
    have hq₂ : q ^ 2 = x₀ ⬝ᵥ x₀ := Real.sq_sqrt (dot_self_pos hx₀).le
    rw [← hq₂]
    simp only [smul_eq_mul]
    field_simp
  · intro i hi
    simp [x₀, hi]
  · rw [Matrix.mulVec_smul, hx₀L, smul_zero]

private theorem cast_orthogonal_cols {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℚ)
    (hV : Vᵀ * V = 1) :
    (V.map (Rat.castHom ℝ))ᵀ * V.map (Rat.castHom ℝ) = 1 := by
  have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℚ => A.map (Rat.castHom ℝ)) hV
  simpa only [Matrix.map_mul, Matrix.transpose_map, Matrix.map_one _ (map_zero _) (map_one _)] using h

private theorem mulVec_eq_zero_of_projection {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ)
    (hV : Vᵀ * V = 1) (v : Fin m → ℝ) (hv : (V * Vᵀ) *ᵥ v = 0) : Vᵀ *ᵥ v = 0 := by
  calc
    Vᵀ *ᵥ v = (Vᵀ * V) *ᵥ (Vᵀ *ᵥ v) := by rw [hV, Matrix.one_mulVec]
    _ = Vᵀ *ᵥ ((V * Vᵀ) *ᵥ v) := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = 0 := by rw [hv, Matrix.mulVec_zero]

private theorem rational_offDiagonal_frob {X : Matrix (Fin d) (Fin d) ℚ} {ε : ℚ}
    (hε : 0 ≤ ε) (hX : offDiagonalEnergy X ≤ ε ^ 2) :
    let Y := X.map (Rat.castHom ℝ)
    frobNorm (Y - Matrix.diagonal fun i => Y i i) ≤ (ε : ℝ) := by
  let Y := X.map (Rat.castHom ℝ)
  have heq : frobNorm (Y - Matrix.diagonal fun i => Y i i) = Real.sqrt (offDiagonalEnergy X : ℝ) := by
    unfold frobNorm
    congr 1
    unfold frob
    rw [offDiagonalEnergy_eq_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst j
      simp [Y]
    · simp [Y, h, Ne.symm h, pow_two]
  change frobNorm (Y - Matrix.diagonal fun i => Y i i) ≤ (ε : ℝ)
  rw [heq]
  have hXR : (offDiagonalEnergy X : ℝ) ≤ (ε : ℝ) ^ 2 := by exact_mod_cast hX
  exact (Real.sqrt_le_sqrt hXR).trans_eq (Real.sqrt_sq (by exact_mod_cast hε))

/-- The finite subspace step of A.48 returns the rational projector represented by its
exact orthonormal columns. -/
def spectralProjector (A : Matrix (Fin d) (Fin d) ℚ) (δ : ℚ) (r : ℕ) : Matrix (Fin d) (Fin d) ℚ :=
  let V := rationalSpectralColumns A (δ / (d : ℚ)) r
  V * Vᵀ

theorem spectralProjector_isSymm (A : Matrix (Fin d) (Fin d) ℚ) (δ : ℚ) (r : ℕ) :
    (spectralProjector A δ r).IsSymm := by
  simp [spectralProjector, Matrix.IsSymm, Matrix.transpose_mul]

theorem spectralProjector_idempotent (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℚ)
    (hA : A.IsSymm) {δ : ℚ} (hδ : 0 < δ) (r : ℕ) :
    spectralProjector A δ r * spectralProjector A δ r = spectralProjector A δ r := by
  let V := rationalSpectralColumns A (δ / (d : ℚ)) r
  have hδd : 0 < δ / (d : ℚ) := div_pos hδ (by exact_mod_cast hd)
  have hV : Vᵀ * V = 1 := rationalSpectralColumns_orthonormal hd A hA hδd r
  change (V * Vᵀ) * (V * Vᵀ) = V * Vᵀ
  rw [← Matrix.mul_assoc, Matrix.mul_assoc V Vᵀ V, hV, Matrix.mul_one]

theorem spectralProjector_rank (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℚ)
    (hA : A.IsSymm) {δ : ℚ} (hδ : 0 < δ) (r : ℕ) :
    (spectralProjector A δ r).rank = min r d := by
  let V := rationalSpectralColumns A (δ / (d : ℚ)) r
  have hδd : 0 < δ / (d : ℚ) := div_pos hδ (by exact_mod_cast hd)
  have hV : Vᵀ * V = 1 := rationalSpectralColumns_orthonormal hd A hA hδd r
  have hVP : Vᵀ * (V * Vᵀ) * V = 1 := by
    rw [← Matrix.mul_assoc, hV, Matrix.one_mul, hV]
  change (V * Vᵀ).rank = min r d
  refine le_antisymm ((Matrix.rank_mul_le_left _ _).trans V.rank_le_width) ?_
  calc
    min r d = (1 : Matrix (Fin (min r d)) (Fin (min r d)) ℚ).rank := by simp
    _ = (Vᵀ * (V * Vᵀ) * V).rank := congrArg Matrix.rank hVP.symm
    _ ≤ (V * Vᵀ).rank := (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem spectralProjector_ne_zero (hd : 0 < d) {r : ℕ} (hr : 0 < r)
    (A : Matrix (Fin d) (Fin d) ℚ) (hA : A.IsSymm) {δ : ℚ} (hδ : 0 < δ) :
    spectralProjector A δ r ≠ 0 := by
  have ht := spectralProjector_rank hd A hA hδ r
  intro h
  rw [h, Matrix.rank_zero] at ht
  exact (lt_min hr hd).ne ht

/-- The eigenvalue bound on the complement of the computed rational projector.
The stable recovery bound supplies the Frobenius error argument. -/
theorem spectralProjector_complement (hd : 0 < d) {r : ℕ} (hr : 0 < r)
    (A : Matrix (Fin d) (Fin d) ℚ) (hA : A.IsSymm) {δ : ℚ} (hδ : 0 < δ)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) {γ : ℝ}
    (hγ : frobNorm (A.map (Rat.castHom ℝ) - M) ≤ γ)
    (v : Fin d → ℝ) (hv : v ⬝ᵥ v = 1)
    (hProj : (spectralProjector A δ r).map (Rat.castHom ℝ) *ᵥ v = 0) :
    ∃ hd' : r < Fintype.card (Fin d),
      v ⬝ᵥ (M *ᵥ v) ≤ hM.eigenvalues₀ ⟨r, hd'⟩ + 2 * γ + (δ : ℝ) := by
  classical
  let εq := δ / (d : ℚ)
  let ε : ℝ := εq
  have hεq : 0 < εq := div_pos hδ (by exact_mod_cast hd)
  let R := rationalDiagonalize A εq
  let X := R.1
  let Y := X.map (Rat.castHom ℝ)
  let N := A.map (Rat.castHom ℝ)
  let U := R.2.map (Rat.castHom ℝ)
  let W := (rationalSpectralColumns A εq r).map (Rat.castHom ℝ)
  have hR := rationalDiagonalize_correct hd A hA hεq
  change R.2ᵀ * R.2 = 1 ∧ R.2 * R.2ᵀ = 1 ∧ X = R.2ᵀ * A * R.2 ∧
    offDiagonalEnergy X ≤ εq ^ 2 at hR
  obtain ⟨hUq₁, hUq₂, hXq, hXerr⟩ := hR
  have hU₁ : Uᵀ * U = 1 := cast_orthogonal_cols R.2 hUq₁
  have hU₂ : U * Uᵀ = 1 := by
    have h := cast_orthogonal_cols (R.2ᵀ) (by simpa only [Matrix.transpose_transpose] using hUq₂)
    simpa only [U, Matrix.transpose_map, Matrix.transpose_transpose] using h
  have hY : Y = Uᵀ * N * U := by
    have h := congrArg (fun B : Matrix (Fin d) (Fin d) ℚ => B.map (Rat.castHom ℝ)) hXq
    simpa only [Y, U, N, Matrix.map_mul, Matrix.transpose_map] using h
  have hW : Wᵀ * W = 1 := cast_orthogonal_cols _ (rationalSpectralColumns_orthonormal hd A hA hεq r)
  have hProj' : (W * Wᵀ) *ᵥ v = 0 := by
    simpa only [spectralProjector, Matrix.map_mul, Matrix.transpose_map, W, εq] using hProj
  have hWv := mulVec_eq_zero_of_projection W hW v hProj'
  let x := Uᵀ *ᵥ v
  have hx : x ⬝ᵥ x = 1 := (dot_mulVec_preserved Uᵀ
    (by simpa only [Matrix.transpose_transpose] using hU₂) v).trans hv
  have hUx : U *ᵥ x = v := by unfold x; rw [Matrix.mulVec_mulVec, hU₂, Matrix.one_mulVec]
  let I := (topDiagonalIndices X r).toFinset
  have hIcard : I.card = min r d :=
    (List.toFinset_card_of_nodup (topDiagonalIndices_nodup X r)).trans (topDiagonalIndices_length X r)
  have hxzero : ∀ i ∈ I, x i = 0 := by
    intro i hi
    obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hi)
    let col : Fin (min r d) := ⟨j, by rwa [topDiagonalIndices_length] at hj⟩
    have heq : topDiagonalIndex X r col = i := hji
    have hh := congrFun hWv col
    change x (topDiagonalIndex X r col) = 0 at hh
    rwa [heq] at hh
  have hrd : r < d := by
    by_contra! h
    have hIfull : I = Finset.univ := Finset.eq_univ_of_card I (by simpa [Nat.min_eq_right h] using hIcard)
    have hx0 : x = 0 := funext fun i => hxzero i (by simp [hIfull])
    rw [hx0, zero_dotProduct] at hx
    norm_num at hx
  have hrCard : r < Fintype.card (Fin d) := by simpa using hrd
  let j₀ : Fin (Fintype.card (Fin d)) := ⟨r, hrCard⟩
  refine ⟨hrCard, ?_⟩
  have hnon : Iᶜ.Nonempty := by
    by_contra! h
    have hi : I = Finset.univ := by
      simpa using congrArg (fun J : Finset (Fin d) => Jᶜ) h
    rw [hi, Finset.card_univ, Fintype.card_fin, Nat.min_eq_left hrd.le] at hIcard
    omega
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image Iᶜ (fun i => X i i) hnon
  have hi₀' : i₀ ∉ I := by simpa using hi₀
  let c : ℝ := X i₀ i₀
  let D := Matrix.diagonal fun i => Y i i
  have hres : frobNorm (Y - D) ≤ ε := rational_offDiagonal_frob hεq.le hXerr
  have hyv : x ⬝ᵥ (Y *ᵥ x) = v ⬝ᵥ (N *ᵥ v) := by rw [hY, quad_in_frame, hUx]
  have hvDiag : x ⬝ᵥ (D *ᵥ x) ≤ c := diagonal_quad_le I hx hxzero (fun i hi => by
    change (X i i : ℝ) ≤ (X i₀ i₀ : ℝ)
    exact_mod_cast hmax i (by simpa using hi))
  have hvClose := (bound_quad_difference Y D x hx hres).1
  rw [hyv] at hvClose
  let J := insert i₀ I
  have hJcard : r < J.card := by
    unfold J
    rw [Finset.card_insert_of_notMem hi₀', hIcard, Nat.min_eq_left hrd.le]
    omega
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d := Fintype.equivOfCardEq (Fintype.card_fin _)
  let top (i : Fin r) : Fin d := e ⟨i.val, i.isLt.trans hrCard⟩
  let K := ((eigU hM)ᵀ * U).submatrix top id
  obtain ⟨z, hz, hzout, hKz⟩ := exists_unit_ker_supported K J hJcard
  let w := U *ᵥ z
  have hw : w ⬝ᵥ w = 1 := (dot_mulVec_preserved U hU₁ z).trans hz
  have hcoord (i : Fin r) : eigCoord hM w (top i) = 0 := by
    have h := congrFun hKz i
    unfold eigCoord w
    rw [Matrix.mulVec_mulVec]
    exact h
  have hwM : w ⬝ᵥ (M *ᵥ w) ≤ hM.eigenvalues₀ j₀ := by
    rw [quad_eq_sum hM]
    have hS : (∑ i, hM.eigenvalues₀ j₀ * (eigCoord hM w i) ^ 2) = hM.eigenvalues₀ j₀ := by
      rw [← Finset.mul_sum, sum_eigCoord_sq, hw, mul_one]
    rw [← hS]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hitop : (e.symm i).val < r
    · let p : Fin r := ⟨(e.symm i).val, hitop⟩
      have hp : top p = i := by
        unfold top p
        exact e.apply_symm_apply i
      have h0 := hcoord p
      rw [hp] at h0
      simp [h0]
    · have hcut : j₀ ≤ e.symm i := Nat.le_of_not_gt hitop
      exact mul_le_mul_of_nonneg_right (hM.eigenvalues₀_antitone hcut) (sq_nonneg _)
  have hDz : c ≤ z ⬝ᵥ (D *ᵥ z) := le_diagonal_quad J hz hzout (fun i hi => by
    change (X i₀ i₀ : ℝ) ≤ (X i i : ℝ)
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact le_rfl
    · exact_mod_cast topDiagonalIndices_order X r (List.mem_toFinset.mp hi)
        (fun h => hi₀' (List.mem_toFinset.mpr h)))
  have hzClose := (bound_quad_difference Y D z hz hres).2
  have hyw : z ⬝ᵥ (Y *ᵥ z) = w ⬝ᵥ (N *ᵥ w) := by rw [hY, quad_in_frame]
  rw [hyw] at hzClose
  have hwClose := (bound_quad_difference N M w hw hγ).1
  have hvClose' := (bound_quad_difference N M v hv hγ).2
  have hεsmall : 2 * ε ≤ (δ : ℝ) := by
    have hd2 : 2 ≤ d := by omega
    have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    have hδR : (0 : ℝ) ≤ δ := by exact_mod_cast hδ.le
    unfold ε εq
    push_cast
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    rw [mul_comm (δ : ℝ)]
    exact mul_le_mul_of_nonneg_right hdR hδR
  change v ⬝ᵥ (M *ᵥ v) ≤ hM.eigenvalues₀ j₀ + 2 * γ + (δ : ℝ)
  linarith only [hεsmall, hDz, hzClose, hwClose, hwM, hvDiag, hvClose, hvClose']

/-- Apply the two finite steps of Algorithm A.48 at the precisions of Lemma A.49. -/
def approximateDecodeWith (solve : SoS.Solver.Input → SoS.Solver.Output)
    (Z : Fin k → Matrix (Fin d) (Fin d) ℚ) (θ : Fin k → ℚ) (η B : ℚ) (r : ℕ) :
    Matrix (Fin d) (Fin d) ℚ :=
  (runRecoveryWith solve Z θ (3 * η / 2) B (η / 16)).elim 0
    (fun out => spectralProjector (readRecovery d out) (η / 16) r)

/-- Lemma A.49 (`lem:approxdecoding`) for positive rank. The index `r` of
`eigenvalues₀` is the paper's `λ_{r+1}`. -/
theorem approximateDecode_correct
    (solve : SoS.Solver.Input → SoS.Solver.Output)
    (Z : Fin k → Matrix (Fin d) (Fin d) ℚ) (θ : Fin k → ℚ) {η : ℚ} (hη : 0 < η)
    (B : ℚ) {s r : ℕ} (hs : 1 ≤ s) (hr : 0 < r) (hd : 0 < d)
    (hRip : RIP (realSketch Z) (4 * s) (1 / 10))
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) (I : Finset (Fin d)) (hI : I.card ≤ s)
    (hMbound : nuclear hM ≤ (B : ℝ))
    (hMsk : ‖sketch (realSketch Z) M - realTarget θ‖ ≤ 5 * (η : ℝ) / 4)
    (hSol : CorrectRecovery Z θ (3 * η / 2) B (η / 16)
      (runRecoveryWith solve Z θ (3 * η / 2) B (η / 16))) :
    let P := approximateDecodeWith solve Z θ η B r
    P ≠ 0 ∧
      ∀ v : Fin d → ℝ, v ⬝ᵥ v = 1 → P.map (Rat.castHom ℝ) *ᵥ v = 0 →
        ∃ hi : r < Fintype.card (Fin d), v ⬝ᵥ (M *ᵥ v) ≤
          hM.eigenvalues₀ ⟨r, hi⟩ + 2 * (37 * (η : ℝ) / 4 + 2 * nuclearTail hM I / Real.sqrt s) +
            (η : ℝ) / 16 := by
  let out := runRecoveryWith solve Z θ (3 * η / 2) B (η / 16)
  let ρ := (3 * η / 2 : ℚ)
  let δ := (η / 16 : ℚ)
  have hηR : 0 < (η : ℝ) := by exact_mod_cast hη
  have hρR : (ρ : ℝ) = 3 * (η : ℝ) / 2 := by norm_num [ρ]
  have hδR : (δ : ℝ) = (η : ℝ) / 16 := by norm_num [δ]
  have hδ : 0 < δ := div_pos hη (by decide)
  have hMd : ‖sketch (realSketch Z) M - realTarget θ‖ ≤ (ρ : ℝ) := by
    rw [hρR]
    linarith
  change CorrectRecovery Z θ ρ B δ out at hSol
  have heq : approximateDecodeWith solve Z θ η B r =
      out.elim 0 (fun raw => spectralProjector (readRecovery d raw) δ r) := rfl
  dsimp only
  rw [heq]
  generalize _hOut : out = output at hSol ⊢
  cases output with
  | none => exact (not_lt_of_ge hMd (hSol M hM hMbound)).elim
  | some raw =>
    obtain ⟨hN, hNsk, hNopt⟩ := hSol
    let N := (readRecovery d raw).map (Rat.castHom ℝ)
    change N.IsHermitian at hN
    change ‖sketch (realSketch Z) N - realTarget θ‖ ≤ (ρ : ℝ) + δ at hNsk
    have hnuc : nuclear hN ≤ nuclear hM + (δ : ℝ) := hNopt M hM hMbound hMd
    have hδ' : 0 ≤ (δ : ℝ) := by exact_mod_cast hδ.le
    have hErr := stableRecovery hs hRip hM hN I hI (realTarget θ) hδ' hMd hNsk hnuc
    have hEq : 6 * (ρ : ℝ) + 4 * (δ : ℝ) + 2 * nuclearTail hM I / Real.sqrt s =
        37 * (η : ℝ) / 4 + 2 * nuclearTail hM I / Real.sqrt s := by
      rw [hρR, hδR]
      ring
    rw [hEq] at hErr
    refine ⟨spectralProjector_ne_zero hd hr _ (readRecovery_isSymm d raw) hδ, ?_⟩
    intro v hv hvNull
    obtain ⟨hi, h⟩ := spectralProjector_complement hd hr _ (readRecovery_isSymm d raw) hδ
      hM hErr v hv hvNull
    exact ⟨hi, by simpa only [hδR] using h⟩

/-- The corresponding column output of Algorithm A.48, used to express projected
data in coordinates of the computed subspace. -/
def approximateColumnsWith (solve : SoS.Solver.Input → SoS.Solver.Output)
    (Z : Fin k → Matrix (Fin d) (Fin d) ℚ) (θ : Fin k → ℚ) (η B : ℚ) (r : ℕ) :
    Option (Matrix (Fin d) (Fin (min r d)) ℚ) :=
  (runRecoveryWith solve Z θ (3 * η / 2) B (η / 16)).map fun out =>
    rationalSpectralColumns (readRecovery d out) (η / 16 / (d : ℚ)) r

theorem approximateDecodeWith_eq_columns (solve : SoS.Solver.Input → SoS.Solver.Output)
    (Z : Fin k → Matrix (Fin d) (Fin d) ℚ) (θ : Fin k → ℚ) (η B : ℚ) (r : ℕ) :
    approximateDecodeWith solve Z θ η B r =
      (approximateColumnsWith solve Z θ η B r).elim 0 (fun W => W * Wᵀ) := by
  unfold approximateDecodeWith approximateColumnsWith
  cases runRecoveryWith solve Z θ (3 * η / 2) B (η / 16) <;> rfl

theorem approximateColumns_orthonormal (solve : SoS.Solver.Input → SoS.Solver.Output)
    (Z : Fin k → Matrix (Fin d) (Fin d) ℚ) (θ : Fin k → ℚ) {η : ℚ} (hη : 0 < η)
    (B : ℚ) (r : ℕ) (hd : 0 < d) {W : Matrix (Fin d) (Fin (min r d)) ℚ}
    (hW : approximateColumnsWith solve Z θ η B r = some W) : Wᵀ * W = 1 := by
  unfold approximateColumnsWith at hW
  cases h : runRecoveryWith solve Z θ (3 * η / 2) B (η / 16) with
  | none => simp [h] at hW
  | some out =>
    simp only [h, Option.map_some, Option.some.injEq] at hW
    rw [← hW]
    exact rationalSpectralColumns_orthonormal hd _ (readRecovery_isSymm d out)
      (div_pos (div_pos hη (by decide)) (by exact_mod_cast hd)) r

/-- One verified solver gives the A.49 guarantee uniformly in all decoder parameters. -/
theorem exists_approximateDecoder :
    ∃ (C : ℕ) (solve : SoS.Solver.Input → SoS.Solver.Output),
      Turing.MultiTapeTM.ComputableInTimeAndSpace solve SoS.Solver.encInput SoS.Solver.encOutput
        (SoS.Solver.timeBound C) (fun i => SoS.Solver.timeBound C i + (SoS.Solver.encInput i).length) ∧
      ∀ {d k : ℕ} (Z : Fin k → Matrix (Fin d) (Fin d) ℚ) (θ : Fin k → ℚ)
        {η : ℚ}, 0 < η → ∀ (B : ℚ) {s r : ℕ}, 1 ≤ s → 0 < r → 0 < d →
        RIP (realSketch Z) (4 * s) (1 / 10) →
        ∀ {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) (I : Finset (Fin d)),
        I.card ≤ s → nuclear hM ≤ (B : ℝ) →
        ‖sketch (realSketch Z) M - realTarget θ‖ ≤ 5 * (η : ℝ) / 4 →
        let P := approximateDecodeWith solve Z θ η B r
        P ≠ 0 ∧ ∀ v : Fin d → ℝ, v ⬝ᵥ v = 1 → P.map (Rat.castHom ℝ) *ᵥ v = 0 →
          ∃ hi : r < Fintype.card (Fin d), v ⬝ᵥ (M *ᵥ v) ≤
            hM.eigenvalues₀ ⟨r, hi⟩ + 2 * (37 * (η : ℝ) / 4 + 2 * nuclearTail hM I / Real.sqrt s) +
              (η : ℝ) / 16 := by
  obtain ⟨C, solve, hTM, hsolve⟩ := exists_recovery_solver
  refine ⟨C, solve, hTM, ?_⟩
  intro d k Z θ η hη B s r hs hr hd hRip M hM I hI hMbound hMsk
  have hSol := hsolve Z θ (r := 3 * η / 2) (by positivity) B (δ := η / 16) (by positivity)
  exact approximateDecode_correct solve Z θ hη B hs hr hd hRip hM I hI hMbound hMsk hSol

end ListDecoding.NumericalDecode
