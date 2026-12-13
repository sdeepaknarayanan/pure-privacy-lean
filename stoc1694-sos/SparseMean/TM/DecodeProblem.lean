import SparseMean.Deficit.Decode
import SparseMean.TM.Problem

/-!
# Basis pursuit as a problem of sos-lean's solver

The decoding program `bpSys A θ E Lb B` of `SparseMean/Deficit/Decode.lean` (variables
`BVar d = Fin d ⊕ Fin d`, `inl j = zⱼ`, `inr j = sⱼ`), for rational data, as a problem
`(d + d, 2, (inequalities, []), (∑ⱼ sⱼ, []))` of the solver.

* `bpIdx d : BVar d ≃ Fin (d + d)`: `zⱼ ↦ j`, `sⱼ ↦ d + j` (`finSumFinEquiv`).
* `bpIneqs`, `bpSumSR` (the objective `∑ⱼ sⱼ`), `bpProblem`: computable functions of the
  rational inputs. The inequalities are listed by the codes `bcodes d` in the order `fit, ℓ₁, ball, sⱼ - zⱼ, sⱼ + zⱼ`.
* `system_bpProblem`: the problem's system is `bpSys` (of the casts) renamed along `bpIdx`;
  `objective_bpProblem`: its objective is `bpObj` of the restriction.
* `valid_bpProblem`: the solver's conditions, for `d ≥ 1` and a point `z` with
  `‖A z - θ‖₂ ≤ E` (only used when the fit constraint is a constant, that is when `A = 0`);
  `valid_bpProblem_of_point` takes the hypothesis in the form of `decode_error`.
* `solverAnswer_bpProblem`: a `Correct` output gives `SolverAnswerDeg 2` on `bpSys` for the
  pseudoexpectation `readBp` read from it.
* `decodeOut`: the rational vector `ẑⱼ`, the coefficient of `xⱼ` in the output moments;
  `decodeOut_eq_bpDecode`: it is `bpDecode` of `readBp`.
-/

open MvPolynomial SoS SoS.Solver SparseMean.Deficit
open scoped BigOperators

namespace SparseMean.TM

/-! ### The variables -/

/-- **The enumeration of the variables**: `zⱼ ↦ j`, `sⱼ ↦ d + j`. -/
def bpIdx (d : ℕ) : BVar d ≃ Fin (d + d) := finSumFinEquiv

theorem bpIdx_z {d : ℕ} (j : Fin d) : ((bpIdx d (Sum.inl j) : Fin (d + d)) : ℕ) = j := by
  simp [bpIdx]

theorem bpIdx_s {d : ℕ} (j : Fin d) : ((bpIdx d (Sum.inr j) : Fin (d + d)) : ℕ) = d + j := by
  simp [bpIdx]; omega

/-! ### The raw inequalities and objective -/

/-- The codes of the inequalities. -/
inductive BCode (d : ℕ)
  | fit
  | l1
  | ball
  | lo (j : Fin d)
  | hi (j : Fin d)
  deriving DecidableEq

/-- The inequalities in order: fit, `ℓ₁`, ball, `sⱼ - zⱼ`, `sⱼ + zⱼ`. -/
def bcodes (d : ℕ) : List (BCode d) :=
  [.fit, .l1, .ball] ++ (List.finRange d).map .lo ++ (List.finRange d).map .hi

/-- `∑ⱼ sⱼ`. -/
def bpSumSR (d : ℕ) : RawPoly := (List.finRange d).flatMap fun j : Fin d => rX (d + j)

/-- The residual `(A z - θ)ᵢ`. -/
def bpResR (d : ℕ) {m : ℕ} (A : Fin m → Fin d → ℚ) (θ : Fin m → ℚ) (i : Fin m) : RawPoly :=
  (List.finRange d).flatMap (fun j : Fin d => rsmul (A i j) (rX j)) ++ rC (-(θ i))

/-- `E² - ∑ᵢ (A z - θ)ᵢ²`. -/
def bpFitR (d : ℕ) {m : ℕ} (A : Fin m → Fin d → ℚ) (θ : Fin m → ℚ) (E : ℚ) : RawPoly :=
  rsub (rC (E ^ 2)) ((List.finRange m).flatMap fun i => rmul (bpResR d A θ i) (bpResR d A θ i))

/-- The raw inequality with code `c`. -/
def bcodeRaw (d : ℕ) {m : ℕ} (A : Fin m → Fin d → ℚ) (θ : Fin m → ℚ) (E Lb B : ℚ) :
    BCode d → RawPoly
  | .fit => bpFitR d A θ E
  | .l1 => rsub (rC Lb) (bpSumSR d)
  | .ball => ballR (d + d) B
  | .lo j => rsub (rX (d + j)) (rX j)
  | .hi j => rX (d + j) ++ rX j

/-- The raw inequalities of basis pursuit. -/
def bpIneqs (d : ℕ) {m : ℕ} (A : Fin m → Fin d → ℚ) (θ : Fin m → ℚ) (E Lb B : ℚ) :
    List RawPoly :=
  (bcodes d).map (bcodeRaw d A θ E Lb B)

/-- **The basis-pursuit problem** `(d + d, 2, (inequalities, []), (∑ⱼ sⱼ, []))`. -/
def bpProblem (d : ℕ) {m : ℕ} (A : Fin m → Fin d → ℚ) (θ : Fin m → ℚ) (E Lb B : ℚ) : Problem :=
  (d + d, 2, (bpIneqs d A θ E Lb B, []), (bpSumSR d, []))

theorem isLinear_bpProblem (d : ℕ) {m : ℕ} (A : Fin m → Fin d → ℚ) (θ : Fin m → ℚ)
    (E Lb B : ℚ) : (bpProblem d A θ E Lb B).IsLinear := rfl

/-! ### The real program with rational data -/

variable {d m : ℕ}

/-- `bpSys` for the casts of the rational data. -/
noncomputable def bpSysQ (A : Fin m → Fin d → ℚ) (θ : Fin m → ℚ) (E Lb B : ℚ) : System (BVar d) :=
  bpSys (fun i j => (A i j : ℝ)) (fun i => (θ i : ℝ)) E Lb B

/-- The inequality with code `c`. -/
noncomputable def bcodePoly (A : Fin m → Fin d → ℝ) (θ : Fin m → ℝ) (E Lb B : ℝ) :
    BCode d → MvPolynomial (BVar d) ℝ
  | .fit => bpFit A θ E
  | .l1 => bpL1 Lb
  | .ball => bpBall B
  | .lo j => bpLo j
  | .hi j => bpHi j

theorem mem_bcodes (c : BCode d) : c ∈ bcodes d := by
  cases c <;> simp [bcodes]

theorem bcodes_nodup : (bcodes d).Nodup := by
  rw [bcodes, List.nodup_append, List.nodup_append]
  refine ⟨⟨by simp, (List.nodup_finRange d).map fun _ _ h => BCode.lo.inj h, ?_⟩,
    (List.nodup_finRange d).map fun _ _ h => BCode.hi.inj h, ?_⟩
  · intro a ha b hb
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> simp
  · intro a ha b hb
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
    rcases List.mem_append.1 ha with ha | ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> simp
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 ha
      simp

theorem mem_bpSys_ineq_iff (A : Fin m → Fin d → ℝ) (θ : Fin m → ℝ) (E Lb B : ℝ)
    (p : MvPolynomial (BVar d) ℝ) :
    p ∈ (bpSys A θ E Lb B).ineq ↔ ∃ c, bcodePoly A θ E Lb B c = p := by
  simp only [bpSys, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro (((rfl | rfl | rfl) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    exacts [⟨.fit, rfl⟩, ⟨.l1, rfl⟩, ⟨.ball, rfl⟩, ⟨.lo j, rfl⟩, ⟨.hi j, rfl⟩]
  · rintro ⟨c, rfl⟩
    cases c with
    | fit => exact Or.inl (Or.inl (Or.inl rfl))
    | l1 => exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
    | ball => exact Or.inl (Or.inl (Or.inr (Or.inr rfl)))
    | lo j => exact Or.inl (Or.inr ⟨j, rfl⟩)
    | hi j => exact Or.inr ⟨j, rfl⟩

/-! ### The raw inequalities stand for those of `bpSys` -/

section RawCorrect

theorem toPoly_bpZ (j : Fin d) :
    RawPoly.toPoly (d + d) (rX j) = rename (bpIdx d) (bpZ j) := by
  rw [bpZ, rename_X, ← toPoly_rX, bpIdx_z]

theorem toPoly_bpS (j : Fin d) :
    RawPoly.toPoly (d + d) (rX (d + j)) = rename (bpIdx d) (bpS j) := by
  rw [bpS, rename_X, ← toPoly_rX, bpIdx_s]

theorem toPoly_bpSumSR :
    RawPoly.toPoly (d + d) (bpSumSR d) = rename (bpIdx d) (∑ j, bpS j) := by
  rw [bpSumSR, toPoly_flatMap_finRange, map_sum]
  exact Finset.sum_congr rfl fun j _ => toPoly_bpS j

theorem toPoly_bpResR (A : Fin m → Fin d → ℚ) (θ : Fin m → ℚ) (i : Fin m) :
    RawPoly.toPoly (d + d) (bpResR d A θ i) =
      rename (bpIdx d) (bpRes (fun i j => (A i j : ℝ)) (fun i => (θ i : ℝ)) i) := by
  rw [bpResR, toPoly_append, toPoly_flatMap_finRange, toPoly_rC, bpRes, map_sub, map_sum,
    rename_C, Rat.cast_neg, map_neg, ← sub_eq_add_neg]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [toPoly_rsmul, toPoly_bpZ, map_mul, rename_C]

theorem toPoly_bcodeRaw (A : Fin m → Fin d → ℚ) (θ : Fin m → ℚ) (E Lb B : ℚ) (c : BCode d) :
    RawPoly.toPoly (d + d) (bcodeRaw d A θ E Lb B c) =
      rename (bpIdx d) (bcodePoly (fun i j => (A i j : ℝ)) (fun i => (θ i : ℝ)) E Lb B c) := by
  cases c with
  | fit =>
    rw [bcodeRaw, bcodePoly, bpFitR, toPoly_rsub, toPoly_rC, toPoly_flatMap_finRange, bpFit,
      map_sub, rename_C, map_sum, Rat.cast_pow]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [toPoly_rmul, toPoly_bpResR, map_pow, sq]
  | l1 => rw [bcodeRaw, bcodePoly, toPoly_rsub, toPoly_rC, toPoly_bpSumSR, bpL1, map_sub, rename_C]
  | ball =>
    rw [bcodeRaw, bcodePoly, toPoly_ballR, bpBall, map_sub, rename_C, map_sum]
    simp only [map_pow, rename_X]
    rw [Equiv.sum_comp (bpIdx d) (fun v => (X v : MvPolynomial (Fin (d + d)) ℝ) ^ 2)]
  | lo j => rw [bcodeRaw, bcodePoly, toPoly_rsub, toPoly_bpS, toPoly_bpZ, bpLo, map_sub]
  | hi j => rw [bcodeRaw, bcodePoly, toPoly_append, toPoly_bpS, toPoly_bpZ, bpHi, map_add]

theorem map_toPoly_bpIneqs (A : Fin m → Fin d → ℚ) (θ : Fin m → ℚ) (E Lb B : ℚ) :
    (bpIneqs d A θ E Lb B).map (RawPoly.toPoly (d + d)) = (bcodes d).map fun c =>
      rename (bpIdx d) (bcodePoly (fun i j => (A i j : ℝ)) (fun i => (θ i : ℝ)) E Lb B c) := by
  rw [bpIneqs, List.map_map]
  exact List.map_congr_left fun c _ => toPoly_bcodeRaw A θ E Lb B c

theorem ineqList_bpProblem (A : Fin m → Fin d → ℚ) (θ : Fin m → ℚ) (E Lb B : ℚ) :
    (bpProblem d A θ E Lb B).ineqList = (bcodes d).map fun c =>
      rename (bpIdx d) (bcodePoly (fun i j => (A i j : ℝ)) (fun i => (θ i : ℝ)) E Lb B c) :=
  map_toPoly_bpIneqs A θ E Lb B

/-- **The system of the problem** is `bpSys` of the casts, renamed along `bpIdx`. -/
theorem system_bpProblem (A : Fin m → Fin d → ℚ) (θ : Fin m → ℚ) (E Lb B : ℚ) :
    (bpProblem d A θ E Lb B).system = renSys (bpIdx d) (bpSysQ A θ E Lb B) := by
  refine System.ext (Set.ext fun (f : MvPolynomial (Fin (d + d)) ℝ) => ?_)
    (Set.ext fun (f : MvPolynomial (Fin (d + d)) ℝ) => ?_)
  · change f ∈ (bpIneqs d A θ E Lb B).map (RawPoly.toPoly (d + d)) ↔ _
    rw [map_toPoly_bpIneqs, List.mem_map]
    change _ ↔ f ∈ rename (bpIdx d) '' (bpSysQ A θ E Lb B).ineq
    rw [Set.mem_image]
    constructor
    · rintro ⟨c, -, rfl⟩
      exact ⟨_, (mem_bpSys_ineq_iff _ _ _ _ _ _).2 ⟨c, rfl⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨c, rfl⟩ := (mem_bpSys_ineq_iff _ _ _ _ _ _).1 hp
      exact ⟨c, mem_bcodes c, rfl⟩
  · change f ∈ ([] : List (MvPolynomial (Fin (d + d)) ℝ)) ↔
      f ∈ rename (bpIdx d) '' (∅ : Set (MvPolynomial (BVar d) ℝ))
    simp

/-- **The objective of the problem** is `bpObj` of the restriction along `bpIdx`. -/
theorem objective_bpProblem (A : Fin m → Fin d → ℚ) (θ : Fin m → ℚ) (E Lb B : ℚ) {ℓ : ℕ}
    (F : PseudoExpectation (Fin (d + d)) ℓ) :
    (bpProblem d A θ E Lb B).objective F = F (rename (bpIdx d) (∑ j, bpS j)) := by
  show F (RawPoly.toPoly (d + d) (bpSumSR d)) +
    ((([] : List RawPoly).map fun q => F (RawPoly.toPoly (d + d) q) ^ 2).sum) = _
  rw [toPoly_bpSumSR, List.map_nil, List.sum_nil, add_zero]

end RawCorrect

/-! ### Distinctness of the inequalities, by evaluations -/

section Distinct

/-- The point `sⱼ = t`, all other coordinates `0`. -/
noncomputable def ptS (j : Fin d) (t : ℝ) : BVar d → ℝ :=
  Sum.elim (fun _ => 0) fun k => if k = j then t else 0

/-- The point `zⱼ = 1`, all other coordinates `0`. -/
noncomputable def ptZ (j : Fin d) : BVar d → ℝ :=
  Sum.elim (fun k => if k = j then 1 else 0) fun _ => 0

variable {A : Fin m → Fin d → ℝ} {θ : Fin m → ℝ} {E Lb B : ℝ}

theorem eval_ptS_fit (j : Fin d) (t : ℝ) :
    eval (ptS j t) (bpFit A θ E) = E ^ 2 - ∑ i, θ i ^ 2 := by
  simp [ptS, bpFit, bpRes, bpZ]

theorem eval_ptS_l1 (j : Fin d) (t : ℝ) : eval (ptS j t) (bpL1 Lb) = Lb - t := by
  simp [ptS, bpL1, bpS]

theorem eval_ptS_ball (j : Fin d) (t : ℝ) : eval (ptS j t) (bpBall B) = B - t ^ 2 := by
  simp [ptS, bpBall, Fintype.sum_sum_type, ite_pow]

theorem eval_ptS_lo (k j : Fin d) (t : ℝ) :
    eval (ptS j t) (bpLo k) = if k = j then t else 0 := by
  simp [ptS, bpLo, bpS, bpZ]

theorem eval_ptS_hi (k j : Fin d) (t : ℝ) :
    eval (ptS j t) (bpHi k) = if k = j then t else 0 := by
  simp [ptS, bpHi, bpS, bpZ]

theorem eval_ptZ_lo (k j : Fin d) : eval (ptZ j) (bpLo k) = if k = j then -1 else 0 := by
  by_cases h : k = j <;> simp [ptZ, bpLo, bpS, bpZ, h]

theorem eval_ptZ_hi (k j : Fin d) : eval (ptZ j) (bpHi k) = if k = j then 1 else 0 := by
  simp [ptZ, bpHi, bpS, bpZ]

open Classical in
/-- The code of an inequality, read from its values at `ptS` and `ptZ`. -/
noncomputable def bdecode (j₀ : Fin d) (p : MvPolynomial (BVar d) ℝ) : BCode d :=
  if h : ∃ j, eval (ptS j 1) p - eval (ptS j 0) p = 1 then
    (if eval (ptZ h.choose) p - eval (ptS h.choose 0) p = -1 then .lo h.choose else .hi h.choose)
  else if eval (ptS j₀ 1) p - eval (ptS j₀ 0) p = 0 then .fit
  else if eval (ptS j₀ 2) p - eval (ptS j₀ 0) p = -2 then .l1
  else .ball

theorem bdecode_bcodePoly (j₀ : Fin d) (c : BCode d) :
    bdecode j₀ (bcodePoly A θ E Lb B c) = c := by
  cases c with
  | fit =>
    have : ¬ ∃ j, eval (ptS j 1) (bpFit A θ E) - eval (ptS j 0) (bpFit A θ E) = 1 := by
      simp [eval_ptS_fit]
    rw [bcodePoly, bdecode, dite_eq_right this, ite_eq_left (by simp [eval_ptS_fit])]
  | l1 =>
    have : ¬ ∃ j, eval (ptS j 1) (bpL1 (d := d) Lb) - eval (ptS j 0) (bpL1 Lb) = 1 := by
      simp only [eval_ptS_l1]; norm_num
    rw [bcodePoly, bdecode, dite_eq_right this, ite_eq_right (by simp only [eval_ptS_l1]; norm_num),
      ite_eq_left (by simp only [eval_ptS_l1]; norm_num)]
  | ball =>
    have : ¬ ∃ j, eval (ptS j 1) (bpBall (d := d) B) - eval (ptS j 0) (bpBall B) = 1 := by
      simp only [eval_ptS_ball]; norm_num
    rw [bcodePoly, bdecode, dite_eq_right this, ite_eq_right (by simp only [eval_ptS_ball]; norm_num),
      ite_eq_right (by simp only [eval_ptS_ball]; norm_num)]
  | lo k =>
    have hex : ∃ j, eval (ptS j 1) (bpLo k) - eval (ptS j 0) (bpLo k) = 1 :=
      ⟨k, by simp [eval_ptS_lo]⟩
    have hk : hex.choose = k := by
      have h1 := hex.choose_spec
      rw [eval_ptS_lo, eval_ptS_lo] at h1
      by_contra hne
      rw [ite_eq_right (fun h' => hne h'.symm), ite_eq_right (fun h' => hne h'.symm)] at h1
      norm_num at h1
    rw [bcodePoly, bdecode, dite_eq_left hex, hk, ite_eq_left (by simp [eval_ptZ_lo, eval_ptS_lo])]
  | hi k =>
    have hex : ∃ j, eval (ptS j 1) (bpHi k) - eval (ptS j 0) (bpHi k) = 1 :=
      ⟨k, by simp [eval_ptS_hi]⟩
    have hk : hex.choose = k := by
      have h1 := hex.choose_spec
      rw [eval_ptS_hi, eval_ptS_hi] at h1
      by_contra hne
      rw [ite_eq_right (fun h' => hne h'.symm), ite_eq_right (fun h' => hne h'.symm)] at h1
      norm_num at h1
    rw [bcodePoly, bdecode, dite_eq_left hex, hk, ite_eq_right (by simp [eval_ptZ_hi, eval_ptS_hi]; norm_num)]

theorem bcodePoly_injective (hd : 1 ≤ d) : Function.Injective (bcodePoly A θ E Lb B) :=
  fun c c' h => by
    rw [← bdecode_bcodePoly (A := A) (θ := θ) (E := E) (Lb := Lb) (B := B) ⟨0, hd⟩ c, h,
      bdecode_bcodePoly]

/-- Every inequality other than the fit takes two different values, so it is not a constant. -/
theorem bcodePoly_const_nonneg (hd : 1 ≤ d) {z : Fin d → ℝ} (hz : ∑ i, (∑ j, A i j * z j - θ i) ^ 2 ≤ E ^ 2)
    (c : BCode d) (h0 : (bcodePoly A θ E Lb B c).totalDegree = 0) :
    0 ≤ (bcodePoly A θ E Lb B c).coeff 0 := by
  have hC := totalDegree_eq_zero_iff_eq_C.1 h0
  have hev : ∀ x, eval x (bcodePoly A θ E Lb B c) = (bcodePoly A θ E Lb B c).coeff 0 :=
    fun x => by rw [hC, eval_C, coeff_zero_C]
  cases c with
  | fit =>
    rw [← hev (Sum.elim z fun _ => 0)]
    simp only [bcodePoly, bpFit, bpRes, bpZ, eval_sub, eval_C, map_sum, map_pow, eval_mul, eval_X,
      Sum.elim_inl]
    linarith
  | l1 =>
    exfalso
    have h1 := (hev (ptS ⟨0, by omega⟩ 0)).trans (hev (ptS ⟨0, by omega⟩ 1)).symm
    · simp only [bcodePoly, eval_ptS_l1] at h1; linarith
  | ball =>
    exfalso
    have h1 := (hev (ptS ⟨0, by omega⟩ 0)).trans (hev (ptS ⟨0, by omega⟩ 1)).symm
    · simp only [bcodePoly, eval_ptS_ball] at h1; linarith
  | lo k =>
    exfalso
    have h1 := (hev (ptS k 0)).trans (hev (ptS k 1)).symm
    simp [bcodePoly, eval_ptS_lo] at h1
  | hi k =>
    exfalso
    have h1 := (hev (ptS k 0)).trans (hev (ptS k 1)).symm
    simp [bcodePoly, eval_ptS_hi] at h1

end Distinct

/-! ### Validity -/

/-- **Validity.** The problem meets the solver's conditions for `d ≥ 1` and a point `z` with
`‖A z - θ‖₂² ≤ E²`. No condition on `m` or on the values of `E, Lb, B` is needed: the
inequalities are told apart by their values at `ptS` and `ptZ`, and the point `z` is used only
when the fit constraint is a constant (`A = 0`). -/
theorem valid_bpProblem (hd : 1 ≤ d) (A : Fin m → Fin d → ℚ) (θ : Fin m → ℚ) (E Lb B : ℚ)
    (hfeas : ∃ z : Fin d → ℝ, ∑ i, (∑ j, (A i j : ℝ) * z j - θ i) ^ 2 ≤ (E : ℝ) ^ 2) :
    (bpProblem d A θ E Lb B).Valid where
  even_degree := ⟨1, rfl⟩
  two_le_degree := le_rfl
  totalDegree_objective_le := by
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · show (RawPoly.toPoly (d + d) (bpSumSR d)).totalDegree ≤ 2
      rw [toPoly_bpSumSR, totalDegree_rename_of_injective (bpIdx d).injective]
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
      exact (totalDegree_bpS_le j).trans (by norm_num)
    · exact absurd hq List.not_mem_nil
  ball := ⟨B, by
    show _ ∈ (bpIneqs d A θ E Lb B).map (RawPoly.toPoly (d + d))
    exact List.mem_map.2 ⟨ballR (d + d) B,
      List.mem_map.2 ⟨.ball, mem_bcodes _, rfl⟩, toPoly_ballR _ _⟩⟩
  nodup := by
    rw [ineqList_bpProblem]
    exact bcodes_nodup.map
      ((rename_injective _ (bpIdx d).injective).comp (bcodePoly_injective hd))
  const_nonneg := by
    intro f hf hdeg
    rw [ineqList_bpProblem] at hf
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hf
    obtain ⟨z, hz⟩ := hfeas
    have hdeg' : (bcodePoly (fun i j => (A i j : ℝ)) (fun i => (θ i : ℝ)) E Lb B c).totalDegree
        = 0 := by
      rw [← MvPolynomial.totalDegree_rename_of_injective (bpIdx d).injective]; exact hdeg
    show 0 ≤ (rename (bpIdx d)
      (bcodePoly (fun i j => (A i j : ℝ)) (fun i => (θ i : ℝ)) E Lb B c)).coeff 0
    rw [← Finsupp.mapDomain_zero (f := bpIdx d), coeff_rename_mapDomain _ (bpIdx d).injective]
    exact bcodePoly_const_nonneg hd hz c hdeg'
  numVars_pos := by show 0 < d + d; omega

/-- **Validity**, with the hypothesis `‖A μ - θ‖₂ ≤ E` of `decode_error`. -/
theorem valid_bpProblem_of_point (hd : 1 ≤ d) (A : Fin m → Fin d → ℚ) (θ : Fin m → ℚ)
    (E Lb B : ℚ) {μ : Vec d}
    (hfit : ‖bpMap (fun i j => (A i j : ℝ)) μ - WithLp.toLp 2 (fun i => (θ i : ℝ))‖ ≤ E) :
    (bpProblem d A θ E Lb B).Valid := by
  rw [norm_bpMap_sub, Real.sqrt_le_iff] at hfit
  exact valid_bpProblem hd A θ E Lb B ⟨fun j => μ j, hfit.2⟩

/-! ### Reading the solver's output, and the bridge to `SolverAnswerDeg` -/

open Classical in
/-- A degree-`2` pseudoexpectation with the pseudo-moments listed in `o`, if there is one. -/
noncomputable def readPE2 (N : ℕ) (o : RawPoly) : Option (PseudoExpectation (Fin N) 2) :=
  if h : ∃ F : PseudoExpectation (Fin N) 2, HasMoments F (o.toPoly N) then some h.choose else none

/-- **The answer read from the solver's output**, transported along `bpIdx` (`none ↦ none`). -/
noncomputable def readBp (d : ℕ) : Output → Option (PseudoExpectation (BVar d) 2)
  | none => none
  | some o => (readPE2 (d + d) o).map fun F => pERestrict F (bpIdx d).injective

theorem rename_symm_bpIdx (q : MvPolynomial (BVar d) ℝ) :
    rename (bpIdx d).symm (rename (bpIdx d) q) = q := by
  rw [rename_rename, Equiv.symm_comp_self, rename_id_apply]

theorem pERestrict_symm_bpIdx (F : PseudoExpectation (BVar d) 2) :
    pERestrict (pERestrict F (bpIdx d).symm.injective) (bpIdx d).injective = F := by
  ext p
  rw [pERestrict_apply, pERestrict_apply, rename_symm_bpIdx]

/-- The output of a `Correct` run on `bpProblem` that is `some o` lists the moments of a
pseudoexpectation, which `readPE2` reads. -/
theorem readPE2_spec {A : Fin m → Fin d → ℚ} {θ : Fin m → ℚ} {E Lb B : ℚ} {η γ : ℚ} {o : RawPoly}
    (h : Correct (bpProblem d A θ E Lb B) η γ (some o)) :
    ∃ F, readPE2 (d + d) o = some F ∧ HasMoments F (o.toPoly (d + d)) := by
  obtain ⟨F, hM, -⟩ := h
  have hex : ∃ F : PseudoExpectation (Fin (d + d)) 2, HasMoments F (o.toPoly (d + d)) := ⟨F, hM⟩
  exact ⟨hex.choose, by simp only [readPE2, dite_eq_left hex], hex.choose_spec⟩

/-- **The bridge.** A correct output of the solver on `bpProblem` gives the guarantee
`SolverAnswerDeg 2` on `bpSys` (of the casts) for the objective `bpObj`, for the pseudoexpectation
`readBp` read from it. -/
theorem solverAnswer_bpProblem (A : Fin m → Fin d → ℚ) (θ : Fin m → ℚ) (E Lb B : ℚ) {η γ : ℚ}
    {out : Output} (h : Correct (bpProblem d A θ E Lb B) η γ out) :
    SolverAnswerDeg 2 (bpSysQ A θ E Lb B) η γ bpObj (readBp d out) := by
  have toSys : ∀ {F : PseudoExpectation (Fin (d + d)) 2} {a : ℝ},
      F.ApproxSatisfies (bpProblem d A θ E Lb B).system a →
        (pERestrict F (bpIdx d).injective).ApproxSatisfies (bpSysQ A θ E Lb B) a :=
    fun {F a} hF => ApproxSatisfies.restrict (bpIdx d).injective
      (B := renSys (bpIdx d) (bpSysQ A θ E Lb B)) (fun p hp => ⟨p, hp, rfl⟩)
      (fun q hq => ⟨q, hq, rfl⟩) (by rwa [← system_bpProblem])
  have fromSys : ∀ {F : PseudoExpectation (BVar d) 2} {a : ℝ},
      F.ApproxSatisfies (bpSysQ A θ E Lb B) a →
        (pERestrict F (bpIdx d).symm.injective).ApproxSatisfies
          (bpProblem d A θ E Lb B).system a := fun {F a} hF => by
    rw [system_bpProblem]
    exact ApproxSatisfies.restrict (bpIdx d).symm.injective
      (by rintro _ ⟨q, hq, rfl⟩; rwa [rename_symm_bpIdx])
      (by rintro _ ⟨q, hq, rfl⟩; rwa [rename_symm_bpIdx]) hF
  have hobj : ∀ F : PseudoExpectation (Fin (d + d)) 2,
      (bpProblem d A θ E Lb B).objective F = bpObj (pERestrict F (bpIdx d).injective) :=
    fun F => by rw [objective_bpProblem, bpObj, pERestrict_apply]
  cases out with
  | none =>
    intro F' hF'
    exact h _ (fromSys hF')
  | some o =>
    have h' : ∃ F : PseudoExpectation (Fin (d + d)) 2,
        HasMoments F (RawPoly.toPoly (d + d) o) ∧
        F.ApproxSatisfies (bpProblem d A θ E Lb B).system ((η : ℝ) + γ) ∧
        ∀ F' : PseudoExpectation (Fin (d + d)) 2,
          F'.ApproxSatisfies (bpProblem d A θ E Lb B).system η →
            (bpProblem d A θ E Lb B).objective F ≤
              (bpProblem d A θ E Lb B).objective F' + γ := h
    obtain ⟨F, hM, hsat, hopt⟩ := h'
    obtain ⟨G, hG, hGM⟩ := readPE2_spec h
    have hread : readBp d (some o) = some (pERestrict G (bpIdx d).injective) := by
      simp only [readBp, hG, Option.map_some]
    rw [hread]
    have hag : ∀ f : MvPolynomial (Fin (d + d)) ℝ, f.totalDegree ≤ 2 → F f = G f :=
      fun f hf => eq_of_hasMoments hM hGM hf
    refine ⟨toSys (approxSatisfies_of_agree hag hsat), fun F' hF' => ?_⟩
    have h1 := hopt _ (fromSys hF')
    rw [hobj, hobj, pERestrict_symm_bpIdx] at h1
    have h2 : bpObj (pERestrict F (bpIdx d).injective) = bpObj (pERestrict G (bpIdx d).injective) := by
      simp only [bpObj, pERestrict_apply]
      refine hag _ ?_
      rw [totalDegree_rename_of_injective (bpIdx d).injective]
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
      exact (totalDegree_bpS_le j).trans (by norm_num)
    rw [← h2]
    exact h1

/-! ### The decoded point, read from the output moments -/

/-- The coefficient of the monomial with exponents `e` (positions below `N`) in a raw
polynomial: the sum of the coefficients of its matching terms. -/
def rcoeff (N : ℕ) (o : RawPoly) (e : List ℕ) : ℚ :=
  (o.map fun t => if (List.range N).all (fun i => t.1.getD i 0 == e.getD i 0) then t.2 else 0).sum

/-- **The decoded point** `ẑⱼ`, the coefficient of `zⱼ` (the variable `j`) in the output
moments `∑_α Ẽ[xᵅ] xᵅ`, that is the pseudo-moment `Ẽ[zⱼ]`. -/
def decodeOut (d : ℕ) : Output → Option (Fin d → ℚ)
  | none => none
  | some o => some fun j => rcoeff (d + d) o (expAt j 1)

/-- The exponent vector of an exponent list. -/
noncomputable def expF (N : ℕ) (e : List ℕ) : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => e.getD i 0

theorem term_eq_monomial {N : ℕ} (t : List ℕ × ℚ) :
    C (t.2 : ℝ) * (∏ i : Fin N, X i ^ t.1.getD i 0) = monomial (expF N t.1) (t.2 : ℝ) := by
  rw [monomial_eq]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  rfl

theorem expF_eq_iff {N : ℕ} (e e' : List ℕ) :
    expF N e = expF N e' ↔
      (List.range N).all (fun i => e.getD i 0 == e'.getD i 0) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    have := congrArg (· ⟨i, List.mem_range.1 hi⟩) h
    simpa [expF] using this
  · intro h
    ext i
    have := h i (List.mem_range.2 i.isLt)
    simpa [expF] using this

theorem rcoeff_cons (N : ℕ) (t : List ℕ × ℚ) (o : RawPoly) (e : List ℕ) :
    rcoeff N (t :: o) e =
      (if (List.range N).all (fun i => t.1.getD i 0 == e.getD i 0) then t.2 else 0) +
        rcoeff N o e := by
  simp only [rcoeff, List.map_cons, List.sum_cons]

theorem coeff_toPoly (N : ℕ) (o : RawPoly) (e : List ℕ) :
    (o.toPoly N).coeff (expF N e) = (rcoeff N o e : ℝ) := by
  classical
  induction o with
  | nil => simp [rcoeff, toPoly_nil]
  | cons t o ih =>
    rw [toPoly_cons, coeff_add'', ih, term_eq_monomial, coeff_monomial, rcoeff_cons,
      Rat.cast_add]
    congr 1
    by_cases h : (List.range N).all (fun i => t.1.getD i 0 == e.getD i 0) = true
    · rw [ite_eq_left ((expF_eq_iff _ _).2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h ((expF_eq_iff _ _).1 h')), ite_eq_right h, Rat.cast_zero]

theorem expF_expAt {N : ℕ} (v : Fin N) : expF N (expAt v 1) = Finsupp.single v 1 := by
  ext i
  rw [show expF N (expAt v 1) i = (expAt (v : ℕ) 1).getD i 0 from rfl, getD_expAt,
    Finsupp.single_apply]
  by_cases h : v = i
  · subst h; simp
  · rw [ite_eq_right (fun h' => h (Fin.ext h'.symm)), ite_eq_right h]

/-- **Agreement.** For a correct output, the decoded rational point `decodeOut` is `bpDecode` of
the pseudoexpectation `readBp` read from the output: `ẑⱼ = Ẽ[zⱼ]`. -/
theorem decodeOut_eq_bpDecode {A : Fin m → Fin d → ℚ} {θ : Fin m → ℚ} {E Lb B : ℚ} {η γ : ℚ}
    {out : Output} (h : Correct (bpProblem d A θ E Lb B) η γ out) :
    (decodeOut d out).map (fun z => WithLp.toLp 2 fun j => (z j : ℝ)) =
      (readBp d out).map bpDecode := by
  cases out with
  | none => rfl
  | some o =>
    obtain ⟨G, hG, hGM⟩ := readPE2_spec h
    simp only [decodeOut, readBp, hG, Option.map_some]
    congr 1
    rw [bpDecode]
    congr 1
    funext j
    have hdeg : (Finsupp.single (bpIdx d (Sum.inl j)) 1).degree ≤ 2 := by simp
    rw [pERestrict_apply, bpZ, rename_X,
      show (X (bpIdx d (Sum.inl j)) : MvPolynomial (Fin (d + d)) ℝ) =
        monomial (Finsupp.single (bpIdx d (Sum.inl j)) 1) 1 from rfl,
      hGM.1 _ hdeg, ← expF_expAt, coeff_toPoly, bpIdx_z]

end SparseMean.TM
