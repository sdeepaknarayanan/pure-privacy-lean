module

public import ListDecoding.SolverLift
public import ListDecoding.SpectralDecode
public import MaxCut.Enclosure
public import SumOfSquaresSolver.Algorithm.Sizes

/-!
# Rational nuclear-norm recovery for Algorithm A.48

The degree-four problem uses two square factors. Their Gram matrices decode to a
signed symmetric matrix and the objective is the sum of squared factor entries.
A fresh coordinate enters the sketch-radius constraint as a fourth power, with
value zero at an exact competitor. This keeps the constraint nonconstant for
every sketch and target.
-/

@[expose] public section

open Finset Matrix MvPolynomial SoS SoS.Solver
open ListDecoding.SpectralDecode

namespace ListDecoding.Recovery

/-- Two square factor matrices and one additional coordinate. -/
abbrev varCount (d : ℕ) : ℕ := d * d + d * d + 1

def posIndex {d : ℕ} (i j : Fin d) : Fin (varCount d) :=
  (Fin.castAdd (d * d) (finProdFinEquiv (i, j))).castSucc

def negIndex {d : ℕ} (i j : Fin d) : Fin (varCount d) :=
  (Fin.natAdd (d * d) (finProdFinEquiv (i, j))).castSucc

def extraIndex (d : ℕ) : Fin (varCount d) := Fin.last (d * d + d * d)

/-- Assignment with given factor coordinates and chosen additional coordinate. -/
def factorPoint {d : ℕ} (G H : Matrix (Fin d) (Fin d) ℝ) (z : ℝ) :
    Fin (varCount d) → ℝ :=
  Fin.lastCases z fun i =>
    Fin.addCases (fun k => let a := finProdFinEquiv.symm k; G a.1 a.2)
      (fun k => let a := finProdFinEquiv.symm k; H a.1 a.2) i

@[simp] theorem factorPoint_posIndex {d : ℕ} (G H : Matrix (Fin d) (Fin d) ℝ)
    (z : ℝ) (i j : Fin d) : factorPoint G H z (posIndex i j) = G i j := by
  unfold factorPoint posIndex
  rw [Fin.lastCases_castSucc, Fin.addCases_left, Equiv.symm_apply_apply]

@[simp] theorem factorPoint_negIndex {d : ℕ} (G H : Matrix (Fin d) (Fin d) ℝ)
    (z : ℝ) (i j : Fin d) : factorPoint G H z (negIndex i j) = H i j := by
  unfold factorPoint negIndex
  rw [Fin.lastCases_castSucc, Fin.addCases_right, Equiv.symm_apply_apply]

@[simp] theorem factorPoint_extraIndex {d : ℕ} (G H : Matrix (Fin d) (Fin d) ℝ)
    (z : ℝ) : factorPoint G H z (extraIndex d) = z := by
  simp [factorPoint, extraIndex]

theorem sum_vars {d : ℕ} {R : Type*} [AddCommMonoid R] (f : Fin (varCount d) → R) :
    (∑ i, f i) = (∑ i, ∑ j, f (posIndex i j)) + (∑ i, ∑ j, f (negIndex i j)) + f (extraIndex d) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_add]
  congr 2
  · exact (Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)).symm.trans
      (Fintype.sum_prod_type _)
  · exact (Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)).symm.trans
      (Fintype.sum_prod_type _)

def rawNeg (p : RawPoly) : RawPoly := p.map fun t => (t.1, -t.2)

private theorem toPoly_rawNeg (n : ℕ) (p : RawPoly) :
    (rawNeg p).toPoly n = -(p.toPoly n) := by
  induction p with
  | nil => simp [rawNeg, MaxCut.toPoly_nil]
  | cons t p ih =>
    change RawPoly.toPoly n ((t.1, -t.2) :: rawNeg p) = -RawPoly.toPoly n (t :: p)
    rw [MaxCut.toPoly_cons, MaxCut.toPoly_cons (n := n) t p, ih,
      MaxCut.toPoly_single, MaxCut.toPoly_single]
    push_cast
    rw [map_neg, neg_mul, neg_add]

/-- The raw residual for one linear measurement applied to the signed Gram matrix. -/
def rawSketchResidual {d : ℕ} (Z : Matrix (Fin d) (Fin d) ℚ) (v : ℚ) : RawPoly :=
  ((List.finRange d).flatMap fun i =>
    (List.finRange d).flatMap fun j =>
      (List.finRange d).flatMap fun k =>
        [MaxCut.rawTerm (MaxCut.expPair (posIndex i k) (posIndex j k)) (Z i j),
         MaxCut.rawTerm (MaxCut.expPair (negIndex i k) (negIndex j k)) (-Z i j)]) ++
    [MaxCut.rawTerm (fun _ : Fin (varCount d) => 0) (-v)]

theorem toPoly_rawSketchResidual {d : ℕ} (Z : Matrix (Fin d) (Fin d) ℚ) (v : ℚ) :
    (rawSketchResidual Z v).toPoly (varCount d) =
      signedSketchResidual posIndex negIndex (Z.map (Rat.castHom ℝ)) (v : ℝ) := by
  rw [rawSketchResidual, MaxCut.toPoly_append', MaxCut.toPoly_rawTerm]
  simp only [Rat.cast_neg, map_neg, pow_zero, Finset.prod_const_one, mul_one,
    signedSketchResidual, sub_eq_add_neg]
  congr 1
  rw [MaxCut.toPoly_flatMap, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [MaxCut.toPoly_flatMap, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [MaxCut.toPoly_flatMap, Finset.mul_sum, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  rw [MaxCut.toPoly_cons, MaxCut.toPoly_rawTerm, MaxCut.toPoly_rawTerm,
    MaxCut.prod_pow_expPair, MaxCut.prod_pow_expPair]
  have hcast (q : ℚ) : (Rat.castHom ℝ) q = (q : ℝ) := rfl
  simp only [Rat.cast_neg, map_neg, neg_mul, Matrix.map_apply, hcast]
  ring

def rawSq (n : ℕ) (p : RawPoly) : RawPoly := Poly.prodRaw n (p.length ^ 2) [p, p]

private theorem toPoly_rawSq (n : ℕ) {p : RawPoly} (hp : p ≠ []) :
    (rawSq n p).toPoly n = (p.toPoly n) ^ 2 := by
  unfold rawSq
  rw [Poly.toPoly_prodRaw (by simpa) (by simp [pow_two])]
  simp [pow_two]

/-- One sketch-radius constraint, with the extra variable's fourth power subtracted. -/
def rawSketchConstraint {d k : ℕ} (Z : Fin k → Matrix (Fin d) (Fin d) ℚ) (v : Fin k → ℚ)
    (r : ℚ) : RawPoly :=
  [MaxCut.rawTerm (fun _ : Fin (varCount d) => 0) (r ^ 2),
   MaxCut.rawTerm (fun i => if i = extraIndex d then 4 else 0) (-1)] ++
    (List.finRange k).flatMap fun l => rawNeg (rawSq (varCount d) (rawSketchResidual (Z l) (v l)))

theorem toPoly_rawSketchConstraint {d k : ℕ}
    (Z : Fin k → Matrix (Fin d) (Fin d) ℚ) (v : Fin k → ℚ) (r : ℚ) :
    (rawSketchConstraint Z v r).toPoly (varCount d) =
      C ((r : ℝ) ^ 2) -
        (∑ l, signedSketchResidual posIndex negIndex ((Z l).map (Rat.castHom ℝ)) (v l : ℝ) ^ 2) -
        X (extraIndex d) ^ 4 := by
  rw [rawSketchConstraint, MaxCut.toPoly_append', MaxCut.toPoly_cons,
    MaxCut.toPoly_rawTerm, MaxCut.toPoly_rawTerm, MaxCut.toPoly_flatMap]
  simp only [Rat.cast_pow, pow_zero, Finset.prod_const_one, mul_one, Rat.cast_neg, Rat.cast_one,
    map_neg, C_1, neg_one_mul, pow_ite, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  have hs : ((List.finRange k).map fun l =>
      (rawNeg (rawSq (varCount d) (rawSketchResidual (Z l) (v l)))).toPoly (varCount d)).sum =
      -(∑ l, signedSketchResidual posIndex negIndex ((Z l).map (Rat.castHom ℝ)) (v l : ℝ) ^ 2) := by
    rw [← Finset.sum_neg_distrib, Fin.sum_univ_def]
    congr 1
    refine List.map_congr_left fun l _ => ?_
    rw [toPoly_rawNeg, toPoly_rawSq _ (by simp [rawSketchResidual]), toPoly_rawSketchResidual]
  rw [hs]
  ring

/-- The squared norm of all the solver variables is the linear objective. -/
def rawObjective (d : ℕ) : RawPoly :=
  (List.finRange (varCount d)).map fun i => MaxCut.rawTerm (MaxCut.expSq i) 1

theorem toPoly_rawObjective (d : ℕ) :
    (rawObjective d).toPoly (varCount d) = ∑ i, X i ^ 2 := by
  rw [rawObjective, MaxCut.toPoly_map, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp [MaxCut.toPoly_rawTerm, MaxCut.prod_pow_expSq]

/-- The verified solver's fixed-degree input. -/
abbrev recoveryProblem {d k : ℕ} (Z : Fin k → Matrix (Fin d) (Fin d) ℚ) (v : Fin k → ℚ)
    (B r : ℚ) : Problem :=
  (varCount d, 4, ([SolverLift.rawBallBound (varCount d) B, rawSketchConstraint Z v r], []),
    (rawObjective d, []))

/-- Read the signed second moments as a rational symmetric matrix. -/
def readRecovery (d : ℕ) (out : RawPoly) : Matrix (Fin d) (Fin d) ℚ :=
  Matrix.of fun i j =>
    (∑ k, MaxCut.coeffQ (varCount d) out (MaxCut.expPair (posIndex i k) (posIndex j k))) -
    (∑ k, MaxCut.coeffQ (varCount d) out (MaxCut.expPair (negIndex i k) (negIndex j k)))

theorem readRecovery_isSymm (d : ℕ) (out : RawPoly) : (readRecovery d out).IsSymm := by
  have hp (i j : Fin (varCount d)) : MaxCut.expPair i j = MaxCut.expPair j i := by
    funext k
    simp [MaxCut.expPair, add_comm]
  apply Matrix.IsSymm.ext
  intro i j
  change
    (∑ k, MaxCut.coeffQ (varCount d) out (MaxCut.expPair (posIndex j k) (posIndex i k))) -
      (∑ k, MaxCut.coeffQ (varCount d) out (MaxCut.expPair (negIndex j k) (negIndex i k))) =
    (∑ k, MaxCut.coeffQ (varCount d) out (MaxCut.expPair (posIndex i k) (posIndex j k))) -
      (∑ k, MaxCut.coeffQ (varCount d) out (MaxCut.expPair (negIndex i k) (negIndex j k)))
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => congrArg (MaxCut.coeffQ (varCount d) out) (hp _ _)

theorem readRecovery_eq_moments {d degree : ℕ} {out : RawPoly}
    {E : PseudoExpectation (Fin (varCount d)) degree} (hdeg : 2 ≤ degree)
    (hM : HasMoments E (out.toPoly (varCount d))) :
    (readRecovery d out).map (Rat.castHom ℝ) = momentGram E posIndex - momentGram E negIndex := by
  have h (i j : Fin (varCount d)) :
      E (X i * X j) = (MaxCut.coeffQ (varCount d) out (MaxCut.expPair i j) : ℝ) := by
    rw [MaxCut.X_mul_X_eq_monomial, hM.1 _ (by rw [MaxCut.degree_single_add_single]; exact hdeg),
      MaxCut.coeff_toPoly, MaxCut.coe_single_add_single]
  ext i j
  simp only [readRecovery, Matrix.map_apply, Matrix.of_apply, Matrix.sub_apply, momentGram_apply]
  change (((∑ k, MaxCut.coeffQ (varCount d) out (MaxCut.expPair (posIndex i k) (posIndex j k))) -
      (∑ k, MaxCut.coeffQ (varCount d) out (MaxCut.expPair (negIndex i k) (negIndex j k))) : ℚ) : ℝ) = _
  push_cast
  simp only [h]

noncomputable def realSketch {d k : ℕ} (Z : Fin k → Matrix (Fin d) (Fin d) ℚ) :
    Fin k → Matrix (Fin d) (Fin d) ℝ := fun l => (Z l).map (Rat.castHom ℝ)

noncomputable def realTarget {k : ℕ} (v : Fin k → ℚ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun l => (v l : ℝ)

private theorem eval_signedSketchResidual {d : ℕ} (G H : Matrix (Fin d) (Fin d) ℝ)
    (z : ℝ) (Z : Matrix (Fin d) (Fin d) ℝ) (v : ℝ) :
    eval (factorPoint G H z) (signedSketchResidual posIndex negIndex Z v) =
      MaxCut.frob Z (G * Gᵀ - H * Hᵀ) - v := by
  simp only [signedSketchResidual, MaxCut.frob, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.transpose_apply, map_sub, map_sum, map_mul, eval_C, eval_X, factorPoint_posIndex,
    factorPoint_negIndex, Finset.sum_sub_distrib]

private theorem eval_rawSketchConstraint {d k : ℕ}
    (Z : Fin k → Matrix (Fin d) (Fin d) ℚ) (v : Fin k → ℚ) (r : ℚ)
    (G H : Matrix (Fin d) (Fin d) ℝ) (z : ℝ) :
    eval (factorPoint G H z) ((rawSketchConstraint Z v r).toPoly (varCount d)) =
      (r : ℝ) ^ 2 - ‖MaxCut.sketch (realSketch Z) (G * Gᵀ - H * Hᵀ) - realTarget v‖ ^ 2 - z ^ 4 := by
  rw [toPoly_rawSketchConstraint, EuclideanSpace.real_norm_sq_eq]
  simp only [map_sub, map_sum, map_pow, eval_C, eval_X, eval_signedSketchResidual,
    factorPoint_extraIndex]
  rfl

private theorem factorPoint_sq_sum {d : ℕ} (G H : Matrix (Fin d) (Fin d) ℝ) (z : ℝ) :
    (∑ i, factorPoint G H z i ^ 2) = MaxCut.frob G G + MaxCut.frob H H + z ^ 2 := by
  rw [sum_vars]
  simp [MaxCut.frob, pow_two]

private theorem eval_rawBall {d : ℕ} (G H : Matrix (Fin d) (Fin d) ℝ) (z : ℝ) (B : ℚ) :
    eval (factorPoint G H z) ((SolverLift.rawBallBound (varCount d) B).toPoly (varCount d)) =
      (B : ℝ) - (MaxCut.frob G G + MaxCut.frob H H + z ^ 2) := by
  rw [SolverLift.toPoly_rawBallBound, map_sub, eval_C, map_sum]
  simp only [map_pow, eval_X]
  rw [factorPoint_sq_sum]

private theorem rawSketchConstraint_ne_ball {d k : ℕ}
    (Z : Fin k → Matrix (Fin d) (Fin d) ℚ) (v : Fin k → ℚ) (r B : ℚ) :
    (SolverLift.rawBallBound (varCount d) B).toPoly (varCount d) ≠
      (rawSketchConstraint Z v r).toPoly (varCount d) := by
  intro h
  have h₀ := congrArg (eval (factorPoint (0 : Matrix (Fin d) (Fin d) ℝ) 0 0)) h
  have h₂ := congrArg (eval (factorPoint (0 : Matrix (Fin d) (Fin d) ℝ) 0 2)) h
  rw [eval_rawBall, eval_rawSketchConstraint] at h₀ h₂
  linarith

private theorem rawSketchConstraint_nonconstant {d k : ℕ}
    (Z : Fin k → Matrix (Fin d) (Fin d) ℚ) (v : Fin k → ℚ) (r : ℚ) :
    ((rawSketchConstraint Z v r).toPoly (varCount d)).totalDegree ≠ 0 := by
  intro h
  have hc := totalDegree_eq_zero_iff_eq_C.mp h
  have h₀ := congrArg (eval (factorPoint (0 : Matrix (Fin d) (Fin d) ℝ) 0 0)) hc
  have h₁ := congrArg (eval (factorPoint (0 : Matrix (Fin d) (Fin d) ℝ) 0 1)) hc
  rw [eval_rawSketchConstraint, eval_C] at h₀ h₁
  linarith

private theorem rawBall_nonconstant {d : ℕ} (B : ℚ) :
    ((SolverLift.rawBallBound (varCount d) B).toPoly (varCount d)).totalDegree ≠ 0 := by
  intro h
  have hc := totalDegree_eq_zero_iff_eq_C.mp h
  have h₀ := congrArg (eval (factorPoint (0 : Matrix (Fin d) (Fin d) ℝ) 0 0)) hc
  have h₁ := congrArg (eval (factorPoint (0 : Matrix (Fin d) (Fin d) ℝ) 0 1)) hc
  rw [eval_rawBall, eval_C] at h₀ h₁
  linarith

theorem recoveryProblem_valid {d k : ℕ} (Z : Fin k → Matrix (Fin d) (Fin d) ℚ)
    (v : Fin k → ℚ) (r B : ℚ) : (recoveryProblem Z v B r).Valid where
  even_degree := ⟨2, rfl⟩
  two_le_degree := show 2 ≤ 4 from by decide
  totalDegree_objective_le := by
    intro q hq
    change q ∈ [rawObjective d] at hq
    obtain rfl := List.mem_singleton.mp hq
    change ((rawObjective d).toPoly (varCount d)).totalDegree ≤ 4
    rw [toPoly_rawObjective]
    exact totalDegree_finsetSum_le fun i _ => (totalDegree_pow (X i) 2).trans (by simp)
  ball := by
    refine ⟨(B : ℝ), ?_⟩
    change _ ∈ [(SolverLift.rawBallBound (varCount d) B).toPoly (varCount d),
      (rawSketchConstraint Z v r).toPoly (varCount d)]
    rw [← SolverLift.toPoly_rawBallBound]
    exact List.mem_cons_self
  nodup := by
    change [(SolverLift.rawBallBound (varCount d) B).toPoly (varCount d),
      (rawSketchConstraint Z v r).toPoly (varCount d)].Nodup
    simpa using rawSketchConstraint_ne_ball Z v r B
  const_nonneg := by
    intro f hf hzero
    change f ∈ [(SolverLift.rawBallBound (varCount d) B).toPoly (varCount d),
      (rawSketchConstraint Z v r).toPoly (varCount d)] at hf
    rcases List.mem_cons.mp hf with h | h
    · exact (rawBall_nonconstant (d := d) B (h ▸ hzero)).elim
    · exact (rawSketchConstraint_nonconstant Z v r (List.mem_singleton.mp h ▸ hzero)).elim
  numVars_pos := Nat.zero_lt_succ _

theorem recoveryProblem_objective {d k degree : ℕ} (Z : Fin k → Matrix (Fin d) (Fin d) ℚ)
    (v : Fin k → ℚ) (r B : ℚ) (E : PseudoExpectation (Fin (varCount d)) degree) :
    (recoveryProblem Z v B r).objective E = E (∑ i, X i ^ 2) := by
  change E ((rawObjective d).toPoly (varCount d)) + 0 = _
  rw [add_zero, toPoly_rawObjective]

/-- Exact nuclear/sketch feasible matrices give point-evaluation competitors. -/
theorem point_competitor {d k : ℕ} (Z : Fin k → Matrix (Fin d) (Fin d) ℚ)
    (v : Fin k → ℚ) (r B : ℚ) (hr : 0 ≤ r)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (hnuc : (∑ i, |hA.eigenvalues i|) ≤ (B : ℝ))
    (hsk : ‖MaxCut.sketch (realSketch Z) A - realTarget v‖ ≤ (r : ℝ)) {η : ℝ}
    (hη : 0 ≤ η) :
    ∃ E : PseudoExpectation (Fin (varCount d)) 4,
      E.ApproxSatisfies (recoveryProblem Z v B r).system η ∧
      (recoveryProblem Z v B r).objective E = ∑ i, |hA.eigenvalues i| := by
  obtain ⟨G, H, hfactors, hobj⟩ := nuclearNorm_signed_factors hA
  let E := PseudoExpectation.ofPoint 4 (factorPoint G H 0)
  refine ⟨E, ?_, ?_⟩
  · apply (PseudoExpectation.Satisfies.approxSatisfies ?_).weaken hη
    apply PseudoExpectation.satisfies_ofPoint
    · intro f hf
      change f ∈ [(SolverLift.rawBallBound (varCount d) B).toPoly (varCount d),
        (rawSketchConstraint Z v r).toPoly (varCount d)] at hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · rw [eval_rawBall]
        simpa [hobj] using sub_nonneg.mpr hnuc
      · rw [eval_rawSketchConstraint, ← hfactors]
        have hrR : (0 : ℝ) ≤ r := by exact_mod_cast hr
        have hsq := (sq_le_sq₀ (norm_nonneg _) hrR).mpr hsk
        simpa using sub_nonneg.mpr hsq
    · change ∀ h ∈ ([] : List (MvPolynomial (Fin (varCount d)) ℝ)), _ = 0
      simp
  · rw [recoveryProblem_objective Z v r B E]
    simp only [E, PseudoExpectation.ofPoint_apply, map_sum, map_pow, eval_X, factorPoint_sq_sum,
      zero_pow (by decide : 2 ≠ 0), add_zero, hobj]

/-- A rational upper bound for the coefficient norm of the sketch constraint. -/
def coefficientBound (p : RawPoly) : ℚ := 1 + (p.map fun t => |t.2|).sum

private theorem coefficientBound_pos (p : RawPoly) : 0 < coefficientBound p := by
  unfold coefficientBound
  have h : 0 ≤ (p.map fun t => |t.2|).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg t.2
  linarith

private theorem coeffNorm_toPoly_le_coefficientBound (n : ℕ) (p : RawPoly) :
    coeffNorm (p.toPoly n) ≤ (coefficientBound p : ℝ) := by
  refine (coeffNorm_le_coeffNorm1 _).trans ((Correctness.coeffNorm1_toPoly_le _ _).trans ?_)
  have h : (((p.map fun t => |t.2|).sum : ℚ) : ℝ) = Correctness.rawNorm1 p := by
    unfold Correctness.rawNorm1
    induction p with
    | nil => simp
    | cons t p ih => simp [ih]
  rw [coefficientBound, Rat.cast_add, Rat.cast_one, h]
  linarith

/-- Both solver tolerances fit in the requested error and sketch-radius slack. -/
def recoveryTolerance (p : RawPoly) (δ : ℚ) : ℚ :=
  min δ (δ ^ 2 / (2 * coefficientBound p))

theorem recoveryTolerance_pos (p : RawPoly) {δ : ℚ} (hδ : 0 < δ) :
    0 < recoveryTolerance p δ := by
  unfold recoveryTolerance
  exact lt_min hδ (div_pos (sq_pos_of_pos hδ) (mul_pos (by decide) (coefficientBound_pos p)))

private theorem recoveryTolerance_spec (n : ℕ) (p : RawPoly) {δ : ℚ} (hδ : 0 < δ) :
    let γ := recoveryTolerance p δ
    γ ≤ δ ∧ ((γ : ℝ) + γ) * coeffNorm (p.toPoly n) ≤ (δ : ℝ) ^ 2 := by
  let γ := recoveryTolerance p δ
  have hγ : 0 < γ := recoveryTolerance_pos p hδ
  have hbound : γ ≤ δ ^ 2 / (2 * coefficientBound p) := min_le_right _ _
  have hmul : γ * (2 * coefficientBound p) ≤ δ ^ 2 :=
    (le_div_iff₀ (mul_pos (by decide) (coefficientBound_pos p))).mp hbound
  have hmulR : (γ : ℝ) * (2 * (coefficientBound p : ℝ)) ≤ (δ : ℝ) ^ 2 := by exact_mod_cast hmul
  have hγR : (0 : ℝ) ≤ γ := by exact_mod_cast hγ.le
  refine ⟨min_le_left _ _, ?_⟩
  calc
    ((γ : ℝ) + γ) * coeffNorm (p.toPoly n) ≤ ((γ : ℝ) + γ) * (coefficientBound p : ℝ) :=
      mul_le_mul_of_nonneg_left (coeffNorm_toPoly_le_coefficientBound n p) (add_nonneg hγR hγR)
    _ = (γ : ℝ) * (2 * (coefficientBound p : ℝ)) := by ring
    _ ≤ (δ : ℝ) ^ 2 := hmulR

private theorem rawSketchConstraint_degree {d k : ℕ} (Z : Fin k → Matrix (Fin d) (Fin d) ℚ)
    (v : Fin k → ℚ) (r : ℚ) : ((rawSketchConstraint Z v r).toPoly (varCount d)).totalDegree ≤ 4 := by
  rw [toPoly_rawSketchConstraint]
  apply (totalDegree_sub _ _).trans
  refine max_le ?_ ((totalDegree_pow _ _).trans (by simp))
  apply (totalDegree_sub _ _).trans
  refine max_le (by simpa only [totalDegree_C] using Nat.zero_le 4) ?_
  apply totalDegree_finsetSum_le
  intro l _
  have hh : (signedSketchResidual posIndex negIndex
      ((Z l).map (Rat.castHom ℝ)) (v l : ℝ)).totalDegree ≤ 2 := by
    unfold signedSketchResidual
    apply (totalDegree_sub _ _).trans
    refine max_le ?_ (by simp)
    apply totalDegree_finsetSum_le
    intro i _
    apply totalDegree_finsetSum_le
    intro j _
    apply (totalDegree_C_mul_le _ _).trans
    apply totalDegree_finsetSum_le
    intro b _
    apply (totalDegree_sub _ _).trans
    refine max_le ?_ ?_ <;> apply (totalDegree_mul _ _).trans <;> simp
  exact (totalDegree_pow _ _).trans (by omega)

private theorem extra_even_nonneg {d : ℕ} (E : PseudoExpectation (Fin (varCount d)) 4) :
    0 ≤ E (X (extraIndex d) ^ 2) ∧ 0 ≤ E (X (extraIndex d) ^ 4) := by
  constructor
  · rw [pow_two]
    exact E.map_mul_self_nonneg (by simp)
  · have heq : (X (extraIndex d) : MvPolynomial (Fin (varCount d)) ℝ) ^ 4 =
        X (extraIndex d) ^ 2 * X (extraIndex d) ^ 2 := by ring
    rw [heq]
    apply E.map_mul_self_nonneg
    have h := totalDegree_pow (X (extraIndex d) : MvPolynomial (Fin (varCount d)) ℝ) 2
    rw [totalDegree_X, mul_one] at h
    omega

private theorem sketch_error_of_approx {d k : ℕ} (Z : Fin k → Matrix (Fin d) (Fin d) ℚ)
    (v : Fin k → ℚ) (r B : ℚ) (hr : 0 ≤ r) {δ : ℚ} (hδ : 0 < δ)
    (E : PseudoExpectation (Fin (varCount d)) 4)
    (hE : E.ApproxSatisfies (recoveryProblem Z v B r).system
      ((recoveryTolerance (rawSketchConstraint Z v r) δ : ℝ) + recoveryTolerance (rawSketchConstraint Z v r) δ)) :
    ‖MaxCut.sketch (realSketch Z) (momentGram E posIndex - momentGram E negIndex) - realTarget v‖ ≤
      (r : ℝ) + δ := by
  let q := rawSketchConstraint Z v r
  let γ := recoveryTolerance q δ
  have hmem : q.toPoly (varCount d) ∈ (recoveryProblem Z v B r).system.ineq := by
    change _ ∈ [(SolverLift.rawBallBound (varCount d) B).toPoly (varCount d), q.toPoly (varCount d)]
    exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have hs := hE.neg_le_apply_of_mem hmem (rawSketchConstraint_degree Z v r)
  have hm := (recoveryTolerance_spec (varCount d) q hδ).2
  change ((γ : ℝ) + γ) * coeffNorm (q.toPoly (varCount d)) ≤ (δ : ℝ) ^ 2 at hm
  change -(((γ : ℝ) + γ) * coeffNorm (q.toPoly (varCount d))) ≤ E (q.toPoly (varCount d)) at hs
  have hfac := sketch_momentGram_error E posIndex negIndex (realSketch Z) (realTarget v)
  unfold q at hs hm
  rw [toPoly_rawSketchConstraint, map_sub, map_sub, PseudoExpectation.map_C] at hs
  rw [toPoly_rawSketchConstraint] at hm
  have hRr : (0 : ℝ) ≤ r := by exact_mod_cast hr
  have hRδ : (0 : ℝ) ≤ δ := by exact_mod_cast hδ.le
  have hbound : ‖MaxCut.sketch (realSketch Z) (momentGram E posIndex - momentGram E negIndex) -
        realTarget v‖ ^ 2 ≤ (r : ℝ) ^ 2 + (δ : ℝ) ^ 2 := by
    change ‖MaxCut.sketch (realSketch Z) (momentGram E posIndex - momentGram E negIndex) -
        realTarget v‖ ^ 2 ≤ E (∑ l, signedSketchResidual posIndex negIndex
          ((Z l).map (Rat.castHom ℝ)) (v l : ℝ) ^ 2) at hfac
    linarith [hfac, hs, hm, (extra_even_nonneg E).2]
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg hRr hRδ)).mp
  nlinarith only [hbound, mul_nonneg hRr hRδ]

private theorem nuclearNorm_readRecovery_le_objective {d k : ℕ}
    (Z : Fin k → Matrix (Fin d) (Fin d) ℚ) (v : Fin k → ℚ) (r B : ℚ)
    {E : PseudoExpectation (Fin (varCount d)) 4} {out : RawPoly}
    (hE : HasMoments E (out.toPoly (varCount d)))
    (hA : ((readRecovery d out).map (Rat.castHom ℝ)).IsHermitian) :
    (∑ i, |hA.eigenvalues i|) ≤ (recoveryProblem Z v B r).objective E := by
  revert hA
  rw [readRecovery_eq_moments (by decide) hE]
  intro hA
  have h := nuclearNorm_le_momentObjective E (by decide) posIndex negIndex hA
  rw [recoveryProblem_objective Z v r B E, sum_vars, map_add]
  exact h.trans (le_add_of_nonneg_right (extra_even_nonneg E).1)

/-- The finite recovery program's guarantees on raw solver output. -/
def CorrectRecovery {d k : ℕ} (Z : Fin k → Matrix (Fin d) (Fin d) ℚ) (v : Fin k → ℚ)
    (r B δ : ℚ) : Output → Prop
  | none => ∀ A : Matrix (Fin d) (Fin d) ℝ, ∀ hA : A.IsHermitian,
      (∑ i, |hA.eigenvalues i|) ≤ (B : ℝ) →
        ‖MaxCut.sketch (realSketch Z) A - realTarget v‖ > (r : ℝ)
  | some out =>
    let A := (readRecovery d out).map (Rat.castHom ℝ)
    ∃ hA : A.IsHermitian, ‖MaxCut.sketch (realSketch Z) A - realTarget v‖ ≤ (r : ℝ) + δ ∧
      ∀ M : Matrix (Fin d) (Fin d) ℝ, ∀ hM : M.IsHermitian,
        (∑ i, |hM.eigenvalues i|) ≤ (B : ℝ) →
        ‖MaxCut.sketch (realSketch Z) M - realTarget v‖ ≤ (r : ℝ) →
        (∑ i, |hA.eigenvalues i|) ≤ (∑ i, |hM.eigenvalues i|) + δ

theorem correctRecovery_of_solver {d k : ℕ} (Z : Fin k → Matrix (Fin d) (Fin d) ℚ)
    (v : Fin k → ℚ) (r B : ℚ) (hr : 0 ≤ r) {δ : ℚ} (hδ : 0 < δ)
    {out : Output} (hout : let γ := recoveryTolerance (rawSketchConstraint Z v r) δ
      Correct (recoveryProblem Z v B r) γ γ out) :
    CorrectRecovery Z v r B δ out := by
  let γ := recoveryTolerance (rawSketchConstraint Z v r) δ
  have hγ : (0 : ℝ) ≤ γ := by exact_mod_cast (recoveryTolerance_pos _ hδ).le
  change Correct (recoveryProblem Z v B r) γ γ out at hout
  cases out with
  | none =>
    intro A hA hnuc
    apply lt_of_not_ge
    intro hsk
    obtain ⟨E, hE, _⟩ := point_competitor Z v r B hr hA hnuc hsk hγ
    exact hout E hE
  | some out =>
    obtain ⟨E, hE, hsat, hopt⟩ := hout
    have hdeg : 2 ≤ (recoveryProblem Z v B r).degree := show 2 ≤ 4 from by decide
    have hread := readRecovery_eq_moments (E := E) hdeg hE
    have hA : ((readRecovery d out).map (Rat.castHom ℝ)).IsHermitian := by
      rw [hread]
      exact (momentGram_posSemidef E hdeg posIndex).isHermitian.sub
        (momentGram_posSemidef E hdeg negIndex).isHermitian
    refine ⟨hA, ?_, ?_⟩
    · rw [hread]
      exact sketch_error_of_approx Z v r B hr hδ E hsat
    · intro M hM hnuc hsk
      obtain ⟨E', hE', hobj⟩ := point_competitor Z v r B hr hM hnuc hsk hγ
      have hb := hopt E' hE'
      have hb' : (recoveryProblem Z v B r).objective E ≤ (∑ i, |hM.eigenvalues i|) + (γ : ℝ) :=
        hb.trans_eq (congrArg (fun x : ℝ => x + (γ : ℝ)) hobj)
      have htol : (γ : ℝ) ≤ (δ : ℝ) := by exact_mod_cast (min_le_left _ _ : γ ≤ δ)
      exact (nuclearNorm_readRecovery_le_objective Z v r B hE hA).trans
        (hb'.trans (add_le_add_right htol _))

/-- Use the supplied uniform verified solver for the raw degree-four program. -/
def runRecoveryWith {d k : ℕ} (solve : Input → Output) (Z : Fin k → Matrix (Fin d) (Fin d) ℚ)
    (v : Fin k → ℚ) (r B δ : ℚ) : Output :=
  let γ := recoveryTolerance (rawSketchConstraint Z v r) δ
  solve (recoveryProblem Z v B r, γ, γ)

theorem exists_recovery_solver :
    ∃ (C : ℕ) (solve : Input → Output),
      Turing.MultiTapeTM.ComputableInTimeAndSpace solve encInput encOutput
        (timeBound C) (fun x => timeBound C x + (encInput x).length) ∧
      ∀ {d k : ℕ} (Z : Fin k → Matrix (Fin d) (Fin d) ℚ)
        (v : Fin k → ℚ) {r : ℚ} (_hr : 0 ≤ r) (B : ℚ) {δ : ℚ} (_hδ : 0 < δ),
        CorrectRecovery Z v r B δ (runRecoveryWith solve Z v r B δ) := by
  obtain ⟨C, solve, htm, hsolve⟩ := SoS.Solver.exists_solver
  refine ⟨C, solve, htm, ?_⟩
  intro d k Z v r hr B δ hδ
  apply correctRecovery_of_solver Z v r B hr hδ
  exact hsolve _ (recoveryProblem_valid Z v r B) (by rfl) _ _
    (recoveryTolerance_pos _ hδ) (recoveryTolerance_pos _ hδ)

end ListDecoding.Recovery
