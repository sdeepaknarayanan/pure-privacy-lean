module

public import ListDecoding.DecoderBallNorm
public import ListDecoding.CertificateTestSound
public import ListDecoding.ScoreSchedule

/-! Readback and local constraints for the finite block optimizer. -/

@[expose] public section

namespace ListDecoding

open SoS SoS.Solver MvPolynomial Matrix Finset RawCertificate
open scoped BigOperators

noncomputable section

def blockSearchSlack (delta : ℚ) : ℚ := delta - delta ^ 2

def blockSearchTolerance (p : BlockSolverParams) (delta : ℚ) : ℚ :=
  delta ^ 2 / (8 * (p.layout.records + 1))

def blockSearchResolution (delta : ℚ) : ℚ := delta ^ 2 / 4

def blockSearchCap (p : BlockSolverParams) : ℚ := 2 * p.layout.records

def blockSearchAt (solve : SoS.Solver.Input → SoS.Solver.Output) (p : BlockSolverParams)
    (observations : ℕ → ℕ → ℚ) (delta T : ℚ) : Option (Fin p.moments → ℚ) :=
  solveAffineBlocks solve p.momentRadius (blockSearchTolerance p delta)
    (blockSolverRows p observations T (blockSearchSlack delta))

def blockSearchThreshold (solve : SoS.Solver.Input → SoS.Solver.Output) (p : BlockSolverParams)
    (observations : ℕ → ℕ → ℚ) (delta : ℚ) : ℚ :=
  (scoreInterval (fun T => (blockSearchAt solve p observations delta T).isSome)
    (blockSearchCap p) (scoreBisectionSteps (blockSearchCap p) (blockSearchResolution delta))).2

def blockReadback (p : BlockSolverParams) (y : Fin p.moments → ℚ) :
    BlockMoments p.layout.records p.layout.dimension where
  weight i := evalAffineScalar (rawAffine p.layout.size p.degree (indeterminate p.layout.size i.val)) y
  numerator i j := evalAffineScalar (rawAffine p.layout.size p.degree
    (RawCertificate.mul p.layout.size (indeterminate p.layout.size i.val)
      (indeterminate p.layout.size (p.layout.mean j.val)))) y

theorem solveBlockMoments_eq_search (solve : SoS.Solver.Input → SoS.Solver.Output)
    (p : BlockSolverParams) (observations : ℕ → ℕ → ℚ) (delta : ℚ) :
    solveBlockMoments solve p observations delta =
      if p.inliers = 0 then none else do
        let _ ← blockSearchAt solve p observations delta (blockSearchCap p)
        let y ← blockSearchAt solve p observations delta (blockSearchThreshold solve p observations delta)
        return blockReadback p y := rfl

def blockReadbackFunctional (p : BlockSolverParams) (y : Fin p.moments → ℚ) :
    MvPolynomial (Fin p.layout.size) ℝ →ₗ[ℝ] ℝ :=
  normalizedMomentMap p.layout.size p.degree (fun i => (y i : ℝ))

@[simp] theorem blockReadbackFunctional_one (p : BlockSolverParams) (y : Fin p.moments → ℚ) :
    blockReadbackFunctional p y 1 = 1 :=
  normalizedMomentMap_one p.layout.size p.degree (fun i => (y i : ℝ))

theorem block_readback_raw_value (p : BlockSolverParams) (y : Fin p.moments → ℚ) (g : RawPoly) :
    (evalAffineScalar (rawAffine p.layout.size p.degree g) y : ℝ) =
      blockReadbackFunctional p y (g.toPoly p.layout.size) := by
  change Fin (momentDimension p.layout.size p.degree) → ℚ at y
  have hr (f : Fin (momentDimension p.layout.size p.degree) → ℚ) :
      ((List.finRange (momentDimension p.layout.size p.degree)).map f).sum = ∑ i, f i := by
    simp only [List.finRange, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  change (((rawAffine p.layout.size p.degree g).constant +
    ((List.finRange (momentDimension p.layout.size p.degree)).map
      fun r => (rawAffine p.layout.size p.degree g).linear r * y r).sum : ℚ) : ℝ) = _
  rw [hr]
  push_cast
  exact rawAffine_value g (fun i => (y i : ℝ))

@[simp] theorem blockReadback_weight (p : BlockSolverParams) (y : Fin p.moments → ℚ)
    (i : Fin p.layout.records) :
    ((blockReadback p y).weight i : ℝ) = blockReadbackFunctional p y (decoderBlockWeight p.layout i) := by
  change (evalAffineScalar (rawAffine p.layout.size p.degree (indeterminate p.layout.size i.val)) y : ℝ) = _
  rw [block_readback_raw_value]
  have h : (indeterminate p.layout.size i.val).toPoly p.layout.size = decoderBlockWeight p.layout i :=
    RawCertificate.toPoly_indeterminate ⟨i.val, p.layout.weight_lt_size i.isLt⟩
  rw [h]

@[simp] theorem blockReadback_numerator (p : BlockSolverParams) (y : Fin p.moments → ℚ)
    (i : Fin p.layout.records) (j : Fin p.layout.dimension) :
    ((blockReadback p y).numerator i j : ℝ) =
      blockReadbackFunctional p y (decoderBlockWeight p.layout i * X (decoderBlockMeanSite p.layout j)) := by
  change (evalAffineScalar (rawAffine p.layout.size p.degree (RawCertificate.mul p.layout.size
    (indeterminate p.layout.size i.val) (indeterminate p.layout.size (p.layout.mean j.val)))) y : ℝ) = _
  rw [block_readback_raw_value, RawCertificate.toPoly_mul]
  have h1 : (indeterminate p.layout.size i.val).toPoly p.layout.size = decoderBlockWeight p.layout i :=
    RawCertificate.toPoly_indeterminate ⟨i.val, p.layout.weight_lt_size i.isLt⟩
  have h2 : (indeterminate p.layout.size (p.layout.mean j.val)).toPoly p.layout.size =
      X (decoderBlockMeanSite p.layout j) :=
    RawCertificate.toPoly_indeterminate ⟨p.layout.mean j.val, p.layout.mean_lt_size j.isLt⟩
  rw [h1, h2]

theorem blockReadback_candidate (p : BlockSolverParams) (y : Fin p.moments → ℚ)
    (i : Fin p.layout.records) :
    ofRat (fun j => (blockReadback p y).numerator i j / (blockReadback p y).weight i) =
      decoderBlockCandidate p.layout (blockReadbackFunctional p y) i := by
  ext j
  change ((blockReadback p y).numerator i j / (blockReadback p y).weight i : ℚ) =
    decoderConditionedFunctional (blockReadbackFunctional p y) (decoderBlockWeight p.layout i)
      (X (decoderBlockMeanSite p.layout j))
  rw [Rat.cast_div, blockReadback_weight, blockReadback_numerator, decoderConditionedFunctional_apply]

def blockCardinalRow (p : BlockSolverParams) : RawPoly :=
  RawCertificate.sub (weightSum p.layout) (constant p.layout.size p.inliers)

theorem blockCardinalRow_toPoly (p : BlockSolverParams) :
    (blockCardinalRow p).toPoly p.layout.size =
      (∑ i : Fin p.layout.records, decoderBlockWeight p.layout i) - C (p.inliers : ℝ) := by
  rw [blockCardinalRow, RawCertificate.toPoly_sub, RawCertificate.toPoly_constant, weightSum, MaxCut.toPoly_flatMap]
  push_cast
  congr 1
  have hr (f : ℕ → MvPolynomial (Fin p.layout.size) ℝ) :
      ((List.range p.layout.records).map f).sum = ∑ i : Fin p.layout.records, f i := by
    rw [Coords.sum_map_getElem]
    exact Fintype.sum_equiv (finCongr List.length_range) _ _ fun i => by simp
  rw [hr]
  exact sum_congr rfl fun i _ =>
    RawCertificate.toPoly_indeterminate ⟨i.val, p.layout.weight_lt_size i.isLt⟩

def blockBooleanRow (a : Layout) (i : Fin a.records) : RawPoly :=
  RawCertificate.sub (RawCertificate.pow a.size (indeterminate a.size i.val) 2) (indeterminate a.size i.val)

theorem blockBooleanRow_mem (a : Layout) (i : Fin a.records) :
    blockBooleanRow a i ∈ booleanEquations a :=
  List.mem_map_of_mem (List.mem_range.mpr i.isLt)

theorem blockBooleanRow_toPoly (a : Layout) (i : Fin a.records) :
    (blockBooleanRow a i).toPoly a.size = decoderBlockWeight a i ^ 2 - decoderBlockWeight a i := by
  rw [blockBooleanRow, RawCertificate.toPoly_sub, RawCertificate.toPoly_pow]
  have h : (indeterminate a.size i.val).toPoly a.size = decoderBlockWeight a i :=
    RawCertificate.toPoly_indeterminate ⟨i.val, a.weight_lt_size i.isLt⟩
  rw [h]

def blockEqualities (p : BlockSolverParams) (observations : ℕ → ℕ → ℚ) : List RawPoly :=
  blockCardinalRow p :: (booleanEquations p.layout ++ blockMeanEquations p.layout p.inliers observations ++
    blockMomentEquationsRaw p.layout p.inliers p.momentUpper p.momentGramScale observations)

theorem blockSearch_positive_tolerance (p : BlockSolverParams) {delta : ℚ} (hδ : 0 < delta) :
    0 < blockSearchTolerance p delta := by
  unfold blockSearchTolerance
  positivity

theorem blockSolver_constant_mem (p : BlockSolverParams) (observations : ℕ → ℕ → ℚ) (T slack : ℚ) :
    blockSolverLocal p.degree (constant p.layout.size 1) slack ∈ blockSolverRows p observations T slack := by
  exact List.mem_append.mpr (.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

theorem blockSolver_ball_mem (p : BlockSolverParams) (observations : ℕ → ℕ → ℚ) (T slack : ℚ) :
    blockSolverLocal p.degree (blockSolverBall p) slack ∈ blockSolverRows p observations T slack := by
  exact List.mem_append.mpr (.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))))

theorem blockSolver_equalities_mem (p : BlockSolverParams) (observations : ℕ → ℕ → ℚ) (T slack : ℚ)
    {g : RawPoly} (hg : g ∈ blockEqualities p observations) :
    blockSolverLocal p.degree g slack ∈ blockSolverRows p observations T slack ∧
    blockSolverLocal p.degree (RawCertificate.scale (-1) g) slack ∈ blockSolverRows p observations T slack := by
  constructor <;> apply List.mem_append.mpr <;> right
  · exact List.mem_flatMap.mpr ⟨g, hg, List.mem_cons_self⟩
  · exact List.mem_flatMap.mpr ⟨g, hg, List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem blockSearchAt_local {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolve : ∀ P : Problem, P.Valid → ∀ η γ : ℚ, 0 < η → 0 < γ → Correct P η γ (solve (P, η, γ)))
    (p : BlockSolverParams) (observations : ℕ → ℕ → ℚ) (delta T : ℚ)
    (hR : 0 ≤ p.momentRadius) (hδ : 0 < delta)
    {y : Fin p.moments → ℚ} (hy : blockSearchAt solve p observations delta T = some y)
    (g : RawPoly) (hg : blockSolverLocal p.degree g (blockSearchSlack delta) ∈
      blockSolverRows p observations T (blockSearchSlack delta)) :
    LocalCertificate (blockReadbackFunctional p y) p.degree (g.toPoly p.layout.size) (delta : ℝ) := by
  have h := localizingProgram_lower g (blockSearchSlack delta) (blockSearchTolerance p delta)
    (fun i : Fin p.moments => (y i : ℝ))
    (fun x => solveAffineBlocks_mem_sound solve hsolve p.momentRadius (blockSearchTolerance p delta)
      (blockSolverRows p observations T (blockSearchSlack delta)) hR (blockSearch_positive_tolerance p hδ) hy hg x)
  have hb : ((blockSearchSlack delta : ℚ) : ℝ) + (blockSearchTolerance p delta : ℝ) ≤ delta := by
    have hh : (blockSearchTolerance p delta : ℝ) ≤ (delta : ℝ) ^ 2 := by
      unfold blockSearchTolerance
      push_cast
      exact div_le_self (sq_nonneg _) (by nlinarith only [Nat.cast_nonneg (α := ℝ) p.layout.records])
    unfold blockSearchSlack
    push_cast
    linarith only [hh]
  intro q hq
  exact (neg_le_neg (mul_le_mul_of_nonneg_right hb (sq_nonneg (coeffNorm q)))).trans (h q hq)

theorem blockSearchAt_local_eq {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolve : ∀ P : Problem, P.Valid → ∀ η γ : ℚ, 0 < η → 0 < γ → Correct P η γ (solve (P, η, γ)))
    (p : BlockSolverParams) (observations : ℕ → ℕ → ℚ) (delta T : ℚ)
    (hR : 0 ≤ p.momentRadius) (hδ : 0 < delta)
    {y : Fin p.moments → ℚ} (hy : blockSearchAt solve p observations delta T = some y)
    {g : RawPoly} (hg : g ∈ blockEqualities p observations) :
    LocalCertificate (blockReadbackFunctional p y) p.degree (g.toPoly p.layout.size) (delta : ℝ) ∧
    LocalCertificate (blockReadbackFunctional p y) p.degree (-(g.toPoly p.layout.size)) (delta : ℝ) := by
  obtain ⟨h1, h2⟩ := blockSolver_equalities_mem p observations T (blockSearchSlack delta) hg
  refine ⟨blockSearchAt_local hsolve p observations delta T hR hδ hy g h1, ?_⟩
  have h := blockSearchAt_local hsolve p observations delta T hR hδ hy _ h2
  simpa only [RawCertificate.toPoly_scale, Rat.cast_neg, Rat.cast_one, map_neg, map_one, neg_mul, one_mul] using h

theorem solveBlockMoments_extract {solve : SoS.Solver.Input → SoS.Solver.Output}
    (p : BlockSolverParams) (observations : ℕ → ℕ → ℚ) (delta : ℚ)
    {M : BlockMoments p.layout.records p.layout.dimension}
    (hM : solveBlockMoments solve p observations delta = some M) :
    ∃ y : Fin p.moments → ℚ,
      0 < p.inliers ∧
      (blockSearchAt solve p observations delta (blockSearchCap p)).isSome ∧
      blockSearchAt solve p observations delta (blockSearchThreshold solve p observations delta) = some y ∧
      M = blockReadback p y := by
  rw [solveBlockMoments_eq_search] at hM
  split at hM
  · simp at hM
  · rename_i hI
    obtain ⟨v, hv, hM⟩ := Option.bind_eq_some_iff.mp hM
    obtain ⟨y, hy, he⟩ := Option.bind_eq_some_iff.mp hM
    exact ⟨y, Nat.pos_of_ne_zero hI, by simp [hv], hy, (Option.some.inj he).symm⟩

/-- The actual returned vector satisfies each needed normalized block row. -/
theorem blockSearchAt_rows {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolve : ∀ P : Problem, P.Valid → ∀ η γ : ℚ, 0 < η → 0 < γ → Correct P η γ (solve (P, η, γ)))
    (p : BlockSolverParams) (observations : ℕ → ℕ → ℚ) (delta T : ℚ)
    (hR : 0 ≤ p.momentRadius) (hδ : 0 < delta)
    {y : Fin p.moments → ℚ} (hy : blockSearchAt solve p observations delta T = some y) :
    let L := blockReadbackFunctional p y
    let w := decoderBlockWeight p.layout
    LocalCertificate L p.degree 1 (delta : ℝ) ∧
    LocalCertificate L p.degree ((blockSolverBall p).toPoly p.layout.size) (delta : ℝ) ∧
    (∀ i : Fin p.layout.records, LocalCertificate L p.degree (w i ^ 2 - w i) (delta : ℝ) ∧
      LocalCertificate L p.degree (-(w i ^ 2 - w i)) (delta : ℝ)) ∧
    (∀ g ∈ blockMomentEquationsRaw p.layout p.inliers p.momentUpper p.momentGramScale observations,
      LocalCertificate L p.degree (g.toPoly p.layout.size) (delta : ℝ) ∧
      LocalCertificate L p.degree (-(g.toPoly p.layout.size)) (delta : ℝ)) ∧
    LocalCertificate L p.degree ((blockCardinalRow p).toPoly p.layout.size) (delta : ℝ) ∧
    LocalCertificate L p.degree (-((blockCardinalRow p).toPoly p.layout.size)) (delta : ℝ) := by
  have hPos := blockSearchAt_local hsolve p observations delta T hR hδ hy (constant p.layout.size 1)
    (blockSolver_constant_mem p observations T (blockSearchSlack delta))
  rw [RawCertificate.toPoly_constant, Rat.cast_one, map_one] at hPos
  have hball := blockSearchAt_local hsolve p observations delta T hR hδ hy (blockSolverBall p)
    (blockSolver_ball_mem p observations T (blockSearchSlack delta))
  refine ⟨hPos, hball, ?_, ?_, blockSearchAt_local_eq hsolve p observations delta T hR hδ hy List.mem_cons_self⟩
  · intro i
    have hi : blockBooleanRow p.layout i ∈ blockEqualities p observations := by
      simp only [blockEqualities, List.mem_cons, List.mem_append]
      exact .inr (.inl (.inl (blockBooleanRow_mem _ _)))
    have hb := blockSearchAt_local_eq hsolve p observations delta T hR hδ hy hi
    simpa only [blockBooleanRow_toPoly] using hb
  · intro g hg
    have hmem : g ∈ blockEqualities p observations := by
      simp only [blockEqualities, List.mem_cons, List.mem_append]
      exact .inr (.inr hg)
    exact blockSearchAt_local_eq hsolve p observations delta T hR hδ hy hmem

private theorem block_local_mono {σ : Type*} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {D : ℕ}
    {g : MvPolynomial σ ℝ} {δ ε : ℝ} (h : LocalCertificate L D g δ) (he : δ ≤ ε) :
    LocalCertificate L D g ε := by
  intro p hp
  exact (neg_le_neg (mul_le_mul_of_nonneg_right he (sq_nonneg (coeffNorm p)))).trans (h p hp)

theorem blockSearchAt_weights {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolve : ∀ P : Problem, P.Valid → ∀ η γ : ℚ, 0 < η → 0 < γ → Correct P η γ (solve (P, η, γ)))
    (p : BlockSolverParams) (observations : ℕ → ℕ → ℚ) (delta T : ℚ)
    (hR : 0 ≤ p.momentRadius) (hδ : 0 < delta) (hD : 2 ≤ p.degree)
    {y : Fin p.moments → ℚ} (hy : blockSearchAt solve p observations delta T = some y) :
    (∀ i : Fin p.layout.records, -2 * (delta : ℝ) ≤ ((blockReadback p y).weight i : ℝ) ∧
      ((blockReadback p y).weight i : ℝ) ≤ 1 + 5 * (delta : ℝ)) ∧
    |(∑ i : Fin p.layout.records, ((blockReadback p y).weight i : ℝ)) - (p.inliers : ℝ)| ≤ delta := by
  let L := blockReadbackFunctional p y
  let w := decoderBlockWeight p.layout
  have hδ' : (0 : ℝ) ≤ delta := by exact_mod_cast hδ.le
  obtain ⟨hpos, _, hBool, _, hCard, hCard'⟩ := blockSearchAt_rows hsolve p observations delta T hR hδ hy
  have hlin (a : ℝ) (z : MvPolynomial (Fin p.layout.size) ℝ) : L (C a * z) = a * L z := by
    rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
  have hconst (a : ℝ) : L (C a) = a := by
    have h := hlin a 1
    simpa only [mul_one, L, blockReadbackFunctional_one] using h
  constructor
  · intro i
    rw [blockReadback_weight]
    have hwD : (w i).totalDegree ≤ 1 := by simp [w, decoderBlockWeight]
    have hwN : coeffNorm1 (w i) = 1 := by simp [w, decoderBlockWeight]
    have hbD : (w i ^ 2 - w i).totalDegree ≤ 2 := (totalDegree_sub _ _).trans
      (max_le (by simpa using totalDegree_pow_le_of_le 2 hwD) (hwD.trans (by decide)))
    have hs := decoder_local_square_lower (p := w i) hδ' hpos
      (by simp only [totalDegree_one, zero_add]; omega)
    simp only [one_mul, hwN, one_pow, mul_one] at hs
    have eBool := decoder_local_eq_sq_abs (p := (1 : MvPolynomial (Fin p.layout.size) ℝ)) hδ'
      (hBool i).1 (hBool i).2 (by
        change (w i ^ 2 - w i).totalDegree + 2 * (1 : MvPolynomial (Fin p.layout.size) ℝ).totalDegree ≤ p.degree
        simp only [totalDegree_one, mul_zero, add_zero]
        omega)
    simp only [one_pow, mul_one, coeffNorm1_one, map_sub] at eBool
    let z := 1 - w i
    have hzD : z.totalDegree ≤ 1 := (totalDegree_sub _ _).trans (by simpa using hwD)
    have hzN : coeffNorm1 z ≤ 2 := coeffNorm1_one_sub_X_le _
    have ht := decoder_local_square_lower (p := z) hδ' hpos
      (by simp only [totalDegree_one, zero_add]; omega)
    have hnorm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (coeffNorm1_nonneg z) hzN 2) hδ'
    norm_num at hnorm
    have hzEq : z ^ 2 = 1 - C (2 : ℝ) * w i + w i ^ 2 := by
      dsimp only [z]
      rw [map_ofNat]
      ring
    rw [one_mul, hzEq, map_add, map_sub, hlin, show L 1 = 1 from blockReadbackFunctional_one p y] at ht
    change -2 * (delta : ℝ) ≤ L (w i) ∧ L (w i) ≤ 1 + 5 * (delta : ℝ)
    exact ⟨by linarith only [hs, (abs_le.mp eBool).2], by linarith only [ht, hnorm, (abs_le.mp eBool).2]⟩
  · simp only [blockReadback_weight]
    have hCardD : ((blockCardinalRow p).toPoly p.layout.size).totalDegree ≤ 1 := by
      rw [blockCardinalRow_toPoly]
      exact (totalDegree_sub _ _).trans (max_le
        (totalDegree_finsetSum_le fun i _ => by simp [decoderBlockWeight]) (by simp only [totalDegree_C]; omega))
    have h := decoder_local_eq_sq_abs (p := (1 : MvPolynomial (Fin p.layout.size) ℝ)) hδ' hCard hCard'
      (by simp only [totalDegree_one, mul_zero, add_zero]; omega)
    simp only [one_pow, mul_one, coeffNorm1_one, blockCardinalRow_toPoly, map_sub, map_sum] at h
    change |(∑ i, L (w i)) - L (C (p.inliers : ℝ))| ≤ delta at h
    rwa [hconst] at h

def blockObjectiveRow (p : BlockSolverParams) (T : ℚ) : SizedBlock p.moments :=
  ⟨p.layout.records + 1, arrowBlock T 1 (fun i : Fin p.layout.records =>
    rawAffine p.layout.size p.degree (indeterminate p.layout.size i.val))⟩

def blockRadiusRow (p : BlockSolverParams) : SizedBlock p.moments :=
  ⟨p.moments + 2, arrowBlock p.momentRadius p.momentRadius (Fin.cases ⟨1, 0⟩
    (fun r : Fin p.moments => ⟨0, fun j => if r = j then 1 else 0⟩))⟩

def blockFixedRows (p : BlockSolverParams) (observations : ℕ → ℕ → ℚ) (slack : ℚ) : List (SizedBlock p.moments) :=
  (blockSolverRows p observations 0 slack).tail

theorem blockSolverRows_eq_cons (p : BlockSolverParams) (observations : ℕ → ℕ → ℚ) (T slack : ℚ) :
    blockSolverRows p observations T slack = blockObjectiveRow p T :: blockFixedRows p observations slack := rfl

theorem blockSearchAt_objective_le {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolve : ∀ P : Problem, P.Valid → ∀ η γ : ℚ, 0 < η → 0 < γ → Correct P η γ (solve (P, η, γ)))
    (p : BlockSolverParams) (observations : ℕ → ℕ → ℚ) (delta T : ℚ)
    (hR : 0 ≤ p.momentRadius) (hδ : 0 < delta) (hδ₁ : delta ≤ 1) (hT : T ≤ blockSearchCap p)
    {y : Fin p.moments → ℚ} (hy : blockSearchAt solve p observations delta T = some y) :
    (∑ i : Fin p.layout.records, ((blockReadback p y).weight i : ℝ) ^ 2) ≤
      (T : ℝ) + (blockSearchResolution delta : ℝ) := by
  let ε : ℝ := (blockSearchTolerance p delta : ℝ)
  let v := fun i : Fin p.layout.records => ((blockReadback p y).weight i : ℝ)
  have hε : 0 < ε := by
    dsimp [ε]
    exact_mod_cast blockSearch_positive_tolerance p hδ
  have hε' : ε ≤ 1 := by
    have hδ₀ : (0 : ℝ) ≤ delta := by exact_mod_cast hδ.le
    have hδ' : (delta : ℝ) ≤ 1 := by exact_mod_cast hδ₁
    have hδ₂ := pow_le_pow_left₀ hδ₀ hδ' 2
    dsimp [ε, blockSearchTolerance]
    push_cast
    exact (div_le_self (sq_nonneg _) (by nlinarith only [Nat.cast_nonneg (α := ℝ) p.layout.records])).trans
      (by simpa only [one_pow] using hδ₂)
  have hmem : blockObjectiveRow p T ∈ blockSolverRows p observations T (blockSearchSlack delta) := by
    rw [blockSolverRows_eq_cons]
    exact List.mem_cons_self
  have hL (x : Fin (p.layout.records + 1) → ℝ) := solveAffineBlocks_mem_sound solve hsolve _ _ _ hR
    (blockSearch_positive_tolerance p hδ) hy hmem x
  have himage : evalAffineBlock (blockObjectiveRow p T).2 (fun i => (y i : ℝ)) = arrowMatrix T 1 v := by
    change evalAffineBlock (arrowBlock T 1 (fun i : Fin p.layout.records =>
      rawAffine p.layout.size p.degree (indeterminate p.layout.size i.val))) (fun i => (y i : ℝ)) = _
    rw [evalAffineBlock_arrow, Rat.cast_one]
    congr 1
    funext i
    rw [rawAffine_value]
    exact (block_readback_raw_value p y _).symm
  have hPSD : (arrowMatrix ((T : ℝ) + ε) (1 + ε) v).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      exact arrowMatrix_symm _ _ _
    · intro x
      have hx := hL x
      rw [himage] at hx
      rw [star_trivial, arrowMatrix_form_shift]
      exact neg_le_iff_add_nonneg.mp hx
  have hS := (arrowMatrix_psd_iff _ _ _ (by linarith only [hε])).mp hPSD
  have hT' : (T : ℝ) ≤ 2 * (p.layout.records : ℝ) := by
    have ht : (T : ℝ) ≤ (blockSearchCap p : ℝ) := by exact_mod_cast hT
    simpa only [blockSearchCap, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] using ht
  have hB : ε * ((T : ℝ) + 1 + ε) ≤ (blockSearchResolution delta : ℝ) := by
    calc
      _ ≤ ε * (2 * (p.layout.records : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [hT', hε']) hε.le
      _ = _ := by
        dsimp [ε, blockSearchTolerance, blockSearchResolution]
        push_cast
        field_simp
        ring
  exact hS.trans (by nlinarith only [hB])

/-- A tested upper endpoint stays accepted even when the oracle's other
decisions in the tolerance band are nonmonotone. -/
theorem scoreInterval_upper_accepted (test : ℚ → Bool) (cap : ℚ) (n : ℕ) (hc : test cap = true) :
    test (scoreInterval test cap n).2 = true := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    rw [scoreInterval, scoreStep]
    dsimp only
    split <;> assumption

theorem scoreInterval_upper_le_of_accepts (test : ℚ → Bool) (cap : ℚ) (n : ℕ) {z : ℝ}
    (hz : 0 ≤ z) (ha : ∀ q : ℚ, z ≤ (q : ℝ) → (q : ℝ) ≤ cap → test q = true) (hc : 0 ≤ cap) :
    ((scoreInterval test cap n).2 : ℝ) ≤ z + (cap : ℝ) / 2 ^ n := by
  have h : ((scoreInterval test cap n).1 : ℝ) ≤ z := by
    induction n with
    | zero => simpa only [scoreInterval, Rat.cast_zero] using hz
    | succ n ih =>
      rw [scoreInterval, scoreStep]
      dsimp only
      let m := ((scoreInterval test cap n).1 + (scoreInterval test cap n).2) / 2
      change (↑(if test m then ((scoreInterval test cap n).1, m) else (m, (scoreInterval test cap n).2)).1 : ℝ) ≤ z
      cases hm : test m
      · simp only [Bool.false_eq_true, ite_false]
        by_contra! hn
        have hb := scoreInterval_bounds test hc n
        have hmc : (m : ℝ) ≤ cap := by
          have hq : m ≤ cap := by dsimp [m]; linarith only [hb.2.1, hb.2.2]
          exact_mod_cast hq
        exact Bool.noConfusion (hm.symm.trans (ha m hn.le hmc))
      · simpa only [hm, ite_true] using ih
  have hw : ((scoreInterval test cap n).2 : ℝ) - ((scoreInterval test cap n).1 : ℝ) =
      (cap : ℝ) / 2 ^ n := by exact_mod_cast scoreInterval_width test cap n
  linarith only [h, hw]

private theorem blockSearch_width_le (p : BlockSolverParams) {delta : ℚ} (hδ : 0 < delta) :
    (blockSearchCap p : ℝ) / 2 ^ (scoreBisectionSteps (blockSearchCap p) (blockSearchResolution delta)) ≤
      (blockSearchResolution delta : ℝ) := by
  let cap : ℚ := blockSearchCap p
  let res : ℚ := blockSearchResolution delta
  have hp : 0 < res := by dsimp [res, blockSearchResolution]; positivity
  have hc : 0 ≤ cap := by dsimp [cap, blockSearchCap]; positivity
  have h2 : cap / res ≤ 2 ^ (scoreBisectionSteps cap res) := by
    refine (MaxCut.le_two_pow_clogQ (cap / res)).trans ?_
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
  have hc' : cap ≤ res * 2 ^ (scoreBisectionSteps cap res) := by
    rw [mul_comm res]
    exact (div_le_iff₀ hp).mp h2
  have h := (div_le_iff₀ (by positivity : (0 : ℚ) < 2 ^ (scoreBisectionSteps cap res))).mpr hc'
  exact_mod_cast h

def blockReturnedRetained {m d : ℕ} (M : BlockMoments m d) (h : ℚ) : Finset (Fin m) :=
  decoderRetained (h : ℝ) (fun i => (M.weight i : ℝ))

@[simp] theorem mem_blockReturnedRetained {m d : ℕ} {M : BlockMoments m d} {h : ℚ} {i : Fin m} :
    i ∈ blockReturnedRetained M h ↔ h ≤ M.weight i := by
  rw [blockReturnedRetained, mem_decoderRetained]
  exact_mod_cast (Iff.rfl : h ≤ M.weight i ↔ h ≤ M.weight i)

/-- The weighted decoder moment is bounded for precisely the candidates and
cutoff used by the executable readout. -/
theorem solveBlockMoments_third_at_threshold {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolve : ∀ P : Problem, P.Valid → ∀ η γ : ℚ, 0 < η → 0 < γ → Correct P η γ (solve (P, η, γ)))
    (p : BlockSolverParams) (observations : ℕ → ℕ → ℚ) (threshold : ℚ)
    (μ : Vec p.layout.dimension) (I : Finset (Fin p.layout.records)) (k : ℕ) {B : ℝ}
    (hI : I.Nonempty) (hk : p.inliers = I.card) (horder : p.layout.order = 2 * (k + 1))
    (hcert : MomentBound (decoderBlockData p.layout observations) I μ p.layout.order p.momentUpper)
    (hMomentR : 0 ≤ p.momentRadius) (hh : 0 < threshold) (hh' : threshold ≤ 1 / 4)
    (hB : 3 ≤ B) (hd : (p.layout.dimension : ℝ) ≤ B) (hm : (p.layout.records : ℝ) ≤ B)
    (ht : (p.layout.order : ℝ) ≤ B ^ 2)
    (hbound : 0 ≤ p.momentUpper) (hGram : 0 ≤ p.momentGramScale)
    (hb : (p.momentUpper : ℝ) ≤ B ^ (4 * p.layout.order))
    (hg : (p.momentGramScale : ℝ) ≤ B ^ (8 * p.layout.order))
    (hR : 0 ≤ p.Rbar) (hRB : (p.Rbar : ℝ) ≤ B) (hμ : ‖μ‖ ≤ (p.Rbar : ℝ))
    (hdata : ∀ i, ‖decoderBlockData p.layout observations i‖ ≤ (p.Rbar : ℝ))
    (hE : (threshold : ℝ) * B ^ (30 * p.layout.order) ≤ 1 / 100)
    (hD : 3 * (p.layout.order + 1) ≤ p.degree)
    {M : BlockMoments p.layout.records p.layout.dimension}
    (hM : solveBlockMoments solve p observations (threshold ^ 2) = some M) :
    (∑ i ∈ I ∩ blockReturnedRetained M threshold, (M.weight i : ℝ) *
      ‖ofRat (fun j => M.numerator i j / M.weight i) - μ‖ ^ p.layout.order) ≤
      (I.card : ℝ) * ((2 : ℝ) ^ p.layout.order * p.momentUpper) +
        (threshold : ℝ) * B ^ (30 * p.layout.order) := by
  obtain ⟨y, _, _, hy, rfl⟩ := solveBlockMoments_extract p observations (threshold ^ 2) hM
  let L := blockReadbackFunctional p y
  let J := blockReturnedRetained (blockReadback p y) threshold
  have hh₀ : (0 : ℝ) < threshold := by exact_mod_cast hh
  have hh₁ : (threshold : ℝ) ≤ 1 / 4 := by
    have hp : (threshold : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := by exact_mod_cast hh'
    norm_num at hp ⊢
    exact hp
  have hδ : (0 : ℚ) < threshold ^ 2 := by positivity
  have hb' : ((threshold ^ 2 : ℚ) : ℝ) ≤ (threshold : ℝ) ^ 2 + ((threshold : ℝ) ^ 2) ^ 2 := by
    rw [Rat.cast_pow]
    linarith only [sq_nonneg ((threshold : ℝ) ^ 2)]
  obtain ⟨hPos, hBall, hBool, hMom, _, _⟩ := blockSearchAt_rows hsolve p observations
    (threshold ^ 2) (blockSearchThreshold solve p observations (threshold ^ 2)) hMomentR hδ hy
  have hkeep (i : Fin p.layout.records) (hi : i ∈ J) : (threshold : ℝ) ≤ L (decoderBlockWeight p.layout i) := by
    rw [← blockReadback_weight]
    exact (mem_decoderRetained.mp hi)
  have h := decoder_block_third_estimate_from_ball p observations μ I J k hI horder hcert
    (blockReadbackFunctional_one p y) hh₀ hh₁ hB hd hm ht hbound hGram hb hg hR hRB hμ hdata hE hD
    (block_local_mono hPos hb') (block_local_mono hBall hb')
    (fun i => block_local_mono (hBool i).1 hb') (fun i => block_local_mono (hBool i).2 hb')
    (fun g hg => by
      obtain ⟨h₁, h₂⟩ := hMom g (by simpa only [hk] using hg)
      exact ⟨block_local_mono h₁ hb', block_local_mono h₂ hb'⟩) hkeep
  convert h using 1
  exact sum_congr rfl fun i _ => by rw [blockReadback_weight, blockReadback_candidate]

def blockFixedPolynomials (p : BlockSolverParams) (observations : ℕ → ℕ → ℚ) : List RawPoly :=
  [constant p.layout.size 1, blockSolverBall p, gramRadius p.layout,
    RawCertificate.mul p.layout.size (blockSolverBall p) (gramRadius p.layout)] ++
    (blockEqualities p observations).flatMap (fun g => [g, RawCertificate.scale (-1) g])

theorem blockFixedRows_eq_cons_map (p : BlockSolverParams) (observations : ℕ → ℕ → ℚ) (slack : ℚ) :
    blockFixedRows p observations slack = blockRadiusRow p ::
      (blockFixedPolynomials p observations).map (fun g => blockSolverLocal p.degree g slack) := by
  let localRow : RawPoly → SizedBlock p.moments :=
    fun g => blockSolverLocal (n := p.layout.size) p.degree g slack
  let signs := fun g => [g, RawCertificate.scale (-1) g]
  let fixed := [constant p.layout.size 1, blockSolverBall p, gramRadius p.layout,
    RawCertificate.mul p.layout.size (blockSolverBall p) (gramRadius p.layout)]
  change blockRadiusRow p :: (fixed.map localRow ++
      (blockEqualities p observations).flatMap (fun g => [localRow g, localRow (RawCertificate.scale (-1) g)])) =
    blockRadiusRow p :: ((fixed ++ (blockEqualities p observations).flatMap signs).map localRow)
  rw [List.map_append, List.map_flatMap]
  rfl

def blockWeightAt (p : BlockSolverParams) (y : Fin p.moments → ℝ) (i : Fin p.layout.records) : ℝ :=
  let f := rawAffine p.layout.size p.degree (indeterminate p.layout.size i.val)
  (f.constant : ℝ) + ∑ j, (f.linear j : ℝ) * y j

theorem blockWeightAt_readback (p : BlockSolverParams) (y : Fin p.moments → ℚ) (i : Fin p.layout.records) :
    blockWeightAt p (fun j => (y j : ℝ)) i = ((blockReadback p y).weight i : ℝ) := by
  unfold blockWeightAt
  rw [rawAffine_value]
  exact (block_readback_raw_value p y _).symm

theorem blockObjectiveRow_eval (p : BlockSolverParams) (T : ℚ) (y : Fin p.moments → ℝ) :
    evalAffineBlock (blockObjectiveRow p T).2 y = arrowMatrix T 1 (blockWeightAt p y) := by
  change Fin (momentDimension p.layout.size p.degree) → ℝ at y
  change evalAffineBlock (arrowBlock T 1 (fun i : Fin p.layout.records =>
    rawAffine p.layout.size p.degree (indeterminate p.layout.size i.val))) y = _
  rw [evalAffineBlock_arrow, Rat.cast_one]
  rfl

theorem blockRadiusRow_eval (p : BlockSolverParams) (y : Fin p.moments → ℝ) :
    evalAffineBlock (blockRadiusRow p).2 y = arrowMatrix p.momentRadius p.momentRadius (Fin.cases 1 y) := by
  change evalAffineBlock (arrowBlock p.momentRadius p.momentRadius (Fin.cases ⟨1, 0⟩
    (fun r : Fin p.moments => ⟨0, fun j => if r = j then 1 else 0⟩))) y = _
  rw [evalAffineBlock_arrow]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp only [Fin.cases_succ, Rat.cast_zero, zero_add, apply_ite (fun r : ℚ => (r : ℝ)),
      Rat.cast_one, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem blockFixedRows_symm (p : BlockSolverParams) (observations : ℕ → ℕ → ℚ) (slack : ℚ)
    (y : Fin p.moments → ℝ) {A : SizedBlock p.moments} (hA : A ∈ blockFixedRows p observations slack) :
    (evalAffineBlock A.2 y).IsSymm := by
  rw [blockFixedRows_eq_cons_map] at hA
  rcases List.mem_cons.mp hA with rfl | ha
  · rw [blockRadiusRow_eval]
    exact arrowMatrix_symm _ _ _
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
    change Fin (momentDimension p.layout.size p.degree) → ℝ at y
    change (evalAffineBlock (localizingProgram p.layout.size p.degree g slack) y).IsSymm
    have h := localizingProgram_correct p.layout.size p.degree g slack y
    change evalAffineBlock (localizingProgram p.layout.size p.degree g slack) y = _ at h
    rw [h]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      localizingMatrix]
    by_cases hij : i = j
    · subst j
      rfl
    · simp [hij, Ne.symm hij, mul_comm]

theorem evalAffineBlock_mix {n d : ℕ} (A : AffineBlock n d)
    (u v : Fin n → ℝ) (h : ℝ) :
    evalAffineBlock A (fun i => (1 - h) * u i + h * v i) =
      (1 - h) • evalAffineBlock A u + h • evalAffineBlock A v := by
  ext i j
  simp only [evalAffineBlock, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hs : (∑ r, (A.linear r i j : ℝ) * ((1 - h) * u r + h * v r)) =
      (1 - h) * (∑ r, (A.linear r i j : ℝ) * u r) + h * (∑ r, (A.linear r i j : ℝ) * v r) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hs]
  ring

theorem blockWeightAt_mix (p : BlockSolverParams) (u v : Fin p.moments → ℝ) (h : ℝ)
    (i : Fin p.layout.records) :
    blockWeightAt p (fun j => (1 - h) * u j + h * v j) i =
      (1 - h) * blockWeightAt p u i + h * blockWeightAt p v i := by
  unfold blockWeightAt
  let f := rawAffine p.layout.size p.degree (indeterminate p.layout.size i.val)
  change (f.constant : ℝ) + ∑ r, (f.linear r : ℝ) * ((1 - h) * u r + h * v r) = _
  have hs : (∑ r, (f.linear r : ℝ) * ((1 - h) * u r + h * v r)) =
      (1 - h) * (∑ r, (f.linear r : ℝ) * u r) + h * (∑ r, (f.linear r : ℝ) * v r) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hs]
  ring

/-- A strictly feasible fixed-row witness with the exact inlier indicator. -/
structure BlockIndicatorWitness (p : BlockSolverParams) (observations : ℕ → ℕ → ℚ)
    (delta : ℚ) (I : Finset (Fin p.layout.records)) where
  moments : Fin p.moments → ℝ
  weights_eq : ∀ i : Fin p.layout.records, blockWeightAt p moments i = decoderIndicator I i
  fixed_margin : ∀ A ∈ blockFixedRows p observations (blockSearchSlack delta), ∀ x : Fin A.1 → ℝ,
    (blockSearchSlack delta : ℝ) * (∑ i, (x i) ^ 2) ≤ x ⬝ᵥ ((evalAffineBlock A.2 moments) *ᵥ x)

theorem blockSearchAt_complete_fixed {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolve : ∀ P : Problem, P.Valid → ∀ η γ : ℚ, 0 < η → 0 < γ → Correct P η γ (solve (P, η, γ)))
    (p : BlockSolverParams) (observations : ℕ → ℕ → ℚ) (delta T : ℚ)
    (hR : 0 < p.momentRadius) (hδ : 0 < delta) (y : Fin p.moments → ℝ)
    (hFixed : ∀ A ∈ blockFixedRows p observations (blockSearchSlack delta), (evalAffineBlock A.2 y).PosSemidef)
    (hObj : ∑ i, (blockWeightAt p y i) ^ 2 ≤ (T : ℝ)) :
    (blockSearchAt solve p observations delta T).isSome := by
  have hR' : (0 : ℝ) < p.momentRadius := by exact_mod_cast hR
  have hRm : blockRadiusRow p ∈ blockFixedRows p observations (blockSearchSlack delta) := by
    rw [blockFixedRows_eq_cons_map]
    exact List.mem_cons_self
  have hRad := hFixed _ hRm
  rw [blockRadiusRow_eval] at hRad
  change (arrowMatrix p.momentRadius p.momentRadius (Fin.cases 1 y)).PosSemidef at hRad
  have hRad' := (arrowMatrix_psd_iff _ _ _ hR').mp hRad
  rw [Fin.sum_univ_succ] at hRad'
  have hY : ∑ i, y i ^ 2 ≤ (p.momentRadius : ℝ) ^ 2 := by
    simp only [Fin.cases_zero, Fin.cases_succ, one_pow] at hRad'
    nlinarith only [hRad']
  unfold blockSearchAt
  apply solveAffineBlocks_complete solve hsolve _ _ _ hR.le (blockSearch_positive_tolerance p hδ)
    (List.length_pos_of_mem (show blockObjectiveRow p T ∈ _ by rw [blockSolverRows_eq_cons]; exact List.mem_cons_self)) y hY
  intro A hA
  rw [blockSolverRows_eq_cons] at hA
  rcases List.mem_cons.mp hA with rfl | ha
  · rw [blockObjectiveRow_eval]
    change (arrowMatrix T 1 (blockWeightAt p y)).PosSemidef
    exact (arrowMatrix_psd_iff _ _ _ zero_lt_one).mpr (by simpa only [mul_one] using hObj)
  · exact hFixed _ ha

/-- Exact feasibility of the source's convex competitor follows from the
accepted solver error and the strict point-mass row margin. -/
theorem blockSearchAt_mixed_fixed {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolve : ∀ P : Problem, P.Valid → ∀ η γ : ℚ, 0 < η → 0 < γ → Correct P η γ (solve (P, η, γ)))
    (p : BlockSolverParams) (observations : ℕ → ℕ → ℚ) (threshold T : ℚ)
    (I : Finset (Fin p.layout.records)) (W : BlockIndicatorWitness p observations (threshold ^ 2) I)
    (hR : 0 ≤ p.momentRadius) (hh : 0 < threshold) (hh' : threshold ≤ 1 / 4)
    {y : Fin p.moments → ℚ} (hy : blockSearchAt solve p observations (threshold ^ 2) T = some y) :
    let h := (threshold : ℝ)
    ∀ A ∈ blockFixedRows p observations (blockSearchSlack (threshold ^ 2)),
      (evalAffineBlock A.2 (fun i => (1 - h) * (y i : ℝ) + h * W.moments i)).PosSemidef := by
  let h := (threshold : ℝ)
  let δ : ℚ := threshold ^ 2
  let ε : ℝ := (blockSearchTolerance p δ : ℝ)
  let s : ℝ := (blockSearchSlack δ : ℝ)
  have h₀ : 0 < h := by dsimp [h]; exact_mod_cast hh
  have h₁ : h ≤ 1 / 4 := by
    have hp : (threshold : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := by exact_mod_cast hh'
    norm_num at hp
    exact hp
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hε₀ : 0 ≤ ε := by dsimp [ε]; exact_mod_cast (blockSearch_positive_tolerance p hδ).le
  have hε : ε ≤ h ^ 4 := by
    dsimp only [ε, h, δ, blockSearchTolerance]
    push_cast
    rw [← pow_mul]
    exact div_le_self (pow_nonneg (by exact_mod_cast hh.le) _) (by
      nlinarith only [Nat.cast_nonneg (α := ℝ) p.layout.records])
  have hs : s = h ^ 2 - h ^ 4 := by
    dsimp only [s, δ, h, blockSearchSlack]
    push_cast
    rw [← pow_mul]
  have hBudget : (1 - h) * ε ≤ h * s := by
    have hrem : 0 ≤ 1 - h := by linarith only [h₁]
    have hε' := mul_le_mul_of_nonneg_right (show 1 - h ≤ 1 by linarith only [h₀]) hε₀
    rw [one_mul] at hε'
    have hSq : h ^ 2 ≤ h := by nlinarith only [mul_nonneg h₀.le hrem]
    have hlow := mul_nonneg (pow_nonneg h₀.le 3) (show 0 ≤ 1 - h - h ^ 2 by linarith only [hSq, h₁])
    rw [hs]
    nlinarith only [hε', hε, hlow]
  change ∀ A ∈ blockFixedRows p observations (blockSearchSlack δ),
    (evalAffineBlock A.2 (fun i => (1 - h) * (y i : ℝ) + h * W.moments i)).PosSemidef
  intro A hA
  have hAm : A ∈ blockSolverRows p observations T (blockSearchSlack δ) := by
    rw [blockSolverRows_eq_cons]
    exact List.mem_cons_of_mem _ hA
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact blockFixedRows_symm p observations (blockSearchSlack δ) _ hA
  · intro x
    have hRet := solveAffineBlocks_mem_sound solve hsolve p.momentRadius (blockSearchTolerance p δ)
      (blockSolverRows p observations T (blockSearchSlack δ)) hR (blockSearch_positive_tolerance p hδ) hy hAm x
    have hW := W.fixed_margin A hA x
    have hRet' := mul_le_mul_of_nonneg_left hRet (show 0 ≤ 1 - h by linarith only [h₁])
    have hW' := mul_le_mul_of_nonneg_left hW h₀.le
    have hSum := mul_le_mul_of_nonneg_right hBudget (show 0 ≤ ∑ i, (x i) ^ 2 from
      sum_nonneg fun i _ => sq_nonneg (x i))
    rw [star_trivial, evalAffineBlock_mix, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    change -(ε * ∑ i, (x i) ^ 2) ≤ _ at hRet
    change (1 - h) * (-(ε * ∑ i, (x i) ^ 2)) ≤ _ at hRet'
    change h * (s * ∑ i, (x i) ^ 2) ≤ _ at hW'
    nlinarith only [hRet', hW', hSum]

/-- A returned point is nearly optimal against the exact indicator mixture,
with no assumption that noisy oracle decisions are monotone. -/
theorem blockSearchAt_mixture_near_optimal {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolve : ∀ P : Problem, P.Valid → ∀ η γ : ℚ, 0 < η → 0 < γ → Correct P η γ (solve (P, η, γ)))
    (p : BlockSolverParams) (observations : ℕ → ℕ → ℚ) (threshold : ℚ)
    (I : Finset (Fin p.layout.records)) (W : BlockIndicatorWitness p observations (threshold ^ 2) I)
    (hR : 0 < p.momentRadius) (hh : 0 < threshold) (hh' : threshold ≤ 1 / 4)
    {y : Fin p.moments → ℚ} (hy : blockSearchAt solve p observations (threshold ^ 2)
      (blockSearchThreshold solve p observations (threshold ^ 2)) = some y) :
    let h := (threshold : ℝ)
    let v := fun i : Fin p.layout.records => ((blockReadback p y).weight i : ℝ)
    (∑ i, v i ^ 2) ≤ (∑ i, ((1 - h) * v i + h * decoderIndicator I i) ^ 2) + h ^ 4 := by
  let h := (threshold : ℝ)
  let δ := threshold ^ 2
  let T := blockSearchThreshold solve p observations δ
  let v := fun i : Fin p.layout.records => ((blockReadback p y).weight i : ℝ)
  let mix := fun i : Fin p.moments => (1 - h) * (y i : ℝ) + h * W.moments i
  let z := ∑ i, (blockWeightAt p mix i) ^ 2
  let test := fun T => (blockSearchAt solve p observations δ T).isSome
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ₁ : δ ≤ 1 := by
    dsimp only [δ]
    exact (pow_le_pow_left₀ hh.le (show threshold ≤ 1 by linarith only [hh']) 2).trans (by norm_num)
  have hcap : 0 ≤ blockSearchCap p := by unfold blockSearchCap; positivity
  have hT : T ≤ blockSearchCap p := (scoreInterval_bounds test hcap _).2.2
  have hFix := blockSearchAt_mixed_fixed hsolve p observations threshold T I W hR.le hh hh' hy
  have hPass (q : ℚ) (hq : z ≤ (q : ℝ)) (_ : (q : ℝ) ≤ (blockSearchCap p : ℝ)) : test q = true :=
    blockSearchAt_complete_fixed hsolve p observations δ q hR hδ mix hFix hq
  have hB := scoreInterval_upper_le_of_accepts test (blockSearchCap p)
    (scoreBisectionSteps (blockSearchCap p) (blockSearchResolution δ)) (sum_nonneg fun _ _ => sq_nonneg _) hPass hcap
  have hWidth := blockSearch_width_le p hδ
  have hObj := blockSearchAt_objective_le hsolve p observations δ T hR.le hδ hδ₁ hT hy
  have hZ : z = ∑ i, ((1 - h) * v i + h * decoderIndicator I i) ^ 2 := by
    dsimp only [z, mix, v]
    simp only [blockWeightAt_mix, blockWeightAt_readback, W.weights_eq]
  have hRes : (blockSearchResolution δ : ℝ) = h ^ 4 / 4 := by
    dsimp [δ, h, blockSearchResolution]
    push_cast
    rw [← pow_mul]
  change (T : ℝ) ≤ _ at hB
  change (∑ i, v i ^ 2) ≤ _ at hObj
  change (∑ i, v i ^ 2) ≤ _
  linarith only [hB, hWidth, hObj, hZ, hRes, pow_nonneg (show 0 ≤ h by dsimp [h]; exact_mod_cast hh.le) 4]

/-- The first two estimates apply to the returned weights and the actual
cutoff once an exact inlier point supplies the feasible fixed-row witness. -/
theorem solveBlockMoments_firstTwo_at_threshold {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolve : ∀ P : Problem, P.Valid → ∀ η γ : ℚ, 0 < η → 0 < γ → Correct P η γ (solve (P, η, γ)))
    (p : BlockSolverParams) (observations : ℕ → ℕ → ℚ) (threshold : ℚ)
    (I : Finset (Fin p.layout.records)) (W : BlockIndicatorWitness p observations (threshold ^ 2) I)
    (hI : I.Nonempty) (hk : p.inliers = I.card) (hR : 0 < p.momentRadius)
    (hh : 0 < threshold) (hh' : threshold ≤ 1 / 4) (hD : 2 ≤ p.degree)
    {M : BlockMoments p.layout.records p.layout.dimension}
    (hM : solveBlockMoments solve p observations (threshold ^ 2) = some M) :
    |(∑ i ∈ blockReturnedRetained M threshold, (M.weight i : ℝ)) - (I.card : ℝ)| ≤
      2 * (p.layout.records : ℝ) * (threshold : ℝ) ∧
    ((I.card : ℝ) / p.layout.records) * I.card - 5 * (p.layout.records : ℝ) * (threshold : ℝ) ≤
      ∑ i ∈ I ∩ blockReturnedRetained M threshold, (M.weight i : ℝ) := by
  obtain ⟨y, _, _, hy, rfl⟩ := solveBlockMoments_extract p observations (threshold ^ 2) hM
  let h := (threshold : ℝ)
  let v := fun i : Fin p.layout.records => ((blockReadback p y).weight i : ℝ)
  have h₀ : 0 < h := by dsimp [h]; exact_mod_cast hh
  have h₁ : h ≤ 1 / 4 := by
    have hp : (threshold : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := by exact_mod_cast hh'
    norm_num at hp
    exact hp
  have hδ : 0 < threshold ^ 2 := by positivity
  obtain ⟨hw, hc⟩ := blockSearchAt_weights hsolve p observations (threshold ^ 2)
    (blockSearchThreshold solve p observations (threshold ^ 2)) hR.le hδ hD hy
  rw [Rat.cast_pow, hk] at hc
  have hopt := blockSearchAt_mixture_near_optimal hsolve p observations threshold I W hR hh hh' hy
  have hm : 0 < p.layout.records := by
    have hu := Finset.card_le_univ I
    rw [Fintype.card_fin] at hu
    exact hI.card_pos.trans_le hu
  have hmR : (1 : ℝ) ≤ p.layout.records := by exact_mod_cast hm
  apply decoder_retention_overlap_estimates hm I v h₀ h₁ _ _ hopt
  · intro i
    obtain ⟨hlo, hhi⟩ := hw i
    rw [Rat.cast_pow] at hlo hhi
    exact ⟨by nlinarith only [hlo, sq_nonneg h], by nlinarith only [hhi, sq_nonneg h]⟩
  · exact hc.trans (by nlinarith only [mul_le_mul_of_nonneg_right hmR (sq_nonneg h)])

/-- The cap is accepted for the exact inlier witness, and the search preserves
an accepted upper endpoint through every bisection step. -/
theorem solveBlockMoments_some_of_witness {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolve : ∀ P : Problem, P.Valid → ∀ η γ : ℚ, 0 < η → 0 < γ → Correct P η γ (solve (P, η, γ)))
    (p : BlockSolverParams) (observations : ℕ → ℕ → ℚ) (delta : ℚ)
    (I : Finset (Fin p.layout.records)) (W : BlockIndicatorWitness p observations delta I)
    (hR : 0 < p.momentRadius) (hδ : 0 < delta) (hδ' : delta ≤ 1) (hk : p.inliers ≠ 0) :
    (solveBlockMoments solve p observations delta).isSome := by
  have hs : (0 : ℝ) ≤ blockSearchSlack delta := by
    have hsQ : 0 ≤ blockSearchSlack delta := by
      unfold blockSearchSlack
      nlinarith only [mul_nonneg hδ.le (show 0 ≤ 1 - delta by linarith only [hδ'])]
    exact_mod_cast hsQ
  have hFixed (A : SizedBlock p.moments) (hA : A ∈ blockFixedRows p observations (blockSearchSlack delta)) :
      (evalAffineBlock A.2 W.moments).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      exact blockFixedRows_symm p observations (blockSearchSlack delta) _ hA
    · intro x
      rw [star_trivial]
      exact (mul_nonneg hs (sum_nonneg fun i _ => sq_nonneg (x i))).trans (W.fixed_margin A hA x)
  have hObj : (∑ i, (blockWeightAt p W.moments i) ^ 2) ≤ (blockSearchCap p : ℝ) := by
    simp only [W.weights_eq]
    calc
      _ ≤ ∑ _ : Fin p.layout.records, (1 : ℝ) := by
        refine sum_le_sum fun i _ => ?_
        unfold decoderIndicator
        split <;> norm_num
      _ ≤ _ := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, blockSearchCap,
          Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
        nlinarith only [Nat.cast_nonneg (α := ℝ) p.layout.records]
  have hc := blockSearchAt_complete_fixed hsolve p observations delta (blockSearchCap p) hR hδ
    W.moments hFixed hObj
  have ht : (blockSearchAt solve p observations delta (blockSearchThreshold solve p observations delta)).isSome :=
    scoreInterval_upper_accepted (fun q => (blockSearchAt solve p observations delta q).isSome) _ _ hc
  obtain ⟨yc, hyc⟩ := Option.isSome_iff_exists.mp hc
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ht
  rw [solveBlockMoments_eq_search, if_neg hk, hyc]
  change ((blockSearchAt solve p observations delta (blockSearchThreshold solve p observations delta)).bind _).isSome = true
  rw [hy]
  rfl

end

end ListDecoding
