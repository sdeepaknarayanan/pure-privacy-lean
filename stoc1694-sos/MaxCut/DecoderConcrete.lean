module

public import MaxCut.Enclosure

@[expose] public section

/-!
# The executed decoder

The decoder asks the solver to minimize `∑ₗ Ẽ[pₗ - vₗ]²` (`decProblem`: no linear term, the
squared terms of the score problem at `lp = 1`) and keeps the repaired table
`repTab θ (outTab n D out)` of the output. `decode_correct`: the table is valid in degree `D`, and
its sketch is within `√γ + √k δ` of the best sketch distance of every valid functional
(`decoder_bound`).
-/

set_option autoImplicit false

open MvPolynomial SoS SoS.Solver

namespace MaxCut

variable {n k : ℕ}

/-- The decoder problem. -/
noncomputable def decProblem (Z : Fin k → Fin n → Fin n → ℚ) (b : Fin n → ℚ) (v : Fin k → ℚ)
    (D : ℕ) : Problem :=
  cubeProblem n D [] ((List.finRange k).map fun l ↦ rawQuad (penA Z b 1 l) (penC 1 v l))

theorem decProblem_valid (Z : Fin k → Fin n → Fin n → ℚ) (b : Fin n → ℚ) (v : Fin k → ℚ)
    {D : ℕ} (hD : Even D) (hD2 : 2 ≤ D) (hn : 0 < n) : (decProblem Z b v D).Valid := by
  refine cubeProblem_valid hD hD2 hn fun q hq ↦ ?_
  rcases List.mem_cons.1 hq with rfl | hq
  · simp [toPoly_nil]
  · obtain ⟨l, -, rfl⟩ := List.mem_map.1 hq
    exact (totalDegree_rawQuad_le _ _).trans hD2

theorem apply_pen_one {L : Fnl n} (h1 : L 1 = 1) (Z : Fin k → Fin n → Fin n → ℚ) (b : Fin n → ℚ)
    (v : Fin k → ℚ) (l : Fin k) :
    L (RawPoly.toPoly n (rawQuad (penA Z b 1 l) (penC 1 v l))) =
      L (sketchPoly (Zr Z) (br b) l) - (vr v) l := by
  rw [toPoly_pen, apply_C_mul, map_sub, ← mul_one (C (v l : ℝ)), apply_C_mul, h1]
  simp [vr]

theorem objective_decProblem (Z : Fin k → Fin n → Fin n → ℚ) (b : Fin n → ℚ) (v : Fin k → ℚ)
    (D : ℕ) (E : PseudoExpectation (Fin n) D) :
    (decProblem Z b v D).objective E =
      ∑ l, (E (sketchPoly (Zr Z) (br b) l) - (vr v) l) ^ 2 := by
  show E (RawPoly.toPoly n []) + (((List.finRange k).map fun l ↦
      rawQuad (penA Z b 1 l) (penC 1 v l)).map fun q ↦ E (RawPoly.toPoly n q) ^ 2).sum = _
  rw [toPoly_nil, map_zero, zero_add, List.map_map, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun l _ ↦ ?_
  have h := apply_pen_one (L := E.toLinearMap) E.map_one Z b v l
  simp only [PseudoExpectation.coe_toLinearMap] at h
  simp only [Function.comp_apply, h]

/-- The data of a correct decoder output. -/
structure DecOut (Z : Fin k → Fin n → Fin n → ℚ) (b : Fin n → ℚ) (v : Fin k → ℚ) (D : ℕ)
    (η γ : ℚ) (out : RawPoly) (E : PseudoExpectation (Fin n) D) : Prop where
  moments : HasMoments E (out.toPoly n)
  approx : E.ApproxSatisfies (decProblem Z b v D).system ((η : ℝ) + γ)
  opt : ∀ E' : PseudoExpectation (Fin n) D,
    E'.ApproxSatisfies (decProblem Z b v D).system η →
      (decProblem Z b v D).objective E ≤ (decProblem Z b v D).objective E' + γ

theorem exists_decOut {Z : Fin k → Fin n → Fin n → ℚ} {b : Fin n → ℚ} {v : Fin k → ℚ} {D : ℕ}
    {η γ : ℚ} {out : RawPoly} (h : Correct (decProblem Z b v D) η γ (some out)) :
    ∃ E, DecOut Z b v D η γ out E := by
  obtain ⟨E, h1, h2, h3⟩ := h
  exact ⟨E, h1, h2, h3⟩

/-- **The executed decoder.** -/
theorem decode_correct {Z : Fin k → Fin n → Fin n → ℚ} {b : Fin n → ℚ} {v : Fin k → ℚ} {D : ℕ}
    (hD : Even D) (hD2 : 2 ≤ D) (hn : 0 < n) {η γ θ : ℚ} (hη : 0 ≤ η) (hγ : 0 ≤ γ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {out : RawPoly} {E : PseudoExpectation (Fin n) D}
    (hS : DecOut Z b v D η γ out E)
    (hθ : ((η : ℝ) + γ) * D *
      ((Duality.Boolean.levels (D / 2) : Finset (Finset (Fin n))).card) ≤ θ)
    {Q : ℝ} (hQ : 0 ≤ Q)
    (hQp : ∀ l, ∑ i, ∑ j, |((penA Z b 1 l i j : ℚ) : ℝ)| + |((penC 1 v l : ℚ) : ℝ)| ≤ Q) :
    let B : ℝ := (1 + n + ((η : ℝ) + γ) *
      coeffNorm ((C (n : ℝ) - ∑ i : Fin n, X i ^ 2 : Poly n))) ^ (D / 2)
    let δ : ℝ := 2 * ((η : ℝ) + γ) * Q + θ * (Q + Q * B)
    Valid (ofTab (repTab θ (outTab n D out))) D ∧
      ∀ L' : Fnl n, Valid L' D →
        ‖sketch (Zr Z) (weightS (br b) * pmom (ofTab (repTab θ (outTab n D out))) *
            weightS (br b)) - vr v‖ ≤
          ‖sketch (Zr Z) (weightS (br b) * pmom L' * weightS (br b)) - vr v‖ +
            Real.sqrt γ + Real.sqrt k * δ := by
  intro B δ
  set η' : ℝ := (η : ℝ) + γ
  have hη' : 0 ≤ η' := by positivity
  have hcube := approxSatisfies_cube hS.approx
  have hV : Valid (ofTab (repTab θ (outTab n D out))) D := by
    have hv := valid_repair E (η' := η') (θ := θ) hη' hcube hθ (by exact_mod_cast hθ1)
    exact hv.of_agree fun p hp ↦ repair_eq_ofTab hS.moments θ hp
  refine ⟨hV, fun L' hL' ↦ ?_⟩
  have hball : (C (n : ℝ) - ∑ i : Fin n, X i ^ 2 : Poly n) ∈ (decProblem Z b v D).system.ineq := by
    show _ ∈ (decProblem Z b v D).ineqList
    simp only [decProblem]; rw [ineqList_cubeProblem]; exact List.mem_singleton_self _
  have hD' : 2 ≤ 2 * (D / 2) := by obtain ⟨t, ht⟩ := hD; omega
  have hB0 : 0 ≤ B := by
    have := coeffNorm_nonneg ((C (n : ℝ) - ∑ i : Fin n, X i ^ 2 : Poly n))
    positivity
  -- optimality against `L'`
  have hopt : ∀ L'' : Fnl n, Valid L'' D →
      ∑ l, (E (sketchPoly (Zr Z) (br b) l) - (vr v) l) ^ 2 ≤
        ∑ l, (L'' (sketchPoly (Zr Z) (br b) l) - (vr v) l) ^ 2 + γ := by
    intro L'' hL''
    have hsat := ((toPE_satisfies hn hL'' []
      ((List.finRange k).map fun l ↦ rawQuad (penA Z b 1 l) (penC 1 v l))).approxSatisfies).weaken
      (show (0 : ℝ) ≤ η by exact_mod_cast hη)
    have h := hS.opt (toPE hL'') hsat
    rw [objective_decProblem, objective_decProblem] at h
    exact h
  -- the repair moves each `Ẽ[pₗ]` by at most `δ`
  have hmove : ∀ l, |repair E θ (sketchPoly (Zr Z) (br b) l) - E (sketchPoly (Zr Z) (br b) l)| ≤ δ := by
    intro l
    have hdeg := totalDegree_rawQuad_le (n := n) (penA Z b 1 l) (penC 1 v l)
    set q := RawPoly.toPoly n (rawQuad (penA Z b 1 l) (penC 1 v l))
    have hq1 : coeffNorm1 q ≤ Q := (coeffNorm1_rawQuad_le _ _).trans (hQp l)
    have hEq : |E q| ≤ Q * B := by
      have := PseudoExpectation.abs_apply_le E hη' hS.approx (B := n) hball (hdeg.trans hD')
      rw [abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)] at this
      exact this.trans (mul_le_mul_of_nonneg_right hq1 hB0)
    have hrep := abs_repair_sub_le E hη' hcube (show (0 : ℝ) ≤ θ by exact_mod_cast hθ0)
      (show (θ : ℝ) ≤ 1 by exact_mod_cast hθ1) (hdeg.trans hD2)
    have e1 : repair E θ q - E q =
        repair E θ (sketchPoly (Zr Z) (br b) l) - E (sketchPoly (Zr Z) (br b) l) := by
      have hr : repair E θ 1 = 1 := (hV.of_agree fun p hp ↦
        (repair_eq_ofTab hS.moments θ hp).symm).1
      have a1 := apply_pen_one hr Z b v l
      have a2 := apply_pen_one (L := E.toLinearMap) E.map_one Z b v l
      simp only [PseudoExpectation.coe_toLinearMap] at a2
      simp only [q]; rw [a1, a2]; ring
    rw [← e1]
    refine hrep.trans ?_
    have hdq : (q.totalDegree : ℝ) ≤ 2 := by exact_mod_cast hdeg
    have hn1 : 0 ≤ coeffNorm1 q := coeffNorm1_nonneg q
    have hθr : (0 : ℝ) ≤ θ := by exact_mod_cast hθ0
    calc η' * (q.totalDegree * coeffNorm1 q) + θ * (coeffNorm1 q + |E q|)
        ≤ η' * (2 * Q) + θ * (Q + Q * B) := by gcongr
      _ = δ := by simp only [δ, η']; ring
  have hδ0 : 0 ≤ δ := by
    have : (0 : ℝ) ≤ θ := by exact_mod_cast hθ0
    simp only [δ]; positivity
  have hdb := decoder_bound (Zr Z) (br b) (vr v) E (θ := (θ : ℝ)) (by exact_mod_cast hγ) hδ0
    hopt hmove hL'
  have hpm : pmom (repair E θ) = pmom (ofTab (repTab θ (outTab n D out))) := by
    funext i j
    exact repair_eq_ofTab hS.moments θ ((totalDegree_X_mul_X i j).trans hD2)
  rwa [hpm] at hdb

end MaxCut
