module

public import MaxCut.Tab
public import MaxCut.Decoder
public import MaxCut.RoundingBound

/-!
# Certified score values from one solver call

At a rational sketch point `v`, with rational weights `b`, a rational sketch map `Z` and a rational
penalty root `lp` (penalty `Lp = lp²`), the score problem `scoreProblem` asks the solver to minimize

`Ẽ[-c_G] + ∑ₗ Ẽ[lp (pₗ - vₗ)]²`,

where `c_G` is the cut polynomial and `pₗ = ∑ᵢⱼ Zₗᵢⱼ bᵢ bⱼ xᵢ xⱼ`. For a valid functional this
objective is `-scoreTerm` (`objFn_eq_neg_scoreTerm`). From a correct output `out`:

* `score_le_hiQ`: `F(v) ≤ hiQ = -objQ out + γ`, by optimality against every valid functional;
* `loQ_le_score`: `loQ = scoreTerm` of the repaired table `≤ F(v)`, the repaired table being valid;
* `hiQ_sub_loQ_le`: the two are within `γ + δ (1 + k (δ + 2 Q B))` (`δ` the repair error).

Both endpoints are rationals computed from `out`.
-/

@[expose] public section

open MvPolynomial SoS SoS.Solver

namespace MaxCut

variable {n k : ℕ}

/-! ### Quadratic raw polynomials, evaluated from moments and from tables -/

/-- `∑ᵢⱼ aᵢⱼ out[xᵢxⱼ] + c out[1]`. -/
def evalQuadOut (n : ℕ) (out : RawPoly) (a : Fin n → Fin n → ℚ) (c : ℚ) : ℚ :=
  ∑ i, ∑ j, a i j * coeffQ n out (expPair i j) + c * coeffQ n out (fun _ ↦ 0)

/-- `∑ᵢⱼ aᵢⱼ T(xᵢxⱼ) + c T(1)`. -/
def tabQuad (T : Tab n) (a : Fin n → Fin n → ℚ) (c : ℚ) : ℚ :=
  ∑ i, ∑ j, a i j * T (symmDiff {i} {j}) + c * T ∅

theorem X_mul_X_eq_monomial (i j : Fin n) :
    (X i * X j : Poly n) = monomial (Finsupp.single i 1 + Finsupp.single j 1) 1 := by
  rw [X, X, monomial_mul_monomial, one_mul]

theorem coe_single_add_single (i j : Fin n) :
    ((Finsupp.single i 1 + Finsupp.single j 1 : Fin n →₀ ℕ) : Fin n → ℕ) = expPair i j := by
  funext t
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, expPair]
  congr 1 <;> split_ifs <;> simp_all [eq_comm]

theorem degree_single_add_single (i j : Fin n) :
    (Finsupp.single i 1 + Finsupp.single j 1 : Fin n →₀ ℕ).degree = 2 := by
  rw [map_add, Finsupp.degree_single, Finsupp.degree_single]

theorem pe_C_mul {ℓ : ℕ} (E : PseudoExpectation (Fin n) ℓ) (a : ℝ) (p : Poly n) :
    E (C a * p) = a * E p := by
  have := apply_C_mul E.toLinearMap a p
  simpa using this

theorem apply_rawQuad_of_hasMoments {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {E : PseudoExpectation (Fin n) ℓ}
    {out : RawPoly} (hE : HasMoments E (out.toPoly n)) (a : Fin n → Fin n → ℚ) (c : ℚ) :
    E (RawPoly.toPoly n (rawQuad a c)) = evalQuadOut n out a c := by
  rw [toPoly_rawQuad, map_add, map_sum, evalQuadOut]
  push_cast
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pe_C_mul, X_mul_X_eq_monomial,
      hE.1 _ (by rw [degree_single_add_single]; exact hℓ), coeff_toPoly, coe_single_add_single]
  · rw [show (C (c : ℝ) : Poly n) = C (c : ℝ) * monomial 0 1 by rw [← C_apply, C_1, mul_one],
      pe_C_mul, hE.1 _ (by simp), coeff_toPoly]
    rfl

theorem ofTab_rawQuad (T : Tab n) (a : Fin n → Fin n → ℚ) (c : ℚ) :
    ofTab T (RawPoly.toPoly n (rawQuad a c)) = tabQuad T a c := by
  rw [toPoly_rawQuad, map_add, map_sum, tabQuad]
  push_cast
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [apply_C_mul, X_mul_X_eq_monomial, ofTab_monomial, one_mul, oddSet_add_single,
      oddSet_single]
  · rw [← mul_one (C (c : ℝ)), apply_C_mul, ofTab_one]

theorem coeffNorm1_rawQuad_le (a : Fin n → Fin n → ℚ) (c : ℚ) :
    coeffNorm1 (RawPoly.toPoly n (rawQuad a c)) ≤ ∑ i, ∑ j, |(a i j : ℝ)| + |(c : ℝ)| := by
  rw [toPoly_rawQuad]
  refine (coeffNorm1_add_le _ _).trans (add_le_add ?_ (by rw [coeffNorm1_C]))
  refine (coeffNorm1_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (coeffNorm1_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [coeffNorm1_C_mul, coeffNorm1_X_mul, coeffNorm1_X, mul_one]

theorem totalDegree_rawQuad_le (a : Fin n → Fin n → ℚ) (c : ℚ) :
    (RawPoly.toPoly n (rawQuad a c)).totalDegree ≤ 2 := by
  rw [toPoly_rawQuad]
  refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦ ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact totalDegree_X_mul_X i j

/-! ### The score problem -/

open Classical in
/-- The adjacency matrix in `ℚ`. -/
noncomputable def adjQ (G : SimpleGraph (Fin n)) (i j : Fin n) : ℚ := if G.Adj i j then 1 else 0

theorem adjQ_cast (G : SimpleGraph (Fin n)) (i j : Fin n) : (adjQ G i j : ℝ) = adjM G i j := by
  classical
  unfold adjQ adjM
  split_ifs <;> simp

/-- Coefficients of `-c_G = ∑ᵢⱼ Aᵢⱼ xᵢxⱼ / 4 - m/2`. -/
noncomputable def cutA (G : SimpleGraph (Fin n)) : Fin n → Fin n → ℚ := fun i j ↦ adjQ G i j / 4

noncomputable def cutC (G : SimpleGraph (Fin n)) : ℚ := -((numEdges G : ℚ) / 2)

/-- Coefficients of `lp (pₗ - vₗ)`. -/
def penA (Z : Fin k → Fin n → Fin n → ℚ) (b : Fin n → ℚ) (lp : ℚ) (l : Fin k) :
    Fin n → Fin n → ℚ := fun i j ↦ lp * Z l i j * b i * b j

def penC (lp : ℚ) (v : Fin k → ℚ) (l : Fin k) : ℚ := -(lp * v l)

/-- The score problem at `v`, in degree `D`. -/
noncomputable def scoreProblem (G : SimpleGraph (Fin n)) (Z : Fin k → Fin n → Fin n → ℚ)
    (b : Fin n → ℚ) (lp : ℚ) (v : Fin k → ℚ) (D : ℕ) : Problem :=
  cubeProblem n D (rawQuad (cutA G) (cutC G))
    ((List.finRange k).map fun l ↦ rawQuad (penA Z b lp l) (penC lp v l))

/-- Real versions of the data. -/
def Zr (Z : Fin k → Fin n → Fin n → ℚ) : Fin k → Matrix (Fin n) (Fin n) ℝ :=
  fun l i j ↦ (Z l i j : ℝ)

def br (b : Fin n → ℚ) : Fin n → ℝ := fun i ↦ (b i : ℝ)

def vr (v : Fin k → ℚ) : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun l ↦ (v l : ℝ)

theorem toPoly_cut (G : SimpleGraph (Fin n)) :
    RawPoly.toPoly n (rawQuad (cutA G) (cutC G)) = -cutPoly G := by
  rw [toPoly_rawQuad, cutPoly]
  simp only [cutA, cutC, Rat.cast_div, adjQ_cast, Rat.cast_ofNat, Rat.cast_neg, Rat.cast_natCast,
    map_neg]
  ring

theorem toPoly_pen (Z : Fin k → Fin n → Fin n → ℚ) (b : Fin n → ℚ) (lp : ℚ) (v : Fin k → ℚ)
    (l : Fin k) :
    RawPoly.toPoly n (rawQuad (penA Z b lp l) (penC lp v l)) =
      C (lp : ℝ) * (sketchPoly (Zr Z) (br b) l - C (v l : ℝ)) := by
  rw [toPoly_rawQuad, sketchPoly, mul_sub, Finset.mul_sum]
  simp only [Finset.mul_sum, penA, penC, Zr, br]
  push_cast
  rw [sub_eq_add_neg]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [C_mul]; ring
  · rw [← C_mul, ← C_neg]

/-- The objective of the score problem at a functional. -/
noncomputable def objFn (G : SimpleGraph (Fin n)) (Z : Fin k → Fin n → Fin n → ℚ)
    (b : Fin n → ℚ) (lp : ℚ) (v : Fin k → ℚ) (L : Fnl n) : ℝ :=
  L (RawPoly.toPoly n (rawQuad (cutA G) (cutC G))) +
    ∑ l, L (RawPoly.toPoly n (rawQuad (penA Z b lp l) (penC lp v l))) ^ 2

theorem objective_scoreProblem (G : SimpleGraph (Fin n)) (Z : Fin k → Fin n → Fin n → ℚ)
    (b : Fin n → ℚ) (lp : ℚ) (v : Fin k → ℚ) (D : ℕ) (E : PseudoExpectation (Fin n) D) :
    (scoreProblem G Z b lp v D).objective E = objFn G Z b lp v E.toLinearMap := by
  simp only [Problem.objective, objFn, Problem.squaredTerms, Problem.linearPart,
    Problem.linearTerm, scoreProblem, cubeProblem, List.map_map]
  rw [Fin.sum_univ_def]
  rfl

theorem objFn_eq_neg_scoreTerm (G : SimpleGraph (Fin n)) (Z : Fin k → Fin n → Fin n → ℚ)
    (b : Fin n → ℚ) (lp : ℚ) (v : Fin k → ℚ) {L : Fnl n} (h1 : L 1 = 1) :
    objFn G Z b lp v L = -scoreTerm G (br b) (Zr Z) ((lp : ℝ) ^ 2) L (vr v) := by
  rw [objFn, scoreTerm, toPoly_cut, map_neg, apply_cutPoly G h1, norm_sketch_sub_sq]
  have hpen : ∀ l, L (RawPoly.toPoly n (rawQuad (penA Z b lp l) (penC lp v l))) ^ 2 =
      (lp : ℝ) ^ 2 * (L (sketchPoly (Zr Z) (br b) l) - (vr v) l) ^ 2 := fun l ↦ by
    rw [toPoly_pen, apply_C_mul, map_sub, ← mul_one (C (v l : ℝ)), apply_C_mul, h1]
    simp only [vr, PiLp.toLp_apply, mul_one]
    ring
  simp only [hpen, ← Finset.mul_sum]
  ring

/-! ### The enclosure -/

section Enclosure

variable (G : SimpleGraph (Fin n)) (Z : Fin k → Fin n → Fin n → ℚ) (b : Fin n → ℚ) (lp : ℚ)
  (v : Fin k → ℚ) (D : ℕ)

/-- The solver's objective value, read from its output. -/
noncomputable def objQ (out : RawPoly) : ℚ :=
  evalQuadOut n out (cutA G) (cutC G) + ∑ l, evalQuadOut n out (penA Z b lp l) (penC lp v l) ^ 2

/-- The upper endpoint `-objQ + γ`. -/
noncomputable def hiQ (out : RawPoly) (γ : ℚ) : ℚ := -objQ G Z b lp v out + γ

/-- The lower endpoint: the score term of the repaired table. -/
noncomputable def loQ (out : RawPoly) (θ : ℚ) : ℚ :=
  -(tabQuad (repTab θ (outTab n D out)) (cutA G) (cutC G) +
    ∑ l, tabQuad (repTab θ (outTab n D out)) (penA Z b lp l) (penC lp v l) ^ 2)

theorem scoreProblem_valid (hD : Even D) (hD2 : 2 ≤ D) (hn : 0 < n) :
    (scoreProblem G Z b lp v D).Valid := by
  refine cubeProblem_valid hD hD2 hn fun q hq ↦ ?_
  rcases List.mem_cons.1 hq with rfl | hq
  · exact (totalDegree_rawQuad_le _ _).trans hD2
  · obtain ⟨l, -, rfl⟩ := List.mem_map.1 hq
    exact (totalDegree_rawQuad_le _ _).trans hD2

theorem objFn_of_hasMoments (hD2 : 2 ≤ D) {E : PseudoExpectation (Fin n) D} {out : RawPoly}
    (hE : HasMoments E (out.toPoly n)) :
    objFn G Z b lp v E.toLinearMap = objQ G Z b lp v out := by
  simp only [objFn, objQ, PseudoExpectation.coe_toLinearMap,
    apply_rawQuad_of_hasMoments hD2 hE]
  push_cast
  rfl

theorem objFn_ofTab (T : Tab n) :
    objFn G Z b lp v (ofTab T) =
      tabQuad T (cutA G) (cutC G) + ∑ l, tabQuad T (penA Z b lp l) (penC lp v l) ^ 2 := by
  simp only [objFn, ofTab_rawQuad]
  push_cast
  rfl

/-- The data of a correct solver output. -/
structure SolverOut (η γ : ℚ) (out : RawPoly) (E : PseudoExpectation (Fin n) D) : Prop where
  moments : HasMoments E (out.toPoly n)
  approx : E.ApproxSatisfies (scoreProblem G Z b lp v D).system ((η : ℝ) + γ)
  opt : ∀ E' : PseudoExpectation (Fin n) D,
    E'.ApproxSatisfies (scoreProblem G Z b lp v D).system η →
      (scoreProblem G Z b lp v D).objective E ≤ (scoreProblem G Z b lp v D).objective E' + γ

theorem exists_solverOut {η γ : ℚ} {out : RawPoly}
    (h : Correct (scoreProblem G Z b lp v D) η γ (some out)) :
    ∃ E, SolverOut G Z b lp v D η γ out E := by
  obtain ⟨E, h1, h2, h3⟩ := h
  exact ⟨E, h1, h2, h3⟩

variable {G Z b lp v D}

/-- **Upper endpoint.** -/
theorem score_le_hiQ (hD2 : 2 ≤ D) (hn : 0 < n) {η γ : ℚ} (hη : 0 ≤ η) {out : RawPoly}
    {E : PseudoExpectation (Fin n) D} (hS : SolverOut G Z b lp v D η γ out E) :
    score G (br b) (Zr Z) ((lp : ℝ) ^ 2) D (vr v) ≤ hiQ G Z b lp v out γ := by
  refine csSup_le (valid_nonempty.image _) ?_
  rintro _ ⟨L, hL, rfl⟩
  have hsat := ((toPE_satisfies hn hL (rawQuad (cutA G) (cutC G))
    ((List.finRange k).map fun l ↦ rawQuad (penA Z b lp l) (penC lp v l))).approxSatisfies).weaken
    (show (0 : ℝ) ≤ η by exact_mod_cast hη)
  have h := hS.opt (toPE hL) hsat
  rw [objective_scoreProblem, objective_scoreProblem, objFn_of_hasMoments G Z b lp v D hD2 hS.moments] at h
  have e : (toPE hL).toLinearMap = L := rfl
  rw [e, objFn_eq_neg_scoreTerm G Z b lp v hL.1] at h
  simp only [hiQ]
  push_cast
  linarith

/-- The repaired table is valid. -/
theorem valid_repTab {η γ θ : ℚ} (hη : 0 ≤ η) (hγ : 0 ≤ γ) {out : RawPoly}
    {E : PseudoExpectation (Fin n) D} (hS : SolverOut G Z b lp v D η γ out E)
    (hθ : ((η : ℝ) + γ) * D *
      ((Duality.Boolean.levels (D / 2) : Finset (Finset (Fin n))).card) ≤ θ) (hθ1 : θ ≤ 1) :
    Valid (ofTab (repTab θ (outTab n D out))) D := by
  have hv := valid_repair E (η' := (η : ℝ) + γ) (θ := θ) (by positivity)
    (approxSatisfies_cube hS.approx) hθ (by exact_mod_cast hθ1)
  exact hv.of_agree fun p hp ↦ repair_eq_ofTab hS.moments θ hp

/-- **Lower endpoint.** -/
theorem loQ_le_score (hD2 : 2 ≤ D) {θ : ℚ} {out : RawPoly}
    (hV : Valid (ofTab (repTab θ (outTab n D out))) D) :
    (loQ G Z b lp v D out θ : ℝ) ≤ score G (br b) (Zr Z) ((lp : ℝ) ^ 2) D (vr v) := by
  have h := scoreTerm_le_score (G := G) (b := br b) (Z := Zr Z) hD2 (sq_nonneg (lp : ℝ)) hV (vr v)
  have e := objFn_eq_neg_scoreTerm G Z b lp v hV.1
  rw [objFn_ofTab] at e
  simp only [loQ]
  push_cast at e ⊢
  linarith

theorem abs_sq_sub_sq_le {r e δ A : ℝ} (h : |r - e| ≤ δ) (hA : |e| ≤ A) :
    |r ^ 2 - e ^ 2| ≤ δ * (δ + 2 * A) := by
  have e1 : r ^ 2 - e ^ 2 = (r - e) * ((r - e) + 2 * e) := by ring
  rw [e1, abs_mul]
  have h0 : 0 ≤ |r - e| := abs_nonneg _
  have h2 : |(r - e) + 2 * e| ≤ δ + 2 * A := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two]; linarith
  exact mul_le_mul h h2 (abs_nonneg _) (h0.trans h)

/-- **Width of the enclosure.** With `B = (1 + n + (η+γ) ‖ball‖)^{D/2}` the a priori bound on the
solver's values and `Q` a bound on the coefficient sums of the objective terms, the repair error is
at most `δ = 2 (η+γ) Q + θ (Q + Q B)`, and `hiQ - loQ ≤ γ + δ (1 + k (δ + 2 Q B))`. -/
theorem hiQ_sub_loQ_le (hD : Even D) (hD2 : 2 ≤ D) {η γ θ : ℚ} (hη : 0 ≤ η) (hγ : 0 ≤ γ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {out : RawPoly} {E : PseudoExpectation (Fin n) D}
    (hS : SolverOut G Z b lp v D η γ out E) {Q : ℝ}
    (hQc : ∑ i, ∑ j, |((cutA G i j : ℚ) : ℝ)| + |((cutC G : ℚ) : ℝ)| ≤ Q)
    (hQp : ∀ l, ∑ i, ∑ j, |((penA Z b lp l i j : ℚ) : ℝ)| + |((penC lp v l : ℚ) : ℝ)| ≤ Q) :
    let B : ℝ := (1 + n + ((η : ℝ) + γ) *
      coeffNorm ((C (n : ℝ) - ∑ i : Fin n, X i ^ 2 : Poly n))) ^ (D / 2)
    let δ : ℝ := 2 * ((η : ℝ) + γ) * Q + θ * (Q + Q * B)
    (hiQ G Z b lp v out γ : ℝ) - loQ G Z b lp v D out θ ≤ γ + δ * (1 + k * (δ + 2 * Q * B)) := by
  intro B δ
  set η' : ℝ := (η : ℝ) + γ
  have hη' : 0 ≤ η' := by positivity
  have hball : (C (n : ℝ) - ∑ i : Fin n, X i ^ 2 : Poly n) ∈
      (scoreProblem G Z b lp v D).system.ineq := by
    show _ ∈ (scoreProblem G Z b lp v D).ineqList
    simp only [scoreProblem]; rw [ineqList_cubeProblem]; exact List.mem_singleton_self _
  have hD' : 2 ≤ 2 * (D / 2) := by obtain ⟨t, ht⟩ := hD; omega
  have hQ0 : 0 ≤ Q := le_trans (by positivity) hQc
  have hB0 : 0 ≤ B := by
    have := coeffNorm_nonneg ((C (n : ℝ) - ∑ i : Fin n, X i ^ 2 : Poly n))
    positivity
  -- each term
  have hterm : ∀ (a : Fin n → Fin n → ℚ) (c : ℚ),
      ∑ i, ∑ j, |((a i j : ℚ) : ℝ)| + |((c : ℚ) : ℝ)| ≤ Q →
      |E (RawPoly.toPoly n (rawQuad a c))| ≤ Q * B ∧
      |ofTab (repTab θ (outTab n D out)) (RawPoly.toPoly n (rawQuad a c)) -
        E (RawPoly.toPoly n (rawQuad a c))| ≤ δ := by
    intro a c hac
    set q := RawPoly.toPoly n (rawQuad a c)
    have hq1 : coeffNorm1 q ≤ Q := (coeffNorm1_rawQuad_le a c).trans hac
    have hqd : q.totalDegree ≤ 2 := totalDegree_rawQuad_le a c
    have hEq : |E q| ≤ Q * B := by
      have := PseudoExpectation.abs_apply_le E (by positivity : (0 : ℝ) ≤ η') hS.approx
        (B := n) hball (hqd.trans hD')
      rw [abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)] at this
      exact this.trans (mul_le_mul_of_nonneg_right hq1 hB0)
    refine ⟨hEq, ?_⟩
    have hrep := abs_repair_sub_le E hη' (approxSatisfies_cube hS.approx)
      (show (0 : ℝ) ≤ θ by exact_mod_cast hθ0) (show (θ : ℝ) ≤ 1 by exact_mod_cast hθ1)
      (hqd.trans hD2)
    rw [repair_eq_ofTab hS.moments θ (hqd.trans hD2)] at hrep
    refine hrep.trans ?_
    have hdq : (q.totalDegree : ℝ) ≤ 2 := by exact_mod_cast hqd
    have hn1 : 0 ≤ coeffNorm1 q := coeffNorm1_nonneg q
    have hθr : (0 : ℝ) ≤ θ := by exact_mod_cast hθ0
    calc η' * (q.totalDegree * coeffNorm1 q) + θ * (coeffNorm1 q + |E q|)
        ≤ η' * (2 * Q) + θ * (Q + Q * B) := by
          gcongr
      _ = δ := by simp only [δ, η']; ring
  obtain ⟨hc1, hc2⟩ := hterm _ _ hQc
  have hp := fun l ↦ hterm _ _ (hQp l)
  -- assemble
  have hobjE := objFn_of_hasMoments G Z b lp v D hD2 hS.moments
  simp only [objFn, PseudoExpectation.coe_toLinearMap] at hobjE
  have hsq : ∀ l, |ofTab (repTab θ (outTab n D out))
        (RawPoly.toPoly n (rawQuad (penA Z b lp l) (penC lp v l))) ^ 2 -
      E (RawPoly.toPoly n (rawQuad (penA Z b lp l) (penC lp v l))) ^ 2| ≤ δ * (δ + 2 * (Q * B)) :=
    fun l ↦ abs_sq_sub_sq_le (hp l).2 (hp l).1
  have hsum := Finset.abs_sum_le_sum_abs (fun l ↦ ofTab (repTab θ (outTab n D out))
        (RawPoly.toPoly n (rawQuad (penA Z b lp l) (penC lp v l))) ^ 2 -
      E (RawPoly.toPoly n (rawQuad (penA Z b lp l) (penC lp v l))) ^ 2) Finset.univ
  have hsum2 : ∑ l, |ofTab (repTab θ (outTab n D out))
        (RawPoly.toPoly n (rawQuad (penA Z b lp l) (penC lp v l))) ^ 2 -
      E (RawPoly.toPoly n (rawQuad (penA Z b lp l) (penC lp v l))) ^ 2| ≤
      k * (δ * (δ + 2 * (Q * B))) := by
    refine (Finset.sum_le_sum fun l _ ↦ hsq l).trans ?_
    simp
  simp only [hiQ, loQ]
  push_cast
  rw [← hobjE]
  simp only [← ofTab_rawQuad]
  rw [Finset.sum_sub_distrib] at hsum
  have h1 := abs_le.1 hc2
  have h2 := abs_le.1 (hsum.trans hsum2)
  linarith [h1.2, h2.2]

end Enclosure

end MaxCut
