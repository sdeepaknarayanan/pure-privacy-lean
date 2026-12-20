module

public import MaxCut.Decoded
public import MaxCut.PE
public import MaxCut.CutValue

/-!
# Lemma 9.10: the penalized score

For a relaxation degree `D`, weights `b`, a sketch `Z` and a penalty `Lp > 0`,

`F_G(v) = sup { q_G(X(L)) - Lp ‖sketch(S X(L) S) - v‖² : L valid in degree D }`.

The penalty is squared, unlike the paper's `L ‖·‖`: the score is then the value of a program
with objective `Ẽ[q₀] + ∑ⱼ Ẽ[qⱼ]²`, the form sos-lean's solver optimizes. It is still concave, and
Lipschitz on bounded sets.

The supremum ranges over a nonempty set (every cut gives a valid functional by evaluation) and is
bounded above by `m`, since `0 ≤ q_G(X) ≤ m` on the elliptope. We record:

* `score_le_opt` / `opt_le_scoreStar`: `F_G(v) ≤ F*_G` and `OPT(G) ≤ F*_G` for
  `F*_G = sup q_G(X(L))`;
* `score_lipschitz`: `|F_G(v) - F_G(v')| ≤ Lp ‖v - v'‖ (2A + 3(‖v‖ + ‖v'‖))` when every feasible
  sketch has norm at most `A`;
* `score_concave`: `F_G` is concave;
* `score_sensitivity`: `|F_G(v) - F_{G'}(v)| ≤ 1` for edge-adjacent `G, G'`;
* `exists_witness`: if `F*_G - F_G(v) ≤ U`, then for every `δ > 0` some valid `L` has
  `q_G(X(L)) ≥ F*_G - U - δ` and `‖sketch(S X(L) S) - v‖² ≤ (U + δ)/Lp`.

The paper takes maxima over the compact set `𝒫_t`; suprema with `δ`-witnesses avoid compactness,
and the decoded-value bound (Lemma 9.12) only needs these witnesses.
-/

@[expose] public section

open MvPolynomial Matrix

namespace MaxCut

variable {n k : ℕ}

/-! ### Cuts as valid functionals -/

/-- Evaluation at a point. -/
noncomputable def evalFnl (y : Fin n → ℝ) : Fnl n :=
  (MvPolynomial.aeval y).toLinearMap

theorem valid_evalFnl {y : Fin n → ℝ} (hy : ∀ i, y i ^ 2 = 1) (d : ℕ) : Valid (evalFnl y) d := by
  refine ⟨by simp [evalFnl], fun g _ ↦ ?_, fun i r _ ↦ ?_⟩
  · simp only [evalFnl, AlgHom.toLinearMap_apply, map_mul]
    exact mul_self_nonneg _
  · simp [evalFnl, hy i]

/-! ### The objective on the elliptope -/

theorem abs_entry_le_one {Y : Matrix (Fin n) (Fin n) ℝ} (hY : InElliptope Y) (i j : Fin n) :
    |Y i j| ≤ 1 := by
  obtain ⟨V, hV⟩ := hY.1.exists_eq_mul_transpose
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ V i k) (fun k ↦ V j k)
  have e1 : Y i j = ∑ k, V i k * V j k := by rw [hV, Matrix.mul_apply]; simp
  have e2 : ∀ l, ∑ k, V l k ^ 2 = 1 := fun l ↦ by
    rw [← diag_mul_transpose, ← hV, hY.2]
  rw [e2, e2, mul_one, ← e1] at h
  rwa [← sq_le_one_iff_abs_le_one]

theorem frob_adjM_le {Y : Matrix (Fin n) (Fin n) ℝ} (G : SimpleGraph (Fin n)) (hY : InElliptope Y) :
    |frob (adjM G) Y| ≤ 2 * numEdges G := by
  calc |frob (adjM G) Y| ≤ ∑ i, ∑ j, adjM G i j := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]
        have : 0 ≤ adjM G i j := by classical simp only [adjM]; split_ifs <;> norm_num
        rw [abs_of_nonneg this]
        exact (mul_le_mul_of_nonneg_left (abs_entry_le_one hY i j) this).trans
          (le_of_eq (mul_one _))
    _ = 2 * numEdges G := by
        simp only [sum_row_adjM, sum_degree]

theorem objective_bounds {Y : Matrix (Fin n) (Fin n) ℝ} (G : SimpleGraph (Fin n))
    (hY : InElliptope Y) : 0 ≤ objective G Y ∧ objective G Y ≤ numEdges G := by
  have := frob_adjM_le G hY
  rw [abs_le] at this
  constructor <;> (simp only [objective]; linarith)

/-! ### The score -/

variable (G : SimpleGraph (Fin n)) (b : Fin n → ℝ) (Z : Fin k → Matrix (Fin n) (Fin n) ℝ)
  (Lp : ℝ) (D : ℕ)

/-- The value of one candidate `L` at the sketch `v`. -/
noncomputable def scoreTerm (L : Fnl n) (v : EuclideanSpace ℝ (Fin k)) : ℝ :=
  objective G (pmom L) - Lp * ‖sketch Z (weightS b * pmom L * weightS b) - v‖ ^ 2

/-- The penalized score `F_G(v)`. -/
noncomputable def score (v : EuclideanSpace ℝ (Fin k)) : ℝ :=
  sSup ((fun L ↦ scoreTerm G b Z Lp L v) '' {L | Valid L D})

/-- The relaxation value `F*_G = sup q_G(X(L))`. -/
noncomputable def scoreStar : ℝ := sSup ((fun L ↦ objective G (pmom L)) '' {L | Valid L D})

variable {G b Z Lp D}

theorem valid_nonempty : ({L | Valid L D} : Set (Fnl n)).Nonempty :=
  ⟨evalFnl fun _ ↦ 1, valid_evalFnl (fun _ ↦ by norm_num) D⟩

theorem scoreTerm_le (hD : 2 ≤ D) (hLp : 0 ≤ Lp) {L : Fnl n} (hL : Valid L D)
    (v : EuclideanSpace ℝ (Fin k)) : scoreTerm G b Z Lp L v ≤ numEdges G := by
  have := (objective_bounds G (pmom_inElliptope hL hD)).2
  have := mul_nonneg hLp (sq_nonneg ‖sketch Z (weightS b * pmom L * weightS b) - v‖)
  simp only [scoreTerm]; linarith

theorem bddAbove_score (hD : 2 ≤ D) (hLp : 0 ≤ Lp) (v : EuclideanSpace ℝ (Fin k)) :
    BddAbove ((fun L ↦ scoreTerm G b Z Lp L v) '' {L | Valid L D}) :=
  ⟨numEdges G, by rintro _ ⟨L, hL, rfl⟩; exact scoreTerm_le hD hLp hL v⟩

theorem bddAbove_star (hD : 2 ≤ D) :
    BddAbove ((fun L ↦ objective G (pmom L)) '' {L : Fnl n | Valid L D}) :=
  ⟨numEdges G, by rintro _ ⟨L, hL, rfl⟩; exact (objective_bounds G (pmom_inElliptope hL hD)).2⟩

theorem scoreTerm_le_score (hD : 2 ≤ D) (hLp : 0 ≤ Lp) {L : Fnl n} (hL : Valid L D)
    (v : EuclideanSpace ℝ (Fin k)) : scoreTerm G b Z Lp L v ≤ score G b Z Lp D v :=
  le_csSup (bddAbove_score hD hLp v) ⟨L, hL, rfl⟩

theorem score_le_star (hD : 2 ≤ D) (hLp : 0 ≤ Lp) (v : EuclideanSpace ℝ (Fin k)) :
    score G b Z Lp D v ≤ scoreStar G D := by
  refine csSup_le (valid_nonempty.image _) ?_
  rintro _ ⟨L, hL, rfl⟩
  refine le_trans ?_ (le_csSup (bddAbove_star hD) ⟨L, hL, rfl⟩)
  have := mul_nonneg hLp (sq_nonneg ‖sketch Z (weightS b * pmom L * weightS b) - v‖)
  simp only [scoreTerm]; linarith

/-- Every cut is feasible: `OPT(G) ≤ F*_G`. -/
theorem opt_le_star (hD : 2 ≤ D) : (opt G : ℝ) ≤ scoreStar G D := by
  classical
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n → Bool))
    Finset.univ_nonempty (cutSize G)
  set y : Fin n → ℝ := fun i ↦ if x i then 1 else -1
  have hy : ∀ i, y i ^ 2 = 1 := fun i ↦ by simp only [y]; split_ifs <;> norm_num
  refine le_trans (le_of_eq ?_) (le_csSup (bddAbove_star hD) ⟨evalFnl y, valid_evalFnl hy D, rfl⟩)
  rw [opt, hx, cutSize_eq]
  simp only [objective, frob, pmom, evalFnl, AlgHom.toLinearMap_apply, map_mul, aeval_X, y, side]

/-! ### Lipschitz bound and concavity -/

theorem score_le_add (hD : 2 ≤ D) (hLp : 0 ≤ Lp) {A : ℝ}
    (hA : ∀ L, Valid L D → ‖sketch Z (weightS b * pmom L * weightS b)‖ ≤ A)
    (v v' : EuclideanSpace ℝ (Fin k)) :
    score G b Z Lp D v ≤
      score G b Z Lp D v' + Lp * ‖v - v'‖ * (2 * A + 3 * (‖v‖ + ‖v'‖)) := by
  refine csSup_le (valid_nonempty.image _) ?_
  rintro _ ⟨L, hL, rfl⟩
  have h := scoreTerm_le_score (G := G) (b := b) (Z := Z) hD hLp hL v'
  set a := sketch Z (weightS b * pmom L * weightS b)
  have htri : ‖a - v'‖ ≤ ‖a - v‖ + ‖v - v'‖ := by
    rw [show a - v' = (a - v) + (v - v') by abel]
    exact norm_add_le _ _
  have hd : ‖a - v‖ ≤ A + ‖v‖ := (norm_sub_le _ _).trans (by linarith [hA L hL])
  have he : ‖v - v'‖ ≤ ‖v‖ + ‖v'‖ := norm_sub_le _ _
  have hsq : ‖a - v'‖ ^ 2 ≤ ‖a - v‖ ^ 2 + ‖v - v'‖ * (2 * A + 3 * (‖v‖ + ‖v'‖)) := by
    have h0 := norm_nonneg (a - v')
    have h1 := norm_nonneg (v - v')
    have : ‖a - v'‖ ^ 2 ≤ (‖a - v‖ + ‖v - v'‖) ^ 2 := pow_le_pow_left₀ h0 htri 2
    nlinarith [norm_nonneg (a - v), norm_nonneg v, norm_nonneg v']
  simp only [scoreTerm] at h ⊢
  nlinarith [mul_le_mul_of_nonneg_left hsq hLp]

/-- `F_G` is Lipschitz on bounded sets. -/
theorem score_lipschitz (hD : 2 ≤ D) (hLp : 0 ≤ Lp) {A : ℝ}
    (hA : ∀ L, Valid L D → ‖sketch Z (weightS b * pmom L * weightS b)‖ ≤ A)
    (v v' : EuclideanSpace ℝ (Fin k)) :
    |score G b Z Lp D v - score G b Z Lp D v'| ≤
      Lp * ‖v - v'‖ * (2 * A + 3 * (‖v‖ + ‖v'‖)) := by
  rw [abs_le]
  have h1 := score_le_add (G := G) (b := b) (Z := Z) hD hLp hA v v'
  have h2 := score_le_add (G := G) (b := b) (Z := Z) hD hLp hA v' v
  rw [norm_sub_rev v' v, add_comm ‖v'‖ ‖v‖] at h2
  constructor <;> linarith

theorem Valid.convex {L L' : Fnl n} {d : ℕ} (hL : Valid L d) (hL' : Valid L' d) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Valid (t • L + (1 - t) • L') d := by
  refine ⟨?_, fun g hg ↦ ?_, fun i r hr ↦ ?_⟩
  · simp [hL.1, hL'.1]
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ht0 (hL.2.1 g hg)) (mul_nonneg (by linarith) (hL'.2.1 g hg))
  · simp [hL.2.2 i r hr, hL'.2.2 i r hr]

theorem pmom_convex (L L' : Fnl n) (t : ℝ) :
    pmom (t • L + (1 - t) • L') = t • pmom L + (1 - t) • pmom L' := by
  ext i j; simp [pmom]

theorem objective_convex (X X' : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    objective G (t • X + (1 - t) • X') = t * objective G X + (1 - t) * objective G X' := by
  simp only [objective, frob_add_right]
  rw [frob_comm, frob_smul_left, frob_comm, frob_comm _ ((1 - t) • X'), frob_smul_left,
    frob_comm X']
  ring

/-- `F_G` is concave. -/
theorem score_concave (hD : 2 ≤ D) (hLp : 0 ≤ Lp) (v v' : EuclideanSpace ℝ (Fin k)) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * score G b Z Lp D v + (1 - t) * score G b Z Lp D v' ≤
      score G b Z Lp D (t • v + (1 - t) • v') := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨_, ⟨L, hL, rfl⟩, hLlt⟩ := exists_lt_of_lt_csSup (valid_nonempty.image
    (fun L ↦ scoreTerm G b Z Lp L v)) (sub_lt_self (score G b Z Lp D v) hδ)
  obtain ⟨_, ⟨L', hL', rfl⟩, hL'lt⟩ := exists_lt_of_lt_csSup (valid_nonempty.image
    (fun L ↦ scoreTerm G b Z Lp L v')) (sub_lt_self (score G b Z Lp D v') hδ)
  have hM := hL.convex hL' ht0 ht1
  have hterm := scoreTerm_le_score (G := G) (b := b) (Z := Z) hD hLp hM (t • v + (1 - t) • v')
  have hsk : sketch Z (weightS b * pmom (t • L + (1 - t) • L') * weightS b) -
      (t • v + (1 - t) • v') =
      t • (sketch Z (weightS b * pmom L * weightS b) - v) +
        (1 - t) • (sketch Z (weightS b * pmom L' * weightS b) - v') := by
    rw [pmom_convex, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, sketch_add, sketch_smul, sketch_smul]
    simp only [smul_sub]; abel
  have hnorm : ‖sketch Z (weightS b * pmom (t • L + (1 - t) • L') * weightS b) -
      (t • v + (1 - t) • v')‖ ≤
      t * ‖sketch Z (weightS b * pmom L * weightS b) - v‖ +
        (1 - t) * ‖sketch Z (weightS b * pmom L' * weightS b) - v'‖ := by
    rw [hsk]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht0, Real.norm_of_nonneg (by linarith)]
  simp only [scoreTerm] at hterm hLlt hL'lt
  rw [pmom_convex, objective_convex] at hterm
  rw [pmom_convex] at hnorm
  have h1t : 0 ≤ 1 - t := by linarith
  have e1 := mul_le_mul_of_nonneg_left hLlt.le ht0
  have e2 := mul_le_mul_of_nonneg_left hL'lt.le h1t
  have hconv := (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    (show (t * ‖sketch Z (weightS b * pmom L * weightS b) - v‖ +
        (1 - t) * ‖sketch Z (weightS b * pmom L' * weightS b) - v'‖) ^ 2 ≤
      t * ‖sketch Z (weightS b * pmom L * weightS b) - v‖ ^ 2 +
        (1 - t) * ‖sketch Z (weightS b * pmom L' * weightS b) - v'‖ ^ 2 by
      nlinarith [sq_nonneg (‖sketch Z (weightS b * pmom L * weightS b) - v‖ -
        ‖sketch Z (weightS b * pmom L' * weightS b) - v'‖), mul_nonneg ht0 h1t])
  have e3 := mul_le_mul_of_nonneg_left hconv hLp
  linear_combination e1 + e2 + e3 + hterm

/-! ### Witnesses -/

theorem exists_witness (hD : 2 ≤ D) (hLp : 0 < Lp) {v : EuclideanSpace ℝ (Fin k)} {U δ : ℝ}
    (hU : scoreStar G D - score G b Z Lp D v ≤ U) (hδ : 0 < δ) :
    ∃ L, Valid L D ∧ scoreStar G D - U - δ ≤ objective G (pmom L) ∧
      ‖sketch Z (weightS b * pmom L * weightS b) - v‖ ^ 2 ≤ (U + δ) / Lp := by
  obtain ⟨_, ⟨L, hL, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (valid_nonempty.image
    (fun L ↦ scoreTerm G b Z Lp L v)) (sub_lt_self (score G b Z Lp D v) hδ)
  have hstar : objective G (pmom L) ≤ scoreStar G D :=
    le_csSup (bddAbove_star hD) ⟨L, hL, rfl⟩
  have hnn := sq_nonneg ‖sketch Z (weightS b * pmom L * weightS b) - v‖
  simp only [scoreTerm] at hlt
  refine ⟨L, hL, by nlinarith [mul_nonneg hLp.le hnn], ?_⟩
  rw [le_div_iff₀ hLp]
  nlinarith

/-! ### Edge sensitivity -/

open Classical in
theorem objective_eq_sum_edges (G : SimpleGraph (Fin n)) {Y : Matrix (Fin n) (Fin n) ℝ}
    (hf : ∀ i j, (fun i j ↦ (1 - Y i j) / 2) i j = (fun i j ↦ (1 - Y i j) / 2) j i) :
    objective G Y = ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j ↦ (1 - Y i j) / 2, hf⟩ e := by
  have key := sum_adjM_eq G (fun i j ↦ (1 - Y i j) / 2) hf
  have hsplit : ∑ i, ∑ j, adjM G i j * ((1 - Y i j) / 2) =
      (∑ i, ∑ j, adjM G i j * 1 - frob (adjM G) Y) / 2 := by
    simp only [frob]
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [sum_adjM_one] at hsplit
  simp only [objective]
  linarith

theorem edgeAdjacent_cases {G G' : SimpleGraph (Fin n)} (h : EdgeAdjacent G G') :
    ∃ e, (e ∈ G.edgeSet ∧ e ∉ G'.edgeSet ∧ G.edgeSet = insert e G'.edgeSet) ∨
      (e ∈ G'.edgeSet ∧ e ∉ G.edgeSet ∧ G'.edgeSet = insert e G.edgeSet) := by
  obtain ⟨e, he⟩ := h
  have hmem : ∀ x, x ∈ symmDiff G.edgeSet G'.edgeSet ↔ x = e := fun x ↦ by
    rw [he, Set.mem_singleton_iff]
  have he' := (hmem e).2 rfl
  rw [Set.mem_symmDiff] at he'
  refine ⟨e, he'.imp (fun h ↦ ⟨h.1, h.2, ?_⟩) (fun h ↦ ⟨h.1, h.2, ?_⟩)⟩
  · ext x
    by_cases hx : x = e
    · subst hx; simp [h.1]
    · have := (hmem x).not.2 hx
      rw [Set.mem_symmDiff] at this
      simp only [Set.mem_insert_iff, hx, false_or]
      tauto
  · ext x
    by_cases hx : x = e
    · subst hx; simp [h.1]
    · have := (hmem x).not.2 hx
      rw [Set.mem_symmDiff] at this
      simp only [Set.mem_insert_iff, hx, false_or]
      tauto

theorem abs_objective_sub_le {G G' : SimpleGraph (Fin n)} (h : EdgeAdjacent G G')
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : InElliptope Y) :
    |objective G Y - objective G' Y| ≤ 1 := by
  classical
  have hf : ∀ i j, (fun i j ↦ (1 - Y i j) / 2) i j = (fun i j ↦ (1 - Y i j) / 2) j i :=
    fun i j ↦ by dsimp only; rw [hY.1.1.apply i j]
  set g : Sym2 (Fin n) → ℝ := Sym2.lift ⟨fun i j ↦ (1 - Y i j) / 2, hf⟩
  have hg : ∀ e, 0 ≤ g e ∧ g e ≤ 1 := by
    intro e
    induction e using Sym2.ind with
    | h u v =>
      simp only [g, Sym2.lift_mk]
      have := abs_le.1 (abs_entry_le_one hY u v)
      constructor <;> linarith
  rw [objective_eq_sum_edges G hf, objective_eq_sum_edges G' hf]
  obtain ⟨e, he⟩ := edgeAdjacent_cases h
  rcases he with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · have hfin : G.edgeFinset = insert e G'.edgeFinset := by
      ext x; simp [SimpleGraph.mem_edgeFinset, h3]
    rw [hfin, Finset.sum_insert (by simpa [SimpleGraph.mem_edgeFinset] using h2)]
    rw [abs_le]; constructor <;> linarith [hg e]
  · have hfin : G'.edgeFinset = insert e G.edgeFinset := by
      ext x; simp [SimpleGraph.mem_edgeFinset, h3]
    rw [hfin, Finset.sum_insert (by simpa [SimpleGraph.mem_edgeFinset] using h2)]
    rw [abs_le]; constructor <;> linarith [hg e]

/-- **Edge sensitivity one**: `|F_G(v) - F_{G'}(v)| ≤ 1` for edge-adjacent `G` and `G'`. -/
theorem score_sensitivity (hD : 2 ≤ D) (hLp : 0 ≤ Lp) {G G' : SimpleGraph (Fin n)}
    (h : EdgeAdjacent G G') (v : EuclideanSpace ℝ (Fin k)) :
    score G b Z Lp D v ≤ score G' b Z Lp D v + 1 := by
  refine csSup_le (valid_nonempty.image _) ?_
  rintro _ ⟨L, hL, rfl⟩
  have h1 := scoreTerm_le_score (G := G') (b := b) (Z := Z) hD hLp hL v
  have h2 := abs_le.1 (abs_objective_sub_le h (pmom_inElliptope hL hD))
  simp only [scoreTerm] at h1 ⊢
  linarith [h2.2]

end MaxCut
