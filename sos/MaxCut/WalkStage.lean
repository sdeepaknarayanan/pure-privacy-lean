module

public import MaxCut.WalkTable
public import MaxCut.Chain

@[expose] public section

/-!
# The executed sketch sampler

At each grid point the algorithm calls the solver once on the score problem (`encl`), and builds
the transition table `walkTab` from the two certified endpoints (`walkLower`). With `SolverCorrect`
(the conclusion of sos-lean's `exists_solver_quadratic`), the endpoints enclose the score
(`encl_spec`), and the ported grid sampler applies to the score (`walk_stage`): the executed walk
is pure `(2λ + 2 logError λ)`-edge-private and has the score tail
`P[sup_box F - F(v) > 2(k log 2 + t + 1)/λ] ≤ e^{-t}`.
-/

set_option autoImplicit false

open MvPolynomial SoS SoS.Solver PurePrivacy1694 PurePrivacy1694.SBMPartial
  PurePrivacy1694.SBMPartial.Grid SBM1694FiniteWalk

namespace MaxCut

variable {n k M : ℕ}

/-- The conclusion of sos-lean's solver theorem, for a given function. -/
def SolverCorrect (solve : Input → Output) : Prop :=
  ∀ P : Problem, P.Valid → ∀ η γ : ℚ, 0 < η → 0 < γ → Correct P η γ (solve (P, η, γ))

/-- The grid point `-R + vₗ (2R/M)`, in `ℚ`. -/
def pointQ (R : ℚ) (v : Vertex k M) : Fin k → ℚ := fun l ↦ -R + ((v l : ℕ) : ℚ) * (2 * R / M)

theorem vr_pointQ (R : ℚ) (v : Vertex k M) : vr (pointQ R v) = point (R : ℝ) v := by
  ext l
  simp [vr, pointQ, point]

/-- The certified score endpoints at a rational point, from one solver call. -/
noncomputable def encl (solve : Input → Output) (G : SimpleGraph (Fin n))
    (Z : Fin k → Fin n → Fin n → ℚ) (b : Fin n → ℚ) (lp : ℚ) (D : ℕ) (η γ θ : ℚ)
    (u : Fin k → ℚ) : ℚ × ℚ :=
  match solve (scoreProblem G Z b lp u D, η, γ) with
  | some out => (loQ G Z b lp u D out θ, hiQ G Z b lp u out γ)
  | none => (0, 0)

/-- The certified transition table of the walk. -/
noncomputable def walkTab (solve : Input → Output) (G : SimpleGraph (Fin n))
    (Z : Fin k → Fin n → Fin n → ℚ) (b : Fin n → ℚ) (lp : ℚ) (D : ℕ) (η γ θ R lam : ℚ) (N : ℕ) :
    Vertex k M → Fin (2 * k) → ℚ :=
  walkLower lam N (fun v ↦ (encl solve G Z b lp D η γ θ (pointQ R v)).1)
    (fun v ↦ (encl solve G Z b lp D η γ θ (pointQ R v)).2)

/-- The solver's a priori bound and the repair error. -/
noncomputable def enclB (n D : ℕ) (η γ : ℚ) : ℝ :=
  (1 + n + ((η : ℝ) + γ) * coeffNorm ((C (n : ℝ) - ∑ i : Fin n, X i ^ 2 : Poly n))) ^ (D / 2)

noncomputable def enclδ (n D : ℕ) (η γ θ : ℚ) (Q : ℝ) : ℝ :=
  2 * ((η : ℝ) + γ) * Q + θ * (Q + Q * enclB n D η γ)

/-- **The enclosure.** -/
theorem encl_spec {solve : Input → Output} (hsolve : SolverCorrect solve)
    (G : SimpleGraph (Fin n)) (Z : Fin k → Fin n → Fin n → ℚ) (b : Fin n → ℚ) (lp : ℚ) {D : ℕ}
    (hD : Even D) (hD2 : 2 ≤ D) (hn : 0 < n) {η γ θ : ℚ} (hη : 0 < η) (hγ : 0 < γ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hθ : ((η : ℝ) + γ) * D *
      ((Duality.Boolean.levels (D / 2) : Finset (Finset (Fin n))).card) ≤ θ)
    (u : Fin k → ℚ) {Q : ℝ}
    (hQc : ∑ i, ∑ j, |((cutA G i j : ℚ) : ℝ)| + |((cutC G : ℚ) : ℝ)| ≤ Q)
    (hQp : ∀ l, ∑ i, ∑ j, |((penA Z b lp l i j : ℚ) : ℝ)| + |((penC lp u l : ℚ) : ℝ)| ≤ Q) :
    ((encl solve G Z b lp D η γ θ u).1 : ℝ) ≤ score G (br b) (Zr Z) ((lp : ℝ) ^ 2) D (vr u) ∧
      score G (br b) (Zr Z) ((lp : ℝ) ^ 2) D (vr u) ≤ (encl solve G Z b lp D η γ θ u).2 ∧
      ((encl solve G Z b lp D η γ θ u).2 : ℝ) - (encl solve G Z b lp D η γ θ u).1 ≤
        γ + enclδ n D η γ θ Q * (1 + k * (enclδ n D η γ θ Q + 2 * Q * enclB n D η γ)) := by
  have hC := hsolve _ (scoreProblem_valid G Z b lp u D hD hD2 hn) η γ hη hγ
  unfold encl
  cases hout : solve (scoreProblem G Z b lp u D, η, γ) with
  | none =>
    rw [hout] at hC
    exfalso
    have hv : Valid (evalFnl (fun _ : Fin n ↦ (1 : ℝ))) D := valid_evalFnl (fun _ ↦ by norm_num) D
    exact hC (toPE hv) (((toPE_satisfies hn hv _ _).approxSatisfies).weaken
      (by exact_mod_cast hη.le))
  | some out =>
    rw [hout] at hC
    obtain ⟨E, hS⟩ := exists_solverOut G Z b lp u D hC
    refine ⟨?_, score_le_hiQ hD2 hn hη.le hS, ?_⟩
    · exact loQ_le_score hD2 (valid_repTab hη.le hγ.le hS hθ hθ1)
    · exact hiQ_sub_loQ_le hD hD2 hη.le hγ.le hθ0 hθ1 hS hQc hQp

/-! ### Properties of the score on the box -/

theorem convex_scoringBox (k : ℕ) (R : ℝ) : Convex ℝ (scoringBox k R) := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
    _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * R + b * R := by gcongr; exacts [hx i, hy i]
    _ = R := by rw [← add_mul, hab, one_mul]

theorem norm_le_of_mem_box {R : ℝ} (hR : 0 ≤ R) (hk : 1 ≤ k) {x : EuclideanSpace ℝ (Fin k)}
    (hx : x ∈ scoringBox k R) : ‖x‖ ≤ k * R := by
  rw [EuclideanSpace.norm_eq]
  have hkR : 0 ≤ (k : ℝ) * R := by positivity
  rw [Real.sqrt_le_left hkR]
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin k, R ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [Real.norm_eq_abs, sq_abs]
        have := hx i
        nlinarith [abs_nonneg (x i), sq_abs (x i)]
    _ = k * R ^ 2 := by simp
    _ ≤ (k * R) ^ 2 := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith [sq_nonneg R]

theorem edgeAdjacent_symm {G G' : SimpleGraph (Fin n)} (h : EdgeAdjacent G G') : EdgeAdjacent G' G := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, by rw [symmDiff_comm]; exact he⟩

theorem numEdges_le (G : SimpleGraph (Fin n)) : (numEdges G : ℝ) ≤ n ^ 2 := by
  classical
  have h1 : numEdges G ≤ n.choose 2 := by
    have := G.card_edgeFinset_le_card_choose_two
    simpa [numEdges] using this
  have h2 : n.choose 2 ≤ n ^ 2 := (Nat.choose_le_pow n 2).trans (by
    simp [Nat.factorial])
  exact_mod_cast h1.trans h2

theorem norm_point_sub_le {R : ℝ} (hR : 0 ≤ R) (hM : 0 < M) {v w : Vertex k M} (h : Adjacent v w) :
    ‖point R w - point R v‖ ≤ 2 * R / M := by
  obtain ⟨i, hi, hrest⟩ := h
  have hd : ∀ j, (point R w - point R v) j = (((w j : ℕ) : ℝ) - (v j : ℕ)) * (2 * R / M) := by
    intro j; simp only [point, PiLp.sub_apply, PiLp.toLp_apply]; ring
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity),
    Finset.sum_eq_single i]
  · rw [Real.norm_eq_abs, sq_abs, hd]
    have : (((w i : ℕ) : ℝ) - (v i : ℕ)) ^ 2 = 1 := by
      rcases hi with h | h
      · rw [← h]; push_cast; ring
      · rw [← h]; push_cast; ring
    rw [mul_pow, this, one_mul]
  · intro j _ hj
    rw [hd, hrest j hj]; simp
  · simp

/-- **The executed sketch sampler.** -/
theorem walk_stage (hPoincare : Cited.WeightedPoincare) {solve : Input → Output}
    (hsolve : SolverCorrect solve) (Z : Fin k → Fin n → Fin n → ℚ) (b : Fin n → ℚ) (lp : ℚ)
    {D : ℕ} (hD : Even D) (hD2 : 2 ≤ D) (hn : 0 < n) (hk : 0 < k) (hM : 0 < M)
    {η γ θ R lam Wq : ℚ} {N : ℕ} (hN : 0 < N) (hη : 0 < η) (hγ : 0 < γ) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1)
    (hθ : ((η : ℝ) + γ) * D *
      ((Duality.Boolean.levels (D / 2) : Finset (Finset (Fin n))).card) ≤ θ)
    (hR : 0 < R) (hlam : 0 < lam) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ L, Valid L D → ‖sketch (Zr Z) (weightS (br b) * pmom L * weightS (br b))‖ ≤ A)
    (Lc : NNReal) (hLc : (lp : ℝ) ^ 2 * (2 * A + 6 * (k * R)) ≤ Lc)
    (hsize : 40 * (lam : ℝ) * (Lc : ℝ) * R * k ≤ M)
    (hW : (n : ℝ) ^ 2 + (lp : ℝ) ^ 2 * (A + k * R) ^ 2 ≤ Wq) {Q : ℝ}
    (hQc : ∀ G : SimpleGraph (Fin n), ∑ i, ∑ j, |((cutA G i j : ℚ) : ℝ)| + |((cutC G : ℚ) : ℝ)| ≤ Q)
    (hQp : ∀ (v : Vertex k M) l,
      ∑ i, ∑ j, |((penA Z b lp l i j : ℚ) : ℝ)| + |((penC lp (pointQ R v) l : ℚ) : ℝ)| ≤ Q)
    (hwidth : 2 ^ k / (4 * k) * (3 * (lam * (2 * (γ + enclδ n D η γ θ Q *
      (1 + k * (enclδ n D η γ θ Q + 2 * Q * enclB n D η γ))))) + 2 * expErr N) ≤
        (rowWidth k M lam Wq : ℝ))
    (start : Vertex k M) :
    SBM.Gated.PureDP (EdgeAdjacent (n := n))
      (fun G ↦ finiteGridLaw lam Wq (walkTab solve G Z b lp D η γ θ R lam N) start)
      (2 * (lam : ℝ) * 1 + 2 * (logError lam : ℝ)) ∧
    ∀ (G : SimpleGraph (Fin n)) (t : ℝ),
      KSMain.eventProb (finiteGridLaw lam Wq (walkTab solve G Z b lp D η γ θ R lam N) start)
        {v | 2 * ((k : ℝ) * Real.log 2 + t + 1) / (lam : ℝ) <
          sSup (score G (br b) (Zr Z) ((lp : ℝ) ^ 2) D '' scoringBox k R) -
            score G (br b) (Zr Z) ((lp : ℝ) ^ 2) D (point R v)} ≤ Real.exp (-t) := by
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hlamR : (0 : ℝ) < lam := by exact_mod_cast hlam
  have hk1 : 1 ≤ k := hk
  set Lp : ℝ := (lp : ℝ) ^ 2
  have hLp : 0 ≤ Lp := sq_nonneg _
  set F : SimpleGraph (Fin n) → MeshSpace k → ℝ := fun G ↦ score G (br b) (Zr Z) Lp D
  -- Lipschitz on the box
  have hLip : ∀ G, LipschitzOnWith Lc (F G) (scoringBox k R) := by
    intro G
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.dist_eq, dist_eq_norm]
    have h := score_lipschitz (G := G) (b := br b) (Z := Zr Z) (Lp := Lp) hD2 hLp hA x y
    have hx' := norm_le_of_mem_box hRr.le hk1 hx
    have hy' := norm_le_of_mem_box hRr.le hk1 hy
    refine h.trans ?_
    calc Lp * ‖x - y‖ * (2 * A + 3 * (‖x‖ + ‖y‖)) ≤ Lp * ‖x - y‖ * (2 * A + 6 * (k * R)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = Lp * (2 * A + 6 * (k * R)) * ‖x - y‖ := by ring
      _ ≤ Lc * ‖x - y‖ := by gcongr
  -- the score bounds and oscillation
  have hupper : ∀ G x, F G x ≤ n ^ 2 := by
    intro G x
    refine (score_le_star hD2 hLp x).trans ?_
    refine csSup_le (valid_nonempty.image _) ?_
    rintro _ ⟨L, hL, rfl⟩
    exact (objective_bounds G (pmom_inElliptope hL hD2)).2.trans (numEdges_le G)
  have hlower : ∀ G, ∀ x ∈ scoringBox k R, -(Lp * (A + k * R) ^ 2) ≤ F G x := by
    intro G x hx
    have hv : Valid (evalFnl (fun _ : Fin n ↦ (1 : ℝ))) D := valid_evalFnl (fun _ ↦ by norm_num) D
    have h := scoreTerm_le_score (G := G) (b := br b) (Z := Zr Z) hD2 hLp hv x
    have h0 := (objective_bounds G (pmom_inElliptope hv hD2)).1
    have hd : ‖sketch (Zr Z) (weightS (br b) * pmom (evalFnl fun _ ↦ 1) * weightS (br b)) - x‖ ≤
        A + k * R := (norm_sub_le _ _).trans (add_le_add (hA _ hv) (norm_le_of_mem_box hRr.le hk1 hx))
    have hd2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
    simp only [scoreTerm] at h
    show _ ≤ score G (br b) (Zr Z) Lp D x
    nlinarith [mul_le_mul_of_nonneg_left hd2 hLp]
  have hosc : ∀ G, ∀ x ∈ scoringBox k R, ∀ y ∈ scoringBox k R, |F G x - F G y| ≤ (Wq : ℝ) := by
    intro G x hx y hy
    rw [abs_le]
    have := hupper G x; have := hupper G y; have := hlower G x hx; have := hlower G y hy
    constructor <;> linarith
  -- sensitivity
  have hsens : ∀ G G', EdgeAdjacent G G' → ∀ x ∈ scoringBox k R, |F G x - F G' x| ≤ 1 := by
    intro G G' h x _
    rw [abs_le]
    have h1 := score_sensitivity (b := br b) (Z := Zr Z) (Lp := Lp) hD2 hLp h x
    have h2 := score_sensitivity (b := br b) (Z := Zr Z) (Lp := Lp) hD2 hLp (edgeAdjacent_symm h) x
    constructor <;> linarith
  -- concavity
  have hconc : ∀ G, ConcaveOn ℝ (scoringBox k R) (F G) := by
    intro G
    refine ⟨convex_scoringBox k R, fun x _ y _ a c ha hc hac ↦ ?_⟩
    have hc' : c = 1 - a := by linarith
    subst hc'
    have := score_concave (G := G) (b := br b) (Z := Zr Z) (Lp := Lp) hD2 hLp x y ha (by linarith)
    simpa [smul_eq_mul] using this
  -- the enclosures at grid points
  have henc := fun (G : SimpleGraph (Fin n)) (v : Vertex k M) ↦
    encl_spec hsolve G Z b lp hD hD2 hn hη hγ hθ0 hθ1 hθ (pointQ R v) (hQc G) (hQp v)
  -- one mesh step changes `λ F` by at most `1`
  have hstep : ∀ G (v w : Vertex k M), Adjacent v w →
      |(lam : ℝ) * (F G (point R w) - F G (point R v))| ≤ 1 := by
    intro G v w hvw
    have hl := (hLip G).dist_le_mul (point R w) (point_mem_scoringBox hM hRr w)
      (point R v) (point_mem_scoringBox hM hRr v)
    rw [Real.dist_eq, dist_eq_norm] at hl
    have hd := norm_point_sub_le hRr.le hM hvw
    have hMR : (0 : ℝ) < M := by exact_mod_cast hM
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    rw [abs_mul, abs_of_pos hlamR]
    have hLc0 : (0 : ℝ) ≤ Lc := Lc.2
    calc (lam : ℝ) * |F G (point R w) - F G (point R v)| ≤ lam * (Lc * (2 * R / M)) := by
          gcongr; exact hl.trans (mul_le_mul_of_nonneg_left hd hLc0)
      _ ≤ 1 := by
          rw [show (lam : ℝ) * (Lc * (2 * R / M)) = 2 * (lam * Lc * R) / M by ring,
            div_le_one hMR]
          have : (lam : ℝ) * Lc * R ≤ lam * Lc * R * k :=
            le_mul_of_one_le_right (by positivity) hkR
          nlinarith
  refine finiteGrid_law hk hM hPoincare hRr lam Wq hlam Lc hsize (EdgeAdjacent (n := n)) 1 F
    hconc hLip hsens hosc (fun G ↦ walkTab solve G Z b lp D η γ θ R lam N) start ?_ ?_
  · intro G v i
    refine walkLower_le hN (fun w ↦ ?_) (fun w ↦ ?_) hlam.le (hstep G) v i
    · have := (henc G w).1; rwa [vr_pointQ] at this
    · have := (henc G w).2.1; rwa [vr_pointQ] at this
  · intro G v i
    refine (directionProbability_sub_walkLower_le hN (fun w ↦ ?_) (fun w ↦ ?_) (fun w ↦ ?_)
      hlam.le (hstep G) v i).trans hwidth
    · have := (henc G w).1; rwa [vr_pointQ] at this
    · have := (henc G w).2.1; rwa [vr_pointQ] at this
    · exact (henc G w).2.2

end MaxCut
