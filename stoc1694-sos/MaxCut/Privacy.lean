module

public import MaxCut.DataBounds

@[expose] public section

/-!
# Privacy of the algorithm

`WalkOK P n` and `PrivOK P n aR aS` collect the conditions on the parameters (none of them involves
the graph). Under them:

* `walk_apply_le`: the executed walk is pure `(2λ + 2 logError λ)`-edge-private for every weight
  vector and sign map the earlier stages can produce (`walk_stage`, with the data bounds);
* `selLaw_apply_le`: the executed selection is pure `(2 log β_S + 2 a_S)`-edge-private;
* `algCore_apply_le`: the algorithm is pure `ε_tot`-edge-private, with
  `ε_tot = (4 log β_R + 2 n a_R) + (2λ + 2 logError λ) + (2 log β_S + 2 a_S)`.
-/

set_option autoImplicit false

open SoS SoS.Solver PurePrivacy1694 PurePrivacy1694.SBMPartial PurePrivacy1694.SBMPartial.Grid
  SBM1694FiniteWalk PurePrivacy1694.SBM

open scoped ENNReal

namespace MaxCut

open Classical

/-- The coefficient bound of the score problems. -/
noncomputable def Par.Q (P : Par) (n : ℕ) : ℝ := (n : ℝ) ^ 2 + P.lp * ((n : ℝ) ^ 3 + P.R)

/-- The Lipschitz bound of the score on the box. -/
noncomputable def Par.Lv (P : Par) (n : ℕ) : ℝ :=
  (P.lp : ℝ) ^ 2 * (2 * (n : ℝ) ^ 3 + 6 * (P.k * P.R))

/-- The width of the certified table. -/
noncomputable def Par.ω (P : Par) (n : ℕ) : ℝ :=
  P.γ₁ + enclδ n P.D P.η₁ P.γ₁ P.θ₁ (P.Q n) *
    (1 + P.k * (enclδ n P.D P.η₁ P.γ₁ P.θ₁ (P.Q n) + 2 * P.Q n * enclB n P.D P.η₁ P.γ₁))

/-- The conditions on the parameters of the walk. -/
structure WalkOK (P : Par) (n : ℕ) : Prop where
  hn : 0 < n
  hs : 0 < P.s
  hw : 0 < P.w
  hD : Even P.D
  hD2 : 2 ≤ P.D
  hM : 0 < P.M
  hN : 0 < P.N
  hη : 0 < P.η₁
  hγ : 0 < P.γ₁
  hθ0 : 0 ≤ P.θ₁
  hθ1 : P.θ₁ ≤ 1
  hθ : ((P.η₁ : ℝ) + P.γ₁) * P.D *
    ((Duality.Boolean.levels (P.D / 2) : Finset (Finset (Fin n))).card) ≤ P.θ₁
  hR : 0 < P.R
  hlam : 0 < P.lam
  hlp : 0 ≤ P.lp
  hsize : 40 * (P.lam : ℝ) * P.Lv n * P.R * P.k ≤ P.M
  hW : (n : ℝ) ^ 2 + (P.lp : ℝ) ^ 2 * ((n : ℝ) ^ 3 + P.k * P.R) ^ 2 ≤ P.Wq
  hwidth : 2 ^ P.k / (4 * P.k) * (3 * (P.lam * (2 * P.ω n)) + 2 * expErr P.N) ≤
    (rowWidth P.k P.M P.lam P.Wq : ℝ)

/-- The conditions on all the parameters for privacy. -/
structure PrivOK (P : Par) (n : ℕ) (aR aS : ℝ) : Prop extends WalkOK P n where
  hβR : 1 ≤ P.βR
  haR0 : 0 ≤ aR
  haR1 : aR ≤ 1
  hqR : (n : ℝ) * (2 ^ P.qR : ℝ)⁻¹ ≤ aR * ((P.βR⁻¹ ^ n / n : ℚ) : ℝ) / 16
  hβS : 1 ≤ P.βS
  haS0 : 0 ≤ aS
  haS1 : aS ≤ 1
  hqS : ((P.J + 1 : ℕ) : ℝ) * (2 ^ P.qS : ℝ)⁻¹ ≤
    aS * ((P.βS⁻¹ ^ (n ^ 2) / (P.J + 1 : ℕ) : ℚ) : ℝ) / 16

/-- The privacy loss. -/
noncomputable def Par.εtot (P : Par) (n : ℕ) (aR aS : ℝ) : ℝ :=
  (4 * Real.log P.βR + 2 * (n * aR)) + (2 * (P.lam : ℝ) * 1 + 2 * (logError P.lam : ℝ)) +
    (2 * Real.log P.βS + 2 * aS)

variable {n : ℕ}

theorem Par.Lv_nonneg {P : Par} (h : WalkOK P n) : 0 ≤ P.Lv n := by
  have := h.hR
  have : (0 : ℝ) < P.R := by exact_mod_cast h.hR
  unfold Par.Lv; positivity

/-- **The walk is private**, for all data the earlier stages can produce. -/
theorem walk_apply_le (hPoincare : Cited.WeightedPoincare) {solve : Input → Output}
    (hsolve : SolverCorrect solve) {P : Par} (h : WalkOK P n) (z : Fin n → Fin n)
    (ξ : Fin P.k → Fin n → Fin n → Bool) {G G' : SimpleGraph (Fin n)} (hG : EdgeAdjacent G G')
    (v : Vertex P.k P.M) :
    walkLaw solve P G (signZ P.s ξ) (weightsOf (3 * n ^ 2 * P.w) z) v ≤
      ENNReal.ofReal (Real.exp (2 * (P.lam : ℝ) * 1 + 2 * (logError P.lam : ℝ))) *
        walkLaw solve P G' (signZ P.s ξ) (weightsOf (3 * n ^ 2 * P.w) z) v := by
  have hw3 : 0 < 3 * n ^ 2 * P.w := by have := h.hn; have := h.hw; positivity
  have hk : 0 < P.k := by have := h.hs; unfold Par.k; positivity
  have hRr : (0 : ℝ) < P.R := by exact_mod_cast h.hR
  have hlpR : (0 : ℝ) ≤ P.lp := by exact_mod_cast h.hlp
  have hst := walk_stage hPoincare hsolve (signZ P.s ξ) (weightsOf (3 * n ^ 2 * P.w) z) P.lp
    h.hD h.hD2 h.hn hk h.hM (N := P.N) h.hN h.hη h.hγ h.hθ0 h.hθ1 h.hθ h.hR h.hlam
    (A := (n : ℝ) ^ 3) (by positivity)
    (fun L hL ↦ norm_sketch_le h.hs ξ hw3 z hL h.hD2)
    (Real.toNNReal (P.Lv n)) (by rw [Real.coe_toNNReal _ (Par.Lv_nonneg h)]; rfl)
    (by rw [Real.coe_toNNReal _ (Par.Lv_nonneg h)]; exact h.hsize) h.hW
    (Q := P.Q n)
    (fun G ↦ (cut_coeff_le G).trans (by
      have : (0 : ℝ) ≤ P.lp * ((n : ℝ) ^ 3 + P.R) := by positivity
      unfold Par.Q; linarith))
    (fun v l ↦ (pen_coeff_le h.hs ξ hw3 z h.hlp (pointQ P.R v) l).trans (by
      have h1 := abs_pointQ_le h.hM h.hR v l
      unfold Par.Q
      have : (P.lp : ℝ) * ((n : ℝ) ^ 3 + |((pointQ P.R v l : ℚ) : ℝ)|) ≤ P.lp * ((n : ℝ) ^ 3 + P.R) :=
        mul_le_mul_of_nonneg_left (by linarith) hlpR
      nlinarith [sq_nonneg (n : ℝ)]))
    h.hwidth (startV P.k P.M)
  have hpriv := SBM.Gated.atom_le_of_private hst.1 hG v
  unfold SBM.Gated.atom at hpriv
  show (finiteGridLaw P.lam P.Wq _ _) v ≤ _ * (finiteGridLaw P.lam P.Wq _ _) v
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ v),
    ← ENNReal.ofReal_toReal (PMF.apply_ne_top (finiteGridLaw P.lam P.Wq
      (walkTab solve G' (signZ P.s ξ) (weightsOf (3 * n ^ 2 * P.w) z) P.lp P.D P.η₁ P.γ₁ P.θ₁ P.R
        P.lam P.N) (startV P.k P.M)) v),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal hpriv

theorem cutSize_le_sq (G : SimpleGraph (Fin n)) (x : Fin n → Bool) : cutSize G x ≤ n ^ 2 := by
  have h1 := (cutSize_le_opt G x).trans (opt_le_numEdges G)
  have h2 := numEdges_le G
  have : (cutSize G x : ℝ) ≤ n ^ 2 := (by exact_mod_cast h1 : (cutSize G x : ℝ) ≤ numEdges G).trans h2
  exact_mod_cast this

/-- **The selection is private.** -/
theorem selLaw_apply_le {P : Par} {aR aS : ℝ} (h : PrivOK P n aR aS)
    (cuts : Fin (P.J + 1) → Fin n → Bool) {G G' : SimpleGraph (Fin n)} (hG : EdgeAdjacent G G')
    (y : List Bool) :
    selLaw P G cuts y ≤ ENNReal.ofReal (Real.exp (2 * Real.log P.βS + 2 * aS)) * selLaw P G' cuts y := by
  have hβ0 : (0 : ℚ) < P.βS := by linarith [h.hβS]
  have henv : ∀ H : SimpleGraph (Fin n), Envelope (selectLaw (4 * Real.log P.βS) cuts H)
      ((blockLaw P.qS).map (catDraw (Nat.succ_pos P.J) P.qS (selProb P.βS cuts H))) aS := by
    intro H
    refine catDraw_envelope (Nat.succ_pos P.J) P.qS _ (selectLaw_eq_selProb hβ0 cuts H)
      (selProb_nonneg hβ0 cuts H) (sum_selProb hβ0 cuts H) (p₀ := ((P.βS⁻¹ ^ (n ^ 2) /
        (P.J + 1 : ℕ) : ℚ) : ℝ)) (by
        have : (0 : ℚ) ≤ P.βS⁻¹ ^ (n ^ 2) / (P.J + 1 : ℕ) := by positivity
        exact_mod_cast this) (fun j ↦ ?_) h.haS0 h.haS1 h.hqS
    exact_mod_cast floor_le_selProb h.hβS cuts H (fun j ↦ cutSize_le_sq H (cuts j)) j
  have hlog : 0 ≤ 4 * Real.log P.βS := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ P.βS by exact_mod_cast h.hβS)
    positivity
  have hsel : ∀ ⦃x y : SimpleGraph (Fin n)⦄, EdgeAdjacent x y → ∀ r,
      selectLaw (4 * Real.log P.βS) cuts x r ≤
        ENNReal.ofReal (Real.exp (4 * Real.log P.βS / 2)) * selectLaw (4 * Real.log P.βS) cuts y r :=
    Cslib.Privacy.DifferentiallyPrivate.iff_apply_le.1 (selection_private hlog cuts)
  have hc := Envelope.private_of hsel henv
  have e : 4 * Real.log P.βS / 2 + 2 * aS = 2 * Real.log P.βS + 2 * aS := by ring
  unfold selLaw
  exact map_apply_le (fun r ↦ by rw [← e]; exact hc hG r) _ y

/-- **The algorithm is private.** -/
theorem algCore_apply_le (hPoincare : Cited.WeightedPoincare) {solve : Input → Output}
    (hsolve : SolverCorrect solve) {P : Par} {aR aS : ℝ} (h : PrivOK P n aR aS)
    {G G' : SimpleGraph (Fin n)} (hG : EdgeAdjacent G G') (y : List Bool) :
    (coins (coinsOf P n)).map (algCore solve P h.hn G) y ≤
      ENNReal.ofReal (Real.exp (P.εtot n aR aS)) *
        (coins (coinsOf P n)).map (algCore solve P h.hn G') y := by
  rw [algCore_law, algCore_law]
  have hrel := fun z ↦ relConc_private h.hn P.qR h.hβR h.haR0 h.haR1 h.hqR hG z
  unfold Par.εtot
  rw [ofReal_exp_add, ofReal_exp_add,
    mul_assoc (ENNReal.ofReal (Real.exp (4 * Real.log P.βR + 2 * (n * aR))))]
  refine bind_apply_le hrel (fun z y ↦ ?_) y
  rw [← one_mul (ENNReal.ofReal (Real.exp _) * ENNReal.ofReal (Real.exp _))]
  refine bind_apply_le (fun ξ ↦ (one_mul _).symm.le) (fun ξ y ↦ ?_) y
  refine bind_apply_le (fun v ↦ walk_apply_le hPoincare hsolve h.toWalkOK z ξ hG v)
    (fun v y ↦ ?_) y
  rw [← one_mul (ENNReal.ofReal (Real.exp _))]
  refine bind_apply_le (fun cuts ↦ (one_mul _).symm.le) (fun cuts y ↦ ?_) y
  exact selLaw_apply_le h cuts hG y

end MaxCut
