module

public import MaxCut.StageTails

@[expose] public section

/-!
# Utility of the algorithm: the good case

* `dec_stage`: the decoded table is valid in degree `D` and its sketch is within
  `ξ = √γ₂ + √k δ₂` of the best sketch distance (sos-lean's solver, `decode_correct`);
* `decoded_good`: if the sign map has the RIP at rank `4s'` and the walk ended within `loss` of the
  best score, the decoded table has objective at least `OPT` minus the errors of Proposition 9.17.
-/

set_option autoImplicit false

open MvPolynomial SoS SoS.Solver PurePrivacy1694 PurePrivacy1694.SBMPartial
  PurePrivacy1694.SBMPartial.Grid SBM1694FiniteWalk PurePrivacy1694.SBM

open scoped ENNReal

namespace MaxCut

open Classical

variable {n : ℕ}

/-- The decoder's tolerance. -/
noncomputable def Par.ξ (P : Par) (n : ℕ) : ℝ :=
  Real.sqrt P.γ₂ + Real.sqrt P.k * enclδ n P.D P.η₂ P.γ₂ P.θ₂ ((n : ℝ) ^ 3 + P.R)

/-- The conditions on the decoder's parameters. -/
structure DecOK (P : Par) (n : ℕ) : Prop where
  hη : 0 < P.η₂
  hγ : 0 < P.γ₂
  hθ0 : 0 ≤ P.θ₂
  hθ1 : P.θ₂ ≤ 1
  hθ : ((P.η₂ : ℝ) + P.γ₂) * P.D *
    ((Duality.Boolean.levels (P.D / 2) : Finset (Finset (Fin n))).card) ≤ P.θ₂

/-- **The decoder stage.** -/
theorem dec_stage {solve : Input → Output} (hsolve : SolverCorrect solve) {P : Par}
    (hW : WalkOK P n) (hd : DecOK P n) (z : Fin n → Fin n) (ξ : Fin P.k → Fin n → Fin n → Bool)
    (v : Vertex P.k P.M) :
    Valid (ofTab (decTab solve P (signZ P.s ξ) (weightsOf (3 * n ^ 2 * P.w) z) v)) P.D ∧
      ∀ L' : Fnl n, Valid L' P.D →
        ‖sketch (Zr (signZ P.s ξ)) (weightS (br (weightsOf (3 * n ^ 2 * P.w) z)) *
            pmom (ofTab (decTab solve P (signZ P.s ξ) (weightsOf (3 * n ^ 2 * P.w) z) v)) *
            weightS (br (weightsOf (3 * n ^ 2 * P.w) z))) - point P.R v‖ ≤
          ‖sketch (Zr (signZ P.s ξ)) (weightS (br (weightsOf (3 * n ^ 2 * P.w) z)) * pmom L' *
            weightS (br (weightsOf (3 * n ^ 2 * P.w) z))) - point P.R v‖ + P.ξ n := by
  have hw3 : 0 < 3 * n ^ 2 * P.w := by have := hW.hn; have := hW.hw; positivity
  set b := weightsOf (3 * n ^ 2 * P.w) z
  set Z := signZ P.s ξ
  have hC := hsolve _ (decProblem_valid Z b (pointQ P.R v) hW.hD hW.hD2 hW.hn) P.η₂ P.γ₂ hd.hη hd.hγ
  unfold decTab
  cases hout : solve (decProblem Z b (pointQ P.R v) P.D, P.η₂, P.γ₂) with
  | none =>
    rw [hout] at hC
    exfalso
    have hv : Valid (evalFnl (fun _ : Fin n ↦ (1 : ℝ))) P.D := valid_evalFnl (fun _ ↦ by norm_num) _
    exact hC (toPE hv) (((toPE_satisfies hW.hn hv _ _).approxSatisfies).weaken
      (by exact_mod_cast hd.hη.le))
  | some out =>
    rw [hout] at hC
    obtain ⟨E, hS⟩ := exists_decOut hC
    have hR : (0 : ℝ) < P.R := by exact_mod_cast hW.hR
    have h := decode_correct hW.hD hW.hD2 hW.hn hd.hη.le hd.hγ.le hd.hθ0 hd.hθ1 hS hd.hθ
      (Q := (n : ℝ) ^ 3 + P.R) (by positivity) (fun l ↦ by
        have h1 := pen_coeff_le hW.hs ξ hw3 z (lp := 1) zero_le_one (pointQ P.R v) l
        have h2 := abs_pointQ_le hW.hM hW.hR v l
        push_cast at h1
        linarith)
    rw [vr_pointQ] at h
    refine ⟨h.1, fun L' hL' ↦ ?_⟩
    have h2 := h.2 L' hL'
    simp only [Par.ξ, enclδ, enclB]
    push_cast at h2 ⊢
    linarith

/-- The walk's score loss at failure probability `e^{-t}`. -/
noncomputable def Par.loss (P : Par) (t : ℝ) : ℝ := 2 * ((P.k : ℝ) * Real.log 2 + t + 1) / P.lam

/-- **The decoded table in the good case** (Proposition 9.17). -/
theorem decoded_good {solve : Input → Output} (hsolve : SolverCorrect solve) {P : Par}
    (hW : WalkOK P n) (hd : DecOK P n) (hR3 : (n : ℝ) ^ 3 ≤ P.R) (G : SimpleGraph (Fin n))
    (z : Fin n → Fin n) (ξ : Fin P.k → Fin n → Fin n → Bool) {s' : ℕ} (hs' : 1 ≤ s')
    (hRIP : RIP (Zr (signZ P.s ξ)) (4 * s') (1 / 10)) (v : Vertex P.k P.M) {t : ℝ}
    (hv : sSup (score G (br (weightsOf (3 * n ^ 2 * P.w) z)) (Zr (signZ P.s ξ)) ((P.lp : ℝ) ^ 2)
        P.D '' scoringBox P.k P.R) -
      score G (br (weightsOf (3 * n ^ 2 * P.w) z)) (Zr (signZ P.s ξ)) ((P.lp : ℝ) ^ 2) P.D
        (point P.R v) ≤ P.loss t)
    (hlp : 0 < P.lp) {τ r : ℝ} (hτ : 0 ≤ τ) (hr : (thresholdRank τ G : ℝ) ≤ r) {δ : ℝ}
    (hδ : 0 < δ) :
    let b := br (weightsOf (3 * n ^ 2 * P.w) z)
    (opt G : ℝ) - P.loss t - δ -
        Real.sqrt r / 4 * (6 * Real.sqrt ((P.loss t + δ) / (P.lp : ℝ) ^ 2) + 4 * P.ξ n +
          2 * weightSum b / Real.sqrt s') -
        τ * weightSum b / 2 -
        (Real.sqrt (2 * numEdges G) + Real.sqrt (weightSum b)) * Real.sqrt (degreeError G b) / 2
      ≤ objective G (pmom (ofTab (decTab solve P (signZ P.s ξ) (weightsOf (3 * n ^ 2 * P.w) z) v))) := by
  intro b
  have hw3 : 0 < 3 * n ^ 2 * P.w := by have := hW.hn; have := hW.hw; positivity
  obtain ⟨hV, hdec⟩ := dec_stage hsolve hW hd z ξ v
  have hsR : (1 : ℝ) ≤ P.s := by exact_mod_cast hW.hs
  have hall : ∀ L, Valid L P.D → sketch (Zr (signZ P.s ξ)) (weightS b * pmom L * weightS b) ∈
      scoringBox P.k P.R := by
    intro L hL l
    refine (abs_sketch_le hW.hs ξ hw3 z hL hW.hD2 l).trans ?_
    calc (n : ℝ) ^ 3 / P.s ≤ (n : ℝ) ^ 3 := div_le_self (by positivity) hsR
      _ ≤ P.R := hR3
  exact decoded_objective_ge G b (fun i ↦ weightsOf_nonneg' z i) hs' hRIP
    (by have : (0 : ℝ) < P.lp := by exact_mod_cast hlp
        positivity) hW.hD2 hall hv hV hdec hτ hr hδ

/-! ### The error budget -/

theorem le_of_sq_le_sq' {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (abs_le_of_sq_le_sq' h hb).2

theorem sqrt_le_of_le_sq {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y ^ 2) : Real.sqrt x ≤ y := by
  rw [Real.sqrt_le_left hy]; exact h

/-- **The error budget**: all errors of Proposition 9.17 and of one attempt add up to at most
`η m / 2`. -/
theorem error_budget {m W a r τ η loss δw Lp ξ s' ℓ ε N2 : ℝ} (hm : 1 ≤ m) (hη : 0 < η)
    (hr : 0 < r) (hW0 : 0 ≤ W) (hW : W ≤ 3 * m) (ha0 : 0 ≤ a) (ha : a ≤ η ^ 2 * m / 3600)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ η / 16) (hloss0 : 0 ≤ loss) (hloss : loss ≤ η * m / 40)
    (hδ : δw = η * m / 40) (hLp : 180 * r / η ≤ Lp) (hξ : Real.sqrt r * ξ ≤ η * m / 40)
    (hs' : 30 * Real.sqrt r / η ≤ Real.sqrt s') (hℓ : 15 * Real.sqrt r / η ≤ Real.sqrt ℓ)
    (hℓ0 : 0 < ℓ) (hε0 : 0 ≤ ε) (hN2 : 0 ≤ N2) (hq : (2 + ℓ * (4 + N2)) * ε ≤ η / 40) :
    (loss + δw + Real.sqrt r / 4 * (6 * Real.sqrt ((loss + δw) / Lp) + 4 * ξ +
        2 * W / Real.sqrt s') + τ * W / 2 +
        (Real.sqrt (2 * m) + Real.sqrt W) * Real.sqrt a / 2) +
      (W / 4 * (Real.sqrt (r / ℓ) + τ) + (Real.sqrt (2 * m) + Real.sqrt W) * Real.sqrt a / 4 +
        2 * m * ε + ℓ * ((4 + N2) * ε) * m) ≤ η * m / 2 := by
  have hm0 : 0 < m := by linarith
  have hsr := Real.sqrt_pos.2 hr
  have hsm : Real.sqrt m ≤ m := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hsm0 := Real.sqrt_nonneg m
  have hsmsq := Real.sq_sqrt hm0.le
  have hsrsq := Real.sq_sqrt hr.le
  have hLp0 : 0 < Lp := lt_of_lt_of_le (by positivity) hLp
  -- (A)
  have hA : Real.sqrt r / 4 * (6 * Real.sqrt ((loss + δw) / Lp)) ≤ η * m / 40 := by
    have hX : (loss + δw) / Lp ≤ (η * Real.sqrt m / (60 * Real.sqrt r)) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, hsmsq, hsrsq, div_le_div_iff₀ hLp0 (by positivity)]
      have h1 : loss + δw ≤ η * m / 20 := by linarith
      have h2 : 180 * r ≤ η * Lp := by rw [div_le_iff₀ hη] at hLp; linarith
      nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ η * m)]
    have hsx := sqrt_le_of_le_sq (by positivity) hX
    calc Real.sqrt r / 4 * (6 * Real.sqrt ((loss + δw) / Lp))
        ≤ Real.sqrt r / 4 * (6 * (η * Real.sqrt m / (60 * Real.sqrt r))) := by gcongr
      _ = η * Real.sqrt m / 40 := by field_simp; ring
      _ ≤ η * m / 40 := by gcongr
  -- (C)
  have hC : Real.sqrt r / 4 * (2 * W / Real.sqrt s') ≤ η * m / 20 := by
    have hs'0 : 0 < Real.sqrt s' := lt_of_lt_of_le (by positivity) hs'
    have h1 : Real.sqrt r / Real.sqrt s' ≤ η / 30 := by
      rw [div_le_div_iff₀ hs'0 (by norm_num)]
      rw [div_le_iff₀ hη] at hs'
      linarith
    calc Real.sqrt r / 4 * (2 * W / Real.sqrt s') = (Real.sqrt r / Real.sqrt s') * W / 2 := by ring
      _ ≤ (η / 30) * (3 * m) / 2 := by gcongr
      _ = η * m / 20 := by ring
  -- (E)
  have hE : (Real.sqrt (2 * m) + Real.sqrt W) * Real.sqrt a ≤ η * m / 15 := by
    have h1 : Real.sqrt (2 * m) + Real.sqrt W ≤ 4 * Real.sqrt m := by
      refine le_of_sq_le_sq' (by positivity) ?_
      have e1 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * m by positivity)
      have e2 := Real.sq_sqrt hW0
      nlinarith [sq_nonneg (Real.sqrt (2 * m) - Real.sqrt W), Real.sqrt_nonneg (2 * m),
        Real.sqrt_nonneg W]
    have h2 : Real.sqrt a ≤ η * Real.sqrt m / 60 :=
      sqrt_le_of_le_sq (by positivity) (by rw [div_pow, mul_pow, hsmsq]; linarith)
    calc (Real.sqrt (2 * m) + Real.sqrt W) * Real.sqrt a ≤ (4 * Real.sqrt m) * (η * Real.sqrt m / 60) :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
      _ = η * m / 15 := by rw [show (4 * Real.sqrt m) * (η * Real.sqrt m / 60) =
            η * (Real.sqrt m) ^ 2 / 15 by ring, hsmsq]
  -- (F)
  have hF : W / 4 * Real.sqrt (r / ℓ) ≤ η * m / 20 := by
    have hl0 : 0 < Real.sqrt ℓ := Real.sqrt_pos.2 hℓ0
    have h1 : Real.sqrt (r / ℓ) ≤ η / 15 := by
      rw [Real.sqrt_div' r hℓ0.le, div_le_div_iff₀ hl0 (by norm_num)]
      rw [div_le_iff₀ hη] at hℓ
      linarith
    calc W / 4 * Real.sqrt (r / ℓ) ≤ (3 * m) / 4 * (η / 15) := by gcongr
      _ = η * m / 20 := by ring
  -- (G)
  have hG : 2 * m * ε + ℓ * ((4 + N2) * ε) * m ≤ η * m / 40 := by
    have := mul_le_mul_of_nonneg_left hq hm0.le
    nlinarith
  have hD : τ * W / 2 + W / 4 * τ ≤ 9 * η * m / 64 := by
    have : τ * W ≤ η / 16 * (3 * m) := mul_le_mul hτ hW hW0 (by positivity)
    nlinarith
  nlinarith [Real.sqrt_nonneg ((loss + δw) / Lp)]

end MaxCut
