module

public import MaxCut.Utility

@[expose] public section

/-!
# Utility of the algorithm: the union bound

`UtilOK` collects the conditions on the parameters for utility (beyond privacy). Under them, on a
graph with `m ≥ max(1, m_lo)` edges and threshold rank at most `r` at `τ`, the algorithm outputs a
cut of value below `OPT - η m` with probability at most `1/100` (`algCore_utility`):

* release error at least `T`: probability `≤ 1/500`;
* sign map without the RIP: `≤ 1/1000` (from the cited RIP statement);
* walk more than `loss` below the best score: `≤ 1/1000`;
* all `16` attempts with deficit at least `3ηm/4`: `≤ (2/3)^16` (Markov, with the expected deficit
  at most `ηm/2`, `error_budget`);
* selection losing more than `ηm/4`: `≤ e^{a_S}/1000`.
-/

set_option autoImplicit false

open MvPolynomial SoS SoS.Solver PurePrivacy1694 PurePrivacy1694.SBMPartial
  PurePrivacy1694.SBMPartial.Grid PurePrivacy1694.SBMPartial.Cited SBM1694FiniteWalk
  PurePrivacy1694.SBM

open scoped ENNReal

namespace MaxCut

open Classical

variable {n : ℕ}

/-- The walk stage under `WalkOK`. -/
theorem walk_stage_ok (hPoincare : Cited.WeightedPoincare) {solve : Input → Output}
    (hsolve : SolverCorrect solve) {P : Par} (h : WalkOK P n) (z : Fin n → Fin n)
    (ξ : Fin P.k → Fin n → Fin n → Bool) (G : SimpleGraph (Fin n)) (t : ℝ) :
    (walkLaw solve P G (signZ P.s ξ) (weightsOf (3 * n ^ 2 * P.w) z)).toOuterMeasure
        {v | P.loss t < sSup (score G (br (weightsOf (3 * n ^ 2 * P.w) z)) (Zr (signZ P.s ξ))
          ((P.lp : ℝ) ^ 2) P.D '' scoringBox P.k P.R) -
            score G (br (weightsOf (3 * n ^ 2 * P.w) z)) (Zr (signZ P.s ξ)) ((P.lp : ℝ) ^ 2) P.D
              (point P.R v)} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  have hw3 : 0 < 3 * n ^ 2 * P.w := by have := h.hn; have := h.hw; positivity
  have hk : 0 < P.k := by have := h.hs; unfold Par.k; positivity
  have hlpR : (0 : ℝ) ≤ P.lp := by exact_mod_cast h.hlp
  have hst := walk_stage hPoincare hsolve (signZ P.s ξ) (weightsOf (3 * n ^ 2 * P.w) z) P.lp
    h.hD h.hD2 h.hn hk h.hM (N := P.N) h.hN h.hη h.hγ h.hθ0 h.hθ1 h.hθ h.hR h.hlam
    (A := (n : ℝ) ^ 3) (by positivity)
    (fun L hL ↦ norm_sketch_le h.hs ξ hw3 z hL h.hD2)
    (Real.toNNReal (P.Lv n)) (by rw [Real.coe_toNNReal _ (Par.Lv_nonneg h)]; rfl)
    (by rw [Real.coe_toNNReal _ (Par.Lv_nonneg h)]; exact h.hsize) h.hW
    (Q := P.Q n)
    (fun G ↦ (cut_coeff_le G).trans (by
      have : (0 : ℝ) ≤ P.lp * ((n : ℝ) ^ 3 + P.R) := by
        have : (0 : ℝ) < P.R := by exact_mod_cast h.hR
        positivity
      unfold Par.Q; linarith))
    (fun v l ↦ (pen_coeff_le h.hs ξ hw3 z h.hlp (pointQ P.R v) l).trans (by
      have h1 := abs_pointQ_le h.hM h.hR v l
      unfold Par.Q
      have : (P.lp : ℝ) * ((n : ℝ) ^ 3 + |((pointQ P.R v l : ℚ) : ℝ)|) ≤ P.lp * ((n : ℝ) ^ 3 + P.R) :=
        mul_le_mul_of_nonneg_left (by linarith) hlpR
      nlinarith [sq_nonneg (n : ℝ)]))
    h.hwidth (startV P.k P.M)
  exact eventProb_le _ _ (hst.2 G t)

/-- The conditions on the parameters for utility. -/
structure UtilOK (P : Par) (n : ℕ) (aR aS η τ r mlo T : ℝ) (s' rr : ℕ) : Prop where
  priv : PrivOK P n aR aS
  dec : DecOK P n
  hη : 0 < η
  hη1 : η ≤ 1
  hτ0 : 0 ≤ τ
  hτ : τ ≤ η / 16
  hr : 0 < r
  hR3 : (n : ℝ) ^ 3 ≤ P.R
  hDt : P.D = 6 + 2 * 2 ^ P.t
  hlp : 0 < P.lp
  hs' : 1 ≤ s'
  hs'b : 30 * Real.sqrt r / η ≤ Real.sqrt s'
  hrr : min (4 * s') n ≤ rr
  hrip : (Cslib.Probability.PMF.uniformOfFintype (Fin P.k → Fin n → Fin n → Bool)).toOuterMeasure
    {ξ | RankRIP rr (1 / 10) ξ}ᶜ ≤ ENNReal.ofReal (1 / 1000)
  hloss : P.loss (Real.log 1000) ≤ η * mlo / 40
  hLp : 180 * r / η ≤ (P.lp : ℝ) ^ 2
  hξ : Real.sqrt r * P.ξ n ≤ η / 40
  hℓ : 15 * Real.sqrt r / η ≤ Real.sqrt ((2 ^ P.t : ℕ) : ℝ)
  hqr : (2 + ((2 ^ P.t : ℕ) : ℝ) * (4 + n * n)) * (2 ^ P.qr : ℝ)⁻¹ ≤ η / 40
  hT : 0 < T
  hTm : T ≤ η ^ 2 * mlo / 7200
  hw : (1 : ℝ) / P.w ≤ η ^ 2 / 7200
  hβR1 : 1 < P.βR
  hrel : Real.exp (n * aR) * (n * (2 / Real.log P.βR) / T) ≤ 1 / 500
  hJ : P.J = 15
  hβS1 : 1 < P.βS
  hsel : 1 / Real.log P.βS * (Real.log ((P.J + 1 : ℕ) : ℝ) + Real.log 1000) ≤ η * mlo / 4
  hmlo : 0 < mlo

/-- **One attempt in the good case**: expected deficit at most `η m / 2`. -/
theorem attempt_good {solve : Input → Output} (hsolve : SolverCorrect solve) {P : Par}
    {aR aS η τ r mlo T : ℝ} {s' rr : ℕ} (h : UtilOK P n aR aS η τ r mlo T s' rr)
    (G : SimpleGraph (Fin n)) (hm : mlo ≤ numEdges G) (hm1 : 1 ≤ (numEdges G : ℝ))
    (hrank : (thresholdRank τ G : ℝ) ≤ r) (z : Fin n → Fin n)
    (hz : ∑ i, |(((z i : Fin n) : ℕ) : ℝ) - G.degree i| < T)
    (ξ : Fin P.k → Fin n → Fin n → Bool) (hξ : RankRIP rr (1 / 10) ξ) (v : Vertex P.k P.M)
    (hv : sSup (score G (br (weightsOf (3 * n ^ 2 * P.w) z)) (Zr (signZ P.s ξ)) ((P.lp : ℝ) ^ 2)
        P.D '' scoringBox P.k P.R) -
      score G (br (weightsOf (3 * n ^ 2 * P.w) z)) (Zr (signZ P.s ξ)) ((P.lp : ℝ) ^ 2) P.D
        (point P.R v) ≤ P.loss (Real.log 1000)) :
    ex (attemptLaw h.priv.hn P (decTab solve P (signZ P.s ξ) (weightsOf (3 * n ^ 2 * P.w) z) v)
        (weightsOf (3 * n ^ 2 * P.w) z))
      (fun x ↦ ((opt G - cutSize G x : ℕ) : ℝ≥0∞)) ≤ ENNReal.ofReal (η * numEdges G / 2) := by
  have hW := h.priv.toWalkOK
  have hn := hW.hn
  set m : ℝ := (numEdges G : ℝ)
  set bq := weightsOf (3 * n ^ 2 * P.w) z
  set b := br bq
  set W := weightSum b
  set a := degreeError G b
  have hw3 : 0 < 3 * n ^ 2 * P.w := by have := hW.hw; positivity
  have hη := h.hη
  -- weights
  have hsq : ∀ i, b i ^ 2 ≤ ((z i : ℕ) : ℝ) := fun i ↦ weightsOf_sq_le hw3 z i
  have hdeg := sum_degree G
  have hwerr := sum_abs_sub_weightsOf_sq_le' hn hW.hw z
  have hzsum : ∑ i, ((z i : ℕ) : ℝ) ≤ 2 * m + T := by
    have : ∑ i, ((z i : ℕ) : ℝ) - ∑ i, (G.degree i : ℝ) ≤ ∑ i, |(((z i : Fin n) : ℕ) : ℝ) - G.degree i| := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_le_sum fun i _ ↦ le_abs_self _
    linarith
  have hWle : W ≤ 2 * m + T := (Finset.sum_le_sum fun i _ ↦ hsq i).trans hzsum
  have ha : a ≤ T + 1 / P.w := by
    have : a ≤ ∑ i, |(((z i : Fin n) : ℕ) : ℝ) - G.degree i| +
        ∑ i, |((z i : ℕ) : ℝ) - ((bq i : ℚ) : ℝ) ^ 2| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have := abs_sub_le (G.degree i : ℝ) ((z i : ℕ) : ℝ) (b i ^ 2)
      rw [abs_sub_comm (G.degree i : ℝ) ((z i : ℕ) : ℝ)] at this
      exact this
    linarith
  have ha0 : 0 ≤ a := degreeError_nonneg G b
  have hT2 : T + 1 / P.w ≤ η ^ 2 * m / 3600 := by
    have := h.hTm; have := h.hw
    nlinarith [sq_nonneg η]
  have ha' : a ≤ η ^ 2 * m / 3600 := ha.trans hT2
  have hη1 : η ^ 2 ≤ 1 := by nlinarith [h.hη, h.hη1]
  have hTm : T ≤ m := by
    have := h.hTm
    have : η ^ 2 * mlo / 7200 ≤ m := by nlinarith [h.hmlo]
    linarith
  have hW3 : W ≤ 3 * m := by linarith
  have hWpos : 0 < W := by
    have : 2 * m - W ≤ a := by
      have : ∑ i, (G.degree i : ℝ) - W ≤ a := by
        rw [show W = ∑ i, b i ^ 2 from rfl, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun i _ ↦ le_abs_self _
      linarith
    nlinarith
  have hWq : (0 : ℚ) < ∑ j, bq j ^ 2 := by
    have : ((∑ j, bq j ^ 2 : ℚ) : ℝ) = W := by simp [W, weightSum, b, br]
    exact_mod_cast this ▸ hWpos
  -- the RIP of the sign map and the decoded table
  have hRIP : RIP (Zr (signZ P.s ξ)) (4 * s') (1 / 10) := rip_of_rankRIP h.hrr hξ
  have hδ : (0 : ℝ) < η * m / 40 := by positivity
  have hobj := decoded_good hsolve hW h.dec h.hR3 G z ξ h.hs' hRIP v hv h.hlp h.hτ0 hrank hδ
  set T₀ := decTab solve P (signZ P.s ξ) bq v
  have hV : Valid (ofTab T₀) (6 + 2 * 2 ^ P.t) := by
    rw [← h.hDt]; exact (dec_stage hsolve hW h.dec z ξ v).1
  have hatt := attempt_deficit_le hn P.qr P.t G (b := bq) (fun i ↦ weightsOf_nonneg _ z i) hWq T₀
    hV h.hτ0 h.hr.le hrank
  -- the budget
  have hloss0 : 0 ≤ P.loss (Real.log 1000) := by
    unfold Par.loss
    have : (0 : ℝ) < P.lam := by exact_mod_cast hW.hlam
    have : (0 : ℝ) ≤ Real.log 1000 := Real.log_nonneg (by norm_num)
    have : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hbud := error_budget (m := m) (W := W) (a := a) (r := r) (τ := τ) (η := η)
    (loss := P.loss (Real.log 1000)) (δw := η * m / 40) (Lp := (P.lp : ℝ) ^ 2) (ξ := P.ξ n)
    (s' := (s' : ℝ)) (ℓ := ((2 ^ P.t : ℕ) : ℝ)) (ε := (2 ^ P.qr : ℝ)⁻¹) (N2 := (n : ℝ) * n)
    hm1 h.hη h.hr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hW3 ha0 ha' h.hτ0 h.hτ hloss0
    (h.hloss.trans (by nlinarith [h.hη])) rfl h.hLp
    (h.hξ.trans (by nlinarith [h.hη])) h.hs'b h.hℓ (by positivity) (by positivity) (by positivity)
    h.hqr
  unfold attemptLaw
  rw [ex_map]
  refine hatt.trans (ENNReal.ofReal_le_ofReal ?_)
  unfold attemptErr
  linarith

/-- **The union bound.** -/
theorem algCore_utility (hPoincare : Cited.WeightedPoincare) {solve : Input → Output}
    (hsolve : SolverCorrect solve) {P : Par} {aR aS η τ r mlo T : ℝ} {s' rr : ℕ}
    (h : UtilOK P n aR aS η τ r mlo T s' rr) (G : SimpleGraph (Fin n)) (hm : mlo ≤ numEdges G)
    (hm1 : 1 ≤ (numEdges G : ℝ)) (hrank : (thresholdRank τ G : ℝ) ≤ r) :
    ((coins (coinsOf P n)).map (algCore solve P h.priv.hn G)).toOuterMeasure
      {y | (cutSize G (cutOf y) : ℝ) < opt G - η * numEdges G} ≤ ENNReal.ofReal (1 / 100) := by
  have hW := h.priv.toWalkOK
  have hn := hW.hn
  set m : ℝ := (numEdges G : ℝ)
  have hη := h.hη
  have hm0 : 0 < m := by linarith
  set Bad := {y : List Bool | (cutSize G (cutOf y) : ℝ) < opt G - η * m}
  rw [algCore_law]
  -- stage 1: the release
  set B₁ := {z : Fin n → Fin n | T ≤ ∑ i, |(((z i : Fin n) : ℕ) : ℝ) - G.degree i|}
  refine (bind_toOuterMeasure_le _ _ B₁ Bad (c := ENNReal.ofReal (1 / 1000) +
    (ENNReal.ofReal (1 / 1000) + (ENNReal.ofReal ((2 / 3) ^ 16) + ENNReal.ofReal (3 / 1000))))
    fun z hz ↦ ?_).trans ?_
  · -- stage 2: the signs
    set B₂ := {ξ : Fin P.k → Fin n → Fin n → Bool | RankRIP rr (1 / 10) ξ}ᶜ
    refine (bind_toOuterMeasure_le _ _ B₂ Bad fun ξ hξ ↦ ?_).trans (add_le_add h.hrip le_rfl)
    -- stage 3: the walk
    set B₃ := {v : Vertex P.k P.M | P.loss (Real.log 1000) <
      sSup (score G (br (weightsOf (3 * n ^ 2 * P.w) z)) (Zr (signZ P.s ξ)) ((P.lp : ℝ) ^ 2) P.D ''
        scoringBox P.k P.R) -
      score G (br (weightsOf (3 * n ^ 2 * P.w) z)) (Zr (signZ P.s ξ)) ((P.lp : ℝ) ^ 2) P.D
        (point P.R v)}
    refine (bind_toOuterMeasure_le _ _ B₃ Bad fun v hv ↦ ?_).trans (add_le_add ?_ le_rfl)
    · -- stage 4: the attempts
      set S := {x : Fin n → Bool | ENNReal.ofReal (3 * η * m / 4) ≤ ((opt G - cutSize G x : ℕ) : ℝ≥0∞)}
      set B₄ := {cuts : Fin (P.J + 1) → Fin n → Bool | ∀ j, cuts j ∈ S}
      refine (bind_toOuterMeasure_le _ _ B₄ Bad fun cuts hcuts ↦ ?_).trans (add_le_add ?_ le_rfl)
      · -- stage 5: the selection
        have hgood : ∃ j, (opt G : ℝ) - 3 * η * m / 4 < cutSize G (cuts j) := by
          simp only [B₄, Set.mem_setOf_eq, not_forall] at hcuts
          obtain ⟨j, hj⟩ := hcuts
          refine ⟨j, ?_⟩
          simp only [S, Set.mem_setOf_eq, not_le] at hj
          have hle := cutSize_le_opt G (cuts j)
          rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff (by positivity),
            Nat.cast_sub hle] at hj
          linarith
        have hsel := sel_tail h.priv G cuts hgood h.hβS1 (t := Real.log 1000)
        refine (toOuterMeasure_mono' _ ?_).trans (hsel.trans ?_)
        · intro y hy
          simp only [Bad, Set.mem_setOf_eq] at hy ⊢
          have := h.hsel
          have : η * mlo / 4 ≤ η * m / 4 := by nlinarith
          linarith
        · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Real.exp_neg, Real.exp_log (by norm_num)]
          have : Real.exp aS ≤ 3 := (Real.exp_le_exp.2 h.priv.haS1).trans
            (Real.exp_one_lt_d9.le.trans (by norm_num))
          have : 0 < Real.exp aS := Real.exp_pos _
          nlinarith
      · -- all attempts fail
        refine (attempts_tail _ S (c := ENNReal.ofReal (2 / 3)) ?_).trans ?_
        · have hex := attempt_good hsolve h G hm hm1 hrank z (by
            simp only [B₁, Set.mem_setOf_eq, not_le] at hz; exact hz) ξ (by
            simpa [B₂] using hξ) v (by simpa [B₃] using hv)
          refine (toOuterMeasure_le_ex_div _ _ (by positivity) ENNReal.ofReal_ne_top).trans ?_
          refine (ENNReal.div_le_div_right hex _).trans (le_of_eq ?_)
          rw [← ENNReal.ofReal_div_of_pos (by positivity)]
          congr 1; field_simp; ring
        · rw [h.hJ, ← ENNReal.ofReal_pow (by norm_num)]
    · exact walk_stage_ok hPoincare hsolve hW z ξ G (Real.log 1000) |>.trans (by
        rw [Real.exp_neg, Real.exp_log (by norm_num), one_div])
  · -- the release bound and the sum
    have hrel := rel_tail hn P.qR h.hβR1 G h.priv.haR0 h.priv.haR1 h.priv.hqR h.hT
    refine (add_le_add hrel le_rfl).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hp : ((2 : ℝ) / 3) ^ 16 ≤ 1 / 500 := by norm_num
    have h0 : (0 : ℝ) ≤ ((2 : ℝ) / 3) ^ 16 := by positivity
    have hr0 : 0 ≤ Real.exp (n * aR) * (n * (2 / Real.log P.βR) / T) := by
      have := Real.log_pos (show (1 : ℝ) < P.βR by exact_mod_cast h.hβR1)
      have := h.hT
      positivity
    have e : ENNReal.ofReal (1 / 1000) + (ENNReal.ofReal (1 / 1000) +
        (ENNReal.ofReal ((2 / 3) ^ 16) + ENNReal.ofReal (3 / 1000))) =
        ENNReal.ofReal (1 / 1000 + (1 / 1000 + ((2 / 3) ^ 16 + 3 / 1000))) := by
      rw [ENNReal.ofReal_add, ENNReal.ofReal_add, ENNReal.ofReal_add] <;> positivity
    rw [e, ← ENNReal.ofReal_add hr0 (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := h.hrel
    linarith

end MaxCut
