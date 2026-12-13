import Solutions.SBMPartialUtilityBridge
import Solutions.SBMPartialParameters

set_option autoImplicit false

/-!
# Privacy and partial recovery for the finite law of Algorithm A.21

The independent scalar releases are composed before evaluating the rational
gate. The accepted branch uses a fresh uniform sign map, the conditional
sketch law, and deterministic rational decoding and rounding.
-/

open PurePrivacy1694.KSMain
open scoped Matrix

namespace PurePrivacy1694.SBMPartial

/-- The independently sampled scalar release pair. -/
noncomputable def scalarPairLaw {D E S : Type*}
    (edges : D → PMF E) (scores : D → PMF S) (G : D) : PMF (E × S) :=
  (edges G).bind fun e => (scores G).map (Prod.mk e)

theorem scalarPairLaw_fst {D E S : Type*} (edges : D → PMF E) (scores : D → PMF S)
    (G : D) : (scalarPairLaw edges scores G).map Prod.fst = edges G := by
  simp only [scalarPairLaw, PMF.map_bind, PMF.map_comp,
    show ∀ e : E, Prod.fst ∘ (Prod.mk e : S → E × S) = Function.const S e from fun _ => rfl,
    PMF.map_const, PMF.bind_pure]

theorem scalarPairLaw_snd {D E S : Type*} (edges : D → PMF E) (scores : D → PMF S)
    (G : D) : (scalarPairLaw edges scores G).map Prod.snd = scores G := by
  simp only [scalarPairLaw, PMF.map_bind, PMF.map_comp,
    show ∀ e : E, Prod.snd ∘ (Prod.mk e : S → E × S) = id from fun _ => rfl,
    PMF.map_id, PMF.bind_const]

theorem scalarPairLaw_private {D E S : Type*} [Fintype E] [Fintype S]
    (adj : D → D → Prop) (edges : D → PMF E) (scores : D → PMF S) (ε₁ ε₂ : ℝ)
    (hEdges : SBM.Gated.PureDP adj edges ε₁) (hScores : SBM.Gated.PureDP adj scores ε₂) :
    SBM.Gated.PureDP adj (scalarPairLaw edges scores) (ε₁ + ε₂) := by
  apply SBM.finite_pureDP_of_atom_inequality
  intro G G' hGG' r
  exact SBM.Gated.bind_atom_le (edges G) (edges G')
    (fun e => (scores G).map (Prod.mk e)) (fun e => (scores G').map (Prod.mk e)) ε₁ ε₂
    (SBM.Gated.atom_le_of_private hEdges hGG')
    (fun e => SBM.Gated.map_atom_le (scores G) (scores G') (Prod.mk e) ε₂
      (SBM.Gated.atom_le_of_private hScores hGG')) r

/-- The common absolute constant after converting the requested accuracy and
privacy to the dyadic working parameters. It depends only on the fixed sketch
dimension constant. -/
noncomputable def a22Constant (C₀ : ℕ) : ℝ :=
  256 * max ((2 : ℝ) ^ 30) (2 ^ 14 * ((C₀ : ℝ) + 1))

theorem a22Constant_pos (C₀ : ℕ) : 0 < a22Constant C₀ := by
  unfold a22Constant
  exact mul_pos (by norm_num) ((by positivity : (0 : ℝ) < 2 ^ 30).trans_le (le_max_left _ _))

variable {n : ℕ} {E S W : Type*}

/-- The label law of the gated algorithm at the public input `m`. -/
noncomputable def recoveryLaw (C₀ m : ℕ) (ε₀ : ℚ)
    (edges : Graph n → PMF E) (scores : Graph n → PMF S)
    (valueEdges : E → ℚ) (valueScore : S → ℚ)
    (sketch : Graph n → (Fin (C₀ * n) → Fin n → Fin n → Bool) → PMF W)
    (decode : (Fin (C₀ * n) → Fin n → Fin n → Bool) → W → Matrix (Fin n) (Fin n) ℚ) :
    Graph n → PMF (Label n) :=
  SBM.Gated.algorithmLaw (scalarPairLaw edges scores)
    (fun r => SBM.Gated.a21Accept n C₀ (1 / (m : ℚ)) ε₀ (valueEdges r.1, valueScore r.2))
    (fun _ => true) (PMF.uniformOfFintype (Fin (C₀ * n) → Fin n → Fin n → Bool))
    (fun G _ ξ => sketch G ξ) (fun _ ξ w => spectralRound (decode ξ w) (1 / (m : ℚ)))

theorem recoveryLaw_private [Fintype E] [Fintype S] [Fintype W]
    (C₀ m : ℕ) {ε ω : ℝ} {ε₀ : ℚ} (hε : 0 < ε)
    (hε₀lo : ε / 4 < (ε₀ : ℝ)) (hε₀hi : (ε₀ : ℝ) ≤ ε / 2)
    (hωpos : 0 ≤ ω) (hω : ω ≤ (ε₀ : ℝ) / 32)
    (edges : Graph n → PMF E) (scores : Graph n → PMF S)
    (valueEdges : E → ℚ) (valueScore : S → ℚ)
    (sketch : Graph n → (Fin (C₀ * n) → Fin n → Fin n → Bool) → PMF W)
    (decode : (Fin (C₀ * n) → Fin n → Fin n → Bool) → W → Matrix (Fin n) (Fin n) ℚ)
    (hEdges : SBM.Gated.PureDP EdgeAdjacent edges ((ε₀ : ℝ) / 4 + 2 * ω))
    (hScores : SBM.Gated.PureDP EdgeAdjacent scores ((ε₀ : ℝ) / 4 + 2 * ω))
    (hSketch : ∀ ξ, SBM.Gated.PureDP EdgeAdjacent (fun G => sketch G ξ) ((ε₀ : ℝ) / 2 + 2 * ω)) :
    KSMain.PureDP EdgeAdjacent ε (recoveryLaw C₀ m ε₀ edges scores valueEdges valueScore sketch decode) := by
  have hε₀ : 0 < ε₀ := by
    exact_mod_cast (show (0 : ℝ) < ε₀ by linarith only [hε, hε₀lo])
  have hpair := scalarPairLaw_private EdgeAdjacent edges scores _ _ hEdges hScores
  have hsum : ((ε₀ : ℝ) / 4 + 2 * ω) + ((ε₀ : ℝ) / 4 + 2 * ω) = (ε₀ : ℝ) / 2 + 4 * ω := by ring
  rw [hsum] at hpair
  apply (KSGlue.pureDP_iff_gated _ _ _).2
  exact SBM.Gated.a21_private EdgeAdjacent (scalarPairLaw edges scores)
    (fun r => (valueEdges r.1, valueScore r.2)) (fun _ => true)
    (PMF.uniformOfFintype (Fin (C₀ * n) → Fin n → Fin n → Bool))
    (fun G _ ξ => sketch G ξ) (fun _ ξ w => spectralRound (decode ξ w) (1 / (m : ℚ)))
    n C₀ (1 / (m : ℚ)) ε₀ ε ω hε hε₀ hωpos hω hε₀hi hpair (fun _ ξ => hSketch ξ)

/-- The utility guarantee holds for every planting and every valid public
accuracy word. The probability guarantee retains the sharper intermediate
constant of Proposition A.22. -/
theorem recoveryLaw_utility (hGroth : Cited.RealGrothendieck)
    (hn : 2 ≤ n) (C₀ : ℕ) {α d γ ε : ℝ} {m : ℕ} {ε₀ : ℚ}
    (hα : 0 < α) (hαhalf : α < 1 / 2) (hm : AccuracyEncoding α m)
    (hε : 0 < ε) (hε₀lo : ε / 4 < (ε₀ : ℝ))
    (hd : 0 < d) (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) (hsize : ValidSBM n d γ)
    (hstat : a22Constant C₀ / α ^ 4 ≤ γ ^ 2 * d)
    (hpriv : a22Constant C₀ / α ^ 2 ≤ ε * γ * d)
    (edges : Graph n → PMF E) (scores : Graph n → PMF S)
    (valueEdges : E → ℚ) (valueScore : S → ℚ)
    (sketch : Graph n → (Fin (C₀ * n) → Fin n → Fin n → Bool) → PMF W)
    (point : W → SketchSpace (C₀ * n))
    (decode : (Fin (C₀ * n) → Fin n → Fin n → Bool) → W → Matrix (Fin n) (Fin n) ℚ)
    (hEdges : ∀ G,
      eventProb (edges G) {e | 4 * n / (ε₀ : ℝ) < |(valueEdges e : ℝ) - edgeCount G|} ≤
        2 * Real.exp (-(n : ℝ)))
    (hScores : ∀ G,
      eventProb (scores G) {s | 8 * n / (ε₀ : ℝ) < |(valueScore s : ℝ) - empiricalOpt G|} ≤
        2 * Real.exp (-(n : ℝ)))
    (hRIP : 1 - Real.exp (-(n : ℝ)) ≤
      eventProb (PMF.uniformOfFintype (Fin (C₀ * n) → Fin n → Fin n → Bool))
        {ξ | Cited.RankRIP 4 (1 / 10) ξ})
    (hSketch : ∀ G ξ,
      eventProb (sketch G ξ) {w | a22ScoreSlack n C₀ ε₀ <
        empiricalOpt G - penalizedScore G ξ (a22Penalty n C₀ ε₀) (point w)} ≤ Real.exp (-(n : ℝ)))
    (hDecode : ∀ ξ w, spectralRealMatrix (decode ξ w) ∈ elliptope n ∧
      ∀ X ∈ elliptope n,
        residual ξ (spectralRealMatrix (decode ξ w)) (point w) ≤ residual ξ X (point w) + 1 / 8) :
    ∀ x : Label n, 1 - 10 * Real.exp (-(n : ℝ)) ≤
      eventProb ((sbmLaw d γ x).bind (recoveryLaw C₀ m ε₀ edges scores valueEdges valueScore sketch decode))
        {z | error z x ≤ α} := by
  have hε₀ : 0 < ε₀ := by
    exact_mod_cast (show (0 : ℝ) < ε₀ by linarith only [hε, hε₀lo])
  let α₀ : ℚ := 1 / (m : ℚ)
  have hcast : (α₀ : ℝ) = (1 : ℝ) / m := by simp [α₀]
  have hαlo : α / 4 < (α₀ : ℝ) := by
    rw [hcast]
    exact hm.2.1
  have hαhi : (α₀ : ℝ) ≤ α / 2 := by
    rw [hcast]
    exact hm.2.2
  have hα₀ : 0 < α₀ := by
    exact_mod_cast (show (0 : ℝ) < α₀ by linarith only [hα, hαlo])
  have hC : 0 < max ((2 : ℝ) ^ 30) (2 ^ 14 * ((C₀ : ℝ) + 1)) :=
    (by positivity : (0 : ℝ) < 2 ^ 30).trans_le (le_max_left _ _)
  obtain ⟨hstat', hpriv'⟩ := working_signal hC hα hαlo hε₀lo hd hγ.1 hstat hpriv
  let released (r : E × S) := (valueEdges r.1, valueScore r.2)
  have hPairEdges (G : Graph n) :
      eventProb (scalarPairLaw edges scores G)
        {r | 4 * n / (ε₀ : ℝ) < |((released r).1 : ℝ) - edgeCount G|} ≤ 2 * Real.exp (-(n : ℝ)) := by
    change eventProb (scalarPairLaw edges scores G)
      (Prod.fst ⁻¹' {e | 4 * n / (ε₀ : ℝ) < |(valueEdges e : ℝ) - edgeCount G|}) ≤ _
    rw [← KSGlue.eventProb_map, scalarPairLaw_fst]
    exact hEdges G
  have hPairScore (G : Graph n) :
      eventProb (scalarPairLaw edges scores G)
        {r | 8 * n / (ε₀ : ℝ) < |((released r).2 : ℝ) - empiricalOpt G|} ≤ 2 * Real.exp (-(n : ℝ)) := by
    change eventProb (scalarPairLaw edges scores G)
      (Prod.snd ⁻¹' {s | 8 * n / (ε₀ : ℝ) < |(valueScore s : ℝ) - empiricalOpt G|}) ≤ _
    rw [← KSGlue.eventProb_map, scalarPairLaw_snd]
    exact hScores G
  have hResult := a22_utility hGroth hn C₀ hα hαhalf hα₀ hαhi hε₀ hd hγ hsize hstat' hpriv'
    (scalarPairLaw edges scores) released (fun G _ ξ => sketch G ξ)
    (fun w k => (Real.sqrt (C₀ * n : ℕ))⁻¹ * point w k) (fun _ ξ w => decode ξ w)
    (a22ScoreSlack n C₀ ε₀) (a22ScoreSlack_bound hn C₀ hε₀) hPairEdges hPairScore hRIP
    (fun G _ ξ _ _ =>
      (sketchWitness_tail_of_penalizedScore hn C₀ hε₀ G ξ (sketch G ξ) point).trans (hSketch G ξ))
    (fun _ ξ w => ⟨(hDecode ξ w).1, fun X hX => by
      simpa only [residual_eq_eNorm] using (hDecode ξ w).2 X hX⟩)
  intro x
  have hprob : 1 - 10 * Real.exp (-(n : ℝ)) ≤ 1 - 7 * Real.exp (-(n : ℝ)) := by
    linarith only [Real.exp_nonneg (-(n : ℝ))]
  exact hprob.trans (hResult x)

end PurePrivacy1694.SBMPartial
