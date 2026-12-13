module

public import MaxCut.Decoded
public import MaxCut.Score
public import Solutions.SBMPartialHatScore

@[expose] public section

/-!
# Proposition 9.14: from a good sketch point to a good decoded functional

Deterministic part of the utility argument. Suppose every valid functional has its sketch in the
scoring box, the sampled point `v` has score within `loss` of the supremum of the score over the
box, the decoder output `L` is within `ξ` of the best sketch distance, and the sign map has the
RIP at rank `4s`. Then (`decoded_objective_ge`)

`q_G(X(L)) ≥ OPT - loss - δ - √r/4 (6 √((loss+δ)/Lp) + 4ξ + 2W/√s) - τW/2 - (√(2m)+√W)√a/2`

for every `δ > 0`.
-/

set_option autoImplicit false

open PurePrivacy1694.SBMPartial PurePrivacy1694.SBMPartial.Grid

namespace MaxCut

variable {n k : ℕ}

theorem scoreStar_le_sSup_box (G : SimpleGraph (Fin n)) (b : Fin n → ℝ)
    (Z : Fin k → Matrix (Fin n) (Fin n) ℝ) {Lp : ℝ} (hLp : 0 ≤ Lp) {D : ℕ} (hD : 2 ≤ D) {R : ℝ}
    (hall : ∀ L, Valid L D → sketch Z (weightS b * pmom L * weightS b) ∈ scoringBox k R) :
    scoreStar G D ≤ sSup (score G b Z Lp D '' scoringBox k R) := by
  have hbdd : BddAbove (score G b Z Lp D '' scoringBox k R) :=
    ⟨scoreStar G D, by rintro _ ⟨u, -, rfl⟩; exact score_le_star hD hLp u⟩
  refine csSup_le (valid_nonempty.image _) ?_
  rintro _ ⟨L, hL, rfl⟩
  set u := sketch Z (weightS b * pmom L * weightS b)
  have h1 : objective G (pmom L) ≤ score G b Z Lp D u := by
    have := scoreTerm_le_score (G := G) (b := b) (Z := Z) hD hLp hL u
    simpa [scoreTerm, u] using this
  exact h1.trans (le_csSup hbdd ⟨u, hall L hL, rfl⟩)

/-- **Proposition 9.14, deterministic core.** -/
theorem decoded_objective_ge (G : SimpleGraph (Fin n)) (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i)
    {Z : Fin k → Matrix (Fin n) (Fin n) ℝ} {s : ℕ} (hs : 1 ≤ s) (hRIP : RIP Z (4 * s) (1 / 10))
    {Lp : ℝ} (hLp : 0 < Lp) {D : ℕ} (hD : 2 ≤ D) {R : ℝ}
    (hall : ∀ L, Valid L D → sketch Z (weightS b * pmom L * weightS b) ∈ scoringBox k R)
    {v : EuclideanSpace ℝ (Fin k)} {loss : ℝ}
    (hv : sSup (score G b Z Lp D '' scoringBox k R) - score G b Z Lp D v ≤ loss)
    {L : Fnl n} (hL : Valid L D) {ξ : ℝ}
    (hdec : ∀ L', Valid L' D → ‖sketch Z (weightS b * pmom L * weightS b) - v‖ ≤
      ‖sketch Z (weightS b * pmom L' * weightS b) - v‖ + ξ)
    {τ r' : ℝ} (hτ : 0 ≤ τ) (hr : (thresholdRank τ G : ℝ) ≤ r') {δ : ℝ} (hδ : 0 < δ) :
    (opt G : ℝ) - loss - δ -
        Real.sqrt r' / 4 * (6 * Real.sqrt ((loss + δ) / Lp) + 4 * ξ +
          2 * weightSum b / Real.sqrt s) -
        τ * weightSum b / 2 -
        (Real.sqrt (2 * numEdges G) + Real.sqrt (weightSum b)) * Real.sqrt (degreeError G b) / 2
      ≤ objective G (pmom L) := by
  have hstar := scoreStar_le_sSup_box G b Z hLp.le hD hall
  have hU : scoreStar G D - score G b Z Lp D v ≤ loss := by linarith
  obtain ⟨Lv, hLv, hobj, hdist⟩ := exists_witness (G := G) (b := b) (Z := Z) hD hLp hU hδ
  have hopt := opt_le_star (G := G) hD
  set ρ₀ := Real.sqrt ((loss + δ) / Lp)
  have h1 : ‖sketch Z (weightS b * pmom Lv * weightS b) - v‖ ≤ ρ₀ := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hdist
  have h2 : ‖sketch Z (weightS b * pmom L * weightS b) - v‖ ≤ ρ₀ + ξ :=
    (hdec Lv hLv).trans (by linarith)
  have hdv := decoded_value G b hs hRIP hτ hr hb (pmom_inElliptope hLv hD) (pmom_inElliptope hL hD)
    v h1 h2
  linarith

end MaxCut
