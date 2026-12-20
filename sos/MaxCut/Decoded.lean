module

public import MaxCut.Recovery

/-!
# Lemma 9.12: from a nearby witness to a good decoded matrix

The matrix core of Lemma 9.12. Let `X` (the witness) and `X'` (the decoded matrix) lie in the
elliptope, with `‖sketch(SXS) - v‖ ≤ ρ₀` and `‖sketch(SX'S) - v‖ ≤ ρ₀ + ξ`. If the sketch satisfies
RIP at rank `4s` and `r_τ(G) ≤ r'`, then

`q_G(X') ≥ q_G(X) - (√r'/4)(6ρ₀ + 4ξ + 2W/√s) - τW/2 - (√(2m) + √W) √a / 2`.

The paper's bound in Lemma 9.12 then substitutes `q_G(X) ≥ OPT(G) - U` and `ρ₀ = U/L` for the
maximizer `X` of the score; that step is in the file of the score.
-/

@[expose] public section

open Matrix

namespace MaxCut

variable {n k : ℕ} (G : SimpleGraph (Fin n)) (b : Fin n → ℝ)

theorem trace_weight_conj {X : Matrix (Fin n) (Fin n) ℝ} (hX : InElliptope X) :
    trace (weightS b * X * weightS b) = weightSum b := by
  obtain ⟨B, hB, hBn⟩ := trace_conj_psd b hX
  rw [hB, ← frob_eq_trace_mul_transpose, hBn]

theorem isPSD_weight_conj {X : Matrix (Fin n) (Fin n) ℝ} (hX : InElliptope X) :
    IsPSD (weightS b * X * weightS b) := by
  obtain ⟨B, hB, -⟩ := trace_conj_psd b hX
  rw [hB]
  refine ⟨by simp [IsSymm, transpose_mul], fun y ↦ ?_⟩
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- **Lemma 9.12**, matrix core. -/
theorem decoded_value {Z : Fin k → Matrix (Fin n) (Fin n) ℝ} {s : ℕ} (hs : 1 ≤ s)
    (hRIP : RIP Z (4 * s) (1 / 10)) {τ r' : ℝ} (hτ : 0 ≤ τ) (hr : (thresholdRank τ G : ℝ) ≤ r')
    (hb : ∀ i, 0 ≤ b i) {X X' : Matrix (Fin n) (Fin n) ℝ} (hX : InElliptope X)
    (hX' : InElliptope X') (v : EuclideanSpace ℝ (Fin k)) {ρ₀ ξ : ℝ}
    (h1 : ‖sketch Z (weightS b * X * weightS b) - v‖ ≤ ρ₀)
    (h2 : ‖sketch Z (weightS b * X' * weightS b) - v‖ ≤ ρ₀ + ξ) :
    objective G X - Real.sqrt r' / 4 * (6 * ρ₀ + 4 * ξ + 2 * weightSum b / Real.sqrt s) -
        τ * weightSum b / 2 -
        (Real.sqrt (2 * numEdges G) + Real.sqrt (weightSum b)) * Real.sqrt (degreeError G b) / 2
      ≤ objective G X' := by
  have hrec := sketch_recovery hs hRIP (isPSD_weight_conj b hX) (isPSD_weight_conj b hX')
    (trace_weight_conj b hX) (trace_weight_conj b hX') v h1 h2
  have hdiff : weightS b * X' * weightS b - weightS b * X * weightS b =
      weightS b * (X' - X) * weightS b := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff] at hrec
  have htr := weighted_transfer G b hτ hr hb hX hX'
  have hsr : 0 ≤ Real.sqrt r' / 4 := by positivity
  have := mul_le_mul_of_nonneg_left hrec hsr
  have habs := (abs_le.1 htr).1
  linarith

end MaxCut
