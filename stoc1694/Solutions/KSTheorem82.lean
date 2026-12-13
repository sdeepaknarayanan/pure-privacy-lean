import Solutions.KSTheorem81Seven

/-!
# Theorem 8.2 as a corollary of Theorem 8.1

`WeakRecoveryConstantPrivacy d γ` is the claim of Theorem 8.2 (private weak recovery above
the Kesten–Stigum threshold with constant privacy) in the bit-time model of
`Solutions/PolyBit.lean`. There are a privacy level `ε₀ > 0`, an algorithm, an integer
`n₀ ≥ d(1+γ)` and constants `w ∈ (0,1)`, `κ, c > 0` such that the algorithm outputs `n`
labels on every `n`-vertex graph, is pure `ε₀`-edge-private on all graphs of every size,
and on `G ~ SBM(d, γ, x)` with `x` balanced and `n ≥ n₀` even has absolute overlap at
least `w`, except with probability at most `c e^{-κ n}`.

The paper proves Theorem 8.2 with its own algorithm (Section 8.1). Here the statement is
derived from `theorem8_1_seven` at `ε = 1`, with `ε₀ = 1`, `w = min c₀ (1/2)`, `κ = c₁` and
`c = 1`. The seven cited hypotheses are those of `theorem8_1_seven`.
-/

set_option autoImplicit false

namespace PurePrivacy1694

namespace KSMain

/-- The claim of Theorem 8.2 in the bit-time model. -/
def WeakRecoveryConstantPrivacy (d γ : ℝ) : Prop :=
  ∃ (ε₀ : ℝ) (A : RandAlg) (n₀ : ℕ) (w κ c : ℝ),
    0 < ε₀ ∧ d * (1 + γ) ≤ n₀ ∧ 0 < w ∧ w < 1 ∧ 0 < κ ∧ 0 < c ∧
    (∀ (n : ℕ) (G : Graph n)
        (tape : Fin (A.bits.eval (encodeGraph G).length) → Bool),
      (A.run (encodeGraph G) (List.ofFn tape)).length = n) ∧
    (∀ n : ℕ, PureDP EdgeAdjacent ε₀ (fun G : Graph n => labelLaw A G)) ∧
    (∀ n : ℕ, n₀ ≤ n → Even n → ∀ x : Label n, Balanced x →
      1 - c * Real.exp (-κ * n) ≤
        eventProb ((sbmLaw d γ x).bind fun G => labelLaw A G)
          {y | w ≤ absOverlap y x})

private theorem eventProb_mono' {Ω : Type*} (p : PMF Ω) {E F : Set Ω}
    (h : E ⊆ F) : eventProb p E ≤ eventProb p F := by
  have h1 : p.toOuterMeasure Set.univ = 1 :=
    (p.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)
  have hF : p.toOuterMeasure F ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((MeasureTheory.measure_mono (Set.subset_univ F)).trans h1.le)
  exact ENNReal.toReal_mono hF (MeasureTheory.measure_mono h)

/-- Theorem 8.1 at any fixed privacy level gives the claim of Theorem 8.2. -/
theorem weakRecoveryConstantPrivacy_of_aboveKS {d γ ε : ℝ} (hε : 0 < ε)
    (h : WeakRecoveryAboveKS d γ ε) : WeakRecoveryConstantPrivacy d γ := by
  obtain ⟨A, c₀, c₁, n₀, hc₀, hc₁, hn₀, hlen, hdp, hrec⟩ := h
  refine ⟨ε, A, n₀, min c₀ (1 / 2), c₁, 1, hε, hn₀, lt_min hc₀ (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), hc₁, one_pos, hlen, hdp, ?_⟩
  intro n hn heven x hx
  rw [one_mul]
  refine (hrec n hn heven x hx).trans (eventProb_mono' _ ?_)
  intro y (hy : c₀ ≤ absOverlap y x)
  exact (min_le_left c₀ (1 / 2)).trans hy

end KSMain

/-- Theorem 8.2 (private weak recovery above the Kesten–Stigum threshold with constant
privacy), derived from Theorem 8.1 at `ε = 1` under the same seven cited results. -/
theorem theorem8_2 {d γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hKS : 1 < d * γ ^ 2)
    (hW : KSMain.WalkWitness d γ) (hI : KSMain.BetheHessianInertia d γ)
    (hRIP : KSMain.RandomSignRIP) (hPre : Cited.PrekopaMarginal)
    (hIso : Cited.LV07Isoperimetry) (hGLS : Cited.GLSWeakOptimization)
    (hLV : Cited.LVVolume) : KSMain.WeakRecoveryConstantPrivacy d γ :=
  KSMain.weakRecoveryConstantPrivacy_of_aboveKS one_pos
    (theorem8_1_seven one_pos hγ0 hγ1 hKS hW hI hRIP hPre hIso hGLS hLV)

end PurePrivacy1694
