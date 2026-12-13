import MaxCut.Compose
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Privacy of the sampler stage (`ASSEMBLY_PLAN.md`, item A4)

The sampler's law, as `HKMNPure` gives it (`HKMNScore.Concl`), is supported on a finite set of
good points, and each good point has probability within `e^{±c}` of `e^{-εσ(θ)}/Z`. If the score
has sensitivity `1` on the good points, the likelihood ratio on adjacent data sets is at most
`e^{2c + 2ε}` (`sampler_ratio_le`): `e^{c}` and `e^{c}` from the envelope, `e^{ε}` from the
weight and `e^{ε}` from the normalizer.
-/

open scoped ENNReal

noncomputable section

namespace SparseMean.Assembly

variable {D Ω : Type*}

/-- The normalizer `Z = ∑_{θ good} e^{-ε σ(θ)}`. -/
def normZ (good : Ω → Prop) (ε : ℝ) (σ : Ω → ℝ) : ℝ :=
  ∑' θ : {θ // good θ}, Real.exp (-ε * σ θ.1)

theorem normZ_le {good : Ω → Prop} (hfin : Set.Finite {θ | good θ}) {ε c : ℝ} {σ σ' : Ω → ℝ}
    (h : ∀ θ, good θ → Real.exp (-ε * σ' θ) ≤ Real.exp c * Real.exp (-ε * σ θ)) :
    normZ good ε σ' ≤ Real.exp c * normZ good ε σ := by
  have : Finite {θ // good θ} := hfin.to_subtype
  unfold normZ
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun θ => h θ.1 θ.2) (Summable.of_finite) (Summable.of_finite)

theorem normZ_pos {good : Ω → Prop} (hfin : Set.Finite {θ | good θ}) {θ₀ : Ω} (h₀ : good θ₀)
    (ε : ℝ) (σ : Ω → ℝ) : 0 < normZ good ε σ := by
  have : Finite {θ // good θ} := hfin.to_subtype
  unfold normZ
  exact Summable.tsum_pos (Summable.of_finite) (fun θ => (Real.exp_pos _).le) ⟨θ₀, h₀⟩
    (Real.exp_pos _)

/-- **The sampler's likelihood ratio** on adjacent data sets: `e^{2c + 2ε}`. -/
theorem sampler_ratio_le {Adj : D → D → Prop} {good : Ω → Prop} (hfin : Set.Finite {θ | good θ})
    {ε c : ℝ} (hε : 0 ≤ ε) {σ : D → Ω → ℝ} {L : D → PMF Ω}
    (hsupp : ∀ Y θ, ¬ good θ → L Y θ = 0)
    (henv : ∀ Y θ, good θ →
      ENNReal.ofReal (Real.exp (-c) * Real.exp (-ε * σ Y θ) / normZ good ε (σ Y)) ≤ L Y θ ∧
        L Y θ ≤ ENNReal.ofReal (Real.exp c * Real.exp (-ε * σ Y θ) / normZ good ε (σ Y)))
    (hsens : ∀ ⦃Y Y'⦄, Adj Y Y' → ∀ θ, good θ → |σ Y θ - σ Y' θ| ≤ 1)
    {Y Y' : D} (hY : Adj Y Y') (θ : Ω) :
    L Y θ ≤ ENNReal.ofReal (Real.exp (2 * c + 2 * ε)) * L Y' θ := by
  by_cases hg : good θ
  · have hZ := normZ_pos hfin hg ε (σ Y)
    have hZ' := normZ_pos hfin hg ε (σ Y')
    -- the weights and normalizers change by at most `e^ε`
    have hw : ∀ θ', good θ' → Real.exp (-ε * σ Y θ') ≤ Real.exp ε * Real.exp (-ε * σ Y' θ') :=
      fun θ' h' => by
        rw [← Real.exp_add, Real.exp_le_exp]
        have := hsens hY θ' h'
        rw [abs_le] at this
        nlinarith
    have hw' : ∀ θ', good θ' → Real.exp (-ε * σ Y' θ') ≤ Real.exp ε * Real.exp (-ε * σ Y θ') :=
      fun θ' h' => by
        rw [← Real.exp_add, Real.exp_le_exp]
        have := hsens hY θ' h'
        rw [abs_le] at this
        nlinarith
    have hZle : normZ good ε (σ Y') ≤ Real.exp ε * normZ good ε (σ Y) := normZ_le hfin hw'
    have hup := (henv Y θ hg).2
    have hlo := (henv Y' θ hg).1
    refine hup.trans ?_
    have key : Real.exp c * Real.exp (-ε * σ Y θ) / normZ good ε (σ Y) ≤
        Real.exp (2 * c + 2 * ε) *
          (Real.exp (-c) * Real.exp (-ε * σ Y' θ) / normZ good ε (σ Y')) := by
      have e1 : Real.exp (2 * c + 2 * ε) * Real.exp (-c) = Real.exp c * Real.exp ε * Real.exp ε := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
      rw [div_le_iff₀ hZ, show Real.exp (2 * c + 2 * ε) *
          (Real.exp (-c) * Real.exp (-ε * σ Y' θ) / normZ good ε (σ Y')) * normZ good ε (σ Y) =
          Real.exp (2 * c + 2 * ε) * Real.exp (-c) * Real.exp (-ε * σ Y' θ) *
            normZ good ε (σ Y) / normZ good ε (σ Y') by ring, le_div_iff₀ hZ', e1]
      have h1 := hw θ hg
      have hpos := Real.exp_pos c
      have hpose := Real.exp_pos ε
      calc Real.exp c * Real.exp (-ε * σ Y θ) * normZ good ε (σ Y')
          ≤ Real.exp c * (Real.exp ε * Real.exp (-ε * σ Y' θ)) *
              (Real.exp ε * normZ good ε (σ Y)) := by gcongr
        _ = Real.exp c * Real.exp ε * Real.exp ε * Real.exp (-ε * σ Y' θ) *
              normZ good ε (σ Y) := by ring
    calc ENNReal.ofReal (Real.exp c * Real.exp (-ε * σ Y θ) / normZ good ε (σ Y))
        ≤ ENNReal.ofReal (Real.exp (2 * c + 2 * ε) *
            (Real.exp (-c) * Real.exp (-ε * σ Y' θ) / normZ good ε (σ Y'))) :=
          ENNReal.ofReal_le_ofReal key
      _ = ENNReal.ofReal (Real.exp (2 * c + 2 * ε)) *
            ENNReal.ofReal (Real.exp (-c) * Real.exp (-ε * σ Y' θ) / normZ good ε (σ Y')) :=
          ENNReal.ofReal_mul (Real.exp_pos _).le
      _ ≤ ENNReal.ofReal (Real.exp (2 * c + 2 * ε)) * L Y' θ := by gcongr
  · rw [hsupp Y θ hg]; exact zero_le

end SparseMean.Assembly
