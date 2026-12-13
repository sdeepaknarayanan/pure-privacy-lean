import Solutions.KSCrossTerm
import Solutions.KSBalancedWitness

set_option autoImplicit false

/-!
# Proposition 8.5, the probabilistic half (8.13)

Source: STOC 2027 submission 1694, Proposition 8.5 (printed p.67) and its
proof (p.70).

`certificate_probability`: from Lemma 8.6, taken as the hypothesis
`WalkWitnessAndInertia d γ`, there are fixed parameters `B, ℓ, k, t, s₀` and
`η > 0` such that, for every `ε > 0`, every large even `n` and every balanced
labelling `x`, the graph `G ∼ SBM(d, γ, x)` satisfies with probability at
least `1 - ε`:

* `Q_G` has positive index at most one (hence `λ₂(Q_G) ≤ 0`), and
* `(1/n) xᵀ Q_G x ≥ η`.

The three ingredients are the inertia half of Lemma 8.6, the balanced walk
witness (Lemma 8.8, first part) and the small cross term (Lemma 8.8, second
part). On the intersection of the three events the deterministic theorem
`certificate_on_good_graph` applies.

The only unproved input is Lemma 8.6, which rests on [MRW24] and [BLM18].
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators
open PurePrivacy1694.KSMain

namespace PurePrivacy1694.KSCert

/-- Three events of probability at least `1 - a`, `1 - b`, `1 - c` meet with
probability at least `1 - (a + b + c)`. -/
private theorem real_inter_three_ge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A B C : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) {a b c : ℝ} (ha : 1 - a ≤ μ.real A) (hb : 1 - b ≤ μ.real B)
    (hc : 1 - c ≤ μ.real C) : 1 - (a + b + c) ≤ μ.real (A ∩ B ∩ C) := by
  have hcompl : (A ∩ B ∩ C)ᶜ = Aᶜ ∪ Bᶜ ∪ Cᶜ := by
    rw [Set.compl_inter, Set.compl_inter]
  have h1 : μ.real (A ∩ B ∩ C)ᶜ ≤ μ.real Aᶜ + μ.real Bᶜ + μ.real Cᶜ := by
    rw [hcompl]
    exact (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
  have hAc : μ.real Aᶜ = 1 - μ.real A := probReal_compl_eq_one_sub hA
  have hBc : μ.real Bᶜ = 1 - μ.real B := probReal_compl_eq_one_sub hB
  have hCc : μ.real Cᶜ = 1 - μ.real C := probReal_compl_eq_one_sub hC
  have hIc : μ.real (A ∩ B ∩ C)ᶜ = 1 - μ.real (A ∩ B ∩ C) :=
    probReal_compl_eq_one_sub ((hA.inter hB).inter hC)
  linarith

/-- **Proposition 8.5, equation (8.13).** Given Lemma 8.6, the certificate
matrix `Q_G` has positive index at most one and planted quadratic form at
least `η n`, with probability at least `1 - ε` under every balanced SBM, for
all large even `n`. The parameters `B, ℓ, k, t, s₀, η` do not depend on `n`,
on `ε`, or on the labelling. -/
theorem certificate_probability {d γ : ℝ} (hd : 0 < d) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (h86 : WalkWitnessAndInertia d γ) :
    ∃ (B ℓ k : ℕ) (t s₀ η : ℝ), 1 ≤ k ∧ 0 < η ∧ 0 ≤ s₀ ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
        ∀ x : Label n, PurePrivacy1694.KSMain.Balanced x →
          1 - ε ≤ (sbmMeasure d γ x).real
            {G | PosIndexLE (certQ B ℓ k t (certK₀ B t) s₀ G) 1 ∧
              η ≤ (1 / (n : ℝ)) * signQuadForm (certQ B ℓ k t (certK₀ B t) s₀ G) x} := by
  obtain ⟨B, ℓ, t, αw, _hℓ, ht1, _ht2, hαw, hrand, hinertia⟩ := h86
  have ht : 0 ≤ t := by
    have h0 : 0 < 1 / (d * γ) := by positivity
    linarith
  have hηw : 0 < αw / 2 := by positivity
  obtain ⟨k, hk, hgood⟩ := certificate_on_good_graph B ℓ t (αw / 2) ht hηw
  have hK₀ : 0 < certK₀ B t := certK₀_pos B t
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  -- the tolerance for the cross term: `k δ² / K₀ = α_w / 8`
  have hrad : 0 < αw * certK₀ B t / (8 * k) := by positivity
  have hδpos : 0 < Real.sqrt (αw * certK₀ B t / (8 * k)) := Real.sqrt_pos.mpr hrad
  have hδsq : (k : ℝ) * Real.sqrt (αw * certK₀ B t / (8 * k)) ^ 2 / certK₀ B t = αw / 8 := by
    rw [Real.sq_sqrt hrad.le]
    field_simp
  refine ⟨B, ℓ, k, t, αw / 16, αw / 4, hk, by positivity, by positivity, ?_⟩
  intro ε hε
  have hγ : γ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ0.le, hγ1⟩
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨N₁, hN₁⟩ := hinertia (ε / 3) hε3
  obtain ⟨N₂, hN₂⟩ := balanced_witness hd hγ B ℓ t αw hαw hrand hε3
  obtain ⟨N₃, hN₃⟩ := cross_term_small hd hγ B ℓ k t (certK₀ B t) hδpos hε3
  refine ⟨max (max N₁ N₂) (max N₃ 1), ?_⟩
  intro n hn hneven x hx
  have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_left _ _).trans hn)
  have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_left _ _).trans hn)
  have hn3 : N₃ ≤ n := (le_max_left N₃ 1).trans ((le_max_right _ _).trans hn)
  have hnpos : 0 < n := (le_max_right N₃ 1).trans ((le_max_right _ _).trans hn)
  have h1 := hN₁ n hn1 hneven x hx
  rw [eventProb_sbmLaw] at h1
  have h2 := hN₂ n hn2 hneven x hx
  have h3 := hN₃ n hn3 x hx
  have hmeas : ∀ s : Set (Graph n), MeasurableSet s := fun s => (Set.toFinite s).measurableSet
  have hinter := real_inter_three_ge (sbmMeasure d γ x) (hmeas _) (hmeas _) (hmeas _) h1 h2 h3
  refine le_trans ?_ (hinter.trans (measureReal_mono ?_ (measure_ne_top _ _)))
  · linarith
  · rintro G ⟨⟨hG1, hG2⟩, hG3⟩
    obtain ⟨hp, hs⟩ := hgood (αw / 16) _ (by positivity) n hnpos G x hG1 hG2 hG3
    refine ⟨hp, ?_⟩
    rw [hδsq] at hs
    linarith

end PurePrivacy1694.KSCert
