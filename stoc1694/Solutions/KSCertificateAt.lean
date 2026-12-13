import Solutions.KSGlue
import Solutions.KSLemma8_6Forms

set_option autoImplicit false

/-!
# The certificate theorems at fixed Lemma 8.6 parameters

Source: STOC 2027 submission 1694, Proposition 8.5 (printed p.67), Lemma 8.11
(printed p.72), Appendix A.4.1–A.4.2 and Lemma A.25 (printed p.230).

The hypothesis `WalkWitnessAndInertia d γ` of `Solutions/KSMainStatement.lean` is
existential in its parameters `B, ℓ, t, α_w`. Every theorem proved from it
(`certificate_probability`, `certificate_event_probability`,
`lemma8_11_from_lemma8_6`, `rationalCertificate`, `lemmaA25`) therefore hides
which `t` the certificate matrix `certQ B ℓ k t (certK₀ B t) s₀` uses. The finite
algorithm of Appendix A.4.1 computes this matrix in exact rational arithmetic,
which needs a rational `t` and a rational shift `s₀`.

This file restates each of these theorems with the suffix `_at`, from the
parametrized hypothesis `WalkWitnessAndInertiaAt d γ B ℓ t α_w` of
`Solutions/KSLemma8_6Forms.lean`. The conclusion uses the given `B, ℓ, t`; the
remaining parameters (`k`, `s₀`, `η`, `K`, `L`) stay existential. The shift is
rational, `s₀ : ℚ` with `0 < s₀ < α_w/16`, in place of the real `s₀ = α_w/16` of
`certificate_probability`. The proof of (8.13) only needs `s₀ ≤ α_w/16`: on a
good graph the planted form is at least `α_w/2 - α_w/8 - s₀ ≥ 5α_w/16 ≥ α_w/4`.
For rational `t` the row bound `certK₀ B t = |t| B + 1 + t² (B + 1)` is rational
(`certK₀_ratCast`), so every scalar input of the certificate matrix is rational.
Where the original already returns a rational `η` (`rationalCertificate`,
`lemmaA25`), so does the `_at` version.

Each `_at` theorem is followed by a corollary `<original>_of_at`, which derives
the original statement from the `_at` version through `walkWitnessAndInertia_iff`
and checks that nothing was lost. The original files are unchanged.
-/

/-! ## Proposition 8.5 at fixed parameters -/

section CertificateAt

open MeasureTheory ProbabilityTheory
open scoped BigOperators
open PurePrivacy1694.KSMain

namespace PurePrivacy1694.KSCert

variable {n : ℕ}

/-- At a rational `t`, the row bound `certK₀ B t = |t| B + 1 + t² (B + 1)` is the cast
of a rational number. -/
theorem certK₀_ratCast (B : ℕ) (q : ℚ) :
    certK₀ B (q : ℝ) = ((|q| * B + 1 + q ^ 2 * (B + 1) : ℚ) : ℝ) := by
  unfold certK₀
  push_cast
  ring

/-- Three events of probability at least `1 - a`, `1 - b`, `1 - c` meet with
probability at least `1 - (a + b + c)`. -/
private theorem inter_three_ge' {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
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

/-- **Proposition 8.5, equation (8.13), at fixed Lemma 8.6 parameters**: the
certificate matrix `certQ B ℓ k t (certK₀ B t) s₀` at the given `B, ℓ, t` and a
rational shift `s₀`, which for rational `t` has rational scalar inputs
(`certK₀ B t = |t| B + 1 + t² (B + 1)` is then rational), has positive index at most
one and planted form at least `η n` with probability at least `1 - ε` for all large
even `n`. -/
theorem certificate_probability_at {d γ : ℝ} (hd : 0 < d) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (B ℓ : ℕ) (t αw : ℝ) (_hℓ : 1 ≤ ℓ) (ht1 : 1 / (d * γ) < t)
    (_ht2 : t < 1 / Real.sqrt d) (hαw : 0 < αw)
    (h86 : WalkWitnessAndInertiaAt d γ B ℓ t αw) :
    ∃ (k : ℕ) (s₀ : ℚ) (η : ℝ), 1 ≤ k ∧ 0 < η ∧ 0 ≤ s₀ ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
        ∀ x : Label n, PurePrivacy1694.KSMain.Balanced x →
          1 - ε ≤ (sbmMeasure d γ x).real
            {G | PosIndexLE (certQ B ℓ k t (certK₀ B t) (s₀ : ℝ) G) 1 ∧
              η ≤ (1 / (n : ℝ)) *
                signQuadForm (certQ B ℓ k t (certK₀ B t) (s₀ : ℝ) G) x} := by
  obtain ⟨hrand, hinertia⟩ := h86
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
  -- a rational shift `0 < s₀ < α_w / 16`
  obtain ⟨s₀, hs₀0, hs₀1⟩ := exists_rat_btwn (by positivity : (0 : ℝ) < αw / 16)
  refine ⟨k, s₀, αw / 4, hk, by positivity, by exact_mod_cast hs₀0.le, ?_⟩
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
  have hinter := inter_three_ge' (sbmMeasure d γ x) (hmeas _) (hmeas _) (hmeas _) h1 h2 h3
  refine le_trans ?_ (hinter.trans (measureReal_mono ?_ (measure_ne_top _ _)))
  · linarith
  · rintro G ⟨⟨hG1, hG2⟩, hG3⟩
    obtain ⟨hp, hs⟩ := hgood (s₀ : ℝ) _ hs₀0.le n hnpos G x hG1 hG2 hG3
    refine ⟨hp, ?_⟩
    rw [hδsq] at hs
    linarith

/-- `certificate_probability`, recovered from `certificate_probability_at`. -/
theorem certificate_probability_of_at {d γ : ℝ} (hd : 0 < d) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (h86 : WalkWitnessAndInertia d γ) :
    ∃ (B ℓ k : ℕ) (t s₀ η : ℝ), 1 ≤ k ∧ 0 < η ∧ 0 ≤ s₀ ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
        ∀ x : Label n, PurePrivacy1694.KSMain.Balanced x →
          1 - ε ≤ (sbmMeasure d γ x).real
            {G | PosIndexLE (certQ B ℓ k t (certK₀ B t) s₀ G) 1 ∧
              η ≤ (1 / (n : ℝ)) * signQuadForm (certQ B ℓ k t (certK₀ B t) s₀ G) x} := by
  obtain ⟨B, ℓ, t, αw, hℓ, ht1, ht2, hαw, h⟩ := (walkWitnessAndInertia_iff d γ).mp h86
  obtain ⟨k, s₀, η, hk, hη, hs₀, hprob⟩ :=
    certificate_probability_at hd hγ0 hγ1 B ℓ t αw hℓ ht1 ht2 hαw h
  exact ⟨B, ℓ, k, t, s₀, η, hk, hη, by exact_mod_cast hs₀, hprob⟩

/-- The sign of `labelOfSigns z` at a vertex is the real sign `z i`. -/
private theorem sign_labelOfSigns' (z : Fin n → ℝ) (hz : ∀ i, z i = 1 ∨ z i = -1)
    (i : Fin n) : sign (labelOfSigns z i) = z i := by
  unfold labelOfSigns sign
  rcases hz i with h | h
  · simp [h]
  · rw [h]
    norm_num

/-- The planted quadratic form at `z / √n` is `1 / n` times the sign quadratic form. -/
private theorem inner_normalizedPlanted' (z : Fin n → ℝ) (hz : ∀ i, z i = 1 ∨ z i = -1)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    inner ℝ (KS1694Rounding.normalizedPlanted z)
        (Q.toEuclideanLin (KS1694Rounding.normalizedPlanted z)) =
      (1 / (n : ℝ)) * signQuadForm Q (labelOfSigns z) := by
  have hv : (fun i => KS1694Rounding.normalizedPlanted z i) = fun i => z i / Real.sqrt n := rfl
  have hsq : (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  rw [KS1694SDP.euclidean_quadratic_eq_dot, hv]
  unfold signQuadForm
  simp only [dotProduct, Matrix.mulVec, sign_labelOfSigns' z hz]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc z i / Real.sqrt n * (Q i j * (z j / Real.sqrt n))
      = (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ * (z i * Q i j * z j) := by ring
    _ = 1 / (n : ℝ) * (z i * Q i j * z j) := by rw [hsq, one_div]

/-- **Proposition 8.5, equation (8.13), in the form of `certificateEvent`, at fixed
Lemma 8.6 parameters**: the event holds for `certQBits B ℓ k t (certK₀ B t) s₀` at the
given `B, ℓ, t` and a rational shift `s₀`, which for rational `t` has rational scalar
inputs (`certK₀ B t = |t| B + 1 + t² (B + 1)` is then rational). -/
theorem certificate_event_probability_at {d γ : ℝ} (hd : 0 < d) (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (B ℓ : ℕ) (t αw : ℝ) (hℓ : 1 ≤ ℓ) (ht1 : 1 / (d * γ) < t)
    (ht2 : t < 1 / Real.sqrt d) (hαw : 0 < αw)
    (h86 : WalkWitnessAndInertiaAt d γ B ℓ t αw) :
    ∃ (k : ℕ) (s₀ : ℚ) (η : ℝ), 1 ≤ k ∧ 0 < η ∧ 0 ≤ s₀ ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (n : ℕ) (hn : 2 ≤ n), N ≤ n → Even n →
        ∀ (z : Fin n → ℝ) (hz : ∀ i, z i = 1 ∨ z i = -1), ∑ i, z i = 0 →
        ∀ (hsize : d * (1 + γ) ≤ n)
          (hQ : ∀ ω : KS1694Graph.GraphBits n,
            (certQBits B ℓ k t (certK₀ B t) (s₀ : ℝ) ω).IsHermitian),
          1 - ε ≤ (KS1694Graph.sbmLaw (by omega : 0 < n) d γ hd.le ⟨hγ0.le, hγ1⟩ z hz hsize).real
            (KS1694ActualUsefulGraph.certificateEvent hn η
              (certQBits B ℓ k t (certK₀ B t) (s₀ : ℝ)) hQ
              (KS1694Rounding.normalizedPlanted z)) := by
  obtain ⟨k, s₀, η, hk, hη, hs₀, hprob⟩ :=
    certificate_probability_at hd hγ0 hγ1 B ℓ t αw hℓ ht1 ht2 hαw h86
  refine ⟨k, s₀, η, hk, hη, hs₀, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := hprob ε hε
  refine ⟨N, ?_⟩
  intro n hn hNn hneven z hz hsum hsize hQ
  -- Instance search does not see through the proof term `⟨hγ0.le, hγ1⟩`.
  have : IsProbabilityMeasure
      (KS1694Graph.sbmLaw (by omega : 0 < n) d γ hd.le ⟨hγ0.le, hγ1⟩ z hz hsize) :=
    KS1694Graph.sbmLaw_probability _ d γ _ _ z hz hsize
  have hbal : PurePrivacy1694.KSMain.Balanced (labelOfSigns z) := by
    unfold PurePrivacy1694.KSMain.Balanced
    simp only [sign_labelOfSigns' z hz]
    exact hsum
  have h := hN n hNn hneven (labelOfSigns z) hbal
  rw [← sbmLaw_map_graphOfBits (by omega : 0 < n) d γ hd.le ⟨hγ0.le, hγ1⟩ z hz hsize,
    map_measureReal_apply (measurable_of_finite _) (Set.toFinite _).measurableSet] at h
  refine h.trans (measureReal_mono ?_ (measure_ne_top _ _))
  rintro ω ⟨hpos, hquad⟩
  refine And.intro (eigenvalues₀_one_nonpos hn (hQ ω) hpos) ?_
  rw [inner_normalizedPlanted' z hz]
  exact hquad

/-- `certificate_event_probability`, recovered from `certificate_event_probability_at`. -/
theorem certificate_event_probability_of_at {d γ : ℝ} (hd : 0 < d) (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (h86 : WalkWitnessAndInertia d γ) :
    ∃ (B ℓ k : ℕ) (t s₀ η : ℝ), 1 ≤ k ∧ 0 < η ∧ 0 ≤ s₀ ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (n : ℕ) (hn : 2 ≤ n), N ≤ n → Even n →
        ∀ (z : Fin n → ℝ) (hz : ∀ i, z i = 1 ∨ z i = -1), ∑ i, z i = 0 →
        ∀ (hsize : d * (1 + γ) ≤ n)
          (hQ : ∀ ω : KS1694Graph.GraphBits n,
            (certQBits B ℓ k t (certK₀ B t) s₀ ω).IsHermitian),
          1 - ε ≤ (KS1694Graph.sbmLaw (by omega : 0 < n) d γ hd.le ⟨hγ0.le, hγ1⟩ z hz hsize).real
            (KS1694ActualUsefulGraph.certificateEvent hn η
              (certQBits B ℓ k t (certK₀ B t) s₀) hQ (KS1694Rounding.normalizedPlanted z)) := by
  obtain ⟨B, ℓ, t, αw, hℓ, ht1, ht2, hαw, h⟩ := (walkWitnessAndInertia_iff d γ).mp h86
  obtain ⟨k, s₀, η, hk, hη, hs₀, hprob⟩ :=
    certificate_event_probability_at hd hγ0 hγ1 B ℓ t αw hℓ ht1 ht2 hαw h
  exact ⟨B, ℓ, k, t, s₀, η, hk, hη, by exact_mod_cast hs₀, hprob⟩

end PurePrivacy1694.KSCert

/-! ## Lemma 8.11 at fixed parameters -/

namespace KS1694ActualUsefulGraph

open scoped Matrix RealInnerProductSpace
open PurePrivacy1694KSScoreSensitivity KS1694SDPGeometry KS1694SDPExistence

/-- **Lemma 8.11 from Lemma 8.6, at fixed Lemma 8.6 parameters**: the useful-graph event
of Lemma 8.11 holds for the certificate matrix `certQBits B ℓ k t (certK₀ B t) s₀` at
the given `B, ℓ, t`, with `K₀ = certK₀ B t` fixed and a rational shift `s₀`, so that for
rational `t` the matrix has rational scalar inputs (`certK₀ B t = |t| B + 1 + t² (B + 1)`
is then rational). -/
theorem lemma8_11_from_lemma8_6_at {d γ : ℝ} (hd : 0 < d) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (B ℓ : ℕ) (t αw : ℝ) (hℓ : 1 ≤ ℓ) (ht1 : 1 / (d * γ) < t)
    (ht2 : t < 1 / Real.sqrt d) (hαw : 0 < αw)
    (h86 : PurePrivacy1694.KSMain.WalkWitnessAndInertiaAt d γ B ℓ t αw) :
    ∃ (k : ℕ) (s₀ : ℚ) (η K L : ℝ), 0 < η ∧ 0 < K ∧ 0 < L ∧
      (∀ n : ℕ,
        (∀ (ω : KS1694Graph.GraphBits n) (i : Fin n),
          ∑ j, |PurePrivacy1694.KSCert.certQBits B ℓ k t
            (PurePrivacy1694.KSCert.certK₀ B t) (s₀ : ℝ) ω i j| ≤ K) ∧
        (∀ (i : Fin (n.choose 2)) (ω ω' : KS1694Graph.GraphBits n),
          (∀ j, j ≠ i → ω j = ω' j) →
          entrywiseL1 (PurePrivacy1694.KSCert.certQBits B ℓ k t
              (PurePrivacy1694.KSCert.certK₀ B t) (s₀ : ℝ) ω -
            PurePrivacy1694.KSCert.certQBits B ℓ k t
              (PurePrivacy1694.KSCert.certK₀ B t) (s₀ : ℝ) ω') ≤ L)) ∧
      ∀ (ν ρ : ℝ), 0 < ν → 0 < ρ → ρ ^ 2 = η / (2 * K) →
        ∃ N : ℕ, ∀ (n : ℕ) (hn : 2 ≤ n), N ≤ n → Even n →
          1 / (n : ℝ) ≤ 1 - ν → 1 / (n : ℝ) ≤ ρ ^ 2 / 8 →
          ∀ (z : Fin n → ℝ) (hz : ∀ i, z i = 1 ∨ z i = -1), ∑ i, z i = 0 →
          ∀ (hsize : d * (1 + γ) ≤ n),
            1 - 2 * Real.exp (-KS1694UsefulGraph.sourceRate d ((2 + 4 * K / η) * L) η ν ρ * n) ≤
              (KS1694Graph.sbmLaw (by omega : 0 < n) d γ hd.le ⟨hγ0.le, hγ1⟩ z hz hsize).real
                {G | η * ν / 8 ≤
                    value (2 + 4 * K / η) η (PurePrivacy1694.KSCert.certQBits B ℓ k t
                      (PurePrivacy1694.KSCert.certK₀ B t) (s₀ : ℝ) G) -
                      cappedValue (2 + 4 * K / η) ν η
                        (PurePrivacy1694.KSCert.certQBits B ℓ k t
                          (PurePrivacy1694.KSCert.certK₀ B t) (s₀ : ℝ) G) ∧
                  (∀ X ∈ feasibleSet (2 + 4 * K / η),
                    penalizedScore η (PurePrivacy1694.KSCert.certQBits B ℓ k t
                        (PurePrivacy1694.KSCert.certK₀ B t) (s₀ : ℝ) G) X =
                        value (2 + 4 * K / η) η
                          (PurePrivacy1694.KSCert.certQBits B ℓ k t
                            (PurePrivacy1694.KSCert.certK₀ B t) (s₀ : ℝ) G) →
                      ρ ^ 2 / 8 < ⟪KS1694Rounding.normalizedPlanted z,
                        X.toEuclideanLin (KS1694Rounding.normalizedPlanted z)⟫) ∧
                  (η * ν / 16) * n / (2 * ((2 + 4 * K / η) * L)) ≤
                    depth (2 + 4 * K / η) ν η L
                      (PurePrivacy1694.KSCert.certQBits B ℓ k t
                        (PurePrivacy1694.KSCert.certK₀ B t) (s₀ : ℝ) G)} := by
  obtain ⟨k, s₀, η, hk, hη, _hs₀, hprob⟩ :=
    PurePrivacy1694.KSCert.certificate_event_probability_at hd hγ0 hγ1 B ℓ t αw hℓ ht1 ht2
      hαw h86
  obtain ⟨K, L, hK, hL, hbounds, h811⟩ :=
    lemma8_11_sbm_certQ B ℓ k t (PurePrivacy1694.KSCert.certK₀ B t) (s₀ : ℝ)
      (PurePrivacy1694.KSCert.certK₀_pos B t) hk
  refine ⟨k, s₀, η, K, L, hη, hK, hL, hbounds, ?_⟩
  intro ν ρ hν hρ hρeq
  obtain ⟨N, hN⟩ := hprob (1 / 2) (by norm_num)
  refine ⟨N, ?_⟩
  intro n hn hNn hneven hνsize hρsize z hz hsum hsize
  have hQ : ∀ ω : KS1694Graph.GraphBits n,
      (PurePrivacy1694.KSCert.certQBits B ℓ k t
        (PurePrivacy1694.KSCert.certK₀ B t) (s₀ : ℝ) ω).IsHermitian := by
    intro ω
    have hs := PurePrivacy1694.KSCert.certQ_isSymm B ℓ k t
      (PurePrivacy1694.KSCert.certK₀ B t) (s₀ : ℝ) (PurePrivacy1694.KSCert.graphOfBits ω)
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hs
  have hcert := hN n hn hNn hneven z hz hsum hsize hQ
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf] at hcert
  exact h811 n hn d γ η ν ρ hd ⟨hγ0.le, hγ1⟩ hη hν hρ hρeq hνsize hρsize z hz hsize hQ hcert

/-- `lemma8_11_from_lemma8_6`, recovered from `lemma8_11_from_lemma8_6_at`. -/
theorem lemma8_11_from_lemma8_6_of_at {d γ : ℝ} (hd : 0 < d) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (h86 : PurePrivacy1694.KSMain.WalkWitnessAndInertia d γ) :
    ∃ (B ℓ k : ℕ) (t K₀ s₀ η K L : ℝ), 0 < η ∧ 0 < K ∧ 0 < L ∧
      (∀ n : ℕ,
        (∀ (ω : KS1694Graph.GraphBits n) (i : Fin n),
          ∑ j, |PurePrivacy1694.KSCert.certQBits B ℓ k t K₀ s₀ ω i j| ≤ K) ∧
        (∀ (i : Fin (n.choose 2)) (ω ω' : KS1694Graph.GraphBits n),
          (∀ j, j ≠ i → ω j = ω' j) →
          entrywiseL1 (PurePrivacy1694.KSCert.certQBits B ℓ k t K₀ s₀ ω -
            PurePrivacy1694.KSCert.certQBits B ℓ k t K₀ s₀ ω') ≤ L)) ∧
      ∀ (ν ρ : ℝ), 0 < ν → 0 < ρ → ρ ^ 2 = η / (2 * K) →
        ∃ N : ℕ, ∀ (n : ℕ) (hn : 2 ≤ n), N ≤ n → Even n →
          1 / (n : ℝ) ≤ 1 - ν → 1 / (n : ℝ) ≤ ρ ^ 2 / 8 →
          ∀ (z : Fin n → ℝ) (hz : ∀ i, z i = 1 ∨ z i = -1), ∑ i, z i = 0 →
          ∀ (hsize : d * (1 + γ) ≤ n),
            1 - 2 * Real.exp (-KS1694UsefulGraph.sourceRate d ((2 + 4 * K / η) * L) η ν ρ * n) ≤
              (KS1694Graph.sbmLaw (by omega : 0 < n) d γ hd.le ⟨hγ0.le, hγ1⟩ z hz hsize).real
                {G | η * ν / 8 ≤
                    value (2 + 4 * K / η) η (PurePrivacy1694.KSCert.certQBits B ℓ k t K₀ s₀ G) -
                      cappedValue (2 + 4 * K / η) ν η
                        (PurePrivacy1694.KSCert.certQBits B ℓ k t K₀ s₀ G) ∧
                  (∀ X ∈ feasibleSet (2 + 4 * K / η),
                    penalizedScore η (PurePrivacy1694.KSCert.certQBits B ℓ k t K₀ s₀ G) X =
                        value (2 + 4 * K / η) η
                          (PurePrivacy1694.KSCert.certQBits B ℓ k t K₀ s₀ G) →
                      ρ ^ 2 / 8 < ⟪KS1694Rounding.normalizedPlanted z,
                        X.toEuclideanLin (KS1694Rounding.normalizedPlanted z)⟫) ∧
                  (η * ν / 16) * n / (2 * ((2 + 4 * K / η) * L)) ≤
                    depth (2 + 4 * K / η) ν η L
                      (PurePrivacy1694.KSCert.certQBits B ℓ k t K₀ s₀ G)} := by
  obtain ⟨B, ℓ, t, αw, hℓ, ht1, ht2, hαw, h⟩ :=
    (PurePrivacy1694.KSMain.walkWitnessAndInertia_iff d γ).mp h86
  obtain ⟨k, s₀, η, K, L, hη, hK, hL, hbounds, h811⟩ :=
    lemma8_11_from_lemma8_6_at hd hγ0 hγ1 B ℓ t αw hℓ ht1 ht2 hαw h
  exact ⟨B, ℓ, k, t, PurePrivacy1694.KSCert.certK₀ B t, s₀, η, K, L, hη, hK, hL, hbounds,
    h811⟩

end KS1694ActualUsefulGraph

end CertificateAt

/-! ## Rational certificate and Lemma A.25 at fixed parameters -/

section GlueAt

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix RealInnerProductSpace
open PurePrivacy1694KSScoreSensitivity PurePrivacy1694KSCertifiedDepth KS1694ActualUsefulGraph

namespace PurePrivacy1694.KSGlue

/-- **Proposition 8.5 with rational bounds (A.4.1–A.4.2), at fixed Lemma 8.6
parameters**: the certificate matrix `certQBits B ℓ k t (certK₀ B t) s₀` at the given
`B, ℓ, t` and a rational shift `s₀`, which for rational `t` has rational scalar inputs
(`certK₀ B t = |t| B + 1 + t² (B + 1)` is then rational), has rational row bound `K`,
rational edge bound `L` and a rational planted lower bound `η ≤ K` on an event of
probability tending to one. -/
theorem rationalCertificate_at {d γ : ℝ} (hd : 0 < d) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (B ℓ : ℕ) (t αw : ℝ) (hℓ : 1 ≤ ℓ) (ht1 : 1 / (d * γ) < t)
    (ht2 : t < 1 / Real.sqrt d) (hαw : 0 < αw)
    (h86 : KSMain.WalkWitnessAndInertiaAt d γ B ℓ t αw) :
    ∃ (k : ℕ) (s₀ K L η : ℚ), 1 ≤ k ∧ 0 < η ∧ η ≤ K ∧ 0 < L ∧
      (∀ (n : ℕ) (ω : KS1694Graph.GraphBits n) (i : Fin n),
        ∑ j, |KSCert.certQBits B ℓ k t (KSCert.certK₀ B t) (s₀ : ℝ) ω i j| ≤ (K : ℝ)) ∧
      (∀ (n : ℕ) (i : Fin (n.choose 2)) (ω ω' : KS1694Graph.GraphBits n),
        (∀ j, j ≠ i → ω j = ω' j) →
        entrywiseL1 (KSCert.certQBits B ℓ k t (KSCert.certK₀ B t) (s₀ : ℝ) ω -
          KSCert.certQBits B ℓ k t (KSCert.certK₀ B t) (s₀ : ℝ) ω') ≤ (L : ℝ)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (n : ℕ) (hn : 2 ≤ n), N ≤ n → Even n →
        ∀ (z : Fin n → ℝ) (hz : ∀ i, z i = 1 ∨ z i = -1), ∑ i, z i = 0 →
        ∀ (hsize : d * (1 + γ) ≤ n)
          (hQ : ∀ ω : KS1694Graph.GraphBits n,
            (KSCert.certQBits B ℓ k t (KSCert.certK₀ B t) (s₀ : ℝ) ω).IsHermitian),
          1 - ε ≤ (KS1694Graph.sbmLaw (by omega : 0 < n) d γ hd.le ⟨hγ0.le, hγ1⟩ z hz hsize).real
            (certificateEvent hn (η : ℝ)
              (KSCert.certQBits B ℓ k t (KSCert.certK₀ B t) (s₀ : ℝ)) hQ
              (KS1694Rounding.normalizedPlanted z)) := by
  obtain ⟨k, s₀, η₀, hk, hη₀, _hs₀, hprob⟩ :=
    KSCert.certificate_event_probability_at hd hγ0 hγ1 B ℓ t αw hℓ ht1 ht2 hαw h86
  obtain ⟨K₁, L₁, hK₁, hL₁, hb⟩ :=
    KSCert.certQ_bits_bounds B ℓ k t (KSCert.certK₀ B t) (s₀ : ℝ) (KSCert.certK₀_pos B t) hk
  obtain ⟨K, hK⟩ := exists_rat_gt K₁
  obtain ⟨L, hL⟩ := exists_rat_gt L₁
  obtain ⟨η, hη0, hη1⟩ := exists_rat_btwn (lt_min hη₀ hK₁)
  have hηη₀ : (η : ℝ) ≤ η₀ := hη1.le.trans (min_le_left _ _)
  have hηK : (η : ℝ) ≤ K := (hη1.le.trans (min_le_right _ _)).trans hK.le
  have hL0 : (0 : ℝ) < L := hL₁.trans hL
  refine ⟨k, s₀, K, L, η, hk, by exact_mod_cast hη0, by exact_mod_cast hηK,
    by exact_mod_cast hL0, fun n ω i => ((hb n).2.1 ω i).trans hK.le,
    fun n i ω ω' h => ((hb n).2.2 i ω ω' h).trans hL.le, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := hprob ε hε
  refine ⟨N, fun n hn hNn hev z hz hsum hsize hQ => ?_⟩
  have : IsProbabilityMeasure
      (KS1694Graph.sbmLaw (by omega : 0 < n) d γ hd.le ⟨hγ0.le, hγ1⟩ z hz hsize) :=
    KS1694Graph.sbmLaw_probability _ d γ _ _ z hz hsize
  refine (hN n hn hNn hev z hz hsum hsize hQ).trans (measureReal_mono ?_ (measure_ne_top _ _))
  rintro ω ⟨heig, hquad⟩
  exact ⟨heig, hηη₀.trans hquad⟩

/-- `rationalCertificate`, recovered from `rationalCertificate_at`. -/
theorem rationalCertificate_of_at {d γ : ℝ} (hd : 0 < d) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (h86 : KSMain.WalkWitnessAndInertia d γ) :
    ∃ (B ℓ k : ℕ) (t s₀ : ℝ) (K L η : ℚ), 1 ≤ k ∧ 0 < η ∧ η ≤ K ∧ 0 < L ∧
      (∀ (n : ℕ) (ω : KS1694Graph.GraphBits n) (i : Fin n),
        ∑ j, |KSCert.certQBits B ℓ k t (KSCert.certK₀ B t) s₀ ω i j| ≤ (K : ℝ)) ∧
      (∀ (n : ℕ) (i : Fin (n.choose 2)) (ω ω' : KS1694Graph.GraphBits n),
        (∀ j, j ≠ i → ω j = ω' j) →
        entrywiseL1 (KSCert.certQBits B ℓ k t (KSCert.certK₀ B t) s₀ ω -
          KSCert.certQBits B ℓ k t (KSCert.certK₀ B t) s₀ ω') ≤ (L : ℝ)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (n : ℕ) (hn : 2 ≤ n), N ≤ n → Even n →
        ∀ (z : Fin n → ℝ) (hz : ∀ i, z i = 1 ∨ z i = -1), ∑ i, z i = 0 →
        ∀ (hsize : d * (1 + γ) ≤ n)
          (hQ : ∀ ω : KS1694Graph.GraphBits n,
            (KSCert.certQBits B ℓ k t (KSCert.certK₀ B t) s₀ ω).IsHermitian),
          1 - ε ≤ (KS1694Graph.sbmLaw (by omega : 0 < n) d γ hd.le ⟨hγ0.le, hγ1⟩ z hz hsize).real
            (certificateEvent hn (η : ℝ) (KSCert.certQBits B ℓ k t (KSCert.certK₀ B t) s₀) hQ
              (KS1694Rounding.normalizedPlanted z)) := by
  obtain ⟨B, ℓ, t, αw, hℓ, ht1, ht2, hαw, h⟩ := (KSMain.walkWitnessAndInertia_iff d γ).mp h86
  obtain ⟨k, s₀, K, L, η, hk, hη, hηK, hL, hrow, hedge, hcert⟩ :=
    rationalCertificate_at hd hγ0 hγ1 B ℓ t αw hℓ ht1 ht2 hαw h
  exact ⟨B, ℓ, k, t, s₀, K, L, η, hk, hη, hηK, hL, hrow, hedge, hcert⟩

/-- **Lemma A.25 for the actual certificate, at fixed Lemma 8.6 parameters**: all four
assertions of `lemmaA25` hold for the certificate matrix `certQ B ℓ k t (certK₀ B t) s₀`
at the given `B, ℓ, t`, with a rational shift `s₀` and rational bounds `K, L, η`, so that
for rational `t` the matrix has rational scalar inputs (`certK₀ B t = |t| B + 1 +
t² (B + 1)` is then rational). -/
theorem lemmaA25_at {d γ : ℝ} (hd : 0 < d) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (B ℓ : ℕ) (t αw : ℝ) (hℓ : 1 ≤ ℓ) (ht1 : 1 / (d * γ) < t)
    (ht2 : t < 1 / Real.sqrt d) (hαw : 0 < αw)
    (h86 : KSMain.WalkWitnessAndInertiaAt d γ B ℓ t αw) :
    ∃ (k : ℕ) (s₀ K L η : ℚ), 0 < η ∧ η ≤ K ∧ 0 < L ∧
      (∀ (n : ℕ) (G : KSMain.Graph n) (i : Fin n),
        ∑ j, |KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G i j| ≤ (K : ℝ)) ∧
      (∀ (n : ℕ) (G G' : KSMain.Graph n), KSMain.EdgeAdjacent G G' →
        entrywiseL1 (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G -
          KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G') ≤ (L : ℝ)) ∧
      ∀ ν : ℚ, 0 < ν → ν < 1 →
        (∀ (n : ℕ) (G G' : KSMain.Graph n), KSMain.EdgeAdjacent G G' →
          ∀ a b c e : ℚ,
            CertifiedLower
              (value (ksGamma K η : ℝ) η (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G)) a
              (certificateTolerance n (ksGamma K η * L) (ksMargin η ν)) →
            CertifiedLower
              (cappedValue (ksGamma K η : ℝ) ν η (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G))
              b (certificateTolerance n (ksGamma K η * L) (ksMargin η ν)) →
            CertifiedLower
              (value (ksGamma K η : ℝ) η (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G')) c
              (certificateTolerance n (ksGamma K η * L) (ksMargin η ν)) →
            CertifiedLower
              (cappedValue (ksGamma K η : ℝ) ν η (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G'))
              e (certificateTolerance n (ksGamma K η * L) (ksMargin η ν)) →
            |numericalDepth n (ksGamma K η * L) (ksMargin η ν) a b -
              numericalDepth n (ksGamma K η * L) (ksMargin η ν) c e| ≤ 1) ∧
        (∀ (n : ℕ) (G : KSMain.Graph n) (a b : ℚ),
            CertifiedLower
              (value (ksGamma K η : ℝ) η (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G)) a
              (certificateTolerance n (ksGamma K η * L) (ksMargin η ν)) →
            CertifiedLower
              (cappedValue (ksGamma K η : ℝ) ν η (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G))
              b (certificateTolerance n (ksGamma K η * L) (ksMargin η ν)) →
            0 < numericalDepth n (ksGamma K η * L) (ksMargin η ν) a b →
            (ksMargin η ν : ℝ) <
              value (ksGamma K η : ℝ) η (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G) -
                cappedValue (ksGamma K η : ℝ) ν η
                  (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G)) ∧
        (∀ (n : ℕ) (G : KSMain.Graph n) (a b : ℚ), 0 < n →
            4 * (ksGamma K η * L) / ksMargin η ν ≤ (n : ℚ) →
            CertifiedLower
              (value (ksGamma K η : ℝ) η (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G)) a
              (certificateTolerance n (ksGamma K η * L) (ksMargin η ν)) →
            CertifiedLower
              (cappedValue (ksGamma K η : ℝ) ν η (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G))
              b (certificateTolerance n (ksGamma K η * L) (ksMargin η ν)) →
            2 * (ksMargin η ν : ℝ) ≤
              value (ksGamma K η : ℝ) η (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G) -
                cappedValue (ksGamma K η : ℝ) ν η
                  (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G) →
            ksMargin η ν * n / (8 * (ksGamma K η * L)) ≤
              numericalDepth n (ksGamma K η * L) (ksMargin η ν) a b) ∧
        (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
          ∀ x : KSMain.Label n, KSMain.Balanced x → d * (1 + γ) ≤ n →
            1 - 2 * Real.exp (-c * n) ≤
              KSMain.eventProb (KSMain.sbmLaw d γ x)
                {G | 2 * (ksMargin η ν : ℝ) ≤
                    value (ksGamma K η : ℝ) η (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G) -
                      cappedValue (ksGamma K η : ℝ) ν η
                        (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G) ∧
                  ∀ X ∈ feasibleSet (ksGamma K η : ℝ),
                    penalizedScore η (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G) X =
                        value (ksGamma K η : ℝ) η
                          (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G) →
                      (ksSignal K η : ℝ) <
                        ⟪KS1694Rounding.normalizedPlanted (fun i => KSMain.sign (x i)),
                          X.toEuclideanLin
                            (KS1694Rounding.normalizedPlanted (fun i => KSMain.sign (x i)))⟫}) := by
  obtain ⟨k, s₀, K, L, η, _hk, hη, hηK, hL, hrow, hedge, hcert⟩ :=
    rationalCertificate_at hd hγ0 hγ1 B ℓ t αw hℓ ht1 ht2 hαw h86
  have hΓ : 0 < ksGamma K η := by
    unfold ksGamma
    have : 0 < K := hη.trans_le hηK
    positivity
  have hrowG : ∀ (n : ℕ) (G : KSMain.Graph n) (i : Fin n),
      ∑ j, |KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G i j| ≤ (K : ℝ) := by
    intro n G i
    have h := hrow n (bitsOfGraph G) i
    unfold KSCert.certQBits at h
    rwa [graphOfBits_bitsOfGraph] at h
  have hedgeG : ∀ (n : ℕ) (G G' : KSMain.Graph n), KSMain.EdgeAdjacent G G' →
      entrywiseL1 (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G -
        KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G') ≤ (L : ℝ) :=
    fun n G G' hadj => entrywiseL1_le_of_edgeAdjacent
      (fun G => KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G) L
      (fun i ω ω' hω => hedge n i ω ω' hω) hadj
  refine ⟨k, s₀, K, L, η, hη, hηK, hL, hrowG, hedgeG,
    fun ν hν0 hν1 => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro n G G' hadj a b c e ha hb hc he
    exact numericalDepth_sensitivity_of_matrices (ksGamma K η) L (ksMargin η ν) hΓ hL η ν
      _ _ (hedgeG n G G' hadj) a b c e ha hb hc he
  · intro n G a b ha hb hpos
    exact numericalDepth_certifies n _ _ a b _ _ ha hb hpos
  · intro n G a b hn hcut ha hb hdeep
    have hh : 0 < ksMargin η ν := by
      unfold ksMargin
      positivity
    exact numericalDepth_deep_margin n _ _ a b _ _ hn (mul_pos hΓ hL) hh hcut ha hb hdeep
  · exact lemmaA25_useful_event_main hd hγ0 hγ1 B ℓ k t s₀ K L η hη hηK hL hrow hedge hcert
      ν hν0 hν1

/-- `lemmaA25`, recovered from `lemmaA25_at`. -/
theorem lemmaA25_of_at {d γ : ℝ} (hd : 0 < d) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (h86 : KSMain.WalkWitnessAndInertia d γ) :
    ∃ (B ℓ k : ℕ) (t s₀ : ℝ) (K L η : ℚ), 0 < η ∧ η ≤ K ∧ 0 < L ∧
      (∀ (n : ℕ) (G : KSMain.Graph n) (i : Fin n),
        ∑ j, |KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G i j| ≤ (K : ℝ)) ∧
      (∀ (n : ℕ) (G G' : KSMain.Graph n), KSMain.EdgeAdjacent G G' →
        entrywiseL1 (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G -
          KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G') ≤ (L : ℝ)) ∧
      ∀ ν : ℚ, 0 < ν → ν < 1 →
        (∀ (n : ℕ) (G G' : KSMain.Graph n), KSMain.EdgeAdjacent G G' →
          ∀ a b c e : ℚ,
            CertifiedLower
              (value (ksGamma K η : ℝ) η (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G)) a
              (certificateTolerance n (ksGamma K η * L) (ksMargin η ν)) →
            CertifiedLower
              (cappedValue (ksGamma K η : ℝ) ν η (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G))
              b (certificateTolerance n (ksGamma K η * L) (ksMargin η ν)) →
            CertifiedLower
              (value (ksGamma K η : ℝ) η (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G')) c
              (certificateTolerance n (ksGamma K η * L) (ksMargin η ν)) →
            CertifiedLower
              (cappedValue (ksGamma K η : ℝ) ν η (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G'))
              e (certificateTolerance n (ksGamma K η * L) (ksMargin η ν)) →
            |numericalDepth n (ksGamma K η * L) (ksMargin η ν) a b -
              numericalDepth n (ksGamma K η * L) (ksMargin η ν) c e| ≤ 1) ∧
        (∀ (n : ℕ) (G : KSMain.Graph n) (a b : ℚ),
            CertifiedLower
              (value (ksGamma K η : ℝ) η (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G)) a
              (certificateTolerance n (ksGamma K η * L) (ksMargin η ν)) →
            CertifiedLower
              (cappedValue (ksGamma K η : ℝ) ν η (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G))
              b (certificateTolerance n (ksGamma K η * L) (ksMargin η ν)) →
            0 < numericalDepth n (ksGamma K η * L) (ksMargin η ν) a b →
            (ksMargin η ν : ℝ) <
              value (ksGamma K η : ℝ) η (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G) -
                cappedValue (ksGamma K η : ℝ) ν η
                  (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G)) ∧
        (∀ (n : ℕ) (G : KSMain.Graph n) (a b : ℚ), 0 < n →
            4 * (ksGamma K η * L) / ksMargin η ν ≤ (n : ℚ) →
            CertifiedLower
              (value (ksGamma K η : ℝ) η (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G)) a
              (certificateTolerance n (ksGamma K η * L) (ksMargin η ν)) →
            CertifiedLower
              (cappedValue (ksGamma K η : ℝ) ν η (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G))
              b (certificateTolerance n (ksGamma K η * L) (ksMargin η ν)) →
            2 * (ksMargin η ν : ℝ) ≤
              value (ksGamma K η : ℝ) η (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G) -
                cappedValue (ksGamma K η : ℝ) ν η
                  (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G) →
            ksMargin η ν * n / (8 * (ksGamma K η * L)) ≤
              numericalDepth n (ksGamma K η * L) (ksMargin η ν) a b) ∧
        (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
          ∀ x : KSMain.Label n, KSMain.Balanced x → d * (1 + γ) ≤ n →
            1 - 2 * Real.exp (-c * n) ≤
              KSMain.eventProb (KSMain.sbmLaw d γ x)
                {G | 2 * (ksMargin η ν : ℝ) ≤
                    value (ksGamma K η : ℝ) η (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G) -
                      cappedValue (ksGamma K η : ℝ) ν η
                        (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G) ∧
                  ∀ X ∈ feasibleSet (ksGamma K η : ℝ),
                    penalizedScore η (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G) X =
                        value (ksGamma K η : ℝ) η
                          (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G) →
                      (ksSignal K η : ℝ) <
                        ⟪KS1694Rounding.normalizedPlanted (fun i => KSMain.sign (x i)),
                          X.toEuclideanLin
                            (KS1694Rounding.normalizedPlanted (fun i => KSMain.sign (x i)))⟫}) := by
  obtain ⟨B, ℓ, t, αw, hℓ, ht1, ht2, hαw, h⟩ := (KSMain.walkWitnessAndInertia_iff d γ).mp h86
  obtain ⟨k, s₀, K, L, η, hη, hηK, hL, hrow, hedge, hA25⟩ :=
    lemmaA25_at hd hγ0 hγ1 B ℓ t αw hℓ ht1 ht2 hαw h
  exact ⟨B, ℓ, k, t, s₀, K, L, η, hη, hηK, hL, hrow, hedge, hA25⟩

end PurePrivacy1694.KSGlue

end GlueAt
