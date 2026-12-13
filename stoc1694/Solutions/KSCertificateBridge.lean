import Solutions.KSCertificateProbability

set_option autoImplicit false

/-!
# Proposition 8.5 on the bit representation, and Lemma 8.11 from Lemma 8.6

Source: STOC 2027 submission 1694, Proposition 8.5 (printed p.67) and
Lemma 8.11 (printed p.72).

`Solutions/KSCertificateProbability.lean` proves the certificate probability
(8.13) for the SBM measure of the main statement, on `Graph n = Edge n → Bool`
with Boolean labels. `Solutions/KSCertificate.lean` states Lemma 8.11 for the
library law `KS1694Graph.sbmLaw` on `Fin (n.choose 2) → Bool` with real signs,
and leaves the certificate probability as a hypothesis. This file identifies
the two laws and discharges that hypothesis.

* `sbmLaw_map_graphOfBits`: the image of the library law under `graphOfBits`
  is the SBM measure of the main statement at the labelling `labelOfSigns z`.
* `certificate_event_probability`: equation (8.13) for the library law, in the
  form of `KS1694ActualUsefulGraph.certificateEvent`.
* `KS1694ActualUsefulGraph.lemma8_11_from_lemma8_6`: Lemma 8.11 for the actual
  certificate matrix, with Lemma 8.6 as the only hypothesis about the graph.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators
open PurePrivacy1694.KSMain

namespace PurePrivacy1694.KSCert

variable {n : ℕ}

/-- The Boolean labelling with the given real signs: `true` exactly where `z i = 1`. -/
noncomputable def labelOfSigns (z : Fin n → ℝ) : Label n := fun i => decide (z i = 1)

/-- The sign of `labelOfSigns z` at a vertex is the real sign `z i`. -/
private theorem sign_labelOfSigns (z : Fin n → ℝ) (hz : ∀ i, z i = 1 ∨ z i = -1) (i : Fin n) :
    sign (labelOfSigns z i) = z i := by
  unfold labelOfSigns sign
  rcases hz i with h | h
  · simp [h]
  · rw [h]
    norm_num

/-- The library edge parameter is the clipped edge probability of the main statement. -/
private theorem edgeParameter_eq_edgeProb (hn : 0 < n) (d γ : ℝ) (hd : 0 ≤ d)
    (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (z : Fin n → ℝ) (hz : ∀ i, z i = 1 ∨ z i = -1)
    (hsize : d * (1 + γ) ≤ n) (k : Fin (n.choose 2)) :
    KS1694Graph.edgeParameter hn d γ hd hγ z hz hsize k =
      edgeProb d γ (labelOfSigns z) (KS1694Graph.edgeIndex n k) := by
  apply Subtype.ext
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hb := KS1694Graph.edgeProbability_bounds hn d γ hd hγ z hz k
  have hle : KS1694Graph.edgeProbability d γ z k ≤ 1 :=
    hb.2.trans ((div_le_one hnR).mpr hsize)
  have hval : d / n * (1 + γ * sign (labelOfSigns z (KS1694Graph.edgeIndex n k).val.1) *
      sign (labelOfSigns z (KS1694Graph.edgeIndex n k).val.2)) =
      KS1694Graph.edgeProbability d γ z k := by
    rw [sign_labelOfSigns z hz, sign_labelOfSigns z hz]
    unfold KS1694Graph.edgeProbability
    ring
  change KS1694Graph.edgeProbability d γ z k =
    max 0 (min 1 (d / n * (1 + γ * sign (labelOfSigns z (KS1694Graph.edgeIndex n k).val.1) *
      sign (labelOfSigns z (KS1694Graph.edgeIndex n k).val.2))))
  rw [hval, min_eq_right hle, max_eq_right hb.1]

/-- The library SBM law, read as a law on `Graph n`, is the SBM measure of the main statement. -/
theorem sbmLaw_map_graphOfBits (hn : 0 < n) (d γ : ℝ) (hd : 0 ≤ d) (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (z : Fin n → ℝ) (hz : ∀ i, z i = 1 ∨ z i = -1) (hsize : d * (1 + γ) ≤ n) :
    (KS1694Graph.sbmLaw hn d γ hd hγ z hz hsize).map graphOfBits =
      sbmMeasure d γ (labelOfSigns z) := by
  have hparam : KS1694Graph.edgeParameter hn d γ hd hγ z hz hsize =
      fun k => edgeProb d γ (labelOfSigns z) (KS1694Graph.edgeIndex n k) :=
    funext fun k => edgeParameter_eq_edgeProb hn d γ hd hγ z hz hsize k
  rw [sbmMeasure_eq_map_law, ← hparam]
  rfl

/-- The planted quadratic form at `z / √n` is `1 / n` times the sign quadratic form. -/
private theorem inner_normalizedPlanted (z : Fin n → ℝ) (hz : ∀ i, z i = 1 ∨ z i = -1)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    inner ℝ (KS1694Rounding.normalizedPlanted z)
        (Q.toEuclideanLin (KS1694Rounding.normalizedPlanted z)) =
      (1 / (n : ℝ)) * signQuadForm Q (labelOfSigns z) := by
  have hv : (fun i => KS1694Rounding.normalizedPlanted z i) = fun i => z i / Real.sqrt n := rfl
  have hsq : (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  rw [KS1694SDP.euclidean_quadratic_eq_dot, hv]
  unfold signQuadForm
  simp only [dotProduct, Matrix.mulVec, sign_labelOfSigns z hz]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc z i / Real.sqrt n * (Q i j * (z j / Real.sqrt n))
      = (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ * (z i * Q i j * z j) := by ring
    _ = 1 / (n : ℝ) * (z i * Q i j * z j) := by rw [hsq, one_div]

/-- Proposition 8.5, equation (8.13), in the form of `certificateEvent`. -/
theorem certificate_event_probability {d γ : ℝ} (hd : 0 < d) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (h86 : WalkWitnessAndInertia d γ) :
    ∃ (B ℓ k : ℕ) (t s₀ η : ℝ), 1 ≤ k ∧ 0 < η ∧ 0 ≤ s₀ ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (n : ℕ) (hn : 2 ≤ n), N ≤ n → Even n →
        ∀ (z : Fin n → ℝ) (hz : ∀ i, z i = 1 ∨ z i = -1), ∑ i, z i = 0 →
        ∀ (hsize : d * (1 + γ) ≤ n)
          (hQ : ∀ ω : KS1694Graph.GraphBits n,
            (certQBits B ℓ k t (certK₀ B t) s₀ ω).IsHermitian),
          1 - ε ≤ (KS1694Graph.sbmLaw (by omega : 0 < n) d γ hd.le ⟨hγ0.le, hγ1⟩ z hz hsize).real
            (KS1694ActualUsefulGraph.certificateEvent hn η
              (certQBits B ℓ k t (certK₀ B t) s₀) hQ (KS1694Rounding.normalizedPlanted z)) := by
  obtain ⟨B, ℓ, k, t, s₀, η, hk, hη, hs₀, hprob⟩ := certificate_probability hd hγ0 hγ1 h86
  refine ⟨B, ℓ, k, t, s₀, η, hk, hη, hs₀, ?_⟩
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
    simp only [sign_labelOfSigns z hz]
    exact hsum
  have h := hN n hNn hneven (labelOfSigns z) hbal
  rw [← sbmLaw_map_graphOfBits (by omega : 0 < n) d γ hd.le ⟨hγ0.le, hγ1⟩ z hz hsize,
    map_measureReal_apply (measurable_of_finite _) (Set.toFinite _).measurableSet] at h
  refine h.trans (measureReal_mono ?_ (measure_ne_top _ _))
  rintro ω ⟨hpos, hquad⟩
  refine And.intro (eigenvalues₀_one_nonpos hn (hQ ω) hpos) ?_
  rw [inner_normalizedPlanted z hz]
  exact hquad

end PurePrivacy1694.KSCert

namespace KS1694ActualUsefulGraph

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix RealInnerProductSpace
open PurePrivacy1694KSScoreSensitivity KS1694SDPGeometry KS1694SDPExistence

/-- **Lemma 8.11 from Lemma 8.6.** With Lemma 8.6 as the only hypothesis about
the random graph, the useful-graph event of Lemma 8.11 for the actual
certificate matrix fails with probability at most `2 exp (-rate · n)`, for all
large even `n` and every balanced planted vector. The constants `K, L` are
returned with the row and edge-sensitivity bounds of the same certificate
matrix, for use in the privacy argument. -/
theorem lemma8_11_from_lemma8_6 {d γ : ℝ} (hd : 0 < d) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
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
  obtain ⟨B, ℓ, k, t, s₀, η, hk, hη, _hs₀, hprob⟩ :=
    PurePrivacy1694.KSCert.certificate_event_probability hd hγ0 hγ1 h86
  obtain ⟨K, L, hK, hL, hbounds, h811⟩ :=
    lemma8_11_sbm_certQ B ℓ k t (PurePrivacy1694.KSCert.certK₀ B t) s₀
      (PurePrivacy1694.KSCert.certK₀_pos B t) hk
  refine ⟨B, ℓ, k, t, PurePrivacy1694.KSCert.certK₀ B t, s₀, η, K, L, hη, hK, hL, hbounds, ?_⟩
  intro ν ρ hν hρ hρeq
  obtain ⟨N, hN⟩ := hprob (1 / 2) (by norm_num)
  refine ⟨N, ?_⟩
  intro n hn hNn hneven hνsize hρsize z hz hsum hsize
  have hQ : ∀ ω : KS1694Graph.GraphBits n,
      (PurePrivacy1694.KSCert.certQBits B ℓ k t
        (PurePrivacy1694.KSCert.certK₀ B t) s₀ ω).IsHermitian := by
    intro ω
    have hs := PurePrivacy1694.KSCert.certQ_isSymm B ℓ k t
      (PurePrivacy1694.KSCert.certK₀ B t) s₀ (PurePrivacy1694.KSCert.graphOfBits ω)
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hs
  have hcert := hN n hn hNn hneven z hz hsum hsize hQ
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf] at hcert
  exact h811 n hn d γ η ν ρ hd ⟨hγ0.le, hγ1⟩ hη hν hρ hρeq hνsize hρsize z hz hsize hQ hcert

end KS1694ActualUsefulGraph
