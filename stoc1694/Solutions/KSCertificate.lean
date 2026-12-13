import Solutions.KSCertificateMatrix
import Solutions.KSTruncationBounds
import Solutions.KSWalkBounds
import Solutions.KSActualUsefulGraph

set_option autoImplicit false

/-!
# Proposition 8.5, the half that holds on every graph

Source: STOC 2027 submission 1694, Proposition 8.5 and equation (8.12),
printed p.67, with the constants derived on p.70.

For every choice of the fixed parameters `B, ℓ, k, t, K₀ > 0, s₀`, the
certificate matrix `Q_G` of `Solutions/KSCertificateMatrix.lean` is symmetric,
has absolute row sums at most `K` on every graph, and changes by at most `L`
in entrywise `ℓ¹` norm when one edge is edited. The constants `K, L` do not
depend on the number of vertices.

The last theorem restates these facts in the exact form of the hypotheses
`hQ`, `hrow`, `hedge` of `KS1694ActualUsefulGraph.lemma8_11_sbm` and of the
score-sensitivity results, which index graphs by `KS1694Graph.GraphBits`.

The final theorem `KS1694ActualUsefulGraph.lemma8_11_sbm_certQ` applies the
existing Lemma 8.11 to this concrete matrix. Its only remaining hypothesis
about the matrix is the certificate probability.

NOT proved here: the probabilistic half (8.13) of Proposition 8.5, that is,
`λ₂(Q_G) ≤ 0` and `(v*)ᵀ Q_G v* ≥ η` with probability `1 - o(1)`. That half
rests on Lemma 8.6 and on Lemmas 8.8 and 8.9.
-/

open scoped BigOperators
open PurePrivacy1694.KSMain

namespace PurePrivacy1694.KSCert

variable {n : ℕ}

/-- **Equation (8.12).** Row, column and edge-sensitivity bounds for `Q_G`,
with constants that are the same for every number of vertices. -/
theorem certQ_bounds (B ℓ k : ℕ) (t K₀ s₀ : ℝ) (hK₀ : 0 < K₀) (hk : 1 ≤ k) :
    ∃ K L : ℝ, ∀ n : ℕ, LocalBounds (fun G : Graph n => certQ B ℓ k t K₀ s₀ G) K L :=
  certQ_localBounds B ℓ k t K₀ s₀ hK₀ hk
    (fun _ => walkMatrix_localBounds B ℓ (truncAdjMatrix_localBounds B))
    (fun _ => filteredBetheHessian_localBounds B t)

/-- The certificate matrix is symmetric on every graph. -/
theorem certQ_isSymm (B ℓ k : ℕ) (t K₀ s₀ : ℝ) (G : Graph n) :
    (certQ B ℓ k t K₀ s₀ G).IsSymm := by
  have hW : (walkMatrix B ℓ G).transpose = walkMatrix B ℓ G := walkMatrix_isSymm B ℓ G
  have hH : (filteredBetheHessian B t G).transpose = filteredBetheHessian B t G :=
    filteredBetheHessian_isSymm B t G
  have hP : (walkMatrix B ℓ G * filteredBetheHessian B t G * walkMatrix B ℓ G).IsSymm := by
    unfold Matrix.IsSymm
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hW, hH, Matrix.mul_assoc]
  have hR : (rankOneQuot (certVec B ℓ k t K₀ G) (certDen B k t K₀ G)).IsSymm :=
    Matrix.IsSymm.ext fun i j => rankOneQuot_comm _ _ j i
  unfold certQ
  exact (hP.sub hR).sub (Matrix.isSymm_one.smul s₀)

/-- The graph whose edge bits are listed in the indexing of `KS1694Graph`. -/
noncomputable def graphOfBits (ω : KS1694Graph.GraphBits n) : Graph n :=
  fun e => ω ((KS1694Graph.edgeIndex n).symm e)

/-- Two bit vectors that agree off one index give equal or edge-adjacent graphs. -/
theorem graphOfBits_eq_or_adjacent (i : Fin (n.choose 2)) (ω ω' : KS1694Graph.GraphBits n)
    (h : ∀ j, j ≠ i → ω j = ω' j) :
    graphOfBits ω = graphOfBits ω' ∨ EdgeAdjacent (graphOfBits ω) (graphOfBits ω') := by
  by_cases hi : ω i = ω' i
  · left
    have : ω = ω' := by
      funext j
      by_cases hj : j = i
      · rw [hj]; exact hi
      · exact h j hj
    rw [this]
  · right
    refine ⟨KS1694Graph.edgeIndex n i, ?_, ?_⟩
    · simpa [graphOfBits] using hi
    · intro e he
      have hne : (KS1694Graph.edgeIndex n).symm e ≠ i := by
        intro hcontra
        exact he (by rw [← hcontra]; simp)
      exact h _ hne

/-- **Proposition 8.5, all-graph half, in the form used by the existing proofs.**
There are `K, L > 0`, the same for every number of vertices, such that on the
bit representation of graphs the certificate matrix is Hermitian, has absolute
row sums at most `K`, and has entrywise `ℓ¹` sensitivity at most `L` when a
single bit changes. -/
theorem certQ_bits_bounds (B ℓ k : ℕ) (t K₀ s₀ : ℝ) (hK₀ : 0 < K₀) (hk : 1 ≤ k) :
    ∃ K L : ℝ, 0 < K ∧ 0 < L ∧ ∀ n : ℕ,
      (∀ ω : KS1694Graph.GraphBits n,
        (certQ B ℓ k t K₀ s₀ (graphOfBits ω)).IsHermitian) ∧
      (∀ (ω : KS1694Graph.GraphBits n) (i : Fin n),
        ∑ j, |certQ B ℓ k t K₀ s₀ (graphOfBits ω) i j| ≤ K) ∧
      (∀ (i : Fin (n.choose 2)) (ω ω' : KS1694Graph.GraphBits n),
        (∀ j, j ≠ i → ω j = ω' j) →
        PurePrivacy1694KSScoreSensitivity.entrywiseL1
          (certQ B ℓ k t K₀ s₀ (graphOfBits ω) - certQ B ℓ k t K₀ s₀ (graphOfBits ω')) ≤ L) := by
  obtain ⟨K, L, h⟩ := certQ_bounds B ℓ k t K₀ s₀ hK₀ hk
  have hK0 : 0 ≤ K := (h 0).C_nonneg
  have hL0 : 0 ≤ L := (h 0).L_nonneg
  refine ⟨K + 1, L + 1, by linarith, by linarith, fun n => ⟨fun ω => ?_, fun ω i => ?_, ?_⟩⟩
  · have hs := certQ_isSymm B ℓ k t K₀ s₀ (graphOfBits ω)
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hs
  · exact ((h n).row (graphOfBits ω) i).trans (by linarith)
  · intro i ω ω' hω
    have hl1 : PurePrivacy1694KSScoreSensitivity.entrywiseL1
        (certQ B ℓ k t K₀ s₀ (graphOfBits ω) - certQ B ℓ k t K₀ s₀ (graphOfBits ω')) =
        l1 (certQ B ℓ k t K₀ s₀ (graphOfBits ω) - certQ B ℓ k t K₀ s₀ (graphOfBits ω')) := rfl
    rw [hl1]
    rcases graphOfBits_eq_or_adjacent i ω ω' hω with heq | hadj
    · rw [heq, sub_self]
      have : l1 (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by simp [l1]
      rw [this]
      linarith
    · exact ((h n).sens _ _ hadj).trans (by linarith)

/-- The certificate matrix on the bit representation of graphs. -/
noncomputable def certQBits (B ℓ k : ℕ) (t K₀ s₀ : ℝ) (ω : KS1694Graph.GraphBits n) :
    Matrix (Fin n) (Fin n) ℝ :=
  certQ B ℓ k t K₀ s₀ (graphOfBits ω)

end PurePrivacy1694.KSCert

namespace KS1694ActualUsefulGraph

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix RealInnerProductSpace
open PurePrivacy1694KSScoreSensitivity KS1694SDPGeometry KS1694SDPExistence

/-- **Lemma 8.11 for the actual certificate matrix.** The hypotheses `hQ`,
`hrow`, `hedge` of `lemma8_11_sbm` are discharged for `Q_G` of (A.15). What
remains is the certificate probability: if the event of Proposition 8.5 has
probability at least `1/2` under the SBM, then the useful-graph event of
Lemma 8.11 fails with probability at most `2 exp (-rate · n)`. The constants
`K, L` depend only on the fixed parameters, not on `n`, and are returned
together with the row and edge-sensitivity bounds they are, so that later
steps (the depth sensitivity) can use the same `L`. -/
theorem lemma8_11_sbm_certQ (B ℓ k : ℕ) (t K₀ s₀ : ℝ) (hK₀ : 0 < K₀) (hk : 1 ≤ k) :
    ∃ K L : ℝ, 0 < K ∧ 0 < L ∧
      (∀ n : ℕ,
        (∀ (ω : KS1694Graph.GraphBits n) (i : Fin n),
          ∑ j, |PurePrivacy1694.KSCert.certQBits B ℓ k t K₀ s₀ ω i j| ≤ K) ∧
        (∀ (i : Fin (n.choose 2)) (ω ω' : KS1694Graph.GraphBits n),
          (∀ j, j ≠ i → ω j = ω' j) →
          entrywiseL1 (PurePrivacy1694.KSCert.certQBits B ℓ k t K₀ s₀ ω -
            PurePrivacy1694.KSCert.certQBits B ℓ k t K₀ s₀ ω') ≤ L)) ∧
      ∀ (n : ℕ) (hn : 2 ≤ n) (d γ η ν ρ : ℝ) (hd : 0 < d) (hγ : γ ∈ Set.Icc 0 1)
        (_ : 0 < η) (_ : 0 < ν) (_ : 0 < ρ) (_ : ρ ^ 2 = η / (2 * K))
        (_ : 1 / (n : ℝ) ≤ 1 - ν) (_ : 1 / (n : ℝ) ≤ ρ ^ 2 / 8)
        (z : Fin n → ℝ) (hz : ∀ i, z i = 1 ∨ z i = -1) (hsize : d * (1 + γ) ≤ n)
        (hQ : ∀ ω : KS1694Graph.GraphBits n,
          (PurePrivacy1694.KSCert.certQBits B ℓ k t K₀ s₀ ω).IsHermitian),
        1 / 2 ≤ (KS1694Graph.sbmLaw (by omega : 0 < n) d γ hd.le hγ z hz hsize).real
          (certificateEvent hn η (PurePrivacy1694.KSCert.certQBits B ℓ k t K₀ s₀) hQ
            (KS1694Rounding.normalizedPlanted z)) →
        1 - 2 * Real.exp (-KS1694UsefulGraph.sourceRate d ((2 + 4 * K / η) * L) η ν ρ * n) ≤
          (KS1694Graph.sbmLaw (by omega : 0 < n) d γ hd.le hγ z hz hsize).real
            {G | η * ν / 8 ≤
                value (2 + 4 * K / η) η (PurePrivacy1694.KSCert.certQBits B ℓ k t K₀ s₀ G) -
                  cappedValue (2 + 4 * K / η) ν η
                    (PurePrivacy1694.KSCert.certQBits B ℓ k t K₀ s₀ G) ∧
              (∀ X ∈ feasibleSet (2 + 4 * K / η),
                penalizedScore η (PurePrivacy1694.KSCert.certQBits B ℓ k t K₀ s₀ G) X =
                    value (2 + 4 * K / η) η (PurePrivacy1694.KSCert.certQBits B ℓ k t K₀ s₀ G) →
                  ρ ^ 2 / 8 < ⟪KS1694Rounding.normalizedPlanted z,
                    X.toEuclideanLin (KS1694Rounding.normalizedPlanted z)⟫) ∧
              (η * ν / 16) * n / (2 * ((2 + 4 * K / η) * L)) ≤
                depth (2 + 4 * K / η) ν η L
                  (PurePrivacy1694.KSCert.certQBits B ℓ k t K₀ s₀ G)} := by
  obtain ⟨K, L, hK, hL, h⟩ :=
    PurePrivacy1694.KSCert.certQ_bits_bounds B ℓ k t K₀ s₀ hK₀ hk
  refine ⟨K, L, hK, hL, fun n => ⟨(h n).2.1, (h n).2.2⟩, ?_⟩
  intro n hn d γ η ν ρ hd hγ hη hν hρ hρeq hνsize hρsize z hz hsize hQ hcert
  exact lemma8_11_sbm hn d γ K L η ν ρ hd hγ hK hL hη hν hρ hρeq hνsize hρsize z hz hsize
    (PurePrivacy1694.KSCert.certQBits B ℓ k t K₀ s₀) hQ
    (fun G i => (h n).2.1 G i) (fun i G H hGH => (h n).2.2 i G H hGH) hcert

end KS1694ActualUsefulGraph
