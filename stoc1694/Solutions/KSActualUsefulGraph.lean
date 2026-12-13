import Solutions.KSUsefulGraph
import Solutions.KSSDPGaps
import Solutions.KSGraphModel
import Solutions.KSRoundingProbability

/-!
# Actual SDP maxima and the useful-graph theorem

Source: submitted paper 1694, “Pure privacy for structured problems in
polynomial time”, Lemma 8.11 (printed p.72) and Lemma A.25 (printed pp.230–231).
The SDP values below are actual suprema of the specified score on the specified
matrix sets.  Their maxima exist by compactness and an explicit `I/n` witness.
The upstream random-graph matrix-certificate probability remains explicit.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Matrix RealInnerProductSpace
open PurePrivacy1694KSScoreSensitivity KS1694SDPGeometry KS1694SDPExistence

namespace KS1694ActualUsefulGraph

noncomputable section

def plantedFeasibleSet {n : ℕ} (Γ b : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X ∈ feasibleSet Γ | ⟪v, X.toEuclideanLin v⟫ ≤ b}

theorem feasibleSet_closed {n : ℕ} (Γ : ℝ) :
    IsClosed (feasibleSet Γ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  have hcap : IsClosed {X : Matrix (Fin n) (Fin n) ℝ | ∀ i, X i i ≤ Γ / n} := by
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    exact isClosed_le (by fun_prop) continuous_const
  convert traceOnePSD_closed.inter hcap using 1
  ext X
  simp [traceOnePSD, feasibleSet, and_assoc]

theorem feasibleSet_compact {n : ℕ} (Γ : ℝ) :
    IsCompact (feasibleSet Γ : Set (Matrix (Fin n) (Fin n) ℝ)) :=
  traceOnePSD_compact.of_isClosed_subset (feasibleSet_closed Γ) (fun _ h => ⟨h.1, h.2.1⟩)

theorem cappedFeasibleSet_closed {n : ℕ} (Γ ν : ℝ) :
    IsClosed (cappedFeasibleSet Γ ν : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  exact (feasibleSet_closed Γ).inter (isClosed_posSemidef.preimage (by fun_prop))

theorem cappedFeasibleSet_compact {n : ℕ} (Γ ν : ℝ) :
    IsCompact (cappedFeasibleSet Γ ν : Set (Matrix (Fin n) (Fin n) ℝ)) :=
  (feasibleSet_compact Γ).of_isClosed_subset (cappedFeasibleSet_closed Γ ν) (fun _ h => h.1)

theorem plantedFeasibleSet_closed {n : ℕ} (Γ b : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    IsClosed (plantedFeasibleSet Γ b v) := by
  apply (feasibleSet_closed Γ).inter
  have hc : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ => ⟪v, X.toEuclideanLin v⟫) := by
    simp only [KS1694SDP.euclidean_quadratic_eq_dot]
    unfold dotProduct Matrix.mulVec
    fun_prop
  exact isClosed_le hc continuous_const

theorem plantedFeasibleSet_compact {n : ℕ} (Γ b : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    IsCompact (plantedFeasibleSet Γ b v) :=
  (feasibleSet_compact Γ).of_isClosed_subset (plantedFeasibleSet_closed Γ b v) (fun _ h => h.1)

/-- The explicit common feasible witness. -/
def barycenter (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)

theorem barycenter_feasible {n : ℕ} (hn : 0 < n) {Γ : ℝ} (hΓ : 1 ≤ Γ) :
    barycenter n ∈ feasibleSet Γ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨?_, ?_, ?_⟩
  · exact Matrix.PosSemidef.one.smul (by positivity)
  · simp [barycenter, hnR.ne']
  · intro i
    change 1 / (n : ℝ) * (1 : Matrix (Fin n) (Fin n) ℝ) i i ≤ Γ / n
    simp only [Matrix.one_apply_eq, mul_one]
    exact div_le_div_of_nonneg_right hΓ hnR.le

theorem barycenter_capped {n : ℕ} (hn : 0 < n) {Γ ν : ℝ} (hΓ : 1 ≤ Γ)
    (hsize : 1 / (n : ℝ) ≤ 1 - ν) :
    barycenter n ∈ cappedFeasibleSet Γ ν := by
  refine ⟨barycenter_feasible hn hΓ, ?_⟩
  have heq : (1 - ν) • (1 : Matrix (Fin n) (Fin n) ℝ) - barycenter n =
      (1 - ν - 1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    simp only [barycenter, sub_smul]
  rw [heq]
  exact Matrix.PosSemidef.one.smul (by linarith)

theorem barycenter_quadratic {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1) :
    ⟪v, (barycenter n).toEuclideanLin v⟫ = 1 / (n : ℝ) := by
  have haction : (barycenter n).toEuclideanLin v = (1 / (n : ℝ)) • v := by
    ext i
    simp [barycenter, Matrix.toLpLin_apply]
  rw [haction, real_inner_smul_right, real_inner_self_eq_norm_sq, hv]
  ring

theorem barycenter_planted {n : ℕ} (hn : 0 < n) {Γ b : ℝ} (hΓ : 1 ≤ Γ)
    (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1) (hsize : 1 / (n : ℝ) ≤ b) :
    barycenter n ∈ plantedFeasibleSet Γ b v := by
  refine ⟨barycenter_feasible hn hΓ, ?_⟩
  rwa [barycenter_quadratic v hv]

/-- Actual maximum value; compactness below proves that this supremum is attained. -/
def optimum {n : ℕ} (S : Set (Matrix (Fin n) (Fin n) ℝ)) (η : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup (penalizedScore η Q '' S)

theorem optimum_isGreatest {n : ℕ} (S : Set (Matrix (Fin n) (Fin n) ℝ))
    (hcompact : IsCompact S) (hne : S.Nonempty) (η : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    IsGreatest (penalizedScore η Q '' S) (optimum S η Q) := by
  obtain ⟨X, hX, hmax⟩ := hcompact.exists_isMaxOn hne (penalizedScore_continuous η Q).continuousOn
  have hg : IsGreatest (penalizedScore η Q '' S) (penalizedScore η Q X) := by
    refine ⟨⟨X, hX, rfl⟩, ?_⟩
    rintro _ ⟨Y, hY, rfl⟩
    exact hmax hY
  unfold optimum
  rw [hg.csSup_eq]
  exact hg

def value {n : ℕ} (Γ η : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  optimum (feasibleSet Γ) η Q

def cappedValue {n : ℕ} (Γ ν η : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  optimum (cappedFeasibleSet Γ ν) η Q

def plantedValue {n : ℕ} (Γ η b : ℝ) (v : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  optimum (plantedFeasibleSet Γ b v) η Q

theorem value_isGreatest {n : ℕ} (hn : 0 < n) (Γ η : ℝ) (hΓ : 1 ≤ Γ)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    IsGreatest (penalizedScore η Q '' feasibleSet Γ) (value Γ η Q) :=
  optimum_isGreatest _ (feasibleSet_compact Γ) ⟨barycenter n, barycenter_feasible hn hΓ⟩ η Q

theorem cappedValue_isGreatest {n : ℕ} (hn : 0 < n) (Γ ν η : ℝ) (hΓ : 1 ≤ Γ)
    (hsize : 1 / (n : ℝ) ≤ 1 - ν) (Q : Matrix (Fin n) (Fin n) ℝ) :
    IsGreatest (penalizedScore η Q '' cappedFeasibleSet Γ ν) (cappedValue Γ ν η Q) :=
  optimum_isGreatest _ (cappedFeasibleSet_compact Γ ν)
    ⟨barycenter n, barycenter_capped hn hΓ hsize⟩ η Q

theorem plantedValue_isGreatest {n : ℕ} (hn : 0 < n) (Γ η b : ℝ) (hΓ : 1 ≤ Γ)
    (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1) (hsize : 1 / (n : ℝ) ≤ b)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    IsGreatest (penalizedScore η Q '' plantedFeasibleSet Γ b v) (plantedValue Γ η b v Q) :=
  optimum_isGreatest _ (plantedFeasibleSet_compact Γ b v)
    ⟨barycenter n, barycenter_planted hn hΓ v hv hsize⟩ η Q

/-- The exact matrix-certificate event of Proposition 8.5, with the sorted
second eigenvalue and the actual planted quadratic form. -/
def certificateEvent {n : ℕ} (hn : 2 ≤ n) (η : ℝ)
    (Q : KS1694Graph.GraphBits n → Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ G, (Q G).IsHermitian) (v : EuclideanSpace ℝ (Fin n)) :
    Set (KS1694Graph.GraphBits n) :=
  {G | (hQ G).eigenvalues₀ ⟨1, by simpa only [Fintype.card_fin] using (show 1 < n by omega)⟩ ≤ 0 ∧
    η ≤ ⟪v, (Q G).toEuclideanLin v⟫}

/-- The public large-`n` requirements for both restricted sets hold eventually. -/
theorem restricted_sets_eventually_nonempty {ν ρ : ℝ} (hν : ν < 1) (hρ : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 1 / (n : ℝ) ≤ 1 - ν ∧ 1 / (n : ℝ) ≤ ρ ^ 2 / 8 := by
  have hlim := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hνevent : ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) < 1 - ν :=
    hlim.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 - ν by linarith))
  have hρevent : ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) < ρ ^ 2 / 8 :=
    hlim.eventually (Iio_mem_nhds (show (0 : ℝ) < ρ ^ 2 / 8 by positivity))
  filter_upwards [hνevent, hρevent, eventually_ge_atTop 2] with n hnν hnρ hn
  exact ⟨hn, hnν.le, hnρ.le⟩

/-- Lemma 8.11's useful-graph conclusion for the actual SDP, conditional only
on the matrix family's global bounds and its matrix-certificate probability.
All three exact maxima are constructed by compactness above.  The two
on-certificate gap bounds are derived from the full deterministic (8.5).

The probability law is the actual independent-edge law.  The next specialization
uses the exact SBM parameters. -/
theorem actual_useful_probability_ge {n : ℕ} (hn : 2 ≤ n)
    (p : Fin (n.choose 2) → unitInterval)
    (d K L η ν ρ : ℝ) (hd : 0 < d) (hK : 0 < K) (hL : 0 < L)
    (hη : 0 < η) (hν : 0 < ν) (hρ : 0 < ρ) (hρeq : ρ ^ 2 = η / (2 * K))
    (hνsize : 1 / (n : ℝ) ≤ 1 - ν) (hρsize : 1 / (n : ℝ) ≤ ρ ^ 2 / 8)
    (Q : KS1694Graph.GraphBits n → Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ G, (Q G).IsHermitian) (hrow : ∀ G i, ∑ j, |Q G i j| ≤ K)
    (hedge : ∀ i G H, (∀ j, j ≠ i → G j = H j) → entrywiseL1 (Q G - Q H) ≤ L)
    (v : EuclideanSpace ℝ (Fin n)) (hflat : ∀ i, (v i) ^ 2 = 1 / (n : ℝ))
    (hp : ∀ i, (p i : ℝ) ≤ 2 * d / n)
    (hcert : 1 / 2 ≤ (KS1694SparseConcentration.law p).real (certificateEvent hn η Q hQ v)) :
    1 - 2 * Real.exp (-KS1694UsefulGraph.sourceRate d ((2 + 4 * K / η) * L) η ν ρ * n) ≤
      (KS1694SparseConcentration.law p).real
        {G | η * ν / 8 ≤ value (2 + 4 * K / η) η (Q G) - cappedValue (2 + 4 * K / η) ν η (Q G) ∧
          ∀ X ∈ feasibleSet (2 + 4 * K / η),
            penalizedScore η (Q G) X = value (2 + 4 * K / η) η (Q G) →
              ρ ^ 2 / 8 < ⟪v, X.toEuclideanLin v⟫} := by
  have hn0 : 0 < n := by omega
  let Γ := 2 + 4 * K / η
  have hΓ : 1 ≤ Γ := by
    have hnonneg : 0 ≤ 4 * K / η := by positivity
    dsimp [Γ]
    linarith
  have hΓ0 : 0 < Γ := lt_of_lt_of_le (by norm_num) hΓ
  have hv : ‖v‖ = 1 := KS1694SDP.flat_vector_unit hn0 v hflat
  have hV (G) := value_isGreatest hn0 Γ η hΓ (Q G)
  have hW (G) := cappedValue_isGreatest hn0 Γ ν η hΓ hνsize (Q G)
  have hU (G) := plantedValue_isGreatest hn0 Γ η (ρ ^ 2 / 8) hΓ v hv hρsize (Q G)
  have hscore : ∀ X ∈ feasibleSet Γ,
      KS1694SparseConcentration.CoordinateBound (fun G => penalizedScore η (Q G) X) (Γ * L / n) := by
    intro X hX i G H hGH
    exact penalizedScore_sensitivity hn0 Γ L η hΓ0.le (Q G) (Q H) X hX.1 hX.2.2
      (hedge i G H hGH)
  have hgap (G) (hG : G ∈ certificateEvent hn η Q hQ v) :
      η * ν / 2 ≤ value Γ η (Q G) - cappedValue Γ ν η (Q G) ∧
      η * ρ ^ 2 / 32 ≤ value Γ η (Q G) - plantedValue Γ η (ρ ^ 2 / 8) v (Q G) := by
    exact KS1694SDPGaps.certificate_restricted_gap_bounds hn η K ν ρ hη (Q G) (hQ G)
      (hrow G) hG.1 v hflat hG.2 hρeq _ _ _ (hV G) (hW G) (hU G)
  exact KS1694UsefulGraph.source_optimizer_probability_ge hn0 p
    (feasibleSet Γ) (cappedFeasibleSet Γ ν) (fun G => penalizedScore η (Q G))
    (fun X => ⟪v, X.toEuclideanLin v⟫)
    (fun G => value Γ η (Q G)) (fun G => cappedValue Γ ν η (Q G))
    (fun G => plantedValue Γ η (ρ ^ 2 / 8) v (Q G)) (certificateEvent hn η Q hQ v)
    hd (mul_pos hΓ0 hL) hη hν hρ hp (fun _ h => h.1) hV hW hU hscore
    (fun G hG => (hgap G hG).1) (fun G hG => (hgap G hG).2) hcert

/-- The exact depth from (8.21), before the appendix's numerical modification. -/
def scalarDepth (n : ℕ) (Δ h A : ℝ) : ℝ := (n : ℝ) * max (A - h) 0 / (2 * Δ)

def depth {n : ℕ} (Γ ν η L : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  scalarDepth n (Γ * L) (η * ν / 16) (value Γ η Q - cappedValue Γ ν η Q)

theorem scalarDepth_vanishes (n : ℕ) (Δ h A : ℝ) (hA : A ≤ h) :
    scalarDepth n Δ h A = 0 := by
  simp [scalarDepth, max_eq_right (sub_nonpos.mpr hA)]

theorem scalarDepth_sensitive {n : ℕ} (hn : 0 < n) {Δ h A B : ℝ} (hΔ : 0 < Δ)
    (hgap : |A - B| ≤ 2 * Δ / n) :
    |scalarDepth n Δ h A - scalarDepth n Δ h B| ≤ 1 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmax : |max (A - h) 0 - max (B - h) 0| ≤ 2 * Δ / n := by
    apply (abs_max_sub_max_le_abs (A - h) (B - h) 0).trans
    simpa only [sub_sub_sub_cancel_right] using hgap
  calc
    _ = (n : ℝ) * |max (A - h) 0 - max (B - h) 0| / (2 * Δ) := by
      simp only [scalarDepth, ← sub_div, ← mul_sub, abs_div, abs_mul,
        abs_of_pos hnR, abs_of_pos (show 0 < 2 * Δ by positivity)]
    _ ≤ (n : ℝ) * (2 * Δ / n) / (2 * Δ) := by gcongr
    _ = 1 := by field_simp

theorem scalarDepth_deep {n : ℕ} {Δ h A : ℝ} (hΔ : 0 < Δ) (hA : 2 * h ≤ A) :
    h * n / (2 * Δ) ≤ scalarDepth n Δ h A := by
  have hmax : h ≤ max (A - h) 0 := by linarith [le_max_left (A - h) 0]
  unfold scalarDepth
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hmax (show (0 : ℝ) ≤ n by positivity)

/-- Sensitivity is global, including graphs outside the matrix-certificate event. -/
theorem actual_gap_coordinateBound {n : ℕ} (hn : 0 < n) (Γ ν η L : ℝ) (hΓ : 1 ≤ Γ)
    (hsize : 1 / (n : ℝ) ≤ 1 - ν)
    (Q : KS1694Graph.GraphBits n → Matrix (Fin n) (Fin n) ℝ)
    (hedge : ∀ i G H, (∀ j, j ≠ i → G j = H j) → entrywiseL1 (Q G - Q H) ≤ L) :
    KS1694SparseConcentration.CoordinateBound
      (fun G => value Γ η (Q G) - cappedValue Γ ν η (Q G)) (2 * (Γ * L) / n) := by
  have hscore : ∀ X ∈ feasibleSet Γ,
      KS1694SparseConcentration.CoordinateBound (fun G => penalizedScore η (Q G) X) (Γ * L / n) := by
    intro X hX i G H hGH
    exact penalizedScore_sensitivity hn Γ L η (by linarith) (Q G) (Q H) X hX.1 hX.2.2
      (hedge i G H hGH)
  convert KS1694UsefulGraph.optimum_gap_coordinateBound
    (feasibleSet Γ) (cappedFeasibleSet Γ ν) (fun G => penalizedScore η (Q G))
    (fun G => value Γ η (Q G)) (fun G => cappedValue Γ ν η (Q G))
    (fun _ h => h.1) (fun G => value_isGreatest hn Γ η hΓ (Q G))
    (fun G => cappedValue_isGreatest hn Γ ν η hΓ hsize (Q G)) hscore using 1 <;> ring

theorem depth_coordinateBound {n : ℕ} (hn : 0 < n) (Γ ν η L : ℝ) (hΓ : 1 ≤ Γ)
    (hL : 0 < L) (hsize : 1 / (n : ℝ) ≤ 1 - ν)
    (Q : KS1694Graph.GraphBits n → Matrix (Fin n) (Fin n) ℝ)
    (hedge : ∀ i G H, (∀ j, j ≠ i → G j = H j) → entrywiseL1 (Q G - Q H) ≤ L) :
    KS1694SparseConcentration.CoordinateBound (fun G => depth Γ ν η L (Q G)) 1 := by
  intro i G H hGH
  apply scalarDepth_sensitive hn (mul_pos (by linarith) hL)
  exact actual_gap_coordinateBound hn Γ ν η L hΓ hsize Q hedge i G H hGH

theorem depth_vanishes {n : ℕ} (Γ ν η L : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (hoff : value Γ η Q - cappedValue Γ ν η Q ≤ η * ν / 16) :
    depth Γ ν η L Q = 0 := scalarDepth_vanishes n _ _ _ hoff

/-- The actual binary-label normalization used by the SBM statement is flat. -/
theorem normalizedPlanted_flat {n : ℕ} (z : Fin n → ℝ)
    (hz : ∀ i, z i = 1 ∨ z i = -1) (i : Fin n) :
    (KS1694Rounding.normalizedPlanted z i) ^ 2 = 1 / (n : ℝ) := by
  change (z i / Real.sqrt (n : ℝ)) ^ 2 = _
  rw [div_pow, Real.sq_sqrt (by positivity)]
  rcases hz i with h | h <;> rw [h] <;> norm_num

/-- **Lemma 8.11, actual SBM specialization.**  The graph law has the exact
edge probabilities `d(1+γ zᵢzⱼ)/n`, and the planted vector is `z/sqrt(n)`.
The useful event includes the gap, every exact optimizer's signal, and the
source depth lower bound.  Proposition 8.5's random matrix-certificate event
is the only remaining probabilistic input.

The global sensitivity and vanishing assertions are `depth_coordinateBound`
and `depth_vanishes`.  The displayed size conditions hold eventually by
`restricted_sets_eventually_nonempty` when `ν<1` and `ρ>0`. -/
theorem lemma8_11_sbm {n : ℕ} (hn : 2 ≤ n)
    (d γ K L η ν ρ : ℝ) (hd : 0 < d) (hγ : γ ∈ Set.Icc 0 1)
    (hK : 0 < K) (hL : 0 < L) (hη : 0 < η) (hν : 0 < ν) (hρ : 0 < ρ)
    (hρeq : ρ ^ 2 = η / (2 * K))
    (hνsize : 1 / (n : ℝ) ≤ 1 - ν) (hρsize : 1 / (n : ℝ) ≤ ρ ^ 2 / 8)
    (z : Fin n → ℝ) (hz : ∀ i, z i = 1 ∨ z i = -1) (hsize : d * (1 + γ) ≤ n)
    (Q : KS1694Graph.GraphBits n → Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ G, (Q G).IsHermitian) (hrow : ∀ G i, ∑ j, |Q G i j| ≤ K)
    (hedge : ∀ i G H, (∀ j, j ≠ i → G j = H j) → entrywiseL1 (Q G - Q H) ≤ L)
    (hcert : 1 / 2 ≤ (KS1694Graph.sbmLaw (by omega : 0 < n) d γ hd.le hγ z hz hsize).real
      (certificateEvent hn η Q hQ (KS1694Rounding.normalizedPlanted z))) :
    1 - 2 * Real.exp (-KS1694UsefulGraph.sourceRate d ((2 + 4 * K / η) * L) η ν ρ * n) ≤
      (KS1694Graph.sbmLaw (by omega : 0 < n) d γ hd.le hγ z hz hsize).real
        {G | η * ν / 8 ≤ value (2 + 4 * K / η) η (Q G) - cappedValue (2 + 4 * K / η) ν η (Q G) ∧
          (∀ X ∈ feasibleSet (2 + 4 * K / η),
            penalizedScore η (Q G) X = value (2 + 4 * K / η) η (Q G) →
              ρ ^ 2 / 8 < ⟪KS1694Rounding.normalizedPlanted z, X.toEuclideanLin (KS1694Rounding.normalizedPlanted z)⟫) ∧
          (η * ν / 16) * n / (2 * ((2 + 4 * K / η) * L)) ≤ depth (2 + 4 * K / η) ν η L (Q G)} := by
  have hn0 : 0 < n := by omega
  let p := KS1694Graph.edgeParameter hn0 d γ hd.le hγ z hz hsize
  have hp : ∀ i, (p i : ℝ) ≤ 2 * d / n := by
    intro i
    change KS1694Graph.edgeProbability d γ z i ≤ 2 * d / n
    apply (KS1694Graph.edgeProbability_bounds hn0 d γ hd.le hγ z hz i).2.trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [hγ.2]
  have h := actual_useful_probability_ge hn p d K L η ν ρ hd hK hL hη hν hρ hρeq
    hνsize hρsize Q hQ hrow hedge (KS1694Rounding.normalizedPlanted z)
    (normalizedPlanted_flat z hz) hp hcert
  apply h.trans
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro G hG
  refine ⟨hG.1, hG.2, ?_⟩
  apply scalarDepth_deep (mul_pos (by positivity) hL)
  linarith [hG.1]

end

end KS1694ActualUsefulGraph
