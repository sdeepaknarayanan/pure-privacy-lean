import Solutions.KSMainStatement
import Solutions.KSRestrictedIsometry
import Solutions.SBMGatedComposition
import Solutions.PrivacyExtension
import Solutions.KSCanonical
import Solutions.KSLatentScore
import Solutions.KSCertificateBridge

set_option autoImplicit false

/-!
# Interfaces and glue for Theorem 8.1 (work package WP-A)

Source: STOC 2027 submission 1694, Section 8.2 (printed pp.71–80) and
Appendix A.4 (printed pp.222–251), in particular (8.6), (8.23)–(8.25),
(8.34)–(8.37), (A.58)–(A.61) and Lemma A.25 (printed p.230).

This file connects definitions made independently in other files.

1. **RIP bridge.** `signSketchCLM ξ` is the random sign map (8.6) of
   `KSMain.signSketch` as a continuous linear map on the flattened matrix space
   `EuclideanSpace ℝ (Fin n × Fin n)`. `rankTwoRIP_iff` shows that the rank-two RIP
   of the main statement (`KSMain.RankTwoRIP`, symmetric matrices, entry sums) is
   exactly the rank-two RIP used by the deterministic consequences
   (`KS1694RIP.RankTwoRIP`, Hermitian matrices, Euclidean norms).
2. **Privacy notions.** On a finite output type, the PMF all-event notion
   `KSMain.PureDP`, the atom notion `SBM.Gated.PureDP` and, for every output type
   with measurable singletons, the measure notion `PurePrivacy1694.PureDP` on
   measurable events agree.
3. **Sign conventions.** `KS.sign false = 1` whereas `KSMain.sign true = 1`.
   `canonicalToLabel` converts canonical labels, and both absolute overlaps agree.
4. **Latent score sensitivity** (8.25): `|F_G − F_{G'}| ≤ Γ L / n` for the actual
   latent score whenever the certificate matrices differ by at most `L` in
   entrywise `ℓ¹`.
5. **Lemma A.25 for the actual certificate.** Rational bounds `K, L, η` for the
   certificate matrix of (A.15), and all four assertions of Lemma A.25 for
   `numericalDepth` with the parameters `Γ = 2 + 4K/η`, `Δ = Γ L`, `h = ην/16`,
   `b = η/(16K)` of (A.4.2), with Lemma 8.6 as the only hypothesis about graphs.
   Sensitivity is stated for edge-adjacent graphs `KSMain.Graph n` and the useful
   event for the SBM law of the main statement; `bitsOfGraph` transfers between
   the bit-vector model of `KS1694Graph` and `KSMain.Graph n`.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix RealInnerProductSpace
open PurePrivacy1694KSScoreSensitivity PurePrivacy1694KSCertifiedDepth KS1694ActualUsefulGraph

namespace PurePrivacy1694.KSGlue

/-! ## 1. The RIP bridge -/

section RIP

variable {n m : ℕ}

/-- The coefficient matrix of the random sign map: entry `(k, (i, j))` is `sign ξ_{k,i,j} / √m`. -/
noncomputable def signSketchMatrix (ξ : Fin m → Fin n → Fin n → Bool) :
    Matrix (Fin m) (Fin n × Fin n) ℝ :=
  fun k ij => (Real.sqrt m)⁻¹ * KSMain.sign (ξ k ij.1 ij.2)

/-- The random sign map (8.6) as a continuous linear map on the flattened matrix space. -/
noncomputable def signSketchCLM (ξ : Fin m → Fin n → Fin n → Bool) :
    EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (signSketchMatrix ξ))

/-- Coordinate formula for `signSketchCLM`. -/
theorem signSketchCLM_apply (ξ : Fin m → Fin n → Fin n → Bool)
    (v : EuclideanSpace ℝ (Fin n × Fin n)) (k : Fin m) :
    signSketchCLM ξ v k = (Real.sqrt m)⁻¹ * ∑ i, ∑ j, KSMain.sign (ξ k i j) * v (i, j) := by
  change ∑ ij : Fin n × Fin n, signSketchMatrix ξ k ij * v ij = _
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [signSketchMatrix]
  ring

/-- On flattened matrices, `signSketchCLM` is `KSMain.signSketch`. -/
theorem signSketchCLM_flat (ξ : Fin m → Fin n → Fin n → Bool)
    (X : Matrix (Fin n) (Fin n) ℝ) (k : Fin m) :
    signSketchCLM ξ (KS1694RIP.flat X) k = KSMain.signSketch ξ X k := by
  rw [signSketchCLM_apply]
  rfl

/-- The squared Euclidean norm of a flattened matrix is its squared Frobenius norm. -/
theorem norm_sq_flat (X : Matrix (Fin n) (Fin n) ℝ) :
    ‖KS1694RIP.flat X‖ ^ 2 = ∑ i, ∑ j, X i j ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  rfl

/-- The squared norm of the sketch is the sum of the squared sketch coordinates. -/
theorem norm_sq_signSketchCLM_flat (ξ : Fin m → Fin n → Fin n → Bool)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    ‖signSketchCLM ξ (KS1694RIP.flat X)‖ ^ 2 = ∑ k, KSMain.signSketch ξ X k ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [signSketchCLM_flat]

/-- For real matrices, Hermitian is the same as symmetric. -/
private theorem isHermitian_iff_isSymm (X : Matrix (Fin n) (Fin n) ℝ) :
    X.IsHermitian ↔ X.IsSymm := by
  unfold Matrix.IsHermitian Matrix.IsSymm
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]

/-- The rank-two RIP of the main statement is the rank-two RIP of `KS1694RIP` for
`signSketchCLM`; the two definitions use the same matrices and the same norms. -/
theorem rankTwoRIP_iff {δ : ℝ} {ξ : Fin m → Fin n → Fin n → Bool} :
    KSMain.RankTwoRIP δ ξ ↔ KS1694RIP.RankTwoRIP (signSketchCLM ξ).toLinearMap δ := by
  constructor
  · intro h X hX hrank
    obtain ⟨h1, h2⟩ := h X ((isHermitian_iff_isSymm X).mp hX) hrank
    rw [ContinuousLinearMap.coe_coe, norm_sq_signSketchCLM_flat, norm_sq_flat]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro h X hX hrank
    have h' := h X ((isHermitian_iff_isSymm X).mpr hX) hrank
    rw [ContinuousLinearMap.coe_coe, norm_sq_signSketchCLM_flat, norm_sq_flat] at h'
    obtain ⟨h1, h2⟩ := abs_le.mp h'
    exact ⟨by linarith, by linarith⟩

/-- The direction of `rankTwoRIP_iff` used downstream. -/
theorem rankTwoRIP_bridge {δ : ℝ} {ξ : Fin m → Fin n → Fin n → Bool}
    (h : KSMain.RankTwoRIP δ ξ) : KS1694RIP.RankTwoRIP (signSketchCLM ξ).toLinearMap δ :=
  rankTwoRIP_iff.mp h

end RIP

/-! ## 2. Privacy notions -/

section Privacy

variable {D Ω : Type*}

/-- On a finite type, the probability of an event is the sum of the atom masses in it. -/
theorem eventProb_eq_eventMass [Fintype Ω] (P : PMF Ω) (E : Set Ω) :
    KSMain.eventProb P E = SBM.eventMass (SBM.Gated.atom P) E := by
  classical
  unfold KSMain.eventProb SBM.eventMass SBM.Gated.atom
  rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ E <;> simp [hv]
  · intro v _
    by_cases hv : v ∈ E <;> simp [hv, PMF.apply_ne_top]

/-- On a finite output type, `KSMain.PureDP` is `SBM.Gated.PureDP`. -/
theorem pureDP_iff_gated [Fintype Ω] (adj : D → D → Prop) (ε : ℝ) (P : D → PMF Ω) :
    KSMain.PureDP adj ε P ↔ SBM.Gated.PureDP adj P ε := by
  unfold KSMain.PureDP SBM.Gated.PureDP SBM.FinitePureDP
  simp only [eventProb_eq_eventMass]

/-- A discrete law as a probability measure. -/
noncomputable def toProbabilityMeasure [MeasurableSpace Ω] (P : PMF Ω) : ProbabilityMeasure Ω :=
  ⟨P.toMeasure, inferInstance⟩

/-- With measurable singletons, the measure of every set is its `eventProb`. -/
theorem toProbabilityMeasure_real [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (P : PMF Ω) (E : Set Ω) :
    ((toProbabilityMeasure P : ProbabilityMeasure Ω) : Measure Ω).real E =
      KSMain.eventProb P E := by
  rw [measureReal_def]
  change (P.toMeasure E).toReal = (P.toOuterMeasure E).toReal
  rw [PMF.toMeasure_apply_eq_toOuterMeasure]

/-- A PMF gives the same mass to `E` and to `E ∩ S` when `S` contains its support. -/
private theorem eventProb_inter_of_support_subset (P : PMF Ω) (E S : Set Ω)
    (hS : P.support ⊆ S) : KSMain.eventProb P (E ∩ S) = KSMain.eventProb P E := by
  unfold KSMain.eventProb
  congr 1
  apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
  rw [Set.inter_assoc, Set.inter_eq_right.mpr hS]

/-- With measurable singletons, all-event privacy of PMFs is privacy of the
associated probability measures on measurable events. -/
theorem pureDP_iff_measure [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (adj : D → D → Prop) (ε : ℝ) (P : D → PMF Ω) :
    KSMain.PureDP adj ε P ↔
      PurePrivacy1694.PureDP adj ε (fun d => toProbabilityMeasure (P d)) := by
  constructor
  · intro h d d' hadj A _
    rw [toProbabilityMeasure_real, toProbabilityMeasure_real]
    exact h d d' hadj A
  · intro h d d' hadj E
    let S : Set Ω := (P d).support ∪ (P d').support
    have hmeas : MeasurableSet (E ∩ S) :=
      (((P d).support_countable.union (P d').support_countable).mono
        Set.inter_subset_right).measurableSet
    have h' := h d d' hadj (E ∩ S) hmeas
    rw [toProbabilityMeasure_real, toProbabilityMeasure_real,
      eventProb_inter_of_support_subset (P d) E S Set.subset_union_left,
      eventProb_inter_of_support_subset (P d') E S Set.subset_union_right] at h'
    exact h'

/-- On a countable output type with measurable singletons, measure privacy is
all-event privacy of the associated PMFs. -/
theorem measurePureDP_iff_pureDP [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω]
    (adj : D → D → Prop) (ε : ℝ) (M : D → ProbabilityMeasure Ω) :
    PurePrivacy1694.PureDP adj ε M ↔
      KSMain.PureDP adj ε (fun d => (M d : Measure Ω).toPMF) := by
  rw [pureDP_iff_measure]
  have hM : (fun d => toProbabilityMeasure ((M d : Measure Ω).toPMF)) = M := by
    funext d
    apply Subtype.ext
    exact Measure.toPMF_toMeasure (M d : Measure Ω)
  rw [hM]

/-- On a finite output type with measurable singletons, the gated atom notion is
the measure notion. -/
theorem gatedPureDP_iff_measure [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (adj : D → D → Prop) (ε : ℝ) (P : D → PMF Ω) :
    SBM.Gated.PureDP adj P ε ↔
      PurePrivacy1694.PureDP adj ε (fun d => toProbabilityMeasure (P d)) := by
  rw [← pureDP_iff_gated, pureDP_iff_measure]

/-- Event probabilities of an image law are probabilities of preimages. -/
theorem eventProb_map {Ω' : Type*} (P : PMF Ω) (f : Ω → Ω') (E : Set Ω') :
    KSMain.eventProb (P.map f) E = KSMain.eventProb P (f ⁻¹' E) := by
  unfold KSMain.eventProb
  rw [PMF.toOuterMeasure_map_apply]

/-- Post-processing: all-event privacy is preserved by a fixed map of the output. -/
theorem pureDP_map {Ω' : Type*} (adj : D → D → Prop) (ε : ℝ) (P : D → PMF Ω) (f : Ω → Ω')
    (h : KSMain.PureDP adj ε P) : KSMain.PureDP adj ε (fun d => (P d).map f) := by
  intro d d' hadj E
  rw [eventProb_map, eventProb_map]
  exact h d d' hadj (f ⁻¹' E)

end Privacy

/-! ## 3. Sign conventions -/

section Signs

/-- The two sign conventions are opposite. -/
theorem mainSign_eq_neg_sign (b : Bool) : KSMain.sign b = -KS.sign b := by
  cases b <;> norm_num [KSMain.sign, KS.sign]

/-- Negating the bit converts the `KS` convention into the `KSMain` convention. -/
theorem mainSign_not (b : Bool) : KSMain.sign (!b) = KS.sign b := by
  cases b <;> norm_num [KSMain.sign, KS.sign]

/-- The two absolute overlaps coincide on every pair of labellings. -/
theorem absOverlap_eq_absoluteOverlap {n : ℕ} (x y : Fin n → Bool) :
    KSMain.absOverlap x y = KS.absoluteOverlap x y := by
  unfold KSMain.absOverlap KS.absoluteOverlap
  simp only [mainSign_eq_neg_sign, neg_mul_neg]

/-- A canonical label as a main-statement label; its first sign is `+1` in the
`KSMain` convention, as in the output set `Ω_n = {x : x₁ = 1}` of Proposition A.23. -/
def canonicalToLabel (n : ℕ) (c : KS.CanonicalLabel n) : KSMain.Label n :=
  fun i => !(KS.expandCanonical n c i)

/-- Signs of a converted canonical label. -/
theorem sign_canonicalToLabel (n : ℕ) (c : KS.CanonicalLabel n) (i : Fin n) :
    KSMain.sign (canonicalToLabel n c i) = KS.sign (KS.expandCanonical n c i) :=
  mainSign_not _

/-- The first coordinate of a converted canonical label is the sign `+1` of `KSMain`. -/
theorem canonicalToLabel_first (n : ℕ) (c : KS.CanonicalLabel (n + 1)) :
    canonicalToLabel (n + 1) c 0 = true := rfl

/-- The conversion is injective. -/
theorem canonicalToLabel_injective (n : ℕ) : Function.Injective (canonicalToLabel n) := by
  intro c c' h
  cases n with
  | zero => funext i; exact i.elim0
  | succ n =>
    funext i
    have hi := congrFun h i.succ
    simpa [canonicalToLabel, KS.expandCanonical] using hi

/-- Absolute overlap of a converted canonical label, in both conventions. -/
theorem absOverlap_canonicalToLabel (n : ℕ) (c : KS.CanonicalLabel n) (y : KSMain.Label n) :
    KSMain.absOverlap (canonicalToLabel n c) y = KS.absoluteOverlap (KS.expandCanonical n c) y := by
  have hterm : ∀ i, KSMain.sign (canonicalToLabel n c i) * KSMain.sign (y i) =
      -(KS.sign (KS.expandCanonical n c i) * KS.sign (y i)) := by
    intro i
    rw [sign_canonicalToLabel, mainSign_eq_neg_sign (y i)]
    ring
  unfold KSMain.absOverlap KS.absoluteOverlap
  simp_rw [hterm]
  rw [Finset.sum_neg_distrib, abs_neg]

/-- Canonicalizing an output and converting it back keeps its absolute overlap. -/
theorem absOverlap_canonicalize (n : ℕ) (x y : KSMain.Label n) :
    KSMain.absOverlap (canonicalToLabel n (KS.canonicalize n x)) y = KSMain.absOverlap x y := by
  rw [absOverlap_canonicalToLabel, KS.canonicalization_preserves_absoluteOverlap,
    absOverlap_eq_absoluteOverlap]

/-- The success event of Theorem 8.1 for a canonical output law, read on canonical labels. -/
theorem eventProb_map_canonicalToLabel (n : ℕ) (P : PMF (KS.CanonicalLabel n))
    (x : KSMain.Label n) (c₀ : ℝ) :
    KSMain.eventProb (P.map (canonicalToLabel n)) {y | c₀ ≤ KSMain.absOverlap y x} =
      KSMain.eventProb P {c | c₀ ≤ KS.absoluteOverlap (KS.expandCanonical n c) x} := by
  rw [eventProb_map]
  congr 1
  ext c
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, absOverlap_canonicalToLabel]

end Signs

/-! ## 4. Latent score sensitivity -/

section Latent

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The entrywise `ℓ¹` norm is nonnegative. -/
private theorem entrywiseL1_nonneg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ entrywiseL1 Q :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg (Q i j)

/-- (8.25): for every linear map `A` and latent point `z`, the latent score changes by at
most `Γ L / n` when the certificate matrix changes by at most `L` in entrywise `ℓ¹`. -/
theorem latentScore_sensitivity {n : ℕ} (hn : 0 < n)
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] F) (Γ η a w L : ℝ) (hΓ : 0 ≤ Γ)
    (Q Q' : Matrix (Fin n) (Fin n) ℝ) (hQ : entrywiseL1 (Q - Q') ≤ L) (z : F) :
    |KS1694Latent.latentScore A Γ η a w Q z - KS1694Latent.latentScore A Γ η a w Q' z| ≤
      Γ * L / n := by
  by_cases hne : (feasibleSet Γ : Set (Matrix (Fin n) (Fin n) ℝ)).Nonempty
  · refine optimum_sensitivity_of_common_feasible (feasibleSet Γ)
      (fun X => KS1694Latent.latentObjective A η a w Q X z)
      (fun X => KS1694Latent.latentObjective A η a w Q' X z) _ _ _
      (KS1694Latent.latentScore_isGreatest A Γ η a w Q hne z)
      (KS1694Latent.latentScore_isGreatest A Γ η a w Q' hne z) ?_
    intro X hX
    have heq : KS1694Latent.latentObjective A η a w Q X z -
        KS1694Latent.latentObjective A η a w Q' X z =
          penalizedScore η Q X - penalizedScore η Q' X := by
      unfold KS1694Latent.latentObjective
      ring
    rw [heq]
    exact penalizedScore_sensitivity hn Γ L η hΓ Q Q' X hX.1 hX.2.2 hQ
  · have hempty : (feasibleSet Γ : Set (Matrix (Fin n) (Fin n) ℝ)) = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hne
    have hL : 0 ≤ L := (entrywiseL1_nonneg (Q - Q')).trans hQ
    unfold KS1694Latent.latentScore
    rw [hempty]
    simp only [Set.image_empty, sub_self, abs_zero]
    positivity

/-- (8.25) on graphs: if the certificate matrices of edge-adjacent graphs are at
entrywise-`ℓ¹` distance at most `L`, the latent scores are at distance at most `Γ L / n`. -/
theorem latentScore_edge_sensitivity {n : ℕ} (hn : 0 < n)
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] F) (Γ η a w L : ℝ) (hΓ : 0 ≤ Γ)
    (Q : KSMain.Graph n → Matrix (Fin n) (Fin n) ℝ)
    (hedge : ∀ G G', KSMain.EdgeAdjacent G G' → entrywiseL1 (Q G - Q G') ≤ L)
    {G G' : KSMain.Graph n} (hadj : KSMain.EdgeAdjacent G G') (z : F) :
    |KS1694Latent.latentScore A Γ η a w (Q G) z - KS1694Latent.latentScore A Γ η a w (Q G') z| ≤
      Γ * L / n :=
  latentScore_sensitivity hn A Γ η a w L hΓ (Q G) (Q G') (hedge G G' hadj) z

end Latent

/-! ## 5. Lemma A.25 for the actual certificate -/

section LemmaA25

/-- The SDP diagonal cap `Γ = 2 + 4K/η` of (A.4.2). -/
def ksGamma (K η : ℚ) : ℚ := 2 + 4 * K / η

/-- The depth margin `h = ην/16` of (A.4.2). -/
def ksMargin (η ν : ℚ) : ℚ := η * ν / 16

/-- The planted-signal threshold `b = η/(16K)` of (A.4.2). -/
def ksSignal (K η : ℚ) : ℚ := η / (16 * K)

/-- Optimum sensitivity over a compact graph-independent subset of the feasible set,
including the case of an empty subset. -/
private theorem optimum_sensitivity_compact {n : ℕ} (hn : 0 < n) (Γ L η : ℝ) (hΓ : 0 ≤ Γ)
    (Q Q' : Matrix (Fin n) (Fin n) ℝ) (hQ : entrywiseL1 (Q - Q') ≤ L)
    (S : Set (Matrix (Fin n) (Fin n) ℝ)) (hS : S ⊆ feasibleSet Γ) (hc : IsCompact S) :
    |optimum S η Q - optimum S η Q'| ≤ Γ * L / n := by
  by_cases hne : S.Nonempty
  · exact optimum_sensitivity_on_subset hn Γ L η hΓ Q Q' hQ S hS _ _
      (optimum_isGreatest S hc hne η Q) (optimum_isGreatest S hc hne η Q')
  · have hempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hL : 0 ≤ L := (entrywiseL1_nonneg (Q - Q')).trans hQ
    unfold optimum
    rw [hempty]
    simp only [Set.image_empty, sub_self, abs_zero]
    positivity

/-- Lemma A.25, sensitivity, for two matrices at entrywise-`ℓ¹` distance at most `L`: the
numerical depths computed from any certified lower values of their optima differ by at most one. -/
theorem numericalDepth_sensitivity_of_matrices {n : ℕ} (Γ L h : ℚ) (hΓ : 0 < Γ) (hL : 0 < L)
    (η ν : ℝ) (Q Q' : Matrix (Fin n) (Fin n) ℝ) (hQ : entrywiseL1 (Q - Q') ≤ (L : ℝ))
    (a b c e : ℚ)
    (ha : CertifiedLower (value (Γ : ℝ) η Q) a (certificateTolerance n (Γ * L) h))
    (hb : CertifiedLower (cappedValue (Γ : ℝ) ν η Q) b (certificateTolerance n (Γ * L) h))
    (hc : CertifiedLower (value (Γ : ℝ) η Q') c (certificateTolerance n (Γ * L) h))
    (he : CertifiedLower (cappedValue (Γ : ℝ) ν η Q') e (certificateTolerance n (Γ * L) h)) :
    |numericalDepth n (Γ * L) h a b - numericalDepth n (Γ * L) h c e| ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [numericalDepth]
  have hΓR : (0 : ℝ) ≤ Γ := by exact_mod_cast hΓ.le
  have hguard : ((PurePrivacy1694KSCertifiedDepth.guard n (Γ * L) : ℚ) : ℝ) =
      (Γ : ℝ) * L / n := by
    simp [PurePrivacy1694KSCertifiedDepth.guard]
  apply numericalDepth_sensitivity n (Γ * L) h a b c e _ _ _ _ hn (mul_pos hΓ hL) ha hb hc he
  · rw [hguard]
    exact optimum_sensitivity_compact hn Γ L η hΓR Q Q' hQ _ (fun _ hx => hx)
      (feasibleSet_compact _)
  · rw [hguard]
    exact optimum_sensitivity_compact hn Γ L η hΓR Q Q' hQ _ (fun _ hx => hx.1)
      (cappedFeasibleSet_compact _ _)

/-- The bit vector of a graph, in the edge indexing of `KS1694Graph`. -/
noncomputable def bitsOfGraph {n : ℕ} (G : KSMain.Graph n) : KS1694Graph.GraphBits n :=
  fun k => G (KS1694Graph.edgeIndex n k)

/-- `bitsOfGraph` is a right inverse of `KSCert.graphOfBits`. -/
theorem graphOfBits_bitsOfGraph {n : ℕ} (G : KSMain.Graph n) :
    KSCert.graphOfBits (bitsOfGraph G) = G := by
  funext e
  simp [KSCert.graphOfBits, bitsOfGraph]

/-- The bit vectors of edge-adjacent graphs agree off one index. -/
theorem bitsOfGraph_agree_of_adjacent {n : ℕ} {G G' : KSMain.Graph n}
    (h : KSMain.EdgeAdjacent G G') :
    ∃ i, ∀ j, j ≠ i → bitsOfGraph G j = bitsOfGraph G' j := by
  obtain ⟨e, _, hoff⟩ := h
  refine ⟨(KS1694Graph.edgeIndex n).symm e, fun j hj => hoff _ ?_⟩
  intro hje
  apply hj
  rw [← hje]
  simp

/-- An entrywise-`ℓ¹` edge bound on bit vectors is an edge bound on edge-adjacent graphs. -/
theorem entrywiseL1_le_of_edgeAdjacent {n : ℕ} (f : KSMain.Graph n → Matrix (Fin n) (Fin n) ℝ)
    (L : ℝ)
    (hbits : ∀ (i : Fin (n.choose 2)) (ω ω' : KS1694Graph.GraphBits n),
      (∀ j, j ≠ i → ω j = ω' j) →
      entrywiseL1 (f (KSCert.graphOfBits ω) - f (KSCert.graphOfBits ω')) ≤ L)
    {G G' : KSMain.Graph n} (h : KSMain.EdgeAdjacent G G') :
    entrywiseL1 (f G - f G') ≤ L := by
  obtain ⟨i, hi⟩ := bitsOfGraph_agree_of_adjacent h
  have hb := hbits i _ _ hi
  rwa [graphOfBits_bitsOfGraph, graphOfBits_bitsOfGraph] at hb

/-- Proposition 8.5 with rational bounds (A.4.1–A.4.2): from Lemma 8.6, the certificate
matrix of (A.15) has rational row bound `K`, rational edge bound `L` and a rational
planted lower bound `η ≤ K` on an event of probability tending to one. -/
theorem rationalCertificate {d γ : ℝ} (hd : 0 < d) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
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
  obtain ⟨B, ℓ, k, t, s₀, η₀, hk, hη₀, _hs₀, hprob⟩ :=
    KSCert.certificate_event_probability hd hγ0 hγ1 h86
  obtain ⟨K₁, L₁, hK₁, hL₁, hb⟩ :=
    KSCert.certQ_bits_bounds B ℓ k t (KSCert.certK₀ B t) s₀ (KSCert.certK₀_pos B t) hk
  obtain ⟨K, hK⟩ := exists_rat_gt K₁
  obtain ⟨L, hL⟩ := exists_rat_gt L₁
  obtain ⟨η, hη0, hη1⟩ := exists_rat_btwn (lt_min hη₀ hK₁)
  have hηη₀ : (η : ℝ) ≤ η₀ := hη1.le.trans (min_le_left _ _)
  have hηK : (η : ℝ) ≤ K := (hη1.le.trans (min_le_right _ _)).trans hK.le
  have hL0 : (0 : ℝ) < L := hL₁.trans hL
  refine ⟨B, ℓ, k, t, s₀, K, L, η, hk, by exact_mod_cast hη0, by exact_mod_cast hηK,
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

/-- Lemma A.25, statistical part (A.29), for the actual certificate with rational bounds
`K, L, η` and rational `ν ∈ (0, 1)`, with `Γ = 2 + 4K/η`, `h = ην/16` and `b = η/(16K)`. -/
theorem lemmaA25_useful_event {d γ : ℝ} (hd : 0 < d) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (B ℓ k : ℕ) (t s₀ : ℝ) (K L η : ℚ) (hη : 0 < η) (hηK : η ≤ K) (hL : 0 < L)
    (hrow : ∀ (n : ℕ) (ω : KS1694Graph.GraphBits n) (i : Fin n),
      ∑ j, |KSCert.certQBits B ℓ k t (KSCert.certK₀ B t) s₀ ω i j| ≤ (K : ℝ))
    (hedge : ∀ (n : ℕ) (i : Fin (n.choose 2)) (ω ω' : KS1694Graph.GraphBits n),
      (∀ j, j ≠ i → ω j = ω' j) →
      entrywiseL1 (KSCert.certQBits B ℓ k t (KSCert.certK₀ B t) s₀ ω -
        KSCert.certQBits B ℓ k t (KSCert.certK₀ B t) s₀ ω') ≤ (L : ℝ))
    (hcert : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (n : ℕ) (hn : 2 ≤ n), N ≤ n → Even n →
      ∀ (z : Fin n → ℝ) (hz : ∀ i, z i = 1 ∨ z i = -1), ∑ i, z i = 0 →
      ∀ (hsize : d * (1 + γ) ≤ n)
        (hQ : ∀ ω : KS1694Graph.GraphBits n,
          (KSCert.certQBits B ℓ k t (KSCert.certK₀ B t) s₀ ω).IsHermitian),
        1 - ε ≤ (KS1694Graph.sbmLaw (by omega : 0 < n) d γ hd.le ⟨hγ0.le, hγ1⟩ z hz hsize).real
          (certificateEvent hn (η : ℝ) (KSCert.certQBits B ℓ k t (KSCert.certK₀ B t) s₀) hQ
            (KS1694Rounding.normalizedPlanted z)))
    (ν : ℚ) (hν0 : 0 < ν) (hν1 : ν < 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (n : ℕ) (hn : 2 ≤ n), N ≤ n → Even n →
      ∀ (z : Fin n → ℝ) (hz : ∀ i, z i = 1 ∨ z i = -1), ∑ i, z i = 0 →
      ∀ (hsize : d * (1 + γ) ≤ n),
        1 - 2 * Real.exp (-c * n) ≤
          (KS1694Graph.sbmLaw (by omega : 0 < n) d γ hd.le ⟨hγ0.le, hγ1⟩ z hz hsize).real
            {ω | 2 * (ksMargin η ν : ℝ) ≤
                value (ksGamma K η : ℝ) η
                    (KSCert.certQBits B ℓ k t (KSCert.certK₀ B t) s₀ ω) -
                  cappedValue (ksGamma K η : ℝ) ν η
                    (KSCert.certQBits B ℓ k t (KSCert.certK₀ B t) s₀ ω) ∧
              ∀ X ∈ feasibleSet (ksGamma K η : ℝ),
                penalizedScore η (KSCert.certQBits B ℓ k t (KSCert.certK₀ B t) s₀ ω) X =
                    value (ksGamma K η : ℝ) η
                      (KSCert.certQBits B ℓ k t (KSCert.certK₀ B t) s₀ ω) →
                  (ksSignal K η : ℝ) < ⟪KS1694Rounding.normalizedPlanted z,
                    X.toEuclideanLin (KS1694Rounding.normalizedPlanted z)⟫} := by
  have hηR : (0 : ℝ) < η := by exact_mod_cast hη
  have hKR : (0 : ℝ) < K := by exact_mod_cast hη.trans_le hηK
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hνR : (0 : ℝ) < ν := by exact_mod_cast hν0
  have hν1R : (ν : ℝ) < 1 := by exact_mod_cast hν1
  set ρ : ℝ := Real.sqrt ((η : ℝ) / (2 * K)) with hρdef
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
  have hρeq : ρ ^ 2 = (η : ℝ) / (2 * K) := Real.sq_sqrt (by positivity)
  have hΓ : ((ksGamma K η : ℚ) : ℝ) = 2 + 4 * (K : ℝ) / η := by
    simp only [ksGamma, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]
  have hh : 2 * ((ksMargin η ν : ℚ) : ℝ) = (η : ℝ) * ν / 8 := by
    simp only [ksMargin]
    push_cast
    ring
  have hb : ((ksSignal K η : ℚ) : ℝ) = ρ ^ 2 / 8 := by
    rw [hρeq]
    simp only [ksSignal]
    push_cast
    ring
  have hΔ : 0 < (2 + 4 * (K : ℝ) / η) * L := by positivity
  refine ⟨KS1694UsefulGraph.sourceRate d ((2 + 4 * (K : ℝ) / η) * L) η ν ρ,
    KS1694UsefulGraph.sourceRate_pos hd hΔ hηR hνR hρ, ?_⟩
  obtain ⟨N₁, hN₁⟩ := hcert (1 / 2) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (restricted_sets_eventually_nonempty hν1R hρ)
  refine ⟨max N₁ N₂, fun n hn hNn hev z hz hsum hsize => ?_⟩
  obtain ⟨_, hνsize, hρsize⟩ := hN₂ n (le_of_max_le_right hNn)
  have hQ : ∀ ω : KS1694Graph.GraphBits n,
      (KSCert.certQBits B ℓ k t (KSCert.certK₀ B t) s₀ ω).IsHermitian := fun ω =>
    (isHermitian_iff_isSymm _).mpr
      (KSCert.certQ_isSymm B ℓ k t (KSCert.certK₀ B t) s₀ (KSCert.graphOfBits ω))
  have hc := hN₁ n hn (le_of_max_le_left hNn) hev z hz hsum hsize hQ
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hc
  have h811 := lemma8_11_sbm hn d γ K L η ν ρ hd ⟨hγ0.le, hγ1⟩ hKR hLR hηR hνR hρ hρeq
    hνsize hρsize z hz hsize (KSCert.certQBits B ℓ k t (KSCert.certK₀ B t) s₀) hQ
    (fun G i => hrow n G i) (fun i G H hGH => hedge n i G H hGH) hc
  have : IsProbabilityMeasure
      (KS1694Graph.sbmLaw (by omega : 0 < n) d γ hd.le ⟨hγ0.le, hγ1⟩ z hz hsize) :=
    KS1694Graph.sbmLaw_probability _ d γ _ _ z hz hsize
  refine h811.trans (measureReal_mono ?_ (measure_ne_top _ _))
  rintro ω ⟨hgap, hsig, _⟩
  rw [Set.mem_ofPred_eq, hΓ, hh, hb]
  exact ⟨hgap, hsig⟩

/-- The real sign vector of a labelling has entries `±1`. -/
private theorem mainSign_cases {n : ℕ} (x : KSMain.Label n) (i : Fin n) :
    KSMain.sign (x i) = 1 ∨ KSMain.sign (x i) = -1 := by
  cases x i <;> simp [KSMain.sign]

/-- The labelling read off from the real signs of `x` is `x`. -/
private theorem labelOfSigns_mainSign {n : ℕ} (x : KSMain.Label n) :
    KSCert.labelOfSigns (fun i => KSMain.sign (x i)) = x := by
  funext i
  unfold KSCert.labelOfSigns
  cases h : x i <;> norm_num [KSMain.sign, h]

/-- Lemma A.25, statistical part (A.29), under the SBM law of the main statement on
`KSMain.Graph n`, for every balanced labelling `x` and planted vector `x/√n`. -/
theorem lemmaA25_useful_event_main {d γ : ℝ} (hd : 0 < d) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (B ℓ k : ℕ) (t s₀ : ℝ) (K L η : ℚ) (hη : 0 < η) (hηK : η ≤ K) (hL : 0 < L)
    (hrow : ∀ (n : ℕ) (ω : KS1694Graph.GraphBits n) (i : Fin n),
      ∑ j, |KSCert.certQBits B ℓ k t (KSCert.certK₀ B t) s₀ ω i j| ≤ (K : ℝ))
    (hedge : ∀ (n : ℕ) (i : Fin (n.choose 2)) (ω ω' : KS1694Graph.GraphBits n),
      (∀ j, j ≠ i → ω j = ω' j) →
      entrywiseL1 (KSCert.certQBits B ℓ k t (KSCert.certK₀ B t) s₀ ω -
        KSCert.certQBits B ℓ k t (KSCert.certK₀ B t) s₀ ω') ≤ (L : ℝ))
    (hcert : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (n : ℕ) (hn : 2 ≤ n), N ≤ n → Even n →
      ∀ (z : Fin n → ℝ) (hz : ∀ i, z i = 1 ∨ z i = -1), ∑ i, z i = 0 →
      ∀ (hsize : d * (1 + γ) ≤ n)
        (hQ : ∀ ω : KS1694Graph.GraphBits n,
          (KSCert.certQBits B ℓ k t (KSCert.certK₀ B t) s₀ ω).IsHermitian),
        1 - ε ≤ (KS1694Graph.sbmLaw (by omega : 0 < n) d γ hd.le ⟨hγ0.le, hγ1⟩ z hz hsize).real
          (certificateEvent hn (η : ℝ) (KSCert.certQBits B ℓ k t (KSCert.certK₀ B t) s₀) hQ
            (KS1694Rounding.normalizedPlanted z)))
    (ν : ℚ) (hν0 : 0 < ν) (hν1 : ν < 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ∀ x : KSMain.Label n, KSMain.Balanced x → d * (1 + γ) ≤ n →
        1 - 2 * Real.exp (-c * n) ≤
          KSMain.eventProb (KSMain.sbmLaw d γ x)
            {G | 2 * (ksMargin η ν : ℝ) ≤
                value (ksGamma K η : ℝ) η (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G) -
                  cappedValue (ksGamma K η : ℝ) ν η
                    (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G) ∧
              ∀ X ∈ feasibleSet (ksGamma K η : ℝ),
                penalizedScore η (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G) X =
                    value (ksGamma K η : ℝ) η (KSCert.certQ B ℓ k t (KSCert.certK₀ B t) s₀ G) →
                  (ksSignal K η : ℝ) <
                    ⟪KS1694Rounding.normalizedPlanted (fun i => KSMain.sign (x i)),
                      X.toEuclideanLin
                        (KS1694Rounding.normalizedPlanted (fun i => KSMain.sign (x i)))⟫} := by
  obtain ⟨c, hc, N, hN⟩ := lemmaA25_useful_event hd hγ0 hγ1 B ℓ k t s₀ K L η hη hηK hL
    hrow hedge hcert ν hν0 hν1
  refine ⟨c, hc, max N 2, fun n hNn hev x hx hsize => ?_⟩
  have hn : 2 ≤ n := le_of_max_le_right hNn
  have h := hN n hn (le_of_max_le_left hNn) hev (fun i => KSMain.sign (x i)) (mainSign_cases x)
    hx hsize
  have hmeas := KSCert.sbmLaw_map_graphOfBits (by omega : 0 < n) d γ hd.le ⟨hγ0.le, hγ1⟩
    (fun i => KSMain.sign (x i)) (mainSign_cases x) hsize
  rw [labelOfSigns_mainSign] at hmeas
  rw [KSCert.eventProb_sbmLaw, ← hmeas,
    map_measureReal_apply (measurable_of_finite _) (Set.toFinite _).measurableSet]
  exact h

/-- **Lemma A.25 for the actual certificate.** With Lemma 8.6 as the only hypothesis about
graphs, there are certificate parameters and rational bounds `K, L, η` such that, for every
rational `ν ∈ (0, 1)`, with `Γ = 2 + 4K/η`, `Δ = Γ L`, `h = ην/16`, `b = η/(16K)`, the
numerical depth (A.27) computed from any certified lower optima (Lemma A.24) has edge
sensitivity at most one on every graph, vanishes off `C = {A_G > h}`, satisfies (A.28),
and the useful-graph event (A.29) fails with probability at most `2 e^{-cn}`. -/
theorem lemmaA25 {d γ : ℝ} (hd : 0 < d) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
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
  obtain ⟨B, ℓ, k, t, s₀, K, L, η, _hk, hη, hηK, hL, hrow, hedge, hcert⟩ :=
    rationalCertificate hd hγ0 hγ1 h86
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
  refine ⟨B, ℓ, k, t, s₀, K, L, η, hη, hηK, hL, hrowG, hedgeG,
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

end LemmaA25

end PurePrivacy1694.KSGlue
