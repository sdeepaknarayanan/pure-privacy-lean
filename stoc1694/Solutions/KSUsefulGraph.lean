import Solutions.KSSparseConcentration
import Solutions.KSScoreSensitivity

/-!
# Exponential useful-graph bounds from the matrix-certificate event

Source: submitted STOC 2027 paper 1694, “Pure privacy for structured problems
in polynomial time”, Lemma 8.11, printed page 72 (PDF page 73), and Lemma A.25,
printed pages 230–231 (PDF pages 231–232).

The upstream matrix-certificate probability and its two deterministic gap
bounds remain explicit inputs.  The expectation lower bounds, exponential
concentration, union bound, and exclusion of low-signal exact optimizers are
proved here.  In particular, the certificate probability is not replaced by
an assumed expectation or assumed exponential useful-graph probability.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Matrix

namespace KS1694UsefulGraph

noncomputable section

/-- A nonnegative function dominates its certificate-event lower bound in the
actual integral.  No conditional expectation is introduced. -/
theorem integral_lower_of_event {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω → ℝ) (C : Set Ω) (a : ℝ) (hf : ∀ x, 0 ≤ f x)
    (hC : ∀ x ∈ C, a ≤ f x) :
    a * μ.real C ≤ ∫ x, f x ∂μ := by
  classical
  have hmeas : MeasurableSet C := C.to_countable.measurableSet
  calc
    _ = ∫ x, C.indicator (fun _ => a) x ∂μ := by
      rw [integral_indicator_const a hmeas]
      simp only [smul_eq_mul]
      ring
    _ ≤ _ := by
      apply integral_mono (Integrable.of_finite) (Integrable.of_finite)
      intro x
      by_cases hx : x ∈ C
      · simpa [Set.indicator_of_mem hx] using hC x hx
      · simpa [Set.indicator_of_notMem hx] using hf x

/-- The exponent coefficient is a positive public constant, independent of
the number of vertices and the planted labels. -/
def gapRate (d Δ q : ℝ) : ℝ :=
  q ^ 2 / (2 * (d * (2 * Δ) ^ 2 + (2 * Δ) * q / 3))

theorem gapRate_pos {d Δ q : ℝ} (hd : 0 < d) (hΔ : 0 < Δ) (hq : 0 < q) :
    0 < gapRate d Δ q := by
  unfold gapRate
  positivity

/-- Amplifying the constant-probability certificate to an exponential gap
bound, using the actual independent-edge Bernstein theorem. -/
theorem gap_failure_le {n : ℕ} (hn : 0 < n)
    (p : Fin (n.choose 2) → unitInterval)
    (f : (Fin (n.choose 2) → Bool) → ℝ) (C : Set (Fin (n.choose 2) → Bool))
    {d Δ q : ℝ} (hd : 0 < d) (hΔ : 0 < Δ) (hq : 0 < q)
    (hp : ∀ i, (p i : ℝ) ≤ 2 * d / n)
    (hf : KS1694SparseConcentration.CoordinateBound f (2 * Δ / n))
    (hf0 : ∀ x, 0 ≤ f x) (hcert : ∀ x ∈ C, 4 * q ≤ f x)
    (hprob : 1 / 2 ≤ (KS1694SparseConcentration.law p).real C) :
    (KS1694SparseConcentration.law p).real {x | f x < q} ≤
      Real.exp (-gapRate d Δ q * n) := by
  have hint := integral_lower_of_event (KS1694SparseConcentration.law p) f C (4 * q) hf0 hcert
  have hprob' := mul_le_mul_of_nonneg_left hprob (show 0 ≤ 4 * q by positivity)
  have hmean : 2 * q ≤ ∫ x, f x ∂KS1694SparseConcentration.law p := by
    nlinarith
  have htail := KS1694SparseConcentration.lemma8_4 hn p f hd
    (show 0 < 2 * Δ by positivity) hq hp hf
  calc
    _ ≤ (KS1694SparseConcentration.law p).real
        {x | f x ≤ (∫ y, f y ∂KS1694SparseConcentration.law p) - q} := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro x hx
      change f x ≤ _
      change f x < q at hx
      linarith
    _ ≤ _ := htail
    _ = _ := by
      congr 1
      unfold gapRate
      ring

def usefulSet {Ω : Type*} (A J : Ω → ℝ) (qA qJ : ℝ) : Set Ω :=
  {x | qA ≤ A x ∧ qJ ≤ J x}

/-- Two gap bounds hold simultaneously with explicit constant `C_g = 2`. -/
theorem useful_failure_le {n : ℕ} (hn : 0 < n)
    (p : Fin (n.choose 2) → unitInterval)
    (A J : (Fin (n.choose 2) → Bool) → ℝ) (C : Set (Fin (n.choose 2) → Bool))
    {d Δ qA qJ : ℝ} (hd : 0 < d) (hΔ : 0 < Δ) (hqA : 0 < qA) (hqJ : 0 < qJ)
    (hp : ∀ i, (p i : ℝ) ≤ 2 * d / n)
    (hA : KS1694SparseConcentration.CoordinateBound A (2 * Δ / n))
    (hJ : KS1694SparseConcentration.CoordinateBound J (2 * Δ / n))
    (hA0 : ∀ x, 0 ≤ A x) (hJ0 : ∀ x, 0 ≤ J x)
    (hCA : ∀ x ∈ C, 4 * qA ≤ A x) (hCJ : ∀ x ∈ C, 4 * qJ ≤ J x)
    (hprob : 1 / 2 ≤ (KS1694SparseConcentration.law p).real C) :
    (KS1694SparseConcentration.law p).real (usefulSet A J qA qJ)ᶜ ≤
      2 * Real.exp (-min (gapRate d Δ qA) (gapRate d Δ qJ) * n) := by
  have hbad : (usefulSet A J qA qJ)ᶜ = {x | A x < qA} ∪ {x | J x < qJ} := by
    ext x
    simp only [usefulSet, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union,
      not_and_or, not_le]
  have h1 := gap_failure_le hn p A C hd hΔ hqA hp hA hA0 hCA hprob
  have h2 := gap_failure_le hn p J C hd hΔ hqJ hp hJ hJ0 hCJ hprob
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have he1 : Real.exp (-gapRate d Δ qA * n) ≤
      Real.exp (-min (gapRate d Δ qA) (gapRate d Δ qJ) * n) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hn0
  have he2 : Real.exp (-gapRate d Δ qJ * n) ≤
      Real.exp (-min (gapRate d Δ qA) (gapRate d Δ qJ) * n) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hn0
  rw [hbad]
  exact (measureReal_union_le _ _).trans ((add_le_add (h1.trans he1) (h2.trans he2)).trans_eq (by ring))

/-- The useful event has probability at least the stated exponential bound. -/
theorem useful_probability_ge {n : ℕ} (hn : 0 < n)
    (p : Fin (n.choose 2) → unitInterval)
    (A J : (Fin (n.choose 2) → Bool) → ℝ) (C : Set (Fin (n.choose 2) → Bool))
    {d Δ qA qJ : ℝ} (hd : 0 < d) (hΔ : 0 < Δ) (hqA : 0 < qA) (hqJ : 0 < qJ)
    (hp : ∀ i, (p i : ℝ) ≤ 2 * d / n)
    (hA : KS1694SparseConcentration.CoordinateBound A (2 * Δ / n))
    (hJ : KS1694SparseConcentration.CoordinateBound J (2 * Δ / n))
    (hA0 : ∀ x, 0 ≤ A x) (hJ0 : ∀ x, 0 ≤ J x)
    (hCA : ∀ x ∈ C, 4 * qA ≤ A x) (hCJ : ∀ x ∈ C, 4 * qJ ≤ J x)
    (hprob : 1 / 2 ≤ (KS1694SparseConcentration.law p).real C) :
    1 - 2 * Real.exp (-min (gapRate d Δ qA) (gapRate d Δ qJ) * n) ≤
      (KS1694SparseConcentration.law p).real (usefulSet A J qA qJ) := by
  have hfail := useful_failure_le hn p A J C hd hΔ hqA hqJ hp hA hJ hA0 hJ0 hCA hCJ hprob
  have hsum := measureReal_add_measureReal_compl
    (μ := KS1694SparseConcentration.law p) (usefulSet A J qA qJ).to_countable.measurableSet
  rw [probReal_univ] at hsum
  linarith

/-- Restricted attained maxima give nonnegative gaps. -/
theorem optimum_gap_nonneg {α : Type*} (S T : Set α) (score : α → ℝ)
    {V W : ℝ} (hTS : T ⊆ S) (hV : IsGreatest (score '' S) V)
    (hW : IsGreatest (score '' T) W) : 0 ≤ V - W := by
  obtain ⟨x, hx, hscore⟩ := hW.1
  have h := hV.2 ⟨x, hTS hx, hscore⟩
  linarith

/-- Both optima refer to the same graph-independent feasible sets.  Their
coordinate sensitivities add, giving the source's `2Δ/n` gap sensitivity. -/
theorem optimum_gap_coordinateBound {N : ℕ} {α : Type*}
    (S T : Set α) (score : (Fin N → Bool) → α → ℝ)
    (V W : (Fin N → Bool) → ℝ) {c : ℝ} (hTS : T ⊆ S)
    (hV : ∀ x, IsGreatest (score x '' S) (V x))
    (hW : ∀ x, IsGreatest (score x '' T) (W x))
    (hscore : ∀ a ∈ S, KS1694SparseConcentration.CoordinateBound (fun x => score x a) c) :
    KS1694SparseConcentration.CoordinateBound (fun x => V x - W x) (2 * c) := by
  intro i x y hxy
  have hV' := PurePrivacy1694KSCertifiedDepth.optimum_sensitivity_of_common_feasible
    S (score x) (score y) (V x) (V y) c (hV x) (hV y)
    (fun a ha => hscore a ha i x y hxy)
  have hW' := PurePrivacy1694KSCertifiedDepth.optimum_sensitivity_of_common_feasible
    T (score x) (score y) (W x) (W y) c (hW x) (hW y)
    (fun a ha => hscore a (hTS ha) i x y hxy)
  rcases abs_le.mp hV' with ⟨hVl, hVu⟩
  rcases abs_le.mp hW' with ⟨hWl, hWu⟩
  apply abs_le.mpr
  constructor <;> linarith

/-- A strictly positive restricted-max gap excludes every exact optimizer
from the low-signal feasible set, not merely a selected optimizer. -/
theorem every_optimizer_signal_gt {α : Type*} (S : Set α) (score signal : α → ℝ)
    {V W b : ℝ} (hV : IsGreatest (score '' S) V)
    (hW : IsGreatest (score '' {x ∈ S | signal x ≤ b}) W) (hgap : 0 < V - W) :
    ∀ x ∈ S, score x = V → b < signal x := by
  intro x hx hopt
  by_contra hbad
  have hs : signal x ≤ b := le_of_not_gt hbad
  have hle : V ≤ W := hW.2 ⟨x, ⟨hx, hs⟩, hopt⟩
  linarith

/-- Matrix form of the optimizer consequence, with the paper's actual PSD,
trace-one, diagonal-capped feasible set and planted quadratic form. -/
theorem every_sdp_optimizer_signal_gt {n : ℕ} (Γ η b : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) {V W : ℝ}
    (hV : IsGreatest (PurePrivacy1694KSScoreSensitivity.penalizedScore η Q ''
      PurePrivacy1694KSScoreSensitivity.feasibleSet Γ) V)
    (hW : IsGreatest (PurePrivacy1694KSScoreSensitivity.penalizedScore η Q ''
      {X ∈ PurePrivacy1694KSScoreSensitivity.feasibleSet Γ | dotProduct v (X *ᵥ v) ≤ b}) W)
    (hgap : 0 < V - W) :
    ∀ X ∈ PurePrivacy1694KSScoreSensitivity.feasibleSet Γ,
      PurePrivacy1694KSScoreSensitivity.penalizedScore η Q X = V →
      b < dotProduct v (X *ᵥ v) :=
  every_optimizer_signal_gt _ _ _ hV hW hgap

/-- The exact source thresholds, with a uniform, strictly positive rate. -/
def sourceRate (d Δ η ν ρ : ℝ) : ℝ :=
  min (gapRate d Δ (η * ν / 8)) (gapRate d Δ (η * ρ ^ 2 / 128))

theorem sourceRate_pos {d Δ η ν ρ : ℝ} (hd : 0 < d) (hΔ : 0 < Δ)
    (hη : 0 < η) (hν : 0 < ν) (hρ : 0 < ρ) : 0 < sourceRate d Δ η ν ρ := by
  unfold sourceRate
  exact lt_min (gapRate_pos hd hΔ (by positivity)) (gapRate_pos hd hΔ (by positivity))

/-- The two statistical bounds in Lemma 8.11 / (A.29), before replacing the
positive `J` bound by its exact-optimizer consequence. -/
theorem source_useful_probability_ge {n : ℕ} (hn : 0 < n)
    (p : Fin (n.choose 2) → unitInterval)
    (A J : (Fin (n.choose 2) → Bool) → ℝ) (C : Set (Fin (n.choose 2) → Bool))
    {d Δ η ν ρ : ℝ} (hd : 0 < d) (hΔ : 0 < Δ)
    (hη : 0 < η) (hν : 0 < ν) (hρ : 0 < ρ)
    (hp : ∀ i, (p i : ℝ) ≤ 2 * d / n)
    (hA : KS1694SparseConcentration.CoordinateBound A (2 * Δ / n))
    (hJ : KS1694SparseConcentration.CoordinateBound J (2 * Δ / n))
    (hA0 : ∀ x, 0 ≤ A x) (hJ0 : ∀ x, 0 ≤ J x)
    (hCA : ∀ x ∈ C, η * ν / 2 ≤ A x) (hCJ : ∀ x ∈ C, η * ρ ^ 2 / 32 ≤ J x)
    (hprob : 1 / 2 ≤ (KS1694SparseConcentration.law p).real C) :
    1 - 2 * Real.exp (-sourceRate d Δ η ν ρ * n) ≤
      (KS1694SparseConcentration.law p).real
        {x | η * ν / 8 ≤ A x ∧ η * ρ ^ 2 / 128 ≤ J x} := by
  apply useful_probability_ge hn p A J C hd hΔ (by positivity) (by positivity)
    hp hA hJ hA0 hJ0 _ _ hprob
  · intro x hx
    have h := hCA x hx
    linarith
  · intro x hx
    have h := hCJ x hx
    linarith

/-- Data for an arbitrary planted-label family.  No asymptotic or spectral
certificate assertion is included in this data. -/
structure GapData (n : ℕ) where
  p : Fin (n.choose 2) → unitInterval
  A : (Fin (n.choose 2) → Bool) → ℝ
  J : (Fin (n.choose 2) → Bool) → ℝ
  certificate : Set (Fin (n.choose 2) → Bool)

/-- Deterministic source hypotheses, separated from the upstream probability
of the matrix-certificate event. -/
structure GapConditions {n : ℕ} (D : GapData n) (d Δ η ν ρ : ℝ) : Prop where
  edgeProbability : ∀ i, (D.p i : ℝ) ≤ 2 * d / n
  sensitiveA : KS1694SparseConcentration.CoordinateBound D.A (2 * Δ / n)
  sensitiveJ : KS1694SparseConcentration.CoordinateBound D.J (2 * Δ / n)
  nonnegativeA : ∀ x, 0 ≤ D.A x
  nonnegativeJ : ∀ x, 0 ≤ D.J x
  certificateA : ∀ x ∈ D.certificate, η * ν / 2 ≤ D.A x
  certificateJ : ∀ x ∈ D.certificate, η * ρ ^ 2 / 32 ≤ D.J x

/-- The whole useful-graph implication for actual attained maxima.  Gap
nonnegativity and sensitivity are derived from the fixed feasible sets and
score sensitivity; no assumptions about the expectations or exponential
failure probabilities are introduced.  The signal can be instantiated by the
planted quadratic form on the source's actual matrix feasible set. -/
theorem source_optimizer_probability_ge {n : ℕ} {α : Type*} (hn : 0 < n)
    (p : Fin (n.choose 2) → unitInterval)
    (S T : Set α) (score : (Fin (n.choose 2) → Bool) → α → ℝ) (signal : α → ℝ)
    (V W U : (Fin (n.choose 2) → Bool) → ℝ) (C : Set (Fin (n.choose 2) → Bool))
    {d Δ η ν ρ b : ℝ} (hd : 0 < d) (hΔ : 0 < Δ)
    (hη : 0 < η) (hν : 0 < ν) (hρ : 0 < ρ)
    (hp : ∀ i, (p i : ℝ) ≤ 2 * d / n) (hTS : T ⊆ S)
    (hV : ∀ x, IsGreatest (score x '' S) (V x))
    (hW : ∀ x, IsGreatest (score x '' T) (W x))
    (hU : ∀ x, IsGreatest (score x '' {a ∈ S | signal a ≤ b}) (U x))
    (hscore : ∀ a ∈ S,
      KS1694SparseConcentration.CoordinateBound (fun x => score x a) (Δ / n))
    (hCA : ∀ x ∈ C, η * ν / 2 ≤ V x - W x)
    (hCJ : ∀ x ∈ C, η * ρ ^ 2 / 32 ≤ V x - U x)
    (hprob : 1 / 2 ≤ (KS1694SparseConcentration.law p).real C) :
    1 - 2 * Real.exp (-sourceRate d Δ η ν ρ * n) ≤
      (KS1694SparseConcentration.law p).real
        {x | η * ν / 8 ≤ V x - W x ∧ ∀ a ∈ S, score x a = V x → b < signal a} := by
  have hUS : {a ∈ S | signal a ≤ b} ⊆ S := fun _ h => h.1
  have hA : KS1694SparseConcentration.CoordinateBound (fun x => V x - W x) (2 * Δ / n) := by
    convert optimum_gap_coordinateBound S T score V W hTS hV hW hscore using 1 <;> ring
  have hJ : KS1694SparseConcentration.CoordinateBound (fun x => V x - U x) (2 * Δ / n) := by
    convert optimum_gap_coordinateBound S {a ∈ S | signal a ≤ b} score V U
      hUS hV hU hscore using 1 <;> ring
  have hA0 : ∀ x, 0 ≤ V x - W x := fun x => optimum_gap_nonneg S T (score x) hTS (hV x) (hW x)
  have hJ0 : ∀ x, 0 ≤ V x - U x := fun x =>
    optimum_gap_nonneg S {a ∈ S | signal a ≤ b} (score x) hUS (hV x) (hU x)
  have h := source_useful_probability_ge hn p (fun x => V x - W x) (fun x => V x - U x)
    C hd hΔ hη hν hρ hp hA hJ hA0 hJ0 hCA hCJ hprob
  apply h.trans
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  refine ⟨hx.1, ?_⟩
  have hgap : 0 < V x - U x := (show 0 < η * ρ ^ 2 / 128 by positivity).trans_le hx.2
  exact every_optimizer_signal_gt S (score x) signal (hV x) (hU x) hgap

/-- Uniformity in the planted labels is retained.  The certificate probability
is an explicit eventual input; the exponential useful-graph conclusion is
derived with one positive constant that depends only on public parameters. -/
theorem eventually_uniform_useful_probability_ge {Labels : ℕ → Type*}
    (D : ∀ n, Labels n → GapData n) {d Δ η ν ρ : ℝ}
    (hd : 0 < d) (hΔ : 0 < Δ) (hη : 0 < η) (hν : 0 < ν) (hρ : 0 < ρ)
    (hconditions : ∀ᶠ n : ℕ in atTop, ∀ label, GapConditions (D n label) d Δ η ν ρ)
    (hcertificate : ∀ᶠ n : ℕ in atTop, ∀ label,
      1 / 2 ≤ (KS1694SparseConcentration.law (D n label).p).real (D n label).certificate) :
    0 < sourceRate d Δ η ν ρ ∧
    ∀ᶠ n : ℕ in atTop, ∀ label,
      1 - 2 * Real.exp (-sourceRate d Δ η ν ρ * n) ≤
        (KS1694SparseConcentration.law (D n label).p).real
          {x | η * ν / 8 ≤ (D n label).A x ∧ η * ρ ^ 2 / 128 ≤ (D n label).J x} := by
  refine ⟨sourceRate_pos hd hΔ hη hν hρ, ?_⟩
  filter_upwards [hconditions, hcertificate, eventually_gt_atTop 0] with n hcond hcert hn
  intro label
  have h := hcond label
  exact source_useful_probability_ge hn (D n label).p (D n label).A (D n label).J
    (D n label).certificate hd hΔ hη hν hρ h.edgeProbability h.sensitiveA h.sensitiveJ
    h.nonnegativeA h.nonnegativeJ h.certificateA h.certificateJ (hcert label)

end

end KS1694UsefulGraph
