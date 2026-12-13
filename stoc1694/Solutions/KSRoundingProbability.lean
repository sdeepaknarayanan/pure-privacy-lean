import Solutions.KSRounding
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Independent clipped rounding and its Hoeffding guarantee

Submitted paper 1694, Lemma 8.3, printed pp. 65–66 (PDF pp. 66–67).
The product Bernoulli measure below is the actual rounding law, not an assumed
concentration oracle. Its coordinate independence and boundedness yield the tail
through Mathlib's Hoeffding lemma and independent-sum concentration theorem.
The generic bias-law interface also applies to the coordinate rounding used in
the proof of Proposition A.23, printed p. 250. Dyadic finite-bit approximation
and the rest of the weak-recovery algorithm are outside this file's scope.
-/

namespace KS1694Rounding

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι]

def bitSign (b : Bool) : ℝ := if b then 1 else -1

theorem bitSign_binary (b : Bool) : bitSign b = 1 ∨ bitSign b = -1 := by
  cases b <;> simp [bitSign]

def biasProbability (b : ℝ) (hb : b ∈ Set.Icc (-1) 1) : unitInterval :=
  ⟨(1 + b) / 2, by constructor <;> linarith [hb.1, hb.2]⟩

def coordinateLaw (b : ι → ℝ) (hb : ∀ i, b i ∈ Set.Icc (-1) 1) (i : ι) : Measure Bool :=
  bernoulliMeasure true false (biasProbability (b i) (hb i))

instance coordinateLaw_probability (b : ι → ℝ) (hb : ∀ i, b i ∈ Set.Icc (-1) 1) (i : ι) :
    IsProbabilityMeasure (coordinateLaw b hb i) := by
  unfold coordinateLaw
  infer_instance

/-- Independent coordinate coins with success probability `(1+bᵢ)/2`. -/
def roundingLaw (b : ι → ℝ) (hb : ∀ i, b i ∈ Set.Icc (-1) 1) : Measure (ι → Bool) :=
  Measure.pi (coordinateLaw b hb)

instance roundingLaw_probability (b : ι → ℝ) (hb : ∀ i, b i ∈ Set.Icc (-1) 1) :
    IsProbabilityMeasure (roundingLaw b hb) := by
  unfold roundingLaw
  infer_instance

/-- The normalized overlap between the output binary labels and planted binary labels. -/
def overlap (z : ι → ℝ) (ω : ι → Bool) : ℝ :=
  (∑ i, bitSign (ω i) * z i) / Fintype.card ι

theorem integral_coordinate (b : ι → ℝ) (hb : ∀ i, b i ∈ Set.Icc (-1) 1) (i : ι) :
    ∫ ω, bitSign (ω i) ∂roundingLaw b hb = b i := by
  unfold roundingLaw
  rw [integral_comp_eval (by exact (measurable_of_countable bitSign).aestronglyMeasurable)]
  rw [coordinateLaw, integral_bernoulliMeasure]
  simp [biasProbability, bitSign]
  ring

theorem integral_overlap (b z : ι → ℝ) (hb : ∀ i, b i ∈ Set.Icc (-1) 1) :
    ∫ ω, overlap z ω ∂roundingLaw b hb = (∑ i, b i * z i) / Fintype.card ι := by
  unfold overlap
  rw [integral_div, integral_finsetSum]
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_mul_const, integral_coordinate]
  · intro i _
    exact Integrable.of_finite

private theorem signed_bit_mem_Icc (σ z : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hz : z = 1 ∨ z = -1) (b : Bool) : σ * z * bitSign b ∈ Set.Icc (-1) 1 := by
  rcases hσ with rfl | rfl <;> rcases hz with rfl | rfl <;> cases b <;> norm_num [bitSign]

def centeredCoordinate (b z : ι → ℝ) (σ : ℝ) (i : ι) (ω : ι → Bool) : ℝ :=
  σ * z i * b i - σ * z i * bitSign (ω i)

theorem centered_independent (b z : ι → ℝ)
    (hb : ∀ i, b i ∈ Set.Icc (-1) 1) (σ : ℝ) :
    iIndepFun (centeredCoordinate b z σ) (roundingLaw b hb) := by
  exact iIndepFun_pi (X := fun i β => σ * z i * b i - σ * z i * bitSign β)
    (fun i => (measurable_of_countable _).aemeasurable)

/-- Hoeffding's lemma is applied to the actual bounded coordinate, with variance
proxy `1`: the interval is exactly `[-1,1]`. -/
theorem centered_subgaussian (b z : ι → ℝ)
    (hb : ∀ i, b i ∈ Set.Icc (-1) 1) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hz : ∀ i, z i = 1 ∨ z i = -1) (i : ι) :
    HasSubgaussianMGF (centeredCoordinate b z σ i) 1 (roundingLaw b hb) := by
  have hmean : (∫ ω, -(σ * z i * bitSign (ω i)) ∂roundingLaw b hb) = -(σ * z i * b i) := by
    rw [integral_neg, integral_const_mul, integral_coordinate]
  have hbounded : ∀ᵐ ω ∂roundingLaw b hb,
      -(σ * z i * bitSign (ω i)) ∈ Set.Icc (-1 : ℝ) 1 := by
    apply Filter.Eventually.of_forall
    intro ω
    have hh := signed_bit_mem_Icc σ (z i) hσ (hz i) (ω i)
    constructor <;> linarith [hh.1, hh.2]
  have hg := hasSubgaussianMGF_of_mem_Icc
    (X := fun ω => -(σ * z i * bitSign (ω i)))
    (μ := roundingLaw b hb) (a := (-1 : ℝ)) (b := (1 : ℝ))
    (measurable_of_countable _).aemeasurable hbounded
  have heq : (fun ω => -(σ * z i * bitSign (ω i)) -
      ∫ ω, -(σ * z i * bitSign (ω i)) ∂roundingLaw b hb) = centeredCoordinate b z σ i := by
    funext ω
    rw [hmean]
    unfold centeredCoordinate
    ring
  rw [heq] at hg
  norm_num at hg
  exact hg

/-- The signed-mean condition suffices for the absolute-overlap expectation guarantee. -/
theorem expectation_abs_ge_of_mean (b z : ι → ℝ)
    (hb : ∀ i, b i ∈ Set.Icc (-1) 1) (σ m : ℝ)
    (hn : 0 < Fintype.card ι) (hσ : σ = 1 ∨ σ = -1)
    (hmean : m * (Fintype.card ι : ℝ) ≤ ∑ i, σ * z i * b i) :
    m ≤ ∫ ω, |overlap z ω| ∂roundingLaw b hb := by
  have hnR : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  have hs : (∑ i, σ * z i * b i) = σ * ∑ i, b i * z i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hlow : m ≤ σ * ∫ ω, overlap z ω ∂roundingLaw b hb := by
    rw [integral_overlap, ← mul_div_assoc]
    apply (le_div_iff₀ hnR).mpr
    simpa only [hs] using hmean
  have habs : σ * (∫ ω, overlap z ω ∂roundingLaw b hb) ≤
      |∫ ω, overlap z ω ∂roundingLaw b hb| := by
    rcases hσ with rfl | rfl
    · simpa using le_abs_self (∫ ω, overlap z ω ∂roundingLaw b hb)
    · simpa using neg_le_abs (∫ ω, overlap z ω ∂roundingLaw b hb)
  exact hlow.trans (habs.trans abs_integral_le_integral_abs)

/-- The actual independent Bernoulli law has the paper's one-sided Hoeffding tail.
This theorem derives concentration rather than taking it as a hypothesis. -/
theorem overlap_lower_tail_of_mean (b z : ι → ℝ)
    (hb : ∀ i, b i ∈ Set.Icc (-1) 1) (σ m t : ℝ)
    (hn : 0 < Fintype.card ι) (hσ : σ = 1 ∨ σ = -1)
    (hz : ∀ i, z i = 1 ∨ z i = -1) (ht : 0 < t)
    (hmean : m * (Fintype.card ι : ℝ) ≤ ∑ i, σ * z i * b i) :
    (roundingLaw b hb).real {ω | |overlap z ω| < m - t} ≤
      Real.exp (-(Fintype.card ι : ℝ) * t ^ 2 / 2) := by
  classical
  have hnR : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  have hcon := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (centered_independent b z hb σ) (s := Finset.univ) (c := fun _ => (1 : NNReal))
    (fun i _ => centered_subgaussian b z hb σ hσ hz i)
    (ε := (Fintype.card ι : ℝ) * t) (by positivity)
  have hsubset : {ω | |overlap z ω| < m - t} ⊆
      {ω | (Fintype.card ι : ℝ) * t ≤ ∑ i, centeredCoordinate b z σ i ω} := by
    intro ω hω
    have horient : σ * overlap z ω ≤ |overlap z ω| := by
      rcases hσ with rfl | rfl
      · simpa using le_abs_self (overlap z ω)
      · simpa using neg_le_abs (overlap z ω)
    have hlt : σ * (∑ i, bitSign (ω i) * z i) < (m - t) * (Fintype.card ι : ℝ) := by
      apply (div_lt_iff₀ hnR).mp
      simpa only [overlap, mul_div_assoc] using horient.trans_lt hω
    have hs : (∑ i, centeredCoordinate b z σ i ω) =
        (∑ i, σ * z i * b i) - σ * ∑ i, bitSign (ω i) * z i := by
      simp only [centeredCoordinate, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    change (Fintype.card ι : ℝ) * t ≤ _
    rw [hs]
    linarith
  have htail : (roundingLaw b hb).real
      {ω | (Fintype.card ι : ℝ) * t ≤ ∑ i, centeredCoordinate b z σ i ω} ≤
      Real.exp (-((Fintype.card ι : ℝ) * t) ^ 2 / (2 * (Fintype.card ι : ℝ))) := by
    simpa using hcon
  calc
    _ ≤ Real.exp (-((Fintype.card ι : ℝ) * t) ^ 2 / (2 * (Fintype.card ι : ℝ))) :=
      (measureReal_mono hsubset).trans htail
    _ = _ := by congr 1; field_simp [hnR.ne']

/-- The clipping algorithm's law depends only on the input and the public accuracy,
never on the unknown planted labeling or its proof-only orientation. -/
def clippedLaw (a : ℝ) (y : ι → ℝ) : Measure (ι → Bool) :=
  roundingLaw (biases a y) (fun i => clip_mem_Icc (2 * a * y i))

instance clippedLaw_probability (a : ℝ) (y : ι → ℝ) :
    IsProbabilityMeasure (clippedLaw a y) := by
  exact roundingLaw_probability (biases a y) (fun i => clip_mem_Icc (2 * a * y i))

/-- Lemma 8.3's expectation guarantee in scaled coordinates. -/
theorem clipped_expectation_abs (a : ℝ) (y z : ι → ℝ)
    (hn : 0 < Fintype.card ι) (ha : 0 ≤ a)
    (hz : ∀ i, z i = 1 ∨ z i = -1)
    (hnorm : ∑ i, y i ^ 2 ≤ (Fintype.card ι : ℝ))
    (hcorr : a * (Fintype.card ι : ℝ) ≤ |∑ i, y i * z i|) :
    a ^ 2 ≤ ∫ ω, |overlap z ω| ∂clippedLaw a y := by
  obtain ⟨σ, hσ, hmean⟩ := exists_orientation_bias_sum a y z ha hz hnorm hcorr
  apply expectation_abs_ge_of_mean (biases a y) z _ σ (a ^ 2) hn hσ
  convert hmean using 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The exact exponential tail in the proof of Lemma 8.3. -/
theorem clipped_lower_tail (a t : ℝ) (y z : ι → ℝ)
    (hn : 0 < Fintype.card ι) (ha : 0 ≤ a)
    (hz : ∀ i, z i = 1 ∨ z i = -1)
    (hnorm : ∑ i, y i ^ 2 ≤ (Fintype.card ι : ℝ))
    (hcorr : a * (Fintype.card ι : ℝ) ≤ |∑ i, y i * z i|) (ht : 0 < t) :
    (clippedLaw a y).real {ω | |overlap z ω| < a ^ 2 - t} ≤
      Real.exp (-(Fintype.card ι : ℝ) * t ^ 2 / 2) := by
  obtain ⟨σ, hσ, hmean⟩ := exists_orientation_bias_sum a y z ha hz hnorm hcorr
  apply overlap_lower_tail_of_mean (biases a y) z _ σ (a ^ 2) t hn hσ hz ht
  convert hmean using 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem overlap_success_of_failure (μ : Measure (ι → Bool)) [IsProbabilityMeasure μ]
    (z : ι → ℝ) (r δ : ℝ) (hfail : μ.real {ω | |overlap z ω| < r} ≤ δ) :
    1 - δ ≤ μ.real {ω | r ≤ |overlap z ω|} := by
  have hcomp := measureReal_add_measureReal_compl
    (μ := μ) (s := {ω | |overlap z ω| < r}) (Set.to_countable _).measurableSet
  have heq : {ω | |overlap z ω| < r}ᶜ = {ω | r ≤ |overlap z ω|} := by
    ext ω
    simp
  rw [heq] at hcomp
  simp only [probReal_univ] at hcomp
  linarith

/-- The explicit high-probability statement in Lemma 8.3, for every `δ ∈ (0,1)`. -/
theorem clipped_success_probability (a δ : ℝ) (y z : ι → ℝ)
    (hn : 0 < Fintype.card ι) (ha : 0 ≤ a)
    (hz : ∀ i, z i = 1 ∨ z i = -1)
    (hnorm : ∑ i, y i ^ 2 ≤ (Fintype.card ι : ℝ))
    (hcorr : a * (Fintype.card ι : ℝ) ≤ |∑ i, y i * z i|)
    (hδ : 0 < δ ∧ δ < 1) :
    1 - δ ≤ (clippedLaw a y).real
      {ω | a ^ 2 - Real.sqrt (2 * Real.log (1 / δ) / Fintype.card ι) ≤ |overlap z ω|} := by
  have hnR : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ.1).mpr hδ.2)
  have harg : 0 < 2 * Real.log (1 / δ) / (Fintype.card ι : ℝ) := by positivity
  have htail := clipped_lower_tail a (Real.sqrt (2 * Real.log (1 / δ) / Fintype.card ι))
    y z hn ha hz hnorm hcorr (Real.sqrt_pos.mpr harg)
  apply overlap_success_of_failure (clippedLaw a y) z _ δ
  have hexponent : -(Fintype.card ι : ℝ) *
      (Real.sqrt (2 * Real.log (1 / δ) / Fintype.card ι)) ^ 2 / 2 = Real.log δ := by
    rw [Real.sq_sqrt harg.le, one_div, Real.log_inv]
    field_simp [hnR.ne']
  simpa only [hexponent, Real.exp_log hδ.1] using htail

/-- The final `a²/2` guarantee, including the degenerate case `a=0`. -/
theorem clipped_half_signal_probability (a : ℝ) (y z : ι → ℝ)
    (hn : 0 < Fintype.card ι) (ha : 0 ≤ a)
    (hz : ∀ i, z i = 1 ∨ z i = -1)
    (hnorm : ∑ i, y i ^ 2 ≤ (Fintype.card ι : ℝ))
    (hcorr : a * (Fintype.card ι : ℝ) ≤ |∑ i, y i * z i|) :
    1 - Real.exp (-(Fintype.card ι : ℝ) * a ^ 4 / 8) ≤
      (clippedLaw a y).real {ω | a ^ 2 / 2 ≤ |overlap z ω|} := by
  by_cases haz : a = 0
  · simp [haz]
  have ha2 : 0 < a ^ 2 / 2 := by positivity
  have htail := clipped_lower_tail a (a ^ 2 / 2) y z hn ha hz hnorm hcorr ha2
  apply overlap_success_of_failure (clippedLaw a y) z (a ^ 2 / 2)
  have hthreshold : a ^ 2 - a ^ 2 / 2 = a ^ 2 / 2 := by ring
  have hexponent : -(Fintype.card ι : ℝ) * (a ^ 2 / 2) ^ 2 / 2 =
      -(Fintype.card ι : ℝ) * a ^ 4 / 8 := by ring
  simpa only [hthreshold, hexponent] using htail

section SourceCoordinates

open scoped RealInnerProductSpace

variable {n : ℕ}

/-- The normalized planted vector `z/sqrt(n)` for binary planted labels. -/
def normalizedPlanted (z : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => z i / Real.sqrt n)

/-- The vector output of Lemma 8.3; every coordinate is exactly `±1/sqrt(n)`. -/
def normalizedOutput (ω : Fin n → Bool) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => bitSign (ω i) / Real.sqrt n)

theorem normalizedOutput_binary (ω : Fin n → Bool) (i : Fin n) :
    normalizedOutput ω i = 1 / Real.sqrt n ∨ normalizedOutput ω i = -1 / Real.sqrt n := by
  rcases bitSign_binary (ω i) with h | h <;> simp [normalizedOutput, h]

/-- Normalizing both binary vectors gives exactly the average sign overlap. -/
theorem normalized_overlap_eq (z : Fin n → ℝ) (ω : Fin n → Bool) :
    ⟪normalizedOutput ω, normalizedPlanted z⟫ = overlap z ω := by
  have hdiv (s t : ℝ) : (s / Real.sqrt n) * (t / Real.sqrt n) = s * t / (n : ℝ) := by
    rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg n)]
  simp only [normalizedOutput, normalizedPlanted, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Pi.star_apply, star_trivial, hdiv]
  rw [← Finset.sum_div]
  simp only [overlap, Fintype.card_fin]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The exact independent rounding law in the source, with bias
`clip (2*a*sqrt(n)*xᵢ)`. -/
def sourceLaw (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Measure (Fin n → Bool) :=
  clippedLaw a (fun i => Real.sqrt n * x i)

instance sourceLaw_probability (a : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsProbabilityMeasure (sourceLaw a x) :=
  clippedLaw_probability a (fun i => Real.sqrt n * x i)

private theorem source_scaled_hypotheses (hn : 0 < n) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℝ) (hx : ‖x‖ ≤ 1)
    (hcorr : a ≤ |⟪x, normalizedPlanted z⟫|) :
    (∑ i, (Real.sqrt n * x i) ^ 2 ≤ (Fintype.card (Fin n) : ℝ)) ∧
      a * (Fintype.card (Fin n) : ℝ) ≤ |∑ i, (Real.sqrt n * x i) * z i| := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
  have hsquare : (Real.sqrt (n : ℝ)) ^ 2 = n := Real.sq_sqrt hnR.le
  have hnorm : ∑ i, x i ^ 2 ≤ 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq]
    nlinarith [norm_nonneg x]
  have hinner : ⟪x, normalizedPlanted z⟫ = (∑ i, x i * z i) / Real.sqrt n := by
    simp only [normalizedPlanted, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Pi.star_apply, star_trivial]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  constructor
  · simp only [mul_pow, ← Finset.mul_sum, hsquare, Fintype.card_fin]
    nlinarith
  · have hsum : (∑ i, (Real.sqrt n * x i) * z i) =
        (n : ℝ) * ⟪x, normalizedPlanted z⟫ := by
      rw [hinner, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      field_simp [hsqrt.ne']
      nlinarith [congrArg (fun r : ℝ => r * (x i * z i)) hsquare]
    rw [hsum, abs_mul, abs_of_pos hnR]
    simpa [Fintype.card_fin, mul_comm] using mul_le_mul_of_nonneg_left hcorr hnR.le

/-- The expectation assertion of Lemma 8.3 in the paper's Euclidean coordinates.
The conclusion's `overlap` equals the inner product of the normalized output and
planted vector by `normalized_overlap_eq`. -/
theorem lemma8_3_expectation (hn : 0 < n) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℝ)
    (ha : 0 ≤ a) (hz : ∀ i, z i = 1 ∨ z i = -1) (hx : ‖x‖ ≤ 1)
    (hcorr : a ≤ |⟪x, normalizedPlanted z⟫|) :
    a ^ 2 ≤ ∫ ω, |overlap z ω| ∂sourceLaw a x := by
  obtain ⟨henergy, hsignal⟩ := source_scaled_hypotheses hn a x z hx hcorr
  exact clipped_expectation_abs a (fun i => Real.sqrt n * x i) z
    (by simpa using hn) ha hz henergy hsignal

/-- The source's exponential tail, derived for the actual product rounding law. -/
theorem lemma8_3_tail (hn : 0 < n) (a t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℝ)
    (ha : 0 ≤ a) (hz : ∀ i, z i = 1 ∨ z i = -1) (hx : ‖x‖ ≤ 1)
    (hcorr : a ≤ |⟪x, normalizedPlanted z⟫|) (ht : 0 < t) :
    (sourceLaw a x).real {ω | |overlap z ω| < a ^ 2 - t} ≤
      Real.exp (-(n : ℝ) * t ^ 2 / 2) := by
  obtain ⟨henergy, hsignal⟩ := source_scaled_hypotheses hn a x z hx hcorr
  simpa only [Fintype.card_fin, sourceLaw] using clipped_lower_tail a t
    (fun i => Real.sqrt n * x i) z (by simpa using hn) ha hz henergy hsignal ht

/-- The `δ`-parameterized probability assertion of Lemma 8.3. -/
theorem lemma8_3_success_probability (hn : 0 < n) (a δ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℝ)
    (ha : 0 ≤ a) (hz : ∀ i, z i = 1 ∨ z i = -1) (hx : ‖x‖ ≤ 1)
    (hcorr : a ≤ |⟪x, normalizedPlanted z⟫|) (hδ : 0 < δ ∧ δ < 1) :
    1 - δ ≤ (sourceLaw a x).real
      {ω | a ^ 2 - Real.sqrt (2 * Real.log (1 / δ) / n) ≤ |overlap z ω|} := by
  obtain ⟨henergy, hsignal⟩ := source_scaled_hypotheses hn a x z hx hcorr
  simpa only [Fintype.card_fin, sourceLaw] using clipped_success_probability a δ
    (fun i => Real.sqrt n * x i) z (by simpa using hn) ha hz henergy hsignal hδ

/-- The source's final constant-overlap guarantee, including `a=0`. -/
theorem lemma8_3_half_signal (hn : 0 < n) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (z : Fin n → ℝ)
    (ha : 0 ≤ a) (hz : ∀ i, z i = 1 ∨ z i = -1) (hx : ‖x‖ ≤ 1)
    (hcorr : a ≤ |⟪x, normalizedPlanted z⟫|) :
    1 - Real.exp (-(n : ℝ) * a ^ 4 / 8) ≤
      (sourceLaw a x).real {ω | a ^ 2 / 2 ≤ |overlap z ω|} := by
  obtain ⟨henergy, hsignal⟩ := source_scaled_hypotheses hn a x z hx hcorr
  simpa only [Fintype.card_fin, sourceLaw] using clipped_half_signal_probability a
    (fun i => Real.sqrt n * x i) z (by simpa using hn) ha hz henergy hsignal

end SourceCoordinates

end

end KS1694Rounding
