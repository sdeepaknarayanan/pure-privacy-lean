import SparseMean.Score
import SparseMean.Radius

/-!
# Privacy of Algorithm 10.19 (proof of Theorem 10.1, "Privacy")

For every fixed linear sketch `A`, the transcript `(L̂, θ)` of steps 3 and 4 has a probability
law, and this law is pure `ε`-differentially private: the coarse and the fine crossing runs are
`ε/4`-private (Lemmas 10.11–10.12), the sampler of step 4 is `ε/2`-private for every fixed `L̂`
(Lemma 10.15 and the exponential mechanism), and the masses multiply (adaptive composition).
Post-processing by any measurable map preserves the guarantee.
-/

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

namespace SparseMean

variable {F : CertFamily} {n d m : ℕ}

/-- The weight `exp(-ε S_{X,L}(θ)/4)` of step 4. -/
def thetaWeight (F : CertFamily) {n d m : ℕ} (k : ℕ) (R η ε Crob : ℝ)
    (A : Vec d →ₗ[ℝ] Vec m) (X : Fin n → Vec d) (L : ℝ) (θ : Vec m) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(ε / 4) * score F k R η A X L (delta0 Crob η) θ))

theorem thetaLaw_eq (k : ℕ) (R η ε Crob : ℝ) (A : Vec d →ₗ[ℝ] Vec m) (X : Fin n → Vec d)
    (L : ℝ) : thetaLaw F k R η ε Crob A X L =
      gibbs (Metric.closedBall 0 (3 * R)) (thetaWeight F k R η ε Crob A X L) := rfl

theorem volume_Theta_pos {R : ℝ} (hR : 0 < R) :
    0 < volume (Metric.closedBall (0 : Vec m) (3 * R)) :=
  Metric.measure_closedBall_pos _ _ (by linarith)

theorem volume_Theta_ne_top (R : ℝ) : volume (Metric.closedBall (0 : Vec m) (3 * R)) ≠ ⊤ :=
  measure_closedBall_lt_top.ne

/-- The normalizer of step 4 is positive and finite. -/
theorem thetaZ_pos_finite (k : ℕ) {R η ε Crob : ℝ} (hR : 0 < R) (hε : 0 ≤ ε)
    (A : Vec d →ₗ[ℝ] Vec m) (X : Fin n → Vec d) (L : ℝ) :
    ∫⁻ θ in Metric.closedBall (0 : Vec m) (3 * R), thetaWeight F k R η ε Crob A X L θ ≠ 0 ∧
    ∫⁻ θ in Metric.closedBall (0 : Vec m) (3 * R), thetaWeight F k R η ε Crob A X L θ ≠ ⊤ := by
  constructor
  · refine ne_of_gt (lt_of_lt_of_le ?_ (lintegral_mono (g := thetaWeight F k R η ε Crob A X L)
      (f := fun _ => ENNReal.ofReal (Real.exp (-(ε / 4) * n))) fun θ => ?_))
    · rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
        (volume_Theta_pos hR).ne'
    · refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      have : (score F k R η A X L (delta0 Crob η) θ : ℝ) ≤ n := by
        exact_mod_cast score_le_n k R η A X L _ θ
      nlinarith
  · refine ne_top_of_le_ne_top (b := ∫⁻ _θ in Metric.closedBall (0 : Vec m) (3 * R), 1) ?_
      (lintegral_mono fun θ => ?_)
    · rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, one_mul]
      exact volume_Theta_ne_top R
    · rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 ?_)
      have : (0 : ℝ) ≤ score F k R η A X L (delta0 Crob η) θ := Nat.cast_nonneg _
      nlinarith

theorem thetaLaw_isProbability (k : ℕ) {R η ε Crob : ℝ} (hR : 0 < R) (hε : 0 ≤ ε)
    (A : Vec d →ₗ[ℝ] Vec m) (X : Fin n → Vec d) (L : ℝ) :
    IsProbabilityMeasure (thetaLaw F k R η ε Crob A X L) := by
  obtain ⟨h0, htop⟩ := thetaZ_pos_finite (F := F) k hR hε A X L (η := η) (Crob := Crob)
  exact gibbs_isProbability h0 htop

/-- Step 4 is `ε/2`-private for every fixed `L` (exponential mechanism with a score of
sensitivity `1`, Lemma 10.15). -/
theorem thetaLaw_le {k : ℕ} {R η ε Crob : ℝ} (hε : 0 ≤ ε) {A : Vec d →ₗ[ℝ] Vec m}
    {X X' : Fin n → Vec d} (hXX : Neighbor X X') (L : ℝ) (B : Set (Vec m)) :
    thetaLaw F k R η ε Crob A X L B ≤
      ENNReal.ofReal (Real.exp (ε / 2)) * thetaLaw F k R η ε Crob A X' L B := by
  have hw : ∀ (Y Y' : Fin n → Vec d), Neighbor Y Y' → ∀ θ,
      thetaWeight F k R η ε Crob A Y L θ ≤
        ENNReal.ofReal (Real.exp (ε / 4)) * thetaWeight F k R η ε Crob A Y' L θ := by
    intro Y Y' hYY θ
    unfold thetaWeight
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := (abs_le.1 (score_abs_sub_le (F := F) (k := k) (R := R) (η := η) (A := A) hYY L
      (delta0 Crob η) θ))
    nlinarith [this.1, this.2]
  have h := gibbs_le_of_le (Θ := Metric.closedBall (0 : Vec m) (3 * R))
    (g := thetaWeight F k R η ε Crob A X L) (g' := thetaWeight F k R η ε Crob A X' L)
    ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' (hw X X' hXX)
    (hw X' X (neighbor_symm hXX)) B
  have e : ENNReal.ofReal (Real.exp (ε / 4)) * ENNReal.ofReal (Real.exp (ε / 4)) =
      ENNReal.ofReal (Real.exp (ε / 2)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; ring_nf
  rw [thetaLaw_eq, thetaLaw_eq, ← e]
  exact h

theorem measurable_pair (L : ℝ) : Measurable fun θ : Vec m => (L, θ) :=
  measurable_const.prodMk measurable_id

theorem algLaw_apply (k : ℕ) (R η ε Crob : ℝ) (A : Vec d →ₗ[ℝ] Vec m) (X : Fin n → Vec d)
    {B : Set (ℝ × Vec m)} (hB : MeasurableSet B) :
    algLaw F k R η ε Crob A X B =
      ∑ q : Fin (coarseJ R + 1) × Fin (fineJ Crob η + 1),
        ENNReal.ofReal (coarseMass F k R η ε A X q.1 * fineMass F k R η ε Crob A X q.1 q.2) *
          thetaLaw F k R η ε Crob A X (radiusOf k Crob η q.1 q.2)
            ((fun θ => (radiusOf k Crob η q.1 q.2, θ)) ⁻¹' B) := by
  unfold algLaw
  rw [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_apply, Measure.map_apply (measurable_pair _) hB, smul_eq_mul]

/-- The radius masses sum to one. -/
theorem sum_radiusMass (k : ℕ) (R η ε Crob : ℝ) (A : Vec d →ₗ[ℝ] Vec m) (X : Fin n → Vec d) :
    ∑ q : Fin (coarseJ R + 1) × Fin (fineJ Crob η + 1),
      coarseMass F k R η ε A X q.1 * fineMass F k R η ε Crob A X q.1 q.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, sum_fineMass, mul_one]
  exact sum_coarseMass k R η ε A X

/-- Steps 3 and 4 have a probability law on every data set. -/
theorem algLaw_isProbability (k : ℕ) {R η ε Crob : ℝ} (hR : 0 < R) (hε : 0 ≤ ε)
    (A : Vec d →ₗ[ℝ] Vec m) (X : Fin n → Vec d) :
    IsProbabilityMeasure (algLaw F k R η ε Crob A X) := by
  constructor
  rw [algLaw_apply k R η ε Crob A X MeasurableSet.univ]
  simp_rw [Set.preimage_univ]
  have : ∀ q : Fin (coarseJ R + 1) × Fin (fineJ Crob η + 1),
      thetaLaw F k R η ε Crob A X (radiusOf k Crob η q.1 q.2) Set.univ = 1 := fun q => by
    have := thetaLaw_isProbability (F := F) k (η := η) (Crob := Crob) hR hε A X
      (radiusOf k Crob η q.1 q.2)
    exact measure_univ
  simp_rw [this, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun q _ =>
    mul_nonneg (coarseMass_nonneg k R η ε A X _) (fineMass_nonneg k R η ε Crob A X _ _),
    sum_radiusMass, ENNReal.ofReal_one]

/-- **Privacy of Algorithm 10.19** (proof of Theorem 10.1): for every fixed sketch `A`, the law of
the transcript `(L̂, θ)` is pure `ε`-differentially private. -/
theorem algLaw_pureDP (k : ℕ) {R η ε Crob : ℝ} (hη : 0 < η) (hη8 : η ≤ 1 / 8) (hR : 0 ≤ R)
    (hε : 0 ≤ ε) (hC : 0 ≤ Crob) (A : Vec d →ₗ[ℝ] Vec m) :
    PureDP Neighbor (fun X : Fin n → Vec d => algLaw F k R η ε Crob A X) ε := by
  intro X X' hXX B hB
  simp only
  rw [algLaw_apply k R η ε Crob A X hB, algLaw_apply k R η ε Crob A X' hB, Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  have hp : coarseMass F k R η ε A X q.1 * fineMass F k R η ε Crob A X q.1 q.2 ≤
      Real.exp (ε / 2) * (coarseMass F k R η ε A X' q.1 * fineMass F k R η ε Crob A X' q.1 q.2) := by
    have h1 := coarseMass_le (F := F) (k := k) (A := A) hXX hη hη8 hR hε q.1
    have h2 := fineMass_le (F := F) (k := k) (A := A) hXX hη hη8 hR hε hC q.1 q.2
    have e : Real.exp (ε / 2) = Real.exp (ε / 4) * Real.exp (ε / 4) := by
      rw [← Real.exp_add]; ring_nf
    rw [e]
    calc coarseMass F k R η ε A X q.1 * fineMass F k R η ε Crob A X q.1 q.2
        ≤ (Real.exp (ε / 4) * coarseMass F k R η ε A X' q.1) *
            (Real.exp (ε / 4) * fineMass F k R η ε Crob A X' q.1 q.2) :=
          mul_le_mul h1 h2 (fineMass_nonneg k R η ε Crob A X _ _) (by
            have := coarseMass_nonneg (F := F) k R η ε A X' q.1; positivity)
      _ = _ := by ring
  have ht := thetaLaw_le (F := F) (k := k) (R := R) (η := η) (Crob := Crob) (A := A) hε hXX
    (radiusOf k Crob η q.1 q.2) ((fun θ => (radiusOf k Crob η q.1 q.2, θ)) ⁻¹' B)
  calc ENNReal.ofReal (coarseMass F k R η ε A X q.1 * fineMass F k R η ε Crob A X q.1 q.2) *
        thetaLaw F k R η ε Crob A X (radiusOf k Crob η q.1 q.2)
          ((fun θ => (radiusOf k Crob η q.1 q.2, θ)) ⁻¹' B)
      ≤ ENNReal.ofReal (Real.exp (ε / 2) *
          (coarseMass F k R η ε A X' q.1 * fineMass F k R η ε Crob A X' q.1 q.2)) *
        (ENNReal.ofReal (Real.exp (ε / 2)) * thetaLaw F k R η ε Crob A X'
          (radiusOf k Crob η q.1 q.2) ((fun θ => (radiusOf k Crob η q.1 q.2, θ)) ⁻¹' B)) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hp) ht
    _ = ENNReal.ofReal (Real.exp ε) *
        (ENNReal.ofReal (coarseMass F k R η ε A X' q.1 * fineMass F k R η ε Crob A X' q.1 q.2) *
          thetaLaw F k R η ε Crob A X' (radiusOf k Crob η q.1 q.2)
            ((fun θ => (radiusOf k Crob η q.1 q.2, θ)) ⁻¹' B)) := by
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
        have : ENNReal.ofReal (Real.exp ε) =
            ENNReal.ofReal (Real.exp (ε / 2)) * ENNReal.ofReal (Real.exp (ε / 2)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_halves]
        rw [this]; ring

/-- Post-processing (Fact 6.3, `fact:dp-closure`): a measurable function of an `ε`-private
output is `ε`-private. -/
theorem PureDP.map {D Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {Adj : D → D → Prop} {P : D → Measure Ω} {ε : ℝ} (h : PureDP Adj P ε) {f : Ω → Ω'}
    (hf : Measurable f) : PureDP Adj (fun X => (P X).map f) ε := by
  intro X X' hXX B hB
  simp only
  rw [Measure.map_apply hf hB, Measure.map_apply hf hB]
  exact h hXX _ (hf hB)

end SparseMean
