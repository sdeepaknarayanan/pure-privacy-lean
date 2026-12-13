import Solutions.SBMPartialUtility
import Solutions.SBMPartialPenalized

set_option autoImplicit false

/-!
# The numerical sketch bound feeds the finite recovery law

The sampler stores the unnormalized sketch point, while the RIP statement is
in normalized coordinates. The bridge uses the positive part penalty to
construct the witness required by `a22_utility`.
-/

open MeasureTheory
open scoped ENNReal Matrix
open PurePrivacy1694.KSMain

namespace PurePrivacy1694.SBMPartial

variable {n p : ℕ}

/-- Normalizing the stored point gives exactly the residual used by A.18. -/
theorem residual_eq_eNorm (ξ : Fin p → Fin n → Fin n → Bool)
    (X : Matrix (Fin n) (Fin n) ℝ) (w : SketchSpace p) :
    residual ξ X w =
      PurePrivacy1694.Cited.eNorm (fun k => KSMain.signSketch ξ X k - (Real.sqrt p)⁻¹ * w k) := by
  let v : Fin p → ℝ := fun k => KSMain.signSketch ξ X k - (Real.sqrt p)⁻¹ * w k
  let c := (Real.sqrt (p : ℝ))⁻¹
  have hLp : WithLp.toLp 2 v = c • (rawSketch ξ X - w) := by
    ext i
    change v i = c * (rawSketch ξ X i - w i)
    simp only [v, rawSketch, KSMain.signSketch, c, mul_sub]
  have hNorm : PurePrivacy1694.Cited.eNorm v = ‖(WithLp.toLp 2 v : SketchSpace p)‖ := by
    unfold PurePrivacy1694.Cited.eNorm
    rw [← EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v)]
    exact Real.sqrt_sq (norm_nonneg _)
  change residual ξ X w = PurePrivacy1694.Cited.eNorm v
  rw [hNorm, hLp, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by dsimp [c]; positivity)]
  simp only [residual, c, div_eq_mul_inv]
  ring

/-- The precise finite sampler bound at tail parameter (t=n). -/
noncomputable def a22ScoreSlack (n C₀ : ℕ) (ε₀ : ℚ) : ℝ :=
  (16 / (ε₀ : ℝ)) * (((C₀ * n : ℕ) : ℝ) * Real.log 2 + n + 1)

/-- The penalty coefficient of the finite implementation. -/
noncomputable def a22Penalty (n C₀ : ℕ) (ε₀ : ℚ) : ℝ :=
  128 * ((C₀ : ℝ) + 1) * n / (ε₀ : ℝ)

theorem a22ScoreSlack_bound (hn : 2 ≤ n) (C₀ : ℕ) {ε₀ : ℚ} (hε₀ : 0 < ε₀) :
    a22ScoreSlack n C₀ ε₀ ≤ 24 * ((C₀ : ℝ) + 1) * n / (ε₀ : ℝ) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hεR : (0 : ℝ) < ε₀ := by exact_mod_cast hε₀
  have hlog : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hcn : 0 ≤ (C₀ : ℝ) * n := by positivity
  have h := mul_le_mul_of_nonneg_left hlog hcn
  unfold a22ScoreSlack
  push_cast
  calc
    _ ≤ (16 / (ε₀ : ℝ)) * ((3 / 2 : ℝ) * ((C₀ : ℝ) + 1) * n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [hnR, h, hcn]
    _ = _ := by ring

theorem sketchWitness_of_penalizedScore (hn : 2 ≤ n) (C₀ : ℕ) {ε₀ : ℚ} (hε₀ : 0 < ε₀)
    (G : Graph n) (ξ : Fin (C₀ * n) → Fin n → Fin n → Bool) (w : SketchSpace (C₀ * n))
    (hscore : empiricalOpt G - a22ScoreSlack n C₀ ε₀ ≤
      penalizedScore G ξ (a22Penalty n C₀ ε₀) w) :
    sketchWitness G ξ (fun k => (Real.sqrt (C₀ * n : ℕ))⁻¹ * w k) (a22ScoreSlack n C₀ ε₀) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hεR : (0 : ℝ) < ε₀ := by exact_mod_cast hε₀
  let Λ := a22Penalty n C₀ ε₀
  let u := a22ScoreSlack n C₀ ε₀
  have hΛ : 0 < Λ := by
    dsimp [Λ, a22Penalty]
    positivity
  obtain ⟨X, hX, he, -⟩ := penalizedScore_is_max G ξ Λ w
  obtain ⟨hscoreX, hres⟩ := penalized_witness G ξ hΛ w u hscore hX he
  have hu := a22ScoreSlack_bound hn C₀ hε₀
  have hratio : u / Λ ≤ 3 / 16 := by
    apply (div_le_iff₀ hΛ).mpr
    dsimp [u, Λ, a22Penalty]
    exact hu.trans_eq (by ring)
  refine ⟨X, hX, hscoreX, ?_⟩
  rw [← residual_eq_eNorm]
  linarith only [hres, hratio]

/-- The finite score tail implies the witness tail used by the law assembly. -/
theorem sketchWitness_tail_of_penalizedScore (hn : 2 ≤ n) (C₀ : ℕ)
    {ε₀ : ℚ} (hε₀ : 0 < ε₀) (G : Graph n) (ξ : Fin (C₀ * n) → Fin n → Fin n → Bool)
    {W : Type*} (P : PMF W) (point : W → SketchSpace (C₀ * n)) :
    eventProb P {w | ¬ sketchWitness G ξ
        (fun k => (Real.sqrt (C₀ * n : ℕ))⁻¹ * point w k) (a22ScoreSlack n C₀ ε₀)} ≤
      eventProb P {w | a22ScoreSlack n C₀ ε₀ <
        empiricalOpt G - penalizedScore G ξ (a22Penalty n C₀ ε₀) (point w)} := by
  let E : Set W := {w | ¬ sketchWitness G ξ
    (fun k => (Real.sqrt (C₀ * n : ℕ))⁻¹ * point w k) (a22ScoreSlack n C₀ ε₀)}
  let F : Set W := {w | a22ScoreSlack n C₀ ε₀ <
    empiricalOpt G - penalizedScore G ξ (a22Penalty n C₀ ε₀) (point w)}
  change eventProb P E ≤ eventProb P F
  have h : E ⊆ F := by
    intro w hw
    have hbad : penalizedScore G ξ (a22Penalty n C₀ ε₀) (point w) <
        empiricalOpt G - a22ScoreSlack n C₀ ε₀ :=
      lt_of_not_ge fun hs => hw (sketchWitness_of_penalizedScore hn C₀ hε₀ G ξ (point w) hs)
    change a22ScoreSlack n C₀ ε₀ < empiricalOpt G -
      penalizedScore G ξ (a22Penalty n C₀ ε₀) (point w)
    linarith only [hbad]
  have huniv : P.toOuterMeasure Set.univ = 1 :=
    (P.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)
  have hfinite : P.toOuterMeasure F ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((MeasureTheory.measure_mono (Set.subset_univ F)).trans huniv.le)
  exact ENNReal.toReal_mono hfinite (MeasureTheory.measure_mono h)

end PurePrivacy1694.SBMPartial
