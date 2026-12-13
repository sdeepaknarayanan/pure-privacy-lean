import Solutions.KSCertifiedDirection
import Solutions.KSActualUsefulGraph

set_option autoImplicit false

/-!
The deterministic latent-score localization in submitted Lemma 8.12 (p.73)
and the repeated localization argument of Lemma A.26 (p.233). The score is an
actual attained maximum over the specified matrix feasible set. Its residual
and matrix-score errors are derived, not assumed. The exponential latent tail,
and the algorithm computing a rational center, are separate obligations.
-/

open scoped BigOperators Matrix RealInnerProductSpace
open PurePrivacy1694KSScoreSensitivity KS1694RIP KS1694Direction
open KS1694SDPExistence KS1694ActualUsefulGraph

namespace KS1694Latent

noncomputable section

variable {n : ℕ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

def regularization (h r : ℝ) : ℝ := h / (100 * (1 + r))
def residualWeight (h r : ℝ) : ℝ := 1 + 1000 * h / r ^ 2
def spectralTolerance (r : ℝ) : ℝ := r ^ 2 / 1000000

def latentObjective (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] F)
    (η a w : ℝ) (Q X : Matrix (Fin n) (Fin n) ℝ) (z : F) : ℝ :=
  penalizedScore η Q X - w * ‖A (flat X) - z‖ ^ 2 - a * ‖z‖ ^ 2

def latentScore (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] F)
    (Γ η a w : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (z : F) : ℝ :=
  sSup ((fun X => latentObjective A η a w Q X z) '' feasibleSet Γ)

theorem latentObjective_continuous
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] F)
    (η a w : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (z : F) :
    Continuous (fun X => latentObjective A η a w Q X z) := by
  unfold latentObjective
  have hs := penalizedScore_continuous η Q
  have hf : Continuous (flat : Matrix (Fin n) (Fin n) ℝ → _) := by
    unfold flat
    fun_prop
  exact (hs.sub (continuous_const.mul (((A.continuous.comp hf).sub
    continuous_const).norm.pow 2))).sub continuous_const

/-- Compactness proves attainment of the inner optimization in (8.24). -/
theorem latentScore_isGreatest
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] F)
    (Γ η a w : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (hne : (feasibleSet Γ : Set (Matrix (Fin n) (Fin n) ℝ)).Nonempty) (z : F) :
    IsGreatest ((fun X => latentObjective A η a w Q X z) '' feasibleSet Γ)
      (latentScore A Γ η a w Q z) := by
  obtain ⟨X,hX,hmax⟩ := (feasibleSet_compact Γ).exists_isMaxOn hne
    (latentObjective_continuous A η a w Q z).continuousOn
  have hg : IsGreatest ((fun X => latentObjective A η a w Q X z) '' feasibleSet Γ)
      (latentObjective A η a w Q X z) := by
    refine ⟨⟨X,hX,rfl⟩,?_⟩
    rintro _ ⟨Y,hY,rfl⟩
    exact hmax hY
  unfold latentScore
  rw [hg.csSup_eq]
  exact hg

/-- Evaluation at the sketch of any feasible matrix gives the comparison value
used by the localization proof; no optimizer-selection regularity is needed. -/
theorem baseline_lower
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] F)
    (Γ η a w δ : ℝ) (ha : 0 ≤ a) (hδ : 0 ≤ δ)
    (hRIP : RankTwoRIP A.toLinearMap δ)
    (Q Y : Matrix (Fin n) (Fin n) ℝ) (hY : Y ∈ feasibleSet Γ) :
    penalizedScore η Q Y - a * (1 + δ) ≤
      latentScore A Γ η a w Q (A (flat Y)) := by
  have hg := latentScore_isGreatest A Γ η a w Q ⟨Y,hY⟩ (A (flat Y))
  have he := hg.2 (show latentObjective A η a w Q Y (A (flat Y)) ∈
    (fun X => latentObjective A η a w Q X (A (flat Y))) '' feasibleSet Γ from
      ⟨Y,hY,rfl⟩)
  have hn := psd_sketch_norm A δ hδ hRIP Y hY.1 hY.2.1
  have hsq : ‖A (flat Y)‖ ^ 2 ≤ 1 + δ := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 + δ by linarith)
    nlinarith [norm_nonneg (A (flat Y)),Real.sqrt_nonneg (1 + δ)]
  have hm := mul_le_mul_of_nonneg_left hsq ha
  simpa only [latentObjective,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),
    mul_zero,sub_zero] using (show penalizedScore η Q Y - a * (1 + δ) ≤
      latentObjective A η a w Q Y (A (flat Y)) from by
        simp only [latentObjective,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),
          mul_zero,sub_zero]
        linarith).trans he

/-- The two errors are obtained from the same score comparison and the
nonnegativity of both penalties. -/
theorem near_baseline_has_small_errors
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] F)
    (Γ η h r : ℝ) (hh : 0 < h) (hr : 0 < r)
    (hRIP : RankTwoRIP A.toLinearMap r)
    (Q Y : Matrix (Fin n) (Fin n) ℝ) (hY : Y ∈ feasibleSet Γ)
    (hopt : ∀ X ∈ feasibleSet Γ, penalizedScore η Q X ≤ penalizedScore η Q Y)
    (z : F)
    (hnear : latentScore A Γ η (regularization h r) (residualWeight h r) Q (A (flat Y))
      - h / 100 ≤ latentScore A Γ η (regularization h r) (residualWeight h r) Q z) :
    ∃ X ∈ feasibleSet Γ,
      latentObjective A η (regularization h r) (residualWeight h r) Q X z =
        latentScore A Γ η (regularization h r) (residualWeight h r) Q z ∧
      penalizedScore η Q Y - penalizedScore η Q X ≤ h / 50 ∧
      residualWeight h r * ‖A (flat X) - z‖ ^ 2 ≤ h / 50 := by
  have ha : 0 ≤ regularization h r := by unfold regularization; positivity
  have hw : 0 ≤ residualWeight h r := by unfold residualWeight; positivity
  have hbase := baseline_lower A Γ η (regularization h r) (residualWeight h r)
    r ha hr.le hRIP Q Y hY
  have haeq : regularization h r * (1 + r) = h / 100 := by
    unfold regularization
    field_simp [ne_of_gt (show 0 < 1 + r by linarith)]
  rw [haeq] at hbase
  obtain ⟨X,hX,heq⟩ := (latentScore_isGreatest A Γ η (regularization h r)
    (residualWeight h r) Q ⟨Y,hY⟩ z).1
  have hscore := hopt X hX
  have hpen0 := mul_nonneg hw (sq_nonneg ‖A (flat X) - z‖)
  have hreg0 := mul_nonneg ha (sq_nonneg ‖z‖)
  refine ⟨X,hX,heq,?_,?_⟩ <;> unfold latentObjective at heq <;> linarith

theorem residual_radius (h r t : ℝ) (hh : 0 < h) (hr : 0 < r) (ht : 0 ≤ t)
    (hres : residualWeight h r * t ^ 2 ≤ h / 50) : t ≤ r / 200 := by
  have hid : residualWeight h r * t ^ 2 * r ^ 2 = (r ^ 2 + 1000 * h) * t ^ 2 := by
    unfold residualWeight
    field_simp [ne_of_gt hr]
  have hscaled := mul_le_mul_of_nonneg_right hres (sq_nonneg r)
  rw [hid] at hscaled
  have hc : h * (50000 * t ^ 2) ≤ h * r ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg t)]
  have ht2 := (mul_le_mul_iff_right₀ hh).mp hc
  nlinarith

theorem sketch_radius (r t : ℝ) (hr : 0 < r) (hrsmall : r ≤ 1 / 2000)
    (ht : 0 ≤ t) (hs : t ^ 2 < 10 * (1 + r) * spectralTolerance r) :
    t ≤ r / 200 := by
  have hc : 10 * (1 + r) / 1000000 ≤ (1 : ℝ) / 40000 := by linarith
  have hm := mul_le_mul_of_nonneg_right hc (sq_nonneg r)
  unfold spectralTolerance at hs
  nlinarith

/-- The deterministic conclusion of Lemma 8.12, with the exact parameters
from (8.19) and (8.23). Only comparison with the baseline sketch is required;
every point within `h/100` of the global maximum satisfies that comparison. -/
theorem near_optimal_latent_localization
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] F)
    (Γ η h r W : ℝ) (hη : 0 ≤ η) (hh : 0 < h) (hr : 0 < r)
    (hrsmall : r ≤ 1 / 2000) (hRIP : RankTwoRIP A.toLinearMap r)
    (Q Y : Matrix (Fin n) (Fin n) ℝ) (hY : Y ∈ feasibleSet Γ)
    (hopt : ∀ X ∈ feasibleSet Γ, penalizedScore η Q X ≤ penalizedScore η Q Y)
    (hW : IsGreatest (penalizedScore η Q '' cappedFeasibleSet Γ (spectralTolerance r)) W)
    (hgap : h < penalizedScore η Q Y - W) (j : Fin n)
    (hmax : ∀ i, hY.1.isHermitian.eigenvalues i ≤ hY.1.isHermitian.eigenvalues j)
    (z : F)
    (hnear : latentScore A Γ η (regularization h r) (residualWeight h r) Q (A (flat Y))
      - h / 100 ≤ latentScore A Γ η (regularization h r) (residualWeight h r) Q z) :
    ‖z - A (flat (projector (hY.1.isHermitian.eigenvectorBasis j)))‖ ≤ r / 100 := by
  obtain ⟨X,hX,_,hloss,hres⟩ := near_baseline_has_small_errors A Γ η h r hh hr hRIP
    Q Y hY hopt z hnear
  have hν0 : 0 ≤ spectralTolerance r := by unfold spectralTolerance; positivity
  have hν1 : spectralTolerance r < 1 := by unfold spectralTolerance; nlinarith
  have hnearX : penalizedScore η Q Y - h / 2 ≤ penalizedScore η Q X := by linarith
  have hsketch := certified_sketch_localization A.toLinearMap r hr.le hRIP
    Γ (spectralTolerance r) η h W hη hh hν0 hν1 Q Y hY hW hgap j hmax X hX hnearX
  have hsketchsmall := sketch_radius r _ hr hrsmall (norm_nonneg _) hsketch
  have hressmall := residual_radius h r _ hh hr (norm_nonneg _) hres
  rw [flat_sub,map_sub] at hsketchsmall
  have htriangle := norm_sub_le_norm_sub_add_norm_sub z (A (flat X))
    (A (flat (projector (hY.1.isHermitian.eigenvectorBasis j))))
  rw [norm_sub_rev z (A (flat X))] at htriangle
  change ‖A (flat X) - A (flat (projector (hY.1.isHermitian.eigenvectorBasis j)))‖ ≤
    r / 200 at hsketchsmall
  linarith

def publicCube (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {z | ∀ i, |z i| ≤ 3}

theorem publicCube_nonempty (m : ℕ) : (publicCube m).Nonempty := by
  refine ⟨0,?_⟩
  intro i
  simp

theorem publicCube_compact (m : ℕ) : IsCompact (publicCube m) := by
  have heq : publicCube m = WithLp.toLp 2 ''
      Set.Icc (fun _ : Fin m => (-3 : ℝ)) (fun _ : Fin m => (3 : ℝ)) := by
    ext z
    constructor
    · intro hz
      refine ⟨WithLp.ofLp z,⟨?_,?_⟩,WithLp.toLp_ofLp 2 z⟩
      · intro i
        exact (abs_le.mp (hz i)).1
      · intro i
        exact (abs_le.mp (hz i)).2
    · rintro ⟨x,hx,rfl⟩
      intro i
      exact abs_le.mpr ⟨hx.1 i,hx.2 i⟩
  rw [heq]
  exact isCompact_Icc.image (by fun_prop)

theorem latentObjective_joint_continuous
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] F)
    (η a w : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × F =>
      latentObjective A η a w Q p.1 p.2) := by
  unfold latentObjective
  have hs : Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × F =>
      penalizedScore η Q p.1) := (penalizedScore_continuous η Q).comp continuous_fst
  have hf : Continuous (fun p : Matrix (Fin n) (Fin n) ℝ × F => flat p.1) := by
    unfold flat
    fun_prop
  exact (hs.sub (continuous_const.mul (((A.continuous.comp hf).sub
    continuous_snd).norm.pow 2))).sub (continuous_const.mul (continuous_snd.norm.pow 2))

/-- The global latent maximum on the public cube is also attained. This is
proved by joint maximization on a compact product, without assuming a
continuous or regular choice of optimizing matrix. -/
theorem exists_global_latent_maximum {m : ℕ}
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Γ η a w : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (hne : (feasibleSet Γ : Set (Matrix (Fin n) (Fin n) ℝ)).Nonempty) :
    ∃ z ∈ publicCube m, ∀ y ∈ publicCube m,
      latentScore A Γ η a w Q y ≤ latentScore A Γ η a w Q z := by
  obtain ⟨p,hp,hmax⟩ := ((feasibleSet_compact Γ).prod (publicCube_compact m)).exists_isMaxOn
    (hne.prod (publicCube_nonempty m)) (latentObjective_joint_continuous A η a w Q).continuousOn
  change ∀ q ∈ feasibleSet Γ ×ˢ publicCube m,
    latentObjective A η a w Q q.1 q.2 ≤ latentObjective A η a w Q p.1 p.2 at hmax
  have heq : latentScore A Γ η a w Q p.2 = latentObjective A η a w Q p.1 p.2 := by
    have hg := latentScore_isGreatest A Γ η a w Q hne p.2
    apply le_antisymm
    · obtain ⟨X,hX,hv⟩ := hg.1
      dsimp only at hv
      rw [← hv]
      exact hmax (X,p.2) ⟨hX,hp.2⟩
    · exact hg.2 ⟨p.1,hp.1,rfl⟩
  refine ⟨p.2,hp.2,?_⟩
  intro y hy
  obtain ⟨X,hX,hv⟩ := (latentScore_isGreatest A Γ η a w Q hne y).1
  dsimp only at hv
  rw [← hv,heq]
  exact hmax (X,y) ⟨hX,hy⟩

theorem mem_publicCube_of_norm_le {m : ℕ} (z : EuclideanSpace ℝ (Fin m))
    (hz : ‖z‖ ≤ 3) : z ∈ publicCube m := by
  intro i
  have hc : |z i| ≤ ‖z‖ := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le z i)
  exact hc.trans hz

theorem psd_sketch_mem_cube {m : ℕ}
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (r : ℝ) (hr : 0 ≤ r) (hrsmall : r ≤ 1 / 2000)
    (hRIP : RankTwoRIP A.toLinearMap r)
    (Y : Matrix (Fin n) (Fin n) ℝ) (hY : Y.PosSemidef) (htrace : Y.trace = 1) :
    A (flat Y) ∈ publicCube m := by
  apply mem_publicCube_of_norm_le
  have hn := psd_sketch_norm A r hr hRIP Y hY htrace
  have hs := Real.sq_sqrt (show 0 ≤ 1 + r by linarith)
  nlinarith [Real.sqrt_nonneg (1 + r),norm_nonneg (A (flat Y))]

/-- The entire source good ball lies in the public cube. -/
theorem good_ball_in_cube {m : ℕ}
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (r : ℝ) (hr : 0 ≤ r) (hrsmall : r ≤ 1 / 2000)
    (hRIP : RankTwoRIP A.toLinearMap r)
    (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) :
    Metric.closedBall (A (flat (projector u))) r ⊆ publicCube m := by
  intro z hz
  apply mem_publicCube_of_norm_le
  have hn := projector_sketch_norm A r hr hRIP u hu
  have hs := Real.sq_sqrt (show 0 ≤ 1 + r by linarith)
  have hc : ‖A (flat (projector u))‖ ≤ 2 := by
    nlinarith [Real.sqrt_nonneg (1 + r),norm_nonneg (A (flat (projector u)))]
  have hz' : ‖z - A (flat (projector u))‖ ≤ r := by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hz
  have ht := norm_le_norm_sub_add z (A (flat (projector u)))
  linarith

/-- The usual near-global-maximum condition implies the baseline comparison,
because the baseline sketch belongs to the public cube by rank-two RIP. -/
theorem near_global_latent_localization {m : ℕ}
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Γ η h r W : ℝ) (hη : 0 ≤ η) (hh : 0 < h) (hr : 0 < r)
    (hrsmall : r ≤ 1 / 2000) (hRIP : RankTwoRIP A.toLinearMap r)
    (Q Y : Matrix (Fin n) (Fin n) ℝ) (hY : Y ∈ feasibleSet Γ)
    (hopt : ∀ X ∈ feasibleSet Γ, penalizedScore η Q X ≤ penalizedScore η Q Y)
    (hW : IsGreatest (penalizedScore η Q '' cappedFeasibleSet Γ (spectralTolerance r)) W)
    (hgap : h < penalizedScore η Q Y - W) (j : Fin n)
    (hmax : ∀ i, hY.1.isHermitian.eigenvalues i ≤ hY.1.isHermitian.eigenvalues j)
    (z : EuclideanSpace ℝ (Fin m))
    (hnear : ∀ z' ∈ publicCube m,
      latentScore A Γ η (regularization h r) (residualWeight h r) Q z' - h / 100 ≤
        latentScore A Γ η (regularization h r) (residualWeight h r) Q z) :
    ‖z - A (flat (projector (hY.1.isHermitian.eigenvectorBasis j)))‖ ≤ r / 100 := by
  exact near_optimal_latent_localization A Γ η h r W hη hh hr hrsmall hRIP Q Y hY
    hopt hW hgap j hmax z (hnear _ (psd_sketch_mem_cube A r hr.le hrsmall hRIP Y hY.1 hY.2.1))

/-- The geometric ball inclusions in (A.31), conditional only on the stated
center approximation. This does not assert that an algorithm computed it. -/
theorem approximating_center_ball_inclusions (center approxCenter : F) (r : ℝ)
    (hr : 0 < r) (hc : ‖approxCenter - center‖ < r / 50) :
    Metric.closedBall center (r / 100) ⊆ Metric.ball approxCenter (r / 2) ∧
      Metric.closedBall approxCenter (r / 2) ⊆ Metric.ball center r := by
  constructor
  · intro z hz
    have hz' : ‖z - center‖ ≤ r / 100 := by
      simpa only [Metric.mem_closedBall,dist_eq_norm] using hz
    have ht := norm_sub_le_norm_sub_add_norm_sub z center approxCenter
    rw [norm_sub_rev center approxCenter] at ht
    simpa only [Metric.mem_ball,dist_eq_norm] using
      (show ‖z - approxCenter‖ < r / 2 by linarith)
  · intro z hz
    have hz' : ‖z - approxCenter‖ ≤ r / 2 := by
      simpa only [Metric.mem_closedBall,dist_eq_norm] using hz
    have ht := norm_sub_le_norm_sub_add_norm_sub z approxCenter center
    simpa only [Metric.mem_ball,dist_eq_norm] using
      (show ‖z - center‖ < r by linarith)

theorem midpoint_norm_sq_le (x y : F) :
    ‖(1 / 2 : ℝ) • (x + y)‖ ^ 2 ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 := by
  have hh := sq_nonneg ‖x - y‖
  rw [norm_sub_sq_real] at hh
  rw [norm_smul,mul_pow,norm_add_sq_real]
  norm_num
  nlinarith

/-- Joint midpoint concavity is proved for the actual penalized objective. -/
theorem latentObjective_midpoint_concave
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] F)
    (η a w : ℝ) (hη : 0 ≤ η) (ha : 0 ≤ a) (hw : 0 ≤ w)
    (Q X Y : Matrix (Fin n) (Fin n) ℝ) (z y : F) :
    (latentObjective A η a w Q X z + latentObjective A η a w Q Y y) / 2 ≤
      latentObjective A η a w Q ((1 / 2 : ℝ) • (X + Y)) ((1 / 2 : ℝ) • (z + y)) := by
  have hs := score_midpoint_concave η hη Q X Y
  have heq : A (flat ((1 / 2 : ℝ) • (X + Y))) - (1 / 2 : ℝ) • (z + y) =
      (1 / 2 : ℝ) • ((A (flat X) - z) + (A (flat Y) - y)) := by
    rw [flat_smul,flat_add,map_smul,map_add]
    module
  have hr := mul_le_mul_of_nonneg_left (midpoint_norm_sq_le (A (flat X) - z)
    (A (flat Y) - y)) hw
  have hz := mul_le_mul_of_nonneg_left (midpoint_norm_sq_le z y) ha
  unfold latentObjective
  rw [heq]
  linarith

/-- Maximizing over the common convex feasible set preserves midpoint
concavity. Both optimizing witnesses are obtained from compactness. -/
theorem latentScore_midpoint_concave
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] F)
    (Γ η a w : ℝ) (hη : 0 ≤ η) (ha : 0 ≤ a) (hw : 0 ≤ w)
    (Q : Matrix (Fin n) (Fin n) ℝ)
    (hne : (feasibleSet Γ : Set (Matrix (Fin n) (Fin n) ℝ)).Nonempty) (z y : F) :
    (latentScore A Γ η a w Q z + latentScore A Γ η a w Q y) / 2 ≤
      latentScore A Γ η a w Q ((1 / 2 : ℝ) • (z + y)) := by
  obtain ⟨X,hX,hXe⟩ := (latentScore_isGreatest A Γ η a w Q hne z).1
  obtain ⟨Y,hY,hYe⟩ := (latentScore_isGreatest A Γ η a w Q hne y).1
  dsimp only at hXe hYe
  have hm := (latentScore_isGreatest A Γ η a w Q hne ((1 / 2 : ℝ) • (z + y))).2
    (show latentObjective A η a w Q ((1 / 2 : ℝ) • (X + Y)) ((1 / 2 : ℝ) • (z + y)) ∈
      (fun M => latentObjective A η a w Q M ((1 / 2 : ℝ) • (z + y))) '' feasibleSet Γ from
        ⟨(1 / 2 : ℝ) • (X + Y),feasible_midpoint Γ X Y hX hY,rfl⟩)
  have hc := latentObjective_midpoint_concave A η a w hη ha hw Q X Y z y
  rw [hXe,hYe] at hc
  exact hc.trans hm

theorem publicCube_midpoint {m : ℕ} (z y : EuclideanSpace ℝ (Fin m))
    (hz : z ∈ publicCube m) (hy : y ∈ publicCube m) :
    (1 / 2 : ℝ) • (z + y) ∈ publicCube m := by
  intro i
  change |(1 / 2 : ℝ) * (z i + y i)| ≤ 3
  rw [abs_mul]
  norm_num
  linarith [abs_add_le (z i) (y i),hz i,hy i]

/-- This is the deterministic gap contraction used by the later integral
argument. It is not an exponential-moment or probability-tail assertion. -/
theorem latent_gap_midpoint
    (A : EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] F)
    (Γ η a w V : ℝ) (hη : 0 ≤ η) (ha : 0 ≤ a) (hw : 0 ≤ w)
    (Q : Matrix (Fin n) (Fin n) ℝ)
    (hne : (feasibleSet Γ : Set (Matrix (Fin n) (Fin n) ℝ)).Nonempty)
    (z zstar : F) (hstar : latentScore A Γ η a w Q zstar = V) :
    V - latentScore A Γ η a w Q ((1 / 2 : ℝ) • (z + zstar)) ≤
      (V - latentScore A Γ η a w Q z) / 2 := by
  have hc := latentScore_midpoint_concave A Γ η a w hη ha hw Q hne z zstar
  rw [hstar] at hc
  linarith

end

end KS1694Latent
