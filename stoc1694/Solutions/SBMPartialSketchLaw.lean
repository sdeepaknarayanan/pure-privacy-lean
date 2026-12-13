import Solutions.SBMPartialGridLaw
import Solutions.SBMPartialPenalized

set_option autoImplicit false

/-! The scheduled sketch law of Algorithm A.21. -/

open PurePrivacy1694.KSMain
open scoped BigOperators

namespace PurePrivacy1694.SBMPartial

/-- Radius of the unnormalized sketch box. -/
def sketchRadius (n : ℕ) : ℚ := (n : ℚ) ^ 3

/-- The rational penalty used in the score oracle. -/
def sketchPenaltyQ (n C₀ : ℕ) (ε₀ : ℚ) : ℚ :=
  128 * ((C₀ : ℚ) + 1) * n / ε₀

/-- The sampler multiplier for the sketch release. -/
def sketchLambda (ε₀ : ℚ) : ℚ := ε₀ / 8

/-- The public oscillation bound of the penalized score. -/
def sketchWidth (n C₀ : ℕ) (ε₀ : ℚ) : ℚ :=
  2 * sketchPenaltyQ n C₀ ε₀ * sketchRadius n

/-- The public mesh count obtained from the score and box parameters. -/
def sketchMesh (n C₀ : ℕ) : ℕ := 640 * (C₀ + 1) * n * n ^ 3 * (C₀ * n)

/-- The common approximation parameter for the scalar and sketch releases. -/
def sketchOmega (ε₀ : ℚ) : ℚ := min (ε₀ / 32) (1 / 1000)

abbrev SketchVertex (n C₀ : ℕ) := Grid.Vertex (C₀ * n) (sketchMesh n C₀)

abbrev SketchSignMap (n C₀ : ℕ) := Fin (C₀ * n) → Fin n → Fin n → Bool

noncomputable abbrev sketchPoint {n C₀ : ℕ} (v : SketchVertex n C₀) : SketchSpace (C₀ * n) :=
  Grid.point (sketchRadius n : ℝ) v

noncomputable def sketchScore {n C₀ : ℕ} (G : Graph n) (ξ : SketchSignMap n C₀)
    (ε₀ : ℚ) : SketchSpace (C₀ * n) → ℝ :=
  penalizedScore G ξ (sketchPenaltyQ n C₀ ε₀ : ℝ)

/-- The law for a fixed map and row callback. -/
noncomputable abbrev sketchLaw {n C₀ : ℕ} (ε₀ : ℚ)
    (lower : SketchVertex n C₀ → Fin (2 * (C₀ * n)) → ℚ) (start : SketchVertex n C₀) :
    PMF (SketchVertex n C₀) :=
  Grid.finiteGridLaw (sketchLambda ε₀) (sketchWidth n C₀ ε₀) lower start

theorem sketchPenaltyQ_cast (n C₀ : ℕ) (ε₀ : ℚ) :
    (sketchPenaltyQ n C₀ ε₀ : ℝ) = 128 * ((C₀ : ℝ) + 1) * n / (ε₀ : ℝ) := by
  unfold sketchPenaltyQ
  push_cast
  rfl

theorem sketchMesh_pos {n C₀ : ℕ} (hn : 0 < n) (hC₀ : 0 < C₀) : 0 < sketchMesh n C₀ := by
  unfold sketchMesh
  positivity

theorem sketchMesh_eq_parameters (n C₀ : ℕ) {ε₀ : ℚ} (hε₀ : 0 < ε₀) :
    (sketchMesh n C₀ : ℝ) = 40 * (sketchLambda ε₀ : ℝ) * (sketchPenaltyQ n C₀ ε₀ : ℝ) *
      (sketchRadius n : ℝ) * (C₀ * n : ℕ) := by
  have hε₀R : (0 : ℝ) < ε₀ := by exact_mod_cast hε₀
  unfold sketchMesh sketchLambda sketchRadius
  rw [sketchPenaltyQ_cast]
  push_cast
  field_simp
  ring

theorem sketch_logError_eq (ε₀ : ℚ) : Grid.logError (sketchLambda ε₀) = sketchOmega ε₀ := by
  unfold Grid.logError sketchLambda sketchOmega
  congr 1
  ring

theorem sketchOmega_nonneg {ε₀ : ℚ} (hε₀ : 0 < ε₀) : (0 : ℝ) ≤ sketchOmega ε₀ := by
  have h : 0 ≤ sketchOmega ε₀ := by unfold sketchOmega; positivity
  exact_mod_cast h

theorem sketchOmega_le (ε₀ : ℚ) : (sketchOmega ε₀ : ℝ) ≤ (ε₀ : ℝ) / 32 := by
  have h : (sketchOmega ε₀ : ℝ) ≤ ((ε₀ / 32 : ℚ) : ℝ) := by
    exact_mod_cast (min_le_left (ε₀ / 32) (1 / 1000))
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

private theorem sketchPenalty_pos {n C₀ : ℕ} (hn : 0 < n) {ε₀ : ℚ} (hε₀ : 0 < ε₀) :
    (0 : ℝ) < sketchPenaltyQ n C₀ ε₀ := by
  have h : 0 < sketchPenaltyQ n C₀ ε₀ := by unfold sketchPenaltyQ; positivity
  exact_mod_cast h

private theorem sqrt_dim_ge_one {n C₀ : ℕ} (hk : 0 < C₀ * n) :
    1 ≤ Real.sqrt ((C₀ * n : ℕ) : ℝ) := by
  rw [← Real.sqrt_one]
  apply Real.sqrt_le_sqrt
  exact_mod_cast (show 1 ≤ C₀ * n by omega)

private theorem sketchScore_lipschitz {n C₀ : ℕ} (hn : 0 < n) (hC₀ : 0 < C₀)
    {ε₀ : ℚ} (hε₀ : 0 < ε₀) (G : Graph n) (ξ : SketchSignMap n C₀)
    (w z : SketchSpace (C₀ * n)) :
    |sketchScore G ξ ε₀ w - sketchScore G ξ ε₀ z| ≤ (sketchPenaltyQ n C₀ ε₀ : ℝ) * ‖w - z‖ := by
  have hΛ := (sketchPenalty_pos (C₀ := C₀) hn hε₀).le
  exact (penalizedScore_lipschitz G ξ hΛ w z).trans (mul_le_mul_of_nonneg_right
    (div_le_self hΛ (sqrt_dim_ge_one (Nat.mul_pos hC₀ hn))) (norm_nonneg _))

theorem sketchScore_oscillation {n C₀ : ℕ} (hn : 0 < n) (hC₀ : 0 < C₀)
    {ε₀ : ℚ} (hε₀ : 0 < ε₀) (G : Graph n) (ξ : SketchSignMap n C₀)
    (w z : SketchSpace (C₀ * n))
    (hw : w ∈ Grid.scoringBox (C₀ * n) (sketchRadius n : ℝ))
    (hz : z ∈ Grid.scoringBox (C₀ * n) (sketchRadius n : ℝ)) :
    |sketchScore G ξ ε₀ w - sketchScore G ξ ε₀ z| ≤ (sketchWidth n C₀ ε₀ : ℝ) := by
  have hR : (0 : ℝ) ≤ sketchRadius n := by
    unfold sketchRadius
    push_cast
    positivity
  have hΛ := (sketchPenalty_pos (C₀ := C₀) hn hε₀).le
  simpa only [sketchScore, sketchWidth, Rat.cast_mul, Rat.cast_ofNat] using
    penalizedScore_oscillation (Nat.mul_pos hC₀ hn) G ξ hΛ hR w z hw hz

private theorem adjacent_point_dist {k M : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {v w : Grid.Vertex k M} (h : Grid.Adjacent v w) :
    dist (Grid.point R v) (Grid.point R w) = 2 * R / (M : ℝ) := by
  let ℓ := 2 * R / (M : ℝ)
  have hℓ : 0 ≤ ℓ := by dsimp [ℓ]; positivity
  obtain ⟨i, hs, hagree⟩ := h
  rw [PiLp.dist_eq_of_L2, Finset.sum_eq_single i]
  · change Real.sqrt (dist (-R + ((v i).val : ℝ) * ℓ) (-R + ((w i).val : ℝ) * ℓ) ^ 2) = ℓ
    rw [Real.sqrt_sq dist_nonneg, Real.dist_eq]
    rcases hs with hs | hs
    · have hr : ((v i).val : ℝ) + 1 = ((w i).val : ℝ) := by exact_mod_cast hs
      rw [← hr, show -R + ((v i).val : ℝ) * ℓ - (-R + (((v i).val : ℝ) + 1) * ℓ) = -ℓ by ring,
        abs_neg, abs_of_nonneg hℓ]
    · have hr : ((w i).val : ℝ) + 1 = ((v i).val : ℝ) := by exact_mod_cast hs
      rw [← hr, show -R + (((w i).val : ℝ) + 1) * ℓ - (-R + ((w i).val : ℝ) * ℓ) = ℓ by ring,
        abs_of_nonneg hℓ]
  · intro j _ hj
    change dist (-R + ((v j).val : ℝ) * ℓ) (-R + ((w j).val : ℝ) * ℓ) ^ 2 = 0
    rw [hagree j hj, dist_self, zero_pow (by norm_num)]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- The scaled score difference used by the exponential evaluator stays within
the small interval at every proposed move, even when a proposal stays put. -/
theorem sketch_direction_absExponent_le {n C₀ : ℕ} (hn : 0 < n) (hC₀ : 0 < C₀)
    {ε₀ : ℚ} (hε₀ : 0 < ε₀) (G : Graph n) (ξ : SketchSignMap n C₀)
    (v : SketchVertex n C₀) (i : Fin (2 * (C₀ * n))) :
    |(sketchLambda ε₀ : ℝ) *
        (sketchScore G ξ ε₀ (sketchPoint (Grid.directionNext v i)) -
          sketchScore G ξ ε₀ (sketchPoint v))| ≤ 1 / 20 := by
  by_cases he : Grid.directionNext v i = v
  · simp [he]
  have hk := Nat.mul_pos hC₀ hn
  have hM := sketchMesh_pos hn hC₀
  have hΛ := sketchPenalty_pos (C₀ := C₀) hn hε₀
  have hR : (0 : ℝ) < sketchRadius n := by
    unfold sketchRadius
    push_cast
    positivity
  have hlam : (0 : ℝ) < sketchLambda ε₀ := by
    unfold sketchLambda
    push_cast
    have hεR : (0 : ℝ) < ε₀ := by exact_mod_cast hε₀
    positivity
  let L : NNReal := ⟨(sketchPenaltyQ n C₀ ε₀ : ℝ), hΛ.le⟩
  have hsize := sketchMesh_eq_parameters n C₀ hε₀
  have hb := Grid.mesh_b0_le hk hM hR.le hlam.le L hsize.ge
  have hstep : (sketchLambda ε₀ : ℝ) * (sketchPenaltyQ n C₀ ε₀ : ℝ) *
      (2 * (sketchRadius n : ℝ) / (sketchMesh n C₀ : ℝ)) ≤ 1 / 20 :=
    (le_mul_of_one_le_right (by positivity) (sqrt_dim_ge_one hk)).trans hb
  have ha : Grid.Adjacent v (Grid.directionNext v i) :=
    Grid.adjacent_of_next_ne (Grid.direction i) he
  have hdist := adjacent_point_dist hR.le ha
  have hLip := sketchScore_lipschitz hn hC₀ hε₀ G ξ
    (sketchPoint (Grid.directionNext v i)) (sketchPoint v)
  change |sketchScore G ξ ε₀ (Grid.point (sketchRadius n : ℝ) (Grid.directionNext v i)) -
      sketchScore G ξ ε₀ (Grid.point (sketchRadius n : ℝ) v)| ≤
    (sketchPenaltyQ n C₀ ε₀ : ℝ) *
      ‖Grid.point (sketchRadius n : ℝ) (Grid.directionNext v i) -
        Grid.point (sketchRadius n : ℝ) v‖ at hLip
  rw [← dist_eq_norm, dist_comm, hdist] at hLip
  rw [abs_mul, abs_of_nonneg hlam.le]
  calc
    _ ≤ (sketchLambda ε₀ : ℝ) * ((sketchPenaltyQ n C₀ ε₀ : ℝ) *
        (2 * (sketchRadius n : ℝ) / (sketchMesh n C₀ : ℝ))) :=
      mul_le_mul_of_nonneg_left hLip hlam.le
    _ = (sketchLambda ε₀ : ℝ) * (sketchPenaltyQ n C₀ ε₀ : ℝ) *
      (2 * (sketchRadius n : ℝ) / (sketchMesh n C₀ : ℝ)) := by ring
    _ ≤ _ := hstep

private theorem scoringBox_convex (k : ℕ) (R : ℝ) : Convex ℝ (Grid.scoringBox k R) := by
  have h :
      Grid.scoringBox k R = ⋂ i : Fin k, (EuclideanSpace.projₗ i) ⁻¹' Set.Icc (-R) R := by
    ext x
    simp [Grid.scoringBox, abs_le]
  rw [h]
  exact convex_iInter fun i => (convex_Icc (-R) R).linear_preimage (EuclideanSpace.projₗ i)

private theorem sketch_sSup_eq_empiricalOpt {n C₀ : ℕ} (hn : 0 < n) {ε₀ : ℚ}
    (hε₀ : 0 < ε₀) (G : Graph n) (ξ : SketchSignMap n C₀) :
    sSup (sketchScore G ξ ε₀ '' Grid.scoringBox (C₀ * n) (sketchRadius n : ℝ)) = empiricalOpt G := by
  have hΛ := (sketchPenalty_pos (C₀ := C₀) hn hε₀).le
  obtain ⟨w, hw, hscore⟩ := penalizedScore_reaches_opt hn G ξ hΛ
  have hbox : w ∈ Grid.scoringBox (C₀ * n) (sketchRadius n : ℝ) := by
    simpa only [Grid.scoringBox, Set.mem_ofPred_eq, sketchRadius, Rat.cast_pow, Rat.cast_natCast] using hw
  have hGreat : IsGreatest
      (sketchScore G ξ ε₀ '' Grid.scoringBox (C₀ * n) (sketchRadius n : ℝ)) (empiricalOpt G) := by
    refine ⟨⟨w, hbox, hscore⟩, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact penalizedScore_le_opt G ξ hΛ x
  exact hGreat.csSup_eq

/-- Algorithm A.21's conditional sketch law. The privacy budget is exactly
`ε₀/2 + 2ω`; the score-loss bound is the original A.22 slack at `t = n`. -/
theorem finiteSketch_law {n C₀ : ℕ} (hn : 2 ≤ n) (hC₀ : 0 < C₀) {ε₀ : ℚ}
    (hε₀ : 0 < ε₀) (hPoincare : Cited.WeightedPoincare) (ξ : SketchSignMap n C₀)
    (lower : Graph n → SketchVertex n C₀ → Fin (2 * (C₀ * n)) → ℚ)
    (start : SketchVertex n C₀)
    (hlo : ∀ G v i, (lower G v i : ℝ) ≤
      Grid.directionProbability (sketchLambda ε₀ : ℝ) (sketchScore G ξ ε₀ ∘ sketchPoint) v i)
    (hwidth : ∀ G v i,
      Grid.directionProbability (sketchLambda ε₀ : ℝ) (sketchScore G ξ ε₀ ∘ sketchPoint) v i -
        lower G v i ≤ (Grid.rowWidth (C₀ * n) (sketchMesh n C₀) (sketchLambda ε₀)
          (sketchWidth n C₀ ε₀) : ℝ)) :
    SBM.Gated.PureDP EdgeAdjacent (fun G => sketchLaw ε₀ (lower G) start)
      ((ε₀ : ℝ) / 2 + 2 * (sketchOmega ε₀ : ℝ)) ∧
    ∀ G : Graph n, eventProb (sketchLaw ε₀ (lower G) start)
      {v | (16 / (ε₀ : ℝ)) * (((C₀ * n : ℕ) : ℝ) * Real.log 2 + n + 1) <
        empiricalOpt G - sketchScore G ξ ε₀ (sketchPoint v)} ≤ Real.exp (-(n : ℝ)) := by
  have hn' : 0 < n := by omega
  have hk := Nat.mul_pos hC₀ hn'
  have hM := sketchMesh_pos hn' hC₀
  have hΛ := sketchPenalty_pos (C₀ := C₀) hn' hε₀
  have hR : (0 : ℝ) < sketchRadius n := by
    unfold sketchRadius
    push_cast
    positivity
  have hlam : 0 < sketchLambda ε₀ := by unfold sketchLambda; positivity
  let L : NNReal := ⟨(sketchPenaltyQ n C₀ ε₀ : ℝ), hΛ.le⟩
  let F := fun G => sketchScore G ξ ε₀
  have hconc (G : Graph n) : ConcaveOn ℝ (Grid.scoringBox (C₀ * n) (sketchRadius n : ℝ)) (F G) :=
    (penalizedScore_concave G ξ hΛ.le).subset (Set.subset_univ _) (scoringBox_convex _ _)
  have hLip (G : Graph n) :
      LipschitzOnWith L (F G) (Grid.scoringBox (C₀ * n) (sketchRadius n : ℝ)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro w _ z _
    rw [Real.dist_eq, dist_eq_norm]
    exact sketchScore_lipschitz hn' hC₀ hε₀ G ξ w z
  have hsens : ∀ G H : Graph n, EdgeAdjacent G H → ∀ w ∈
      Grid.scoringBox (C₀ * n) (sketchRadius n : ℝ), |F G w - F H w| ≤ 2 :=
    fun G H h w _ => penalizedScore_sensitivity G H h ξ _ w
  have hosc : ∀ G : Graph n, ∀ w ∈ Grid.scoringBox (C₀ * n) (sketchRadius n : ℝ),
      ∀ z ∈ Grid.scoringBox (C₀ * n) (sketchRadius n : ℝ),
      |F G w - F G z| ≤ (sketchWidth n C₀ ε₀ : ℝ) :=
    fun G w hw z hz => sketchScore_oscillation hn' hC₀ hε₀ G ξ w z hw hz
  have hz := Grid.finiteGrid_law hk hM hPoincare hR (sketchLambda ε₀) (sketchWidth n C₀ ε₀)
    hlam L (sketchMesh_eq_parameters n C₀ hε₀).ge EdgeAdjacent 2 F hconc hLip hsens hosc
    lower start hlo hwidth
  obtain ⟨hDP, htail⟩ := hz
  constructor
  · have he : 2 * (sketchLambda ε₀ : ℝ) * 2 + 2 * (Grid.logError (sketchLambda ε₀) : ℝ) =
        (ε₀ : ℝ) / 2 + 2 * (sketchOmega ε₀ : ℝ) := by
      rw [sketch_logError_eq]
      unfold sketchLambda
      push_cast
      ring
    rw [he] at hDP
    exact hDP
  · intro G
    have h := htail G (n : ℝ)
    have hu : 2 * (((C₀ * n : ℕ) : ℝ) * Real.log 2 + n + 1) / (sketchLambda ε₀ : ℝ) =
        (16 / (ε₀ : ℝ)) * (((C₀ * n : ℕ) : ℝ) * Real.log 2 + n + 1) := by
      unfold sketchLambda
      push_cast
      ring
    change eventProb (sketchLaw ε₀ (lower G) start)
      {v | 2 * (((C₀ * n : ℕ) : ℝ) * Real.log 2 + n + 1) / (sketchLambda ε₀ : ℝ) <
        sSup (sketchScore G ξ ε₀ '' Grid.scoringBox (C₀ * n) (sketchRadius n : ℝ)) -
          sketchScore G ξ ε₀ (sketchPoint v)} ≤ Real.exp (-(n : ℝ)) at h
    rw [hu, sketch_sSup_eq_empiricalOpt hn' hε₀ G ξ] at h
    exact h

end PurePrivacy1694.SBMPartial
