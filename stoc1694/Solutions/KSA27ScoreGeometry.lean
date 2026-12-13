import Solutions.KSA27Separation
import Solutions.KSA28CertificateBound

set_option autoImplicit false

/-! The residual epigraph represents the exact latent-score objective of A.27. -/

namespace PurePrivacy1694.KST81.A27

open KS1694RIP KS1694Latent KS1694SDPExistence PurePrivacy1694KSScoreSensitivity
open scoped BigOperators

noncomputable section

variable {m s : ℕ}

/-- The squared sketch residual at a point in the A.24 coordinates. -/
def residual
    (A : EuclideanSpace ℝ (Fin (m + 1) × Fin (m + 1)) →L[ℝ] Cited.E s)
    (z : Cited.E s) (x : Fin (A24.dimA m) → ℝ) : ℝ :=
  ‖A (flat (A24.matOf x)) - z‖ ^ 2

theorem continuous_residual
    (A : EuclideanSpace ℝ (Fin (m + 1) × Fin (m + 1)) →L[ℝ] Cited.E s)
    (z : Cited.E s) : Continuous (residual A z) := by
  have hentry (i j : Fin (m + 1)) :
      Continuous (fun x : Fin (A24.dimA m) → ℝ => A24.matOf x i j) := by
    simp only [A24.matOf_apply, A24.ent]
    split_ifs <;> fun_prop
  have hmat : Continuous (fun x : Fin (A24.dimA m) → ℝ => A24.matOf x) :=
    continuous_pi fun i => continuous_pi (hentry i)
  have hflat : Continuous (flat : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ → _) := by
    unfold flat
    fun_prop
  exact (((A.continuous.comp (hflat.comp hmat)).sub continuous_const).norm).pow 2

private theorem matOf_combo (a b : ℝ) (hab : a + b = 1)
    (x y : Fin (A24.dimA m) → ℝ) :
    A24.matOf (a • x + b • y) = a • A24.matOf x + b • A24.matOf y := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, A24.matOf_apply, A24.ent, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  split_ifs
  · linear_combination (-1 : ℝ) * hab
  · ring

theorem convex_residual
    (A : EuclideanSpace ℝ (Fin (m + 1) × Fin (m + 1)) →L[ℝ] Cited.E s)
    (z : Cited.E s) {S : Set (Fin (A24.dimA m) → ℝ)} (hS : Convex ℝ S) :
    ConvexOn ℝ S (residual A z) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab => ?_⟩
  let u := A (flat (A24.matOf x)) - z
  let v := A (flat (A24.matOf y)) - z
  have eq : A (flat (A24.matOf (a • x + b • y))) - z = a • u + b • v := by
    simp only [matOf_combo a b hab, flat_add, flat_smul, map_add, map_smul, u, v, smul_sub]
    have h : a • z + b • z = z := by rw [← add_smul, hab, one_smul]
    nth_rw 1 [← h]
    abel
  change ‖A (flat (A24.matOf (a • x + b • y))) - z‖ ^ 2 ≤ a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2
  rw [eq]
  have hn : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb] using
      norm_add_le (a • u) (b • v)
  have hs : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - (a * ‖u‖ + b * ‖v‖) ^ 2 =
      a * b * (‖u‖ - ‖v‖) ^ 2 := by
    linear_combination (-(a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2)) * hab
  exact ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hn)).mpr hn).trans
    (sub_nonneg.mp (hs.symm ▸ mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)))

/-- A polynomial cap on the squared sketch residual for every feasible base point. -/
def residualBound (m : ℕ) : ℚ := (2 * ((m + 1 : ℕ) : ℚ) + 1) ^ 2

theorem residual_le_bound (T : Fin s → Fin (m + 1) → Fin (m + 1) → Bool)
    (z : Cited.E s) (hz : ‖z‖ ≤ ((m + 1 : ℕ) : ℝ) + 1) {Γ ν : ℚ}
    {x : Fin (A24.dimA m) → ℝ} (hx : x ∈ A24.body Γ ν m false) :
    residual (KSGlue.signSketchCLM T) z x ≤ (residualBound m : ℝ) := by
  have hX := A24.matOf_mem_feasible hx
  have hn := A28.signSketch_traceOnePSD_norm_le T (A24.matOf x) ⟨hX.1, hX.2.1⟩
  have h : ‖KSGlue.signSketchCLM T (flat (A24.matOf x)) - z‖ ≤
      2 * ((m + 1 : ℕ) : ℝ) + 1 :=
    (norm_sub_le _ _).trans (by linarith)
  unfold residual residualBound
  push_cast at h ⊢
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h

def scoreBody (Γ ν : ℚ) (T : Fin s → Fin (m + 1) → Fin (m + 1) → Bool)
    (z : Cited.E s) : Set (Fin (A24.dimA m + 1) → ℝ) :=
  liftBody (A24.body Γ ν m false) (residual (KSGlue.signSketchCLM T) z)
    ((residualBound m : ℝ) + 2)

theorem scoreBody_ball {Γ ν : ℚ} (hm : 3 ≤ m) (hΓ : 2 ≤ Γ) (hν : ν ≤ 1 / 4)
    (T : Fin s → Fin (m + 1) → Fin (m + 1) → Bool) (z : Cited.E s)
    (hz : ‖z‖ ≤ ((m + 1 : ℕ) : ℝ) + 1) {x : Fin (A24.dimA m + 1) → ℝ}
    (hx : Cited.eNorm (x - Fin.snoc (Cited.toReal (A24.center m)) ((residualBound m : ℝ) + 1))
      ≤ (A24.rBall m : ℝ)) : x ∈ scoreBody Γ ν T z := by
  have hr : (0 : ℝ) < A24.rBall m := by
    unfold A24.rBall
    positivity
  have hr1 : (A24.rBall m : ℝ) ≤ 1 := by
    unfold A24.rBall
    push_cast
    rw [div_le_one (by positivity)]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith
  apply liftBody_ball_subset hr1 ?_ (fun y hy => residual_le_bound T z hz hy) hx
  intro y hy
  exact A24.ball_subset_body hm hΓ hν false y ((Real.sqrt_le_left hr.le).mp hy)

theorem scoreBody_circumscribed {Γ ν : ℚ} (hm : 3 ≤ m) (hΓ : 2 ≤ Γ) (hν : ν ≤ 1 / 4)
    (T : Fin s → Fin (m + 1) → Fin (m + 1) → Bool) (z : Cited.E s)
    (hz : ‖z‖ ≤ ((m + 1 : ℕ) : ℝ) + 1) :
    Cited.CircumscribedBody (scoreBody Γ ν T z) (A24.outerR m + (residualBound m + 2)) := by
  have hr : (0 : ℝ) < A24.rBall m := by
    unfold A24.rBall
    positivity
  have hP := A24.body_circumscribed hm hΓ hν false
  have hcv := convex_residual (KSGlue.signSketchCLM T) z hP.1
  have hcl := continuous_residual (KSGlue.signSketchCLM T) z
  have hB := hP.2.2.2.2
  have hnonneg : ∀ x ∈ A24.body Γ ν m false, 0 ≤ residual (KSGlue.signSketchCLM T) z x :=
    fun x _ => sq_nonneg _
  have hRU : (0 : ℝ) ≤ (A24.outerR m : ℝ) + ((residualBound m : ℝ) + 2) := by
    have hR : (0 : ℝ) < A24.outerR m := by exact_mod_cast hP.2.2.2.1
    have hM : (0 : ℝ) ≤ residualBound m := by
      unfold residualBound
      positivity
    positivity
  refine ⟨liftBody_convex hP.1 hcv, liftBody_isCompact hP.2.1.isClosed hB hnonneg hcl hRU,
    ⟨_, mem_interior_of_eNorm_ball hr (fun _ hx => scoreBody_ball hm hΓ hν T z hz hx)⟩, ?_, ?_⟩
  · have hR := hP.2.2.2.1
    unfold residualBound
    positivity
  · intro x hx
    simpa only [Rat.cast_add, Rat.cast_ofNat] using liftBody_subset_eBall hB hnonneg hx

/-- Addition of the residual variable appends coefficient `-w`. -/
def scoreCoef (η w : ℚ) (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ) :
    Fin (A24.dimA m + 1) → ℚ :=
  Fin.snoc (A24.objCoef η m Q) (-w)

theorem pairing_scoreCoef (η w : ℚ) (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ)
    (x : Fin (A24.dimA m + 1) → ℝ) :
    (Q (Fin.last m) (Fin.last m) : ℝ) + Cited.pairing (scoreCoef η w Q) x =
    A24.objR η Q (basePoint x) - (w : ℝ) * height x := by
  rw [scoreCoef, pairing_snoc]
  unfold A24.objR
  push_cast
  ring

/-- The affine optimum of the score body, including the two known constants, is exactly
the latent score in the frozen component definition. -/
theorem scoreBody_optimum {Γ ν η a w : ℚ} (hm : 3 ≤ m) (hΓ : 2 ≤ Γ) (hν : ν ≤ 1 / 4)
    (hη : 0 ≤ η) (hw : 0 ≤ w) (Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ)
    (T : Fin s → Fin (m + 1) → Fin (m + 1) → Bool) (z : Cited.E s)
    (hz : ‖z‖ ≤ ((m + 1 : ℕ) : ℝ) + 1) :
    ∃ p ∈ scoreBody Γ ν T z,
      (∀ x ∈ scoreBody Γ ν T z, Cited.pairing (scoreCoef η w Q) x ≤
        Cited.pairing (scoreCoef η w Q) p) ∧
      (Q (Fin.last m) (Fin.last m) : ℝ) + Cited.pairing (scoreCoef η w Q) p -
        (a : ℝ) * ‖z‖ ^ 2 =
        latentScore (KSGlue.signSketchCLM T) (Γ : ℝ) (η : ℝ) (a : ℝ) (w : ℝ)
          (Q.map (fun q : ℚ => (q : ℝ))) z := by
  let A := KSGlue.signSketchCLM T
  let f := residual A z
  let Qr := Q.map (fun q : ℚ => (q : ℝ))
  have hn : (feasibleSet (n := m + 1) (Γ : ℝ)).Nonempty :=
    ⟨_, A24.matOf_mem_feasible (A24.center_mem_body hm hΓ hν false)⟩
  obtain ⟨⟨X, hX, hscore⟩, hmax⟩ := latentScore_isGreatest A (Γ : ℝ) η a w Qr hn z
  have hs : ∀ i j, X j i = X i j := fun i j => by
    simpa using hX.1.isHermitian.apply i j
  have htr : ∑ i, X i i = 1 := hX.2.1
  let y := A24.liftZ X
  have hy : y ∈ A24.body Γ ν m false := A24.liftZ_mem hX (by simp)
  let p : Fin (A24.dimA m + 1) → ℝ := Fin.snoc y (f y)
  have hp : p ∈ scoreBody Γ ν T z := by
    change basePoint p ∈ A24.body Γ ν m false ∧ f (basePoint p) ≤ height p ∧
      height p ≤ (residualBound m : ℝ) + 2
    simp only [p, basePoint_snoc, height_snoc]
    exact ⟨hy, le_rfl, (residual_le_bound T z hz hy).trans (by linarith)⟩
  have eF : (Q (Fin.last m) (Fin.last m) : ℝ) + Cited.pairing (scoreCoef η w Q) p -
      (a : ℝ) * ‖z‖ ^ 2 =
      latentScore A (Γ : ℝ) (η : ℝ) (a : ℝ) (w : ℝ) Qr z := by
    have eh : latentObjective A (η : ℝ) (a : ℝ) (w : ℝ) Qr X z =
        latentScore A (Γ : ℝ) (η : ℝ) (a : ℝ) (w : ℝ) Qr z := hscore
    rw [← eh, latentObjective]
    have ep := pairing_scoreCoef η w Q p
    have hpBase : basePoint p = y := basePoint_snoc _ _
    have hpHeight : height p = ‖A (flat X) - z‖ ^ 2 := by
      change height (Fin.snoc y (f y)) = _
      rw [height_snoc]
      change ‖A (flat (A24.matOf (A24.liftZ X))) - z‖ ^ 2 = _
      rw [A24.matOf_liftZ X hs htr]
    rw [hpBase, hpHeight] at ep
    have eobj : A24.objR η Q y = penalizedScore (η : ℝ) Qr X :=
      A24.objR_liftZ η Q X hs htr
    rw [eobj] at ep
    exact congrArg (fun t : ℝ => t - (a : ℝ) * ‖z‖ ^ 2) ep
  refine ⟨p, hp, ?_, eF⟩
  intro x hx
  change basePoint x ∈ A24.body Γ ν m false ∧ f (basePoint x) ≤ height x ∧
    height x ≤ (residualBound m : ℝ) + 2 at hx
  let Xx := A24.matOf (basePoint x)
  have hXx : Xx ∈ feasibleSet (n := m + 1) (Γ : ℝ) := A24.matOf_mem_feasible hx.1
  have hobj := hmax ⟨Xx, hXx, rfl⟩
  have hcoef := pairing_scoreCoef η w Q x
  have hpen := A24.objR_le_score hη Q hx.1
  have hwR : (0 : ℝ) ≤ w := by exact_mod_cast hw
  have hres := mul_le_mul_of_nonneg_left hx.2.1 hwR
  change (w : ℝ) * ‖A (flat Xx) - z‖ ^ 2 ≤ (w : ℝ) * height x at hres
  change latentObjective A η a w Qr Xx z ≤ latentScore A (Γ : ℝ) η a w Qr z at hobj
  rw [latentObjective] at hobj
  linarith only [hcoef, hpen, hres, hobj, eF]

end

end PurePrivacy1694.KST81.A27
