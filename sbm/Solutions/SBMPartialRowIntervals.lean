import Solutions.SBMPartialGridSampler
import Solutions.SBMPartialTransitionEval

set_option autoImplicit false

open SBM1694FiniteWalk

namespace PurePrivacy1694.SBMPartial.Grid

/-- The ratio of the two cell-volume factors on an edge. -/
def boundaryRatio {k M : ℕ} (v w : Vertex k M) : ℚ :=
  (2 : ℚ) ^ ((boundaryCount v : ℤ) - (boundaryCount w : ℤ))

theorem boundaryRatio_pos {k M : ℕ} (v w : Vertex k M) : 0 < boundaryRatio v w := by
  unfold boundaryRatio
  positivity

theorem boundaryRatio_le_two {k M : ℕ} {v w : Vertex k M} (h : Adjacent v w) :
    boundaryRatio v w ≤ 2 := by
  have hd : ((boundaryCount v : ℤ) - (boundaryCount w : ℤ)) ≤ 1 := by
    have hb := boundaryCount_adjacent_le h
    omega
  unfold boundaryRatio
  simpa only [zpow_one] using zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hd

theorem reference_ratio {k M : ℕ} (lam : ℝ) (F : Vertex k M → ℝ) (v w : Vertex k M) :
    mass (reference lam F) w / mass (reference lam F) v =
      (boundaryRatio v w : ℝ) * Real.exp (lam * (F w - F v)) := by
  rw [reference_mass, reference_mass]
  have hZ := (normalizer_pos lam F).ne'
  have hv := (weight_pos lam F v).ne'
  rw [show weight lam F w / normalizer lam F / (weight lam F v / normalizer lam F) =
    weight lam F w / weight lam F v by field_simp]
  unfold weight boundaryRatio
  push_cast
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast,
    mul_sub, Real.exp_sub]
  field_simp

/-- The score interval width used for one certified transition probability. -/
def scoreWidth (lam ζ : ℚ) : ℚ := ζ / (8 * (1 + lam))

/-- Evaluate a transition lower endpoint from the two certified score intervals.
The exponential precision is chosen separately Iv the random ticket width. -/
def lowerFromScores (k : ℕ) (lam ζ ratio : ℚ) (Iv Iw : ℚ × ℚ) : ℚ :=
  transitionLower (ceilLog₂ (4 / ζ)) (1 / (4 * (k : ℚ))) ratio
    (lam * (Iw.1 - Iv.2))

theorem lowerFromScores_bounds {k : ℕ} (hk : 0 < k) (lam ζ ratio : ℚ)
    (hlam : 0 < lam) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hratio : 0 ≤ ratio) (hratio2 : ratio ≤ 2) (Iv Iw : ℚ × ℚ) (Fv Fw : ℝ)
    (hx : |(lam : ℝ) * (Fw - Fv)| ≤ 1 / 20)
    (hv : (Iv.1 : ℝ) ≤ Fv ∧ Fv ≤ (Iv.2 : ℝ) ∧
      (Iv.2 : ℝ) - Iv.1 ≤ (scoreWidth lam ζ : ℝ))
    (hw : (Iw.1 : ℝ) ≤ Fw ∧ Fw ≤ (Iw.2 : ℝ) ∧
      (Iw.2 : ℝ) - Iw.1 ≤ (scoreWidth lam ζ : ℝ)) :
    let p := (1 / (4 * (k : ℝ))) *
      min 1 ((ratio : ℝ) * Real.exp ((lam : ℝ) * (Fw - Fv)))
    let u := (lowerFromScores k lam ζ ratio Iv Iw : ℝ)
    0 ≤ u ∧ u ≤ p ∧ p - u ≤ (ζ : ℝ) := by
  let x := (lam : ℝ) * (Fw - Fv)
  let x₀ := lam * (Iw.1 - Iv.2)
  have hlamR : (0 : ℝ) < lam := by exact_mod_cast hlam
  have hζR : (0 : ℝ) < ζ := by exact_mod_cast hζ
  have hζ1R : (ζ : ℝ) ≤ 1 := by exact_mod_cast hζ1
  have hratR : (0 : ℝ) ≤ ratio := by exact_mod_cast hratio
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (Nat.succ_le_of_lt hk)
  have hwidth : 2 * (lam : ℝ) * (scoreWidth lam ζ : ℝ) ≤ (ζ : ℝ) / 4 := by
    unfold scoreWidth
    push_cast
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [hζR]
  have hlo : (x₀ : ℝ) ≤ x := by
    dsimp [x₀, x]
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith only [hv.2.1, hw.1]) hlamR.le
  have hslack : x - (x₀ : ℝ) ≤ (ζ : ℝ) / 4 := by
    calc
      _ = (lam : ℝ) * ((Fw - (Iw.1 : ℝ)) + ((Iv.2 : ℝ) - Fv)) := by
        dsimp [x, x₀]
        push_cast
        ring
      _ ≤ (lam : ℝ) * (2 * (scoreWidth lam ζ : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hv.1, hv.2.2, hw.2.1, hw.2.2]) hlamR.le
      _ ≤ _ := by simpa only [mul_left_comm, mul_assoc] using hwidth
  have hxhi : x ≤ 1 := by linarith only [(abs_le.mp hx).2]
  have hx₀ : |(x₀ : ℝ)| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hx).1, hslack, hζ1R], hlo.trans hxhi⟩
  have hp : 0 ≤ (1 / (4 * (k : ℚ))) := by positivity
  have htail : 1 / (2 : ℝ) ^ ceilLog₂ (4 / ζ) ≤ (ζ : ℝ) / 4 := by
    have h := dyadic_ceilLog₂_le (x := 4 / ζ) (by positivity)
    push_cast at h
    simpa only [one_div_div] using h
  have h := transitionLower_bounds (ceilLog₂ (4 / ζ)) (1 / (4 * (k : ℚ))) ratio x₀ x
    hp hratio hx₀ hlo hxhi
  dsimp only at h ⊢
  push_cast at h
  refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
  have hr2 : (ratio : ℝ) ≤ 2 := by exact_mod_cast hratio2
  have hfac : (1 / (4 * (k : ℝ))) * (ratio : ℝ) ≤ 1 := by
    rw [one_div_mul_eq_div]
    apply (div_le_one (by positivity)).mpr
    linarith only [hkR, hr2]
  calc
    _ ≤ (1 / (4 * (k : ℝ))) * (ratio : ℝ) * (ζ : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [hslack, htail]
    _ ≤ _ := mul_le_of_le_one_left hζR.le hfac

end PurePrivacy1694.SBMPartial.Grid
