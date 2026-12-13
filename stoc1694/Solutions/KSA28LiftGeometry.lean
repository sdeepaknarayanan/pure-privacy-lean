import Solutions.KSLogIntegral
import Solutions.KSA27ChartMath
import Solutions.KSA28CertificateBound
import Solutions.KSA28VolumeTape

set_option autoImplicit false

/-! Public lift constants and the geometric hypotheses of the cited volume algorithm. -/

namespace PurePrivacy1694.KST81.A28

open KSA37 KSField KSLogInt PolyComputable Polynomial Set Metric MeasureTheory
open scoped BigOperators

variable {d γ ε : ℝ} (pub : A37Public d γ ε)

def liftScale : ℚ := min (pub.prm.r / 2) (1 / 2)

def liftRadius : ℚ := (pub.prm.r / 2 + 1) / liftScale pub

def liftAccuracy : ℚ := pub.prm.ξ / 32

theorem liftScale_pos : 0 < liftScale pub := lt_min (by have := pub.prm.r_pos; positivity) (by norm_num)

theorem liftAccuracy_pos : 0 < liftAccuracy pub := div_pos pub.prm.ξ_pos (by norm_num)

theorem liftAccuracy_le_one : (liftAccuracy pub : ℝ) ≤ 1 := by
  have h : liftAccuracy pub ≤ 1 := by unfold liftAccuracy; linarith [pub.prm.ξ_le]
  exact_mod_cast h

theorem one_le_liftRadius : 1 ≤ liftRadius pub := by
  rw [liftRadius, le_div_iff₀ (liftScale_pos pub), one_mul]
  exact (min_le_left _ _).trans (le_add_of_nonneg_right zero_le_one)

def scoreScale (B : ℕ) : ℚ := B + pub.η + 4 * pub.prm.w + pub.prm.a

private theorem scoreScale_nonneg (B : ℕ) : 0 ≤ scoreScale pub B := by
  unfold scoreScale
  have := pub.prm.η_pos
  have := pub.prm.a_pos
  have hw := zero_le_one.trans pub.prm.one_le_w
  positivity

/-- A public shift by a polynomial in the graph order. -/
def liftConstant (B n : ℕ) : ℚ :=
  pub.prm.β * scoreScale pub B * ((n : ℚ) + 1) ^ 3

def liftHeightScale (B : ℕ) : ℚ :=
  2 * (pub.prm.β * scoreScale pub B) + ((pub.prm.R : ℚ) + 2) ^ 2 / (2 * pub.prm.σ ^ 2)

def liftHeight (B n : ℕ) : ℚ := liftHeightScale pub B * ((n : ℚ) + 1) ^ 3

theorem liftHeightScale_nonneg (B : ℕ) : 0 ≤ liftHeightScale pub B := by
  unfold liftHeightScale
  have := scoreScale_nonneg pub B
  have := pub.prm.β_pos
  positivity

private def liftHalfCoefficient (B : ℕ) : ℕ :=
  1 + ⌈2 * liftHeightScale pub B + 16 * liftHeightScale pub B ^ 2 / liftAccuracy pub⌉₊

def liftHalf (B n : ℕ) : ℕ := liftHalfCoefficient pub B * (n + 1) ^ 6

def liftDim (B n : ℕ) : ℕ := 2 * liftHalf pub B n

theorem liftHalf_pos (B n : ℕ) : 0 < liftHalf pub B n := by
  unfold liftHalf liftHalfCoefficient
  positivity

theorem liftDim_pos (B n : ℕ) : 0 < liftDim pub B n := by
  unfold liftDim
  have := liftHalf_pos pub B n
  positivity

theorem pc_liftHalf (B : ℕ) : PolyComputable unaryCodec unaryCodec (liftHalf pub B) := by
  refine ⟨_, PolyBit.unaryPoly (C (liftHalfCoefficient pub B) * (X + 1) ^ 6), ?_⟩
  intro n
  simp [liftHalf]

theorem pc_liftDim (B : ℕ) : PolyComputable unaryCodec unaryCodec (liftDim pub B) :=
  pc_unaryMul.comp ((const 2).pair (pc_liftHalf pub B))

theorem pc_liftConstant (B : ℕ) : PolyComputable unaryCodec ratCodec (liftConstant pub B) := by
  have hn := pc_runNatRat.comp (pc_unaryToNat.comp pc_unarySucc)
  have hs := ratArithContract.mul.comp (hn.pair hn)
  have hc := ratArithContract.mul.comp (hs.pair hn)
  refine (ratArithContract.mul.comp ((const (pub.prm.β * scoreScale pub B)).pair hc)).congr ?_
  intro n
  simp [liftConstant, pow_succ, mul_assoc]

theorem liftDim_bounds (B n : ℕ) :
    2 * (liftHeight pub B n : ℝ) ≤ (liftDim pub B n : ℝ) ∧
      16 * (liftHeight pub B n : ℝ) ^ 2 ≤ (liftAccuracy pub : ℝ) * (liftDim pub B n : ℝ) := by
  suffices h : 2 * liftHeight pub B n ≤ (liftDim pub B n : ℚ) ∧
      16 * liftHeight pub B n ^ 2 ≤ liftAccuracy pub * (liftDim pub B n : ℚ) by
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  let W := liftHeightScale pub B
  let ζ := liftAccuracy pub
  let A : ℚ := (n : ℚ) + 1
  let J : ℚ := liftHalfCoefficient pub B
  have hW : 0 ≤ W := liftHeightScale_nonneg pub B
  have hζ : 0 < ζ := liftAccuracy_pos pub
  have hJ : 2 * W + 16 * W ^ 2 / ζ ≤ J := by
    have h := Nat.le_ceil (2 * W + 16 * W ^ 2 / ζ)
    dsimp only [J, liftHalfCoefficient]
    push_cast
    linarith
  have hJ1 : 2 * W ≤ J :=
    (le_add_of_nonneg_right (div_nonneg (by positivity) hζ.le)).trans hJ
  have hJ2 : 16 * W ^ 2 ≤ ζ * J := by
    have h := (le_add_of_nonneg_left (show 0 ≤ 2 * W by positivity)).trans hJ
    rw [div_le_iff₀ hζ] at h
    simpa only [mul_comm] using h
  have hA : 1 ≤ A := by
    dsimp [A]
    linarith [show (0 : ℚ) ≤ n from Nat.cast_nonneg n]
  have hJ0 : 0 ≤ J := Nat.cast_nonneg _
  have he : (liftDim pub B n : ℚ) = 2 * J * A ^ 6 := by
    unfold liftDim liftHalf
    push_cast
    dsimp [J, A]
    ring
  have hw : liftHeight pub B n = W * A ^ 3 := rfl
  rw [he, hw]
  constructor
  · have hA3 : 1 ≤ A ^ 3 := one_le_pow₀ hA
    have hA6 : A ^ 3 ≤ A ^ 6 := by
      have ha : 0 ≤ A ^ 3 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hA3 ha]
    calc
      2 * (W * A ^ 3) = (2 * W) * A ^ 3 := by ring
      _ ≤ J * A ^ 3 := mul_le_mul_of_nonneg_right hJ1 (by positivity)
      _ ≤ J * A ^ 6 := mul_le_mul_of_nonneg_left hA6 hJ0
      _ ≤ 2 * J * A ^ 6 := by
        nlinarith [mul_nonneg hJ0 (show 0 ≤ A ^ 6 by positivity)]
  · calc
      16 * (W * A ^ 3) ^ 2 = (16 * W ^ 2) * A ^ 6 := by ring
      _ ≤ (ζ * J) * A ^ 6 := mul_le_mul_of_nonneg_right hJ2 (by positivity)
      _ ≤ ζ * (2 * J * A ^ 6) := by
        nlinarith [mul_nonneg (mul_nonneg hζ.le hJ0) (show 0 ≤ A ^ 6 by positivity)]

theorem a28ScoreBound_le (B n : ℕ) :
    a28ScoreBound pub B n ≤ scoreScale pub B * ((n : ℚ) + 1) ^ 2 := by
  have hη := pub.prm.η_pos.le
  have hw := zero_le_one.trans pub.prm.one_le_w
  have ha := pub.prm.a_pos.le
  have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  have hB : (0 : ℚ) ≤ B := Nat.cast_nonneg B
  have h1 : (n : ℚ) ^ 2 * B ≤ B * ((n : ℚ) + 1) ^ 2 := by
    simpa [mul_comm] using mul_le_mul_of_nonneg_right (show (n : ℚ) ^ 2 ≤ ((n : ℚ) + 1) ^ 2
      by nlinarith) hB
  have h2 : pub.η * n / 4 ≤ pub.η * ((n : ℚ) + 1) ^ 2 := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hη
  have h3 : pub.prm.w * (2 * (n : ℚ) + 1) ^ 2 ≤ 4 * pub.prm.w * ((n : ℚ) + 1) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (show (2 * (n : ℚ) + 1) ^ 2 ≤ 4 * ((n : ℚ) + 1) ^ 2
      by nlinarith) hw
    linarith
  unfold a28ScoreBound scoreScale
  rw [add_mul, add_mul, add_mul]
  linarith

theorem gY_bounds {m n B : ℕ} {D : ComponentData m n}
    (hD : D.Valid (pub.prm.β : ℝ) (pub.prm.σ : ℝ) (pub.prm.R : ℝ))
    (hF : ∀ z ∈ closedBall D.c D.ρ, |D.F z| ≤ (a28ScoreBound pub B n : ℝ))
    (y : Cited.E n) (hy : ‖y‖ ≤ (pub.prm.R : ℝ) + 1) :
    ∀ z ∈ closedBall D.c D.ρ,
      0 ≤ gY pub.prm.β pub.prm.σ n (liftConstant pub B n) D.F D.u y z ∧
      gY pub.prm.β pub.prm.σ n (liftConstant pub B n) D.F D.u y z ≤ liftHeight pub B n := by
  intro z hz
  have hβ : (0 : ℝ) ≤ pub.prm.β := by exact_mod_cast pub.prm.β_pos.le
  have hS : (0 : ℝ) ≤ scoreScale pub B := by exact_mod_cast scoreScale_nonneg pub B
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hR : (0 : ℝ) ≤ (pub.prm.R : ℝ) + 2 := by
    have h : (4 : ℝ) ≤ pub.prm.R := by exact_mod_cast pub.prm.four_le_R
    linarith
  let M : ℝ := (scoreScale pub B : ℝ) * ((n : ℝ) + 1) ^ 2
  have hScore : (a28ScoreBound pub B n : ℝ) ≤ M := by
    change (a28ScoreBound pub B n : ℝ) ≤ (scoreScale pub B : ℝ) * ((n : ℝ) + 1) ^ 2
    exact_mod_cast a28ScoreBound_le pub B n
  obtain ⟨hFlo, hFhi⟩ := abs_le.mp ((hF z hz).trans hScore)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hterm : (n : ℝ) * (pub.prm.β : ℝ) * M ≤ liftConstant pub B n := by
    unfold liftConstant
    push_cast
    have h := mul_le_mul_of_nonneg_right (show (n : ℝ) ≤ (n : ℝ) + 1 by linarith)
      (mul_nonneg hβ hM)
    dsimp [M] at h
    nlinarith only [h]
  have hhi := (mul_le_mul_of_nonneg_left hFhi (mul_nonneg hn hβ)).trans hterm
  have hlo := mul_le_mul_of_nonneg_left hFlo (mul_nonneg hn hβ)
  have hd : ‖y - D.u z‖ ≤ (pub.prm.R : ℝ) + 2 := by
    have h := (norm_sub_le y (D.u z)).trans (add_le_add hy le_rfl)
    rw [hD.unit z hz] at h
    linarith
  let P : ℝ := ((pub.prm.R : ℝ) + 2) ^ 2 / (2 * (pub.prm.σ : ℝ) ^ 2)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hpen0 : 0 ≤ (n : ℝ) * (‖y - D.u z‖ ^ 2 / (2 * (pub.prm.σ : ℝ) ^ 2)) := by positivity
  have hpen : (n : ℝ) * (‖y - D.u z‖ ^ 2 / (2 * (pub.prm.σ : ℝ) ^ 2)) ≤
      ((n : ℝ) + 1) ^ 3 * P := by
    refine (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hd 2) (by positivity)) hn).trans ?_
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (n : ℝ), mul_nonneg hn (sq_nonneg (n : ℝ))]) hP
  have eh : (liftHeight pub B n : ℝ) = 2 * (liftConstant pub B n : ℝ) + ((n : ℝ) + 1) ^ 3 * P := by
    unfold liftHeight liftHeightScale liftConstant P
    push_cast
    ring
  have er : gY pub.prm.β pub.prm.σ n (liftConstant pub B n) D.F D.u y z =
      (liftConstant pub B n : ℝ) - (n : ℝ) * (pub.prm.β : ℝ) * D.F z +
        (n : ℝ) * (‖y - D.u z‖ ^ 2 / (2 * (pub.prm.σ : ℝ) ^ 2)) := by
    unfold gY KSLogConcave.psi
    ring
  rw [er, eh]
  constructor
  · linarith
  · nlinarith only [hlo, hterm, hpen]

def liftCenterQ {m j : ℕ} (z : Fin m → ℚ) : Fin (m + j) → ℚ := Fin.append z 0

theorem toReal_liftCenterQ {m j : ℕ} (z : Fin m → ℚ) :
    Cited.toReal (liftCenterQ (j := j) z) = liftCenter z := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;>
    simp [liftCenterQ, liftCenter, Cited.toReal]

noncomputable def normalizedLift {m n : ℕ} (B : ℕ) (D : ComponentData m n)
    (zbar : Fin m → ℚ) (y : Cited.E n) : Set (Fin (m + liftDim pub B n) → ℝ) :=
  normBody (liftFin m (liftDim pub B n) (closedBall D.c D.ρ)
    (gY pub.prm.β pub.prm.σ n (liftConstant pub B n) D.F D.u y))
    (liftCenter zbar) (liftScale pub)

theorem normalizedLift_geometry {m n B : ℕ} {D : ComponentData m n}
    (hD : D.Valid (pub.prm.β : ℝ) (pub.prm.σ : ℝ) (pub.prm.R : ℝ))
    (hF : ∀ z ∈ closedBall D.c D.ρ, |D.F z| ≤ (a28ScoreBound pub B n : ℝ))
    (zbar : Fin m → ℚ) (hcenter : D.c = zCenter zbar) (hρ : D.ρ = (pub.prm.r : ℝ) / 2)
    (y : Cited.E n) (hy : ‖y‖ ≤ (pub.prm.R : ℝ) + 1) :
    Convex ℝ (normalizedLift pub B D zbar y) ∧ IsCompact (normalizedLift pub B D zbar y) ∧
      Cited.eBall _ 1 ⊆ normalizedLift pub B D zbar y ∧
      normalizedLift pub B D zbar y ⊆ Cited.eBall _ (liftRadius pub) := by
  have hβ : (0 : ℝ) ≤ pub.prm.β := by exact_mod_cast pub.prm.β_pos.le
  have hσ : (0 : ℝ) < pub.prm.σ := by
    exact_mod_cast (zero_lt_one.trans_le pub.prm.one_le_σ)
  have hR : (0 : ℝ) ≤ pub.prm.R := by
    exact_mod_cast (show (0 : ℚ) ≤ pub.prm.R by linarith [pub.prm.four_le_R])
  have hr : (0 : ℝ) < pub.prm.r := by exact_mod_cast pub.prm.r_pos
  have hs : (0 : ℝ) < liftScale pub := by exact_mod_cast liftScale_pos pub
  have hpsi := KSLogConcave.lemma8_14_joint hD.isOpen hD.ball_sub hD.contDiff
    hD.unit hD.second hD.concave hβ hσ hR hD.scale
  have hy' : y ∈ closedBall (0 : Cited.E n) ((pub.prm.R : ℝ) + 1) := by
    simpa [mem_closedBall, dist_zero_right] using hy
  have hconv := gY_convexOn (C := (liftConstant pub B n : ℝ)) hpsi (Nat.cast_nonneg n) hy'
  have hcont := gY_continuousOn (β := (pub.prm.β : ℝ)) (σ := (pub.prm.σ : ℝ))
    (κ := (n : ℝ)) (C := (liftConstant pub B n : ℝ)) hD.contF
    ((hD.contDiff.continuousOn).mono hD.ball_sub) y
  have hg := gY_bounds pub hD hF y hy
  have hgn : ∀ z ∈ closedBall D.c D.ρ, 0 ≤
      gY pub.prm.β pub.prm.σ n (liftConstant pub B n) D.F D.u y z := fun z hz => (hg z hz).1
  have hj := liftDim_pos pub B n
  refine ⟨normBody_convex (liftFin_convex (convex_closedBall _ _) hconv) _ _,
    normBody_isCompact (liftFin_isCompact hcont hgn hj) _ hs.ne', ?_⟩
  rw [hcenter, hρ] at hg
  have hballs := normBody_liftFin_balls zbar hr hj hg (liftDim_bounds pub B n).1
  unfold normalizedLift
  rw [hcenter, hρ]
  simpa [liftScale, liftRadius, Rat.cast_min] using hballs

end PurePrivacy1694.KST81.A28
