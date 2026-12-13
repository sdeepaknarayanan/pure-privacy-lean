import Solutions.KSTheorem81
import Solutions.PolyEvalRootBridges

set_option autoImplicit false

/-! Public, rational precision choices for the canonical evaluator contract. -/

namespace PurePrivacy1694.PolyEval

open KSA37 KST81 PolyEvalRoot

noncomputable section

variable {d γ ε : ℝ}

/-- Rational variance used by the reference source. -/
def publicVariance (pub : A37Public d γ ε) (n : ℕ) : ℚ :=
  (pub.prm.σ : ℚ) ^ 2 / (pub.prm.α * (n : ℚ))

/-- Rational evaluation of the walk error coefficient. -/
def walkConstQ (pub : A37Public d γ ε) (n : ℕ) : ℚ :=
  let N := walkLength pub n
  ((N : ℚ) + 1) ^ 2 * KSFinite.boundaryFactor n (pub.prm.R : ℚ)
      (proposalRadius pub n) (mesh pub n) +
    3 * (N : ℚ) + 1 + (n : ℚ) + (n : ℚ) * ((N : ℚ) + 1) / (2 * (pub.prm.M : ℚ))

/-- Rational evaluation of the reference error coefficient. -/
def refConstQ (pub : A37Public d γ ε) (n : ℕ) : ℚ :=
  (12 * n : ℕ) * (1 + KSRefSim.gaussFactor n (pub.prm.R : ℚ) (publicVariance pub n)) +
    (n : ℚ) / (2 * (pub.prm.M : ℚ)) + (n : ℚ)

/-- The input encoding gives an upper power-of-two exponent for a rational. -/
def rationalGuard (q : ℚ) : ℕ := 2 * sqrtExponent q

private theorem rationalGuard_bound (q : ℚ) : (q : ℝ) ≤ (2 : ℝ) ^ rationalGuard q := by
  have h := (Real.sqrt_le_iff.mp (sqrt_le_two_pow_exponent q)).2
  unfold rationalGuard
  rw [mul_comm 2 (sqrtExponent q), pow_mul]
  exact h

private theorem clog_ceil_le_guard (q : ℚ) : Nat.clog 2 ⌈(q : ℝ)⌉₊ ≤ rationalGuard q := by
  apply (Nat.clog_le_iff_le_pow one_lt_two).2
  apply Nat.ceil_le.2
  push_cast
  exact rationalGuard_bound q

private theorem clog_succ_eq_size (n : ℕ) : Nat.clog 2 (n + 1) = n.size := by
  apply Nat.le_antisymm
  · exact (Nat.clog_le_iff_le_pow one_lt_two).2 (Nat.lt_size_self n)
  · exact Nat.size_le.mpr (Nat.le_pow_clog one_lt_two (n + 1))

/-- An admissible walk tolerance exponent computed from the rational coefficient. -/
def precWalk (pub : A37Public d γ ε) (n : ℕ) : ℕ :=
  30 * n + 2 + rationalGuard (walkConstQ pub n) + (walkLength pub n).size

/-- The exact source precision for the starting ball. -/
def precStart (pub : A37Public d γ ε) (n : ℕ) : ℕ :=
  precWalk pub n + n.size + Nat.clog 2 ⌈(1 : ℝ) + (pub.prm.R : ℝ)⌉₊ + 20

/-- The exact source precision for the proposal ball. -/
def precProposal (pub : A37Public d γ ε) (n : ℕ) : ℕ :=
  precWalk pub n + n.size + 1 + 20

/-- An admissible reference tolerance exponent computed from the rational coefficient. -/
def precRef (pub : A37Public d γ ε) (n : ℕ) : ℕ :=
  30 * n + 2 + rationalGuard (refConstQ pub n)

/-- The reference Gaussian accuracy exponent, including its variance factor. -/
def precGaussExponent (pub : A37Public d γ ε) (n : ℕ) : ℕ :=
  precRef pub n + rationalGuard (2 * max 1 (publicVariance pub n))

/-- The exact Gaussian-source precision at the chosen reference exponent. -/
def precGauss (pub : A37Public d γ ε) (n : ℕ) : ℕ :=
  precGaussExponent pub n + n.size + 20

/-- The three branch coins all use this number of fair bits. -/
def precCoin (n : ℕ) : ℕ := 30 * n + 4

theorem precGauss_eq (pub : A37Public d γ ε) (n : ℕ) :
    precGauss pub n = KSFinite.gaussPrecision n (precGaussExponent pub n) := by
  simp [precGauss, KSFinite.gaussPrecision, clog_succ_eq_size]

private theorem radius_max (pub : A37Public d γ ε) : max (1 : ℝ) (2 / pub.prm.R) = 1 := by
  have hR : (4 : ℝ) ≤ pub.prm.R := by exact_mod_cast pub.prm.four_le_R
  exact max_eq_left ((div_le_one (by linarith : (0 : ℝ) < pub.prm.R)).2 (by linarith))

private theorem proposal_ceil (pub : A37Public d γ ε) (n : ℕ) :
    ⌈(1 : ℝ) + (proposalRadius pub n : ℝ)⌉₊ = 2 := by
  have hL := lipQ_nonneg pub n
  have hupperQ : proposalRadius pub n ≤ 1 / 2 := by
    unfold proposalRadius
    refine (min_le_left _ _).trans ?_
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have hupper : (proposalRadius pub n : ℝ) ≤ 1 / 2 := by
    have h : (proposalRadius pub n : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hupperQ
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
  have hpos : (0 : ℝ) < proposalRadius pub n := by exact_mod_cast proposalRadius_pos pub n
  apply (Nat.ceil_eq_iff (by decide : (2 : ℕ) ≠ 0)).2
  constructor
  · norm_num only [Nat.reduceSub, Nat.cast_one]
    exact lt_add_of_pos_right 1 hpos
  · change 1 + (proposalRadius pub n : ℝ) ≤ (2 : ℝ)
    linarith only [hupper]

section Inputs

variable (pub : A37Public d γ ε) (n : ℕ) {Tp : Type}
variable (lowerV lowerW : KSMain.Graph n → ℚ)
variable (field : KSMain.Graph n → SignSketch pub.prm.CT n → (Fin n → ℤ) → Tp → ℝ)

local notation "I" => inputsAt pub n lowerV lowerW field

theorem publicVariance_cast : (publicVariance pub n : ℝ) = (I).v := by
  simp [publicVariance, inputsAt]

private theorem walkConstQ_cast :
    (walkConstQ pub n : ℝ) = walkConst n (I).N (I).R (I).ℓ (I).hy (I).Mr := by
  simp only [walkConstQ, walkConst, inputsAt]
  push_cast
  rw [KSFinite.boundaryFactor_ratCast]
  simp only [Rat.cast_natCast]

private theorem refConstQ_cast :
    (refConstQ pub n : ℝ) = refConst n (I).Kref (I).R (I).v (I).Mr := by
  change (refConstQ pub n : ℝ) =
    refConst n (12 * n) (pub.prm.R : ℝ) (I).v (pub.prm.M : ℝ)
  rw [← publicVariance_cast pub n lowerV lowerW field]
  unfold refConstQ refConst
  push_cast
  rw [KSRefSim.gaussFactor_ratCast]
  simp only [Rat.cast_natCast]

theorem precWalk_ge : walkPrecision n (I).N (I).R (I).ℓ (I).hy (I).Mr ≤ precWalk pub n := by
  have hcoef := clog_ceil_le_guard (walkConstQ pub n)
  rw [walkConstQ_cast pub n lowerV lowerW field] at hcoef
  have hR : max (1 : ℝ) (2 / (I).R) = 1 := radius_max pub
  let N := walkLength pub n
  have hN : (I).N = N := rfl
  have hceil : ⌈(N : ℝ) + 1⌉₊ = N + 1 := by
    rw [show (N : ℝ) + 1 = ((N + 1 : ℕ) : ℝ) by simp, Nat.ceil_natCast]
  unfold walkPrecision precWalk
  rw [hR, mul_one, hN, hceil, clog_succ_eq_size]
  exact Nat.add_le_add_right (Nat.add_le_add_left hcoef _) _

theorem precRef_ge : refPrecision n (I).Kref (I).R (I).v (I).Mr ≤ precRef pub n := by
  have hcoef := clog_ceil_le_guard (refConstQ pub n)
  rw [refConstQ_cast pub n lowerV lowerW field] at hcoef
  have hR : max (1 : ℝ) (2 / (I).R) = 1 := radius_max pub
  unfold refPrecision precRef
  rw [hR]
  norm_num
  omega

theorem precStart_eq :
    precStart pub n = KSFinite.ballPrecision n (precWalk pub n) (I).R := by
  simp [precStart, KSFinite.ballPrecision, inputsAt, clog_succ_eq_size]

theorem precProposal_eq :
    precProposal pub n = KSFinite.ballPrecision n (precWalk pub n) (I).ℓ := by
  have hL : ⌈(1 : ℝ) + (I).ℓ⌉₊ = 2 := proposal_ceil pub n
  simp only [precProposal, KSFinite.ballPrecision, hL, clog_succ_eq_size,
    show Nat.clog 2 2 = 1 by decide]

theorem precGaussExponent_error :
    1 / (2 : ℝ) ^ precGaussExponent pub n * (2 * max 1 (I).v) ≤
      1 / (2 : ℝ) ^ precRef pub n := by
  have h := rationalGuard_bound (2 * max 1 (publicVariance pub n))
  have hv := publicVariance_cast pub n lowerV lowerW field
  simp only [Rat.cast_mul, Rat.cast_max, Rat.cast_ofNat, Rat.cast_one] at h
  rw [hv] at h
  let e := rationalGuard (2 * max 1 (publicVariance pub n))
  change 1 / (2 : ℝ) ^ (precRef pub n + e) * (2 * max 1 (I).v) ≤ _
  calc
    _ ≤ 1 / (2 : ℝ) ^ (precRef pub n + e) * (2 : ℝ) ^ e :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [pow_add]
      have he : (2 : ℝ) ^ e ≠ 0 := by positivity
      have hr : (2 : ℝ) ^ precRef pub n ≠ 0 := by positivity
      field_simp [he, hr]

end Inputs

end

end PurePrivacy1694.PolyEval
