import Solutions.SBMPartialLaplace
import Solutions.PolyEvalExpCost

set_option autoImplicit false

open MeasureTheory Set
open PurePrivacy1694.PolyEval PurePrivacy1694.PolyRational PurePrivacy1694.PolyComputable

namespace PurePrivacy1694.SBMPartial.Laplace

/-- Center-zero Laplace CDF in the form used by the finite scalar releases. -/
noncomputable def cdfAt (ρ x : ℝ) : ℝ :=
  if x ≤ 0 then (1 / 2) * Real.exp (ρ * x)
  else 1 - (1 / 2) * Real.exp (-ρ * x)

theorem cdfAt_eq_measure {ρ : ℝ} (hρ : 0 < ρ) (t a : ℝ) :
    cdfAt ρ (a - t) = (law ρ t).real (Iic a) := by
  rw [cdf hρ]
  simp [cdfAt]

private theorem cdfAt_nonneg_branch (ρ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    cdfAt ρ x = 1 - (1 / 2) * Real.exp (-ρ * x) := by
  rcases eq_or_lt_of_le hx with heq | hpos
  · norm_num [← heq, cdfAt]
  · simp [cdfAt, not_le.mpr hpos]

private theorem exp_drop_le {a b : ℝ} (h : a ≤ b) (hb : b ≤ 0) :
    Real.exp b - Real.exp a ≤ b - a := by
  calc
    _ = Real.exp b * (1 - Real.exp (a - b)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, show b + (a - b) = a by ring]
    _ ≤ Real.exp b * (b - a) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      linarith only [Real.add_one_le_exp (a - b)]
    _ ≤ 1 * (b - a) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hb) (sub_nonneg.mpr h)
    _ = _ := one_mul _

private theorem cdfAt_sub_le {ρ : ℝ} (hρ : 0 < ρ) {a b : ℝ} (hab : a ≤ b) :
    cdfAt ρ b - cdfAt ρ a ≤ (ρ / 2) * (b - a) := by
  have hleft {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 0) :
      cdfAt ρ y - cdfAt ρ x ≤ (ρ / 2) * (y - x) := by
    simp only [cdfAt, if_pos hy, if_pos (hxy.trans hy)]
    have h := exp_drop_le (mul_le_mul_of_nonneg_left hxy hρ.le)
      (mul_nonpos_of_nonneg_of_nonpos hρ.le hy)
    linarith only [h]
  have hright {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
      cdfAt ρ y - cdfAt ρ x ≤ (ρ / 2) * (y - x) := by
    rw [cdfAt_nonneg_branch ρ hx, cdfAt_nonneg_branch ρ (hx.trans hxy)]
    have h := exp_drop_le (mul_le_mul_of_nonpos_left hxy (neg_nonpos.mpr hρ.le))
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le) hx)
    linarith only [h]
  by_cases hb : b ≤ 0
  · exact hleft hab hb
  by_cases ha : 0 ≤ a
  · exact hright ha hab
  have hl := hleft (not_le.mp ha).le (le_refl 0)
  have hr := hright (le_refl 0) (not_le.mp hb).le
  linarith only [hl, hr]

/-- Changing the center by `η` changes each CDF value by at most `ρη/2`. -/
theorem cdfAt_abs_sub_le {ρ : ℝ} (hρ : 0 < ρ) (a b : ℝ) :
    |cdfAt ρ a - cdfAt ρ b| ≤ (ρ / 2) * |a - b| := by
  have hprob := isProbability ρ 0 hρ
  have hmono : Monotone (cdfAt ρ) := by
    intro x y h
    rw [← sub_zero x, cdfAt_eq_measure hρ, ← sub_zero y, cdfAt_eq_measure hρ]
    exact measureReal_mono (Iic_subset_Iic.mpr h)
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (hmono hab)), abs_of_nonpos (sub_nonpos.mpr hab)]
    linarith only [cdfAt_sub_le hρ hab]
  · rw [abs_of_nonneg (sub_nonneg.mpr (hmono hba)), abs_of_nonneg (sub_nonneg.mpr hba)]
    exact cdfAt_sub_le hρ hba

/-- Enclose the real CDF by evaluating a single exponential on a rational
argument with a public magnitude bound. -/
def cdfBounds (B k : ℕ) (ρ x : ℚ) : ℚ × ℚ :=
  if x ≤ 0 then
    let e := expBounds B k (ρ * x)
    (e.1 / 2, e.2 / 2)
  else
    let e := expBounds B k (-ρ * x)
    (1 - e.2 / 2, 1 - e.1 / 2)

theorem cdfBounds_correct (B k : ℕ) (ρ x : ℚ) (hB : |(ρ : ℝ) * x| ≤ B) :
    ((cdfBounds B k ρ x).1 : ℝ) ≤ cdfAt (ρ : ℝ) (x : ℝ) ∧
    cdfAt (ρ : ℝ) (x : ℝ) ≤ ((cdfBounds B k ρ x).2 : ℝ) ∧
    ((cdfBounds B k ρ x).2 : ℝ) - (cdfBounds B k ρ x).1 ≤ 1 / (2 : ℝ) ^ k := by
  have hk : 0 ≤ 1 / (2 : ℝ) ^ k := by positivity
  by_cases hx : x ≤ 0
  · have hxR : (x : ℝ) ≤ 0 := by exact_mod_cast hx
    obtain ⟨hlo, hhi, hw⟩ := expBounds_correct B k (x := ρ * x) (by simpa using hB)
    simp only [cdfBounds, if_pos hx, cdfAt, if_pos hxR]
    push_cast at hlo hhi ⊢
    constructor
    · linarith only [hlo]
    constructor <;> linarith only [hhi, hw, hk]
  · have hxR : ¬ (x : ℝ) ≤ 0 := by exact_mod_cast hx
    obtain ⟨hlo, hhi, hw⟩ := expBounds_correct B k (x := -ρ * x)
      (by push_cast; simpa only [neg_mul, abs_neg] using hB)
    simp only [cdfBounds, if_neg hx, cdfAt, if_neg hxR]
    push_cast at hlo hhi ⊢
    constructor
    · linarith only [hhi]
    constructor <;> linarith only [hlo, hw, hk]

abbrev CdfInput := List Bool × List Bool × ℚ × ℚ
abbrev cdfCodec := Codec.bits.prod (Codec.bits.prod (citedCodec.prod citedCodec))

/-- The scalar CDF intervals have polynomial bit cost with unary precision
and unary exponential magnitude bound. -/
theorem poly_cdfBounds :
    PolyComputable cdfCodec (citedCodec.prod citedCodec) (fun p : CdfInput =>
      cdfBounds p.1.length p.2.1.length p.2.2.1 p.2.2.2) := by
  have hB : PolyComputable cdfCodec Codec.bits (fun p => p.1) := fst
  have hk : PolyComputable cdfCodec Codec.bits (fun p => p.2.1) := fst.comp snd
  have hρ : PolyComputable cdfCodec citedCodec (fun p => p.2.2.1) := fst.comp (snd.comp snd)
  have hx : PolyComputable cdfCodec citedCodec (fun p => p.2.2.2) := snd.comp (snd.comp snd)
  have htest := poly_rat_le.comp (hx.pair (const 0))
  have hprod := poly_rat_mul.comp (hρ.pair hx)
  have hneg := poly_rat_sub.comp ((const 0).pair hprod)
  have harg := cond htest hprod hneg
  have hE := poly_expBounds.comp (hB.pair (hk.pair harg))
  have hlo := poly_rat_div.comp ((fst.comp hE).pair (const 2))
  have hhi := poly_rat_div.comp ((snd.comp hE).pair (const 2))
  have hrevlo := poly_rat_sub.comp ((const 1).pair hhi)
  have hrevhi := poly_rat_sub.comp ((const 1).pair hlo)
  refine (cond htest (hlo.pair hhi) (hrevlo.pair hrevhi)).congr ?_
  intro p
  by_cases hp : p.2.2.2 ≤ 0
  · simp [cdfBounds, hp]
  · simp [cdfBounds, hp, neg_mul]

end PurePrivacy1694.SBMPartial.Laplace
