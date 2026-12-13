import SparseMean.Assembly.DataEvents
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The sample-size arithmetic of the assembly

The frozen statement `SparseMean.Bit.Theorem10_1` assumes one size condition,
`C · sampleBound d k ε β α R ≤ n`. This file turns it into every size condition that the assembly
uses, with `C = CfinalOf …` an explicit real built from the cited constants.

Write `L = log(1/α)`, `η = etaOf c α = cα/√L`, `S₁ = k log d + log(1/β)` and split
`sampleBound = T₁ + T₂ + T₃` (`sampleBound_eq_sz`):
* `T₁ = (k² log d + log(1/β))/α²`,
* `T₂ = √L/(αε) · (k log d + log(1/(αβ)))`,
* `T₃ = log R/ε · S₁`.

Each condition below is bounded by `K₁T₁ + K₂T₂ + K₃T₃` with explicit `Kᵢ ≤ CfinalOf …`.

## The constant

`CfinalOf CG Km Ks KJ Kρ e1 c`, with `ℓ = log(1/c)`, is
`2 + 32 CG/c² + 13824 + 36 (KJ + ℓ + 2)/c + (72 Ks Km + 3 Ks (ℓ + 3))/c
  + 8 Ks/e1 · (Km + Km (Kρ + ℓ + 2) + ℓ + 3)`.
Its arguments:
* `CG`: the constant of `GaussianCore`;
* `Km`: `m ≤ Km S₁` for the sketch dimension (`mQ_upper`: `Km = 48 C_A + 8`);
* `Ks`: `ε ≤ Ks ε_s` for the sampler's privacy parameter `ε_s` (`ε_s = ε/(8(Cp + 1))` gives
  `Ks = 8(Cp + 1)`; `Cfinal` takes `16(Cp + 1)` to allow a rational rounding by a factor `2`);
* `KJ`: `J_f + 1 ≤ KJ/η` for the number of fine steps (`fineCount_le_sz`:
  `KJ = (1 + C₀)/(2 C_rob) + 1`);
* `Kρ`: `3R/δ₀ ≤ Kρ R/η` for the sampler's outer and inner radii (`sampler_ratio_le_sz`:
  `Kρ = 3/(2 C_rob) + 1`);
* `e1`: a lower bound on the sampler's split point `η₁` (`Cfinal` takes `1/64`).

`Cfinal CG CA Cp Crob C0 c` is `CfinalOf` at these choices, and `Cfinal_pos` proves `0 < Cfinal`.

## Main results (all under `SizeHyp`: the parameter hypotheses of `Theorem10_1` with `c ≤ 1/4`,
and `CfinalOf … · sampleBound ≤ n`)

* `dataEvent_size`: the condition of `dataEvent_compl_le`,
  `16 C_G (k² log d + log(4/β))/ψ(η)² ≤ n`;
* `tests_size`: `64 ≤ n`, `1/ε ≤ n`, `log₂ R + 1 ≤ n`, `1 ≤ α² n`, `log₂(1/β) + 1 ≤ n`;
* `sketch_rip_size`, `sketch_rip_prob`: `SparseRIP` at sparsity `min(2k, d)` (equivalently `2k`)
  and failure `β/8` for `m = mQ`; for `m = d` the identity map is RIP (`isRIP_idMatrix_of_eq`),
  so `signProb {σ | ¬ RIP_{2k}(sketchMap σ)} ≤ β/8` in both cases;
* `radius_coarse_size`, `radius_fine_size`: `hτc`, `hτf` of `radius_select_rat` /
  `Parts.radius_bad_le` (`(log(J_c + 1) + log(2/β))/a ≤ n/128` and
  `(log(J_f + 1) + log(2/β))/a ≤ η_r n/2`, for `ε ≤ 18a`);
* `sampler_low_size`, `sampler_high_size`: `hEM1`, `hEM2` of `sampler_tail_M1`;
* `etaQ_small_sz`: for `c ≤ 1/12`, `η ≤ η̂ ≤ 2η ≤ 1/64` and `η̂ + 5/128 ≤ 1/8` (the radius
  stage's `η ≤ 1/64` and the profile thresholds `n/32 + n/128 = 5n/128`). These are conditions on
  `c`, not on `n`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace SparseMean.Assembly

open SparseMean SparseMean.Bit

/-! ### The three terms of the sample bound -/

/-- `T₁ = (k² log d + log(1/β))/α²`. -/
def szT1 (d k : ℕ) (β α : ℝ) : ℝ := (k ^ 2 * Real.log d + Real.log (1 / β)) / α ^ 2

/-- `T₂ = √(log(1/α))/(αε) · (k log d + log(1/(αβ)))`. -/
def szT2 (d k : ℕ) (ε β α : ℝ) : ℝ :=
  Real.sqrt (Real.log (1 / α)) / (α * ε) * (k * Real.log d + Real.log (1 / (α * β)))

/-- `T₃ = log R/ε · (k log d + log(1/β))`. -/
def szT3 (d k : ℕ) (ε β R : ℝ) : ℝ := Real.log R / ε * (k * Real.log d + Real.log (1 / β))

theorem sampleBound_eq_sz (d k : ℕ) (ε β α R : ℝ) :
    sampleBound d k ε β α R = szT1 d k β α + szT2 d k ε β α + szT3 d k ε β R := rfl

/-! ### The constant -/

/-- The explicit constant, as a function of `CG, Km, Ks, KJ, Kρ, e1` and `c`. -/
def CfinalOf (CG Km Ks KJ Kρ e1 c : ℝ) : ℝ :=
  2 + 32 * CG / c ^ 2 + 13824 + 36 * (KJ + Real.log (1 / c) + 2) / c +
    (72 * Ks * Km + 3 * Ks * (Real.log (1 / c) + 3)) / c +
    8 * Ks / e1 * (Km + Km * (Kρ + Real.log (1 / c) + 2) + Real.log (1 / c) + 3)

/-- **`Cfinal`**: `CfinalOf` with `Km = 48 C_A + 8`, `Ks = 16 (C_p + 1)`,
`KJ = (1 + C₀)/(2 C_rob) + 1`, `Kρ = 3/(2 C_rob) + 1`, `e1 = 1/64`. Here `CG` is the constant of
`GaussianCore`, `CA` (an upper bound on the rational) `C_A` of `SparseRIP` used by `mQ`, `Cp` the
constant of `HKMNPure`, `Crob` the robust constant in `δ₀ = C_rob ψ(7η)`, and `C0` the constant of
the fine grid. -/
def Cfinal (CG CA Cp Crob C0 c : ℝ) : ℝ :=
  CfinalOf CG (48 * CA + 8) (16 * (Cp + 1)) ((1 + C0) / (2 * Crob) + 1) (3 / (2 * Crob) + 1)
    (1 / 64) c

/-- Sign conditions on the arguments of `CfinalOf`. -/
structure SizeK (CG Km Ks KJ Kρ e1 : ℝ) : Prop where
  hCG : 0 ≤ CG
  hKm : 0 ≤ Km
  hKs : 0 ≤ Ks
  hKJ : 0 ≤ KJ
  hKρ : 1 ≤ Kρ
  he1 : 0 < e1

theorem sizeK_std {CG CA Cp Crob C0 : ℝ} (hCG : 0 ≤ CG) (hCA : 0 ≤ CA) (hCp : 0 ≤ Cp)
    (hCrob : 0 < Crob) (hC0 : 0 ≤ C0) :
    SizeK CG (48 * CA + 8) (16 * (Cp + 1)) ((1 + C0) / (2 * Crob) + 1) (3 / (2 * Crob) + 1)
      (1 / 64) := by
  refine ⟨hCG, by positivity, by positivity, by positivity, ?_, by norm_num⟩
  have : 0 ≤ 3 / (2 * Crob) := by positivity
  linarith

section Coeff

variable {CG Km Ks KJ Kρ e1 c : ℝ}

/-- The six summands of `CfinalOf` are nonnegative. -/
theorem CfinalOf_terms (hK : SizeK CG Km Ks KJ Kρ e1) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    0 ≤ 32 * CG / c ^ 2 ∧ 0 ≤ 36 * (KJ + Real.log (1 / c) + 2) / c ∧
      0 ≤ (72 * Ks * Km + 3 * Ks * (Real.log (1 / c) + 3)) / c ∧
      0 ≤ 8 * Ks / e1 * Km ∧
      0 ≤ 8 * Ks / e1 * (Km * (Kρ + Real.log (1 / c) + 2) + Real.log (1 / c) + 3) := by
  have hl : 0 ≤ Real.log (1 / c) := log_inv_nonneg hc0 hc1
  have h8 : 0 ≤ 8 * Ks / e1 := div_nonneg (by linarith [hK.hKs]) hK.he1.le
  have hKρ0 : 0 ≤ Kρ := by linarith [hK.hKρ]
  have hKm := hK.hKm
  have hKs := hK.hKs
  have hKJ := hK.hKJ
  have hCG := hK.hCG
  refine ⟨by positivity, by positivity, by positivity, mul_nonneg h8 hKm, mul_nonneg h8 ?_⟩
  positivity

/-- **`0 < CfinalOf`**, and in fact `2 ≤ CfinalOf`. -/
theorem two_le_CfinalOf (hK : SizeK CG Km Ks KJ Kρ e1) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    2 ≤ CfinalOf CG Km Ks KJ Kρ e1 c := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := CfinalOf_terms hK hc0 hc1
  unfold CfinalOf
  have e : 8 * Ks / e1 * (Km + Km * (Kρ + Real.log (1 / c) + 2) + Real.log (1 / c) + 3) =
      8 * Ks / e1 * Km +
        8 * Ks / e1 * (Km * (Kρ + Real.log (1 / c) + 2) + Real.log (1 / c) + 3) := by ring
  rw [e]
  linarith

theorem CfinalOf_pos (hK : SizeK CG Km Ks KJ Kρ e1) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    0 < CfinalOf CG Km Ks KJ Kρ e1 c :=
  lt_of_lt_of_le (by norm_num) (two_le_CfinalOf hK hc0 hc1)

/-- **`0 < Cfinal`** for `CG, CA, Cp, C0 ≥ 0`, `C_rob > 0` and `0 < c ≤ 1`. -/
theorem Cfinal_pos {CG CA Cp Crob C0 : ℝ} (hCG : 0 ≤ CG) (hCA : 0 ≤ CA) (hCp : 0 ≤ Cp)
    (hCrob : 0 < Crob) (hC0 : 0 ≤ C0) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    0 < Cfinal CG CA Cp Crob C0 c :=
  CfinalOf_pos (sizeK_std hCG hCA hCp hCrob hC0) hc0 hc1

/-- Every summand is at most `CfinalOf`. -/
theorem le_CfinalOf (hK : SizeK CG Km Ks KJ Kρ e1) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    32 * CG / c ^ 2 ≤ CfinalOf CG Km Ks KJ Kρ e1 c ∧ 13824 ≤ CfinalOf CG Km Ks KJ Kρ e1 c ∧
      36 * (KJ + Real.log (1 / c) + 2) / c ≤ CfinalOf CG Km Ks KJ Kρ e1 c ∧
      (72 * Ks * Km + 3 * Ks * (Real.log (1 / c) + 3)) / c ≤ CfinalOf CG Km Ks KJ Kρ e1 c ∧
      8 * Ks / e1 * Km ≤ CfinalOf CG Km Ks KJ Kρ e1 c ∧
      8 * Ks / e1 * (Km * (Kρ + Real.log (1 / c) + 2) + Real.log (1 / c) + 3) ≤
        CfinalOf CG Km Ks KJ Kρ e1 c := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := CfinalOf_terms hK hc0 hc1
  unfold CfinalOf
  have e : 8 * Ks / e1 * (Km + Km * (Kρ + Real.log (1 / c) + 2) + Real.log (1 / c) + 3) =
      8 * Ks / e1 * Km +
        8 * Ks / e1 * (Km * (Kρ + Real.log (1 / c) + 2) + Real.log (1 / c) + 3) := by ring
  rw [e]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end Coeff

/-- From `C · sB ≤ n`: `K T ≤ n` whenever `0 ≤ T ≤ sB` and `K ≤ C`. -/
theorem mul_le_of_size {C sB T K n : ℝ} (hT : 0 ≤ T) (hTs : T ≤ sB) (hK : K ≤ C)
    (hC : 0 ≤ C) (hn : C * sB ≤ n) : K * T ≤ n :=
  calc K * T ≤ C * T := mul_le_mul_of_nonneg_right hK hT
    _ ≤ C * sB := mul_le_mul_of_nonneg_left hTs hC
    _ ≤ n := hn

/-- Two terms: `K₁ T₁ + K₂ T₂ ≤ n` whenever `T₁, T₂ ≥ 0`, `T₁ + T₂ ≤ sB` and `K₁, K₂ ≤ C`. -/
theorem mul_add_mul_le_of_size {C sB T₁ T₂ K₁ K₂ n : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (hTs : T₁ + T₂ ≤ sB) (hK₁ : K₁ ≤ C) (hK₂ : K₂ ≤ C) (hC : 0 ≤ C) (hn : C * sB ≤ n) :
    K₁ * T₁ + K₂ * T₂ ≤ n :=
  calc K₁ * T₁ + K₂ * T₂ ≤ C * T₁ + C * T₂ :=
        add_le_add (mul_le_mul_of_nonneg_right hK₁ hT₁) (mul_le_mul_of_nonneg_right hK₂ hT₂)
    _ = C * (T₁ + T₂) := by ring
    _ ≤ C * sB := mul_le_mul_of_nonneg_left hTs hC
    _ ≤ n := hn

/-! ### Elementary facts -/

theorem exp_two_lt_ten_sz : Real.exp 2 < 10 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h0 := Real.exp_pos 1
  rw [e]
  nlinarith

theorem two_le_log_ten_sz : 2 ≤ Real.log 10 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  exact exp_two_lt_ten_sz.le

/-- `√x ≤ x` for `x ≥ 1`. -/
theorem sqrt_le_self_sz {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith

/-- `2x ≤ ψ(7x)` for `0 < x ≤ 1/8` (`log(1/(7x)) ≥ 1 - 7x ≥ 1/8 ≥ 1/9`). -/
theorem two_mul_le_psi_seven {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 8) : 2 * x ≤ psi (7 * x) := by
  unfold psi
  have h7 : 0 < 7 * x := by positivity
  have hl : 1 - (1 / (7 * x))⁻¹ ≤ Real.log (1 / (7 * x)) :=
    Real.one_sub_inv_le_log_of_pos (by positivity)
  rw [one_div, inv_inv] at hl
  have hs : (1 / 3 : ℝ) ≤ Real.sqrt (Real.log (1 / (7 * x))) := by
    rw [show (1 : ℝ) / (7 * x) = (7 * x)⁻¹ from one_div _, Real.le_sqrt (by norm_num)]
    all_goals nlinarith
  nlinarith

/-! ### The parameter hypotheses -/

/-- The parameter hypotheses of `Theorem10_1` (with `c ≤ 1/4`), over the reals. -/
structure SizeHyp (d k : ℕ) (ε β α R c : ℝ) : Prop where
  hk : 1 ≤ k
  hkd : k ≤ d
  hd : 2 ≤ d
  hε0 : 0 < ε
  hε1 : ε ≤ 1
  hβ0 : 0 < β
  hβ1 : β < 1 / 10
  hα0 : 0 < α
  hαc : α ≤ c
  hc : c ≤ 1 / 4
  hR : 2 ≤ R

/-- The hypotheses of the frozen `Theorem10_1` (rational parameters), with `c ≤ 1/4`, give
`SizeHyp` at the casts. -/
theorem sizeHyp_of_rat {d k : ℕ} {R ε α β : ℚ} {c : ℝ} (hk : 1 ≤ k) (hkd : k ≤ d) (hd : 2 ≤ d)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β) (hβ1 : β < 1 / 10) (hα0 : 0 < α)
    (hαc : (α : ℝ) ≤ c) (hR : 2 ≤ R) (hc : c ≤ 1 / 4) :
    SizeHyp d k (ε : ℝ) (β : ℝ) (α : ℝ) (R : ℝ) c where
  hk := hk
  hkd := hkd
  hd := hd
  hε0 := by exact_mod_cast hε0
  hε1 := by exact_mod_cast hε1
  hβ0 := by exact_mod_cast hβ0
  hβ1 := by
    have h := (Rat.cast_lt (K := ℝ)).2 hβ1
    push_cast at h
    exact h
  hα0 := by exact_mod_cast hα0
  hαc := hαc
  hc := hc
  hR := by exact_mod_cast hR

namespace SizeHyp

variable {d k : ℕ} {ε β α R c : ℝ} (H : SizeHyp d k ε β α R c)
include H

theorem c_pos : 0 < c := H.hα0.trans_le H.hαc

theorem c_le_one : c ≤ 1 := by linarith [H.hc]

theorem logc_nonneg : 0 ≤ Real.log (1 / c) := log_inv_nonneg H.c_pos H.c_le_one

theorem logb_ge : 2 ≤ Real.log (1 / β) :=
  two_le_log_ten_sz.trans (Real.log_le_log (by norm_num)
    (by rw [le_div_iff₀ H.hβ0]; linarith [H.hβ1]))

theorem logd_ge : 1 / 2 ≤ Real.log d := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast H.hd
  linarith [log_two_gt_half, Real.log_le_log (by norm_num) hd']

theorem klogd_ge : 1 / 2 ≤ (k : ℝ) * Real.log d := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast H.hk
  have := H.logd_ge
  nlinarith

theorem logR_ge : 1 / 2 ≤ Real.log R := by
  linarith [log_two_gt_half, Real.log_le_log (by norm_num) H.hR]

theorem S1_ge : 2 ≤ (k : ℝ) * Real.log d + Real.log (1 / β) := by
  linarith [H.klogd_ge, H.logb_ge]

theorem L_ge : 1 ≤ Real.log (1 / α) := by
  refine one_le_log_four.trans (Real.log_le_log (by norm_num) ?_)
  rw [le_div_iff₀ H.hα0]
  linarith [H.hαc, H.hc]

theorem L_le : Real.log (1 / α) ≤ 1 / α := by
  have := Real.log_le_sub_one_of_pos (x := 1 / α) (by have := H.hα0; positivity)
  linarith

theorem sqrtL_ge : 1 ≤ Real.sqrt (Real.log (1 / α)) := Real.one_le_sqrt.2 H.L_ge

theorem sqrtL_le_L : Real.sqrt (Real.log (1 / α)) ≤ Real.log (1 / α) := sqrt_le_self_sz H.L_ge

theorem sqrtL_le_inv : Real.sqrt (Real.log (1 / α)) ≤ 1 / α := H.sqrtL_le_L.trans H.L_le

theorem one_le_inv_alpha : 1 ≤ 1 / α := H.sqrtL_ge.trans H.sqrtL_le_inv

theorem log_inv_mul : Real.log (1 / (α * β)) = Real.log (1 / α) + Real.log (1 / β) := by
  rw [show 1 / (α * β) = (1 / α) * (1 / β) by ring]
  exact Real.log_mul (by have := H.hα0; positivity) (by have := H.hβ0; positivity)

theorem eta_pos : 0 < etaOf c α := by
  unfold etaOf
  have := H.sqrtL_ge
  exact div_pos (mul_pos H.c_pos H.hα0) (by linarith)

omit H in
/-- `1/η = √L/(cα)`. -/
theorem inv_eta : 1 / etaOf c α = Real.sqrt (Real.log (1 / α)) / (c * α) := by
  unfold etaOf
  rw [one_div_div]

theorem eta_le_mul : etaOf c α ≤ c * α := by
  unfold etaOf
  exact div_le_self (mul_pos H.c_pos H.hα0).le H.sqrtL_ge

theorem eta_le_alpha : etaOf c α ≤ α := by
  refine H.eta_le_mul.trans ?_
  have := H.hα0
  nlinarith [H.c_le_one]

theorem log_inv_eta_ge : Real.log (1 / α) ≤ Real.log (1 / etaOf c α) :=
  Real.log_le_log (by have := H.hα0; positivity)
    (one_div_le_one_div_of_le H.eta_pos H.eta_le_alpha)

/-- `log(1/η) ≤ log(1/c) + 2L`. -/
theorem log_inv_eta_le : Real.log (1 / etaOf c α) ≤ Real.log (1 / c) + 2 * Real.log (1 / α) := by
  have hs := H.sqrtL_ge
  have hc := H.c_pos
  have ha := H.hα0
  have e : 1 / etaOf c α = Real.sqrt (Real.log (1 / α)) * ((1 / c) * (1 / α)) := by
    rw [inv_eta]; field_simp
  rw [e, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  have h1 := Real.log_le_sub_one_of_pos (x := Real.sqrt (Real.log (1 / α))) (by positivity)
  linarith [H.sqrtL_le_L]

/-- `η √L = cα`. -/
theorem eta_mul_sqrtL : etaOf c α * Real.sqrt (Real.log (1 / α)) = c * α := by
  unfold etaOf
  have := H.sqrtL_ge
  field_simp

theorem T1_ge : 16 * Real.log (1 / β) ≤ szT1 d k β α := by
  unfold szT1
  have ha := H.hα0
  have hα4 : α ≤ 1 / 4 := H.hαc.trans H.hc
  have hkl : 0 ≤ (k : ℝ) ^ 2 * Real.log d := by
    have := H.logd_ge
    positivity
  have hb := H.logb_ge
  rw [le_div_iff₀ (by positivity)]
  have : α ^ 2 ≤ 1 / 16 := by nlinarith
  nlinarith

theorem T1_nonneg : 0 ≤ szT1 d k β α := by
  have := H.T1_ge
  have := H.logb_ge
  linarith

theorem Y_ge : Real.log (1 / (α * β)) ≤ (k : ℝ) * Real.log d + Real.log (1 / (α * β)) := by
  linarith [H.klogd_ge]

theorem Y_nonneg : 0 ≤ (k : ℝ) * Real.log d + Real.log (1 / (α * β)) := by
  rw [H.log_inv_mul]
  linarith [H.klogd_ge, H.L_ge, H.logb_ge]

theorem u_pos : 0 < Real.sqrt (Real.log (1 / α)) / (α * ε) := by
  have := H.sqrtL_ge
  have := H.hα0
  have := H.hε0
  exact div_pos (by linarith) (by positivity)

theorem T2_nonneg : 0 ≤ szT2 d k ε β α := mul_nonneg H.u_pos.le H.Y_nonneg

theorem T3_nonneg : 0 ≤ szT3 d k ε β R := by
  unfold szT3
  have := H.logR_ge
  have := H.S1_ge
  have := H.hε0
  exact mul_nonneg (div_nonneg (by linarith) this.le) (by linarith)

theorem T1_le : szT1 d k β α ≤ sampleBound d k ε β α R := by
  rw [sampleBound_eq_sz]; linarith [H.T2_nonneg, H.T3_nonneg]

theorem T2_le : szT2 d k ε β α ≤ sampleBound d k ε β α R := by
  rw [sampleBound_eq_sz]; linarith [H.T1_nonneg, H.T3_nonneg]

theorem T3_le : szT3 d k ε β R ≤ sampleBound d k ε β α R := by
  rw [sampleBound_eq_sz]; linarith [H.T1_nonneg, H.T2_nonneg]

theorem T23_le : szT2 d k ε β α + szT3 d k ε β R ≤ sampleBound d k ε β α R := by
  rw [sampleBound_eq_sz]; linarith [H.T1_nonneg]

/-- `1/(εη) = u/c` with `u = √L/(αε)`. -/
theorem inv_eps_eta :
    1 / (ε * etaOf c α) = Real.sqrt (Real.log (1 / α)) / (α * ε) / c := by
  have := H.c_pos; have := H.hα0; have := H.hε0; have := H.sqrtL_ge
  unfold etaOf
  field_simp

end SizeHyp

/-- `log(t/b) ≤ 2 log(1/b)` for `0 < t ≤ 1/b`. -/
theorem log_div_le_two_log_sz {b t : ℝ} (hb : 0 < b) (ht : 0 < t) (htb : t ≤ 1 / b) :
    Real.log (t / b) ≤ 2 * Real.log (1 / b) := by
  rw [show t / b = t * (1 / b) by ring, Real.log_mul ht.ne' (by positivity)]
  have := Real.log_le_log ht htb
  linarith

/-! ### (a) The data event -/

section Main

variable {d k : ℕ} {ε β α R c n CG Km Ks KJ Kρ e1 : ℝ}

/-- `ψ(η) ≥ cα`, from `log(1/η) ≥ log(1/α)`. -/
theorem SizeHyp.psi_eta_ge (H : SizeHyp d k ε β α R c) : c * α ≤ psi (etaOf c α) := by
  unfold psi
  have hs : Real.sqrt (Real.log (1 / α)) ≤ Real.sqrt (Real.log (1 / etaOf c α)) :=
    Real.sqrt_le_sqrt H.log_inv_eta_ge
  rw [← H.eta_mul_sqrtL]
  exact mul_le_mul_of_nonneg_left hs H.eta_pos.le

theorem SizeHyp.Cfinal_nonneg (H : SizeHyp d k ε β α R c) (hK : SizeK CG Km Ks KJ Kρ e1) :
    0 ≤ CfinalOf CG Km Ks KJ Kρ e1 c :=
  (CfinalOf_pos hK H.c_pos H.c_le_one).le

theorem SizeHyp.n_nonneg (H : SizeHyp d k ε β α R c) (hK : SizeK CG Km Ks KJ Kρ e1)
    (hn : CfinalOf CG Km Ks KJ Kρ e1 c * sampleBound d k ε β α R ≤ n) : 0 ≤ n := by
  have := mul_nonneg (H.Cfinal_nonneg hK) (H.T1_nonneg.trans H.T1_le)
  linarith

/-- **(a) The sample-size condition of `dataEvent_compl_le`.** -/
theorem dataEvent_size (H : SizeHyp d k ε β α R c) (hK : SizeK CG Km Ks KJ Kρ e1)
    (hn : CfinalOf CG Km Ks KJ Kρ e1 c * sampleBound d k ε β α R ≤ n) :
    16 * CG * (k ^ 2 * Real.log d + Real.log (4 / β)) / psi (etaOf c α) ^ 2 ≤ n := by
  have hca : 0 < c * α := mul_pos H.c_pos H.hα0
  have hpsi := H.psi_eta_ge
  have hb := H.logb_ge
  have hβ := H.hβ0
  have hCG := hK.hCG
  have hkl : 0 ≤ (k : ℝ) ^ 2 * Real.log d := by have := H.logd_ge; positivity
  have h4 : Real.log (4 / β) ≤ 2 * Real.log (1 / β) :=
    log_div_le_two_log_sz hβ (by norm_num) (by rw [le_div_iff₀ hβ]; linarith [H.hβ1])
  have h40 : 0 ≤ Real.log (4 / β) :=
    Real.log_nonneg (by rw [le_div_iff₀ hβ]; linarith [H.hβ1])
  have hX0 : 0 ≤ 16 * CG * ((k : ℝ) ^ 2 * Real.log d + Real.log (4 / β)) := by positivity
  calc 16 * CG * ((k : ℝ) ^ 2 * Real.log d + Real.log (4 / β)) / psi (etaOf c α) ^ 2
      ≤ 16 * CG * ((k : ℝ) ^ 2 * Real.log d + Real.log (4 / β)) / (c * α) ^ 2 :=
        div_le_div_of_nonneg_left hX0 (by positivity) (pow_le_pow_left₀ hca.le hpsi 2)
    _ ≤ 32 * CG * ((k : ℝ) ^ 2 * Real.log d + Real.log (1 / β)) / (c * α) ^ 2 :=
        div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    _ = 32 * CG / c ^ 2 * szT1 d k β α := by
        unfold szT1
        have := H.c_pos
        have := H.hα0
        field_simp
    _ ≤ n := mul_le_of_size H.T1_nonneg H.T1_le (le_CfinalOf hK H.c_pos H.c_le_one).1
        (H.Cfinal_nonneg hK) hn

/-! ### (b) The parameter tests -/

/-- **(b) The parameter tests**: `64 ≤ n`, `1/ε ≤ n`, `log₂ R + 1 ≤ n`, `1 ≤ α² n` and
`log₂(1/β) + 1 ≤ n` (the `+ 1` covers ceilings). -/
theorem tests_size (H : SizeHyp d k ε β α R c) (hK : SizeK CG Km Ks KJ Kρ e1)
    (hn : CfinalOf CG Km Ks KJ Kρ e1 c * sampleBound d k ε β α R ≤ n) :
    64 ≤ n ∧ 1 / ε ≤ n ∧ Real.logb 2 R + 1 ≤ n ∧ 1 ≤ α ^ 2 * n ∧
      Real.logb 2 (1 / β) + 1 ≤ n := by
  have hC2 := two_le_CfinalOf hK H.c_pos H.c_le_one
  have hC0 := H.Cfinal_nonneg hK
  have h2T1 : 2 * szT1 d k β α ≤ n := mul_le_of_size H.T1_nonneg H.T1_le hC2 hC0 hn
  have h2T3 : 2 * szT3 d k ε β R ≤ n := mul_le_of_size H.T3_nonneg H.T3_le hC2 hC0 hn
  have hT1 := H.T1_ge
  have hb := H.logb_ge
  have hl2 := log_two_gt_half
  have hR := H.logR_ge
  have hS := H.S1_ge
  have hε := H.hε0
  have hε1 := H.hε1
  have hα := H.hα0
  set S1 := (k : ℝ) * Real.log d + Real.log (1 / β) with hS1
  have hRS : 1 ≤ Real.log R * S1 := by nlinarith
  have hT3e : szT3 d k ε β R = Real.log R * S1 / ε := by unfold szT3; ring
  have hT3a : Real.log R * S1 ≤ szT3 d k ε β R := by
    rw [hT3e, le_div_iff₀ hε]; nlinarith
  have hT3b : 1 / ε ≤ szT3 d k ε β R := by
    rw [hT3e]; exact div_le_div_of_nonneg_right hRS hε.le
  have hlogbR : Real.logb 2 R ≤ 2 * Real.log R := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]; nlinarith
  have hlogbβ : Real.logb 2 (1 / β) ≤ 2 * Real.log (1 / β) := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]; nlinarith
  have hαT1 : α ^ 2 * szT1 d k β α = (k : ℝ) ^ 2 * Real.log d + Real.log (1 / β) := by
    unfold szT1; field_simp
  have hkl : 0 ≤ (k : ℝ) ^ 2 * Real.log d := by have := H.logd_ge; positivity
  refine ⟨by linarith, by linarith, by nlinarith, ?_, by linarith⟩
  have := mul_le_mul_of_nonneg_left h2T1 (sq_nonneg α)
  nlinarith

/-! ### (c) The sketch -/

/-- The body of `SparseRIP` with the constant `C_A`. -/
def SparseRIPWithSz (CA : ℝ) : Prop :=
  ∀ (s d m : ℕ) (β : ℝ), 1 ≤ s → s ≤ d → 2 ≤ d → 0 < β → β < 1 →
    CA * (s * Real.log d + Real.log (1 / β)) ≤ m →
    signProb m d {σ | ¬ IsRIP s (1 / 10) (matMap (signMatrix σ))} ≤ ENNReal.ofReal β

theorem sparseRIPWithSz_of (h : SparseRIP) : ∃ CA : ℝ, 2 ≤ CA ∧ SparseRIPWithSz CA := h

/-- **(c) The cited condition of `SparseRIP` for `m = mQ < d`**, at sparsity `min(2k, d)` and
failure probability `β/8`: `C_A (min(2k, d) log d + log(1/(β/8))) ≤ m`, for any real `C_A` below
the rational `C_A` that `mQ` uses. -/
theorem sketch_rip_size {CA : ℝ} {CAq : ℚ} (hCA0 : 0 ≤ CA) (hCA : CA ≤ CAq) {d k : ℕ} {β : ℚ}
    (hβ0 : 0 < β) (hβ8 : β ≤ 8) (hm : mQ CAq d k β < d) :
    CA * (((min (2 * k) d : ℕ) : ℝ) * Real.log d + Real.log (1 / ((β : ℝ) / 8))) ≤
      mQ CAq d k β := by
  have hCAq : 0 ≤ CAq := by
    have : (0 : ℝ) ≤ CAq := hCA0.trans hCA
    exact_mod_cast this
  have h := mQ_lower' hCAq hβ0 hβ8 hm
  have hβ' : (0 : ℝ) < β := by exact_mod_cast hβ0
  have hβ8' : (β : ℝ) ≤ 8 := by exact_mod_cast hβ8
  have hl : 0 ≤ Real.log (8 / (β : ℝ)) := Real.log_nonneg (by rw [le_div_iff₀ hβ']; linarith)
  have hd : 0 ≤ Real.log (d : ℝ) := Real.log_natCast_nonneg d
  have hmin : ((min (2 * k) d : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
    have : min (2 * k) d ≤ 2 * k := min_le_left _ _
    exact_mod_cast this
  rw [one_div_div]
  refine le_trans ?_ h
  have hX : ((min (2 * k) d : ℕ) : ℝ) * Real.log d + Real.log (8 / (β : ℝ)) ≤
      2 * (k : ℝ) * Real.log d + Real.log (8 / (β : ℝ)) := by nlinarith
  have hX0 : 0 ≤ ((min (2 * k) d : ℕ) : ℝ) * Real.log d + Real.log (8 / (β : ℝ)) := by positivity
  exact mul_le_mul hCA hX hX0 (hCA0.trans hCA)

/-- RIP at sparsity `min(s, d)` is RIP at sparsity `s`. -/
theorem isRIP_of_min {d m s : ℕ} {δ : ℝ} {A : Vec d →ₗ[ℝ] Vec m} (h : IsRIP (min s d) δ A) :
    IsRIP s δ A := by
  intro x hx
  apply h x
  unfold IsSparse at hx ⊢
  refine le_min hx ((Finset.card_le_univ _).trans (by simp))

theorem matMap_idMatrix {d : ℕ} (x : Vec d) : matMap (idMatrix d d) x = x := by
  ext i
  simp [matMap, idMatrix, Fin.val_inj]

/-- **The case `m = d`**: the identity map is RIP at every sparsity, with every `δ ≥ 0`. -/
theorem isRIP_idMatrix_of_eq {m d : ℕ} (h : m = d) (s : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsRIP s δ (matMap (idMatrix m d)) := by
  subst h
  intro x _
  rw [matMap_idMatrix]
  constructor <;> nlinarith [sq_nonneg ‖x‖]

theorem signProb_mono_sz {m d : ℕ} {G G' : Set (Fin m → Fin d → Bool)} (h : G ⊆ G') :
    signProb m d G ≤ signProb m d G' := by
  unfold signProb
  refine ENNReal.div_le_div_right ?_ _
  refine Nat.cast_le.2 (Finset.card_le_card fun σ hσ => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
  exact h hσ

/-- **(c) The sketch is RIP of order `2k`** (constant `1/10`) outside a set of signs of
probability at most `β/8`, for `m = mQ` (identity if `m = d`, signs otherwise). -/
theorem sketch_rip_prob {CA : ℝ} (hRIP : SparseRIPWithSz CA) {CAq : ℚ} (hCA0 : 0 ≤ CA)
    (hCA : CA ≤ CAq) {d k : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) {β : ℚ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    signProb (mQ CAq d k β) d {σ | ¬ IsRIP (2 * k) (1 / 10) (sketchMap σ)} ≤
      ENNReal.ofReal ((β : ℝ) / 8) := by
  have hβ' : (0 : ℝ) < β := by exact_mod_cast hβ0
  by_cases hm : mQ CAq d k β = d
  · have he : {σ : Fin (mQ CAq d k β) → Fin d → Bool |
        ¬ IsRIP (2 * k) (1 / 10) (sketchMap σ)} = ∅ := by
      ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      unfold sketchMap
      rw [ite_eq_left hm]
      exact isRIP_idMatrix_of_eq hm _ (by norm_num)
    rw [he]
    simp [signProb]
  · have hle : mQ CAq d k β ≤ d := by unfold mQ; exact min_le_left _ _
    have hlt : mQ CAq d k β < d := lt_of_le_of_ne hle hm
    have hsub : {σ : Fin (mQ CAq d k β) → Fin d → Bool |
        ¬ IsRIP (2 * k) (1 / 10) (sketchMap σ)} ⊆
        {σ | ¬ IsRIP (min (2 * k) d) (1 / 10) (matMap (signMatrix σ))} := by
      intro σ hσ hR
      apply hσ
      unfold sketchMap
      rw [ite_eq_right hm]
      exact isRIP_of_min hR
    refine (signProb_mono_sz hsub).trans ?_
    have hβ1' : (β : ℝ) < 1 := by exact_mod_cast hβ1
    refine hRIP _ _ _ _ (le_min (by omega) (by omega)) (min_le_right _ _) hd (by positivity)
      (by linarith) ?_
    exact sketch_rip_size hCA0 hCA hβ0 (by linarith) hlt

/-! ### (d) The radius stages -/

/-- **(d) `hτc` of `radius_select_rat`** (coarse stage, threshold `n/32`): for the stage parameter
`a ≥ ε/18` (`a = ε/18` in `budget_eq`) and `J_c ≤ R²` (e.g. `J_c = ⌈R⌉`),
`(log(J_c + 1) + log(1/(β/2)))/a ≤ n/128`. -/
theorem radius_coarse_size (H : SizeHyp d k ε β α R c) (hK : SizeK CG Km Ks KJ Kρ e1) {a : ℝ}
    (ha : 0 < a) (haε : ε ≤ 18 * a) {Jc : ℕ} (hJc : (Jc : ℝ) ≤ R ^ 2)
    (hn : CfinalOf CG Km Ks KJ Kρ e1 c * sampleBound d k ε β α R ≤ n) :
    (Real.log ((Jc : ℝ) + 1) + Real.log (1 / (β / 2))) / a ≤ n / 128 := by
  have hR := H.hR
  have hlR := H.logR_ge
  have hb := H.logb_ge
  have hS := H.S1_ge
  have hε := H.hε0
  have hβ := H.hβ0
  have hJ0 : (0 : ℝ) ≤ Jc := Nat.cast_nonneg Jc
  have h1 : Real.log ((Jc : ℝ) + 1) ≤ 3 * Real.log R := by
    have e := Real.log_pow R 3
    push_cast at e
    rw [← e]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have h1' : 0 ≤ Real.log ((Jc : ℝ) + 1) := Real.log_nonneg (by linarith)
  have h2 : Real.log (1 / (β / 2)) ≤ 2 * Real.log (1 / β) := by
    rw [one_div_div]
    exact log_div_le_two_log_sz hβ (by norm_num) (by rw [le_div_iff₀ hβ]; linarith [H.hβ1])
  set S1 := (k : ℝ) * Real.log d + Real.log (1 / β) with hS1
  set Q := 3 * Real.log R + 2 * Real.log (1 / β) with hQ
  have hQ0 : 0 ≤ Q := by linarith
  have hkl : 0 ≤ (k : ℝ) * Real.log d := by linarith [H.klogd_ge]
  have hQ6 : Q ≤ 6 * (Real.log R * S1) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hS) (show 0 ≤ Real.log R by linarith),
      mul_nonneg (show 0 ≤ 2 * Real.log R - 1 by linarith) (show 0 ≤ S1 by linarith)]
  have hT3 : 13824 * szT3 d k ε β R ≤ n := mul_le_of_size H.T3_nonneg H.T3_le
    (le_CfinalOf hK H.c_pos H.c_le_one).2.1 (H.Cfinal_nonneg hK) hn
  calc (Real.log ((Jc : ℝ) + 1) + Real.log (1 / (β / 2))) / a ≤ Q / a :=
        div_le_div_of_nonneg_right (by linarith) ha.le
    _ ≤ 18 * Q / ε := by rw [div_le_div_iff₀ ha hε]; nlinarith
    _ ≤ 18 * (6 * (Real.log R * S1)) / ε :=
        div_le_div_of_nonneg_right (by linarith) hε.le
    _ = 108 * szT3 d k ε β R := by unfold szT3; ring
    _ ≤ n / 128 := by linarith

/-- **(d) `hτf` of `radius_select_rat`** (fine stage, threshold `2η_r n`): for `a ≥ ε/18`, the
radius stage's level `η_r ≥ η` and `J_f + 1 ≤ KJ/η`,
`(log(J_f + 1) + log(1/(β/2)))/a ≤ η_r n/2`. -/
theorem radius_fine_size (H : SizeHyp d k ε β α R c) (hK : SizeK CG Km Ks KJ Kρ e1) {a : ℝ}
    (ha : 0 < a) (haε : ε ≤ 18 * a) {ηr : ℝ} (hηr : etaOf c α ≤ ηr) {Jf : ℕ}
    (hJf : (Jf : ℝ) + 1 ≤ KJ / etaOf c α)
    (hn : CfinalOf CG Km Ks KJ Kρ e1 c * sampleBound d k ε β α R ≤ n) :
    (Real.log ((Jf : ℝ) + 1) + Real.log (1 / (β / 2))) / a ≤ ηr * n / 2 := by
  set η := etaOf c α with hηdef
  set L := Real.log (1 / α) with hL
  set lc := Real.log (1 / c) with hlc
  set lb := Real.log (1 / β) with hlb
  set u := Real.sqrt L / (α * ε) with hu
  have hη := H.eta_pos
  have hε := H.hε0
  have hβ := H.hβ0
  have hc := H.c_pos
  have hL1 := H.L_ge
  have hlc0 := H.logc_nonneg
  have hb := H.logb_ge
  have hKJ0 := hK.hKJ
  have hn0 := H.n_nonneg hK hn
  have hJ0 : (0 : ℝ) ≤ Jf := Nat.cast_nonneg Jf
  have hKJ : 0 < KJ := by
    have h1 : 0 < KJ / η := by linarith
    by_contra hneg
    have : KJ / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
    linarith
  have h1 : Real.log ((Jf : ℝ) + 1) ≤ Real.log KJ + Real.log (1 / η) := by
    rw [← Real.log_mul hKJ.ne' (by positivity), mul_one_div]
    exact Real.log_le_log (by linarith) hJf
  have h1' : 0 ≤ Real.log ((Jf : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hlKJ : Real.log KJ ≤ KJ * L := by
    have := Real.log_le_sub_one_of_pos hKJ
    nlinarith
  have hle := H.log_inv_eta_le
  have h2 : Real.log (1 / (β / 2)) ≤ 2 * lb := by
    rw [one_div_div]
    exact log_div_le_two_log_sz hβ (by norm_num) (by rw [le_div_iff₀ hβ]; linarith [H.hβ1])
  have h2' : 0 ≤ Real.log (1 / (β / 2)) := by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 1 / (β / 2) by
    rw [one_div_div, le_div_iff₀ hβ]; linarith [H.hβ1])]
  set K1 := KJ + lc + 2 with hK1
  set Λ := L + lb with hΛ
  set N := Real.log ((Jf : ℝ) + 1) + Real.log (1 / (β / 2)) with hN
  have hN0 : 0 ≤ N := by linarith
  have hNK : N ≤ K1 * Λ := by nlinarith
  have hu0 : 0 ≤ u := H.u_pos.le
  have hΛY : Λ ≤ (k : ℝ) * Real.log d + Real.log (1 / (α * β)) := by
    rw [H.log_inv_mul]; linarith [H.klogd_ge]
  have hT2 : 36 * K1 / c * szT2 d k ε β α ≤ n := mul_le_of_size H.T2_nonneg H.T2_le
    (le_CfinalOf hK H.c_pos H.c_le_one).2.2.1 (H.Cfinal_nonneg hK) hn
  have hT2' : Λ * u ≤ szT2 d k ε β α := by
    unfold szT2
    rw [← hu, mul_comm Λ u]
    exact mul_le_mul_of_nonneg_left hΛY hu0
  have hK10 : 0 ≤ K1 := by positivity
  have hmain : 18 * K1 * Λ * u / c ≤ n / 2 := by
    have : 36 * K1 / c * (Λ * u) ≤ 36 * K1 / c * szT2 d k ε β α :=
      mul_le_mul_of_nonneg_left hT2' (by positivity)
    have e : 18 * K1 * Λ * u / c = (36 * K1 / c * (Λ * u)) / 2 := by ring
    rw [e]
    linarith
  have key : 18 * K1 * Λ / ε = η * (18 * K1 * Λ * u / c) := by
    have e1' := H.eta_mul_sqrtL
    rw [← hηdef, ← hL] at e1'
    rw [hu, show η * (18 * K1 * Λ * (Real.sqrt L / (α * ε)) / c) =
      18 * K1 * Λ * (η * Real.sqrt L) / (α * ε * c) by ring, e1']
    have := H.hα0
    field_simp
  calc N / a ≤ 18 * N / ε := by rw [div_le_div_iff₀ ha hε]; nlinarith
    _ ≤ 18 * (K1 * Λ) / ε := div_le_div_of_nonneg_right (by linarith) hε.le
    _ = η * (18 * K1 * Λ * u / c) := by rw [← key]; ring
    _ ≤ η * (n / 2) := mul_le_mul_of_nonneg_left hmain hη.le
    _ ≤ ηr * n / 2 := by nlinarith

/-- **The number of fine steps**: if `J_f ≤ (1 + C₀)/δ₀ + 2` with `δ₀ ≥ C_rob ψ(7η_r)`,
`η ≤ η_r ≤ 1/8`, then `J_f + 1 ≤ KJ/η` with `KJ = (1 + C₀)/(2 C_rob) + 1`. -/
theorem fineCount_le_sz {Crob C0 δ0 ηr η : ℝ} {Jf : ℕ} (hCrob : 0 < Crob) (hC0 : 0 ≤ C0)
    (hη : 0 < η) (hηr : η ≤ ηr) (hηr8 : ηr ≤ 1 / 8) (hδ : Crob * psi (7 * ηr) ≤ δ0)
    (hJf : (Jf : ℝ) ≤ (1 + C0) / δ0 + 2) :
    (Jf : ℝ) + 1 ≤ ((1 + C0) / (2 * Crob) + 1) / η := by
  have hp := two_mul_le_psi_seven (hη.trans_le hηr) hηr8
  have hδ' : 2 * Crob * η ≤ δ0 := by nlinarith
  have hδ0 : 0 < δ0 := lt_of_lt_of_le (by positivity) hδ'
  have h1 : (1 + C0) / δ0 ≤ (1 + C0) / (2 * Crob * η) :=
    div_le_div_of_nonneg_left (by linarith) (by positivity) hδ'
  have h3 : 3 ≤ 1 / η := by rw [le_div_iff₀ hη]; linarith
  have e : ((1 + C0) / (2 * Crob) + 1) / η = (1 + C0) / (2 * Crob * η) + 1 / η := by
    field_simp
  rw [e]
  linarith

/-! ### (d) The sampler's volume conditions -/

/-- `log 4 + log(1/(β · 3η_s)) ≤ (log(1/c) + 3)(log(1/α) + log(1/β))`, and it is nonnegative. -/
theorem SizeHyp.samplerP_le (H : SizeHyp d k ε β α R c) {ηs : ℝ} (hηs : etaOf c α ≤ ηs)
    (hηs8 : ηs ≤ 1 / 8) :
    0 ≤ Real.log 4 + Real.log (1 / (β * (3 * ηs))) ∧
      Real.log 4 + Real.log (1 / (β * (3 * ηs))) ≤
        (Real.log (1 / c) + 3) * (Real.log (1 / α) + Real.log (1 / β)) := by
  have hη := H.eta_pos
  have hβ := H.hβ0
  have hα := H.hα0
  have hηs0 : 0 < ηs := hη.trans_le hηs
  have hle := H.log_inv_eta_le
  have hL1 := H.L_ge
  have hlc := H.logc_nonneg
  have hb := H.logb_ge
  have h4 : Real.log 4 ≤ Real.log (1 / α) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hα]; linarith [H.hαc, H.hc])
  have h40 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlt : β * (3 * ηs) ≤ 1 := by nlinarith [H.hβ1]
  have hP0 : 0 ≤ Real.log (1 / (β * (3 * ηs))) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hmono : Real.log (1 / (β * (3 * ηs))) ≤ Real.log (1 / (β * etaOf c α)) :=
    Real.log_le_log (by positivity)
      (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  have hsplit : Real.log (1 / (β * etaOf c α)) = Real.log (1 / β) + Real.log (1 / etaOf c α) := by
    rw [show 1 / (β * etaOf c α) = (1 / β) * (1 / etaOf c α) by ring]
    exact Real.log_mul (by positivity) (by positivity)
  refine ⟨by linarith, ?_⟩
  nlinarith

/-- **(d) `hEM1` of `sampler_tail_M1`** (the low range `η' ≥ 3η_s`; the bound holds for every such
`η'`): for the sampler's privacy parameter `ε_s` with `ε ≤ Ks ε_s`, its level `η ≤ η_s ≤ 1/8`, and
`m ≤ Km (k log d + log(1/β))`. -/
theorem sampler_low_size (H : SizeHyp d k ε β α R c) (hK : SizeK CG Km Ks KJ Kρ e1)
    {εs ηs : ℝ} (hεs : 0 < εs) (hεε : ε ≤ Ks * εs) (hηs : etaOf c α ≤ ηs) (hηs8 : ηs ≤ 1 / 8)
    {m : ℕ} (hm : (m : ℝ) ≤ Km * ((k : ℝ) * Real.log d + Real.log (1 / β)))
    (hn : CfinalOf CG Km Ks KJ Kρ e1 c * sampleBound d k ε β α R ≤ n) (η' : ℝ)
    (hη' : 3 * ηs ≤ η') :
    8 * ((m : ℝ) * Real.log (9 * η' / ηs) + Real.log 4 + Real.log (1 / (β * (3 * ηs)))) /
      (εs * η') ≤ n := by
  set η := etaOf c α with hηdef
  set lc := Real.log (1 / c) with hlc
  set u := Real.sqrt (Real.log (1 / α)) / (α * ε) with hu
  set Y := (k : ℝ) * Real.log d + Real.log (1 / (α * β)) with hY
  set P := Real.log 4 + Real.log (1 / (β * (3 * ηs))) with hP
  have hη := H.eta_pos
  have hε := H.hε0
  have hc := H.c_pos
  have hηs0 : 0 < ηs := hη.trans_le hηs
  have hη'0 : 0 < η' := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hKs := hK.hKs
  have hKm := hK.hKm
  have hlc0 := H.logc_nonneg
  obtain ⟨hP0, hPle⟩ := H.samplerP_le hηs hηs8
  rw [← hP] at hP0 hPle
  have hΛY : Real.log (1 / α) + Real.log (1 / β) ≤ Y := by
    rw [hY, H.log_inv_mul]; linarith [H.klogd_ge]
  have hS1Y : (k : ℝ) * Real.log d + Real.log (1 / β) ≤ Y := by
    rw [hY, H.log_inv_mul]; linarith [H.L_ge]
  have hPY : P ≤ (lc + 3) * Y := hPle.trans (mul_le_mul_of_nonneg_left hΛY (by positivity))
  have hmY : (m : ℝ) ≤ Km * Y := hm.trans (mul_le_mul_of_nonneg_left hS1Y hKm)
  -- step A: the ratio `r = η'/η_s ≥ 3`
  set r := η' / ηs with hr
  have hr3 : 3 ≤ r := by rw [hr, le_div_iff₀ hηs0]; linarith
  have hlog9 : Real.log (9 * η' / ηs) ≤ 9 * r := by
    have := Real.log_le_sub_one_of_pos (x := 9 * η' / ηs) (by positivity)
    rw [show 9 * η' / ηs = 9 * r by rw [hr]; ring] at this ⊢
    linarith
  have hA : 8 * ((m : ℝ) * Real.log (9 * η' / ηs) + P) / (εs * η') ≤
      (72 * m + 3 * P) / (εs * ηs) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e : η' = r * ηs := by rw [hr]; field_simp
    have h1 : (m : ℝ) * Real.log (9 * η' / ηs) ≤ m * (9 * r) := mul_le_mul_of_nonneg_left hlog9 hm0
    have hq : 8 * ((m : ℝ) * Real.log (9 * η' / ηs) + P) ≤ 72 * m * r + 3 * P * r := by nlinarith
    calc 8 * ((m : ℝ) * Real.log (9 * η' / ηs) + P) * (εs * ηs)
        ≤ (72 * m * r + 3 * P * r) * (εs * ηs) := mul_le_mul_of_nonneg_right hq (by positivity)
      _ = (72 * m + 3 * P) * (εs * η') := by rw [e]; ring
  -- step B: from `ε_s, η_s` to `ε, η`
  have hX0 : 0 ≤ 72 * (m : ℝ) + 3 * P := by positivity
  have hB : (72 * m + 3 * P) / (εs * ηs) ≤ Ks * (72 * m + 3 * P) / (ε * η) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ε * η ≤ Ks * εs * ηs := by
      calc ε * η ≤ (Ks * εs) * ηs := mul_le_mul hεε hηs hη.le (by positivity)
        _ = Ks * εs * ηs := by ring
    nlinarith
  -- step C: in terms of `T₂ = u Y`
  have hC : Ks * (72 * m + 3 * P) / (ε * η) ≤
      (72 * Ks * Km + 3 * Ks * (lc + 3)) / c * szT2 d k ε β α := by
    have e : Ks * (72 * m + 3 * P) / (ε * η) = Ks * (72 * m + 3 * P) * (u / c) := by
      rw [div_eq_mul_one_div, H.inv_eps_eta]
    rw [e]
    have hT : szT2 d k ε β α = u * Y := rfl
    rw [hT]
    have hX : Ks * (72 * m + 3 * P) ≤ (72 * Ks * Km + 3 * Ks * (lc + 3)) * Y := by nlinarith
    have hu0 : 0 ≤ u / c := div_nonneg H.u_pos.le hc.le
    calc Ks * (72 * m + 3 * P) * (u / c) ≤ (72 * Ks * Km + 3 * Ks * (lc + 3)) * Y * (u / c) :=
          mul_le_mul_of_nonneg_right hX hu0
      _ = (72 * Ks * Km + 3 * Ks * (lc + 3)) / c * (u * Y) := by ring
  have hT2 := mul_le_of_size H.T2_nonneg H.T2_le (le_CfinalOf hK H.c_pos H.c_le_one).2.2.2.1
    (H.Cfinal_nonneg hK) hn
  calc 8 * ((m : ℝ) * Real.log (9 * η' / ηs) + Real.log 4 + Real.log (1 / (β * (3 * ηs)))) /
        (εs * η') = 8 * ((m : ℝ) * Real.log (9 * η' / ηs) + P) / (εs * η') := by rw [hP]; ring
    _ ≤ n := hA.trans (hB.trans (hC.trans hT2))

/-- **The sampler's radius ratio**: `δ₀ ≥ C_rob ψ(7η_s)`, `η ≤ η_s ≤ 1/8`, `R ≥ 0` give
`3R/δ₀ ≤ Kρ R/η` with `Kρ = 3/(2 C_rob) + 1`. -/
theorem sampler_ratio_le_sz {Crob δ0 ηs η R : ℝ} (hCrob : 0 < Crob) (hη : 0 < η) (hηs : η ≤ ηs)
    (hηs8 : ηs ≤ 1 / 8) (hδ : Crob * psi (7 * ηs) ≤ δ0) (hR : 0 ≤ R) :
    3 * R / δ0 ≤ (3 / (2 * Crob) + 1) * R / η := by
  have hp := two_mul_le_psi_seven (hη.trans_le hηs) hηs8
  have hδ' : 2 * Crob * η ≤ δ0 := by nlinarith
  calc 3 * R / δ0 ≤ 3 * R / (2 * Crob * η) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hδ'
    _ = 3 / (2 * Crob) * R / η := by field_simp
    _ ≤ (3 / (2 * Crob) + 1) * R / η := by
        apply div_le_div_of_nonneg_right _ hη.le
        nlinarith

/-- The arithmetic core of `sampler_high_size`, in plain real variables: with `lK = log Kρ`,
`lR = log R`, `lη = log(1/η)`, `Λ = log(1/α) + log(1/β)`, `T₃ = lR S₁/ε` and `T₂ = u Y`,
`(m (lK + lR + lη) + P)/ε ≤ Km T₃ + (Km (Kρ + ℓ + 2) + ℓ + 3) T₂`. -/
theorem high_arith_sz {m Km Kρ lc L lK lη lR P Λ S1 Y u ε : ℝ} (hε : 0 < ε) (hm0 : 0 ≤ m)
    (hKm : 0 ≤ Km) (hlc0 : 0 ≤ lc) (hL1 : 1 ≤ L) (hKρ : 1 ≤ Kρ) (hlK : lK ≤ Kρ * L)
    (hlη : lη ≤ lc + 2 * L) (hlR : 0 ≤ lR) (hm : m ≤ Km * S1) (hS1Y : S1 ≤ Y)
    (hP : P ≤ (lc + 3) * Λ) (hΛY : Λ ≤ Y) (hΛ0 : 0 ≤ Λ) (hu1 : 1 / ε ≤ u) (hLu : L / ε ≤ u) :
    (m * (lK + lR + lη) + P) / ε ≤
      Km * (lR * S1 / ε) + (Km * (Kρ + lc + 2) + lc + 3) * (u * Y) := by
  have hu0 : 0 ≤ u := le_trans (by positivity) hu1
  have hie : 0 < 1 / ε := by positivity
  -- the `log R` part
  have hA : m * lR / ε ≤ Km * (lR * S1 / ε) := by
    rw [show Km * (lR * S1 / ε) = Km * S1 * lR / ε by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm hlR) hε.le
  -- the `log Kρ + log(1/η)` part
  have hlcL : lc ≤ lc * L := le_mul_of_one_le_right hlc0 hL1
  have h1 : lK + lη ≤ (Kρ + lc + 2) * L := by
    have e : (Kρ + lc + 2) * L = Kρ * L + lc * L + 2 * L := by ring
    rw [e]; linarith
  have hK3 : 0 ≤ Kρ + lc + 2 := by linarith
  have hB : m * (lK + lη) / ε ≤ Km * (Kρ + lc + 2) * (u * Y) := by
    have h2 : m * (lK + lη) / ε ≤ m * (Kρ + lc + 2) * (L / ε) := by
      rw [show m * (Kρ + lc + 2) * (L / ε) = m * ((Kρ + lc + 2) * L) / ε by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hm0) hε.le
    have h3 : m * (Kρ + lc + 2) * (L / ε) ≤ m * (Kρ + lc + 2) * u :=
      mul_le_mul_of_nonneg_left hLu (mul_nonneg hm0 hK3)
    have hmY : m ≤ Km * Y := hm.trans (mul_le_mul_of_nonneg_left hS1Y hKm)
    have h4 : m * ((Kρ + lc + 2) * u) ≤ Km * Y * ((Kρ + lc + 2) * u) :=
      mul_le_mul_of_nonneg_right hmY (mul_nonneg hK3 hu0)
    calc m * (lK + lη) / ε ≤ m * (Kρ + lc + 2) * u := h2.trans h3
      _ = m * ((Kρ + lc + 2) * u) := by ring
      _ ≤ Km * Y * ((Kρ + lc + 2) * u) := h4
      _ = Km * (Kρ + lc + 2) * (u * Y) := by ring
  -- the `P` part
  have hC : P / ε ≤ (lc + 3) * (u * Y) := by
    have h5 : (lc + 3) * Λ ≤ (lc + 3) * Y := mul_le_mul_of_nonneg_left hΛY (by positivity)
    have h6 : (lc + 3) * Y * (1 / ε) ≤ (lc + 3) * Y * u :=
      mul_le_mul_of_nonneg_left hu1 (mul_nonneg (by positivity) (hΛ0.trans hΛY))
    calc P / ε = P * (1 / ε) := by ring
      _ ≤ (lc + 3) * Y * (1 / ε) := mul_le_mul_of_nonneg_right (hP.trans h5) hie.le
      _ ≤ (lc + 3) * Y * u := h6
      _ = (lc + 3) * (u * Y) := by ring
  have e : (m * (lK + lR + lη) + P) / ε = m * lR / ε + m * (lK + lη) / ε + P / ε := by ring
  have e2 : (Km * (Kρ + lc + 2) + lc + 3) * (u * Y) =
      Km * (Kρ + lc + 2) * (u * Y) + (lc + 3) * (u * Y) := by ring
  rw [e, e2]
  linarith

/-- `1/ε ≤ u` and `log(1/α)/ε ≤ u` for `u = √(log(1/α))/(αε)`. -/
theorem SizeHyp.u_bounds (H : SizeHyp d k ε β α R c) :
    1 / ε ≤ Real.sqrt (Real.log (1 / α)) / (α * ε) ∧
      Real.log (1 / α) / ε ≤ Real.sqrt (Real.log (1 / α)) / (α * ε) := by
  have hε := H.hε0
  have hα := H.hα0
  have h1 : 1 ≤ Real.sqrt (Real.log (1 / α)) := H.sqrtL_ge
  have h1' : Real.sqrt (Real.log (1 / α)) ≤ 1 / α := H.sqrtL_le_inv
  have hα1 : α ≤ 1 := by linarith [H.hαc, H.hc]
  have hsq : Real.sqrt (Real.log (1 / α)) * Real.sqrt (Real.log (1 / α)) = Real.log (1 / α) :=
    Real.mul_self_sqrt (by linarith [H.L_ge])
  constructor
  · rw [div_le_div_iff₀ hε (by positivity)]
    calc 1 * (α * ε) = α * ε := one_mul _
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hα1 hε.le
      _ ≤ Real.sqrt (Real.log (1 / α)) * ε := mul_le_mul_of_nonneg_right h1 hε.le
  · rw [div_le_div_iff₀ hε (by positivity)]
    have h3 : Real.sqrt (Real.log (1 / α)) * α ≤ 1 := by rw [le_div_iff₀ hα] at h1'; exact h1'
    have h5 := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg (Real.log (1 / α)))
    have h4 : Real.log (1 / α) * α ≤ Real.sqrt (Real.log (1 / α)) := by
      have e : Real.log (1 / α) * α =
          Real.sqrt (Real.log (1 / α)) * (Real.sqrt (Real.log (1 / α)) * α) := by
        rw [← mul_assoc, hsq]
      rw [e]; linarith
    calc Real.log (1 / α) * (α * ε) = (Real.log (1 / α) * α) * ε := by ring
      _ ≤ Real.sqrt (Real.log (1 / α)) * ε := mul_le_mul_of_nonneg_right h4 hε.le

/-- **(d) `hEM2` of `sampler_tail_M1`** (the high range `η' > η₁ ≥ e1`): with the inner radius
`δ₀ > 0` and `3R/δ₀ ≤ Kρ R/η`, and the hypotheses of `sampler_low_size`. -/
theorem sampler_high_size (H : SizeHyp d k ε β α R c) (hK : SizeK CG Km Ks KJ Kρ e1)
    {εs ηs δ₀ η₁ : ℝ} (hεs : 0 < εs) (hεε : ε ≤ Ks * εs) (hηs : etaOf c α ≤ ηs)
    (hηs8 : ηs ≤ 1 / 8) {m : ℕ} (hm : (m : ℝ) ≤ Km * ((k : ℝ) * Real.log d + Real.log (1 / β)))
    (hδ₀ : 0 < δ₀) (hρ : 3 * R / δ₀ ≤ Kρ * R / etaOf c α) (hη₁ : e1 ≤ η₁)
    (hn : CfinalOf CG Km Ks KJ Kρ e1 c * sampleBound d k ε β α R ≤ n) (η' : ℝ)
    (hη' : η₁ < η') :
    8 * ((m : ℝ) * Real.log (3 * R / δ₀) + Real.log 4 + Real.log (1 / (β * (3 * ηs)))) /
      (εs * η') ≤ n := by
  have hη := H.eta_pos
  have hε := H.hε0
  have hR2 := H.hR
  have hlR := H.logR_ge
  have he1 := hK.he1
  have hKρ := hK.hKρ
  have hKs := hK.hKs
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hη'0 : 0 < η' := by linarith
  obtain ⟨hP0, hPle⟩ := H.samplerP_le hηs hηs8
  -- the logarithm of the radius ratio
  have hlogρ : Real.log (3 * R / δ₀) ≤
      Real.log Kρ + Real.log R + Real.log (1 / etaOf c α) := by
    have e : Kρ * R / etaOf c α = Kρ * R * (1 / etaOf c α) := by ring
    have h1 := Real.log_le_log (by positivity) hρ
    rw [e, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at h1
    exact h1
  have hlKρ : Real.log Kρ ≤ Kρ * Real.log (1 / α) := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < Kρ by linarith)
    have h2 : Kρ ≤ Kρ * Real.log (1 / α) := le_mul_of_one_le_right (by linarith) H.L_ge
    linarith
  have hlKρ0 : 0 ≤ Real.log Kρ := Real.log_nonneg hKρ
  have hge := H.log_inv_eta_ge
  have hL0 : 0 ≤ Real.log (1 / α) := by linarith [H.L_ge]
  set Np := (m : ℝ) * (Real.log Kρ + Real.log R + Real.log (1 / etaOf c α)) +
    (Real.log 4 + Real.log (1 / (β * (3 * ηs)))) with hNp
  have hNNp : (m : ℝ) * Real.log (3 * R / δ₀) + Real.log 4 + Real.log (1 / (β * (3 * ηs))) ≤
      Np := by
    have := mul_le_mul_of_nonneg_left hlogρ hm0
    rw [hNp]; linarith
  have hNp0 : 0 ≤ Np := by
    have : 0 ≤ Real.log Kρ + Real.log R + Real.log (1 / etaOf c α) := by linarith
    rw [hNp]; positivity
  have hΛY : Real.log (1 / α) + Real.log (1 / β) ≤
      (k : ℝ) * Real.log d + Real.log (1 / (α * β)) := by
    rw [H.log_inv_mul]; linarith [H.klogd_ge]
  have hS1Y : (k : ℝ) * Real.log d + Real.log (1 / β) ≤
      (k : ℝ) * Real.log d + Real.log (1 / (α * β)) := by
    rw [H.log_inv_mul]; linarith
  obtain ⟨hu1, hLu⟩ := H.u_bounds
  have hNe := high_arith_sz (m := (m : ℝ)) (lK := Real.log Kρ) (lR := Real.log R)
    (lη := Real.log (1 / etaOf c α)) (P := Real.log 4 + Real.log (1 / (β * (3 * ηs))))
    hε hm0 hK.hKm H.logc_nonneg H.L_ge hKρ hlKρ H.log_inv_eta_le (by linarith) hm hS1Y hPle hΛY
    (by linarith [H.logb_ge]) hu1 hLu
  rw [← hNp] at hNe
  have e3 : szT3 d k ε β R =
      Real.log R * ((k : ℝ) * Real.log d + Real.log (1 / β)) / ε := by unfold szT3; ring
  rw [← e3] at hNe
  have hfin := mul_add_mul_le_of_size H.T3_nonneg H.T2_nonneg
    (by have := H.T23_le; linarith) (le_CfinalOf hK H.c_pos H.c_le_one).2.2.2.2.1
    (le_CfinalOf hK H.c_pos H.c_le_one).2.2.2.2.2 (H.Cfinal_nonneg hK) hn
  have h8 : 0 ≤ 8 * Ks / e1 := by positivity
  have hstep : 8 * Np / (εs * e1) ≤ 8 * Ks / e1 * (Np / ε) := by
    rw [show 8 * Ks / e1 * (Np / ε) = 8 * Ks * Np / (e1 * ε) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h0 : 0 ≤ 8 * Np * e1 := by positivity
    calc 8 * Np * (e1 * ε) = (8 * Np * e1) * ε := by ring
      _ ≤ (8 * Np * e1) * (Ks * εs) := mul_le_mul_of_nonneg_left hεε h0
      _ = 8 * Ks * Np * (εs * e1) := by ring
  calc 8 * ((m : ℝ) * Real.log (3 * R / δ₀) + Real.log 4 + Real.log (1 / (β * (3 * ηs)))) /
        (εs * η') ≤ 8 * Np / (εs * η') :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ 8 * Np / (εs * e1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (by linarith) hεs.le)
    _ ≤ 8 * Ks / e1 * (Np / ε) := hstep
    _ ≤ 8 * Ks / e1 * (Km * szT3 d k ε β R +
          (Km * (Kρ + Real.log (1 / c) + 2) + Real.log (1 / c) + 3) * szT2 d k ε β α) :=
        mul_le_mul_of_nonneg_left hNe h8
    _ = 8 * Ks / e1 * Km * szT3 d k ε β R +
          8 * Ks / e1 * (Km * (Kρ + Real.log (1 / c) + 2) + Real.log (1 / c) + 3) *
            szT2 d k ε β α := by ring
    _ ≤ n := hfin

/-- **The sketch dimension in `Km` form**: `m = mQ ≤ (48 C_A + 8)(k log d + log(1/β))`. -/
theorem mQ_le_sz {CA : ℝ} {CAq : ℚ} (hCAq0 : 0 ≤ CAq) (hCA : (CAq : ℝ) ≤ CA) {d k : ℕ}
    (hd : 2 ≤ d) {β : ℚ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 2) :
    (mQ CAq d k β : ℝ) ≤ (48 * CA + 8) * ((k : ℝ) * Real.log d + Real.log (1 / (β : ℝ))) := by
  refine (mQ_upper hCAq0 hd hβ0 hβ).trans ?_
  have hβ' : (0 : ℝ) < β := by exact_mod_cast hβ0
  have hβ2 : (β : ℝ) ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 hβ; push_cast at this; exact this
  have h1 : 0 ≤ Real.log (1 / (β : ℝ)) :=
    Real.log_nonneg (by rw [le_div_iff₀ hβ']; linarith)
  have h2 : 0 ≤ (k : ℝ) * Real.log d := mul_nonneg (Nat.cast_nonneg k) (Real.log_natCast_nonneg d)
  exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

end Main

/-! ### (d) Conditions on `c` -/

/-- **The radius stage's level and the profile thresholds.** For `0 < c ≤ 1/12` and
`0 < α ≤ c`: `0 < η ≤ η̂ ≤ 2η ≤ 1/64` and `η̂ + 5/128 ≤ 1/8`, with `η̂ = etaQ c α`. So
`η̂ n ≤ n/64` (the hypothesis `η ≤ 1/64` of `radius_select_rat`), and soundness applies at the
coarse threshold `n/32 + n/128 = 5n/128`. These do not involve `n`. -/
theorem etaQ_small_sz {c α : ℚ} (hc0 : 0 < c) (hc : (c : ℝ) ≤ 1 / 12) (hα0 : 0 < α)
    (hαc : (α : ℝ) ≤ c) :
    0 < etaOf c α ∧ etaOf c α ≤ ((etaQ c α : ℚ) : ℝ) ∧ ((etaQ c α : ℚ) : ℝ) ≤ 2 * etaOf c α ∧
      2 * etaOf c α ≤ 1 / 64 ∧ ((etaQ c α : ℚ) : ℝ) + 5 / 128 ≤ 1 / 8 := by
  obtain ⟨h1, h2, h3, -, -⟩ := etaQ_facts hc0 (by linarith) hα0 hαc
  have hc0' : (0 : ℝ) < c := by exact_mod_cast hc0
  have hα0' : (0 : ℝ) < α := by exact_mod_cast hα0
  have hinv : (4 : ℝ) ≤ 1 / α := by rw [le_div_iff₀ hα0']; linarith
  have hlog : 1 ≤ Real.log (1 / (α : ℝ)) :=
    one_le_log_four.trans (Real.log_le_log (by norm_num) hinv)
  have hsq : 1 ≤ Real.sqrt (Real.log (1 / (α : ℝ))) := Real.one_le_sqrt.2 hlog
  have hle : etaOf c α ≤ (c : ℝ) * α := by
    unfold etaOf
    exact div_le_self (mul_pos hc0' hα0').le hsq
  have hca : (c : ℝ) * α ≤ 1 / 144 := by nlinarith
  refine ⟨h1, h2, h3, by linarith, by linarith⟩

end SparseMean.Assembly
