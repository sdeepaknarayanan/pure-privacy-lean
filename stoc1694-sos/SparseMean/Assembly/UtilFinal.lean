import SparseMean.Assembly.Tuning
import SparseMean.Assembly.UtilRadius
import SparseMean.Assembly.UtilSampler
import SparseMean.Assembly.AlgUtility
import SparseMean.Assembly.SampleSize

/-!
# The utility clause of Theorem 10.1 for the concrete algorithm

For the constants `T = tuneOf C_res C_A Cp` (`Tuning.lean`) and the constant
`C = 2 · Cfinal C_G ⌈C_A⌉ ⌈Cp⌉ C_rob (1 + 2 C₀) c` (`Cut`), the concrete algorithm
`alg (parts T solve S coinsS)` satisfies the utility clause of the frozen
`SparseMean.Bit.Theorem10_1`, for every coin count `coinsN` with `CoinsEnough`
(`utility_concrete`), and `etaQ c` satisfies the frozen `etaQ` clause (`tuneOf_etaQ_clause`).

## From `C · sampleBound ≤ n` to the conditions of the chain

`Cfinal · sampleBound ≤ n/2` and the `SampleSize.lean` lemmas give:
* the tests of `ValidIn` (`tests_size`, with `⌈log₂ ⌈x⌉⌉ ≤ log₂ x + 1`, `clog_ceil_le`);
* `tau_c`, `tau_f` of `RadConds` (`radius_coarse_size`, `radius_fine_size` at `n/2`): the
  stages use the inner failure `β/10`, so `log(20/β) = log 10 + log(2/β) ≤ 2 log(2/β)` costs the
  factor `2`. `J_f = ⌈2(1 + C₀)/δ̄₀⌉ + 1 ≤ (1 + (1 + 2C₀))/δ̄₀ + 2`, so `Cfinal` is taken at
  `1 + 2 C₀` in place of `C₀`;
* `EM1`, `EM2` of `SampConds` (`sampler_low_size`, `sampler_high_size` at `n/2`): `SampConds`
  uses the tail `β/16`, `log(1/((β/16) 3η̂)) = log 16 + log(1/(β · 3η̂))`, and
  `log(1/(β · 3η̂)) ≥ log 16`, which again costs the factor `2` (`em_double`);
* `eta_n` (`2 ≤ η̂ n`) from `tau_f`;
* the sample size of the data event (`dataEvent_size`).
The sketch condition `hm` of `util_radius` holds for every `n` (`sketch_rip_size`).
-/

open scoped ENNReal

noncomputable section

namespace SparseMean.Assembly

open SparseMean SparseMean.Bit SparseMean.TM SparseMean.Deficit SoS.Solver

/-! ### The constant `C` -/

/-- **The constant `C`**: twice `Cfinal` at `C_G`, `⌈C_A⌉`, `⌈Cp⌉`, `C_rob`, `1 + 2 C₀` and `c`. -/
def Cut (CG Cres CA Cp : ℝ) : ℝ :=
  2 * Cfinal CG (((tuneOf Cres CA Cp).CA : ℚ) : ℝ) ((tuneOf Cres CA Cp).Cp : ℝ)
    (((tuneOf Cres CA Cp).Crob : ℚ) : ℝ) (1 + 2 * (((tuneOf Cres CA Cp).C0 : ℚ) : ℝ))
    (((tuneOf Cres CA Cp).c : ℚ) : ℝ)

section Consts

variable {Cres CA Cp : ℝ}

theorem tuneOf_sizeK {CG : ℝ} (hCG : 0 ≤ CG) :
    SizeK CG (48 * (((tuneOf Cres CA Cp).CA : ℚ) : ℝ) + 8) (16 * (((tuneOf Cres CA Cp).Cp : ℝ) + 1))
      ((1 + (1 + 2 * (((tuneOf Cres CA Cp).C0 : ℚ) : ℝ))) / (2 * (((tuneOf Cres CA Cp).Crob : ℚ) : ℝ))
        + 1)
      (3 / (2 * (((tuneOf Cres CA Cp).Crob : ℚ) : ℝ)) + 1) (1 / 64) := by
  have hCA : (0 : ℝ) ≤ (((tuneOf Cres CA Cp).CA : ℚ) : ℝ) := by exact_mod_cast tuneOf_CA_nonneg
  have hCrob : (0 : ℝ) < (((tuneOf Cres CA Cp).Crob : ℚ) : ℝ) := by exact_mod_cast tuneOf_Crob_pos
  have hC0 : (0 : ℝ) ≤ (((tuneOf Cres CA Cp).C0 : ℚ) : ℝ) := by exact_mod_cast tuneOf_C0_nonneg
  exact sizeK_std hCG hCA (Nat.cast_nonneg _) hCrob (by linarith)

/-- **`0 < C`.** -/
theorem Cut_pos {CG : ℝ} (hCG : 0 ≤ CG) : 0 < Cut CG Cres CA Cp := by
  have := CfinalOf_pos (tuneOf_sizeK (Cres := Cres) (CA := CA) (Cp := Cp) hCG) tuneOf_c_pos_real
    (by linarith [tuneOf_c_le_real (Cres := Cres) (CA := CA) (Cp := Cp)])
  unfold Cut Cfinal
  linarith

/-- **The frozen `etaQ` clause**: `η ≤ etaQ c α ≤ 2η` for `0 < α ≤ c`. -/
theorem tuneOf_etaQ_clause (Cres CA Cp : ℝ) :
    ∀ α : ℚ, 0 < α → (α : ℝ) ≤ (((tuneOf Cres CA Cp).c : ℚ) : ℝ) →
      etaOf (((tuneOf Cres CA Cp).c : ℚ) : ℝ) α ≤ etaQ (tuneOf Cres CA Cp).c α ∧
        ((etaQ (tuneOf Cres CA Cp).c α : ℚ) : ℝ) ≤ 2 * etaOf (((tuneOf Cres CA Cp).c : ℚ) : ℝ) α := by
  intro α hα0 hαc
  have h1 := tuneOf_c_le_real (Cres := Cres) (CA := CA) (Cp := Cp)
  have hα4 : α ≤ 1 / 4 := by
    have : ((α : ℚ) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  exact etaQ_bounds tuneOf_c_pos.le hα0 hα4

end Consts

/-! ### Elementary facts -/

/-- `⌈log₂ ⌈x⌉⌉ ≤ log₂ x + 1` for `x ≥ 1`. -/
theorem clog_ceil_le {x : ℚ} (hx : 1 ≤ x) :
    (Nat.clog 2 ⌈x⌉₊ : ℝ) ≤ Real.logb 2 (x : ℝ) + 1 := by
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hlb : 0 ≤ Real.logb 2 (x : ℝ) := Real.logb_nonneg (by norm_num) hx'
  by_cases hN : ⌈x⌉₊ ≤ 1
  · rw [Nat.clog_of_right_le_one hN]
    push_cast
    linarith
  · push Not at hN
    have hc : 0 < Nat.clog 2 ⌈x⌉₊ := Nat.clog_pos (by norm_num) hN
    have h1 : 2 ^ (Nat.clog 2 ⌈x⌉₊).pred < ⌈x⌉₊ := Nat.pow_pred_clog_lt_self 2 hN
    have h2 : (⌈x⌉₊ : ℚ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
    have h3 : ((2 ^ (Nat.clog 2 ⌈x⌉₊).pred + 1 : ℕ) : ℚ) ≤ (⌈x⌉₊ : ℚ) := by exact_mod_cast h1
    push_cast at h3
    have h4 : (2 : ℝ) ^ (((Nat.clog 2 ⌈x⌉₊).pred : ℕ) : ℝ) < x := by
      rw [Real.rpow_natCast]
      have : (2 : ℚ) ^ (Nat.clog 2 ⌈x⌉₊).pred < x := by linarith
      exact_mod_cast this
    have h5 := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h4
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at h5
    have e : ((Nat.clog 2 ⌈x⌉₊ : ℕ) : ℝ) = (((Nat.clog 2 ⌈x⌉₊).pred : ℕ) : ℝ) + 1 := by
      rw [← Nat.succ_pred_eq_of_pos hc]; simp
    rw [e]
    linarith

/-- The doubling for the tail `β/16` of `SampConds`: from the bound with `β` at `n/2`. -/
theorem em_double {M D β x n : ℝ} (hM : 0 ≤ M) (hD : 0 < D) (hβ0 : 0 < β) (hx0 : 0 < x)
    (hβx : β * x ≤ 1 / 16) (h : 8 * (M + Real.log 4 + Real.log (1 / (β * x))) / D ≤ n / 2) :
    8 * (M + Real.log 4 + Real.log (1 / (β / 16 * x))) / D ≤ n := by
  have e : Real.log (1 / (β / 16 * x)) = Real.log 16 + Real.log (1 / (β * x)) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1
    field_simp
  have h16 : Real.log 16 ≤ Real.log (1 / (β * x)) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ (by positivity)]; linarith)
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [e]
  have h2 : 8 * (M + Real.log 4 + (Real.log 16 + Real.log (1 / (β * x)))) / D ≤
      2 * (8 * (M + Real.log 4 + Real.log (1 / (β * x))) / D) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith) hD.le
  linarith

/-- The doubling for the inner failure `β/10` of the radius stages:
`A + log(20/β) ≤ 2 (A + log(1/(β/2)))` for `A ≥ 0` and `0 < β ≤ 1/5`. -/
theorem log_twenty_le {A β : ℝ} (hA : 0 ≤ A) (hβ0 : 0 < β) (hβ : β ≤ 1 / 5) :
    A + Real.log (20 / β) ≤ 2 * (A + Real.log (1 / (β / 2))) := by
  have e : Real.log (20 / β) = Real.log 10 + Real.log (1 / (β / 2)) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1
    field_simp
    ring
  have h10 : Real.log 10 ≤ Real.log (1 / (β / 2)) :=
    Real.log_le_log (by norm_num) (by rw [one_div_div, le_div_iff₀ hβ0]; linarith)
  rw [e]
  linarith

/-! ### The parameter hypotheses and the size condition -/

/-- The parameter hypotheses of the frozen statement (utility part), for the constant `c`. -/
structure FrozenHyp (c : ℝ) (d k : ℕ) (R ε α β : ℚ) : Prop where
  hk : 1 ≤ k
  hkd : k ≤ d
  hd : 2 ≤ d
  hε0 : 0 < ε
  hε1 : ε ≤ 1
  hβ0 : 0 < β
  hβ1 : β < 1 / 10
  hα0 : 0 < α
  hαc : (α : ℝ) ≤ c
  hR : 2 ≤ R

section Size

variable {CG Cres CA Cp : ℝ} {n d k : ℕ} {R ε α β : ℚ}

theorem FrozenHyp.sizeHyp (P : FrozenHyp (((tuneOf Cres CA Cp).c : ℚ) : ℝ) d k R ε α β) :
    SizeHyp d k (ε : ℝ) (β : ℝ) (α : ℝ) (R : ℝ) (((tuneOf Cres CA Cp).c : ℚ) : ℝ) :=
  sizeHyp_of_rat P.hk P.hkd P.hd P.hε0 P.hε1 P.hβ0 P.hβ1 P.hα0 P.hαc P.hR
    (by linarith [tuneOf_c_le_real (Cres := Cres) (CA := CA) (Cp := Cp)])

theorem FrozenHyp.reals (P : FrozenHyp (((tuneOf Cres CA Cp).c : ℚ) : ℝ) d k R ε α β) :
    (0 : ℝ) < α ∧ (0 : ℝ) < ε ∧ (ε : ℝ) ≤ 1 ∧ (0 : ℝ) < β ∧ (β : ℝ) < 1 / 10 ∧ (2 : ℝ) ≤ R ∧
      α ≤ (tuneOf Cres CA Cp).c := by
  refine ⟨by exact_mod_cast P.hα0, by exact_mod_cast P.hε0, by exact_mod_cast P.hε1,
    by exact_mod_cast P.hβ0, ?_, by exact_mod_cast P.hR, by exact_mod_cast P.hαc⟩
  have := (Rat.cast_lt (K := ℝ)).2 P.hβ1
  push_cast at this
  exact this

/-- `Cfinal · sampleBound ≤ n/2`, from `C · sampleBound ≤ n`. -/
theorem cut_half (hn : Cut CG Cres CA Cp * sampleBound d k ε β α R ≤ n) :
    CfinalOf CG (48 * (((tuneOf Cres CA Cp).CA : ℚ) : ℝ) + 8)
      (16 * (((tuneOf Cres CA Cp).Cp : ℝ) + 1))
      ((1 + (1 + 2 * (((tuneOf Cres CA Cp).C0 : ℚ) : ℝ))) /
        (2 * (((tuneOf Cres CA Cp).Crob : ℚ) : ℝ)) + 1)
      (3 / (2 * (((tuneOf Cres CA Cp).Crob : ℚ) : ℝ)) + 1) (1 / 64)
      (((tuneOf Cres CA Cp).c : ℚ) : ℝ) * sampleBound d k ε β α R ≤ (n : ℝ) / 2 := by
  have e : Cut CG Cres CA Cp = 2 * CfinalOf CG (48 * (((tuneOf Cres CA Cp).CA : ℚ) : ℝ) + 8)
      (16 * (((tuneOf Cres CA Cp).Cp : ℝ) + 1))
      ((1 + (1 + 2 * (((tuneOf Cres CA Cp).C0 : ℚ) : ℝ))) /
        (2 * (((tuneOf Cres CA Cp).Crob : ℚ) : ℝ)) + 1)
      (3 / (2 * (((tuneOf Cres CA Cp).Crob : ℚ) : ℝ)) + 1) (1 / 64)
      (((tuneOf Cres CA Cp).c : ℚ) : ℝ) := rfl
  rw [e] at hn
  linarith

theorem cut_one (hn : Cut CG Cres CA Cp * sampleBound d k ε β α R ≤ n) :
    CfinalOf CG (48 * (((tuneOf Cres CA Cp).CA : ℚ) : ℝ) + 8)
      (16 * (((tuneOf Cres CA Cp).Cp : ℝ) + 1))
      ((1 + (1 + 2 * (((tuneOf Cres CA Cp).C0 : ℚ) : ℝ))) /
        (2 * (((tuneOf Cres CA Cp).Crob : ℚ) : ℝ)) + 1)
      (3 / (2 * (((tuneOf Cres CA Cp).Crob : ℚ) : ℝ)) + 1) (1 / 64)
      (((tuneOf Cres CA Cp).c : ℚ) : ℝ) * sampleBound d k ε β α R ≤ (n : ℝ) := by
  have := cut_half hn
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- **The tests**: `ValidIn T (k, d, R, ε, α, β) n`. -/
theorem validIn_of_cut (hCG : 0 < CG)
    (P : FrozenHyp (((tuneOf Cres CA Cp).c : ℚ) : ℝ) d k R ε α β)
    (hn : Cut CG Cres CA Cp * sampleBound d k ε β α R ≤ n) :
    ValidIn (tuneOf Cres CA Cp) (k, d, R, ε, α, β) n := by
  obtain ⟨h64, hεn, hRn, hαn, hβn⟩ := tests_size P.sizeHyp (tuneOf_sizeK hCG.le) (cut_one hn)
  have h64' : 64 ≤ n := by exact_mod_cast h64
  have hεn' : 1 / ε ≤ n := by
    have : ((1 / ε : ℚ) : ℝ) ≤ ((n : ℚ) : ℝ) := by push_cast; exact hεn
    exact_mod_cast this
  have hαn' : 1 ≤ α ^ 2 * n := by
    have : ((1 : ℚ) : ℝ) ≤ ((α ^ 2 * n : ℚ) : ℝ) := by push_cast; exact hαn
    exact_mod_cast this
  have hRc : Nat.clog 2 ⌈R⌉₊ ≤ n := by
    have h1 := clog_ceil_le (x := R) (by linarith [P.hR])
    have : (Nat.clog 2 ⌈R⌉₊ : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hβc : Nat.clog 2 ⌈1 / β⌉₊ ≤ n := by
    have hβ1' : (1 : ℚ) ≤ 1 / β := by rw [le_div_iff₀ P.hβ0]; linarith [P.hβ1]
    have h1 := clog_ceil_le hβ1'
    have e : (((1 / β : ℚ)) : ℝ) = 1 / (β : ℝ) := by push_cast; ring
    rw [e] at h1
    have : (Nat.clog 2 ⌈1 / β⌉₊ : ℝ) ≤ n := by linarith
    exact_mod_cast this
  exact ⟨P.hk, P.hkd, P.hd, P.hε0, P.hε1, P.hβ0, P.hβ1, P.hα0, P.reals.2.2.2.2.2.2, P.hR, h64',
    hεn', hRc, hαn', hβc⟩

/-- The facts on `η̂` and `δ̄₀` (no `n`): `0 < η ≤ η̂ ≤ 1/64`, `0 < η̂` (rational),
`C_rob ψ(7η̂) ≤ δ̄₀`, `0 < δ̄₀`, `72 δ̄₀ ≤ α`. -/
theorem eta_del_facts (P : FrozenHyp (((tuneOf Cres CA Cp).c : ℚ) : ℝ) d k R ε α β) :
    0 < etaOf (((tuneOf Cres CA Cp).c : ℚ) : ℝ) α ∧
      etaOf (((tuneOf Cres CA Cp).c : ℚ) : ℝ) α ≤ ((etaHat (tuneOf Cres CA Cp) α : ℚ) : ℝ) ∧
      ((etaHat (tuneOf Cres CA Cp) α : ℚ) : ℝ) ≤ 1 / 64 ∧ 0 < etaHat (tuneOf Cres CA Cp) α ∧
      (((tuneOf Cres CA Cp).Crob : ℚ) : ℝ) * psi (7 * ((etaHat (tuneOf Cres CA Cp) α : ℚ) : ℝ)) ≤
        ((del0Hat (tuneOf Cres CA Cp) α : ℚ) : ℝ) ∧
      0 < ((del0Hat (tuneOf Cres CA Cp) α : ℚ) : ℝ) ∧
      72 * ((del0Hat (tuneOf Cres CA Cp) α : ℚ) : ℝ) ≤ α := by
  have hαcq := P.reals.2.2.2.2.2.2
  obtain ⟨hη0, hηh, -, hηh64, hηq⟩ := UtilRad.etaHat_facts
    (tuneOf_c_pos (Cres := Cres) (CA := CA) (Cp := Cp)) tuneOf_c_le P.hα0 hαcq
  have hηh0 : (0 : ℝ) < ((etaHat (tuneOf Cres CA Cp) α : ℚ) : ℝ) := hη0.trans_le hηh
  have h7 : 7 * etaHat (tuneOf Cres CA Cp) α ≤ 1 / 4 := by
    have : ((7 * etaHat (tuneOf Cres CA Cp) α : ℚ) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  have hCrob := tuneOf_Crob_pos (Cres := Cres) (CA := CA) (Cp := Cp)
  have hCrobR : (0 : ℝ) < (((tuneOf Cres CA Cp).Crob : ℚ) : ℝ) := by exact_mod_cast hCrob
  have hδlo : (((tuneOf Cres CA Cp).Crob : ℚ) : ℝ) *
      psi (7 * ((etaHat (tuneOf Cres CA Cp) α : ℚ) : ℝ)) ≤
        ((del0Hat (tuneOf Cres CA Cp) α : ℚ) : ℝ) := by
    have hb := (delta0Q_bounds hCrob.le hηq h7).1
    have hdd : ((del0Hat (tuneOf Cres CA Cp) α : ℚ) : ℝ) =
        ((delta0Q (tuneOf Cres CA Cp).Crob (etaHat (tuneOf Cres CA Cp) α) : ℚ) : ℝ) := rfl
    rw [← hdd, delta0] at hb
    exact hb
  have hδ0 := lt_of_lt_of_le (mul_pos hCrobR (psi_pos (by positivity) (by linarith))) hδlo
  exact ⟨hη0, hηh, hηh64, hηq, hδlo, hδ0, tuneOf_del0_le P.hα0 hαcq⟩

/-- **`tau_c` of `RadConds`.** -/
theorem tau_c_of_cut (hCG : 0 < CG) (P : FrozenHyp (((tuneOf Cres CA Cp).c : ℚ) : ℝ) d k R ε α β)
    (hn : Cut CG Cres CA Cp * sampleBound d k ε β α R ≤ n) :
    (Real.log ((⌈R⌉₊ : ℝ) + 1) + Real.log (20 / (β : ℝ))) / ((ε : ℝ) / 18) ≤ n / 128 := by
  obtain ⟨-, hε0R, -, hβ0R, hβ1R, hR2R, -⟩ := P.reals
  have ha : (0 : ℝ) < (ε : ℝ) / 18 := by positivity
  have haε : (ε : ℝ) ≤ 18 * ((ε : ℝ) / 18) := by linarith
  have hJc : ((⌈R⌉₊ : ℕ) : ℝ) ≤ (R : ℝ) ^ 2 := by
    have h1 : (⌈R⌉₊ : ℚ) < R + 1 := Nat.ceil_lt_add_one (by linarith [P.hR])
    have h1' : ((⌈R⌉₊ : ℕ) : ℝ) < (R : ℝ) + 1 := by exact_mod_cast h1
    nlinarith
  have h := radius_coarse_size P.sizeHyp (tuneOf_sizeK hCG.le) ha haε hJc (cut_half hn)
  have hA : 0 ≤ Real.log ((⌈R⌉₊ : ℝ) + 1) :=
    Real.log_nonneg (by have := (Nat.cast_nonneg ⌈R⌉₊ : (0 : ℝ) ≤ ⌈R⌉₊); linarith)
  have hl := log_twenty_le hA hβ0R (by linarith)
  calc (Real.log ((⌈R⌉₊ : ℝ) + 1) + Real.log (20 / (β : ℝ))) / ((ε : ℝ) / 18)
      ≤ 2 * ((Real.log ((⌈R⌉₊ : ℝ) + 1) + Real.log (1 / ((β : ℝ) / 2))) / ((ε : ℝ) / 18)) := by
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right hl ha.le
    _ ≤ 2 * ((n : ℝ) / 2 / 128) := by linarith
    _ = n / 128 := by ring

/-- **`tau_f` of `RadConds`.** `J_f = ⌈2(1 + C₀)/δ̄₀⌉ + 1 ≤ (1 + (1 + 2C₀))/δ̄₀ + 2`. -/
theorem tau_f_of_cut (hCG : 0 < CG) (P : FrozenHyp (((tuneOf Cres CA Cp).c : ℚ) : ℝ) d k R ε α β)
    (hn : Cut CG Cres CA Cp * sampleBound d k ε β α R ≤ n) :
    (Real.log (((⌈2 * (1 + (tuneOf Cres CA Cp).C0) / del0Hat (tuneOf Cres CA Cp) α⌉₊ + 1 : ℕ) :
        ℝ) + 1) + Real.log (20 / (β : ℝ))) / ((ε : ℝ) / 18) ≤
      ((etaHat (tuneOf Cres CA Cp) α : ℚ) : ℝ) * n / 2 := by
  set T := tuneOf Cres CA Cp with hT
  obtain ⟨-, hε0R, -, hβ0R, hβ1R, -, -⟩ := P.reals
  obtain ⟨hη0, hηh, hηh64, -, hδlo, hδ0, -⟩ := eta_del_facts P
  have ha : (0 : ℝ) < (ε : ℝ) / 18 := by positivity
  have haε : (ε : ℝ) ≤ 18 * ((ε : ℝ) / 18) := by linarith
  have hCrobR : (0 : ℝ) < (T.Crob : ℝ) := by
    exact_mod_cast tuneOf_Crob_pos (Cres := Cres) (CA := CA) (Cp := Cp)
  have hC0 := tuneOf_C0_nonneg (Cres := Cres) (CA := CA) (Cp := Cp)
  have hC0R : (0 : ℝ) ≤ (T.C0 : ℝ) := by exact_mod_cast hC0
  set δ : ℝ := ((del0Hat T α : ℚ) : ℝ) with hδdef
  set Jf : ℕ := ⌈2 * (1 + T.C0) / del0Hat T α⌉₊ + 1 with hJfdef
  have hJf' : (Jf : ℝ) ≤ (1 + (1 + 2 * ((T.C0 : ℚ) : ℝ))) / δ + 2 := by
    have hq0 : 0 ≤ 2 * (1 + T.C0) / del0Hat T α := by
      have : 0 < del0Hat T α := Rat.cast_pos.mp hδ0
      positivity
    have h1 : (⌈2 * (1 + T.C0) / del0Hat T α⌉₊ : ℚ) < 2 * (1 + T.C0) / del0Hat T α + 1 :=
      Nat.ceil_lt_add_one hq0
    have h1' : ((⌈2 * (1 + T.C0) / del0Hat T α⌉₊ : ℕ) : ℝ) <
        ((2 * (1 + T.C0) / del0Hat T α : ℚ) : ℝ) + 1 := by exact_mod_cast h1
    have e : ((2 * (1 + T.C0) / del0Hat T α : ℚ) : ℝ) =
        (1 + (1 + 2 * ((T.C0 : ℚ) : ℝ))) / δ := by
      push_cast; ring
    rw [e] at h1'
    have e2 : (Jf : ℝ) = ((⌈2 * (1 + T.C0) / del0Hat T α⌉₊ : ℕ) : ℝ) + 1 := by
      rw [hJfdef]; push_cast; ring
    linarith
  have hJf := fineCount_le_sz (Crob := (T.Crob : ℝ)) (C0 := 1 + 2 * ((T.C0 : ℚ) : ℝ))
    (δ0 := δ) hCrobR (by linarith) hη0 hηh (by linarith) hδlo hJf'
  have h := radius_fine_size P.sizeHyp (tuneOf_sizeK hCG.le) ha haε hηh hJf (cut_half hn)
  have hA : 0 ≤ Real.log ((Jf : ℝ) + 1) :=
    Real.log_nonneg (by have := (Nat.cast_nonneg Jf : (0 : ℝ) ≤ Jf); linarith)
  have hl := log_twenty_le hA hβ0R (by linarith)
  calc (Real.log ((Jf : ℝ) + 1) + Real.log (20 / (β : ℝ))) / ((ε : ℝ) / 18)
      ≤ 2 * ((Real.log ((Jf : ℝ) + 1) + Real.log (1 / ((β : ℝ) / 2))) / ((ε : ℝ) / 18)) := by
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right hl ha.le
    _ ≤ 2 * (((etaHat T α : ℚ) : ℝ) * ((n : ℝ) / 2) / 2) := by linarith
    _ = ((etaHat T α : ℚ) : ℝ) * n / 2 := by ring

/-- `2 ≤ η̂ n`, from `tau_f`. -/
theorem eta_n_of_tau {A ε β ηh n : ℝ} (hA : 0 ≤ A) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hβ0 : 0 < β)
    (hβ1 : β < 1 / 10) (h : (A + Real.log (20 / β)) / (ε / 18) ≤ ηh * n / 2) : 2 ≤ ηh * n := by
  have ha : 0 < ε / 18 := by positivity
  have h10 : 2 ≤ Real.log 10 := two_le_log_ten_sz
  have hl20 : 2 ≤ Real.log (20 / β) :=
    h10.trans (Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hβ0]; linarith))
  have hX : A + Real.log (20 / β) ≤ (A + Real.log (20 / β)) / (ε / 18) := by
    rw [le_div_iff₀ ha]
    have : ε / 18 ≤ 1 := by linarith
    nlinarith
  linarith

/-- `ε ≤ 16 (C_p + 1) ε''` and `ε'' > 0`. -/
theorem epsS_facts (T : Tune) {ε : ℚ} (hε0 : 0 < ε) :
    (0 : ℝ) < ((epsS T ε : ℚ) : ℝ) ∧ (ε : ℝ) ≤ 16 * ((T.Cp : ℝ) + 1) * ((epsS T ε : ℚ) : ℝ) := by
  have he : ((epsS T ε : ℚ) : ℝ) = (ε : ℝ) / (8 * ((T.Cp : ℝ) + 1)) := by
    unfold epsS; push_cast; ring
  have hε0R : (0 : ℝ) < ε := by exact_mod_cast hε0
  have hp : (0 : ℝ) < (T.Cp : ℝ) + 1 := by positivity
  rw [he]
  refine ⟨by positivity, ?_⟩
  rw [show 16 * ((T.Cp : ℝ) + 1) * ((ε : ℝ) / (8 * ((T.Cp : ℝ) + 1))) = 2 * ε by
    field_simp; ring]
  linarith

/-- **`EM1` of `SampConds`.** -/
theorem em1_of_cut (hCG : 0 < CG) (P : FrozenHyp (((tuneOf Cres CA Cp).c : ℚ) : ℝ) d k R ε α β)
    (hn : Cut CG Cres CA Cp * sampleBound d k ε β α R ≤ n) (η' : ℝ)
    (h3 : 3 * ((etaHat (tuneOf Cres CA Cp) α : ℚ) : ℝ) ≤ η') :
    8 * ((mQ (tuneOf Cres CA Cp).CA d k β : ℝ) *
        Real.log (9 * η' / ((etaHat (tuneOf Cres CA Cp) α : ℚ) : ℝ)) + Real.log 4 +
      Real.log (1 / ((β : ℝ) / 16 * (3 * ((etaHat (tuneOf Cres CA Cp) α : ℚ) : ℝ))))) /
      (((epsS (tuneOf Cres CA Cp) ε : ℚ) : ℝ) * η') ≤ n := by
  obtain ⟨-, -, -, hβ0R, hβ1R, -, -⟩ := P.reals
  obtain ⟨hη0, hηh, hηh64, -, -, -, -⟩ := eta_del_facts P
  obtain ⟨hεs, hεε⟩ := epsS_facts (tuneOf Cres CA Cp) P.hε0
  have hηh0 : (0 : ℝ) < ((etaHat (tuneOf Cres CA Cp) α : ℚ) : ℝ) := hη0.trans_le hηh
  have hmKm : (mQ (tuneOf Cres CA Cp).CA d k β : ℝ) ≤
      (48 * (((tuneOf Cres CA Cp).CA : ℚ) : ℝ) + 8) *
        ((k : ℝ) * Real.log d + Real.log (1 / (β : ℝ))) :=
    mQ_le_sz (tuneOf_CA_nonneg (Cres := Cres) (CA := CA) (Cp := Cp)) le_rfl P.hd P.hβ0
      (by linarith [P.hβ1])
  have h := sampler_low_size P.sizeHyp (tuneOf_sizeK hCG.le) hεs hεε hηh (by linarith) hmKm
    (cut_half hn) η' h3
  have hM : 0 ≤ (mQ (tuneOf Cres CA Cp).CA d k β : ℝ) *
      Real.log (9 * η' / ((etaHat (tuneOf Cres CA Cp) α : ℚ) : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by rw [le_div_iff₀ hηh0]; linarith))
  have hβx : (β : ℝ) * (3 * ((etaHat (tuneOf Cres CA Cp) α : ℚ) : ℝ)) ≤ 1 / 16 := by nlinarith
  exact em_double hM (mul_pos hεs (by linarith)) hβ0R (by positivity) hβx h

/-- **`EM2` of `SampConds`.** -/
theorem em2_of_cut (hCG : 0 < CG) (P : FrozenHyp (((tuneOf Cres CA Cp).c : ℚ) : ℝ) d k R ε α β)
    (hn : Cut CG Cres CA Cp * sampleBound d k ε β α R ≤ n) (η' : ℝ) (h1 : 1 / 64 < η') :
    8 * ((mQ (tuneOf Cres CA Cp).CA d k β : ℝ) *
        Real.log (3 * (R : ℝ) / ((del0Hat (tuneOf Cres CA Cp) α : ℚ) : ℝ)) + Real.log 4 +
      Real.log (1 / ((β : ℝ) / 16 * (3 * ((etaHat (tuneOf Cres CA Cp) α : ℚ) : ℝ))))) /
      (((epsS (tuneOf Cres CA Cp) ε : ℚ) : ℝ) * η') ≤ n := by
  obtain ⟨hα0R, -, -, hβ0R, hβ1R, hR2R, -⟩ := P.reals
  obtain ⟨hη0, hηh, hηh64, -, hδlo, hδ0, hδ72⟩ := eta_del_facts P
  obtain ⟨hεs, hεε⟩ := epsS_facts (tuneOf Cres CA Cp) P.hε0
  have hηh0 : (0 : ℝ) < ((etaHat (tuneOf Cres CA Cp) α : ℚ) : ℝ) := hη0.trans_le hηh
  have hCrobR : (0 : ℝ) < (((tuneOf Cres CA Cp).Crob : ℚ) : ℝ) := by
    exact_mod_cast tuneOf_Crob_pos (Cres := Cres) (CA := CA) (Cp := Cp)
  have hmKm : (mQ (tuneOf Cres CA Cp).CA d k β : ℝ) ≤
      (48 * (((tuneOf Cres CA Cp).CA : ℚ) : ℝ) + 8) *
        ((k : ℝ) * Real.log d + Real.log (1 / (β : ℝ))) :=
    mQ_le_sz (tuneOf_CA_nonneg (Cres := Cres) (CA := CA) (Cp := Cp)) le_rfl P.hd P.hβ0
      (by linarith [P.hβ1])
  have hρ := sampler_ratio_le_sz hCrobR hη0 hηh (by linarith) hδlo (by linarith : (0 : ℝ) ≤ R)
  have h := sampler_high_size P.sizeHyp (tuneOf_sizeK hCG.le) hεs hεε hηh (by linarith) hmKm hδ0
    hρ (η₁ := 1 / 64) le_rfl (cut_half hn) η' h1
  have hαc1 : (α : ℝ) ≤ 1 / 12 := P.hαc.trans tuneOf_c_le_real
  have hM : 0 ≤ (mQ (tuneOf Cres CA Cp).CA d k β : ℝ) *
      Real.log (3 * (R : ℝ) / ((del0Hat (tuneOf Cres CA Cp) α : ℚ) : ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith))
  have hβx : (β : ℝ) * (3 * ((etaHat (tuneOf Cres CA Cp) α : ℚ) : ℝ)) ≤ 1 / 16 := by nlinarith
  exact em_double hM (mul_pos hεs (by linarith)) hβ0R (by positivity) hβx h

/-- **`SampConds`** at the resilience constant `2 C_res + 1`. -/
theorem sampConds_of_cut (hCG : 0 < CG) (hCres : 0 ≤ Cres)
    (P : FrozenHyp (((tuneOf Cres CA Cp).c : ℚ) : ℝ) d k R ε α β)
    (hn : Cut CG Cres CA Cp * sampleBound d k ε β α R ≤ n) :
    SampConds (tuneOf Cres CA Cp) k d R ε α β n (2 * Cres + 1) := by
  obtain ⟨-, hε0R, hε1R, hβ0R, hβ1R, -, -⟩ := P.reals
  obtain ⟨-, -, hηh64, -, -, -, hδ72⟩ := eta_del_facts P
  have htf := tau_f_of_cut hCG P hn
  have hA : 0 ≤ Real.log (((⌈2 * (1 + (tuneOf Cres CA Cp).C0) /
      del0Hat (tuneOf Cres CA Cp) α⌉₊ + 1 : ℕ) : ℝ) + 1) :=
    Real.log_nonneg (by
      have := (Nat.cast_nonneg (⌈2 * (1 + (tuneOf Cres CA Cp).C0) /
        del0Hat (tuneOf Cres CA Cp) α⌉₊ + 1) : (0 : ℝ) ≤ _)
      linarith)
  exact
    { c_le := by linarith [tuneOf_c_le_real (Cres := Cres) (CA := CA) (Cp := Cp)]
      eta_le := hηh64
      eta_n := eta_n_of_tau hA hε0R hε1R hβ0R hβ1R htf
      Cres_nonneg := by linarith
      Crob := tuneOf_Crob_ge (CA := CA) (Cp := Cp) hCres
      del0_le := hδ72
      Knu := le_rfl
      Enu := le_rfl
      EM1 := fun η' h3 _ => em1_of_cut hCG P hn η' h3
      EM2 := fun η' h1 _ => em2_of_cut hCG P hn η' h1 }

/-- **`RadConds`.** -/
theorem radConds_of_cut (hCG : 0 < CG) (hCres : 0 ≤ Cres)
    (P : FrozenHyp (((tuneOf Cres CA Cp).c : ℚ) : ℝ) d k R ε α β)
    (hn : Cut CG Cres CA Cp * sampleBound d k ε β α R ≤ n) :
    UtilRad.RadConds (tuneOf Cres CA Cp) Cres k d R ε α β n :=
  { c_pos := tuneOf_c_pos
    c_le := tuneOf_c_le
    Crob_pos := tuneOf_Crob_pos
    C0_nonneg := tuneOf_C0_nonneg
    tau_c := tau_c_of_cut hCG P hn
    tau_f := tau_f_of_cut hCG P hn
    C0_big := c0_big (validIn_of_cut hCG P hn) (sampConds_of_cut hCG hCres P hn)
      (tuneOf_C0_ge (CA := CA) (Cp := Cp) hCres) }

end Size

/-! ### The last step: the union bound of `alg` -/

/-- **One corrupted data set.** For constants `T` with `0 < c ≤ 1/12` and `Cp ≤ C_p`, valid
parameters with `SampConds`, `RadConds` and the sketch size `hm`, `X⋆` in the data event at
`R̄_m` and an `η₀`-corruption `X` (`η₀ ≤ η`): the output of `alg` on `π(X)` is bad with probability
at most `β/2` (`alg_outBad_le_half` with `util_radius` and `utilSampler_hsamp`). -/
theorem final_step {T : Tune} {Cp Cres CA : ℝ} {solve : Input → Output}
    (hsolve : SolverCorrect solve)
    (S : (SP Cst × List (List ℚ)) × List Bool → List ℚ) (coinsS : SP Cst × List (List ℚ) → ℕ)
    (γ₅ : SP Cst → ℚ) (hγ : SampGrid γ₅) (hlaw : SampLaw S coinsS γ₅ Cp)
    (coinsN : ℕ → ℕ) (hN : (parts T solve S coinsS).CoinsEnough coinsN)
    (hRIP : UtilRad.SparseRIPWith CA) (hCres : 0 ≤ Cres) (hCp : Cp ≤ T.Cp) (hc0 : 0 < T.c)
    (hc : T.c ≤ 1 / 12) {n d k : ℕ} {R ε α β : ℚ} (hv : ValidIn T (k, d, R, ε, α, β) n)
    (hSC : SampConds T k d R ε α β n (2 * Cres + 1))
    (hRC : UtilRad.RadConds T Cres k d R ε α β n)
    (hm : mQ T.CA d k β ≠ d →
      CA * ((min (2 * k) d : ℕ) * Real.log d + Real.log (1 / ((β : ℝ) / 8))) ≤ mQ T.CA d k β)
    {μs : Vec d} (hsp : IsSparse k μs) (hμR : ‖μs‖ ≤ R) {Rb : ℚ} {Xs : Fin n → Vec d}
    (hXs : Xs ∈ dataEvent n k T.c α Cres μs (UtilRad.RbMin R n d β Rb))
    {η₀ : ℝ} (hη₀ : η₀ ≤ etaOf T.c α) {X : Fin n → Vec d} (hX : IsCorruption η₀ Xs X) :
    (lawOf (alg (parts T solve S coinsS)) coinsN
        ((k, d, R, ε, α, β), meshOf k (etaQ T.c α),
        records fun i => roundRec (meshOf k (etaQ T.c α)) Rb (X i))).toOuterMeasure
      {y | (α : ℝ) ^ 2 < ∑ j, (outVec d y j - μs j) ^ 2} ≤ ENNReal.ofReal (β / 2) := by
  have hβ0R : (0 : ℝ) < β := by exact_mod_cast hv.2.2.2.2.2.1
  set c := cstOf T (k, d, R, ε, α, β) (meshOf k (etaQ T.c α)) n with hcdef
  set Z : Data n d := fun i => roundRec (meshOf k (etaQ T.c α)) Rb (X i) with hZ
  set Y := (records Z).map ((parts T solve S coinsS).norm c) with hYdef
  obtain ⟨G, B, hsk, hrad, hGrip, hB⟩ := UtilRad.util_radius T hsolve S coinsS hRIP hCres hv hRC
    hm hsp hμR hXs hη₀ hX c rfl Y rfl
  have hsamp := utilSampler_hsamp T hsolve S coinsS γ₅ hCp hγ hlaw hv hc0 hc hSC hsp hμR hXs hη₀
    hX c rfl Y rfl G B hGrip hB
  have hlen : (records Z).length = n := by simp [records]
  have hvalid : (parts T solve S coinsS).valid (k, d, R, ε, α, β) (records Z).length = true := by
    show decide (ValidIn T (k, d, R, ε, α, β) (records Z).length) = true
    rw [hlen]
    exact decide_eq_true hv
  exact alg_outBad_le_half (parts T solve S coinsS) coinsN hN
    ((k, d, R, ε, α, β), meshOf k (etaQ T.c α), records Z) c
    (UtilRad.parts_cst_records T solve S coinsS _ _ Z) hvalid
    (shapeOK_records (k, d, R, ε, α, β) rfl (meshOf k (etaQ T.c α)) Z) μs α hβ0R.le G B le_rfl le_rfl hsk hrad hsamp

/-! ### The utility clause -/

/-- **The utility clause of `SparseMean.Bit.Theorem10_1` for the concrete algorithm**, with the
constants `T = tuneOf C_res C_A Cp`, `c = T.c`, `etaQ = etaQ T.c` and `C = Cut C_G C_res C_A Cp`,
for the cited constants `C_G, C_res` (`GaussianCoreWith`), `C_A` (`SparseRIPWith`) and `Cp` (the
privacy constant in the sampler's law clauses `SampLaw`, with grid clause `SampGrid`), a correct
solver, and every coin count `coinsN` with `CoinsEnough`. The quantifiers and the conclusion are
those of the frozen statement, after its privacy clause. -/
theorem utility_concrete {CG Cres CA Cp : ℝ} (hG : GaussianCoreWith CG Cres) (hCG : 0 < CG)
    (hCres : 0 < Cres) (hRIP : UtilRad.SparseRIPWith CA) (hCA : 0 ≤ CA)
    {solve : Input → Output} (hsolve : SolverCorrect solve)
    (S : (SP Cst × List (List ℚ)) × List Bool → List ℚ) (coinsS : SP Cst × List (List ℚ) → ℕ)
    (γ₅ : SP Cst → ℚ) (hγ : SampGrid γ₅) (hlaw : SampLaw S coinsS γ₅ Cp)
    (coinsN : ℕ → ℕ) (hN : (parts (tuneOf Cres CA Cp) solve S coinsS).CoinsEnough coinsN) :
    ∀ (n d k : ℕ) (R ε α β : ℚ), 1 ≤ k → k ≤ d → 2 ≤ d → 0 < ε → ε ≤ 1 → 0 < β →
      β < 1 / 10 → 0 < α → (α : ℝ) ≤ (((tuneOf Cres CA Cp).c : ℚ) : ℝ) → 2 ≤ R →
      (Cut CG Cres CA Cp * sampleBound d k ε β α R ≤ n →
        ∀ μs : Vec d, IsSparse k μs → ‖μs‖ ≤ R → ∀ Rb : ℚ, RbarOK R n d β Rb →
          ∃ Gdata : Set (Fin n → Vec d),
            sampleLaw μs n Gdataᶜ ≤ ENNReal.ofReal (β / 2) ∧
            ∀ Xs ∈ Gdata, ∀ η₀ : ℝ, η₀ ≤ etaOf (((tuneOf Cres CA Cp).c : ℚ) : ℝ) α →
              ∀ X : Fin n → Vec d, IsCorruption η₀ Xs X →
              (lawOf (alg (parts (tuneOf Cres CA Cp) solve S coinsS)) coinsN
                  ((k, d, R, ε, α, β), meshOf k (etaQ (tuneOf Cres CA Cp).c α),
                  records fun i => roundRec (meshOf k (etaQ (tuneOf Cres CA Cp).c α)) Rb
                    (X i))).toOuterMeasure
                {y | (α : ℝ) ^ 2 < ∑ j, (outVec d y j - μs j) ^ 2}
                ≤ ENNReal.ofReal (β / 2)) := by
  intro n d k R ε α β hk hkd hd hε0 hε1 hβ0 hβ1 hα0 hαc hR hn μs hsp hμR Rb hRb
  have P : FrozenHyp (((tuneOf Cres CA Cp).c : ℚ) : ℝ) d k R ε α β :=
    ⟨hk, hkd, hd, hε0, hε1, hβ0, hβ1, hα0, hαc, hR⟩
  have hv := validIn_of_cut hCG P hn
  have hSC := sampConds_of_cut hCG hCres.le P hn
  have hRC := radConds_of_cut hCG hCres.le P hn
  have hm : mQ (tuneOf Cres CA Cp).CA d k β ≠ d →
      CA * ((min (2 * k) d : ℕ) * Real.log d + Real.log (1 / ((β : ℝ) / 8))) ≤
        mQ (tuneOf Cres CA Cp).CA d k β :=
    fun hne => sketch_rip_size hCA (tuneOf_CA_ge (Cres := Cres) (Cp := Cp)) hβ0
      (by linarith) (lt_of_le_of_ne (mQ_le_d _ _ _ _) hne)
  have hdata := dataEvent_size P.sizeHyp (tuneOf_sizeK hCG.le) (cut_one hn)
  refine ⟨dataEvent n k (tuneOf Cres CA Cp).c α Cres μs (UtilRad.RbMin R n d β Rb), ?_, ?_⟩
  · exact UtilRad.dataEvent_RbMin_compl_le hG hCG μs hk hkd hd tuneOf_c_pos
      (by linarith [tuneOf_c_le_real (Cres := Cres) (CA := CA) (Cp := Cp)]) hα0 hαc hβ0 hβ1 hμR
      hRb (by have := hv.2.2.2.2.2.2.2.2.2.2.1; omega) hdata
  · intro Xs hXs η₀ hη₀ X hX
    exact final_step hsolve S coinsS γ₅ hγ hlaw coinsN hN hRIP hCres.le
      (tuneOf_Cp_ge (Cres := Cres) (CA := CA)) tuneOf_c_pos tuneOf_c_le hv hSC hRC hm hsp hμR hXs
      hη₀ hX

end SparseMean.Assembly
