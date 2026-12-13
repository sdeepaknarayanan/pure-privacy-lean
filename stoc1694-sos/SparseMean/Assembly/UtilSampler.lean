import SparseMean.Assembly.Concrete
import SparseMean.Assembly.AlgUtility
import SparseMean.Assembly.SamplerUtility
import SparseMean.Assembly.DeficitInstance
import SparseMean.Assembly.DataEvents
import SparseMean.Assembly.RadiusDeficit
import SparseMean.Assembly.UtilRadius

/-!
# Utility of the sampler and decoding stages of `alg (parts T solve S coinsS)`

`ASSEMBLY_PLAN.md`, "The utility chain (A5)", steps 5, 7 and 8, and "Error terms". This file
discharges the hypothesis `hsamp` of `alg_outBad_le_half` for the concrete algorithm of
`Concrete.lean`: for every sketch whose matrix is RIP of order `2k` with constant `1/10`, and
every radius `L̂` with the conclusion of radius selection (`f(L̂) ≤ (5/2) η̂ n` and
`L̂ ≤ ‖μ⋆‖₁ + 4 √k δ̄₀`), the decoded output misses `‖· - μ⋆‖ ≤ α` with sampler mass at most
`β/8`.

## The pieces

1. **The guard passes** (`valid_guard`): on valid parameters with `SampConds`, the parameter test
   `TM.valid Cst.dp` of the deficit score holds at `(c, rows, L̂)` for every sketch (any rows with
   entries in `[-1, 1]`, as `rowsOf` gives) and every `L̂`. So the sampler stage is `S` itself.
2. **The error terms** (`sErr_le`, `xi_le`, `dec_fit_le`, `dec_l1_le`, `nu0_mul_pow_le`). The slack constants are `K_ν = KnuS = 10^10` and
   `E_ν = EnuS = 12`. With `N = n + d + ⌈R̄⌉ + ⌈1/δ̄₀⌉ + 1`, they give `ν₀ N^{12} ≤ 10^{-10}`, and
   with `δ̄₀ ≥ 1/N` and the polynomial bounds `ZdkPoly ≤ 4137 N^7` (`zdkPoly_le`),
   `Kmain ≤ 4224 N^5` (`kmain_le`), `topkSlack ≤ ψ̄² + 11 d` (`topkSlack_le`),
   `‖bpFit‖ ≤ E² + m (d + 3R)²` (`coeffNorm_bpFit_le`) and `bpSlack ≤ 4d`:
   * `sErr(a) ≤ δ̄₀/100` for every `a ≤ ν₀`;
   * `ν₀ n ≤ δ̄₀/100` and `2 ξ ≤ δ̄₀/100`, `ξ = ν₀ (√(d + L̂²) + 4d)`;
   * the decoder's tiny-error conditions with `a = γ_s = ν₀`, `ξ_d = δ̄₀`.
3. **The volume condition `hrad`** with `G(η') = 9η'/η̂` and the split point `η₁ = 1/64`
   (`RadHyp.hrad`): it holds as soon as `C_rob ≥ 2 + √(20 + 10 C_res)`. Here we need the stronger
   `C_rob ≥ 8 (2 + √(20 + 10 C_res))` for the accuracy radius `R_{t₁} ≤ 10 δ̄₀` (`RadHyp.hacc`), whose
   `ψ` term `6 (2 + √(20 + 10 C_res)) ψ(7η̂ + 2/n)` must fit below `δ̄₀`.
4. **The sampler tail and decoding** (`inst_facts`, `inst_env`, `inst_tail`, `decVec_close`,
   `sampler_util_core`), and **`hsamp`** (`utilSampler_hsamp`), whose radius hypotheses are the
   conclusions 3 and 4 of `UtilRad.util_radius`.

## The conditions `SampConds`

Plain inequalities on `n` and the constants: `c ≤ 1/4`, `η̂ ≤ 1/64`, `2 ≤ η̂ n`, `C_res ≥ 0`,
`8 (2 + √(20 + 10 C_res)) ≤ C_rob`, `72 δ̄₀ ≤ α`, `K_ν ≥ 10^10`, `E_ν ≥ 12`, and the two
volume conditions `hEM1`, `hEM2` of `sampler_tail_M1` at `η = η̂`, `η₁ = 1/64`, privacy parameter
`ε'' = epsS T ε` and tail probability `β/16`. The factor `e^{Cp ε''} ≤ e^{1/8} ≤ 2` of the
sampler's envelope turns `β/16` into `β/8`.

## The data hypotheses

`SampData` states them on the records `X = vecOf (dataQ n d Y)` that the score reads: good
records `Xs` with `Resilient k η̂ C_res μ⋆ Xs`, `IsCorruption η̂ Xs X`, `|Xs_{ia}| ≤ R̄ + 1`
(`R̄ = RbarQ R n d β`), and `|X_{ia}| ≤ R̄`. `sampData_of_event` derives them, with the constant
`2 C_res + 1`, from `X⋆` in the data event at `RbMin` and an `η₀`-corruption
(`UtilRad.algData_facts`). The level `η_c = etaC s̄` enters only through
`η_c log(1/η_c) ≤ 2 η̂ log(1/η̂)` and `|1 + η_c log(1/η_c)| ≤ 2` (from `etaC_spec`); its sign is
never used.
-/

open MvPolynomial SoS SoS.Solver Metric
open scoped BigOperators ENNReal

noncomputable section

namespace SparseMean.Assembly

open SparseMean SparseMean.Bit SparseMean.TM SparseMean.Deficit

/-! ### The explicit slack constants -/

/-- The factor `K_ν = 10^10` of `ν₀`. -/
def KnuS : ℕ := 10 ^ 10

/-- The exponent `E_ν = 12` of `ν₀`. -/
def EnuS : ℕ := 12

/-- The base `N = n + d + ⌈R̄⌉ + ⌈1/δ̄₀⌉ + 1` of `ν₀`, as a real. -/
def nuBase (n d : ℕ) (Rb del0 : ℚ) : ℝ :=
  (n : ℝ) + d + (⌈Rb⌉₊ : ℝ) + (⌈1 / del0⌉₊ : ℝ) + 1

theorem nu0Q_cast (T : Tune) (n d : ℕ) (Rb del0 : ℚ) :
    ((nu0Q T n d Rb del0 : ℚ) : ℝ) = 1 / (((T.Knu : ℝ) + 1) * nuBase n d Rb del0 ^ T.Enu) := by
  unfold nu0Q nuBase
  push_cast
  ring

theorem one_le_nuBase (n d : ℕ) (Rb del0 : ℚ) : 1 ≤ nuBase n d Rb del0 := by
  unfold nuBase
  have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have := (Nat.cast_nonneg ⌈Rb⌉₊ : (0 : ℝ) ≤ ⌈Rb⌉₊)
  have := (Nat.cast_nonneg ⌈1 / del0⌉₊ : (0 : ℝ) ≤ ⌈1 / del0⌉₊)
  linarith

theorem nu0Q_pos (T : Tune) (n d : ℕ) (Rb del0 : ℚ) : 0 < nu0Q T n d Rb del0 := by
  unfold nu0Q
  positivity

/-- **`ν₀ N^{12} ≤ 10^{-10}`** for `K_ν ≥ 10^10` and `E_ν ≥ 12`. -/
theorem nu0_mul_pow_le {T : Tune} (hK : KnuS ≤ T.Knu) (hE : EnuS ≤ T.Enu) (n d : ℕ)
    (Rb del0 : ℚ) :
    ((nu0Q T n d Rb del0 : ℚ) : ℝ) * nuBase n d Rb del0 ^ 12 ≤ 1 / 10 ^ 10 := by
  set N := nuBase n d Rb del0 with hNdef
  have hN1 : 1 ≤ N := one_le_nuBase n d Rb del0
  have hpow : N ^ 12 ≤ N ^ T.Enu := pow_le_pow_right₀ hN1 hE
  have hK' : (10 : ℝ) ^ 10 ≤ T.Knu := by
    calc (10 : ℝ) ^ 10 = ((10 ^ 10 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ T.Knu := by exact_mod_cast hK
  have hNE : 0 < N ^ T.Enu := by positivity
  rw [nu0Q_cast, ← hNdef, one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : N ^ 12 * 10 ^ 10 ≤ N ^ T.Enu * T.Knu := mul_le_mul hpow hK' (by positivity) hNE.le
  nlinarith

/-- `ν N^q ≤ ν N^{12}` for `q ≤ 12`. -/
theorem nu_pow_mono {ν N : ℝ} (hN : 1 ≤ N) (hν0 : 0 ≤ ν) {q : ℕ} (hq : q ≤ 12) :
    ν * N ^ q ≤ ν * N ^ 12 :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN hq) hν0

/-- **A linear error term**: `ν N^p ≤ δ/10^{10}` for `p ≤ 11` and `N δ ≥ 1`. -/
theorem nu_le_lin {ν N δ : ℝ} (hN : 1 ≤ N) (hν0 : 0 ≤ ν) (hν : ν * N ^ 12 ≤ 1 / 10 ^ 10)
    (hδ0 : 0 ≤ δ) (hNδ : 1 ≤ N * δ) {p : ℕ} (hp : p ≤ 11) : ν * N ^ p ≤ δ / 10 ^ 10 := by
  have h1 := nu_pow_mono hN hν0 (show p + 1 ≤ 12 by omega)
  have h0 : 0 ≤ ν * N ^ p := by positivity
  calc ν * N ^ p ≤ ν * N ^ p * (N * δ) := le_mul_of_one_le_right h0 hNδ
    _ = ν * N ^ (p + 1) * δ := by ring
    _ ≤ ν * N ^ 12 * δ := mul_le_mul_of_nonneg_right h1 hδ0
    _ ≤ 1 / 10 ^ 10 * δ := mul_le_mul_of_nonneg_right hν hδ0
    _ = δ / 10 ^ 10 := by ring

/-- **A quadratic error term**: `ν N^p ≤ δ²/10^{10}` for `p ≤ 10` and `N δ ≥ 1`. -/
theorem nu_le_sq {ν N δ : ℝ} (hN : 1 ≤ N) (hν0 : 0 ≤ ν) (hν : ν * N ^ 12 ≤ 1 / 10 ^ 10)
    (hNδ : 1 ≤ N * δ) {p : ℕ} (hp : p ≤ 10) : ν * N ^ p ≤ δ ^ 2 / 10 ^ 10 := by
  have h1 := nu_pow_mono hN hν0 (show p + 2 ≤ 12 by omega)
  have h0 : 0 ≤ ν * N ^ p := by positivity
  have hNδ2 : 1 ≤ (N * δ) ^ 2 := one_le_pow₀ hNδ
  calc ν * N ^ p ≤ ν * N ^ p * (N * δ) ^ 2 := le_mul_of_one_le_right h0 hNδ2
    _ = ν * N ^ (p + 2) * δ ^ 2 := by ring
    _ ≤ ν * N ^ 12 * δ ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg δ)
    _ ≤ 1 / 10 ^ 10 * δ ^ 2 := mul_le_mul_of_nonneg_right hν (sq_nonneg δ)
    _ = δ ^ 2 / 10 ^ 10 := by ring

/-! ### Polynomial bounds on the error constants -/

/-- `ZdkPoly ≤ 4137 N^7` for `1 ≤ d ≤ N`, `k ≤ d` and `|1 + ηc log(1/ηc)| ≤ 2`. -/
theorem zdkPoly_le {d k : ℕ} {ηc N : ℝ} (hd : 1 ≤ d) (hkd : k ≤ d) (hdN : (d : ℝ) ≤ N)
    (hs : |1 + ηc * Real.log (1 / ηc)| ≤ 2) : ZdkPoly d k ηc ≤ 4137 * N ^ 7 := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk : (k : ℝ) ≤ d := by exact_mod_cast hkd
  have hN1 : 1 ≤ N := hd1.trans hdN
  have h3 : (2 * d + 1 : ℝ) ≤ 3 * N := by linarith
  have h30 : (0 : ℝ) ≤ 2 * d + 1 := by positivity
  have h4 : (2 * d + 1 : ℝ) ^ 4 ≤ (3 * N) ^ 4 := pow_le_pow_left₀ h30 h3 4
  have h6 : (2 * d + 1 : ℝ) ^ 6 ≤ (3 * N) ^ 6 := pow_le_pow_left₀ h30 h3 6
  have h5 : (5 * d + 1 : ℝ) ≤ 6 * N := by linarith
  have h7 : (d + 2 * k + 2 : ℝ) ≤ 5 * N := by linarith
  have hd2 : 4 * (d : ℝ) ^ 2 ≤ 4 * N ^ 2 := by
    have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ d) hdN 2
    linarith
  have hA : (5 * d + 1 : ℝ) * (2 * d + 1) ^ 4 ≤ 6 * N * (3 * N) ^ 4 :=
    mul_le_mul h5 h4 (by positivity) (by positivity)
  have hB : (d + 2 * k + 2 : ℝ) * (2 * d + 1) ^ 6 ≤ 5 * N * (3 * N) ^ 6 :=
    mul_le_mul h7 h6 (by positivity) (by positivity)
  have p2 : N ^ 2 ≤ N ^ 7 := pow_le_pow_right₀ hN1 (by norm_num)
  have p5 : N ^ 5 ≤ N ^ 7 := pow_le_pow_right₀ hN1 (by norm_num)
  have p0 : 1 ≤ N ^ 7 := one_le_pow₀ hN1
  have e1 : 6 * N * (3 * N) ^ 4 = 486 * N ^ 5 := by ring
  have e2 : 5 * N * (3 * N) ^ 6 = 3645 * N ^ 7 := by ring
  unfold ZdkPoly
  linarith

/-- `Kmain n d R∞ R ≤ 4224 N^5` for `n, d ≤ N`, `0 ≤ R∞ + R + 1 ≤ 4N`. -/
theorem kmain_le {n d : ℕ} {Rinf R N : ℝ} (hnN : (n : ℝ) ≤ N) (hdN : (d : ℝ) ≤ N) (hN1 : 1 ≤ N)
    (hS0 : 0 ≤ Rinf + R + 1) (hS : Rinf + R + 1 ≤ 4 * N) : Kmain n d Rinf R ≤ 4224 * N ^ 5 := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h1 : (d : ℝ) * (Rinf + R + 1) ≤ N * (4 * N) := mul_le_mul hdN hS hS0 (by linarith)
  have h2 : ((d : ℝ) * (Rinf + R + 1)) ^ 2 ≤ (N * (4 * N)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have h3 : (n : ℝ) + 1 ≤ 2 * N := by linarith
  have h4 : 132 * ((n : ℝ) + 1) * ((d : ℝ) * (Rinf + R + 1)) ^ 2 ≤
      132 * (2 * N) * (N * (4 * N)) ^ 2 := by
    have := mul_le_mul h3 h2 (by positivity) (by linarith)
    nlinarith
  unfold Kmain
  calc _ ≤ 132 * (2 * N) * (N * (4 * N)) ^ 2 := h4
    _ = 4224 * N ^ 5 := by ring

section Topk

variable {n d m : ℕ} {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem coeffNorm1_meanD_le (j : Fin d) :
    coeffNorm1 (meanD j : MvPolynomial (DVar n d ι) ℝ) ≤ 1 := by
  unfold meanD
  have h1 : coeffNorm1 (∑ i : Fin n, yD i j : MvPolynomial (DVar n d ι) ℝ) ≤ (n : ℝ) := by
    have := coeffNorm1_sum_le_card_mul (Finset.univ : Finset (Fin n))
      (fun i => (yD i j : MvPolynomial (DVar n d ι) ℝ)) (b := 1)
      (fun i _ => by rw [yD, coeffNorm1_X])
    simpa using this
  refine (coeffNorm1_mul_le_of_le (le_of_eq (coeffNorm1_C _)) h1).trans ?_
  rw [abs_of_nonneg (by positivity)]
  exact one_div_mul_cast_le n

omit [Fintype ι] in
/-- **The top-`k` slack**: `topkSlack ≤ ψ̄² + k + 10 d`. -/
theorem topkSlack_le (P : Params d m) :
    topkSlack (n := n) (ι := ι) P ≤ P.psiB ^ 2 + P.k + 10 * d := by
  have hT : coeffNorm (topK (n := n) (d := d) (ι := ι) P.psiB P.k) ≤ P.psiB ^ 2 + P.k + d := by
    refine (coeffNorm_le_coeffNorm1 _).trans ?_
    have hsumT : coeffNorm1 (∑ j : Fin d, (tV j : MvPolynomial (DVar n d ι) ℝ)) ≤ d := by
      have := coeffNorm1_sum_le_card_mul (Finset.univ : Finset (Fin d))
        (fun j => (tV j : MvPolynomial (DVar n d ι) ℝ)) (b := 1)
        (fun j _ => by rw [tV, cand, coeffNorm1_X])
      simpa using this
    unfold topK
    refine (coeffNorm1_sub_le_of_le (coeffNorm1_sub_le_of_le (le_of_eq (coeffNorm1_C _))
      (coeffNorm1_mul_le_of_le (le_of_eq (coeffNorm1_C _)) (le_of_eq (coeffNorm1_X _))))
      hsumT).trans ?_
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    linarith
  have hj : ∀ j : Fin d, coeffNorm (tV j : MvPolynomial (DVar n d ι) ℝ) +
      coeffNorm (tV j - yT j + lamV : MvPolynomial (DVar n d ι) ℝ) +
      coeffNorm (yT j - (muT j - meanD j) ^ 2 : MvPolynomial (DVar n d ι) ℝ) ≤ 9 := by
    intro j
    have h1 : coeffNorm (tV j : MvPolynomial (DVar n d ι) ℝ) ≤ 1 := by
      rw [tV, cand, coeffNorm_X]
    have h2 : coeffNorm (tV j - yT j + lamV : MvPolynomial (DVar n d ι) ℝ) ≤ 3 := by
      refine (coeffNorm_le_coeffNorm1 _).trans ?_
      have := coeffNorm1_add_le_of_le (coeffNorm1_sub_le_of_le
        (le_of_eq (coeffNorm1_X (σ := DVar n d ι) (Sum.inr (Sum.inl (3, j)))))
        (le_of_eq (coeffNorm1_X (σ := DVar n d ι) (Sum.inr (Sum.inl (2, j))))))
        (le_of_eq (coeffNorm1_X (σ := DVar n d ι) (Sum.inr (Sum.inr ()))))
      simp only [tV, yT, cand, lamV]
      linarith
    have h3 : coeffNorm (yT j - (muT j - meanD j) ^ 2 : MvPolynomial (DVar n d ι) ℝ) ≤ 5 := by
      refine (coeffNorm_le_coeffNorm1 _).trans ?_
      have hm : coeffNorm1 (muT j - meanD j : MvPolynomial (DVar n d ι) ℝ) ≤ 2 := by
        have := coeffNorm1_sub_le_of_le
          (le_of_eq (coeffNorm1_X (σ := DVar n d ι) (Sum.inr (Sum.inl (0, j)))))
          (coeffNorm1_meanD_le (n := n) (ι := ι) j)
        simp only [muT, cand]
        linarith
      have := coeffNorm1_sub_le_of_le
        (le_of_eq (coeffNorm1_X (σ := DVar n d ι) (Sum.inr (Sum.inl (2, j)))))
        (coeffNorm1_pow_le_of_le hm 2)
      simp only [yT, cand]
      linarith
    linarith
  unfold topkSlack
  have hs : ∑ j : Fin d, (coeffNorm (tV j : MvPolynomial (DVar n d ι) ℝ) +
      coeffNorm (tV j - yT j + lamV : MvPolynomial (DVar n d ι) ℝ) +
      coeffNorm (yT j - (muT j - meanD j) ^ 2 : MvPolynomial (DVar n d ι) ℝ)) ≤ 9 * d := by
    calc _ ≤ ∑ _j : Fin d, (9 : ℝ) := Finset.sum_le_sum fun j _ => hj j
      _ = 9 * d := by simp; ring
  linarith

end Topk

/-! ### The decoder's error constants -/

section Decoder

variable {d m : ℕ}

/-- `‖E² - ‖A z - θ‖²‖ ≤ E² + m (d + M)²` for `|A_{ij}| ≤ 1`, `|θ_i| ≤ M`. -/
theorem coeffNorm_bpFit_le {A : Fin m → Fin d → ℝ} {θ : Fin m → ℝ} {E M : ℝ}
    (hA : ∀ i j, |A i j| ≤ 1) (hθ : ∀ i, |θ i| ≤ M) :
    coeffNorm (bpFit A θ E) ≤ E ^ 2 + m * (d + M) ^ 2 := by
  refine (coeffNorm_le_coeffNorm1 _).trans ?_
  have hres : ∀ i, coeffNorm1 (bpRes A θ i) ≤ d + M := by
    intro i
    refine coeffNorm1_sub_le_of_le ?_ (le_of_eq (coeffNorm1_C _)) |>.trans
      (add_le_add le_rfl (hθ i))
    have := coeffNorm1_sum_le_card_mul (Finset.univ : Finset (Fin d))
      (fun j => (C (A i j) * bpZ j : MvPolynomial (BVar d) ℝ)) (b := 1)
      (fun j _ => by
        refine (coeffNorm1_mul_le_of_le (le_of_eq (coeffNorm1_C _))
          (le_of_eq (coeffNorm1_X _))).trans ?_
        rw [mul_one]; exact hA i j)
    simpa using this
  have hsum : coeffNorm1 (∑ i, bpRes A θ i ^ 2) ≤ m * (d + M) ^ 2 := by
    have := coeffNorm1_sum_le_card_mul (Finset.univ : Finset (Fin m))
      (fun i => bpRes A θ i ^ 2) (b := (d + M) ^ 2)
      (fun i _ => coeffNorm1_pow_le_of_le (hres i) 2)
    simpa using this
  unfold bpFit
  refine (coeffNorm1_sub_le_of_le (le_of_eq (coeffNorm1_C _)) hsum).trans ?_
  rw [abs_of_nonneg (sq_nonneg _)]

/-- `bpSlack d ≤ 4 d`. -/
theorem bpSlack_le (d : ℕ) : bpSlack d ≤ 4 * d := by
  have hj : ∀ j : Fin d, coeffNorm (bpLo j) + coeffNorm (bpHi j) ≤ 4 := by
    intro j
    have h1 : coeffNorm (bpLo j) ≤ 2 := (coeffNorm_le_coeffNorm1 _).trans (by
      have := coeffNorm1_sub_le_of_le (le_of_eq (coeffNorm1_X (σ := BVar d) (Sum.inr j)))
        (le_of_eq (coeffNorm1_X (σ := BVar d) (Sum.inl j)))
      simp only [bpLo, bpS, bpZ]; linarith)
    have h2 : coeffNorm (bpHi j) ≤ 2 := (coeffNorm_le_coeffNorm1 _).trans (by
      have := coeffNorm1_add_le_of_le (le_of_eq (coeffNorm1_X (σ := BVar d) (Sum.inr j)))
        (le_of_eq (coeffNorm1_X (σ := BVar d) (Sum.inl j)))
      simp only [bpHi, bpS, bpZ]; linarith)
    linarith
  unfold bpSlack
  calc _ ≤ ∑ _j : Fin d, (4 : ℝ) := Finset.sum_le_sum fun j _ => hj j
    _ = 4 * d := by simp; ring

end Decoder

/-! ### The conditions on `n` and the constants -/

/-- **The conditions of the sampler stage**, plain inequalities on `n`, `c`, `C_rob`, `K_ν`, `E_ν`
and the cited constant `C_res` (the resilience constant of the records), to be discharged from
the sample-size bound and the choice of the constants. `EM1`, `EM2` are `hEM1`, `hEM2` of
`sampler_tail_M1` at `η = η̂`, `η₁ = 1/64`, `ε = ε'' = epsS T ε`, tail probability `β/16`. -/
structure SampConds (T : Tune) (k d : ℕ) (R ε α β : ℚ) (n : ℕ) (Cres : ℝ) : Prop where
  c_le : (T.c : ℝ) ≤ 1 / 4
  eta_le : ((etaHat T α : ℚ) : ℝ) ≤ 1 / 64
  eta_n : 2 ≤ ((etaHat T α : ℚ) : ℝ) * n
  Cres_nonneg : 0 ≤ Cres
  Crob : 8 * (2 + Real.sqrt (20 + 10 * Cres)) ≤ (T.Crob : ℝ)
  del0_le : 72 * ((del0Hat T α : ℚ) : ℝ) ≤ α
  Knu : KnuS ≤ T.Knu
  Enu : EnuS ≤ T.Enu
  EM1 : ∀ η' : ℝ, 3 * ((etaHat T α : ℚ) : ℝ) ≤ η' → η' ≤ 1 / 64 →
    8 * ((mQ T.CA d k β : ℝ) * Real.log (9 * η' / ((etaHat T α : ℚ) : ℝ)) + Real.log 4 +
      Real.log (1 / ((β : ℝ) / 16 * (3 * ((etaHat T α : ℚ) : ℝ))))) /
      (((epsS T ε : ℚ) : ℝ) * η') ≤ n
  EM2 : ∀ η' : ℝ, 1 / 64 < η' → η' ≤ 1 →
    8 * ((mQ T.CA d k β : ℝ) * Real.log (3 * (R : ℝ) / ((del0Hat T α : ℚ) : ℝ)) + Real.log 4 +
      Real.log (1 / ((β : ℝ) / 16 * (3 * ((etaHat T α : ℚ) : ℝ))))) /
      (((epsS T ε : ℚ) : ℝ) * η') ≤ n

section Facts

variable {T : Tune} {k d : ℕ} {R ε α β : ℚ} {n : ℕ} {Cres : ℝ}

/-- The parameter facts of `ValidIn`, as reals. -/
theorem validIn_real (hv : ValidIn T (k, d, R, ε, α, β) n) :
    1 ≤ k ∧ k ≤ d ∧ 2 ≤ d ∧ (0 : ℝ) < ε ∧ (ε : ℝ) ≤ 1 ∧ (0 : ℝ) < β ∧ (β : ℝ) < 1 / 10 ∧
      (0 : ℝ) < α ∧ (α : ℝ) ≤ T.c ∧ (2 : ℝ) ≤ R ∧ 64 ≤ n := by
  obtain ⟨hk1, hkd, hd, hε0, hε1, hβ0, hβ1, hα0, hαc, hR, hn, -⟩ := hv
  refine ⟨hk1, hkd, hd, by exact_mod_cast hε0, by exact_mod_cast hε1, by exact_mod_cast hβ0,
    ?_, by exact_mod_cast hα0, by exact_mod_cast hαc, by exact_mod_cast hR, hn⟩
  have := (Rat.cast_lt (K := ℝ)).2 hβ1
  push_cast at this
  exact this

/-- `0 < η̂ ≤ 1/64`. -/
theorem eta_facts (hv : ValidIn T (k, d, R, ε, α, β) n) (hS : SampConds T k d R ε α β n Cres) :
    0 < ((etaHat T α : ℚ) : ℝ) ∧ 0 < etaHat T α := by
  obtain ⟨-, -, -, -, -, -, -, hα0, hαc, -, -⟩ := validIn_real hv
  have hc0 : 0 < T.c := by
    have : (0 : ℝ) < T.c := hα0.trans_le hαc
    exact_mod_cast this
  have hα0' : 0 < α := by exact_mod_cast hα0
  obtain ⟨h1, h2, -, -, h5⟩ := etaQ_facts hc0 hS.c_le hα0' hαc
  exact ⟨h1.trans_le h2, h5⟩

/-- `K₁ = 2 + √(20 + 10 C_res) ≥ 2`. -/
theorem two_le_K1 (Cres : ℝ) : 2 ≤ 2 + Real.sqrt (20 + 10 * Cres) := by
  have := Real.sqrt_nonneg (20 + 10 * Cres)
  linarith

/-- The facts on `δ̄₀`: `δ̄₀ > 0`, `δ̄₀ ≤ 1/288`, and `K₁ ψ(7η̂) ≤ δ̄₀/8`. -/
theorem del0_facts (hv : ValidIn T (k, d, R, ε, α, β) n) (hS : SampConds T k d R ε α β n Cres) :
    0 < ((del0Hat T α : ℚ) : ℝ) ∧ ((del0Hat T α : ℚ) : ℝ) ≤ 1 / 288 ∧
      (2 + Real.sqrt (20 + 10 * Cres)) * psi (7 * ((etaHat T α : ℚ) : ℝ)) ≤
        ((del0Hat T α : ℚ) : ℝ) / 8 := by
  obtain ⟨-, -, -, -, -, -, -, hα0, hαc, -, -⟩ := validIn_real hv
  obtain ⟨hη0, hη0q⟩ := eta_facts hv hS
  have hη64 := hS.eta_le
  have hK1 := two_le_K1 Cres
  have hCrob : (0 : ℝ) < T.Crob := by linarith [hS.Crob]
  have hCrobq : 0 ≤ T.Crob := by exact_mod_cast hCrob.le
  have h7 : 7 * etaHat T α ≤ 1 / 4 := by
    have : ((7 * etaHat T α : ℚ) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := by push_cast; linarith
    exact Rat.cast_le.mp this
  have hb := (delta0Q_bounds hCrobq hη0q h7).1
  have hd : ((del0Hat T α : ℚ) : ℝ) = ((delta0Q T.Crob (etaHat T α) : ℚ) : ℝ) := rfl
  rw [← hd, delta0] at hb
  have hψ : 0 < psi (7 * ((etaHat T α : ℚ) : ℝ)) := psi_pos (by positivity) (by linarith)
  refine ⟨lt_of_lt_of_le (mul_pos hCrob hψ) hb, ?_, ?_⟩
  · have := hS.del0_le
    linarith [hS.c_le]
  · have h1 : (2 + Real.sqrt (20 + 10 * Cres)) * psi (7 * ((etaHat T α : ℚ) : ℝ)) ≤
        (T.Crob : ℝ) / 8 * psi (7 * ((etaHat T α : ℚ) : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [hS.Crob]) hψ.le
    linarith

/-- `ψ̄ = psiQ η̂ ∈ [0, 2ψ(η̂)]`. -/
theorem psiB_facts (hv : ValidIn T (k, d, R, ε, α, β) n) (hS : SampConds T k d R ε α β n Cres) :
    0 ≤ ((psiQ (etaHat T α) : ℚ) : ℝ) ∧
      ((psiQ (etaHat T α) : ℚ) : ℝ) ≤ 2 * psi ((etaHat T α : ℚ) : ℝ) ∧
      ((psiQ (etaHat T α) : ℚ) : ℝ) ≤ 1 := by
  obtain ⟨hη0, hη0q⟩ := eta_facts hv hS
  have h4 : etaHat T α ≤ 1 / 4 := by
    have : ((etaHat T α : ℚ) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := by push_cast; linarith [hS.eta_le]
    exact Rat.cast_le.mp this
  obtain ⟨h1, h2⟩ := psiQ_bounds hη0q h4
  have hp0 := psi_nonneg hη0.le
  have hp1 : psi ((etaHat T α : ℚ) : ℝ) ≤ 1 / 2 := by
    have hη8 : ((etaHat T α : ℚ) : ℝ) ≤ 1 / 8 := by linarith [hS.eta_le]
    have := psi_mono hη0 hη8 le_rfl
    have hl : Real.log (1 / (1 / 8 : ℝ)) ≤ 7 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (1 / 8) by norm_num)
      norm_num at this ⊢; linarith
    have hs : Real.sqrt (Real.log (1 / (1 / 8 : ℝ))) ≤ 3 := by
      rw [Real.sqrt_le_iff]; constructor <;> linarith
    have : psi (1 / 8 : ℝ) ≤ 1 / 2 := by
      unfold psi; nlinarith [Real.sqrt_nonneg (Real.log (1 / (1 / 8 : ℝ)))]
    linarith
  exact ⟨hp0.trans h1, h2, by linarith⟩

/-- The level `η_c = etaC s̄`: `η_c log(1/η_c) ≤ 2 η̂ log(1/η̂)` and `|1 + η_c log(1/η_c)| ≤ 2`. -/
theorem etaC_facts (hv : ValidIn T (k, d, R, ε, α, β) n) (hS : SampConds T k d R ε α β n Cres) :
    etaC (sbClamp (sbarQ (etaHat T α))) * Real.log (1 / etaC (sbClamp (sbarQ (etaHat T α)))) ≤
        2 * (((etaHat T α : ℚ) : ℝ) * Real.log (1 / ((etaHat T α : ℚ) : ℝ))) ∧
      |1 + etaC (sbClamp (sbarQ (etaHat T α))) *
        Real.log (1 / etaC (sbClamp (sbarQ (etaHat T α))))| ≤ 2 := by
  obtain ⟨hη0, hη0q⟩ := eta_facts hv hS
  set x := etaHat T α with hx
  have h8 : x ≤ 1 / 8 := by
    have : ((x : ℚ) : ℝ) ≤ ((1 / 8 : ℚ) : ℝ) := by push_cast; linarith [hS.eta_le]
    exact Rat.cast_le.mp this
  obtain ⟨hs1, hs2⟩ := sbarQ_bounds hη0q h8
  have hlog0 : 0 ≤ Real.log (1 / ((x : ℚ) : ℝ)) :=
    log_inv_nonneg hη0 (by linarith [hS.eta_le])
  have hsb1 : (1 : ℚ) ≤ sbClamp (sbarQ x) := le_max_left _ _
  have hsb2 : sbClamp (sbarQ x) ≤ 4 / 3 := max_le (by norm_num) (min_le_right _ _)
  have hsbq1 : (1 : ℚ) ≤ sbarQ x := by
    have : (1 : ℝ) ≤ ((sbarQ x : ℚ) : ℝ) := by nlinarith
    exact_mod_cast this
  have hcl : sbClamp (sbarQ x) ≤ sbarQ x := max_le hsbq1 (min_le_left _ _)
  have hspec := etaC_spec hsb1 hsb2
  have hcl' : ((sbClamp (sbarQ x) : ℚ) : ℝ) ≤ ((sbarQ x : ℚ) : ℝ) := by exact_mod_cast hcl
  have hsb2' : ((sbClamp (sbarQ x) : ℚ) : ℝ) ≤ 4 / 3 := by
    have := (Rat.cast_le (K := ℝ)).2 hsb2
    push_cast at this
    exact this
  have hsb1' : (1 : ℝ) ≤ ((sbClamp (sbarQ x) : ℚ) : ℝ) := by exact_mod_cast hsb1
  constructor
  · nlinarith
  · rw [← hspec, abs_of_nonneg (by linarith)]
    linarith

/-- `R̄ ≥ R + 1` and `R̄ ≥ 0`, for `R̄ = RbarQ R n d β`. -/
theorem Rbar_facts (hv : ValidIn T (k, d, R, ε, α, β) n) :
    (R : ℝ) + 1 ≤ ((RbarQ R n d β : ℚ) : ℝ) := by
  obtain ⟨-, -, -, -, -, hβ0, hβ1, -, -, -, hn⟩ := validIn_real hv
  have hβ0q : 0 < β := by exact_mod_cast hβ0
  have hβ8 : β ≤ 8 := by
    have : (β : ℝ) ≤ 8 := by linarith
    exact_mod_cast this
  have := (RbarQ_bounds R d (show 1 ≤ n by omega) hβ0q hβ8).1
  have h1 := Real.sqrt_nonneg (d : ℝ)
  have h2 := Real.sqrt_nonneg (2 * Real.log (8 * (n : ℝ) / (β : ℝ)))
  linarith

/-- The base `N` dominates `n`, `d`, `R̄`, `R`, and `1/δ̄₀`, and `ν₀ N^{12} ≤ 10^{-10}`. -/
theorem nuBase_facts (hv : ValidIn T (k, d, R, ε, α, β) n) (hS : SampConds T k d R ε α β n Cres) :
    1 ≤ nuBase n d (RbarQ R n d β) (del0Hat T α) ∧
      (n : ℝ) ≤ nuBase n d (RbarQ R n d β) (del0Hat T α) ∧
      (d : ℝ) ≤ nuBase n d (RbarQ R n d β) (del0Hat T α) ∧
      ((RbarQ R n d β : ℚ) : ℝ) ≤ nuBase n d (RbarQ R n d β) (del0Hat T α) ∧
      1 ≤ nuBase n d (RbarQ R n d β) (del0Hat T α) * ((del0Hat T α : ℚ) : ℝ) ∧
      ((nu0Q T n d (RbarQ R n d β) (del0Hat T α) : ℚ) : ℝ) *
        nuBase n d (RbarQ R n d β) (del0Hat T α) ^ 12 ≤ 1 / 10 ^ 10 := by
  set Rb := RbarQ R n d β
  set δq := del0Hat T α
  have hδ0 := (del0_facts hv hS).1
  have hRb : (R : ℝ) + 1 ≤ (Rb : ℝ) := Rbar_facts hv
  have hR2 := (validIn_real hv).2.2.2.2.2.2.2.2.2.1
  have hc1 : ((Rb : ℚ) : ℝ) ≤ (⌈Rb⌉₊ : ℝ) := by
    have := Nat.le_ceil Rb
    exact_mod_cast this
  have hc2 : 1 / ((δq : ℚ) : ℝ) ≤ (⌈1 / δq⌉₊ : ℝ) := by
    have := Nat.le_ceil (1 / δq)
    have h' : ((1 / δq : ℚ) : ℝ) ≤ ((⌈1 / δq⌉₊ : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    exact h'
  have hn0 := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hd0 := (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have hcc := (Nat.cast_nonneg ⌈1 / δq⌉₊ : (0 : ℝ) ≤ ⌈1 / δq⌉₊)
  have hcr := (Nat.cast_nonneg ⌈Rb⌉₊ : (0 : ℝ) ≤ ⌈Rb⌉₊)
  have hN : ∀ y : ℝ, y ≤ (⌈1 / δq⌉₊ : ℝ) → y ≤ nuBase n d Rb δq := fun y hy => by
    unfold nuBase; linarith
  refine ⟨one_le_nuBase _ _ _ _, by unfold nuBase; linarith, by unfold nuBase; linarith,
    by unfold nuBase; linarith, ?_, nu0_mul_pow_le hS.Knu hS.Enu n d Rb δq⟩
  have h1 : 1 / ((δq : ℚ) : ℝ) ≤ nuBase n d Rb δq := hN _ hc2
  rw [div_le_iff₀ hδ0] at h1
  exact h1

end Facts

/-! ### The error terms -/

section Errors

variable {ν N δ : ℝ}

/-- **The soundness error.** For `0 ≤ a ≤ ν`, with `ν N^{12} ≤ 10^{-10}`, `N δ ≥ 1`,
`ZdkPoly ≤ 4137 N^7`, `Kmain ≤ 4224 N^5`, `0 ≤ ψ̄ ≤ 1` and `k ≤ d ≤ N`:
`sErr(a) ≤ δ/100`. -/
theorem sErr_le {n d m : ℕ} (P : Params d m) {ηc Rinf R a : ℝ} (hN : 1 ≤ N) (hν0 : 0 ≤ ν)
    (hν : ν * N ^ 12 ≤ 1 / 10 ^ 10) (hδ0 : 0 ≤ δ) (hNδ : 1 ≤ N * δ) (haν : a ≤ ν)
    (hZ : ZdkPoly d P.k ηc ≤ 4137 * N ^ 7) (hK : Kmain n d Rinf R ≤ 4224 * N ^ 5)
    (hψ0 : 0 ≤ P.psiB) (hψ1 : P.psiB ≤ 1) (hkd : (P.k : ℝ) ≤ d) (hdN : (d : ℝ) ≤ N) :
    sErr P n ηc Rinf R a ≤ δ / 100 := by
  have h5 : N ^ 5 ≤ N ^ 7 := pow_le_pow_right₀ hN (by norm_num)
  have h70 : 0 ≤ N ^ 7 := by positivity
  have hZK : 3 * ZdkPoly d P.k ηc + Kmain n d Rinf R ≤ 17000 * N ^ 7 := by linarith
  have hZK0 : 0 ≤ 3 * ZdkPoly d P.k ηc + Kmain n d Rinf R := by
    have := Kmain_nonneg n d Rinf R
    have hZ0 : 0 ≤ ZdkPoly d P.k ηc := by
      unfold ZdkPoly; positivity
    linarith
  have hν7 := nu_le_sq hN hν0 hν hNδ (p := 7) (by norm_num)
  have hν1 := nu_le_sq hN hν0 hν hNδ (p := 1) (by norm_num)
  have h1 : 8 / 5 * (3 * a) * (3 * ZdkPoly d P.k ηc + Kmain n d Rinf R) ≤ (δ / 200) ^ 2 := by
    have e1 : 8 / 5 * (3 * a) * (3 * ZdkPoly d P.k ηc + Kmain n d Rinf R) ≤
        8 / 5 * (3 * ν) * (17000 * N ^ 7) :=
      mul_le_mul (by linarith) hZK hZK0 (by positivity)
    have e2 : 8 / 5 * (3 * ν) * (17000 * N ^ 7) = 81600 * (ν * N ^ 7) := by ring
    nlinarith
  have htk := topkSlack_le (n := n) (ι := DKAux d P.k) P
  have htk0 := topkSlack_nonneg (n := n) (ι := DKAux d P.k) P
  have h2 : a * topkSlack (n := n) (ι := DKAux d P.k) P ≤ (δ / 200) ^ 2 := by
    have hψ2 : P.psiB ^ 2 ≤ 1 := by nlinarith
    have e1 : topkSlack (n := n) (ι := DKAux d P.k) P ≤ 12 * N := by linarith
    have e2 : a * topkSlack (n := n) (ι := DKAux d P.k) P ≤ ν * (12 * N) :=
      mul_le_mul haν e1 htk0 hν0
    have e3 : ν * (12 * N) = 12 * (ν * N ^ 1) := by ring
    nlinarith
  have s1 := Real.sqrt_le_sqrt h1
  have s2 := Real.sqrt_le_sqrt h2
  rw [Real.sqrt_sq (by positivity)] at s1 s2
  unfold sErr
  linarith

/-- **The `ℓ₁` slack**: `2 ν (√(d + L²) + 4d) ≤ δ/100` for `0 ≤ L ≤ 2 N²` and `d ≤ N`. -/
theorem xi_le {d : ℕ} {L : ℝ} (hN : 1 ≤ N) (hν0 : 0 ≤ ν) (hν : ν * N ^ 12 ≤ 1 / 10 ^ 10)
    (hδ0 : 0 ≤ δ) (hNδ : 1 ≤ N * δ) (hL0 : 0 ≤ L) (hL : L ≤ 2 * N ^ 2) (hdN : (d : ℝ) ≤ N) :
    2 * (ν * (Real.sqrt (d + L ^ 2) + 4 * d)) ≤ δ / 100 := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hs : Real.sqrt (d + L ^ 2) ≤ N + 2 * N ^ 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith
  have hN2 : N ≤ N ^ 2 := by nlinarith
  have h1 : Real.sqrt (d + L ^ 2) + 4 * d ≤ 7 * N ^ 2 := by linarith
  have h2 : ν * (Real.sqrt (d + L ^ 2) + 4 * d) ≤ ν * (7 * N ^ 2) :=
    mul_le_mul_of_nonneg_left h1 hν0
  have h3 := nu_le_lin hN hν0 hν hδ0 hNδ (p := 2) (by norm_num)
  nlinarith

/-- **The decoder's fit condition** with `E = 10 δ`, `a = γ_s = ν`, `ξ_d = δ`: if
`‖bpFit‖ ≤ E² + m (d + M)²` with `m, d ≤ N`, `0 ≤ M ≤ 3N`, then
`E² + 2ν ‖bpFit‖ ≤ (E + δ)²`. -/
theorem dec_fit_le {m d : ℕ} {M F : ℝ} (hN : 1 ≤ N) (hν0 : 0 ≤ ν)
    (hν : ν * N ^ 12 ≤ 1 / 10 ^ 10) (hNδ : 1 ≤ N * δ) (hmN : (m : ℝ) ≤ N)
    (hdN : (d : ℝ) ≤ N) (hM0 : 0 ≤ M) (hM : M ≤ 3 * N)
    (hF : F ≤ (10 * δ) ^ 2 + m * (d + M) ^ 2) :
    (10 * δ) ^ 2 + (ν + ν) * F ≤ (10 * δ + δ) ^ 2 := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : (d + M) ^ 2 ≤ (4 * N) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h2 : (m : ℝ) * (d + M) ^ 2 ≤ N * (4 * N) ^ 2 :=
    mul_le_mul hmN h1 (by positivity) (by linarith)
  have hν3 := nu_le_sq hN hν0 hν hNδ (p := 3) (by norm_num)
  have hν0' := nu_le_sq hN hν0 hν hNδ (p := 0) (by norm_num)
  have e : N * (4 * N) ^ 2 = 16 * N ^ 3 := by ring
  simp only [pow_zero, mul_one] at hν0'
  have h3 : (ν + ν) * F ≤ (ν + ν) * ((10 * δ) ^ 2 + 16 * N ^ 3) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hνs : ν ≤ 1 / 10 ^ 10 := by
    have := (nu_pow_mono hN hν0 (q := 0) (by norm_num)).trans hν
    simpa using this
  have h4 : ν * (10 * δ) ^ 2 ≤ 1 / 10 ^ 10 * (10 * δ) ^ 2 :=
    mul_le_mul_of_nonneg_right hνs (sq_nonneg _)
  have e2 : (ν + ν) * ((10 * δ) ^ 2 + 16 * N ^ 3) =
      2 * (ν * (10 * δ) ^ 2) + 32 * (ν * N ^ 3) := by ring
  nlinarith

/-- **The decoder's `ℓ₁` condition**: `2ν · 4d + ν ≤ δ` for `d ≤ N`. -/
theorem dec_l1_le {d : ℕ} {S : ℝ} (hN : 1 ≤ N) (hν0 : 0 ≤ ν) (hν : ν * N ^ 12 ≤ 1 / 10 ^ 10)
    (hδ0 : 0 ≤ δ) (hNδ : 1 ≤ N * δ) (hdN : (d : ℝ) ≤ N) (hS : S ≤ 4 * d) :
    (ν + ν) * S + ν ≤ δ := by
  have h1 := nu_le_lin hN hν0 hν hδ0 hNδ (p := 1) (by norm_num)
  have h0 := nu_le_lin hN hν0 hν hδ0 hNδ (p := 0) (by norm_num)
  simp only [pow_one, pow_zero, mul_one] at h1 h0
  have h2 : (ν + ν) * S ≤ (ν + ν) * (4 * N) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

end Errors

/-! ### The slack schedule -/

/-- `η(T) ≤ ν₀` for `0 ≤ T ≤ n`, when `ν_c = ν₀ / 2^{κ n + 1}` with `κ = 128`. -/
theorem slack_le_nu {d m n : ℕ} (P : Params d m) {ν : ℝ} (hν : 0 ≤ ν)
    (hnuc : P.nuc = ν / 2 ^ (128 * n + 1)) (hκ : P.kappa = 128) {T : ℝ} (hTn : T ≤ n) : slack P T ≤ ν := by
  have h1 := slackF_le P.kappa T
  rw [hκ] at h1
  have h2 : (2 : ℝ) ^ (((128 : ℕ) : ℝ) * T + 1) ≤ (2 : ℝ) ^ (((128 * n + 1 : ℕ) : ℝ)) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    nlinarith
  rw [Real.rpow_natCast] at h2
  have hnuc0 : 0 ≤ P.nuc := by rw [hnuc]; positivity
  unfold slack
  rw [hκ]
  calc P.nuc * slackF 128 T ≤ P.nuc * 2 ^ (128 * n + 1) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) hnuc0
    _ = ν := by rw [hnuc]; field_simp

/-! ### The sketch entries -/

/-- The entries of the sketch matrix `rowsOf` lie in `[-1, 1]`. -/
theorem matOf_rowsOf_abs_le (m d : ℕ) (l : List Bool) (i : Fin m) (j : Fin d) :
    |matOf m d (rowsOf m d l) i j| ≤ 1 := by
  unfold matOf rowsOf
  split_ifs with h
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, dite_true,
      Option.getD_some, j.isLt]
    split_ifs <;> simp
  · have hm : 1 ≤ Nat.sqrt m := Nat.sqrt_pos.2 (Fin.pos i)
    have hm' : (1 : ℚ) ≤ (Nat.sqrt m : ℚ) := by exact_mod_cast hm
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, dite_true,
      Option.getD_some, j.isLt]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < (Nat.sqrt m : ℚ))]
    rw [div_le_one (by positivity)]
    split_ifs <;> simp [hm']

/-- The bound `∑ᵢ (∑ⱼ |Aᵢⱼ|)² ≤ m d²` for entries in `[-1, 1]`. -/
theorem sum_rowAbs_sq_le {m d : ℕ} {A : Fin m → Fin d → ℝ} (hA : ∀ i j, |A i j| ≤ 1) :
    ∑ i, (∑ j, |A i j|) ^ 2 ≤ m * (d : ℝ) ^ 2 := by
  have h1 : ∀ i, ∑ j, |A i j| ≤ d := fun i => by
    calc ∑ j, |A i j| ≤ ∑ _j : Fin d, (1 : ℝ) := Finset.sum_le_sum fun j _ => hA i j
      _ = d := by simp
  calc ∑ i, (∑ j, |A i j|) ^ 2 ≤ ∑ _i : Fin m, (d : ℝ) ^ 2 :=
        Finset.sum_le_sum fun i _ =>
          pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => abs_nonneg _) (h1 i) 2
    _ = m * (d : ℝ) ^ 2 := by simp

/-! ### The guard passes -/

section Guard

variable {T : Tune} {k d : ℕ} {R ε α β : ℚ} {n : ℕ} {Cres : ℝ}

theorem one_le_mQ {CA : ℚ} {d k : ℕ} (hd : 1 ≤ d) (β : ℚ) : 1 ≤ mQ CA d k β := by
  unfold mQ mBarQ
  exact le_min hd (Nat.one_le_pow _ _ (Nat.succ_pos _))

theorem mQ_le_d (CA : ℚ) (d k : ℕ) (β : ℚ) : mQ CA d k β ≤ d := by
  unfold mQ
  exact min_le_left _ _

/-- The real `ν_c = ν₀/2^{128 n + 1}`. -/
theorem nucQ_cast (n : ℕ) (nu0 : ℚ) :
    ((nucQ 128 n nu0 : ℚ) : ℝ) = (nu0 : ℝ) / 2 ^ (128 * n + 1) := by
  unfold nucQ
  push_cast
  ring

/-- **The guard passes.** On valid parameters with `SampConds`, the parameter test of the deficit
score holds at `(c, A, L)` for every rows `A` with entries in `[-1, 1]` and every `L`. -/
theorem valid_guard (hv : ValidIn T (k, d, R, ε, α, β) n) (hS : SampConds T k d R ε α β n Cres)
    (ℓ₀ : ℕ) (A : List (List ℚ)) (hA : ∀ i j, |matOf (mQ T.CA d k β) d A i j| ≤ 1) (L : ℚ) :
    TM.valid Cst.dp (cstOf T (k, d, R, ε, α, β) ℓ₀ n, A, L) = true := by
  obtain ⟨hk1, hkd, hd, hε0, hε1, hβ0, hβ1, hα0, hαc, hR2, hn⟩ := validIn_real hv
  obtain ⟨hδ0, hδs, -⟩ := del0_facts hv hS
  obtain ⟨hN1, hnN, hdN, hRbN, hNδ, hν⟩ := nuBase_facts hv hS
  have hRRb := Rbar_facts hv
  set c := cstOf T (k, d, R, ε, α, β) ℓ₀ n with hc
  set ν : ℝ := ((nu0Q T n d (RbarQ R n d β) (del0Hat T α) : ℚ) : ℝ) with hνdef
  set N := nuBase n d (RbarQ R n d β) (del0Hat T α) with hNdef
  set δ : ℝ := ((del0Hat T α : ℚ) : ℝ) with hδdef
  have hν0 : 0 < ν := by rw [hνdef]; exact_mod_cast nu0Q_pos T n d _ _
  have hok := cstOK_of_valid T k d R ε α β ℓ₀ n hv
  apply decide_eq_true
  set Q := qpar Cst.dp (c, A, L) with hQ
  have hlb : lbOK n Q := by
    -- the real form
    have hm1 : (mQ T.CA d k β : ℝ) ≤ N := by
      have := mQ_le_d T.CA d k β
      have : (mQ T.CA d k β : ℝ) ≤ d := by exact_mod_cast this
      linarith
    have hsl : ((slackQ Q n : ℚ) : ℝ) ≤ ν := by
      rw [slackQ_cast]
      refine slack_le_nu Q.toParams hν0.le ?_ rfl le_rfl
      show ((nucQ 128 n (nu0Q T n d (RbarQ R n d β) (del0Hat T α)) : ℚ) : ℝ) = _
      rw [nucQ_cast]
    have hgs : ((gsLo Q : ℚ) : ℝ) ≤ ν := by
      show (((nucQ 128 n (nu0Q T n d (RbarQ R n d β) (del0Hat T α))) /
        (2 * ((128 : ℕ) : ℚ)) : ℚ) : ℝ) ≤ ν
      push_cast
      rw [nucQ_cast]
      have : (1 : ℝ) ≤ 2 ^ (128 * n + 1) := one_le_pow₀ (by norm_num)
      rw [div_div, div_le_iff₀ (by positivity)]
      nlinarith
    have hgs0 : (0 : ℝ) ≤ ((gsLo Q : ℚ) : ℝ) := by
      show (0 : ℝ) ≤ (((nucQ 128 n (nu0Q T n d (RbarQ R n d β) (del0Hat T α))) /
        (2 * ((128 : ℕ) : ℚ)) : ℚ) : ℝ)
      push_cast
      rw [nucQ_cast]
      positivity
    have hsl0 : (0 : ℝ) ≤ ((slackQ Q n : ℚ) : ℝ) := by
      rw [slackQ_cast]
      exact slack_nonneg _ (by
        show (0 : ℝ) ≤ ((nucQ 128 n (nu0Q T n d (RbarQ R n d β) (del0Hat T α)) : ℚ) : ℝ)
        rw [nucQ_cast]; positivity) _
    have hW : ((normAW Q : ℚ) : ℝ) ≤ 4 * (R : ℝ) ^ 2 + (mQ T.CA d k β : ℝ) * (d : ℝ) ^ 2 := by
      have hAr : ∀ i j, |((Q.A i j : ℚ) : ℝ)| ≤ 1 := fun i j => by
        have := hA i j
        have h' : |((matOf (mQ T.CA d k β) d A i j : ℚ) : ℝ)| ≤ 1 := by
          rw [← Rat.cast_abs]; exact_mod_cast this
        exact h'
      have := sum_rowAbs_sq_le (m := mQ T.CA d k β) (d := d)
        (A := fun i j => ((Q.A i j : ℚ) : ℝ)) hAr
      show ((4 * R ^ 2 + ∑ i, (∑ j, |Q.A i j|) ^ 2 : ℚ) : ℝ) ≤ _
      push_cast
      exact add_le_add le_rfl this
    have hW0 : (0 : ℝ) ≤ ((normAW Q : ℚ) : ℝ) := by
      show (0 : ℝ) ≤ ((4 * R ^ 2 + ∑ i, (∑ j, |Q.A i j|) ^ 2 : ℚ) : ℝ)
      push_cast
      positivity
    have hR0 : (0 : ℝ) ≤ R := by linarith
    have hRN : (R : ℝ) ≤ N := by linarith
    have hbig : 4 * (R : ℝ) ^ 2 + (mQ T.CA d k β : ℝ) * (d : ℝ) ^ 2 ≤ 5 * N ^ 3 := by
      have h1 : (R : ℝ) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hR0 hRN 2
      have h2 : (d : ℝ) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg d) hdN 2
      have h3 : (mQ T.CA d k β : ℝ) * (d : ℝ) ^ 2 ≤ N * N ^ 2 :=
        mul_le_mul hm1 h2 (by positivity) (by linarith)
      have h4 : N ^ 2 ≤ N ^ 3 := pow_le_pow_right₀ hN1 (by norm_num)
      nlinarith
    have hν3 := nu_le_sq hN1 hν0.le hν hNδ (p := 3) (by norm_num)
    have hprod : (((slackQ Q n : ℚ) : ℝ) + ((gsLo Q : ℚ) : ℝ)) * ((normAW Q : ℚ) : ℝ) ≤ 1 := by
      have h1 : (((slackQ Q n : ℚ) : ℝ) + ((gsLo Q : ℚ) : ℝ)) * ((normAW Q : ℚ) : ℝ) ≤
          (2 * ν) * (5 * N ^ 3) :=
        mul_le_mul (by linarith) (hW.trans hbig) hW0 (by positivity)
      have hδ1 : δ ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hfin : ((4 * Q.R ^ 2 + (slackQ Q n + gsLo Q) * normAW Q : ℚ) : ℝ) ≤
        (((3 * Q.R - Q.r) ^ 2 : ℚ) : ℝ) := by
      push_cast
      show 4 * (R : ℝ) ^ 2 + (((slackQ Q n : ℚ) : ℝ) + ((gsLo Q : ℚ) : ℝ)) * ((normAW Q : ℚ) : ℝ)
        ≤ (3 * (R : ℝ) - δ) ^ 2
      nlinarith
    exact_mod_cast hfin
  have hδ1 : del0Hat T α < 1 := by
    have : ((del0Hat T α : ℚ) : ℝ) < ((1 : ℚ) : ℝ) := by push_cast; linarith
    exact Rat.cast_lt.mp this
  have hδ0q : 0 < del0Hat T α := Rat.cast_pos.mp hδ0
  have hR1 : (1 : ℚ) ≤ R := by
    have : ((1 : ℚ) : ℝ) ≤ ((R : ℚ) : ℝ) := by push_cast; linarith
    exact Rat.cast_le.mp this
  have hε0q : 0 < ε := by exact_mod_cast hε0
  have hε1q : ε ≤ 1 := by exact_mod_cast hε1
  have heps : epsS T ε < 1 / 2 := by
    unfold epsS
    have hcp : (0 : ℚ) ≤ T.Cp := Nat.cast_nonneg _
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨-, -, -, hnuc, -, hball, hsb1, hsb2⟩ := hok
  have hd1 : 1 ≤ d := by omega
  have heps0 : 0 < epsS T ε := by unfold epsS; positivity
  exact ⟨hn, hd1, one_le_mQ hd1 β, (by show 4 ≤ 128; norm_num), hnuc, nu0Q_pos _ _ _ _ _, hδ0q, hδ1,
    hR1, hball, hsb1, hsb2, heps0, heps, hlb⟩

end Guard

/-! ### The radii of the volume argument -/

section Radii

variable {n : ℕ} {η δ ν ξk K₁ : ℝ} {B : ℝ → ℝ}

/-- `ψ(η + ⌈t⌉/n) ≤ ψ(z)` for `η + (t + 1)/n ≤ z ≤ 1/8`. -/
theorem psi_ceil_le (hη0 : 0 < η) (hn : 0 < n) {t z : ℝ} (ht0 : 0 ≤ t)
    (hz : η + (t + 1) / n ≤ z) (hz8 : z ≤ 1 / 8) : psi (η + (⌈t⌉₊ : ℝ) / n) ≤ psi z := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : (⌈t⌉₊ : ℝ) ≤ t + 1 := (Nat.ceil_lt_add_one ht0).le
  have h1 : (⌈t⌉₊ : ℝ) / n ≤ (t + 1) / n := div_le_div_of_nonneg_right hc hn'.le
  have h0 : 0 ≤ (⌈t⌉₊ : ℝ) / n := by positivity
  exact psi_mono (by linarith) (by linarith) hz8

/-- The hypotheses on the bound `B` of the volume argument: for `0 ≤ T ≤ n`,
`B(T) ≤ K₁ ψ(η + ⌈T⌉/n) + δ/100`; and the facts `K₁ ψ(7η) ≤ δ/8`, `ν n ≤ δ/100`,
`2ξ/√k ≤ δ/100`, `0 < η ≤ 1/64`, `2 ≤ η n`, `n ≥ 64`. -/
structure RadHyp (n : ℕ) (η δ ν ξk K₁ : ℝ) (B : ℝ → ℝ) : Prop where
  n_ge : 64 ≤ n
  eta_pos : 0 < η
  eta_le : η ≤ 1 / 64
  eta_n : 2 ≤ η * n
  del_pos : 0 < δ
  nu_nonneg : 0 ≤ ν
  K1_nonneg : 0 ≤ K₁
  Kpsi : K₁ * psi (7 * η) ≤ δ / 8
  nu_n : ν * n ≤ δ / 100
  xik : ξk ≤ δ / 100
  bound : ∀ T : ℝ, 0 ≤ T → T ≤ (n : ℝ) → B T ≤ K₁ * psi (η + (⌈T⌉₊ : ℝ) / n) + δ / 100

theorem RadHyp.n_pos (H : RadHyp n η δ ν ξk K₁ B) : (0 : ℝ) < n := by
  have := H.n_ge
  have : (64 : ℝ) ≤ n := by exact_mod_cast this
  linarith

theorem RadHyp.inv_n_le (H : RadHyp n η δ ν ξk K₁ B) : 2 / (n : ℝ) ≤ η := by
  rw [div_le_iff₀ H.n_pos]
  exact H.eta_n

theorem RadHyp.n_ge' (H : RadHyp n η δ ν ξk K₁ B) : (64 : ℝ) ≤ n := by
  exact_mod_cast H.n_ge

/-- `K₁ ψ(z) ≤ δ/7` for `0 < z ≤ 8η`. -/
theorem RadHyp.Kpsi_eight (H : RadHyp n η δ ν ξk K₁ B) {z : ℝ} (hz0 : 0 < z) (hz : z ≤ 8 * η) :
    K₁ * psi z ≤ δ / 7 := by
  have hη0 := H.eta_pos
  have h1 : psi z ≤ psi (8 * η) := psi_mono hz0 hz (by linarith [H.eta_le])
  have h2 : psi (8 * η) ≤ 8 * η / (7 * η) * psi (7 * η) :=
    psi_le_ratio (by linarith) (by linarith)
  have e : 8 * η / (7 * η) = 8 / 7 := by field_simp
  rw [e] at h2
  have h3 : K₁ * psi z ≤ K₁ * (8 / 7 * psi (7 * η)) :=
    mul_le_mul_of_nonneg_left (h1.trans h2) H.K1_nonneg
  have := H.Kpsi
  nlinarith

/-- **`hrad` with `G(η') = 9η'/η` and `η₁ = 1/64`**: for `η' ∈ [3η, 1/64]`, the point
`t' = η' n + 1` has `η' n < t' ≤ n`, `η + t'/n ≤ 1/8 - 1/n`, and
`9δ + ν t' + 6 B(t') + ξk ≤ (9η'/η) δ`. -/
theorem RadHyp.hrad (H : RadHyp n η δ ν ξk K₁ B) (η' : ℝ) (h3 : 3 * η ≤ η')
    (h1 : η' ≤ 1 / 64) :
    ∃ t' : ℝ, η' * n < t' ∧ t' ≤ n ∧ η + t' / n ≤ 1 / 8 - 1 / n ∧
      9 * δ + ν * t' + 6 * B t' + ξk ≤ 9 * η' / η * δ := by
  have hn := H.n_pos
  have hn64 := H.n_ge'
  have hη0 := H.eta_pos
  have hδ0 := H.del_pos
  have hinv := H.inv_n_le
  have hη'0 : 0 < η' := by linarith
  refine ⟨η' * n + 1, by linarith, ?_, ?_, ?_⟩
  · nlinarith
  · have e : (η' * n + 1) / n = η' + 1 / n := by field_simp
    rw [e]
    have : 1 / (n : ℝ) ≤ 1 / 64 := by
      rw [div_le_div_iff₀ hn (by norm_num)]; linarith
    linarith [H.eta_le]
  · have ht0 : 0 ≤ η' * n + 1 := by positivity
    have htn : η' * n + 1 ≤ n := by nlinarith
    have hB := H.bound _ ht0 htn
    -- the `ψ` term
    have hz : η + (η' * n + 1 + 1) / n ≤ 7 * η' / 3 := by
      have e : (η' * n + 1 + 1) / n = η' + 2 / n := by field_simp; ring
      rw [e]; linarith
    have hψ1 := psi_ceil_le hη0 (by exact_mod_cast (show 0 < n by have := H.n_ge; omega)) ht0 hz
      (by linarith)
    have hψ2 : psi (7 * η' / 3) ≤ 7 * η' / 3 / (7 * η) * psi (7 * η) :=
      psi_le_ratio (by linarith) (by linarith)
    have e2 : 7 * η' / 3 / (7 * η) = η' / η / 3 := by field_simp
    rw [e2] at hψ2
    set r := η' / η with hr
    have hr3 : 3 ≤ r := by rw [hr, le_div_iff₀ hη0]; linarith
    have hψ7 : 0 ≤ psi (7 * η) := psi_nonneg (by linarith)
    have hK := H.Kpsi
    have hK1 := H.K1_nonneg
    have hKψ : K₁ * psi (η + (⌈η' * n + 1⌉₊ : ℝ) / n) ≤ r / 3 * (δ / 8) := by
      have := mul_le_mul_of_nonneg_left (hψ1.trans hψ2) hK1
      have h' : K₁ * (r / 3 * psi (7 * η)) = r / 3 * (K₁ * psi (7 * η)) := by ring
      rw [h'] at this
      exact this.trans (mul_le_mul_of_nonneg_left hK (by linarith))
    have hνt : ν * (η' * n + 1) ≤ δ / 100 :=
      (mul_le_mul_of_nonneg_left htn H.nu_nonneg).trans H.nu_n
    have e3 : 9 * η' / η * δ = 9 * r * δ := by rw [hr]; ring
    rw [e3]
    have := H.xik
    nlinarith

/-- **The accuracy radius**: `t₁ = 6ηn + 1` has `6ηn < t₁ ≤ n`, `η + t₁/n ≤ 1/8 - 1/n`, and
`9δ + ν t₁ + 6 B(t₁) + ξk ≤ 10 δ`. -/
theorem RadHyp.hacc (H : RadHyp n η δ ν ξk K₁ B) :
    ∃ t₁ : ℝ, 6 * η * n < t₁ ∧ t₁ ≤ n ∧ η + t₁ / n ≤ 1 / 8 - 1 / n ∧
      9 * δ + ν * t₁ + 6 * B t₁ + ξk ≤ 10 * δ := by
  have hn := H.n_pos
  have hn64 := H.n_ge'
  have hη0 := H.eta_pos
  have hδ0 := H.del_pos
  have hinv := H.inv_n_le
  have hη64 := H.eta_le
  refine ⟨6 * η * n + 1, by linarith, by nlinarith, ?_, ?_⟩
  · have e : (6 * η * n + 1) / n = 6 * η + 1 / n := by field_simp
    rw [e]
    have e2 : 2 / (n : ℝ) = 2 * (1 / n) := by ring
    linarith
  · have ht0 : 0 ≤ 6 * η * n + 1 := by positivity
    have htn : 6 * η * n + 1 ≤ n := by nlinarith
    have hB := H.bound _ ht0 htn
    have hz : η + (6 * η * n + 1 + 1) / n ≤ 8 * η := by
      have e : (6 * η * n + 1 + 1) / n = 6 * η + 2 / n := by field_simp; ring
      rw [e]; linarith
    have hψ1 := psi_ceil_le hη0 (by exact_mod_cast (show 0 < n by have := H.n_ge; omega)) ht0 hz
      (by linarith)
    have hx0 : 0 < η + (⌈6 * η * n + 1⌉₊ : ℝ) / n := by positivity
    have hK8 := H.Kpsi_eight (z := 8 * η) (by linarith) le_rfl
    have hKψ : K₁ * psi (η + (⌈6 * η * n + 1⌉₊ : ℝ) / n) ≤ δ / 7 :=
      (mul_le_mul_of_nonneg_left hψ1 H.K1_nonneg).trans hK8
    have hνt : ν * (6 * η * n + 1) ≤ δ / 100 :=
      (mul_le_mul_of_nonneg_left htn H.nu_nonneg).trans H.nu_n
    have := H.xik
    nlinarith

/-- **The witness radius**: for `‖μ⋆‖ ≤ R` with `R ≥ 1` and `δ ≤ 1/10`,
`2‖μ⋆‖ + 6 B(3ηn) + 8δ + ξk + δ ≤ 3R`. -/
theorem RadHyp.hwit (H : RadHyp n η δ ν ξk K₁ B) {R μn : ℝ} (hμ : μn ≤ R) (hR : 1 ≤ R)
    (hδ : δ ≤ 1 / 10) : 2 * μn + 6 * B (3 * η * n) + 8 * δ + ξk + δ ≤ 3 * R := by
  have hn := H.n_pos
  have hη0 := H.eta_pos
  have hδ0 := H.del_pos
  have hinv := H.inv_n_le
  have hη64 := H.eta_le
  have hn64 := H.n_ge'
  have ht0 : 0 ≤ 3 * η * n := by positivity
  have htn : 3 * η * n ≤ n := by nlinarith
  have hB := H.bound _ ht0 htn
  have hz : η + (3 * η * n + 1) / n ≤ 8 * η := by
    have e : (3 * η * n + 1) / n = 3 * η + 1 / n := by field_simp
    rw [e]
    have e2 : 2 / (n : ℝ) = 2 * (1 / n) := by ring
    have : 0 ≤ 1 / (n : ℝ) := by positivity
    linarith
  have hψ1 := psi_ceil_le hη0 (by exact_mod_cast (show 0 < n by have := H.n_ge; omega)) ht0 hz
    (by linarith)
  have hK8 := H.Kpsi_eight (z := 8 * η) (by linarith) le_rfl
  have hKψ : K₁ * psi (η + (⌈3 * η * n⌉₊ : ℝ) / n) ≤ δ / 7 :=
    (mul_le_mul_of_nonneg_left hψ1 H.K1_nonneg).trans hK8
  have := H.xik
  nlinarith

end Radii

/-! ### Decoding -/

/-- The decoder's output as a point of `ℝ^d`: the coordinates `outVec d` of `decOf`. -/
def decVec (solve : Input → Output) (c : Cst) (d : ℕ) (A : List (List ℚ)) (θ : List ℚ) : Vec d :=
  WithLp.toLp 2 fun j => outVec d (decOf solve c A θ) j

theorem decVec_apply (solve : Input → Output) (c : Cst) (d : ℕ) (A : List (List ℚ))
    (θ : List ℚ) (j : Fin d) : decVec solve c d A θ j = outVec d (decOf solve c A θ) j := rfl

theorem abs_getD_le_norm {m : ℕ} (θ : List ℚ) (i : Fin m) :
    |((θ.getD i 0 : ℚ) : ℝ)| ≤ ‖vecOfList m θ‖ := by
  have := PiLp.norm_apply_le (vecOfList m θ) i
  rwa [Real.norm_eq_abs] at this

section Decode

variable {T : Tune} {k d : ℕ} {R ε α β : ℚ} {n : ℕ} {Cres : ℝ}

/-- **Decoding at a good sampler output.** If `‖θ - A μ⋆‖ ≤ 10 δ̄₀` and `‖θ‖ ≤ 3R`, the decoder of
`alg` (basis pursuit with `E = 10 δ̄₀`, solver accuracies `ν₀, ν₀`) returns a point within `α` of
the `k`-sparse `μ⋆` with `‖μ⋆‖ ≤ R`, for a sketch with entries in `[-1, 1]` that is RIP of
order `2k` with constant `1/10`. -/
theorem decVec_close {solve : Input → Output} (hsolve : SolverCorrect solve)
    (hv : ValidIn T (k, d, R, ε, α, β) n) (hS : SampConds T k d R ε α β n Cres) (ℓ₀ : ℕ)
    (A : List (List ℚ)) (hA : ∀ i j, |matOf (mQ T.CA d k β) d A i j| ≤ 1)
    (hRIP : IsRIP (2 * k) (1 / 10)
      (bpMap (fun i j => ((matOf (mQ T.CA d k β) d A i j : ℚ) : ℝ))))
    {μs : Vec d} (hμ : IsSparse k μs) (hμR : ‖μs‖ ≤ R) (θ : List ℚ)
    (hθ : ‖vecOfList (mQ T.CA d k β) θ -
      bpMap (fun i j => ((matOf (mQ T.CA d k β) d A i j : ℚ) : ℝ)) μs‖ ≤
        10 * ((del0Hat T α : ℚ) : ℝ))
    (hθR : ‖vecOfList (mQ T.CA d k β) θ‖ ≤ 3 * R) :
    ‖decVec solve (cstOf T (k, d, R, ε, α, β) ℓ₀ n) d A θ - μs‖ ≤ α := by
  obtain ⟨hk1, hkd, hd, -, -, -, -, hα0, -, hR2, hn⟩ := validIn_real hv
  obtain ⟨hδ0, hδs, -⟩ := del0_facts hv hS
  obtain ⟨hN1, hnN, hdN, hRbN, hNδ, hν⟩ := nuBase_facts hv hS
  have hRRb := Rbar_facts hv
  set c := cstOf T (k, d, R, ε, α, β) ℓ₀ n with hc
  set m := mQ T.CA d k β with hm
  set δ : ℝ := ((del0Hat T α : ℚ) : ℝ) with hδdef
  set ν : ℝ := ((nu0Q T n d (RbarQ R n d β) (del0Hat T α) : ℚ) : ℝ) with hνdef
  set N := nuBase n d (RbarQ R n d β) (del0Hat T α) with hNdef
  set Ar : Fin m → Fin d → ℝ := fun i j => ((matOf m d A i j : ℚ) : ℝ) with hAr
  set θr : Fin m → ℝ := fun i => ((qvec m θ i : ℚ) : ℝ) with hθr
  have hν0q : 0 < nu0Q T n d (RbarQ R n d β) (del0Hat T α) := nu0Q_pos _ _ _ _ _
  have hν0 : 0 < ν := by rw [hνdef]; exact_mod_cast hν0q
  have hk0 : 0 < k := by omega
  have hd1 : 1 ≤ d := by omega
  -- the casts of the decoder's constants
  have hE : ((c.E : ℚ) : ℝ) = 10 * δ := by
    show ((10 * del0Hat T α : ℚ) : ℝ) = _; push_cast; ring
  have hLb : ((c.Lb : ℚ) : ℝ) = (stepQ k : ℝ) * R + δ := by
    show ((stepQ k * R + del0Hat T α : ℚ) : ℝ) = _; push_cast; ring
  have hBd : ((c.Bd : ℚ) : ℝ) = 2 * ((stepQ k : ℝ) * R + δ) ^ 2 + 1 := by
    show ((2 * (stepQ k * R + del0Hat T α) ^ 2 + 1 : ℚ) : ℝ) = _; push_cast; ring
  have hnu : ((c.nu0 : ℚ) : ℝ) = ν := rfl
  -- the facts on `μ⋆`
  have hstep1 : (1 : ℝ) ≤ stepQ k := by
    unfold stepQ; push_cast; linarith [(Nat.cast_nonneg (Nat.sqrt k) : (0 : ℝ) ≤ _)]
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hl1 : l1Norm μs ≤ ((c.Lb : ℚ) : ℝ) := by
    rw [hLb]
    have h1 := l1Norm_le_sqrt_mul_norm hμ
    have h2 : Real.sqrt k * ‖μs‖ ≤ (stepQ k : ℝ) * R :=
      mul_le_mul (sqrt_le_stepQ k) hμR (norm_nonneg _) (by linarith)
    linarith
  have hball : ∑ j, (μs j ^ 2 + |μs j| ^ 2) ≤ ((c.Bd : ℚ) : ℝ) := by
    rw [hBd]
    have e : ∑ j, (μs j ^ 2 + |μs j| ^ 2) = 2 * ‖μs‖ ^ 2 := by
      rw [SparseMean.norm_sq_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sq_abs]; ring
    rw [e]
    have h1 : ‖μs‖ ^ 2 ≤ (R : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hμR 2
    have h2 : (R : ℝ) ≤ (stepQ k : ℝ) * R + δ := by nlinarith
    have h3 : (R : ℝ) ^ 2 ≤ ((stepQ k : ℝ) * R + δ) ^ 2 := pow_le_pow_left₀ hR0 h2 2
    linarith
  -- the fit at `μ⋆`
  have hfit : ‖bpMap Ar μs - WithLp.toLp 2 θr‖ ≤ ((c.E : ℚ) : ℝ) := by
    rw [hE, norm_sub_rev]
    exact hθ
  -- the solver's answer
  have hvalid := valid_bpProblem_of_point hd1 (matOf m d A) (qvec m θ) c.E c.Lb c.Bd hfit
  set out := solve (bpProblem d (matOf m d A) (qvec m θ) c.E c.Lb c.Bd, c.nu0, c.nu0) with hout
  have hcorr : Correct (bpProblem d (matOf m d A) (qvec m θ) c.E c.Lb c.Bd) c.nu0 c.nu0 out :=
    hsolve _ hvalid _ _ hν0q hν0q
  have hans := solverAnswer_bpProblem (matOf m d A) (qvec m θ) c.E c.Lb c.Bd hcorr
  have hagree := decodeOut_eq_bpDecode hcorr
  -- the decoded point agrees with `bpDecode`
  have hz : ∀ F, readBp d out = some F → decVec solve c d A θ = bpDecode F := by
    intro F hF
    rw [hF] at hagree
    cases hdo : decodeOut d out with
    | none => rw [hdo] at hagree; simp at hagree
    | some z =>
      rw [hdo] at hagree
      simp only [Option.map_some, Option.some.injEq] at hagree
      rw [← hagree]
      have hdec : decOf solve c A θ = List.ofFn z := by
        have hdo' : decodeOut c.dp.d (solve (bpProblem c.dp.d (matOf c.dp.m c.dp.d A)
            (qvec c.dp.m θ) c.E c.Lb c.Bd, c.nu0, c.nu0)) = some z := hdo
        unfold decOf
        rw [hdo']
        rfl
      ext j
      rw [decVec_apply, hdec]
      simp [outVec, List.getD_eq_getElem?_getD]
  -- the error conditions
  have hθi : ∀ i : Fin m, |θr i| ≤ 3 * R := fun i =>
    (abs_getD_le_norm θ i).trans hθR
  have hAi : ∀ i j, |Ar i j| ≤ 1 := fun i j => by
    have := hA i j
    show |((matOf m d A i j : ℚ) : ℝ)| ≤ 1
    rw [← Rat.cast_abs]; exact_mod_cast this
  have hmN : (m : ℝ) ≤ N := by
    have : (m : ℝ) ≤ d := by exact_mod_cast mQ_le_d T.CA d k β
    linarith
  have hRN : (R : ℝ) ≤ N := by linarith
  have hfitF := coeffNorm_bpFit_le (E := ((c.E : ℚ) : ℝ)) hAi hθi
  rw [hE] at hfitF
  have hξfit : ((c.E : ℚ) : ℝ) ^ 2 + (ν + ν) * coeffNorm (bpFit Ar θr ((c.E : ℚ) : ℝ)) ≤
      (((c.E : ℚ) : ℝ) + δ) ^ 2 := by
    rw [hE]
    exact dec_fit_le hN1 hν0.le hν hNδ hmN hdN (by linarith) (by linarith) hfitF
  have hξl1 : (ν + ν) * bpSlack d + ν ≤ δ :=
    dec_l1_le hN1 hν0.le hν hδ0.le hNδ hdN (bpSlack_le d)
  have hα : 6 * (((c.E : ℚ) : ℝ) + 2 * δ) ≤ α := by
    rw [hE]; exact six_mul_le_of le_rfl hS.del0_le
  exact decode_close hk0 hRIP hμ (θ := WithLp.toLp 2 θr) (by rw [norm_sub_rev]; exact hfit) hl1 hball hν0.le hν0.le hξfit hξl1
    hα hans hz

end Decode

/-! ### The normalized records are bounded -/

/-- A normalized record has coordinates in `[-R̄, R̄]`. -/
theorem abs_getD_normRec_le (d ℓ₀ : ℕ) {Rb : ℚ} (hRb : 0 ≤ Rb) (z : List ℤ) (a : ℕ) :
    |(normRec d ℓ₀ Rb z).getD a 0| ≤ Rb := by
  unfold normRec
  split_ifs with h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> simp [hRb]
  · rw [List.getD_eq_getElem?_getD]
    cases hx : (List.ofFn fun j : Fin d => ((z.getD j 0 : ℤ) : ℚ) / 2 ^ ℓ₀)[a]? with
    | none => simp [hRb]
    | some t =>
      have ht := List.mem_of_getElem? hx
      simp only [Bool.not_eq_true, List.any_eq_false, decide_eq_true_eq, not_lt] at h
      simpa using h t ht

/-- The records read by the score are bounded by `R̄`. -/
theorem abs_dataQ_map_normRec_le (n d ℓ₀ : ℕ) {Rb : ℚ} (hRb : 0 ≤ Rb) (zs : List (List ℤ))
    (i : Fin n) (a : Fin d) : |dataQ n d (zs.map (normRec d ℓ₀ Rb)) i a| ≤ Rb := by
  unfold dataQ
  rw [List.getD_eq_getElem?_getD (l := zs.map (normRec d ℓ₀ Rb)), List.getElem?_map]
  cases hz : zs[(i : ℕ)]? with
  | none => simp [hRb]
  | some z => simpa using abs_getD_normRec_le d ℓ₀ hRb z a


/-! ### The sampler stage -/

/-- The law clauses of `HKMNScore.Concl` for the deficit score (the hypothesis `hlaw` of
`concrete_dp`). -/
def SampLaw (S : (SP Cst × List (List ℚ)) × List Bool → List ℚ)
    (coinsS : SP Cst × List (List ℚ) → ℕ) (γ₅ : SP Cst → ℚ) (Cp : ℝ) : Prop :=
  ∀ (p : SP Cst) (Y : List (List ℚ)),
    (∀ θ ∈ (HKMNScore.lawOf S coinsS (p, Y)).support,
      OnGrid ((deficitScore Cst.dp).dim p) (γ₅ p) θ ∧
        vecOfList ((deficitScore Cst.dp).dim p) θ ∈ (deficitScore Cst.dp).Theta p) ∧
    ∀ θ : List ℚ, OnGrid ((deficitScore Cst.dp).dim p) (γ₅ p) θ →
      vecOfList ((deficitScore Cst.dp).dim p) θ ∈ (deficitScore Cst.dp).Theta p →
      ENNReal.ofReal (Real.exp (-(Cp * (deficitScore Cst.dp).eps p)) *
          (deficitScore Cst.dp).weight p Y θ / (deficitScore Cst.dp).normalizer p Y (γ₅ p)) ≤
        HKMNScore.lawOf S coinsS (p, Y) θ ∧
      HKMNScore.lawOf S coinsS (p, Y) θ ≤
        ENNReal.ofReal (Real.exp (Cp * (deficitScore Cst.dp).eps p) *
          (deficitScore Cst.dp).weight p Y θ / (deficitScore Cst.dp).normalizer p Y (γ₅ p))

/-- The grid clause of `HKMNScore.Concl`: `γ₅ > 0` and `2 D³ γ₅ ≤ r`. -/
def SampGrid (γ₅ : SP Cst → ℚ) : Prop :=
  ∀ p, 0 < γ₅ p ∧ 2 * ((deficitScore Cst.dp).dim p : ℚ) ^ 3 * γ₅ p ≤ (deficitScore Cst.dp).rIn p

theorem SamplerEnv.congr {D : ℕ} {γ : ℚ} {ρ ρ' ε ε' c c' : ℝ} {S S' : Vec D → ℝ}
    {p : PMF (List ℚ)} (h : SamplerEnv D γ ρ ε c S p) (hρ : ρ = ρ') (hε : ε = ε') (hc : c = c')
    (hS : S = S') : SamplerEnv D γ ρ' ε' c' S' p := by
  subst hρ hε hc hS
  exact h

/-- `e^{Cp ε''} ≤ 2` for `Cp ≤ C_p` and `ε ≤ 1`. -/
theorem exp_cp_eps_le_two {T : Tune} {Cp : ℝ} (hCp : Cp ≤ T.Cp) {ε : ℚ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) : Real.exp (Cp * ((epsS T ε : ℚ) : ℝ)) ≤ 2 := by
  have hT0 : (0 : ℝ) ≤ T.Cp := Nat.cast_nonneg _
  have hε0' : (0 : ℝ) ≤ ε := by exact_mod_cast hε0
  have hε1' : (ε : ℝ) ≤ 1 := by exact_mod_cast hε1
  have he : ((epsS T ε : ℚ) : ℝ) = (ε : ℝ) / (8 * ((T.Cp : ℝ) + 1)) := by
    unfold epsS; push_cast; ring
  have he0 : 0 ≤ ((epsS T ε : ℚ) : ℝ) := by rw [he]; positivity
  have h1 : Cp * ((epsS T ε : ℚ) : ℝ) ≤ (T.Cp : ℝ) * ((epsS T ε : ℚ) : ℝ) :=
    mul_le_mul_of_nonneg_right hCp he0
  have h2 : (T.Cp : ℝ) * ((epsS T ε : ℚ) : ℝ) ≤ 1 / 8 := by
    rw [he, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have h3 : (1 / 8 : ℝ) ≤ Real.log 2 := by linarith [log_two_gt_half]
  calc Real.exp (Cp * ((epsS T ε : ℚ) : ℝ)) ≤ Real.exp (Real.log 2) :=
        Real.exp_le_exp.2 (by linarith)
    _ = 2 := Real.exp_log (by norm_num)

section Core

variable {T : Tune} {k d : ℕ} {R ε α β : ℚ} {n : ℕ} {Cres : ℝ}

/-- The deficit parameters of the public input `(c, A, L)`. -/
def sP (T : Tune) (k d : ℕ) (R ε α β : ℚ) (ℓ₀ n : ℕ) (A : List (List ℚ)) (L : ℚ) :
    Params d (mQ T.CA d k β) :=
  (qpar Cst.dp (cstOf T (k, d, R, ε, α, β) ℓ₀ n, A, L)).toParams

/-- The equations of the deficit program, at the level `η_c = etaC s̄`. -/
def sEqs (T : Tune) (k d : ℕ) (α : ℚ) (n : ℕ) :
    Set (MvPolynomial ((Fin n × Fin d) ⊕ DKAux d k) ℝ) :=
  dkEqs n d k (etaC (sbClamp (sbarQ (etaHat T α))))

/-- The `ℓ₁` slack `ξ = ν₀ (√(d + L²) + 4d)`. -/
def sXi (T : Tune) (d : ℕ) (R α β : ℚ) (n : ℕ) (L : ℚ) : ℝ :=
  ((nu0Q T n d (RbarQ R n d β) (del0Hat T α) : ℚ) : ℝ) *
    (Real.sqrt (d + (L : ℝ) ^ 2) + 4 * d)

/-- The soundness bound
`B(t) = (2 + √(20 + 10 C_res)) ψ(η̂ + ⌈t⌉/n) + sErr(η(t))` with `R∞ = R̄ + 1`. -/
def sB (T : Tune) (k d : ℕ) (R ε α β : ℚ) (ℓ₀ n : ℕ) (A : List (List ℚ)) (L : ℚ) (Cres : ℝ)
    (t : ℝ) : ℝ :=
  (2 + Real.sqrt (20 + 10 * Cres)) * psi (((etaHat T α : ℚ) : ℝ) + (⌈t⌉₊ : ℝ) / n) +
    sErr (sP T k d R ε α β ℓ₀ n A L) n (etaC (sbClamp (sbarQ (etaHat T α))))
      (((RbarQ R n d β : ℚ) : ℝ) + 1) R (slack (sP T k d R ε α β ℓ₀ n A L) t)

/-- The data hypotheses of the sampler stage. -/
structure SampData (T : Tune) (k d : ℕ) (R α β : ℚ) (n : ℕ) (Cres : ℝ) (μs : Vec d)
    (Y : List (List ℚ)) : Prop where
  len : Y.length = n
  bdd : ∀ i a, |dataQ n d Y i a| ≤ RbarQ R n d β
  sparse : IsSparse k μs
  norm : ‖μs‖ ≤ R
  good : ∃ Xs : Fin n → Vec d, Resilient k ((etaHat T α : ℚ) : ℝ) Cres μs Xs ∧
    IsCorruption ((etaHat T α : ℚ) : ℝ) Xs (vecOf (dataQ n d Y)) ∧
    ∀ i a, |Xs i a| ≤ ((RbarQ R n d β : ℚ) : ℝ) + 1

/-- **The facts of the volume argument for the instance**: `DeficitFacts` (soundness from
`hsound_volume`, the `ℓ₁` bound from `hl1_volume`) and `RadHyp` (the error terms). -/
theorem inst_facts (hv : ValidIn T (k, d, R, ε, α, β) n) (hS : SampConds T k d R ε α β n Cres)
    (ℓ₀ : ℕ) {Y : List (List ℚ)} {μs : Vec d} (hD : SampData T k d R α β n Cres μs Y)
    (A : List (List ℚ))
    (hRIP : IsRIP (2 * k) (1 / 10)
      (bpMap (fun i j => ((matOf (mQ T.CA d k β) d A i j : ℚ) : ℝ))))
    (L : ℚ) (hL0 : 0 ≤ L)
    (hL : (L : ℝ) ≤ l1Norm μs + 4 * Real.sqrt k * ((del0Hat T α : ℚ) : ℝ)) :
    DeficitFacts (sP T k d R ε α β ℓ₀ n A L) (sEqs T k d α n) (vecOf (dataQ n d Y)) k μs
        (4 * Real.sqrt k * ((del0Hat T α : ℚ) : ℝ)) (sXi T d R α β n L)
        ((etaHat T α : ℚ) : ℝ) (1 / 8 - 1 / n) (sB T k d R ε α β ℓ₀ n A L Cres) ∧
      RadHyp n ((etaHat T α : ℚ) : ℝ) ((del0Hat T α : ℚ) : ℝ)
        ((nu0Q T n d (RbarQ R n d β) (del0Hat T α) : ℚ) : ℝ)
        (2 * sXi T d R α β n L / Real.sqrt k) (2 + Real.sqrt (20 + 10 * Cres))
        (sB T k d R ε α β ℓ₀ n A L Cres) := by
  obtain ⟨hk1, hkd, hd, -, -, -, -, -, -, hR2, hn⟩ := validIn_real hv
  obtain ⟨hδ0, hδs, hKψ⟩ := del0_facts hv hS
  obtain ⟨hN1, hnN, hdN, hRbN, hNδ, hν⟩ := nuBase_facts hv hS
  obtain ⟨hψB0, hψB2, hψB1⟩ := psiB_facts hv hS
  obtain ⟨hηc, hηcabs⟩ := etaC_facts hv hS
  obtain ⟨hη0, -⟩ := eta_facts hv hS
  obtain ⟨-, hYb, hμ, hμR, Xs, hres, hcor, hXs⟩ := hD
  have hRRb := Rbar_facts hv
  set P := sP T k d R ε α β ℓ₀ n A L with hP
  set ηc := etaC (sbClamp (sbarQ (etaHat T α))) with hηcdef
  set X : Fin n → Vec d := vecOf (dataQ n d Y) with hX
  set η : ℝ := ((etaHat T α : ℚ) : ℝ) with hηdef
  set δ : ℝ := ((del0Hat T α : ℚ) : ℝ) with hδdef
  set ν : ℝ := ((nu0Q T n d (RbarQ R n d β) (del0Hat T α) : ℚ) : ℝ) with hνdef
  set N := nuBase n d (RbarQ R n d β) (del0Hat T α) with hNdef
  set Rb : ℝ := ((RbarQ R n d β : ℚ) : ℝ) with hRbdef
  have hν0q : 0 < nu0Q T n d (RbarQ R n d β) (del0Hat T α) := nu0Q_pos _ _ _ _ _
  have hν0 : 0 < ν := by rw [hνdef]; exact_mod_cast hν0q
  have hk0 : 0 < k := by omega
  have hd1 : 1 ≤ d := by omega
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hRN : (R : ℝ) ≤ N := by linarith
  have hkd' : (k : ℝ) ≤ d := by exact_mod_cast hkd
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hPnuc : P.nuc = ν / 2 ^ (128 * n + 1) := by
    show ((nucQ 128 n (nu0Q T n d (RbarQ R n d β) (del0Hat T α)) : ℚ) : ℝ) = _
    rw [nucQ_cast]
  have hnuc0 : 0 ≤ P.nuc := by rw [hPnuc]; positivity
  have hslack : ∀ t : ℝ, 0 ≤ t → t ≤ n → slack P t ≤ ν := fun t _ ht =>
    slack_le_nu P hν0.le hPnuc rfl ht
  have hXb : ∀ i b, |X i b| ≤ Rb + 1 := fun i b => by
    have h1 := hYb i b
    have h2 : |((dataQ n d Y i b : ℚ) : ℝ)| ≤ Rb := by
      rw [← Rat.cast_abs]; exact Rat.cast_le.mpr h1
    show |((dataQ n d Y i b : ℚ) : ℝ)| ≤ Rb + 1
    linarith
  have hsound := hsound_volume (P := P) (μs := μs) (X := X) (Xs := Xs) (ηc := ηc)
    (by omega) hkd hnuc0 hη0 hS.Cres_nonneg hres hcor hηc (Rinf := Rb + 1) (by linarith) hXb
    hXs hμR hψB0 hψB2
  have hl1 := hl1_volume (P := P) (eqs := dkEqs n d k ηc) (X := X) hnuc0 hslack
  refine ⟨{ n_ge := by omega
            kappa_ge := by show 2 ≤ 128; norm_num
            nuc_nonneg := hnuc0
            nur_nonneg := hν0.le
            r_pos := hδ0
            k_pos := hk0
            rip := hRIP
            sparse := hμ
            radius := hL
            sound := hsound
            l1 := hl1 }, ?_⟩
  -- the error terms
  have hsqk : 1 ≤ Real.sqrt k := Real.one_le_sqrt.2 hk1'
  have hLN : (L : ℝ) ≤ 2 * N ^ 2 := by
    have h1 := l1Norm_le_sqrt_mul_norm hμ
    have hsk : Real.sqrt k ≤ N := by
      have : Real.sqrt k ≤ k := by
        rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
      linarith
    have h2 : Real.sqrt k * ‖μs‖ ≤ N * N := mul_le_mul hsk (hμR.trans hRN) (norm_nonneg _)
      (by linarith)
    have h3 : Real.sqrt k * (4 * δ) ≤ N * 1 := mul_le_mul hsk (by linarith) (by linarith)
      (by linarith)
    have e : 4 * Real.sqrt k * δ = Real.sqrt k * (4 * δ) := by ring
    nlinarith
  have hxi : 2 * sXi T d R α β n L / Real.sqrt k ≤ δ / 100 := by
    have h1 := xi_le hN1 hν0.le hν hδ0.le hNδ (by exact_mod_cast hL0) hLN hdN
    have h0 : 0 ≤ sXi T d R α β n L := by unfold sXi; positivity
    have h2 : 2 * sXi T d R α β n L / Real.sqrt k ≤ 2 * sXi T d R α β n L :=
      div_le_self (by positivity) hsqk
    exact h2.trans h1
  have hnun : ν * n ≤ δ / 100 := by
    have h1 := nu_le_lin hN1 hν0.le hν hδ0.le hNδ (p := 1) (by norm_num)
    have h2 : ν * n ≤ ν * N := mul_le_mul_of_nonneg_left hnN hν0.le
    rw [pow_one] at h1
    have : δ / 10 ^ 10 ≤ δ / 100 :=
      div_le_div_of_nonneg_left hδ0.le (by norm_num) (by norm_num)
    linarith
  exact
    { n_ge := hn
      eta_pos := hη0
      eta_le := hS.eta_le
      eta_n := hS.eta_n
      del_pos := hδ0
      nu_nonneg := hν0.le
      K1_nonneg := by positivity
      Kpsi := hKψ
      nu_n := hnun
      xik := hxi
      bound := fun t ht0 htn => by
        have hsl := hslack t ht0 htn
        have hZ := zdkPoly_le (ηc := ηc) hd1 hkd hdN hηcabs
        have hK := kmain_le (n := n) (d := d) (Rinf := Rb + 1) (R := R) hnN hdN hN1
          (by linarith) (by linarith)
        have := sErr_le P (n := n) (ηc := ηc) (Rinf := Rb + 1) (R := R) hN1 hν0.le hν hδ0.le
          hNδ hsl hZ hK hψB0 hψB1 hkd' hdN
        show _ + sErr P n ηc (Rb + 1) R (slack P t) ≤ _
        linarith }

/-- **The sampler's envelope at a valid public input**: `SamplerEnv` on `B(0, 3R)` for the deficit
of the instance, with `ε''` and factor `e^{Cp ε''}`, and the grid spacing `2 m³ γ₅ ≤ δ̄₀`. -/
theorem inst_env (hv : ValidIn T (k, d, R, ε, α, β) n) (hS : SampConds T k d R ε α β n Cres)
    (ℓ₀ : ℕ) (S : (SP Cst × List (List ℚ)) × List Bool → List ℚ)
    (coinsS : SP Cst × List (List ℚ) → ℕ) (γ₅ : SP Cst → ℚ) {Cp : ℝ} (hγ : SampGrid γ₅)
    (hlaw : SampLaw S coinsS γ₅ Cp) {Y : List (List ℚ)} (hYn : Y.length = n)
    (A : List (List ℚ)) (hA : ∀ i j, |matOf (mQ T.CA d k β) d A i j| ≤ 1) (L : ℚ) :
    SamplerEnv (mQ T.CA d k β) (γ₅ (cstOf T (k, d, R, ε, α, β) ℓ₀ n, A, L)) (3 * R)
        ((epsS T ε : ℚ) : ℝ) (Cp * ((epsS T ε : ℚ) : ℝ))
        (defScore (sP T k d R ε α β ℓ₀ n A L) (sEqs T k d α n) (vecOf (dataQ n d Y)))
        (HKMNScore.lawOf S coinsS ((cstOf T (k, d, R, ε, α, β) ℓ₀ n, A, L), Y)) ∧
      0 < γ₅ (cstOf T (k, d, R, ε, α, β) ℓ₀ n, A, L) ∧
      2 * (mQ T.CA d k β : ℝ) ^ 3 * ((γ₅ (cstOf T (k, d, R, ε, α, β) ℓ₀ n, A, L) : ℚ) : ℝ) ≤
        ((del0Hat T α : ℚ) : ℝ) := by
  set p : SP Cst := (cstOf T (k, d, R, ε, α, β) ℓ₀ n, A, L) with hpdef
  have hvP : ValidP Cst.dp p := of_decide_eq_true (valid_guard hv hS ℓ₀ A hA L)
  have hεeq : (((deficitScore Cst.dp).eps p : ℚ) : ℝ) = ((epsS T ε : ℚ) : ℝ) := by
    show (((if ValidP Cst.dp p then (Cst.dp p.1).eps else 1 / 4) : ℚ) : ℝ) = _
    rw [ite_eq_left_of_eq_true _ _ (eq_true hvP)]
    rfl
  have hρeq : (((deficitScore Cst.dp).rOut p : ℚ) : ℝ) = 3 * R := by
    show ((rOutQ Cst.dp p : ℚ) : ℝ) = _
    unfold rOutQ
    rw [ite_eq_left_of_eq_true _ _ (eq_true hvP)]
    push_cast
    rfl
  have hSeq : (deficitScore Cst.dp).score p Y =
      defScore (sP T k d R ε α β ℓ₀ n A L) (sEqs T k d α n) (vecOf (dataQ n d Y)) := by
    funext θ
    show dscore Cst.dp p Y θ = _
    unfold dscore
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hvP, hYn⟩)]
    rfl
  have henv0 := samplerEnv_of_concl (deficitScore Cst.dp) S coinsS γ₅ Cp p Y (hlaw p Y)
  obtain ⟨hγ0, hγr⟩ := hγ p
  have hrIn : (deficitScore Cst.dp).rIn p = del0Hat T α := by
    show (if ValidP Cst.dp p then (Cst.dp p.1).r else 1 / 2) = _
    rw [ite_eq_left_of_eq_true _ _ (eq_true hvP)]
    rfl
  have hγr2 : 2 * ((mQ T.CA d k β : ℕ) : ℚ) ^ 3 * γ₅ p ≤ del0Hat T α := by
    rw [← hrIn]; exact hγr
  have hγr3 := Rat.cast_le (K := ℝ) |>.mpr hγr2
  push_cast at hγr3
  exact ⟨henv0.congr hρeq hεeq (by rw [hεeq]) hSeq, hγ0, hγr3⟩

/-- **The sampler tail at a good radius**: deficit `> 6 η̂ n` with mass at most
`e^{Cp ε''} β/16`. -/
theorem inst_tail (hv : ValidIn T (k, d, R, ε, α, β) n) (hS : SampConds T k d R ε α β n Cres)
    (ℓ₀ : ℕ) {Y : List (List ℚ)} {μs : Vec d} (hD : SampData T k d R α β n Cres μs Y)
    (A : List (List ℚ)) (L : ℚ) {p : PMF (List ℚ)} {γ : ℚ} {Cp : ℝ}
    (H : DeficitFacts (sP T k d R ε α β ℓ₀ n A L) (sEqs T k d α n) (vecOf (dataQ n d Y)) k μs
        (4 * Real.sqrt k * ((del0Hat T α : ℚ) : ℝ)) (sXi T d R α β n L)
        ((etaHat T α : ℚ) : ℝ) (1 / 8 - 1 / n) (sB T k d R ε α β ℓ₀ n A L Cres))
    (HR : RadHyp n ((etaHat T α : ℚ) : ℝ) ((del0Hat T α : ℚ) : ℝ)
        ((nu0Q T n d (RbarQ R n d β) (del0Hat T α) : ℚ) : ℝ)
        (2 * sXi T d R α β n L / Real.sqrt k) (2 + Real.sqrt (20 + 10 * Cres))
        (sB T k d R ε α β ℓ₀ n A L Cres))
    (hprof : profExact (cstOf T (k, d, R, ε, α, β) ℓ₀ n) A Y L ≤
      5 / 2 * ((etaHat T α : ℚ) : ℝ) * n)
    (henv : SamplerEnv (mQ T.CA d k β) γ (3 * R) ((epsS T ε : ℚ) : ℝ) (Cp * ((epsS T ε : ℚ) : ℝ))
        (defScore (sP T k d R ε α β ℓ₀ n A L) (sEqs T k d α n) (vecOf (dataQ n d Y))) p)
    (hγ0 : 0 < γ) (hγr : 2 * (mQ T.CA d k β : ℝ) ^ 3 * (γ : ℝ) ≤ ((del0Hat T α : ℚ) : ℝ)) :
    p.toOuterMeasure {θ | ¬ defScore (sP T k d R ε α β ℓ₀ n A L) (sEqs T k d α n)
        (vecOf (dataQ n d Y)) (vecOfList (mQ T.CA d k β) θ) ≤ 6 * ((etaHat T α : ℚ) : ℝ) * n} ≤
      ENNReal.ofReal (Real.exp (Cp * ((epsS T ε : ℚ) : ℝ)) * ((β : ℝ) / 16)) := by
  obtain ⟨hk1, -, hd, hε0, -, hβ0, hβ1, -, -, hR2, hn⟩ := validIn_real hv
  obtain ⟨hδ0, hδs, -⟩ := del0_facts hv hS
  obtain ⟨hη0, -⟩ := eta_facts hv hS
  set η : ℝ := ((etaHat T α : ℚ) : ℝ) with hηdef
  set δ : ℝ := ((del0Hat T α : ℚ) : ℝ) with hδdef
  set P := sP T k d R ε α β ℓ₀ n A L with hP
  set B := sB T k d R ε α β ℓ₀ n A L Cres with hB
  set ξ := sXi T d R α β n L with hξ
  have hk0 : 0 < k := by omega
  have hnR : (64 : ℝ) ≤ n := by exact_mod_cast hn
  have hη64 := hS.eta_le
  have hρm : η + 3 * η ≤ 1 / 8 - 1 / n := by
    have : 1 / (n : ℝ) ≤ 1 / 64 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hsqk0 : 0 < Real.sqrt k := Real.sqrt_pos.2 (by exact_mod_cast hk0)
  have hPr : P.r = δ := rfl
  have hwitR : 2 * ‖μs‖ + 6 * B (3 * η * n) + 2 * (4 * Real.sqrt k * δ + ξ) / Real.sqrt k +
      P.r ≤ 3 * R := by
    have e : 2 * (4 * Real.sqrt k * δ + ξ) / Real.sqrt k = 8 * δ + 2 * ξ / Real.sqrt k := by
      field_simp
      ring
    rw [e, hPr]
    have := HR.hwit hD.norm (by linarith) (by linarith)
    linarith
  obtain ⟨E₀, hE₀, hΘ⟩ := witness_of_profile H (ρ := 3 * R) hη0 (by linarith) hρm hprof hwitR
  have hε'' : 0 < ((epsS T ε : ℚ) : ℝ) := by
    have : 0 < epsS T ε := by
      unfold epsS
      have : (0 : ℚ) < ε := by exact_mod_cast hε0
      positivity
    exact_mod_cast this
  have hm0 : 0 < mQ T.CA d k β := one_le_mQ (by omega) β
  have hη3 : 3 * η < 1 := by linarith
  have hβ16 : (0 : ℝ) < (β : ℝ) / 16 := by positivity
  have hβ16' : (β : ℝ) / 16 < 1 := by linarith
  have hT₀ : (0 : ℝ) ≤ 3 * η * n := by positivity
  have hrad : ∀ η' : ℝ, 3 * η ≤ η' → η' ≤ 1 / 64 → ∃ t' : ℝ, η' * n < t' ∧ t' ≤ n ∧
      η + t' / n ≤ 1 / 8 - 1 / n ∧ upRad P k (4 * Real.sqrt k * δ) ξ B t' ≤ 9 * η' / η * δ := by
    intro η' h3 h1
    obtain ⟨t', h1', h2', h3', h4'⟩ := HR.hrad η' h3 h1
    refine ⟨t', h1', h2', h3', ?_⟩
    rw [radius_eq_of_delta (P := P) (B := B) (ξ := ξ) hk0 hPr]
    exact h4'
  exact sampler_tail_M1 H (R := (R : ℝ)) (δ₀ := δ) (ε := ((epsS T ε : ℚ) : ℝ))
    (η := η) (β := (β : ℝ) / 16) (T₀ := 3 * η * n) (γ := γ) (rIn := δ) (η₁ := 1 / 64)
    (c := Cp * ((epsS T ε : ℚ) : ℝ)) (p := p) (E₀ := E₀)
    (hε := hε'') (hη := hη0) (hη3 := hη3) (hβ := hβ16) (hβ1 := hβ16') (hr := hPr)
    (hT₀ := hT₀) (hT₀n := le_rfl) (hwit := hE₀) (hΘ := hΘ) (hm := hm0) (hγ := hγ0)
    (hγr := hγr) (hrIn := le_rfl) (hrad := hrad) (hEM1 := hS.EM1) (hEM2 := hS.EM2) (hp := henv)

/-- **The sampler and decoding stages, for one public input.** On valid parameters with
`SampConds`, for normalized records `Y` with `SampData` (an `η̂`-corruption of `η̂`-resilient good
records, a `k`-sparse `μ⋆` with `‖μ⋆‖ ≤ R`), a sketch `A` with entries in `[-1, 1]` that is RIP
of order `2k` with constant `1/10`, and a radius `L ≥ 0` with `f(L) ≤ (5/2) η̂ n` and
`L ≤ ‖μ⋆‖₁ + 4 √k δ̄₀`: the sampler output, decoded, misses `‖· - μ⋆‖ ≤ α` with probability at
most `β/8`. -/
theorem sampler_util_core {solve : Input → Output} (hsolve : SolverCorrect solve)
    (S : (SP Cst × List (List ℚ)) × List Bool → List ℚ) (coinsS : SP Cst × List (List ℚ) → ℕ)
    (γ₅ : SP Cst → ℚ) {Cp : ℝ} (hCp : Cp ≤ T.Cp) (hγ : SampGrid γ₅)
    (hlaw : SampLaw S coinsS γ₅ Cp)
    (hv : ValidIn T (k, d, R, ε, α, β) n) (hS : SampConds T k d R ε α β n Cres) (ℓ₀ : ℕ)
    {Y : List (List ℚ)} {μs : Vec d} (hD : SampData T k d R α β n Cres μs Y)
    (A : List (List ℚ)) (hA : ∀ i j, |matOf (mQ T.CA d k β) d A i j| ≤ 1)
    (hRIP : IsRIP (2 * k) (1 / 10)
      (bpMap (fun i j => ((matOf (mQ T.CA d k β) d A i j : ℚ) : ℝ))))
    (L : ℚ) (hL0 : 0 ≤ L)
    (hprof : profExact (cstOf T (k, d, R, ε, α, β) ℓ₀ n) A Y L ≤
      5 / 2 * ((etaHat T α : ℚ) : ℝ) * n)
    (hL : (L : ℝ) ≤ l1Norm μs + 4 * Real.sqrt k * ((del0Hat T α : ℚ) : ℝ)) :
    (HKMNScore.lawOf S coinsS ((cstOf T (k, d, R, ε, α, β) ℓ₀ n, A, L), Y)).toOuterMeasure
      {θ | ¬ ‖decVec solve (cstOf T (k, d, R, ε, α, β) ℓ₀ n) d A θ - μs‖ ≤ α} ≤
      ENNReal.ofReal (β / 8) := by
  obtain ⟨-, -, -, hε0, hε1, hβ0, -, -, -, -, -⟩ := validIn_real hv
  obtain ⟨H, HR⟩ := inst_facts hv hS ℓ₀ hD A hRIP L hL0 hL
  obtain ⟨henv, hγ0, hγr⟩ := inst_env hv hS ℓ₀ S coinsS γ₅ hγ hlaw hD.len A hA L
  have htail := inst_tail hv hS ℓ₀ hD A L H HR hprof henv hγ0 hγr
  have hk0 : 0 < k := by have := hv.1; omega
  obtain ⟨t₁, ht₁, ht₁n, hρ₁, hE₁⟩ := HR.hacc
  have hsub : (HKMNScore.lawOf S coinsS ((cstOf T (k, d, R, ε, α, β) ℓ₀ n, A, L), Y)).toOuterMeasure
      {θ | ¬ ‖decVec solve (cstOf T (k, d, R, ε, α, β) ℓ₀ n) d A θ - μs‖ ≤ α} ≤
      (HKMNScore.lawOf S coinsS ((cstOf T (k, d, R, ε, α, β) ℓ₀ n, A, L), Y)).toOuterMeasure
        {θ | ¬ defScore (sP T k d R ε α β ℓ₀ n A L) (sEqs T k d α n)
          (vecOf (dataQ n d Y)) (vecOfList (mQ T.CA d k β) θ) ≤
            6 * ((etaHat T α : ℚ) : ℝ) * n} := by
    refine PMF.toOuterMeasure_mono _ fun θ hθ => ?_
    obtain ⟨-, hΘθ⟩ := henv.supp θ hθ.2
    intro hlow
    have hθR : ‖vecOfList (mQ T.CA d k β) θ‖ ≤ 3 * R := by
      rwa [mem_closedBall, dist_zero_right] at hΘθ
    have hacc := norm_sub_le_of_deficit H hlow ht₁ ht₁n hρ₁
    rw [radius_eq_of_delta (P := sP T k d R ε α β ℓ₀ n A L) (B := sB T k d R ε α β ℓ₀ n A L Cres)
      (ξ := sXi T d R α β n L) hk0 (show (sP T k d R ε α β ℓ₀ n A L).r =
        ((del0Hat T α : ℚ) : ℝ) from rfl)] at hacc
    exact hθ.1 (decVec_close hsolve hv hS ℓ₀ A hA hRIP hD.sparse hD.norm θ (hacc.trans hE₁) hθR)
  refine hsub.trans (htail.trans (ENNReal.ofReal_le_ofReal ?_))
  have h2 := exp_cp_eps_le_two hCp (by exact_mod_cast hε0.le) (by exact_mod_cast hε1)
  have hβ16 : (0 : ℝ) ≤ (β : ℝ) / 16 := by positivity
  calc Real.exp (Cp * ((epsS T ε : ℚ) : ℝ)) * ((β : ℝ) / 16) ≤ 2 * ((β : ℝ) / 16) :=
        mul_le_mul_of_nonneg_right h2 hβ16
    _ = (β : ℝ) / 8 := by ring

end Core

/-! ### `hsamp` of `alg_outBad_le_half` -/

section Hsamp

variable {T : Tune} {k d : ℕ} {R ε α β : ℚ} {n : ℕ}

/-- **The data hypotheses from the data event** (through `UtilRad.algData_facts`): for `X⋆` in
the data event at `R̄_m = RbMin` and an `η₀`-corruption `X` (`η₀ ≤ η`), the normalized records
of `π(X)` satisfy `SampData` with the resilience constant `2 C_res + 1`. -/
theorem sampData_of_event (hv : ValidIn T (k, d, R, ε, α, β) n) (hc0 : 0 < T.c)
    (hc : T.c ≤ 1 / 12) {Cres : ℝ} {μs : Vec d} (hsp : IsSparse k μs) (hμR : ‖μs‖ ≤ R)
    {Rb : ℚ} {Xs : Fin n → Vec d}
    (hXs : Xs ∈ dataEvent n k T.c α Cres μs (UtilRad.RbMin R n d β Rb)) {η₀ : ℝ}
    (hη₀ : η₀ ≤ etaOf T.c α) {X : Fin n → Vec d} (hX : IsCorruption η₀ Xs X) :
    SampData T k d R α β n (2 * Cres + 1) μs
      ((records fun i => roundRec (meshOf k (etaQ T.c α)) Rb (X i)).map
        (normRec d (meshOf k (etaQ T.c α)) (RbarQ R n d β))) := by
  obtain ⟨he, hcor, hres, -, hXrb, -, hRb0⟩ := UtilRad.algData_facts hv hc0 hc hXs hη₀ hX
  have hRb0q : 0 ≤ RbarQ R n d β := by exact_mod_cast hRb0
  refine ⟨by simp [records], fun i a => abs_dataQ_map_normRec_le n d _ hRb0q _ i a, hsp, hμR,
    _, hres, ?_, fun i a => (hXrb i a).trans (by linarith)⟩
  rw [he]
  exact hcor

/-- **`hsamp` of `alg_outBad_le_half` for the concrete algorithm.** For valid parameters with
`c ≤ 1/12` and `SampConds` (at the resilience constant `2 C_res + 1` of the records), a correct
solver, a sampler with the clauses of `HKMNScore.Concl` (`SampGrid`, `SampLaw`, `Cp ≤ C_p`), a
`k`-sparse `μ⋆` with `‖μ⋆‖ ≤ R`, `X⋆` in the data event at `R̄_m = RbMin` and an
`η₀`-corruption `X` (`η₀ ≤ η`), with `c` the constants and `Y` the normalized records of `alg` on
`((k, d, R, ε, α, β), meshOf k η̂, records (π ∘ X))`: for any set `G` of sketches whose matrices
are RIP of order `2k` with constant `1/10`, and any bad radii `B sk` outside of which
`f(L) ≤ (5/2) η̂ n` and `L ≤ ‖μ⋆‖₁ + 4 √k δ̄₀` (the conclusions 3 and 4 of
`UtilRad.util_radius`), the decoded sampler output misses `‖· - μ⋆‖ ≤ α` with probability at
most `β/8`, in the form of `hsamp`. -/
theorem utilSampler_hsamp (T : Tune) {solve : Input → Output} (hsolve : SolverCorrect solve)
    (S : (SP Cst × List (List ℚ)) × List Bool → List ℚ) (coinsS : SP Cst × List (List ℚ) → ℕ)
    (γ₅ : SP Cst → ℚ) {Cp : ℝ} (hCp : Cp ≤ T.Cp) (hγ : SampGrid γ₅)
    (hlaw : SampLaw S coinsS γ₅ Cp) {Cres : ℝ} (hv : ValidIn T (k, d, R, ε, α, β) n)
    (hc0 : 0 < T.c) (hc : T.c ≤ 1 / 12) (hS : SampConds T k d R ε α β n (2 * Cres + 1))
    {μs : Vec d} (hsp : IsSparse k μs) (hμR : ‖μs‖ ≤ R) {Rb : ℚ} {Xs : Fin n → Vec d}
    (hXs : Xs ∈ dataEvent n k T.c α Cres μs (UtilRad.RbMin R n d β Rb)) {η₀ : ℝ}
    (hη₀ : η₀ ≤ etaOf T.c α) {X : Fin n → Vec d} (hX : IsCorruption η₀ Xs X)
    (c : Cst) (hcc : c = cstOf T (k, d, R, ε, α, β) (meshOf k (etaQ T.c α)) n)
    (Y : List (List ℚ))
    (hY : Y = (records fun i => roundRec (meshOf k (etaQ T.c α)) Rb (X i)).map
      ((parts T solve S coinsS).norm c))
    (G : Set (List Bool)) (B : List Bool → Set ℚ)
    (hG : ∀ sk ∈ G, IsRIP (2 * k) (1 / 10) (bpMap (UtilRad.realMat c.dp.m d (skRows c sk))))
    (hB : ∀ sk ∈ G, ∀ L : ℚ, L ∉ B sk →
      profExact c (skRows c sk) Y L ≤ 5 / 2 * ((etaHat T α : ℚ) : ℝ) * n ∧
      (L : ℝ) ≤ l1Norm μs + 4 * Real.sqrt k * ((del0Hat T α : ℚ) : ℝ)) :
    ∀ sk ∈ G, ∀ j₁ j₂, (parts T solve S coinsS).Lhat c j₁ j₂ ∉ B sk →
      ∃ decV : List ℚ → Vec d,
        (∀ θ j, decV θ j =
          outVec d ((parts T solve S coinsS).dec c sk ((parts T solve S coinsS).Lhat c j₁ j₂) θ) j) ∧
        (HKMNScore.lawOf (parts T solve S coinsS).S (parts T solve S coinsS).coinsS
          ((c, sk, (parts T solve S coinsS).Lhat c j₁ j₂), Y)).toOuterMeasure
          {θ | ¬ ‖decV θ - μs‖ ≤ α} ≤ ENNReal.ofReal ((β : ℝ) / 8) := by
  subst hcc
  set c := cstOf T (k, d, R, ε, α, β) (meshOf k (etaQ T.c α)) n with hcdef
  intro sk hsk j₁ j₂ hL
  set L := (parts T solve S coinsS).Lhat c j₁ j₂ with hLdef
  have hD : SampData T k d R α β n (2 * Cres + 1) μs Y := by
    rw [hY]
    exact sampData_of_event hv hc0 hc hsp hμR hXs hη₀ hX
  obtain ⟨hprof, hLμ⟩ := hB sk hsk L hL
  have hA : ∀ i j, |matOf (mQ T.CA d k β) d (skRows c sk) i j| ≤ 1 :=
    fun i j => matOf_rowsOf_abs_le _ _ sk i j
  have hα0 : (0 : ℚ) ≤ α := hv.2.2.2.2.2.2.2.1.le
  have hTok : T.OK := ⟨hc0.le, by
    have := hS.Crob
    have h2 := two_le_K1 (2 * Cres + 1)
    have : (0 : ℝ) ≤ T.Crob := by linarith
    exact_mod_cast this⟩
  have hL0 : 0 ≤ L :=
    fineGridQ_nonneg (stepQ_nonneg k) (del0Hat_nonneg hTok hα0) _ _
  refine ⟨decVec solve c d (skRows c sk), fun θ j => rfl, ?_⟩
  have hguard := valid_guard hv hS (meshOf k (etaQ T.c α)) (skRows c sk) hA L
  have e : HKMNScore.lawOf (parts T solve S coinsS).S (parts T solve S coinsS).coinsS
      ((c, sk, L), Y) = HKMNScore.lawOf S coinsS ((c, skRows c sk, L), Y) :=
    guard_law_valid S coinsS hguard Y
  rw [e]
  exact sampler_util_core hsolve S coinsS γ₅ hCp hγ hlaw hv hS _ hD (skRows c sk) hA
    (hG sk hsk) L hL0 hprof hLμ

end Hsamp

end SparseMean.Assembly
