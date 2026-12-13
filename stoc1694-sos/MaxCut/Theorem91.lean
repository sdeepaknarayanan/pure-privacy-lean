module

public import MaxCut.LawTheorem
public import MaxCut.TM.RunTime
public import SumOfSquaresSolver.Main

@[expose] public section

/-!
# Theorem 9.1

`MaxCut.theorem9_1 : WeightedPoincare → RandomSignRIP → MaxCut.Theorem9_1`.
-/

set_option autoImplicit false

open MvPolynomial SoS SoS.Solver PurePrivacy1694 PurePrivacy1694.SBMPartial
  PurePrivacy1694.SBMPartial.Grid PurePrivacy1694.SBMPartial.Cited SBM1694FiniteWalk
  PurePrivacy1694.SBM

namespace MaxCut

open Classical

/-- `law_theorem`, with the two facts about the constants that the running time needs. -/
theorem law_theorem' (hPoincare : WeightedPoincare) (hRIP : RandomSignRIP) :
    ∃ C : ℝ, 0 < C ∧ ∀ solve : Input → Output, SolverCorrect solve →
      ∀ (d₀ η τ ε : ℝ) (r : ℕ), 0 < d₀ → 0 < η → η < 1 / 10 → 0 < τ → τ ≤ η / 16 → 2 ≤ r →
        C * r / (η ^ 3 * d₀) ≤ ε →
        ∃ c : Const, LawItems (alg solve c.par) (coinsFn c.par) d₀ η τ ε r ∧ 0 < c.e ∧
          c.t = Nat.clog 2 ⌈225 * (r : ℝ) / η ^ 2⌉₊ := by
  obtain ⟨A₀, D₀, c₀, hA₀, hD₀, hc₀, hcite⟩ := hRIP (1 / 10) (by norm_num) (by norm_num)
  set Dr : ℕ := ⌈D₀⌉₊
  set K₀ : ℕ := ⌈Real.log (1000 * A₀) / c₀⌉₊
  refine ⟨Cabs Dr K₀, by unfold Cabs; positivity, fun solve hsolve d₀ η τ ε r hd hη hη1 hτ hτη hr hε ↦ ?_⟩
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hεpos : 0 < ε := lt_of_lt_of_le (by unfold Cabs; positivity) hε
  obtain ⟨e, he1, he2⟩ := exists_rat_btwn (show ε / 2 < ε by linarith)
  have hepos : (0 : ℝ) < e := by linarith
  obtain ⟨ηq, hηq1, hηq2⟩ := exists_rat_btwn (show η / 2 < η by linarith)
  obtain ⟨βR, hβR1, hβR2⟩ := exists_rat_btwn
    (show Real.exp (e / 96) < Real.exp (e / 48) from Real.exp_lt_exp.2 (by linarith))
  obtain ⟨βS, hβS1, hβS2⟩ := exists_rat_btwn
    (show Real.exp (e / 48) < Real.exp (e / 24) from Real.exp_lt_exp.2 (by linarith))
  have hβR0 : (0 : ℝ) < βR := (Real.exp_pos _).trans hβR1
  have hβS0 : (0 : ℝ) < βS := (Real.exp_pos _).trans hβS1
  let c : Const :=
    { e := e, ηq := ηq, rN := r, s' := ⌈900 * (r : ℝ) / η ^ 2⌉₊,
      t := Nat.clog 2 ⌈225 * (r : ℝ) / η ^ 2⌉₊, w := ⌈7200 / η ^ 2⌉₊,
      lp := ⌈180 * (r : ℝ) / η⌉₊, Dr := Dr, K₀ := K₀, βR := βR, βS := βS }
  refine ⟨c, lawItems_of_constOK (D₀ := D₀) (A₀ := A₀) (c₀ := c₀) hPoincare hsolve ?_,
    by exact_mod_cast hepos, rfl⟩
  refine
    { hη := hη, hη1 := hη1, hτ0 := hτ, hτ := hτη, hr := hrR, hd₀ := hd, hε := hε,
      he := he1.le, he1 := he2.le, hηq := by exact_mod_cast (show (0 : ℝ) < ηq by linarith),
      hηqη := hηq2.le, hrN := le_rfl,
      hs'lo := Nat.le_ceil _,
      hs'hi := (Nat.ceil_lt_add_one (by positivity)).le,
      ht := ?_, hw := Nat.le_ceil _, hlp := Nat.le_ceil _,
      hA₀ := hA₀, hD₀ := hD₀, hc₀ := hc₀, hDr := Nat.le_ceil _, hK₀ := Nat.le_ceil _,
      hβR0 := by exact_mod_cast hβR0, hβR := ?_, hβS0 := by exact_mod_cast hβS0, hβS := ?_,
      hRIP := hcite }
  · show 225 * (r : ℝ) / η ^ 2 ≤ ((2 ^ Nat.clog 2 ⌈225 * (r : ℝ) / η ^ 2⌉₊ : ℕ) : ℝ)
    have h1 := Nat.le_ceil (225 * (r : ℝ) / η ^ 2)
    have h2 := Nat.le_pow_clog one_lt_two ⌈225 * (r : ℝ) / η ^ 2⌉₊
    have : ((⌈225 * (r : ℝ) / η ^ 2⌉₊ : ℕ) : ℝ) ≤ ((2 ^ Nat.clog 2 ⌈225 * (r : ℝ) / η ^ 2⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast h2
    linarith
  · constructor
    · rw [Real.le_log_iff_exp_le hβR0]; exact hβR1.le
    · rw [Real.log_le_iff_le_exp hβR0]; exact hβR2.le
  · constructor
    · rw [Real.le_log_iff_exp_le hβS0]; exact hβS1.le
    · rw [Real.log_le_iff_le_exp hβS0]; exact hβS2.le

theorem two_pow_clog_le {m : ℕ} (hm : 1 ≤ m) : 2 ^ Nat.clog 2 m ≤ 2 * m := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · simp
  · have h1 := Nat.pow_pred_clog_lt_self 2 hm2
    have h2 : 0 < Nat.clog 2 m := Nat.clog_pos one_lt_two hm2
    calc 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m).pred := by
          rw [← pow_succ', Nat.add_one, Nat.succ_pred_eq_of_pos h2]
      _ ≤ 2 * m := by omega

theorem runsWithin_mono {A : Graph × List Bool → List Bool} {coins : ℕ → ℕ} {K D D' : ℕ}
    (h : RunsWithin A coins K D) (hD : D ≤ D') : RunsWithin A coins K D' := by
  refine ⟨fun m ↦ (h.1 m).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hD)), ?_⟩
  exact h.2.mono (fun a ↦ Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hD))
    (fun a ↦ Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hD))

/-- The exponent of `runsWithin_alg` is at most `c r / η²`. -/
theorem exponent_le (Ec D' Ep C : ℕ) {η : ℝ} {r : ℕ} (hη : 0 < η) (hη1 : η < 1 / 10) (hr : 2 ≤ r)
    (t : ℕ) (ht : t = Nat.clog 2 ⌈225 * (r : ℝ) / η ^ 2⌉₊) :
    ((Ec * (D' * (C * (6 + 2 * 2 ^ t + 2) * Ep + 1) + 1) : ℕ) : ℝ) ≤
      (Ec * (1000 * D' * C * Ep + D' + 1) : ℕ) * r / η ^ 2 := by
  set q : ℝ := r / η ^ 2
  have hη2 : 0 < η ^ 2 := by positivity
  have hq : 200 ≤ q := by
    have : η ^ 2 < 1 / 100 := by nlinarith
    rw [show q = r / η ^ 2 from rfl, le_div_iff₀ hη2]
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  set m := ⌈225 * (r : ℝ) / η ^ 2⌉₊
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (by
    rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)
  have hmq : (m : ℝ) ≤ 225 * q + 1 := by
    have := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 225 * (r : ℝ) / η ^ 2 by positivity)).le
    have e : 225 * (r : ℝ) / η ^ 2 = 225 * q := by simp only [q]; ring
    linarith
  have h2t : ((2 ^ t : ℕ) : ℝ) ≤ 2 * m := by
    rw [ht]; exact_mod_cast two_pow_clog_le hm1
  have hD : ((6 + 2 * 2 ^ t + 2 : ℕ) : ℝ) ≤ 1000 * q := by push_cast at h2t ⊢; nlinarith
  push_cast at hD ⊢
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have hEc : (0 : ℝ) ≤ Ec := Nat.cast_nonneg _
  have hD' : (0 : ℝ) ≤ D' := Nat.cast_nonneg _
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have hEp : (0 : ℝ) ≤ Ep := Nat.cast_nonneg _
  have e : (Ec : ℝ) * (1000 * D' * C * Ep + D' + 1) * r / η ^ 2 =
      Ec * (1000 * D' * C * Ep + D' + 1) * q := by simp only [q]; ring
  rw [e]
  have h1 : (C : ℝ) * (6 + 2 * 2 ^ t + 2) * Ep ≤ C * (1000 * q) * Ep := by gcongr
  have h2 : (D' : ℝ) * (C * (6 + 2 * 2 ^ t + 2) * Ep + 1) + 1 ≤ (1000 * D' * C * Ep + D' + 1) * q := by
    have : (D' : ℝ) * (C * (1000 * q) * Ep + 1) + 1 ≤ (1000 * D' * C * Ep + D' + 1) * q := by nlinarith
    nlinarith
  calc (Ec : ℝ) * (D' * (C * (6 + 2 * 2 ^ t + 2) * Ep + 1) + 1)
      ≤ Ec * ((1000 * D' * C * Ep + D' + 1) * q) := by gcongr
    _ = _ := by ring

/-- **Theorem 9.1** (private MaxCut on graphs of low threshold rank), from two cited results.

**Cited hypotheses** (propositions passed as arguments, defined in `Solutions/SBMPartialCited.lean`):
* `hPoincare : WeightedPoincare`: the weighted Poincaré inequality on convex domains with
  log-concave weights, Ferone–Nitsch–Trombetti, Theorem 1.1 with `p = 2`
  (<https://arxiv.org/pdf/1207.0680v2>). It gives the mixing of the certified grid walk.
* `hRIP : RandomSignRIP`: the restricted isometry of random sign maps on low-rank symmetric
  matrices, Candès–Plan, Theorem 2.3 and the Rademacher case after (2.3)
  (<https://arxiv.org/pdf/1001.0339>); paper Fact 6.22. It gives the sketch's distortion.

The sum-of-squares solver is not a hypothesis: sos-lean's `SoS.Solver.exists_solver_quadratic`
provides a function `solve` with a proof of correctness and a multitape Turing machine computing it
within its polynomial time bound.

**The algorithm and its deviations from Algorithm 9.8** (`mc:algorithm` in
`sections/max_cut/main_new.tex`). The algorithm is `alg solve c.par` (`MaxCut/Algorithm.lean`), with
`coinsFn c.par` coins, for constants `c : Const` chosen from `(d₀, η, τ, ε, r)` and the RIP constants
(`law_theorem'`), with rationals `e ∈ (ε/2, ε)` and `ηq ∈ (η/2, η)`. Everything is exact rational
arithmetic on fair coins; each random choice of a rational law is a dyadic draw from a fixed number of
coins, whose law is within a multiplicative factor of the exact one (`Envelope`). The parameters use
`r` where the paper uses `r_n = min(r, n)`. The paper's internal accuracy and budget are
`α ∈ (η/2, η]` and `ε̂ ∈ (ε/2, ε]` (`mc:rational-choices`); `ηq` and `e` play these roles here.
1. *Degree weights.* Each `zᵢ ∈ {0, …, n - 1}` is drawn with probability proportional to
   `β_R^{-|dᵢ - zᵢ|}`, rational base with `log β_R ∈ [e/96, e/48]`, dyadically from `q_R` coins. The
   weights entering the sketch, decoder and rounding are `bᵢ = ⌊√(zᵢ q²)⌋ / q`, `q = 3 n² w`, so
   `bᵢ² ≈ zᵢ`, and `bᵢ = 0` when `zᵢ = 0`.
   (Algorithm 9.8, `mc:ideal-degrees`: rate `ε_D/8 = ε̂/32`, `wᵢ = zᵢ`, or `¼ min(1, ε_D⁻²)` when
   `zᵢ = 0`, and `S = diag(√wᵢ)`.)
2. *Public map.* `k = s²` with `s = ⌊√X⌋ + 1`, `X = ⌈D_RIP⌉ · n · 4s' + K₀`, `s' ≥ 900 r/η²`, entries
   `±1/s = ±1/√k`, RIP at rank `min(4s', n)` with constant `1/10` from the cited Candès–Plan statement.
   (Algorithm 9.8: `k = ⌈C₀ n s⌉` with `s = ⌈900 r_n/α²⌉`, entries `±1/√k`, RIP at rank `4s`.)
3. *Private sketch.* The score is the value of the degree-`D` sum-of-squares relaxation,
   `D = 6 + 2·2^t`, of the cut objective minus the squared penalty `∑ₗ (l_p (pₗ - vₗ))²` with
   `l_p ≥ 180 r/η`, on the box of radius `R = n³`, at inverse temperature `λ = e/8`. It is certified
   at each grid point by one solver call (an interval `[lo, hi]`, repair weight `θ₁`). The sketch is
   drawn by a certified Metropolis walk on a grid of mesh `2R/M`, with transition probabilities
   bounded below by Taylor polynomials of `exp` and rounded to dyadic tables, run for `walkSteps`
   steps. (Algorithm 9.8: exact sampling from `mc:ideal-density` with `λ = ε̂/8`, penalty `L ‖·‖₂`,
   `L = n²`, box `[-n⁴, n⁴]^k`, relaxation degree `2t = 2(ℓ + 1)`.)
4. *Public decoding.* One solver call on the decoder problem at the walk's endpoint, followed by the
   repair `(1 - θ₂) T + θ₂ 1_∅`; the uniform table if the solver reports infeasibility.
   (Algorithm 9.8: an exact minimizer `mc:decoder-ideal` over degree-`2t` pseudoexpectations.)
5. *Public rounding.* `16` independent runs of weighted propagation rounding. Each draws a depth
   `h` uniformly from `{0, …, 2^t - 1}`, `2^t ≥ 225 r/η²`, conditions `h` times on a seed `j` drawn
   with probability `bⱼ² / ∑ᵢ bᵢ²` and a sign from the conditional pseudoexpectation, and draws the
   cut from the one-variable marginals; all draws dyadic.
   (Algorithm 9.8: `J = 10` runs of Algorithm 9.6, depth uniform in `{0, …, ℓ - 1}`,
   `ℓ = ⌈256 r_n/α²⌉`, seeds with probability `wⱼ/W`, exact draws.)
6. *Private selection.* Index `j` drawn with probability proportional to `β_S^{c_G(x⁽ʲ⁾)}`, rational
   base with `log β_S ∈ [e/48, e/24]`, dyadically from `q_S` coins.
   (Algorithm 9.8: probability proportional to `e^{ε_S c_G(x⁽ʲ⁾)/4}`, `ε_S = ε̂/4`.)

**Running time.** One multitape machine computes `alg solve c.par` on coin strings of length
`coinsFn |x|`: it pads its input with `2^{νF}` in unary and runs one uniform polynomial-time
algorithm (`MaxCut/TM/Uniform.lean`), whose solver calls are cut off at the pad
(`MaxCut/TM/PadSolve.lean`). The exponent is `Ec (D' (C (D + 2) Ep + 1) + 1)` with absolute
`Ec, D', Ep, C` (`runsWithin_alg`), at most `c r / η²` (`exponent_le`). -/
theorem theorem9_1 (hPoincare : WeightedPoincare) (hRIP : RandomSignRIP) : MaxCut.Theorem9_1 := by
  obtain ⟨C₀, solve, hcomp, hcorrect⟩ := exists_solver_quadratic
  obtain ⟨Ec, D', Ep, C, hEc, hrun⟩ := TM.runsWithin_alg solve C₀ hcomp
  obtain ⟨Claw, hClaw, hlaw⟩ := law_theorem' hPoincare hRIP
  have hsolve : SolverCorrect solve := hcorrect
  refine ⟨Claw, (Ec * (1000 * D' * C * Ep + D' + 1) : ℕ), hClaw,
    Nat.cast_pos.2 (Nat.mul_pos hEc (by omega)),
    fun d₀ η τ ε r hd hη hη1 hτ hτη hr hε ↦ ?_⟩
  obtain ⟨c, hitems, he, ht⟩ := hlaw solve hsolve d₀ η τ ε r hd hη hη1 hτ hτη hr hε
  obtain ⟨K, hK⟩ := hrun c (by exact_mod_cast he)
  refine ⟨alg solve c.par, coinsFn c.par, K, runsWithin_mono hK ?_, hitems.1, hitems.2.1, hitems.2.2⟩
  have h := exponent_le Ec D' Ep C hη hη1 hr c.t ht
  have hD : c.D + 2 = 6 + 2 * 2 ^ c.t + 2 := rfl
  rw [hD]
  have h' := h.trans (Nat.le_ceil _)
  exact_mod_cast h'

end MaxCut
