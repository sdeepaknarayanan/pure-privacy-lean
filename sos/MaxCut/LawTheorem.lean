module

public import MaxCut.UtilParams

@[expose] public section

/-!
# Theorem 9.1 at the level of probability laws

`law_theorem`: from the two cited hypotheses (the weighted Poincaré inequality and the random-sign
RIP statement), there is an absolute `C > 0` such that for every solver function meeting sos-lean's
specification and all parameters with `ε ≥ C r/(η³ d₀)`, the concrete algorithm
`alg solve c.par` with `coinsFn c.par` coins, for suitable numbers `c : Const`, meets items 2–4 of
`MaxCut.Theorem9_1` exactly as stated: pure `ε`-edge-privacy for `n ≥ 2`, outputs of length `n`, and
a cut of value at least `OPT - η m` with probability at least `0.99` on the graphs of the theorem.
-/

set_option autoImplicit false

open MvPolynomial SoS SoS.Solver PurePrivacy1694 PurePrivacy1694.SBMPartial
  PurePrivacy1694.SBMPartial.Grid PurePrivacy1694.SBMPartial.Cited SBM1694FiniteWalk
  PurePrivacy1694.SBM

open scoped ENNReal

namespace MaxCut

open Classical

/-- Items 2–4 of `Theorem9_1`. -/
def LawItems (A : Graph × List Bool → List Bool) (coins : ℕ → ℕ) (d₀ η τ ε : ℝ) (r : ℕ) : Prop :=
  (∀ n : ℕ, 2 ≤ n →
    Cslib.Privacy.DifferentiallyPrivate (EdgeAdjacent (n := n)) (fun G ↦ lawOf A coins ⟨n, G⟩) ε 0) ∧
  (∀ n : ℕ, 2 ≤ n → ∀ G : SimpleGraph (Fin n),
    ∀ y ∈ (lawOf A coins ⟨n, G⟩).support, y.length = n) ∧
  (∀ n : ℕ, 2 ≤ n → ∀ G : SimpleGraph (Fin n),
    d₀ ≤ 2 * (numEdges G : ℝ) / n → thresholdRank τ G ≤ r →
    ENNReal.ofReal (99 / 100) ≤ (lawOf A coins ⟨n, G⟩).toOuterMeasure
      {y | (opt G : ℝ) - η * numEdges G ≤ cutSize G (cutOf y)})

theorem toOuterMeasure_add_compl {α : Type*} (p : PMF α) (S : Set α) :
    p.toOuterMeasure S + p.toOuterMeasure Sᶜ = 1 := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add, ← PMF.tsum_coe p]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : x ∈ S
  · simp [Set.indicator_of_mem hx, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hx)]
  · simp [Set.indicator_of_notMem hx, Set.indicator_of_mem (Set.mem_compl hx)]

/-- The items, for parameters meeting `ConstOK`. -/
theorem lawItems_of_constOK (hPoincare : WeightedPoincare) {solve : Input → Output}
    (hsolve : SolverCorrect solve) {c : Const} {ε η τ d₀ A₀ D₀ c₀ : ℝ} {r : ℕ}
    (h : ConstOK c ε η τ r d₀ A₀ D₀ c₀) :
    LawItems (alg solve c.par) (coinsFn c.par) d₀ η τ ε r := by
  refine ⟨fun n hn ↦ ?_, fun n hn G y hy ↦ ?_, fun n hn G hd hrank ↦ ?_⟩
  · -- privacy
    have hn0 : 0 < n := by omega
    have hβRlog : 0 < Real.log c.βR := lt_of_lt_of_le (by
      have : (0 : ℝ) < c.e := by exact_mod_cast h.e_pos
      positivity) h.hβR.1
    have hβSlog : 0 < Real.log c.βS := lt_of_lt_of_le (by
      have : (0 : ℝ) < c.e := by exact_mod_cast h.e_pos
      positivity) h.hβS.1
    have hP := c.privOK h.e_pos hn0 h.w_pos h.hβR0 hβRlog h.hβS0 hβSlog
    have hε := c.εtot_le h.e_pos hn0 h.hβR.2 h.hβS.2
    refine Cslib.Privacy.DifferentiallyPrivate.iff_apply_le.2 fun G G' hG y ↦ ?_
    rw [lawOf_alg solve c.par hn0, lawOf_alg solve c.par hn0]
    refine (algCore_apply_le hPoincare hsolve hP hG y).trans ?_
    gcongr
    exact hε.trans h.he1
  · -- length
    have hn0 : 0 < n := by omega
    rw [lawOf_alg solve c.par hn0, PMF.support_map] at hy
    obtain ⟨l, -, rfl⟩ := hy
    show (List.ofFn _).length = n
    exact List.length_ofFn
  · -- utility
    have hn0 : 0 < n := by omega
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hm : d₀ * n / 2 ≤ numEdges G := by
      rw [le_div_iff₀ hnR] at hd; linarith
    have hm1 : 1 ≤ (numEdges G : ℝ) := by
      have : (0 : ℝ) < numEdges G := by
        have := h.hd₀; nlinarith
      have : 0 < numEdges G := by exact_mod_cast this
      exact_mod_cast this
    have hU := h.utilOK n hn0
    have hbad := algCore_utility hPoincare hsolve hU G hm hm1 (by exact_mod_cast hrank)
    rw [lawOf_alg solve c.par hn0]
    set p := (coins (coinsOf (c.par n) n)).map (algCore solve (c.par n) hn0 G)
    have hcompl : {y : List Bool | (opt G : ℝ) - η * numEdges G ≤ cutSize G (cutOf y)} =
        {y : List Bool | (cutSize G (cutOf y) : ℝ) < opt G - η * numEdges G}ᶜ := by
      ext y; simp
    rw [hcompl]
    have hsum := toOuterMeasure_add_compl p
      {y : List Bool | (cutSize G (cutOf y) : ℝ) < opt G - η * numEdges G}
    have hle : p.toOuterMeasure {y : List Bool | (cutSize G (cutOf y) : ℝ) < opt G - η * numEdges G} ≤
        ENNReal.ofReal (1 / 100) := hbad
    have hfin : p.toOuterMeasure {y : List Bool | (cutSize G (cutOf y) : ℝ) < opt G - η * numEdges G} ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    have : p.toOuterMeasure {y : List Bool | (cutSize G (cutOf y) : ℝ) < opt G - η * numEdges G}ᶜ =
        1 - p.toOuterMeasure {y : List Bool | (cutSize G (cutOf y) : ℝ) < opt G - η * numEdges G} := by
      rw [← hsum, ENNReal.add_sub_cancel_left hfin]
    rw [this]
    calc ENNReal.ofReal (99 / 100) = 1 - ENNReal.ofReal (1 / 100) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
      _ ≤ _ := tsub_le_tsub_left hle 1

/-- **Theorem 9.1 at the level of probability laws.** -/
theorem law_theorem (hPoincare : WeightedPoincare) (hRIP : RandomSignRIP) :
    ∃ C : ℝ, 0 < C ∧ ∀ solve : Input → Output, SolverCorrect solve →
      ∀ (d₀ η τ ε : ℝ) (r : ℕ), 0 < d₀ → 0 < η → η < 1 / 10 → 0 < τ → τ ≤ η / 16 → 2 ≤ r →
        C * r / (η ^ 3 * d₀) ≤ ε →
        ∃ c : Const, LawItems (alg solve c.par) (coinsFn c.par) d₀ η τ ε r := by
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
  refine ⟨c, lawItems_of_constOK (D₀ := D₀) (A₀ := A₀) (c₀ := c₀) hPoincare hsolve ?_⟩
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

end MaxCut
