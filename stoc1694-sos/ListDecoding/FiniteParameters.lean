module

public import ListDecoding.FiniteStages

/-!
# Rational parameter selection

Integer bisection finds ceilings of roots by exact power comparisons. The
binary floor of a power bound computes the required dyadic tolerances.
-/

@[expose] public section

namespace ListDecoding

def searchNatInterval (test : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, _, upper => upper
  | fuel + 1, lower, upper =>
    if upper ≤ lower + 1 then upper
    else
      let middle := (lower + upper) / 2
      if test middle then searchNatInterval test fuel lower middle
      else searchNatInterval test fuel middle upper

theorem searchNatInterval_spec (test : ℕ → Bool) (fuel lower upper : ℕ)
    (hmono : ∀ ⦃i j⦄, i ≤ j → test i = true → test j = true)
    (hwidth : upper - lower ≤ 2 ^ fuel) (hgood : test upper = true)
    (hbad : ∀ i ≤ lower, test i = false) :
    test (searchNatInterval test fuel lower upper) = true ∧
      ∀ i < searchNatInterval test fuel lower upper, test i = false := by
  induction fuel generalizing lower upper with
  | zero =>
    rw [searchNatInterval]
    simp only [pow_zero] at hwidth
    exact ⟨hgood, fun i hi => hbad i (by omega)⟩
  | succ fuel ih =>
    rw [searchNatInterval]
    split
    · exact ⟨hgood, fun i hi => hbad i (by omega)⟩
    · dsimp only
      rw [pow_succ] at hwidth
      by_cases hm : test ((lower + upper) / 2) = true
      · rw [ite_eq_left hm]
        exact ih lower _ (by omega) hm hbad
      · rw [ite_eq_right hm]
        apply ih _ upper (by omega) hgood
        intro i hi
        cases ht : test i
        · rfl
        · exact False.elim (hm (hmono hi ht))

/-- The least natural whose prescribed power reaches the rational target. -/
def ceilPowerRoot (power : ℕ) (value : ℚ) : ℕ :=
  if value ≤ 0 then 0 else
    let upper := max 1 ⌈value⌉₊
    searchNatInterval (fun n => decide (value ≤ (n : ℚ) ^ power))
      (Nat.clog 2 upper) 0 upper

theorem ceilPowerRoot_spec {power : ℕ} (hp : 0 < power) {value : ℚ} (hv : 0 < value) :
    value ≤ (ceilPowerRoot power value : ℚ) ^ power ∧
      ∀ i < ceilPowerRoot power value, (i : ℚ) ^ power < value := by
  let upper := max 1 ⌈value⌉₊
  let test := fun (n : ℕ) => decide (value ≤ (n : ℚ) ^ power)
  have hu : 1 ≤ upper := le_max_left _ _
  have hU : (1 : ℚ) ≤ upper := by exact_mod_cast hu
  have htest : test upper = true := by
    apply decide_eq_true
    calc value ≤ (⌈value⌉₊ : ℚ) := Nat.le_ceil _
      _ ≤ (upper : ℚ) := by exact_mod_cast (le_max_right 1 ⌈value⌉₊)
      _ ≤ (upper : ℚ) ^ power := le_self_pow₀ hU hp.ne'
  have hmono : ∀ ⦃i j⦄, i ≤ j → test i = true → test j = true := by
    intro i j hij hi
    exact decide_eq_true ((of_decide_eq_true hi).trans
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hij) power))
  have hs := searchNatInterval_spec test (Nat.clog 2 upper) 0 upper hmono
    (by simpa using Nat.le_pow_clog (by decide : 1 < 2) upper) htest (by
      intro i hi
      have : i = 0 := by omega
      subst i
      simp [test, zero_pow hp.ne', not_le.mpr hv])
  rw [ceilPowerRoot, ite_eq_right (not_le.mpr hv)]
  exact ⟨of_decide_eq_true hs.1, fun i hi => lt_of_not_ge (of_decide_eq_false (hs.2 i hi))⟩

def rationalBinaryFloor (x : ℚ) : ℤ :=
  if x < 1 then -(MaxCut.clogQ x⁻¹ : ℤ) else
    let k := MaxCut.clogQ x
    if x = (2 : ℚ) ^ k then k else (k : ℤ) - 1

def rationalPowerFloor (power : ℕ) (value : ℚ) : ℚ :=
  (2 : ℚ) ^ (rationalBinaryFloor value / (power : ℤ))

def dyadicPowerUpper (power : ℕ) (value : ℚ) : ℚ :=
  let x := rationalPowerFloor power value
  if value ≤ x ^ power then x else 2 * x

def finiteModelMomentPower (p : Parameters) : ℚ :=
  (p.t : ℚ) ^ (p.t / 2) / (if p.model = .additive then 1 else p.α)

def finiteSketchRank (p : Parameters) : ℕ :=
  ceilPowerRoot p.t ((rankCoefficient p.model) ^ p.t / p.α ^ (2 * p.t - 2))

def finiteRecoveryRank (p : Parameters) : ℕ :=
  let factor : ℚ := if p.model = .additive then 324 else 784
  ceilPowerRoot p.t (factor ^ p.t / p.α ^ (4 * p.t - 4))

def finiteSketchTolerance (p : Parameters) : ℚ :=
  let k := if p.model = .additive then 2 else 4
  rationalPowerFloor p.t (min (((p.t : ℚ) / 6) ^ p.t * p.α ^ p.t / p.α ^ k)
    ((p.R ^ 2) ^ p.t))

def finiteSketchSide (C_RIP c_RIP : ℚ) (p : Parameters) (d : ℕ) : ℕ :=
  ceilPowerRoot 2 (4 * C_RIP * d * finiteRecoveryRank p + MaxCut.clogQ (16 / p.β) / c_RIP)

def finiteFarBound (p : Parameters) (n : ℕ) : ℚ :=
  p.R + (ceilPowerRoot 2 p.t : ℚ) * ceilPowerRoot p.t n

def finiteCovarianceBound (p : Parameters) : ℚ :=
  if p.model = .additive then 2
  else (ceilPowerRoot p.t ((100 * (p.t : ℚ)) ^ p.t / p.α ^ 2) : ℚ) / 100

def finiteAggregationRadius (p : Parameters) : ℚ :=
  (ceilPowerRoot p.t ((4000 * 41 : ℚ) ^ p.t * finiteModelMomentPower p / p.α) : ℚ) / 4000

/-- Public constants of the chosen rational solver and oracle implementations. -/
structure FiniteConstants where
  C_RIP : ℚ
  c_RIP : ℚ
  degreeMultiplier : ℕ
  precisionMultiplier : ℕ
  samplerConstant : ℕ
  samplerExponent : ℕ
  counterConstant : ℕ
  counterExponent : ℕ
  paddingConstant : ℕ
  paddingExponent : ℕ

/-- Allocate the public stage tapes from the chosen clocks and padding bound. -/
def chooseFiniteParameters (c : FiniteConstants) (p : Parameters) (n d T ell : ℕ) :
    FiniteStageParameters :=
  let side := finiteSketchSide c.C_RIP c.c_RIP p d
  let rank := finiteSketchRank p
  let q := min rank d
  let levels := inlierCount p.α n
  let eta := finiteSketchTolerance p
  let Rbar := finiteFarBound p n
  let order := c.degreeMultiplier * p.t
  let nu := rationalPowerFloor 1
    ((p.ε / 2 * min eta 1 / (n * d * Rbar)) ^ (c.precisionMultiplier * p.t))
  let layout : RawCertificate.Layout := ⟨n, d, p.t⟩
  let covariance := finiteCovarianceBound p
  let Xbudget := dyadicPowerUpper 1
    (((layout.size + 1 : ℕ) : ℚ) ^ (order / 2) *
      (if p.model = .additive then 16 * d * n * p.R ^ 2
       else 8 * covariance * d * n * p.R ^ 2) ^ (order / 2))
  let moments := finiteModelMomentPower p
  let score : ScoreSamplerParameters := ⟨side ^ 2, levels, p.ε / 2, 2 * p.R ^ 2 + eta, eta, nu⟩
  let m := n / T
  let blockLayout : RawCertificate.Layout := ⟨m, q, p.t⟩
  let momentBound := 3 * (2 : ℚ) ^ p.t * moments
  let blockB := 1 + m + Rbar ^ 2
  let blockRadius := (((blockLayout.size + 1 : ℕ) : ℚ) * blockB) ^ (order / 2) + 1
  let momentScale := ((q + p.t : ℕ) : ℚ) ^ (p.t / 2)
  let numAccuracy := (2 : ℚ) ^ (-((n + 20 : ℕ) : ℤ))
  let B := n * (rank : ℚ) * Rbar
  let threshold := numAccuracy / B ^ (c.precisionMultiplier * (p.t / 2))
  let slots := aggregationSlots p.α
  let categoricalWidth := MaxCut.clogQ ((↑(8 * n * n * slots) : ℚ) / (threshold * numAccuracy)) + 1
  let padding := bitBound c.paddingConstant c.paddingExponent c.paddingExponent n d p.t p.β ell
  { signsSide := side, rank, eta, Rbar, recoveryBound := 4 * p.R ^ 2
    certificate := ⟨layout, order, levels, p.R, eta, nu, Xbudget, moments,
      ((d + p.t : ℕ) : ℚ) ^ (p.t / 2) * (p.t : ℚ) ^ (p.t / 2) *
        (if p.model = .additive then 1 else ⌈p.α⁻¹⌉₊), covariance⟩
    block := ⟨blockLayout, order, inlierCount (p.α / 4) m, Rbar, momentBound,
      momentBound * momentScale, blockRadius⟩
    score
    aggregation := ⟨q, slots, finiteAggregationRadius p, p.R, p.ε / 2, p.β / 4⟩
    threshold, radialAccuracy := numAccuracy
    offsetWidth := score.offsetWidth c.samplerConstant c.samplerExponent c.counterConstant c.counterExponent
    countCalls := ⌈score.maxCalls⌉₊
    countWidth := countClock c.counterConstant c.counterExponent score.grid (score.zeta / 2)
      (score.failureBudget / (2 * score.maxCalls))
    scoreDrawWidth := padding
    sampleWidth := sampleClock c.samplerConstant c.samplerExponent score.grid
    candidateDrawWidth := categoricalWidth
    aggregationWidth := padding }

def preciseInputBlockCount (x : Input) : ℕ := x.2.2.2.1

def finiteInputParameters (c : FiniteConstants) (x : Input) : FiniteStageParameters :=
  chooseFiniteParameters c (inputParameters x) (inputRecords x).length x.1
    (preciseInputBlockCount x) (encInput x).length

/-- Concrete rational and binary implementation of Algorithm 11.57. -/
def finitePreciseProgram {ks kc : ℕ} {S C : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    (solve : SoS.Solver.Input → SoS.Solver.Output)
    (choose : Cited.DensestBallInput × List Bool → List ℚ)
    (coins : Cited.DensestBallInput → ℕ) (constants : FiniteConstants) : Program where
  run word tape := match decodeInput word with
    | none => []
    | some x => finiteStages sample count solve choose coins (finiteInputParameters constants x)
      x.1 (preciseInputBlockCount x) (inputParameters x).β (inputRecords x) tape
  coinCount x := finiteStageBudget (finiteInputParameters constants x)
    (inputRecords x).length x.1 (preciseInputBlockCount x) (inputParameters x).β

end ListDecoding
