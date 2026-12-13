import Solutions.PolyEvalDyadic
import Solutions.PolyEvalExp
import Solutions.PolyEvalRootBridges
import Solutions.PolyEvalCoinArithmetic
import Solutions.PolyEvalRealBridge

set_option autoImplicit false

/-! Rational computations and accuracy statements for the A.30 coin fields. -/

namespace PurePrivacy1694.PolyEval

open KSA37 PolyEvalRoot MeasureTheory

private def coinWord (k : ℕ) : List Bool := List.replicate (8 * k) false

private theorem grid_error_le (k : ℕ) : 1 / (2 : ℝ) ^ (8 * k) ≤ 1 / (2 : ℝ) ^ k := by
  simpa only [div_pow, one_pow] using
    pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      (show k ≤ 8 * k by omega)

/-- A bounded exponential evaluation followed by rounding on the specified coin grid. -/
def acceptanceNum (b : List Bool) (L L' : ℚ) : ℕ :=
  nearCoinNum b (clippedExp (b.length + 1) (L' - L))

/-- Real arity and dyadic grid of the acceptance field in `FiniteSpec` and `DyadicData`. -/
noncomputable def acceptanceEval (k : ℕ) : ℝ → ℝ → ℝ :=
  accExtension k fun L L' => dyadicProb (8 * k) (acceptanceNum (coinWord k) L L')

theorem acceptanceEval_cast (k : ℕ) (L L' : ℚ) :
    acceptanceEval k L L' = dyadicProb (8 * k) (acceptanceNum (coinWord k) L L') :=
  accExtension_cast _ _ _ _

theorem acceptanceEval_spec (k : ℕ) :
    ∀ L L', |min 1 (Real.exp (L' - L)) - acceptanceEval k L L'| ≤ 2 * (1 / (2 : ℝ) ^ k) := by
  apply accExtension_spec
  intro L L'
  have hp : min 1 (Real.exp ((L' : ℝ) - (L : ℝ))) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (Real.exp_pos _).le, min_le_left _ _⟩
  have hcenter : |(clippedExp ((coinWord k).length + 1) (L' - L) : ℝ) -
      min 1 (Real.exp ((L' : ℝ) - (L : ℝ)))| ≤ 1 / (2 : ℝ) ^ ((coinWord k).length + 1) := by
    rw [abs_sub_comm]
    simpa only [Rat.cast_sub] using clippedExp_error ((coinWord k).length + 1) (L' - L)
  have hr := dyadicProb_nearCoinNum_spec (coinWord k) _ hp hcenter
  rw [abs_sub_comm] at hr
  have he : |min 1 (Real.exp ((L' : ℝ) - (L : ℝ))) -
      dyadicProb (8 * k) (acceptanceNum (coinWord k) L L')| ≤ 1 / (2 : ℝ) ^ (8 * k) := by
    simpa only [coinWord, List.length_replicate, acceptanceNum] using hr
  have h0 : 0 ≤ 1 / (2 : ℝ) ^ k := by positivity
  exact (he.trans (grid_error_le k)).trans (by linarith)

/-- A rounding-coefficient approximation with guaranteed absolute error even
when the ratio `x / M` has large magnitude. -/
def roundingArgument (k n : ℕ) (M x : ℚ) : ℚ :=
  let z := x / M
  let r := (sqrtRat k ((n : ℚ) * z ^ 2)).1
  if z < 0 then -r else r

private theorem roundingArgument_error (k n : ℕ) (M x : ℚ) :
    |(roundingArgument k n M x : ℝ) - √(n : ℝ) * (x : ℝ) / (M : ℝ)| ≤
      1 / (2 : ℝ) ^ k := by
  let z := x / M
  let u := (n : ℚ) * z ^ 2
  let r := (sqrtRat k u).1
  have hs := sqrtRat_spec k (x := u) (by positivity)
  have he : |(r : ℝ) - √(u : ℝ)| ≤ 1 / (2 : ℝ) ^ k := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2.1)]
    exact (sub_le_sub_right hs.2.2.1 _).trans_eq hs.2.2.2
  have hu : √(u : ℝ) = √(n : ℝ) * |(z : ℝ)| := by
    simp only [u, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, Real.sqrt_mul (Nat.cast_nonneg n),
      Real.sqrt_sq_eq_abs]
  have hz : (z : ℝ) = (x : ℝ) / (M : ℝ) := Rat.cast_div _ _
  change |((if z < 0 then -r else r : ℚ) : ℝ) - √(n : ℝ) * (x : ℝ) / (M : ℝ)| ≤ _
  rw [hu] at he
  rw [mul_div_assoc, ← hz]
  by_cases h : z < 0
  · have h' : (z : ℝ) ≤ 0 := by exact_mod_cast h.le
    rw [abs_of_nonpos h', mul_neg] at he
    rw [if_pos h, Rat.cast_neg, show -(r : ℝ) - √(n : ℝ) * (z : ℝ) =
      -((r : ℝ) + √(n : ℝ) * (z : ℝ)) by ring, abs_neg]
    simpa only [sub_neg_eq_add] using he
  · have h' : 0 ≤ (z : ℝ) := by exact_mod_cast le_of_not_gt h
    rw [abs_of_nonneg h'] at he
    simpa only [if_neg h] using he

/-- The rational probability center before dyadic rounding. -/
def roundingProbability (k n : ℕ) (M x : ℚ) : ℚ :=
  roundingCenter (roundingArgument k n M x, 1, 1)

private theorem roundingProbability_error (k n : ℕ) (M x : ℚ) :
    |(roundingProbability k n M x : ℝ) -
      (1 + KS1694Rounding.clip (√(n : ℝ) * (x : ℝ) / M)) / 2| ≤ 1 / (2 : ℝ) ^ k := by
  simp only [roundingProbability, roundingCenter, mul_one, div_one, Rat.cast_div, Rat.cast_add,
    Rat.cast_one, Rat.cast_ofNat, Rat.cast_max, Rat.cast_min, Rat.cast_neg]
  change |(1 + KS1694Rounding.clip (roundingArgument k n M x : ℝ)) / 2 -
    (1 + KS1694Rounding.clip (√(n : ℝ) * (x : ℝ) / M)) / 2| ≤ _
  rw [← sub_div, add_sub_add_left_eq_sub, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
  have h := (KSWalkSim.clip_sub_le _ _).trans (roundingArgument_error k n M x)
  have hpos : 0 ≤ 1 / (2 : ℝ) ^ k := by positivity
  linarith [div_le_div_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2)]

/-- Numerator of the executable rounding coin at one encoded rational coordinate. -/
def roundingNum (b : List Bool) (n : ℕ) (M x : ℚ) : ℕ :=
  nearCoinNum b (roundingProbability (b.length + 1) n M x)

/-- The rounding evaluator supplied to the real coordinate interface. -/
noncomputable def roundingEval {n : ℕ} (k : ℕ) (M : ℚ) (y : Cited.E n) (i : Fin n) : ℝ :=
  roundingExtension k M
    (fun x => dyadicProb (8 * k) (roundingNum (coinWord k) n M x)) y i

theorem roundingEval_cast {n : ℕ} (k : ℕ) (M x : ℚ) (y : Cited.E n) (i : Fin n)
    (hx : (x : ℝ) = y i) :
    roundingEval k M y i = dyadicProb (8 * k) (roundingNum (coinWord k) n M x) :=
  roundingExtension_cast _ _ _ _ _ _ hx

theorem measurable_roundingEval {n : ℕ} (k : ℕ) (M : ℚ) :
    Measurable (roundingEval (n := n) k M) :=
  measurable_roundingExtension _ _ _

theorem roundingEval_spec {n : ℕ} (k : ℕ) (M : ℚ) :
    ∀ (y : Cited.E n) (i : Fin n),
      |KSWalkSim.roundProb (M : ℝ) y i - roundingEval k M y i| ≤ 1 / (2 : ℝ) ^ k := by
  apply roundingExtension_spec
  intro x
  let p := (1 + KS1694Rounding.clip (√(n : ℝ) * (x : ℝ) / M)) / 2
  have hclip : KS1694Rounding.clip (√(n : ℝ) * (x : ℝ) / M) ∈ Set.Icc (-1 : ℝ) 1 := by
    unfold KS1694Rounding.clip
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [p]; linarith [hclip.1],
    by dsimp [p]; linarith [hclip.2]⟩
  have hr := dyadicProb_nearCoinNum_spec (coinWord k) _ hp
    (roundingProbability_error ((coinWord k).length + 1) n M x)
  rw [abs_sub_comm] at hr
  have he : |p - dyadicProb (8 * k) (roundingNum (coinWord k) n M x)| ≤ 1 / (2 : ℝ) ^ (8 * k) := by
    simpa only [roundingNum, coinWord, List.length_replicate] using hr
  exact he.trans (grid_error_le k)

/-- Round an approximate extension-branch probability to meet the `numV` field. -/
theorem extensionCoin_spec {n : ℕ} {Sk Tp : Type} (I : A37Inputs n Sk Tp)
    (b : List Bool) (p : ℚ → ℚ)
    (hp : ∀ t : ℚ, 0 ≤ t →
      |(p t : ℝ) - weight I.R2 I.s t| ≤ 1 / (2 : ℝ) ^ (b.length + 1)) :
    ∀ t : ℚ, 0 ≤ t →
      |dyadicProb b.length (nearCoinNum b (p t)) - weight I.R2 I.s t| ≤
        1 / (2 : ℝ) ^ b.length := by
  intro t ht
  exact dyadicProb_nearCoinNum_spec b (p t)
    ⟨weight_nonneg _ _ _ I.one_le_R2 I.s_nonneg (by exact_mod_cast ht),
      weight_le_one _ _ _ I.one_le_R2⟩ (hp t ht)

/-- Round an approximate inner repair probability to meet the `numL` field. -/
theorem repairCoin_spec {n : ℕ} {Sk Tp : Type} (I : A37Inputs n Sk Tp)
    (b : List Bool) (p : ℚ) (hp : |(p : ℝ) - I.lamIn| ≤ 1 / (2 : ℝ) ^ (b.length + 1)) :
    |dyadicProb b.length (nearCoinNum b p) - I.lamIn| ≤ 1 / (2 : ℝ) ^ b.length :=
  dyadicProb_nearCoinNum_spec b p ⟨I.lamIn_mem.1, I.lamIn_mem.2⟩ hp

/-- Round an approximate reference mixture probability to meet the `numR` field. -/
theorem referenceCoin_spec {n : ℕ} {Sk Tp : Type} (I : A37Inputs n Sk Tp)
    (b : List Bool) (p : ℚ) (hp : |(p : ℝ) - I.rhoComp| ≤ 1 / (2 : ℝ) ^ (b.length + 1)) :
    |dyadicProb b.length (nearCoinNum b p) - I.rhoComp| ≤ 1 / (2 : ℝ) ^ b.length :=
  dyadicProb_nearCoinNum_spec b p I.rhoComp_mem hp

end PurePrivacy1694.PolyEval
