import Solutions.KSFiniteSources
import Solutions.PolyRationalEncoding

set_option autoImplicit false

/-! Error propagation and the exact coordinate contract of the finite Box–Muller source. -/

namespace PurePrivacy1694.PolyEval

open PolyComputable PolyRational

/-- Rational form of the upward-rounded radial coordinate of a Box–Muller pair. -/
def dyadicURat (q a : ℕ) : ℚ := ((a : ℚ) + 1) / (2 : ℚ) ^ (8 * q)

/-- Rational form of the downward-rounded angular coordinate of a Box–Muller pair. -/
def dyadicVRat (q a : ℕ) : ℚ := (a : ℚ) / (2 : ℚ) ^ (8 * q)

theorem dyadicURat_cast (q : ℕ) (a : Fin (KSFinite.gridSize q)) :
    (dyadicURat q a : ℝ) = KSFinite.dyadicU q a := by
  simp [dyadicURat, KSFinite.dyadicU, KSFinite.gridSize]

theorem dyadicVRat_cast (q : ℕ) (a : Fin (KSFinite.gridSize q)) :
    (dyadicVRat q a : ℝ) = KSFinite.dyadicV q a := by
  simp [dyadicVRat, KSFinite.dyadicV, KSFinite.gridSize]

private theorem dyadicU_range (q : ℕ) (a : Fin (KSFinite.gridSize q)) :
    1 / (2 : ℝ) ^ (8 * q) ≤ KSFinite.dyadicU q a ∧ KSFinite.dyadicU q a ≤ 1 := by
  rw [← dyadicURat_cast q a]
  simp only [dyadicURat, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, Rat.cast_pow,
    Rat.cast_ofNat]
  have hp : (0 : ℝ) < (2 : ℝ) ^ (8 * q) := by positivity
  refine ⟨div_le_div_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg (a : ℕ))) hp.le, (div_le_one hp).2 ?_⟩
  exact_mod_cast (Nat.succ_le_of_lt a.isLt : (a : ℕ) + 1 ≤ 2 ^ (8 * q))

private theorem dyadicV_range (q : ℕ) (a : Fin (KSFinite.gridSize q)) :
    0 ≤ KSFinite.dyadicV q a ∧ KSFinite.dyadicV q a ≤ 1 := by
  rw [← dyadicVRat_cast q a]
  simp only [dyadicVRat, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
  refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
  exact_mod_cast (a.isLt.le : (a : ℕ) ≤ 2 ^ (8 * q))

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- The radicand has logarithmic size at most `16q` even on the smallest encoded input. -/
theorem boxMuller_radicand_range (q : ℕ) (a : Fin (KSFinite.gridSize q)) :
    0 ≤ -2 * Real.log (KSFinite.dyadicU q a) ∧
    -2 * Real.log (KSFinite.dyadicU q a) ≤ 16 * (q : ℝ) := by
  obtain ⟨hlo, hhi⟩ := dyadicU_range q a
  have hpos : 0 < KSFinite.dyadicU q a := lt_of_lt_of_le (by positivity) hlo
  refine ⟨by linarith [Real.log_nonpos hpos.le hhi], ?_⟩
  have h := Real.log_le_log (by positivity) hlo
  rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_pow] at h
  push_cast at h
  have hm := mul_le_mul_of_nonneg_left log_two_le_one (Nat.cast_nonneg (α := ℝ) q)
  nlinarith

private theorem bmRadius_le (q : ℕ) (a : Fin (KSFinite.gridSize q)) :
    KSFinite.bmRadius (KSFinite.dyadicU q a) ≤ 4 * (2 : ℝ) ^ q := by
  have hq : (q : ℝ) ≤ (2 : ℝ) ^ q := by exact_mod_cast q.lt_two_pow_self.le
  have ht : 1 ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
  unfold KSFinite.bmRadius
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [(boxMuller_radicand_range q a).2, mul_nonneg (sub_nonneg.mpr ht)
    (show 0 ≤ (2 : ℝ) ^ q by positivity)]

/-- Select the sine or cosine component of a rational angle. -/
noncomputable def trigValue (odd : Bool) (x : ℝ) : ℝ :=
  bif odd then Real.sin x else Real.cos x

private theorem trigValue_abs (odd : Bool) (x : ℝ) : |trigValue odd x| ≤ 1 := by
  cases odd
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sin_le_one _

private theorem trigValue_sub (odd : Bool) (x y : ℝ) :
    |trigValue odd x - trigValue odd y| ≤ |x - y| := by
  cases odd
  · exact Real.abs_cos_sub_cos_le _ _
  · exact Real.abs_sin_sub_sin_le _ _

private theorem sqrt_diff_of_error {u v δ : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hδ : 0 ≤ δ)
    (h : |u - v| ≤ δ ^ 2) : |√u - √v| ≤ δ := by
  have aux {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : y ≤ x)
      (he : x - y ≤ δ ^ 2) : √x - √y ≤ δ := by
    have hl : x ≤ (√y + δ) ^ 2 := by
      nlinarith [Real.sq_sqrt hy, mul_nonneg (Real.sqrt_nonneg y) hδ]
    have := (Real.sqrt_le_left (by positivity)).2 hl
    linarith
  exact abs_le.mpr ⟨by
    rcases le_or_gt u v with hvu | huv
    · linarith [aux hv hu hvu (by linarith [(abs_le.mp h).1])]
    · linarith [Real.sqrt_le_sqrt huv.le],
    by
    rcases le_or_gt v u with hvu | huv
    · exact aux hu hv hvu (abs_le.mp h).2
    · linarith [Real.sqrt_le_sqrt huv.le]⟩

/-- A guarded log approximation followed by a square-root enclosure gives
a radius center with error at most `2δ`. -/
theorem bmRadius_error {u δ : ℝ} (hu : 0 ≤ -2 * Real.log u) (hδ : 0 ≤ δ)
    (ell r : ℚ) (hlog : |(ell : ℝ) - Real.log u| ≤ δ ^ 2 / 2)
    (hsqrt : |(r : ℝ) - √(max 0 (-2 * (ell : ℝ)))| ≤ δ) :
    |(r : ℝ) - KSFinite.bmRadius u| ≤ 2 * δ := by
  have h : |max 0 (-2 * (ell : ℝ)) - -2 * Real.log u| ≤ δ ^ 2 := by
    rcases le_or_gt (-2 * (ell : ℝ)) 0 with hl | hl
    · rw [max_eq_left hl, zero_sub, abs_neg, abs_of_nonneg hu]
      linarith [(abs_le.mp hlog).2]
    · rw [max_eq_right hl.le, abs_le]
      exact ⟨by linarith [(abs_le.mp hlog).2], by linarith [(abs_le.mp hlog).1]⟩
  have hrad := sqrt_diff_of_error (le_max_left _ _) hu hδ h
  unfold KSFinite.bmRadius
  linarith [(abs_sub_le (r : ℝ) (√(max 0 (-2 * (ell : ℝ)))) (√(-2 * Real.log u))).trans
    (add_le_add hsqrt hrad)]

/-- Combine a rational enclosure of π with a trig evaluator. -/
theorem bmTrig_error (q : ℕ) (b : Fin (KSFinite.gridSize q)) (odd : Bool)
    (p t : ℚ) {δ : ℝ} (hpi : |(p : ℝ) - Real.pi| ≤ δ)
    (ht : |(t : ℝ) - trigValue odd (2 * (p : ℝ) * KSFinite.dyadicV q b)| ≤ δ) :
    |(t : ℝ) - trigValue odd (2 * Real.pi * KSFinite.dyadicV q b)| ≤ 3 * δ := by
  obtain ⟨hv0, hv1⟩ := dyadicV_range q b
  have hδ := (abs_nonneg _).trans hpi
  have harg : |2 * (p : ℝ) * KSFinite.dyadicV q b - 2 * Real.pi * KSFinite.dyadicV q b| ≤
      2 * δ := by
    rw [show 2 * (p : ℝ) * KSFinite.dyadicV q b - 2 * Real.pi * KSFinite.dyadicV q b =
      2 * ((p : ℝ) - Real.pi) * KSFinite.dyadicV q b by ring, abs_mul, abs_mul,
      abs_of_nonneg hv0, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ (2 * δ) * KSFinite.dyadicV q b :=
        mul_le_mul_of_nonneg_right (by linarith) hv0
      _ ≤ _ := mul_le_of_le_one_right (by linarith) hv1
  have htrig := (trigValue_sub odd _ _).trans harg
  linarith [(abs_sub_le (t : ℝ) _ _).trans (add_le_add ht htrig)]

private abbrev ratPair := citedCodec.prod citedCodec

/-- Multiplying two rational centers is polynomial bit work. -/
theorem poly_bmProduct : PolyComputable ratPair citedCodec (fun x => x.1 * x.2) :=
  poly_rat_mul

/-- Form the exact vector shape required by the three Box–Muller hypotheses in `FiniteSpec`. -/
noncomputable def bmApprox (q d : ℕ)
    (r : Fin (KSFinite.gridSize q) → ℚ) (c : Bool → Fin (KSFinite.gridSize q) → ℚ)
    (t : Fin (KSFinite.numPairs d) → Fin (KSFinite.gridSize q) × Fin (KSFinite.gridSize q)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i =>
    let u := t (KSFinite.pairIdx d i)
    (r u.1 : ℝ) * (c (decide ((i : ℕ) % 2 ≠ 0)) u.2 : ℝ))

private theorem bmProduct_error {r c R C T δ : ℝ} (hR : 0 ≤ R) (hRle : R ≤ 4 * T)
    (hT : 1 ≤ T) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hC : |C| ≤ 1)
    (hr : |r - R| ≤ 2 * δ) (hc : |c - C| ≤ 3 * δ) :
    |r * c - R * C| ≤ 20 * T * δ := by
  have hc' : |c| ≤ 4 := by
    have h := abs_add_le (c - C) C
    rw [sub_add_cancel] at h
    linarith
  have h1 : |(r - R) * c| ≤ 8 * δ := by
    rw [abs_mul]
    nlinarith [mul_le_mul hr hc' (abs_nonneg _) (by positivity : 0 ≤ 2 * δ)]
  have h2 : |R * (c - C)| ≤ 12 * T * δ := by
    rw [abs_mul, abs_of_nonneg hR]
    nlinarith [mul_le_mul hRle hc (abs_nonneg _) (by linarith : 0 ≤ 4 * T)]
  rw [show r * c - R * C = (r - R) * c + R * (c - C) by ring]
  have h := (abs_add_le _ _).trans (add_le_add h1 h2)
  nlinarith [mul_nonneg (sub_nonneg.mpr hT) hδ]

/-- Coordinate accuracy with half the A.31 error budget available for dyadic rounding. -/
theorem bmApprox_half_spec (q d : ℕ)
    (r : Fin (KSFinite.gridSize q) → ℚ) (c : Bool → Fin (KSFinite.gridSize q) → ℚ)
    (hr : ∀ a, |(r a : ℝ) - KSFinite.bmRadius (KSFinite.dyadicU q a)| ≤
      2 * (1 / (2 : ℝ) ^ (4 * q + 6)))
    (hc : ∀ odd b, |(c odd b : ℝ) -
      trigValue odd (2 * Real.pi * KSFinite.dyadicV q b)| ≤
      3 * (1 / (2 : ℝ) ^ (4 * q + 6))) :
    ∀ t i, |bmApprox q d r c t i - KSFinite.finiteBoxMuller q d t i| ≤
      1 / (2 : ℝ) ^ (3 * q + 1) := by
  intro t i
  let p := t (KSFinite.pairIdx d i)
  let odd := decide ((i : ℕ) % 2 ≠ 0)
  let T : ℝ := (2 : ℝ) ^ q
  let δ : ℝ := 1 / (2 : ℝ) ^ (4 * q + 6)
  have hreal : KSFinite.finiteBoxMuller q d t i =
      KSFinite.bmRadius (KSFinite.dyadicU q p.1) *
        trigValue odd (2 * Real.pi * KSFinite.dyadicV q p.2) := by
    simp only [KSFinite.finiteBoxMuller, PiLp.toLp_apply, KSFinite.pairsToVec, KSFinite.boxMuller]
    by_cases h : (i : ℕ) % 2 = 0 <;> simp [h, odd, p, trigValue]
  rw [hreal]
  change |(r p.1 : ℝ) * (c odd p.2 : ℝ) -
      KSFinite.bmRadius (KSFinite.dyadicU q p.1) *
        trigValue odd (2 * Real.pi * KSFinite.dyadicV q p.2)| ≤ _
  have hδ1 : δ ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  have e := bmProduct_error (Real.sqrt_nonneg _) (bmRadius_le q p.1)
    (show 1 ≤ T from one_le_pow₀ (by norm_num)) (show 0 ≤ δ by positivity) hδ1
    (trigValue_abs _ _) (hr p.1) (hc odd p.2)
  apply e.trans
  dsimp [δ, T]
  rw [show (4 * q + 6) = q + 3 * q + 6 by omega, pow_add, pow_add, pow_succ (2 : ℝ) (3 * q)]
  norm_num
  field_simp
  nlinarith [show (0 : ℝ) < (2 : ℝ) ^ q by positivity]

/-- Coordinate accuracy in the exact form used for `approx`, `approx₀` and `approxG`. -/
theorem bmApprox_spec (q d : ℕ)
    (r : Fin (KSFinite.gridSize q) → ℚ) (c : Bool → Fin (KSFinite.gridSize q) → ℚ)
    (hr : ∀ a, |(r a : ℝ) - KSFinite.bmRadius (KSFinite.dyadicU q a)| ≤
      2 * (1 / (2 : ℝ) ^ (4 * q + 6)))
    (hc : ∀ odd b, |(c odd b : ℝ) -
      trigValue odd (2 * Real.pi * KSFinite.dyadicV q b)| ≤
      3 * (1 / (2 : ℝ) ^ (4 * q + 6))) :
    ∀ t i, |bmApprox q d r c t i - KSFinite.finiteBoxMuller q d t i| ≤
      1 / (2 : ℝ) ^ (3 * q) := by
  intro t i
  refine (bmApprox_half_spec q d r c hr hc t i).trans ?_
  rw [pow_succ]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [show 0 < (2 : ℝ) ^ (3 * q) by positivity]

end PurePrivacy1694.PolyEval
