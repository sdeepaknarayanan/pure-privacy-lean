import Solutions.PolyEvalBoxMuller
import Solutions.PolyEvalLogCost
import Solutions.PolyEvalRootCost
import Solutions.PolyEvalTrig

set_option autoImplicit false

/-! Polynomial bit-time Box–Muller coordinates and their exact A.31 contract. -/

namespace PurePrivacy1694.PolyEval

open PolyComputable PolyRational PolyEvalRoot PolyEvalTrig

private def bmGuard (q : ℕ) : ℕ := 4 * q + 6

/-- Rational radius center with a log precision that accounts for the square root at zero. -/
def bmRadiusRat (q a : ℕ) : ℚ :=
  let g := bmGuard q
  let ell := (logBounds (2 * g + 1) (dyadicURat q a)).1
  (sqrtRat g (max 0 (-2 * ell))).1

/-- Rational sine or cosine center with the corresponding bounded angular argument. -/
def bmTrigRat (q : ℕ) (odd : Bool) (b : ℕ) : ℚ :=
  let g := bmGuard q
  trigApprox odd (2 * piApprox g * dyadicVRat q b) 10 g

/-- The finite Box–Muller approximation on every tape and coordinate. -/
noncomputable def finiteBMApprox (q d : ℕ) :=
  bmApprox q d (fun a => bmRadiusRat q a) (fun odd b => bmTrigRat q odd b)

private theorem bmRadiusRat_error (q : ℕ) (a : Fin (KSFinite.gridSize q)) :
    |(bmRadiusRat q a : ℝ) - KSFinite.bmRadius (KSFinite.dyadicU q a)| ≤
      2 * (1 / (2 : ℝ) ^ bmGuard q) := by
  let g := bmGuard q
  let u := dyadicURat q a
  let ell := (logBounds (2 * g + 1) u).1
  let x := max 0 (-2 * ell)
  have hu : 0 < u := by unfold u dyadicURat; positivity
  have hx : 0 ≤ x := le_max_left _ _
  have e₁ := logBounds_lower_error (2 * g + 1) hu
  have p : (1 / (2 : ℝ) ^ g) ^ 2 / 2 = 1 / (2 : ℝ) ^ (2 * g + 1) := by
    rw [pow_succ (2 : ℝ) (2 * g), mul_comm 2 g, pow_mul, div_pow]
    ring
  have e₂ := sqrtRat_spec g hx
  have hsqrt : |((sqrtRat g x).1 : ℝ) - √(x : ℝ)| ≤ 1 / (2 : ℝ) ^ g := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr e₂.2.1)]
    exact (sub_le_sub_right e₂.2.2.1 _).trans_eq e₂.2.2.2
  apply bmRadius_error (boxMuller_radicand_range q a).1 (by positivity) ell
  · rw [p, ← dyadicURat_cast q a]
    exact e₁
  · simpa only [bmRadiusRat, x, g, u, ell, Rat.cast_max, Rat.cast_zero, Rat.cast_mul,
      Rat.cast_neg, Rat.cast_ofNat] using hsqrt

private theorem halfPow_le (g : ℕ) : (1 / 2 : ℝ) ^ (g + 1) ≤ 1 / (2 : ℝ) ^ g := by
  simpa only [div_pow, one_pow] using
    pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (Nat.le_succ g)

private theorem bmTrigRat_error (q : ℕ) (odd : Bool) (b : Fin (KSFinite.gridSize q)) :
    |(bmTrigRat q odd b : ℝ) - trigValue odd (2 * Real.pi * KSFinite.dyadicV q b)| ≤
      3 * (1 / (2 : ℝ) ^ bmGuard q) := by
  let g := bmGuard q
  let p := piApprox g
  let a := 2 * p * dyadicVRat q b
  have hpi := (piApprox_spec g).trans (halfPow_le g)
  have hpi1 : |(p : ℝ) - Real.pi| ≤ 1 :=
    hpi.trans ((div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num)))
  have hp : |(p : ℝ)| ≤ 5 := by
    have h := abs_add_le ((p : ℝ) - Real.pi) Real.pi
    rw [sub_add_cancel, abs_of_nonneg Real.pi_pos.le] at h
    linarith [Real.pi_le_four]
  have hv0 : 0 ≤ (dyadicVRat q b : ℝ) := by
    unfold dyadicVRat
    positivity
  have hv1 : (dyadicVRat q b : ℝ) ≤ 1 := by
    unfold dyadicVRat
    push_cast
    apply (div_le_one (by positivity)).2
    exact_mod_cast (b.isLt.le : (b : ℕ) ≤ 2 ^ (8 * q))
  have ha : |(a : ℝ)| ≤ 10 := by
    simp only [a, Rat.cast_mul, Rat.cast_ofNat, abs_mul, abs_of_nonneg hv0,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ (2 * 5) * (dyadicVRat q b : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) hv0
      _ ≤ _ := by nlinarith
  have e := (trigApprox_spec odd a 10 g ha).trans (halfPow_le g)
  apply bmTrig_error q b odd p _ hpi
  simpa only [bmTrigRat, g, p, a, Rat.cast_mul, Rat.cast_ofNat, dyadicVRat_cast, trigValue] using e

/-- The unrounded rational evaluator leaves half the A.31 error budget for rounding. -/
theorem finiteBMApprox_half_spec (q d : ℕ) :
    ∀ t i, |finiteBMApprox q d t i - KSFinite.finiteBoxMuller q d t i| ≤
      1 / (2 : ℝ) ^ (3 * q + 1) :=
  bmApprox_half_spec q d _ _ (bmRadiusRat_error q) (bmTrigRat_error q)

/-- Exact coordinate accuracy hypothesis for `approx`, `approx₀` and `approxG`. -/
theorem finiteBMApprox_spec (q d : ℕ) :
    ∀ t i, |finiteBMApprox q d t i - KSFinite.finiteBoxMuller q d t i| ≤
      1 / (2 : ℝ) ^ (3 * q) :=
  bmApprox_spec q d _ _ (bmRadiusRat_error q) (bmTrigRat_error q)

private abbrev dyadicCodec := Codec.bits.prod Codec.nat

private theorem poly_bmDyadic (up : Bool) : PolyComputable dyadicCodec citedCodec
    (fun p => bif up then dyadicURat p.1.length p.2 else dyadicVRat p.1.length p.2) := by
  have a : PolyComputable dyadicCodec citedCodec (fun p => (p.2 : ℚ)) :=
    poly_natRat.comp snd
  have one : PolyComputable dyadicCodec citedCodec (fun _ => (1 : ℚ)) := const 1
  have den : PolyComputable dyadicCodec citedCodec (fun p => (2 : ℚ) ^ (8 * p.1.length)) := by
    exact (poly_twoPowUnary.comp ((poly_precisionWord 8 0).comp fst)).congr fun p => by simp
  cases up
  · exact poly_rat_div.comp (a.pair den)
  · exact poly_rat_div.comp ((poly_rat_add.comp (a.pair one)).pair den)

/-- Bit cost of one Box–Muller radius center, uniformly in the precision. -/
theorem poly_bmRadiusRat : PolyComputable dyadicCodec citedCodec
    (fun p => bmRadiusRat p.1.length p.2) := by
  have g : PolyComputable dyadicCodec Codec.bits
      (fun p => List.replicate (bmGuard p.1.length) true) :=
    (poly_precisionWord 4 6).comp fst
  have digits := (poly_precisionWord 2 1).comp g
  have log := fst.comp (poly_logBounds.comp (digits.pair (poly_bmDyadic true)))
  have adj := poly_rat_mul.comp ((const (-2 : ℚ)).pair log)
  have radicand : PolyComputable dyadicCodec citedCodec
      (fun p => max 0 (-2 * (logBounds (2 * bmGuard p.1.length + 1) (dyadicURat p.1.length p.2)).1)) :=
    (cond (poly_rat_le.comp ((const 0).pair adj)) adj (const 0)).congr fun p => by
      simp only [List.length_replicate, cond_true]
      let r := -2 * (logBounds (2 * bmGuard p.1.length + 1) (dyadicURat p.1.length p.2)).1
      change (bif decide (0 ≤ r) then r else 0) = max 0 r
      by_cases h : 0 ≤ r
      · simp [h]
      · simp [h, max_eq_left (le_of_not_ge h)]
  exact (fst.comp (poly_sqrtRat.comp (g.pair radicand))).congr fun p => by
    simp [bmRadiusRat]

private abbrev trigCodec := Codec.bool.prod dyadicCodec

/-- Bit cost of one Box–Muller angular center, uniformly in the precision. -/
theorem poly_bmTrigRat : PolyComputable trigCodec citedCodec
    (fun p => bmTrigRat p.2.1.length p.1 p.2.2) := by
  have w : PolyComputable trigCodec Codec.bits (fun p => p.2.1) := fst.comp snd
  have g : PolyComputable trigCodec Codec.bits
      (fun p => List.replicate (bmGuard p.2.1.length) true) :=
    (poly_precisionWord 4 6).comp w
  have pi := poly_piApprox.comp g
  have v := (poly_bmDyadic false).comp
    (snd : PolyComputable trigCodec dyadicCodec Prod.snd)
  have arg := poly_rat_mul.comp ((poly_rat_mul.comp ((const (2 : ℚ)).pair pi)).pair v)
  have bound : PolyComputable trigCodec Codec.bits
      (fun _ => List.replicate 10 true) := const _
  have prep := (fst.pair arg).pair (bound.pair g)
  exact (poly_trigApprox.comp prep).congr fun p => by simp [bmTrigRat]

/-- Coordinate map on a tape pair. The Boolean selects sine when the coordinate is odd. -/
def bmCoordinateRat (q : ℕ) (odd : Bool) (u : ℕ × ℕ) : ℚ :=
  bmRadiusRat q u.1 * bmTrigRat q odd u.2

private abbrev coordinateCodec := Codec.bits.prod (Codec.bool.prod (Codec.nat.prod Codec.nat))

theorem poly_bmCoordinateRat : PolyComputable coordinateCodec citedCodec
    (fun p => bmCoordinateRat p.1.length p.2.1 p.2.2) := by
  obtain ⟨r, hr, er⟩ := poly_bmRadiusRat
  obtain ⟨t, ht, et⟩ := poly_bmTrigRat
  obtain ⟨m, hm, em⟩ := poly_rat_mul
  let radiusInput (u : List Bool) := bitPair (bitFst u) (bitFst (bitSnd (bitSnd u)))
  let angularInput (u : List Bool) :=
    bitPair (bitFst (bitSnd u)) (bitPair (bitFst u) (bitSnd (bitSnd (bitSnd u))))
  have tailPair := PolyBit.comp PolyBit.snd PolyBit.snd
  have hRadius : PolyBit radiusInput :=
    PolyBit.pair PolyBit.fst (PolyBit.comp PolyBit.fst tailPair)
  have hAngular : PolyBit angularInput :=
    PolyBit.pair (PolyBit.comp PolyBit.fst PolyBit.snd)
      (PolyBit.pair PolyBit.fst (PolyBit.comp PolyBit.snd tailPair))
  refine ⟨fun u => m (bitPair (r (radiusInput u)) (t (angularInput u))),
    PolyBit.comp hm (PolyBit.pair (PolyBit.comp hr hRadius) (PolyBit.comp ht hAngular)), ?_⟩
  intro p
  have radius := er (p.1, p.2.2.1)
  have angular := et (p.2.1, p.1, p.2.2.2)
  simp only [dyadicCodec, trigCodec, Codec.prod_encode] at radius angular
  simp only [radiusInput, angularInput, coordinateCodec, Codec.prod_encode,
    bitFst_bitPair, bitSnd_bitPair]
  rw [radius, angular]
  exact em (bmRadiusRat p.1.length p.2.2.1, bmTrigRat p.1.length p.2.1 p.2.2.2)

/-- Connect the coordinate cost to the real-valued evaluator on its finite tape. -/
theorem finiteBMApprox_coordinate (q d : ℕ)
    (t : Fin (KSFinite.numPairs d) → Fin (KSFinite.gridSize q) × Fin (KSFinite.gridSize q))
    (i : Fin d) :
    finiteBMApprox q d t i =
      (bmCoordinateRat q (decide ((i : ℕ) % 2 ≠ 0))
        ((t (KSFinite.pairIdx d i)).1, (t (KSFinite.pairIdx d i)).2) : ℝ) := by
  simp [finiteBMApprox, bmApprox, bmCoordinateRat]

end PurePrivacy1694.PolyEval
