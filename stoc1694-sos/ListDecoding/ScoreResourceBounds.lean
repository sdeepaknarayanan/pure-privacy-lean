module

public import ListDecoding.ScoreDrawWidth
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial

/-! Polynomial size bounds for the public A.69 schedule and oracle words. -/

@[expose] public section

namespace ListDecoding

open Turing.MultiTapeTM

/-- The binary framed size of a rational in the executable codec. -/
abbrev scoreRatBits (x : ℚ) : ℕ := (encRat x).length

theorem scoreClogQ_le_ratBits (x : ℚ) : MaxCut.clogQ x ≤ scoreRatBits x := by
  unfold MaxCut.clogQ
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2
  apply Nat.ceil_le.2
  have hx : x ≤ (x.num.natAbs : ℚ) := by
    by_cases h : 0 ≤ x
    · have hnum := Rat.num_nonneg.mpr h
      have he : (x.num.natAbs : ℚ) = (x.num : ℚ) := by
        simpa only [Int.cast_natCast] using
          congrArg (fun z : ℤ => (z : ℚ)) (Int.natAbs_of_nonneg hnum)
      rw [he]
      calc
        x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
        _ ≤ (x.num : ℚ) := (div_le_iff₀ (by positivity)).2
          (le_mul_of_one_le_right (by exact_mod_cast hnum) (by exact_mod_cast x.den_pos))
    · exact (le_of_not_ge h).trans (Nat.cast_nonneg _)
  have hp := natAbs_num_lt_two_pow_length_encRat x
  exact hx.trans (by exact_mod_cast hp.le)

theorem scoreRatBits_natCast_le (n : ℕ) : scoreRatBits (n : ℚ) ≤ 2 * n + 4 := by
  change (encRat (n : ℚ)).length ≤ 2 * n + 4
  rw [length_encRat]
  simp only [Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast, Nat.size_one]
  have hs := Nat.size_le.2 (Nat.lt_two_pow_self (n := n))
  omega

theorem scoreRatBits_pow_le (x : ℚ) (n : ℕ) :
    scoreRatBits (x ^ n) ≤ 6 + n * scoreRatBits x := by
  induction n with
  | zero => rw [pow_zero, Nat.zero_mul, Nat.add_zero]; decide
  | succ n ih =>
    rw [pow_succ]
    have h := (length_encRat_mul_le (x ^ n) x).trans
      (Nat.add_le_add_right ih (scoreRatBits x))
    simpa only [Nat.succ_mul, Nat.add_assoc] using h

theorem scoreRatBits_dyadic_le (j : ℤ) :
    scoreRatBits ((2 : ℚ) ^ j) ≤ 2 * (6 + j.natAbs * scoreRatBits 2) := by
  cases j with
  | ofNat n =>
    change scoreRatBits ((2 : ℚ) ^ (n : ℤ)) ≤ 2 * (6 + (n : ℤ).natAbs * scoreRatBits 2)
    rw [zpow_natCast, Int.natAbs_natCast]
    exact (scoreRatBits_pow_le 2 n).trans (by omega)
  | negSucc n =>
    change scoreRatBits ((2 : ℚ) ^ (-((n + 1 : ℕ) : ℤ))) ≤ 2 * (6 + (n + 1) * scoreRatBits 2)
    rw [zpow_neg, zpow_natCast]
    exact (length_encRat_inv_le _).trans (Nat.mul_le_mul_left 2 (scoreRatBits_pow_le 2 (n + 1)))

section Growth

variable {A : Type*} {size : A → ℕ}

abbrev RatBits (size : A → ℕ) (f : A → ℚ) : Prop :=
  PolyBounded size (fun a => scoreRatBits (f a))

theorem rat_const (q : ℚ) : RatBits size (fun _ => q) := PolyBounded.const _

theorem rat_nat {n : A → ℕ} (h : PolyBounded size n) :
    RatBits size (fun a => (n a : ℚ)) :=
  ((PolyBounded.const (size := size) 2).mul h |>.add (PolyBounded.const 4)).mono
    fun _ => scoreRatBits_natCast_le _

theorem rat_mul {f g : A → ℚ} (hf : RatBits size f) (hg : RatBits size g) :
    RatBits size (fun a => f a * g a) :=
  (hf.add hg).mono fun _ => length_encRat_mul_le _ _

theorem rat_add {f g : A → ℚ} (hf : RatBits size f) (hg : RatBits size g) :
    RatBits size (fun a => f a + g a) :=
  ((PolyBounded.const 3).mul (hf.add hg)).mono fun _ => length_encRat_add_le _ _

theorem rat_div {f g : A → ℚ} (hf : RatBits size f) (hg : RatBits size g) :
    RatBits size (fun a => f a / g a) :=
  (hf.add ((PolyBounded.const 2).mul hg)).mono fun _ => length_encRat_div_le _ _

theorem rat_inv {f : A → ℚ} (hf : RatBits size f) :
    RatBits size (fun a => (f a)⁻¹) :=
  ((PolyBounded.const 2).mul hf).mono fun _ => length_encRat_inv_le _

theorem rat_min {f g : A → ℚ} (hf : RatBits size f) (hg : RatBits size g) :
    RatBits size (fun a => min (f a) (g a)) :=
  (hf.add hg).mono fun a => by
    change scoreRatBits (min (f a) (g a)) ≤ scoreRatBits (f a) + scoreRatBits (g a)
    by_cases h : f a ≤ g a
    · rw [min_eq_left h]; omega
    · rw [min_eq_right (le_of_not_ge h)]; omega

theorem rat_pow {f : A → ℚ} (hf : RatBits size f) {n : A → ℕ} (hn : PolyBounded size n) :
    RatBits size (fun a => f a ^ n a) :=
  ((PolyBounded.const 6).add (hn.mul hf)).mono fun _ => scoreRatBits_pow_le _ _

theorem rat_clog {f : A → ℚ} (hf : RatBits size f) :
    PolyBounded size (fun a => MaxCut.clogQ (f a)) := hf.mono fun _ => scoreClogQ_le_ratBits _

end Growth

/-- Bounds for the total offset and count blocks, one sample call, and the draw precision.
The inverse count tolerance is a magnitude bound because the imported count clock charges it
in unary. All other rational magnitudes enter the proof through encoded sizes. -/
theorem scorePublicResourceBounds {A : Type*} (size : A → ℕ) (p : A → ScoreSamplerParameters)
    (Cs cs Cc cc : ℕ)
    (hDim : PolyBounded size (fun a => (p a).dimension))
    (hLevels : PolyBounded size (fun a => (p a).levels))
    (hEpsilonBits : PolyBounded size (fun a => scoreRatBits (p a).epsilon))
    (hRadiusBits : PolyBounded size (fun a => scoreRatBits (p a).radius))
    (hToleranceBits : PolyBounded size (fun a => scoreRatBits (p a).tolerance))
    (hValid : ∀ a, 0 < (p a).dimension ∧ 0 < (p a).epsilon ∧ (p a).epsilon ≤ 1 ∧
      1 ≤ (p a).radius ∧ 0 < (p a).tolerance) :
    PolyBounded size (fun a => scoreSufficientDrawWidth (p a)) ∧
    (PolyBounded size (fun a => ⌈1 / ((p a).zeta / 2)⌉₊) →
    PolyBounded size (fun a =>
      let s := p a
      s.levels * s.offsetWidth Cs cs Cc cc +
        ⌈s.maxCalls⌉₊ * countClock Cc cc s.grid (s.zeta / 2) (s.failureBudget / (2 * s.maxCalls)) +
        sampleClock Cs cs s.grid + scoreSufficientDrawWidth s)) := by
  let ζ (a : A) := (p a).zeta
  let temp (a : A) := (p a).lambda
  let grid (a : A) := (p a).grid
  have hζ : RatBits size ζ := rat_div hEpsilonBits (rat_const 32)
  have hTemp : RatBits size temp := rat_div hEpsilonBits (rat_const 4)
  have hLevelsR := rat_nat hLevels
  have hr : RatBits size (fun a => (grid a).innerRadius) :=
    rat_div (rat_min hToleranceBits (rat_const 1)) (rat_const 4)
  have hOuter : RatBits size (fun a => (grid a).outerRadius) :=
    rat_add (rat_mul (rat_const 2) hRadiusBits) (rat_const 2)
  let L (a : A) := MaxCut.clogQ ((grid a).outerRadius / (grid a).innerRadius)
  have hL : PolyBounded size L := rat_clog (rat_div hOuter hr)
  have hDimR := rat_nat hDim
  have hDim100 := rat_pow hDimR (PolyBounded.const (size := size) 100)
  let j (a : A) := MaxCut.clogQ (2 * ((p a).dimension : ℚ) ^ 100 * (L a : ℚ) / ζ a)
  have hj : PolyBounded size j := rat_clog
    (rat_div (rat_mul (rat_mul (rat_const 2) hDim100) (rat_nat hL)) hζ)
  have hGamma : RatBits size (fun a => (grid a).meshAccuracy) :=
    rat_inv (rat_pow (rat_const 2) hj)
  have hSize : PolyBounded size (fun a => samplerSize (grid a)) := by
    unfold samplerSize
    exact (((PolyBounded.const 1).add hDim).add hL).add (rat_clog (rat_div (rat_const 1) hGamma))
  have hMesh : RatBits size (fun a => (grid a).mesh) :=
    rat_div (rat_mul hr hGamma) (rat_pow hDimR (PolyBounded.const (size := size) 3))
  have hGridWord : PolyBounded size (fun a => (Cited.hkmnGridBits (grid a)).length) := by
    apply (((PolyBounded.const (size := size) 2).mul (((hDim.add hr).add hOuter).add hGamma)).add
      (PolyBounded.const 4)).mono
    intro a
    change (encPair encNat (encList encRat) ((grid a).dimension,
      [(grid a).innerRadius, (grid a).outerRadius, (grid a).meshAccuracy])).length ≤ _
    rw [length_encPair, length_encList]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hd : (encNat (grid a).dimension).length ≤ (p a).dimension := by
      change (grid a).dimension.bits.length ≤ (p a).dimension
      rw [Nat.size_eq_bits_len]
      exact Nat.size_le.2 Nat.lt_two_pow_self
    simp only [scoreRatBits]
    omega
  have hSample : PolyBounded size (fun a => sampleClock Cs cs (grid a)) :=
    (PolyBounded.const Cs).mul ((hSize.add hGridWord).pow cs)
  have hMaxCalls : RatBits size (fun a => (p a).maxCalls) :=
    rat_add (rat_const 1) (rat_mul hLevelsR
      (rat_add (rat_mul (rat_const 8) (rat_add hLevelsR (rat_div (rat_const 1) hTemp))) (rat_const 3)))
  let expBudget (a : A) := ⌈2 * (p a).lambda * (p a).levels⌉₊
  have hExpBudget : PolyBounded size expBudget := hLevels.mono fun a => by
    apply Nat.ceil_le.2
    have h : 2 * (p a).lambda ≤ 1 := by
      unfold ScoreSamplerParameters.lambda
      linarith only [(hValid a).2.2.1]
    exact (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans_eq (one_mul _)
  have hFail : RatBits size (fun a => (p a).failureBudget) :=
    rat_mul (rat_mul (rat_div hζ (rat_const 4))
      (rat_pow (rat_div hMesh (rat_mul (rat_const 3) hRadiusBits)) hDim))
      (rat_inv (rat_pow (rat_const 2) hExpBudget))
  have hZCount := rat_div hζ (rat_const 2)
  have hBCount := rat_div hFail (rat_mul (rat_const 2) hMaxCalls)
  have hCountWord : PolyBounded size (fun a => (Cited.hkmnCountBits (grid a)
      (ζ a / 2) ((p a).failureBudget / (2 * (p a).maxCalls))).length) := by
    apply (((PolyBounded.const (size := size) 2).mul ((hGridWord.add hZCount).add hBCount)).add
      (PolyBounded.const 3)).mono
    intro a
    change (encPair encBits (encList encRat) (Cited.hkmnGridBits (grid a),
      [ζ a / 2, (p a).failureBudget / (2 * (p a).maxCalls)])).length ≤ _
    rw [length_encPair, length_encList]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, scoreRatBits, encBits,
      Function.Embedding.refl_apply]
    omega
  have hJointExp : PolyBounded size (fun a => max (Cs * samplerSize (grid a) ^ cs)
      (Cc * samplerSize (grid a) ^ cc)) :=
    (((PolyBounded.const Cs).mul (hSize.pow cs)).add
      ((PolyBounded.const Cc).mul (hSize.pow cc))).mono fun _ => max_le_iff.2 ⟨by omega, by omega⟩
  have hShell : RatBits size (fun a => (p a).shellVolume Cs cs Cc cc) :=
    rat_pow (rat_div (rat_mul (rat_inv (rat_pow (rat_const 2) hJointExp)) hr)
      (rat_mul (rat_const 6) hDimR)) hDim
  have hOffset : PolyBounded size (fun a => (p a).offsetWidth Cs cs Cc cc) :=
    ((PolyBounded.const 3).add (rat_clog (rat_div
        (rat_mul (rat_mul (rat_const 4) hMaxCalls)
          (rat_pow (rat_mul (rat_const 2) hRadiusBits) hDim))
        (rat_mul hFail hShell)))).mono fun _ => max_le_iff.2 ⟨by omega, by omega⟩
  have hDraw : PolyBounded size (fun a => scoreSufficientDrawWidth (p a)) :=
    rat_clog (rat_div (rat_mul (rat_const 4096)
      (rat_pow hMaxCalls (PolyBounded.const (size := size) 2)))
      (rat_mul hFail (rat_pow hζ (PolyBounded.const (size := size) 2))))
  refine ⟨hDraw, ?_⟩
  intro hInverseCount
  have hCallSlots : PolyBounded size (fun a => ⌈(p a).maxCalls⌉₊) := by
    refine ((PolyBounded.const 1).add (hLevels.mul
      (((PolyBounded.const 8).mul (hLevels.add hInverseCount)).add (PolyBounded.const 3)))).mono ?_
    intro a
    let s := p a
    have hε : 0 < s.epsilon := (hValid a).2.1
    have hl : 0 < s.lambda := div_pos hε (by norm_num)
    have hz : 0 < s.zeta / 2 := by unfold ScoreSamplerParameters.zeta; positivity
    have ht₀ : s.zeta / 2 ≤ s.lambda := by
      unfold ScoreSamplerParameters.zeta ScoreSamplerParameters.lambda
      linarith
    have ht : 1 / s.lambda ≤ (⌈1 / (s.zeta / 2)⌉₊ : ℚ) :=
      (div_le_div_of_nonneg_left (by norm_num) hz ht₀).trans (Nat.le_ceil _)
    apply Nat.ceil_le.2
    unfold ScoreSamplerParameters.maxCalls ScoreSamplerParameters.cap
    push_cast
    change 1 + (s.levels : ℚ) * (8 * ((s.levels : ℚ) + 1 / s.lambda) + 3) ≤
      1 + (s.levels : ℚ) * (8 * ((s.levels : ℚ) + (⌈1 / (s.zeta / 2)⌉₊ : ℚ)) + 3)
    gcongr
  have hCount : PolyBounded size (fun a => countClock Cc cc (grid a)
      (ζ a / 2) ((p a).failureBudget / (2 * (p a).maxCalls))) :=
    (PolyBounded.const Cc).mul ((((hSize.add hInverseCount).add
      (rat_clog (rat_div (rat_const 1) hBCount))).add hCountWord).pow cc)
  exact (((hLevels.mul hOffset).add (hCallSlots.mul hCount)).add hSample).add hDraw

/-- Require a unary magnitude bound only when bounding the total count block. -/
theorem scorePublicResources_polyBound {A : Type*} (size : A → ℕ) (p : A → ScoreSamplerParameters)
    (Cs cs Cc cc : ℕ)
    (hDim : PolyBounded size (fun a => (p a).dimension))
    (hLevels : PolyBounded size (fun a => (p a).levels))
    (hEpsilonBits : PolyBounded size (fun a => scoreRatBits (p a).epsilon))
    (hRadiusBits : PolyBounded size (fun a => scoreRatBits (p a).radius))
    (hToleranceBits : PolyBounded size (fun a => scoreRatBits (p a).tolerance))
    (hInverseCount : PolyBounded size (fun a => ⌈1 / ((p a).zeta / 2)⌉₊))
    (hValid : ∀ a, 0 < (p a).dimension ∧ 0 < (p a).epsilon ∧ (p a).epsilon ≤ 1 ∧
      1 ≤ (p a).radius ∧ 0 < (p a).tolerance) :
    PolyBounded size (fun a =>
      let s := p a
      s.levels * s.offsetWidth Cs cs Cc cc +
        ⌈s.maxCalls⌉₊ * countClock Cc cc s.grid (s.zeta / 2) (s.failureBudget / (2 * s.maxCalls)) +
        sampleClock Cs cs s.grid + scoreSufficientDrawWidth s) :=
  (scorePublicResourceBounds size p Cs cs Cc cc hDim hLevels hEpsilonBits hRadiusBits
    hToleranceBits hValid).2 hInverseCount

end ListDecoding
