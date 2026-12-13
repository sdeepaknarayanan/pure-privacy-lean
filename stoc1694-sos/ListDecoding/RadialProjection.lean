module

public import ListDecoding.Statement
public import Mathlib.Data.Nat.Size

/-! The executable dyadic radial projection used for rational candidates in A.80. -/

@[expose] public section

namespace ListDecoding

/-- Square of the Euclidean norm, computed using only rational arithmetic. -/
def rationalNormSq {d : ℕ} (c : QPoint d) : ℚ := (List.ofFn fun j => (c j) ^ 2).sum

/-- A rational upper bound on the magnitude of one candidate. -/
def radialMagnitude {d : ℕ} (c : QPoint d) : ℚ := 1 + (List.ofFn fun j => |c j|).sum

/-- After `k` comparisons the dyadic lower endpoint has denominator `2^k`. -/
def radialSteps {d : ℕ} (τ : ℚ) (c : QPoint d) : ℕ :=
  let m := (radialMagnitude c / τ).ceil.toNat
  if m ≤ 1 then 0 else (m - 1).log2 + 1

/-- The lower endpoint's numerator, on the dyadic grid of the indicated depth. -/
def radialBisectNum (test : ℚ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let a := 2 * radialBisectNum test k
    let midpoint := ((a + 1 : ℕ) : ℚ) / (2 : ℚ) ^ (k + 1)
    if test midpoint then a + 1 else a

/-- The exact rational factor selected by A.80's norm-square comparisons. -/
def radialScale {d : ℕ} (R τ : ℚ) (c : QPoint d) : ℚ :=
  let m := rationalNormSq c
  if m ≤ R ^ 2 then 1
  else
    let k := radialSteps τ c
    let test := fun s : ℚ => decide (s ^ 2 * m ≤ R ^ 2)
    (radialBisectNum test k : ℚ) / (2 : ℚ) ^ k

/-- Radially move an outside candidate to the ball, and preserve inside candidates. -/
def rationalRadialProjection {d : ℕ} (R τ : ℚ) (c : QPoint d) : QPoint d :=
  fun j => radialScale R τ c * c j

theorem radialBisectNum_lt (test : ℚ → Bool) (k : ℕ) :
    radialBisectNum test k < 2 ^ k := by
  induction k with
  | zero => simp [radialBisectNum]
  | succ k ih =>
    rw [radialBisectNum, pow_succ (2 : ℕ)]
    dsimp only
    split <;> omega

/-- The numerator needs at most `k` binary digits and the denominator needs `k+1`. -/
theorem radialBisect_bitLength (test : ℚ → Bool) (k : ℕ) :
    Nat.size (radialBisectNum test k) ≤ k ∧ Nat.size (2 ^ k) = k + 1 := by
  exact ⟨Nat.size_le.mpr (radialBisectNum_lt test k), Nat.size_pow⟩

private theorem radialBisect_bracket (test : ℚ → Bool) {root : ℝ}
    (hroot : 0 ≤ root) (hroot' : root ≤ 1)
    (htest : ∀ s : ℚ, 0 ≤ s → (test s = true ↔ (s : ℝ) ≤ root)) (k : ℕ) :
    (radialBisectNum test k : ℝ) ≤ (2 : ℝ) ^ k * root ∧
      (2 : ℝ) ^ k * root ≤ (radialBisectNum test k : ℝ) + 1 := by
  induction k with
  | zero => simpa [radialBisectNum] using And.intro hroot hroot'
  | succ k ih =>
    let a := 2 * radialBisectNum test k
    let m := ((a + 1 : ℕ) : ℚ) / (2 : ℚ) ^ (k + 1)
    have hm : 0 ≤ m := by dsimp [m]; positivity
    have hcompare : test m = true ↔ (a : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) * root := by
      rw [htest _ hm]
      dsimp [m]
      push_cast
      rw [div_le_iff₀ (by positivity), mul_comm root]
    have ha : (a : ℝ) = 2 * (radialBisectNum test k : ℝ) := by
      dsimp [a]
      push_cast
      rfl
    rw [radialBisectNum]
    change ((if test m then a + 1 else a : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 1) * root ∧
      (2 : ℝ) ^ (k + 1) * root ≤ ((if test m then a + 1 else a : ℕ) : ℝ) + 1
    have hpow : (2 : ℝ) ^ (k + 1) * root = 2 * ((2 : ℝ) ^ k * root) := by
      rw [pow_succ]
      ring
    by_cases ht : test m = true
    · rw [ite_eq_left ht]
      push_cast
      refine ⟨hcompare.mp ht, ?_⟩
      rw [ha, hpow]
      linarith [ih.2]
    · rw [ite_eq_right ht]
      refine ⟨?_, (lt_of_not_ge fun h => ht (hcompare.mpr h)).le⟩
      rw [ha, hpow]
      linarith [ih.1]

private theorem ofRat_normSq {d : ℕ} (c : QPoint d) :
    (rationalNormSq c : ℝ) = ‖ofRat c‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, rationalNormSq, List.sum_ofFn]
  push_cast
  rfl

private theorem radialMagnitude_pos {d : ℕ} (c : QPoint d) : 0 < radialMagnitude c := by
  rw [radialMagnitude, List.sum_ofFn]
  positivity

private theorem norm_ofRat_le_radialMagnitude {d : ℕ} (c : QPoint d) :
    ‖ofRat c‖ ≤ (radialMagnitude c : ℝ) := by
  let a : Fin d → ℝ := fun j => |(c j : ℝ)|
  let S := ∑ j, a j
  have ha (j : Fin d) : 0 ≤ a j := abs_nonneg _
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => ha j
  have hs (j : Fin d) : a j ≤ S := Finset.single_le_sum (fun k _ => ha k) (Finset.mem_univ j)
  have hB : (radialMagnitude c : ℝ) = 1 + S := by
    simp only [radialMagnitude, List.sum_ofFn, Rat.cast_add, Rat.cast_one, Rat.cast_sum, Rat.cast_abs, S, a]
  rw [hB]
  suffices ‖ofRat c‖ ≤ S by linarith
  apply (sq_le_sq₀ (norm_nonneg _) hS).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ = ∑ j, a j ^ 2 := by simp [a, ofRat, sq_abs]
    _ ≤ ∑ j, a j * S := Finset.sum_le_sum fun j _ => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (hs j) (ha j)
    _ = S ^ 2 := by rw [← Finset.sum_mul, pow_two]

private theorem ceilLogTwo_eq (m : ℕ) :
    (if m ≤ 1 then 0 else (m - 1).log2 + 1) = Nat.clog 2 m := by
  by_cases hm : m ≤ 1
  · rw [ite_eq_left hm, Nat.clog_of_right_le_one hm]
  · rw [ite_eq_right hm]
    have hpre : m - 1 ≠ 0 := by omega
    have hlo : 2 ^ (m - 1).log2 ≤ m - 1 := (Nat.le_log2 hpre).1 le_rfl
    have hhi : m - 1 < 2 ^ ((m - 1).log2 + 1) :=
      (Nat.log2_lt hpre).1 (Nat.lt_succ_self _)
    apply le_antisymm
    · exact Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).2 (by omega))
    · exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 (by omega)

theorem radialSteps_eq_clog {d : ℕ} (τ : ℚ) (c : QPoint d) :
    radialSteps τ c = Nat.clog 2 ⌈radialMagnitude c / τ⌉₊ := by
  let q := radialMagnitude c / τ
  have hq : q.ceil = ⌈q⌉ := Rat.ceil_eq_neg_floor_neg q
  change (if q.ceil.toNat ≤ 1 then 0 else (q.ceil.toNat - 1).log2 + 1) = Nat.clog 2 ⌈q⌉₊
  rw [hq, Int.ceil_toNat, ceilLogTwo_eq]

private theorem radialStep_le {d : ℕ} {τ : ℚ} (hτ : 0 < τ) (c : QPoint d) :
    1 / (2 : ℝ) ^ radialSteps τ c ≤ (τ : ℝ) / (radialMagnitude c : ℝ) := by
  let k := radialSteps τ c
  have hc : (radialMagnitude c / τ : ℚ) ≤ ((2 ^ k : ℕ) : ℚ) := by
    have h : ⌈radialMagnitude c / τ⌉₊ ≤ 2 ^ k := by
      change ⌈radialMagnitude c / τ⌉₊ ≤ 2 ^ radialSteps τ c
      rw [radialSteps_eq_clog]
      exact Nat.le_pow_clog (b := 2) (by decide) _
    exact (Nat.le_ceil _).trans (by exact_mod_cast h)
  have hc' : (radialMagnitude c : ℝ) / (τ : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hc
  have hb : (0 : ℝ) < (radialMagnitude c : ℝ) := by exact_mod_cast radialMagnitude_pos c
  have hτ' : (0 : ℝ) < (τ : ℝ) := by exact_mod_cast hτ
  apply (div_le_div_iff₀ (by positivity) hb).2
  have h := (div_le_iff₀ hτ').1 hc'
  nlinarith only [h]

private theorem rationalNormSq_le_radiusSq {d : ℕ} (c : QPoint d) {R : ℚ} (hR : 0 ≤ R) :
    rationalNormSq c ≤ R ^ 2 ↔ ‖ofRat c‖ ≤ (R : ℝ) := by
  have hR' : (0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hcast : rationalNormSq c ≤ R ^ 2 ↔ (rationalNormSq c : ℝ) ≤ (R : ℝ) ^ 2 := by
    norm_cast
  rw [hcast, ofRat_normSq, sq_le_sq₀ (norm_nonneg _) hR']

/-- The exact dyadic factor is a lower approximation of the boundary factor within
the tolerance divided by the candidate's size bound. -/
theorem radialScale_bounds {d : ℕ} {R τ : ℚ} (hR : 0 ≤ R) (hτ : 0 < τ) {c : QPoint d}
    (hout : (R : ℝ) < ‖ofRat c‖) :
    0 ≤ (radialScale R τ c : ℝ) ∧
      (R : ℝ) / ‖ofRat c‖ - (τ : ℝ) / (radialMagnitude c : ℝ) ≤ (radialScale R τ c : ℝ) ∧
      (radialScale R τ c : ℝ) ≤ (R : ℝ) / ‖ofRat c‖ := by
  let k := radialSteps τ c
  let root := (R : ℝ) / ‖ofRat c‖
  let test := fun s : ℚ => decide (s ^ 2 * rationalNormSq c ≤ R ^ 2)
  have hR' : (0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hn : 0 < ‖ofRat c‖ := hR'.trans_lt hout
  have htest (s : ℚ) (hs : 0 ≤ s) : test s = true ↔ (s : ℝ) ≤ root := by
    have hs' : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hcast : s ^ 2 * rationalNormSq c ≤ R ^ 2 ↔
        (s : ℝ) ^ 2 * (rationalNormSq c : ℝ) ≤ (R : ℝ) ^ 2 := by norm_cast
    change decide (s ^ 2 * rationalNormSq c ≤ R ^ 2) = true ↔ _
    rw [decide_eq_true_eq, hcast, ofRat_normSq, ← mul_pow,
      sq_le_sq₀ (mul_nonneg hs' hn.le) hR']
    exact (le_div_iff₀ hn).symm
  have hroot : 0 ≤ root := div_nonneg hR' hn.le
  have hroot' : root ≤ 1 := (div_le_one₀ hn).2 hout.le
  obtain ⟨hlo, hhi⟩ := radialBisect_bracket test hroot hroot' htest k
  have hcond : ¬ rationalNormSq c ≤ R ^ 2 := fun h =>
    (not_le_of_gt hout) ((rationalNormSq_le_radiusSq c hR).1 h)
  have hs : (radialScale R τ c : ℝ) = (radialBisectNum test k : ℝ) / (2 : ℝ) ^ k := by
    unfold radialScale
    rw [ite_eq_right hcond]
    push_cast
    rfl
  rw [hs]
  have hd : 0 < (2 : ℝ) ^ k := by positivity
  refine ⟨by positivity, ?_, (div_le_iff₀ hd).2 ?_⟩
  ·
    have hgap := radialStep_le hτ c
    calc
      _ ≤ root - 1 / (2 : ℝ) ^ k := sub_le_sub_left hgap _
      _ ≤ _ := by
        apply (le_div_iff₀ hd).2
        rw [sub_mul, div_mul_cancel₀ _ hd.ne']
        linarith [hhi]
  · change (radialBisectNum test k : ℝ) ≤ root * (2 : ℝ) ^ k
    rwa [mul_comm root]

private theorem ofRat_rationalRadialProjection {d : ℕ} (R τ : ℚ) (c : QPoint d) :
    ofRat (rationalRadialProjection R τ c) = (radialScale R τ c : ℝ) • ofRat c := by
  apply PiLp.ext
  intro j
  change ((radialScale R τ c * c j : ℚ) : ℝ) = (radialScale R τ c : ℝ) * (c j : ℝ)
  exact Rat.cast_mul _ _

/-- Points already in the ball are returned unchanged. -/
theorem rationalRadialProjection_eq_of_norm_le {d : ℕ} {R τ : ℚ} (hR : 0 ≤ R)
    {c : QPoint d} (hin : ‖ofRat c‖ ≤ (R : ℝ)) :
    rationalRadialProjection R τ c = c := by
  have h := (rationalNormSq_le_radiusSq c hR).2 hin
  funext j
  simp only [rationalRadialProjection, radialScale, ite_eq_left h, one_mul]

/-- The dyadic output lies in the ball of radius `R`. -/
theorem rationalRadialProjection_norm_le {d : ℕ} {R τ : ℚ} (hR : 0 ≤ R)
    (hτ : 0 < τ) (c : QPoint d) :
    ‖ofRat (rationalRadialProjection R τ c)‖ ≤ (R : ℝ) := by
  by_cases hin : ‖ofRat c‖ ≤ (R : ℝ)
  · rwa [rationalRadialProjection_eq_of_norm_le hR hin]
  · have hout := lt_of_not_ge hin
    have hn : 0 < ‖ofRat c‖ := (show (0 : ℝ) ≤ (R : ℝ) by exact_mod_cast hR).trans_lt hout
    obtain ⟨hscale, _, hscale'⟩ := radialScale_bounds hR hτ hout
    rw [ofRat_rationalRadialProjection, norm_smul, Real.norm_eq_abs, abs_of_nonneg hscale]
    exact (le_div_iff₀ hn).1 hscale'

/-- The rational output is within the numerical tolerance of the exact radial projection. -/
theorem rationalRadialProjection_close {d : ℕ} {R τ : ℚ} (hR : 0 ≤ R) (hτ : 0 < τ)
    {c : QPoint d} (hout : (R : ℝ) < ‖ofRat c‖) :
    ‖ofRat (rationalRadialProjection R τ c) - ((R : ℝ) / ‖ofRat c‖) • ofRat c‖ ≤ (τ : ℝ) := by
  obtain ⟨_, hlo, hhi⟩ := radialScale_bounds hR hτ hout
  have hB : (0 : ℝ) < (radialMagnitude c : ℝ) := by exact_mod_cast radialMagnitude_pos c
  have hτ' : (0 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ.le
  rw [ofRat_rationalRadialProjection, ← sub_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hhi), neg_sub]
  calc
    _ ≤ ((τ : ℝ) / (radialMagnitude c : ℝ)) * ‖ofRat c‖ :=
      mul_le_mul_of_nonneg_right (by linarith only [hlo]) (norm_nonneg _)
    _ ≤ ((τ : ℝ) / (radialMagnitude c : ℝ)) * (radialMagnitude c : ℝ) :=
      mul_le_mul_of_nonneg_left (norm_ofRat_le_radialMagnitude c) (div_nonneg hτ' hB.le)
    _ = _ := div_mul_cancel₀ _ hB.ne'

open scoped RealInnerProductSpace in
private theorem exactRadial_dist_le {d : ℕ} {x μ : Vec d} {k R : ℝ}
    (hk : 0 ≤ k) (hk' : k ≤ 1) (hμ : ‖μ‖ ≤ R) (hr : k * ‖x‖ = R) :
    ‖k • x - μ‖ ≤ ‖x - μ‖ := by
  have hi : ⟪x, μ⟫ ≤ k * ‖x‖ ^ 2 := by
    calc
      _ ≤ ‖x‖ * ‖μ‖ := real_inner_le_norm x μ
      _ ≤ ‖x‖ * R := mul_le_mul_of_nonneg_left hμ (norm_nonneg _)
      _ = _ := by rw [← hr]; ring
  have hbracket : 0 ≤ (1 + k) * ‖x‖ ^ 2 - 2 * ⟪x, μ⟫ := by
    nlinarith only [hi, mul_nonneg (sub_nonneg.mpr hk') (sq_nonneg ‖x‖)]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg hk,
    real_inner_smul_left]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hk') hbracket]

/-- The returned point increases distance to any target in the ball by at most `τ`. -/
theorem rationalRadialProjection_dist_le {d : ℕ} {R τ : ℚ} (hR : 0 ≤ R)
    (hτ : 0 < τ) (c : QPoint d) {μ : Vec d} (hμ : ‖μ‖ ≤ (R : ℝ)) :
    ‖ofRat (rationalRadialProjection R τ c) - μ‖ ≤ ‖ofRat c - μ‖ + (τ : ℝ) := by
  by_cases hin : ‖ofRat c‖ ≤ (R : ℝ)
  · rw [rationalRadialProjection_eq_of_norm_le hR hin]
    have : (0 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ.le
    linarith
  · have hout := lt_of_not_ge hin
    have hR' : (0 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have hn : 0 < ‖ofRat c‖ := hR'.trans_lt hout
    let k := (R : ℝ) / ‖ofRat c‖
    let z := k • ofRat c
    let z' := ofRat (rationalRadialProjection R τ c)
    have hk : 0 ≤ k := div_nonneg hR' hn.le
    have hk' : k ≤ 1 := (div_le_one₀ hn).2 hout.le
    have hr : k * ‖ofRat c‖ = (R : ℝ) := div_mul_cancel₀ _ hn.ne'
    have hexact : ‖z - μ‖ ≤ ‖ofRat c - μ‖ := exactRadial_dist_le hk hk' hμ hr
    have happrox : ‖z' - z‖ ≤ (τ : ℝ) := rationalRadialProjection_close hR hτ hout
    calc
      ‖z' - μ‖ = ‖(z' - z) + (z - μ)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖z' - z‖ + ‖z - μ‖ := norm_add_le _ _
      _ ≤ (τ : ℝ) + ‖ofRat c - μ‖ := add_le_add happrox hexact
      _ = _ := add_comm _ _

private theorem rational_abs_le_num (x : ℚ) : |x| ≤ (x.num.natAbs : ℚ) := by
  have hd : (1 : ℚ) ≤ (x.den : ℚ) := by exact_mod_cast x.den_pos
  calc
    |x| = (x.num.natAbs : ℚ) / (x.den : ℚ) := by
      nth_rw 1 [← Rat.num_div_den x]
      rw [abs_div, abs_of_nonneg (by positivity : (0 : ℚ) ≤ x.den), Nat.cast_natAbs, Int.cast_abs]
    _ ≤ _ := div_le_self (by positivity) hd

/-- The comparison count is bounded by the input numerator sizes and tolerance denominator size. -/
theorem radialSteps_bitLength_le {d : ℕ} {τ : ℚ} (hτ : 0 < τ) (c : QPoint d) :
    radialSteps τ c ≤ Nat.size (1 + ∑ j, (c j).num.natAbs) + Nat.size τ.den := by
  let a : ℕ := 1 + ∑ j, (c j).num.natAbs
  have ha : radialMagnitude c ≤ (a : ℚ) := by
    rw [radialMagnitude, List.sum_ofFn]
    dsimp only [a]
    push_cast
    exact add_le_add (le_refl _) (Finset.sum_le_sum fun j _ => rational_abs_le_num (c j))
  have hnum : (1 : ℚ) ≤ (τ.num : ℚ) := by exact_mod_cast Rat.num_pos.mpr hτ
  have hτinv : (1 : ℚ) / τ ≤ (τ.den : ℚ) := by
    apply (div_le_iff₀ hτ).2
    have hd : (τ.den : ℚ) ≠ 0 := by positivity
    have hv : (τ.den : ℚ) * τ = (τ.num : ℚ) := by
      calc
        _ = (τ.den : ℚ) * ((τ.num : ℚ) / (τ.den : ℚ)) :=
          congrArg (fun q : ℚ => (τ.den : ℚ) * q) (Rat.num_div_den τ).symm
        _ = _ := by field_simp
    rwa [hv]
  have hbound : radialMagnitude c / τ ≤ ((a * τ.den : ℕ) : ℚ) := by
    rw [div_eq_mul_inv, ← one_div τ, Nat.cast_mul]
    exact mul_le_mul ha hτinv (by positivity) (by positivity)
  have ht : a * τ.den ≤ 2 ^ (Nat.size a + Nat.size τ.den) := by
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.lt_size_self _).le (Nat.lt_size_self _).le
  rw [radialSteps_eq_clog]
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2
  exact (Nat.ceil_le.mpr hbound).trans ht

private theorem dyadicFraction_bitLength {a k : ℕ} (ha : a < 2 ^ k) :
    let s : ℚ := (a : ℚ) / (2 : ℚ) ^ k
    s.num.natAbs.size ≤ k ∧ s.den.size ≤ k + 1 := by
  intro s
  have hD : (((2 ^ k : ℕ) : ℤ)) ≠ 0 := by positivity
  obtain ⟨g, hgA, hgD⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den (a : ℤ) hD
  have hs : ((a : ℤ) : ℚ) / (((2 ^ k : ℕ) : ℤ) : ℚ) = s := by
    change ((a : ℤ) : ℚ) / (((2 ^ k : ℕ) : ℤ) : ℚ) = (a : ℚ) / (2 : ℚ) ^ k
    push_cast
    rfl
  rw [hs] at hgA hgD
  have hg : g ≠ 0 := by
    intro hg
    apply hD
    simp [hg] at hgD
  have hg' : 1 ≤ g.natAbs := by
    exact Nat.succ_le_of_lt (Int.natAbs_pos.mpr hg)
  have hA : a = g.natAbs * s.num.natAbs := by simpa [Int.natAbs_mul] using congrArg Int.natAbs hgA
  have hD' : 2 ^ k = g.natAbs * s.den := by simpa [Int.natAbs_mul] using congrArg Int.natAbs hgD
  have hnum : s.num.natAbs ≤ a := by
    rw [hA]
    simpa using Nat.mul_le_mul_right s.num.natAbs hg'
  have hden : s.den ≤ 2 ^ k := by
    rw [hD']
    simpa using Nat.mul_le_mul_right s.den hg'
  exact ⟨Nat.size_le.mpr (hnum.trans_lt ha), (Nat.size_le_size hden).trans_eq Nat.size_pow⟩

/-- The normalized rational dyadic factor has the same bit bounds as its unreduced fraction. -/
theorem radialScale_bitLength {d : ℕ} {R τ : ℚ} (c : QPoint d)
    (hout : ¬ rationalNormSq c ≤ R ^ 2) :
    (radialScale R τ c).num.natAbs.size ≤ radialSteps τ c ∧
      (radialScale R τ c).den.size ≤ radialSteps τ c + 1 := by
  unfold radialScale
  rw [ite_eq_right hout]
  exact dyadicFraction_bitLength (radialBisectNum_lt _ _)

private theorem nat_size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  calc
    _ ≤ 2 ^ a.size * b := Nat.mul_le_mul_right _ (Nat.lt_size_self _).le
    _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self _) (by positivity)

/-- A projected coordinate adds at most the bit length of the dyadic factor to
the corresponding numerator and denominator bit lengths. -/
theorem rationalRadialProjection_coordinate_bitLength {d : ℕ} (R τ : ℚ)
    (c : QPoint d) (j : Fin d) :
    let z := rationalRadialProjection R τ c j
    z.num.natAbs.size ≤ (c j).num.natAbs.size + radialSteps τ c ∧
      z.den.size ≤ (c j).den.size + radialSteps τ c + 1 := by
  intro z
  let q := radialScale R τ c
  let a := c j
  by_cases hin : rationalNormSq c ≤ R ^ 2
  · have hz : z = a := by
      simp [z, a, rationalRadialProjection, radialScale, hin]
    rw [hz]
    simp only [a]
    omega
  · obtain ⟨hnum, hden⟩ := radialScale_bitLength c (τ := τ) hin
    have h₁ : (q * a).num.natAbs ≤ q.num.natAbs * a.num.natAbs := by
      rw [Rat.mul_num, ← Int.natAbs_mul]
      exact Int.natAbs_ediv_le_natAbs _ _
    have h₂ : (q * a).den ≤ q.den * a.den :=
      Nat.le_of_dvd (Nat.mul_pos q.den_pos a.den_pos) (Rat.mul_den_dvd _ _)
    change (q * a).num.natAbs.size ≤ a.num.natAbs.size + radialSteps τ c ∧
      (q * a).den.size ≤ a.den.size + radialSteps τ c + 1
    constructor
    · calc
        _ ≤ q.num.natAbs.size + a.num.natAbs.size :=
          (Nat.size_le_size h₁).trans (nat_size_mul_le _ _)
        _ ≤ _ := by change q.num.natAbs.size ≤ radialSteps τ c at hnum; omega
    · calc
        _ ≤ q.den.size + a.den.size := (Nat.size_le_size h₂).trans (nat_size_mul_le _ _)
        _ ≤ _ := by change q.den.size ≤ radialSteps τ c + 1 at hden; omega

end ListDecoding
