module

public import ListDecoding.Statement

/-!
# Transfer of moment certificates through dyadic rounding

The center in the empirical certificate remains fixed. The proof combines the uniform
rounding displacement with degree-preserving sum-of-squares inequalities.
-/

@[expose] public section

open MvPolynomial Finset SoS

namespace ListDecoding

noncomputable section

private theorem sosWeightedSquare {d : ℕ} (a b : Poly d) :
    IsSumSq (C (2 / 3 : ℝ) * a ^ 2 + C (1 / 3 : ℝ) * b ^ 2 -
      (C (2 / 3 : ℝ) * a + C (1 / 3 : ℝ) * b) ^ 2) := by
  have gap : C (2 / 3 : ℝ) * a ^ 2 + C (1 / 3 : ℝ) * b ^ 2 -
      (C (2 / 3 : ℝ) * a + C (1 / 3 : ℝ) * b) ^ 2 =
      C (2 / 9 : ℝ) * (a - b) ^ 2 := by
    let l : Poly d := C (2 / 3 : ℝ)
    let r : Poly d := C (1 / 3 : ℝ)
    change l * a ^ 2 + r * b ^ 2 - (l * a + r * b) ^ 2 =
      C (2 / 9 : ℝ) * (a - b) ^ 2
    have hl : l - l ^ 2 = C (2 / 9 : ℝ) := by
      dsimp [l]
      rw [← C_pow, ← map_sub]
      norm_num
    have hr : r - r ^ 2 = C (2 / 9 : ℝ) := by
      dsimp [r]
      rw [← C_pow, ← map_sub]
      norm_num
    have hm : l * r = C (2 / 9 : ℝ) := by
      dsimp [l, r]
      rw [← C_mul]
      norm_num
    calc
      _ = (l - l ^ 2) * a ^ 2 + (r - r ^ 2) * b ^ 2 - 2 * (l * r) * a * b := by ring
      _ = _ := by rw [hl, hr, hm]; ring
  rw [gap]
  exact isSumSq_C_mul (by norm_num) (IsSumSq.sq _)

private theorem sosWeightedDyadicPower {d : ℕ} (a b : Poly d) (j : ℕ) :
    IsSumSq (C (2 / 3 : ℝ) * a ^ (2 ^ (j + 1)) + C (1 / 3 : ℝ) * b ^ (2 ^ (j + 1)) -
      (C (2 / 3 : ℝ) * a + C (1 / 3 : ℝ) * b) ^ (2 ^ (j + 1))) := by
  induction j with
  | zero => simpa using sosWeightedSquare a b
  | succ j ih =>
      let w := C (2 / 3 : ℝ) * a + C (1 / 3 : ℝ) * b
      let m : ℕ := 2 ^ (j + 1)
      have hw : IsSumSq (w ^ m) := by
        change IsSumSq (w ^ (2 ^ (j + 1)))
        rw [pow_succ (2 : ℕ), pow_mul]
        exact IsSumSq.sq _
      have hpow := isSumSq_pow_sub_pow hw ih 2
      have hsum := (sosWeightedSquare (a ^ m) (b ^ m)).add hpow
      rw [sub_add_sub_cancel] at hsum
      simpa only [← pow_mul, ← pow_succ, m, w, Nat.succ_eq_add_one] using hsum

private theorem sosRoundPower {d : ℕ} (a b : Poly d) (j : ℕ) :
    let s := 2 ^ (j + 1)
    IsSumSq (C ((3 / 2 : ℝ) ^ s) * a ^ s + C ((3 : ℝ) ^ s) * b ^ s - (a + b) ^ s) := by
  intro s
  have h := sosWeightedDyadicPower (C (3 / 2 : ℝ) * a) (C (3 : ℝ) * b) j
  have hmean : C (2 / 3 : ℝ) * (C (3 / 2 : ℝ) * a) +
      C (1 / 3 : ℝ) * (C (3 : ℝ) * b) = a + b := by
    rw [← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
    norm_num
  rw [hmean] at h
  simp only [mul_pow, ← C_pow, ← mul_assoc, ← C_mul] at h
  change IsSumSq (C ((3 / 2 : ℝ) ^ s) * a ^ s + C ((3 : ℝ) ^ s) * b ^ s -
    (a + b) ^ s)
  change IsSumSq (C ((2 / 3 : ℝ) * (3 / 2 : ℝ) ^ s) * a ^ s +
    C ((1 / 3 : ℝ) * (3 : ℝ) ^ s) * b ^ s - (a + b) ^ s) at h
  have hsos (p : Poly d) : IsSumSq (p ^ s) := by
    change IsSumSq (p ^ (2 ^ (j + 1)))
    rw [pow_succ (2 : ℕ), pow_mul]
    exact IsSumSq.sq _
  have ha := isSumSq_C_mul
    (show 0 ≤ (3 / 2 : ℝ) ^ s - (2 / 3 : ℝ) * (3 / 2 : ℝ) ^ s by
      have hp : 0 ≤ (3 / 2 : ℝ) ^ s := by positivity
      linarith)
    (hsos a)
  have hb := isSumSq_C_mul
    (show 0 ≤ (3 : ℝ) ^ s - (1 / 3 : ℝ) * (3 : ℝ) ^ s by
      have hp : 0 ≤ (3 : ℝ) ^ s := by positivity
      linarith)
    (hsos b)
  have ht := (h.add ha).add hb
  convert ht using 1
  simp only [map_sub, sub_mul]
  ring

private theorem dyadicDenom_ge (d : ℕ) : 16 * d ≤ dyadicDenom d := by
  unfold dyadicDenom
  rw [pow_add, mul_comm (2 ^ d)]
  exact Nat.mul_le_mul_left 16 d.lt_two_pow_self.le

private theorem rounding_coordinate {d : ℕ} (x : Vec d) (i : Fin d) :
    |(ofRat (roundPoint 1 x) - x) i| ≤ 1 / (dyadicDenom d : ℝ) := by
  let M := (dyadicDenom d : ℝ)
  have hM : 0 < M := by
    dsimp [M, dyadicDenom]
    positivity
  change |(((⌊(dyadicDenom d : ℝ) * (x i / ((1 : ℚ) : ℝ))⌋ : ℤ) : ℚ) /
    (dyadicDenom d : ℚ) : ℚ) - x i| ≤ 1 / M
  push_cast
  simp only [div_one]
  change |(⌊M * x i⌋ : ℝ) / M - x i| ≤ 1 / M
  have hf₁ := Int.floor_le (M * x i)
  have hf₂ := Int.lt_floor_add_one (M * x i)
  have hl : -(1 / M) ≤ (⌊M * x i⌋ : ℝ) / M - x i := calc
    _ = (-1 : ℝ) / M := by rw [neg_div]
    _ ≤ ((⌊M * x i⌋ : ℝ) - M * x i) / M := by
      apply (div_le_div_iff_of_pos_right hM).2
      linarith
    _ = _ := by rw [sub_div, mul_comm M, mul_div_cancel_right₀ _ hM.ne']
  have hu : (⌊M * x i⌋ : ℝ) / M - x i ≤ 0 := by
    rwa [sub_nonpos, div_le_iff₀ hM, mul_comm (x i) M]
  exact abs_le.2 ⟨hl, hu.trans (by positivity)⟩

private theorem rounding_norm {d : ℕ} (hd : 0 < d) (x : Vec d) :
    ‖ofRat (roundPoint 1 x) - x‖ ≤ (1 / 16 : ℝ) := by
  let M := (dyadicDenom d : ℝ)
  let e := ofRat (roundPoint 1 x) - x
  have hM : 0 < M := by
    dsimp [M, dyadicDenom]
    positivity
  have hdM : 16 * (d : ℝ) ≤ M := by
    change 16 * (d : ℝ) ≤ (dyadicDenom d : ℝ)
    exact_mod_cast dyadicDenom_ge d
  have hdReal : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsize : (d : ℝ) ≤ M / 16 := by linarith
  have hconst : (d : ℝ) * (1 / M) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
    have hD : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    calc
      (d : ℝ) * (1 / M) ^ 2 ≤ (d : ℝ) ^ 2 * (1 / M) ^ 2 := by gcongr
      _ = ((d : ℝ) / M) ^ 2 := by ring
      _ ≤ (1 / 16 : ℝ) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        rw [div_le_iff₀ hM]
        linarith
  have hsq : ‖e‖ ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ i, e i ^ 2 ≤ ∑ _i : Fin d, (1 / M) ^ 2 := sum_le_sum fun i _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (rounding_coordinate x i) _
      _ = (d : ℝ) * (1 / M) ^ 2 := by simp
      _ ≤ _ := hconst
  exact (sq_le_sq₀ (norm_nonneg e) (by norm_num)).1 hsq

private theorem direction_add {d : ℕ} (x y : Vec d) :
    direction (x + y) = direction x + direction y := by
  simp [direction, add_mul, sum_add_distrib]

private theorem sosNormPower {d : ℕ} (s : ℕ) : IsSumSq (normPower d s) :=
  (IsSumSq.sum_sq Finset.univ (fun j : Fin d => (X j : Poly d))).pow _

private theorem sosDirectionError {d : ℕ} (e : Vec d) (he : ‖e‖ ≤ (1 / 16 : ℝ))
    (s : ℕ) (hs : s = 2 * (s / 2)) :
    IsSumSq (C ((1 / 16 : ℝ) ^ s) * normPower d s - direction e ^ s) := by
  let P := ∑ j : Fin d, (X j : Poly d) ^ 2
  let δ : ℝ := 1 / 16
  have hcoord : ∑ j : Fin d, e j ^ 2 ≤ δ ^ 2 := by
    rw [← EuclideanSpace.real_norm_sq_eq]
    exact pow_le_pow_left₀ (norm_nonneg e) he _
  have h := isSumSq_lagrange Finset.univ (fun j : Fin d => (C (e j) : Poly d)) X
  have hSOS : IsSumSq (C (∑ j : Fin d, e j ^ 2) * P - direction e ^ 2) := by
    dsimp [P]
    simpa only [← C_pow, ← map_sum, direction] using h
  have hgap := isSumSq_C_mul (sub_nonneg.mpr hcoord)
    (IsSumSq.sum_sq Finset.univ (fun j : Fin d => (X j : Poly d)))
  change IsSumSq (C (δ ^ 2 - ∑ j : Fin d, e j ^ 2) * P) at hgap
  have hsq : IsSumSq (C (δ ^ 2) * P - direction e ^ 2) := by
    convert hSOS.add hgap using 1
    simp only [map_sub, sub_mul]
    ring
  have ht := isSumSq_pow_sub_pow (IsSumSq.sq (direction e)) hsq (s / 2)
  rw [mul_pow, ← C_pow, ← pow_mul, ← pow_mul, ← hs] at ht
  exact ht

private theorem direction_degree {d : ℕ} (x : Vec d) : (direction x).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul _ _).trans (by simp)

private theorem normPower_degree {d s : ℕ} : (normPower d s).totalDegree ≤ s := by
  have hsum : (∑ j : Fin d, (X j : Poly d) ^ 2).totalDegree ≤ 2 := by
    apply totalDegree_finsetSum_le
    intro j _
    simp
  unfold normPower
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ hsum).trans (by omega))

private theorem empiricalMoment_degree {n d s : ℕ} (X : Data n d) (I : Finset (Fin n))
    (μ : Vec d) : (empiricalMoment X I μ s).totalDegree ≤ s := by
  have hsum : (∑ i ∈ I, direction (X i - μ) ^ s).totalDegree ≤ s := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (direction_degree _)).trans (by simp))
  unfold empiricalMoment
  exact (totalDegree_mul _ _).trans (by simpa using hsum)

private theorem roundingSlack (k : ℕ) :
    let s : ℕ := 2 ^ (k + 1)
    let F : ℝ := (s : ℝ) ^ (s / 2)
    let B : ℝ := if s = 2 then 3 / 4 else 2 * F / 2 ^ s
    (3 / 2 : ℝ) ^ s * B + (3 : ℝ) ^ s * (1 / 16 : ℝ) ^ s ≤ F := by
  intro s F B
  have hs2 : 2 ≤ s := by
    change 2 ≤ (2 : ℕ) ^ (k + 1)
    rw [pow_succ]
    have hk : 0 < (2 : ℕ) ^ k := by positivity
    omega
  have hF : 1 ≤ F := by
    change 1 ≤ (s : ℝ) ^ (s / 2)
    apply one_le_pow₀
    exact_mod_cast (show 1 ≤ s by omega)
  have hsmall : (3 : ℝ) ^ s * (1 / 16 : ℝ) ^ s ≤ 9 / 256 := calc
    _ = (3 / 16 : ℝ) ^ s := by rw [← mul_pow]; norm_num
    _ ≤ (3 / 16 : ℝ) ^ (2 : ℕ) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hs2
    _ = _ := by norm_num
  by_cases h : s = 2
  · change (3 / 2 : ℝ) ^ s * (if s = 2 then 3 / 4 else 2 * F / 2 ^ s) +
      (3 : ℝ) ^ s * (1 / 16 : ℝ) ^ s ≤ (s : ℝ) ^ (s / 2)
    rw [h]
    norm_num
  · have hs4 : 4 ≤ s := by
      cases k with
      | zero => exact False.elim (h rfl)
      | succ j =>
        change 4 ≤ (2 : ℕ) ^ (j + 1 + 1)
        rw [pow_succ, pow_succ]
        have hj : 0 < (2 : ℕ) ^ j := by positivity
        omega
    have hbase : (3 / 2 : ℝ) ^ s * B = 2 * (3 / 4 : ℝ) ^ s * F := by
      change (3 / 2 : ℝ) ^ s * (if s = 2 then 3 / 4 else 2 * F / 2 ^ s) = _
      simp only [h, ↓reduceIte, div_pow]
      have hpositive : (2 : ℝ) ^ s ≠ 0 := by positivity
      rw [show (4 : ℝ) ^ s = ((2 : ℝ) ^ s) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      field_simp
    have hdec : (3 / 4 : ℝ) ^ s ≤ 81 / 256 := calc
      _ ≤ (3 / 4 : ℝ) ^ (4 : ℕ) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hs4
      _ = _ := by norm_num
    have hprod :
        2 * (3 / 4 : ℝ) ^ s * F ≤ 2 * (81 / 256 : ℝ) * F := by
      gcongr
    rw [hbase]
    linarith

/-- Public coordinatewise rounding preserves the frozen empirical moment certificates. -/
theorem certificateTransfer : CertificateTransfer := by
  intro n d X I μ j hd hj hI
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 1 := ⟨j - 1, by omega⟩
  let s : ℕ := 2 ^ (k + 1)
  let F : ℝ := (s : ℝ) ^ (s / 2)
  let B : ℝ := if s = 2 then 3 / 4 else 2 * F / 2 ^ s
  let A : ℝ := (3 / 2 : ℝ) ^ s
  let D : ℝ := (3 : ℝ) ^ s * (1 / 16 : ℝ) ^ s
  let Y : Data n d := fun i => ofRat (roundPoint 1 (X i))
  let N := normPower d s
  change MomentBound X I μ s B → MomentBound Y I μ s F
  intro hold
  have hs : s = 2 * (s / 2) := by
    change 2 ^ (k + 1) = 2 * (2 ^ (k + 1) / 2)
    rw [pow_succ (2 : ℕ)]
    omega
  have hA_nonneg : 0 ≤ A := by dsimp [A]; positivity
  have hslack : 0 ≤ F - (A * B + D) := sub_nonneg.mpr (roundingSlack k)
  obtain ⟨q, Z, hcert⟩ := hold
  have hOld : IsSumSq (C A * (C B * N - empiricalMoment X I μ s)) :=
    isSumSq_C_mul hA_nonneg hcert.isSumSq_of_empty
  have hpoint (i : Fin n) :
      IsSumSq (C A * direction (X i - μ) ^ s + C D * N - direction (Y i - μ) ^ s) := by
    let a := direction (X i - μ)
    let b := direction (Y i - X i)
    have he : ‖Y i - X i‖ ≤ (1 / 16 : ℝ) := rounding_norm hd (X i)
    have hab : a + b = direction (Y i - μ) := by
      dsimp [a, b]
      rw [← direction_add]
      congr 1
      abel
    have h := (sosRoundPower a b k).add
      (isSumSq_C_mul (show 0 ≤ (3 : ℝ) ^ s by positivity) (sosDirectionError _ he s hs))
    rw [hab] at h
    change IsSumSq ((C A * a ^ s + C ((3 : ℝ) ^ s) * b ^ s -
      direction (Y i - μ) ^ s) + C ((3 : ℝ) ^ s) *
      (C ((1 / 16 : ℝ) ^ s) * N - b ^ s)) at h
    convert h using 1
    simp only [mul_sub, ← mul_assoc, ← C_mul, D]
    ring
  have hinv_nonneg : 0 ≤ ((I.card : ℝ)⁻¹) := inv_nonneg.mpr (Nat.cast_nonneg I.card)
  have hinv :
      (C ((I.card : ℝ)⁻¹) : Poly d) * (I.card : Poly d) = 1 := by
    have hi : (I.card : ℝ) ≠ 0 := by exact_mod_cast hI.card_ne_zero
    rw [← map_natCast C, ← C_mul, inv_mul_cancel₀ hi, C_1]
  have hAvg :
      IsSumSq (C A * empiricalMoment X I μ s + C D * N - empiricalMoment Y I μ s) := by
    have hsum : IsSumSq (∑ i ∈ I,
        (C A * direction (X i - μ) ^ s + C D * N - direction (Y i - μ) ^ s)) :=
      IsSumSq.sum (fun i _ => hpoint i)
    have h := isSumSq_C_mul hinv_nonneg hsum
    convert h using 1
    simp only [empiricalMoment, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const,
      nsmul_eq_mul, mul_sub, mul_add]
    linear_combination -(C D * N) * hinv
  have h := ((hOld.add hAvg).add (isSumSq_C_mul hslack (sosNormPower s (d := d))))
  have htarget : IsSumSq (C F * normPower d s - empiricalMoment Y I μ s) := by
    change IsSumSq (C F * N - empiricalMoment Y I μ s)
    convert h using 1
    simp only [mul_sub, ← mul_assoc, ← C_mul, map_sub, map_add, sub_mul, add_mul]
    ring
  refine ⟨0, SoS.coeffNorm1 _, SoS.Derives.of_isSumSq _ htarget ?_ le_rfl⟩
  refine (totalDegree_sub _ _).trans (max_le ?_ (empiricalMoment_degree Y I μ))
  exact (totalDegree_mul _ _).trans (by simpa using normPower_degree (d := d) (s := s))

end

end ListDecoding
