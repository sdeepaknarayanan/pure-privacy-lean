module

public import ListDecoding.DecoderMomentTransfer

/-! Localized transfer for finite sums of squares and their powers. -/

@[expose] public section

namespace ListDecoding

open SoS MvPolynomial Finset
open scoped BigOperators

noncomputable section

/-- Repeated multiplication by a sum of squared linear forms uses one extra
degree per factor and preserves an explicit coefficient-size bound. -/
theorem decoder_square_mul_norm_power_lower {σ ι : Type*}
    (F : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (I : Finset ι) (x : ι → MvPolynomial σ ℝ)
    {D : ℕ} {e B : ℝ} (he : 0 ≤ e)
    (hx : ∀ i ∈ I, (x i).totalDegree ≤ 1) (hB : ∀ i ∈ I, coeffNorm1 (x i) ≤ B)
    (hpos : ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ D → -(e * coeffNorm1 p ^ 2) ≤ F (p ^ 2))
    (s : ℕ) (p : MvPolynomial σ ℝ) (hp : p.totalDegree + s ≤ D) :
    -(e * (I.card : ℝ) ^ s * B ^ (2 * s) * coeffNorm1 p ^ 2) ≤
      F (p ^ 2 * (∑ i ∈ I, x i ^ 2) ^ s) := by
  induction s generalizing p with
  | zero => simpa using hpos p (by omega)
  | succ s ih =>
    let V := ∑ i ∈ I, x i ^ 2
    let N : ℝ := I.card
    have hN : 0 ≤ N := by dsimp [N]; positivity
    have hBs : 0 ≤ B ^ (2 * s) := by rw [pow_mul]; positivity
    have h (i : ι) (hi : i ∈ I) :
        -(e * N ^ s * B ^ (2 * s) * (coeffNorm1 p * B) ^ 2) ≤ F ((p * x i) ^ 2 * V ^ s) := by
      have hd := totalDegree_mul p (x i)
      have h := ih (p * x i) (by have := hx i hi; omega)
      have hsize := coeffNorm1_mul_le_of_le (le_rfl : coeffNorm1 p ≤ coeffNorm1 p) (hB i hi)
      have hsq := pow_le_pow_left₀ (coeffNorm1_nonneg _) hsize 2
      exact (neg_le_neg (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ e * N ^ s * B ^ (2 * s)))).trans h
    have hs := Finset.sum_le_sum h
    rw [sum_const, nsmul_eq_mul, ← map_sum] at hs
    have heq : (∑ i ∈ I, (p * x i) ^ 2 * V ^ s) = p ^ 2 * V ^ (s + 1) := by
      calc
        _ = ∑ i ∈ I, p ^ 2 * (x i ^ 2 * V ^ s) := sum_congr rfl fun i _ => by ring
        _ = p ^ 2 * (V * V ^ s) := by rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ = _ := by rw [← pow_succ']
    rw [heq] at hs
    change N * -(e * N ^ s * B ^ (2 * s) * (coeffNorm1 p * B) ^ 2) ≤ _ at hs
    change -(e * N ^ (s + 1) * B ^ (2 * (s + 1)) * coeffNorm1 p ^ 2) ≤ _
    rw [show 2 * (s + 1) = 2 * s + 2 by omega, pow_add, pow_succ N]
    convert hs using 1
    ring

/-- Raising a quadratic norm and a projected direction to higher powers
preserves a quantitative lower bound for their difference. -/
theorem decoder_square_mul_norm_gap_lower {σ ι κ : Type*}
    (F : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (I : Finset ι) (x : ι → MvPolynomial σ ℝ)
    (J : Finset κ) (g : κ → MvPolynomial σ ℝ) (z : MvPolynomial σ ℝ)
    {D : ℕ} {e B c : ℝ} (he : 0 ≤ e) (hc : 0 ≤ c)
    (hx : ∀ i ∈ I, (x i).totalDegree ≤ 1) (hB : ∀ i ∈ I, coeffNorm1 (x i) ≤ B)
    (hg : ∀ j ∈ J, (g j).totalDegree ≤ 1 ∧ coeffNorm1 (g j) ≤ B)
    (hz : z.totalDegree ≤ 1) (hzB : coeffNorm1 z ≤ B)
    (hgap : (∑ i ∈ I, x i ^ 2) - z ^ 2 = C c * ∑ j ∈ J, g j ^ 2)
    (hpos : ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ D → -(e * coeffNorm1 p ^ 2) ≤ F (p ^ 2))
    (s : ℕ) (p : MvPolynomial σ ℝ) (hp : p.totalDegree + s ≤ D) :
    -(e * c * (J.card : ℝ) * ((I.card : ℝ) + 1) ^ s * B ^ (2 * s) * coeffNorm1 p ^ 2) ≤
      F (p ^ 2 * ((∑ i ∈ I, x i ^ 2) ^ s - z ^ (2 * s))) := by
  let V := ∑ i ∈ I, x i ^ 2
  let N : ℝ := I.card
  let M : ℝ := J.card
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hlin (a : ℝ) (q : MvPolynomial σ ℝ) : F (C a * q) = a * F q := by
    rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
  induction s generalizing p with
  | zero =>
    simp only [pow_zero, sub_self, mul_zero, map_zero, neg_nonpos]
    positivity
  | succ s ih =>
    let X := e * c * M * (N + 1) ^ s * B ^ (2 * s) * (coeffNorm1 p * B) ^ 2
    let Y := e * ((coeffNorm1 p * B ^ s) * B) ^ 2
    have hBs : 0 ≤ B ^ (2 * s) := by rw [pow_mul]; positivity
    have hX : ∀ i ∈ I, -X ≤ F ((p * x i) ^ 2 * (V ^ s - z ^ (2 * s))) := by
      intro i hi
      have hdeg := totalDegree_mul p (x i)
      have hm := ih (p * x i) (by have := hx i hi; omega)
      have hsize := coeffNorm1_mul_le_of_le (le_rfl : coeffNorm1 p ≤ coeffNorm1 p) (hB i hi)
      have hsq := pow_le_pow_left₀ (coeffNorm1_nonneg _) hsize 2
      have hn : 0 ≤ e * c * M * (N + 1) ^ s * B ^ (2 * s) := by positivity
      exact (neg_le_neg (mul_le_mul_of_nonneg_left hsq hn)).trans hm
    have hY : ∀ j ∈ J, -Y ≤ F ((p * z ^ s * g j) ^ 2) := by
      intro j hj
      have hzp := totalDegree_pow_le_of_le s hz
      have hpz := totalDegree_mul p (z ^ s)
      have hdeg := totalDegree_mul (p * z ^ s) (g j)
      obtain ⟨hd, hnorm⟩ := hg j hj
      have hm := hpos (p * z ^ s * g j) (by omega)
      have hsize := coeffNorm1_mul_le_of_le (coeffNorm1_mul_le_of_le
        (le_rfl : coeffNorm1 p ≤ coeffNorm1 p) (coeffNorm1_pow_le_of_le hzB s)) hnorm
      exact (neg_le_neg (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (coeffNorm1_nonneg _) hsize 2) he)).trans hm
    have hX' := Finset.sum_le_sum hX
    have hY' := Finset.sum_le_sum hY
    rw [sum_const, nsmul_eq_mul, ← map_sum] at hX' hY'
    have hpoly : p ^ 2 * (V ^ (s + 1) - z ^ (2 * (s + 1))) =
        (∑ i ∈ I, (p * x i) ^ 2 * (V ^ s - z ^ (2 * s))) +
          C c * (∑ j ∈ J, (p * z ^ s * g j) ^ 2) := by
      have hA : (∑ i ∈ I, (p * x i) ^ 2 * (V ^ s - z ^ (2 * s))) =
          p ^ 2 * V * (V ^ s - z ^ (2 * s)) := by
        simp_rw [mul_pow, ← Finset.sum_mul, ← Finset.mul_sum]
        rfl
      have hB : C c * (∑ j ∈ J, (p * z ^ s * g j) ^ 2) = (p * z ^ s) ^ 2 * (V - z ^ 2) := by
        simp_rw [mul_pow, ← Finset.mul_sum]
        change _ = _ * _ * (V - z ^ 2)
        rw [show V - z ^ 2 = C c * ∑ j ∈ J, g j ^ 2 from hgap]
        ring
      rw [hA, hB, pow_succ, show 2 * (s + 1) = 2 * s + 2 by omega, pow_add, mul_pow, ← pow_mul]
      rw [show s * 2 = 2 * s by omega]
      ring
    change -(e * c * M * (N + 1) ^ (s + 1) * B ^ (2 * (s + 1)) * coeffNorm1 p ^ 2) ≤
      F (p ^ 2 * (V ^ (s + 1) - z ^ (2 * (s + 1))))
    rw [hpoly, map_add, hlin]
    have hmul := mul_le_mul_of_nonneg_left hY' hc
    have hincr : 1 ≤ (N + 1) ^ s := one_le_pow₀ (by linarith only [hN])
    have hYbound : c * M * Y ≤ X := by
      have hn : 0 ≤ c * M * Y := by dsimp [Y]; positivity
      have hrel : X = (c * M * Y) * (N + 1) ^ s := by
        dsimp only [X, Y]
        rw [mul_pow (coeffNorm1 p * B ^ s) B, mul_pow (coeffNorm1 p) (B ^ s),
          ← pow_mul, show s * 2 = 2 * s by omega]
        ring
      exact hrel ▸ le_mul_of_one_le_right hn hincr
    have hrel : e * c * M * (N + 1) ^ (s + 1) * B ^ (2 * (s + 1)) * coeffNorm1 p ^ 2 =
        (N + 1) * X := by
      rw [pow_succ (N + 1), show 2 * (s + 1) = 2 * s + 2 by omega, pow_add]
      dsimp only [X]
      ring
    rw [hrel]
    change N * -X ≤ _ at hX'
    change c * (M * -Y) ≤ _ at hmul
    nlinarith only [hX', hmul, hYbound]

/-- Lagrange's identity controls the cost of replacing a vector moment by any
unit directional moment under a functional with a square defect. -/
theorem decoder_norm_power_ge_direction {σ ι : Type*}
    (F : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (I : Finset ι) (x : ι → MvPolynomial σ ℝ) (u : ι → ℝ)
    {D : ℕ} {e B : ℝ} (he : 0 ≤ e) (hB : 0 ≤ B)
    (hu : ∑ i ∈ I, u i ^ 2 = 1)
    (hx : ∀ i ∈ I, (x i).totalDegree ≤ 1) (hcoeff : ∀ i ∈ I, coeffNorm1 (x i) ≤ B)
    (hpos : ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ D → -(e * coeffNorm1 p ^ 2) ≤ F (p ^ 2))
    (s : ℕ) (hs : s ≤ D) :
    F ((∑ i ∈ I, C (u i) * x i) ^ (2 * s)) ≤ F ((∑ i ∈ I, x i ^ 2) ^ s) +
      e / 2 * (I.card : ℝ) ^ 2 * ((I.card : ℝ) + 1) ^ s *
        (max 2 (I.card : ℝ) * B) ^ (2 * s) := by
  let z := ∑ i ∈ I, C (u i) * x i
  let V := ∑ i ∈ I, x i ^ 2
  let J := I ×ˢ I
  let g := fun p : ι × ι => C (u p.1) * x p.2 - C (u p.2) * x p.1
  let Q : ℝ := max 2 (I.card : ℝ) * B
  have hu₁ (i : ι) (hi : i ∈ I) : |u i| ≤ 1 := by
    have hii := Finset.single_le_sum (f := fun j => u j ^ 2) (fun j _ => sq_nonneg (u j)) hi
    rw [hu] at hii
    nlinarith only [hii, abs_nonneg (u i), sq_abs (u i)]
  have hsize (i j : ι) (hi : i ∈ I) (hj : j ∈ I) : coeffNorm1 (C (u i) * x j) ≤ B := by
    rw [coeffNorm1_C_mul]
    calc
      _ ≤ 1 * B := mul_le_mul (hu₁ i hi) (hcoeff j hj) (coeffNorm1_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have hdeg (i j : ι) (hj : j ∈ I) : (C (u i) * x j).totalDegree ≤ 1 :=
    (totalDegree_C_mul_le _ _).trans (hx j hj)
  have hQ₂ : 2 * B ≤ Q := mul_le_mul_of_nonneg_right (le_max_left _ _) hB
  have hz : z.totalDegree ≤ 1 := totalDegree_finsetSum_le fun i hi => hdeg i i hi
  have hzQ : coeffNorm1 z ≤ Q := by
    calc
      _ ≤ (I.card : ℝ) * B := coeffNorm1_sum_le_card_mul _ _ fun i hi => hsize i i hi hi
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hB
  have hxQ : ∀ i ∈ I, coeffNorm1 (x i) ≤ Q := by
    intro i hi
    exact (hcoeff i hi).trans (by linarith only [hB, hQ₂])
  have hg : ∀ p ∈ J, (g p).totalDegree ≤ 1 ∧ coeffNorm1 (g p) ≤ Q := by
    intro p hp
    have hp' := Finset.mem_product.mp hp
    exact ⟨(totalDegree_sub _ _).trans (max_le (hdeg p.1 p.2 hp'.2) (hdeg p.2 p.1 hp'.1)),
      (coeffNorm1_sub_le_of_le (hsize p.1 p.2 hp'.1 hp'.2) (hsize p.2 p.1 hp'.2 hp'.1)).trans
        (by linarith only [hQ₂])⟩
  have hgap : V - z ^ 2 = C (1 / 2 : ℝ) * ∑ p ∈ J, g p ^ 2 := by
    have h := two_mul_lagrange I (fun i => (C (u i) : MvPolynomial σ ℝ)) x
    have hun : (∑ i ∈ I, (C (u i) : MvPolynomial σ ℝ) ^ 2) = 1 := by
      rw [← map_one C, ← hu, map_sum]
      simp only [map_pow]
    rw [hun, one_mul] at h
    change 2 * (V - z ^ 2) = _ at h
    change _ = _ * ∑ p ∈ I ×ˢ I, _
    rw [Finset.sum_product]
    have hhalf : (C (1 / 2 : ℝ) : MvPolynomial σ ℝ) * 2 = 1 := by
      rw [← map_ofNat C, ← C_mul]
      norm_num
    exact calc
      _ = 1 * (V - z ^ 2) := (one_mul _).symm
      _ = C (1 / 2 : ℝ) * (2 * (V - z ^ 2)) := by rw [← mul_assoc, hhalf]
      _ = _ := by rw [h]
  have h := decoder_square_mul_norm_gap_lower F I x J g z he (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hx hxQ hg hz hzQ hgap hpos s (1 : MvPolynomial σ ℝ) (by simpa using hs)
  change F (z ^ (2 * s)) ≤ F (V ^ s) + _
  simp only [one_pow, one_mul, map_sub, coeffNorm1_one, mul_one, J, Finset.card_product,
    Nat.cast_mul] at h
  rw [div_eq_mul_inv, pow_two]
  dsimp only [z, V, Q] at h ⊢
  linarith only [h]

/-- An unnormalized functional localized by one polynomial selector. -/
def decoderSelectedFunctional {σ : Type*} (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (w : MvPolynomial σ ℝ) : MvPolynomial σ ℝ →ₗ[ℝ] ℝ where
  toFun p := L (w * p)
  map_add' p q := by rw [mul_add, map_add]
  map_smul' a p := by rw [mul_smul_comm, map_smul]; rfl

@[simp] theorem decoderSelectedFunctional_apply {σ : Type*}
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (w p : MvPolynomial σ ℝ) :
    decoderSelectedFunctional L w p = L (w * p) := rfl

/-- The centered coordinates of the retained conditional candidate error. -/
def decoderConditionedError {σ : Type*} {d : ℕ} (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (w : MvPolynomial σ ℝ) (x : Fin d → MvPolynomial σ ℝ) : Vec d :=
  WithLp.toLp 2 fun j => decoderConditionedFunctional L w (x j)

/-- The full candidate norm goes inside the unnormalized polynomial moment.
The error has no reciprocal of the retained weight. -/
theorem decoder_retained_norm_numerator {σ : Type*} {d D : ℕ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (w : MvPolynomial σ ℝ)
    (x : Fin d → MvPolynomial σ ℝ) (k : ℕ) {δ B : ℝ}
    (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hv : 0 < L w)
    (hpos : LocalCertificate L D 1 δ)
    (hbool : LocalCertificate L D (w ^ 2 - w) δ)
    (hbool' : LocalCertificate L D (-(w ^ 2 - w)) δ)
    (hw : w.totalDegree ≤ 1) (hw₁ : coeffNorm1 w ≤ 1)
    (hxd : ∀ i, (x i).totalDegree ≤ 1) (hxB : ∀ i, coeffNorm1 (x i) ≤ B)
    (hyB : ‖decoderConditionedError L w x‖ ≤ max 2 (d : ℝ) * B)
    (hdeg : 2 + 2 * (k + 1) ≤ D) :
    L w * ‖decoderConditionedError L w x‖ ^ (2 * k + 2) ≤
      L (w * (∑ i : Fin d, x i ^ 2) ^ (k + 1)) +
        8 * δ * ((k + 1 : ℕ) : ℝ) ^ 2 * (max 2 (d : ℝ) * B) ^ (2 * k + 2) +
        δ * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ (k + 1) * (max 2 (d : ℝ) * B) ^ (2 * k + 2) +
        2 * δ * (d : ℝ) ^ (k + 1) * B ^ (2 * k + 2) := by
  let y := decoderConditionedError L w x
  let v := ‖y‖
  let s := k + 1
  let Q := max 2 (d : ℝ) * B
  let F := decoderSelectedFunctional L w
  let G := decoderConditionedFunctional L w
  let P := (∑ i : Fin d, x i ^ 2) ^ s
  have hnum : ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ s →
      -(2 * δ * coeffNorm1 p ^ 2) ≤ F (p ^ 2) := by
    intro p hp
    exact decoder_local_bool_sq_lower hδ hpos hbool hbool' hw hw₁ (by omega)
  by_cases hy : v = 0
  · have hlow := decoder_square_mul_norm_power_lower F Finset.univ x
      (e := 2 * δ) (by positivity) (fun i _ => hxd i) (fun i _ => hxB i) hnum s 1 (by simp)
    simp only [one_pow, one_mul, coeffNorm1_one, Finset.card_univ, Fintype.card_fin, mul_one] at hlow
    have h1 : 0 ≤ 8 * δ * (s : ℝ) ^ 2 * Q ^ (2 * s) := by
      rw [pow_mul Q]
      positivity
    have h2 : 0 ≤ δ * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ s * Q ^ (2 * s) := by
      rw [pow_mul Q]
      positivity
    change L w * v ^ (2 * k + 2) ≤ F P + _ + _ + _
    rw [hy, zero_pow (by omega : 2 * k + 2 ≠ 0), mul_zero]
    change 0 ≤ F P + _ + _ + _
    dsimp only [s, Q] at hlow h1 h2
    simp only [show 2 * (k + 1) = 2 * k + 2 by omega] at hlow h1 h2
    linarith only [hlow, h1, h2]
  · have hy₀ : 0 < v := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy)
    let u := fun j : Fin d => y j / v
    let z := ∑ j, C (u j) * x j
    have hysq : (∑ j : Fin d, (y j) ^ 2) = v ^ 2 := by
      exact (EuclideanSpace.real_norm_sq_eq y).symm
    have hu : (∑ j : Fin d, u j ^ 2) = 1 := by
      dsimp only [u]
      simp_rw [div_pow, div_eq_mul_inv, ← Finset.sum_mul]
      rw [hysq, mul_inv_cancel₀ (pow_ne_zero _ hy)]
    have hu₁ (j : Fin d) : |u j| ≤ 1 := by
      have h := Finset.single_le_sum (f := fun j => u j ^ 2) (fun i _ => sq_nonneg (u i)) (mem_univ j)
      rw [hu] at h
      nlinarith only [h, abs_nonneg (u j), sq_abs (u j)]
    have hz : z.totalDegree ≤ 1 := totalDegree_finsetSum_le fun i _ =>
      (totalDegree_C_mul_le _ _).trans (hxd i)
    have hzB : coeffNorm1 z ≤ Q := by
      calc
        _ ≤ (d : ℝ) * B := by
          have h (i : Fin d) (_ : i ∈ Finset.univ) : coeffNorm1 (C (u i) * x i) ≤ B := by
            rw [coeffNorm1_C_mul]
            simpa only [one_mul] using mul_le_mul (hu₁ i) (hxB i) (coeffNorm1_nonneg _) (by norm_num)
          simpa only [Finset.card_univ, Fintype.card_fin] using coeffNorm1_sum_le_card_mul _ _ h
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hB
    have hlin (a : ℝ) (p : MvPolynomial σ ℝ) : G (C a * p) = a * G p := by
      rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
    have hzval : G z = v := by
      dsimp only [z]
      rw [map_sum]
      simp_rw [hlin, show ∀ i : Fin d, G (x i) = y i from fun i => rfl]
      have hsum : (∑ j : Fin d, u j * y j) = (∑ j : Fin d, (y j) ^ 2) * v⁻¹ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        dsimp only [u]
        rw [div_eq_mul_inv]
        ring
      rw [hsum, hysq]
      field_simp
    have hG : |G z| ≤ Q := by rw [hzval, abs_of_nonneg hy₀.le]; exact hyB
    have hJ := decoder_weightedJensen_of_local w z k hv hδ hpos hbool hbool' hw hw₁ hz hzB hG hdeg
    change L w * G z ^ (2 * k + 2) ≤ F (z ^ (2 * k + 2)) + _ at hJ
    rw [hzval] at hJ
    have hD := decoder_norm_power_ge_direction F Finset.univ x u (e := 2 * δ)
      (by positivity) hB hu (fun i _ => hxd i) (fun i _ => hxB i) hnum s le_rfl
    simp only [Finset.card_univ, Fintype.card_fin] at hD
    change F (z ^ (2 * s)) ≤ F P + 2 * δ / 2 * (d : ℝ) ^ 2 *
      ((d : ℝ) + 1) ^ s * Q ^ (2 * s) at hD
    have h3 : 0 ≤ 2 * δ * (d : ℝ) ^ s * B ^ (2 * s) := by
      rw [pow_mul B]
      positivity
    change L w * v ^ (2 * k + 2) ≤ F P + _ + _ + _
    dsimp only [s, Q] at hD hJ h3
    simp only [show 2 * (k + 1) = 2 * k + 2 by omega] at hD h3
    nlinarith only [hJ, hD, h3]

end

end ListDecoding
