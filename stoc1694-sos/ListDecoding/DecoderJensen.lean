module

public import ListDecoding.Statement

/-! A quantitative tangent-square certificate for approximate numerical Jensen. -/

@[expose] public section

namespace ListDecoding

open MvPolynomial SoS

noncomputable section

private def weightedSquares {σ : Type*} (parts : List (ℕ × MvPolynomial σ ℝ)) :
    MvPolynomial σ ℝ :=
  (parts.map fun p => (p.1 : MvPolynomial σ ℝ) * p.2 ^ 2).sum

private def tangentParts {σ : Type*} (z c : MvPolynomial σ ℝ) :
    ℕ → List (ℕ × MvPolynomial σ ℝ)
  | 0 => []
  | k + 1 =>
    (tangentParts z c k).map (fun p => (p.1, z * p.2)) ++
      [(k + 1, c ^ k * (z ^ 2 - c ^ 2))]

private theorem weightedSquares_append {σ : Type*} (l r : List (ℕ × MvPolynomial σ ℝ)) :
    weightedSquares (l ++ r) = weightedSquares l + weightedSquares r := by
  simp [weightedSquares]

private theorem weightedSquares_singleton {σ : Type*} (p : ℕ × MvPolynomial σ ℝ) :
    weightedSquares [p] = (p.1 : MvPolynomial σ ℝ) * p.2 ^ 2 := by
  simp [weightedSquares]

private theorem weightedSquares_mul {σ : Type*} (z : MvPolynomial σ ℝ)
    (parts : List (ℕ × MvPolynomial σ ℝ)) :
    weightedSquares (parts.map fun p => (p.1, z * p.2)) = z ^ 2 * weightedSquares parts := by
  induction parts with
  | nil => simp [weightedSquares]
  | cons p rest ih =>
    change (p.1 : MvPolynomial σ ℝ) * (z * p.2) ^ 2 +
        weightedSquares (rest.map fun p => (p.1, z * p.2)) =
      z ^ 2 * ((p.1 : MvPolynomial σ ℝ) * p.2 ^ 2 + weightedSquares rest)
    rw [ih]
    ring

private theorem tangentParts_length {σ : Type*} (z c : MvPolynomial σ ℝ) (k : ℕ) :
    (tangentParts z c k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [tangentParts, ih]

private theorem tangentParts_eq {σ : Type*} (z c : MvPolynomial σ ℝ) (k : ℕ) :
    weightedSquares (tangentParts z c k) +
      ((k + 1 : ℕ) : MvPolynomial σ ℝ) * (c ^ k * (z - c)) ^ 2 =
      z ^ (2 * k + 2) - ((2 * k + 2 : ℕ) : MvPolynomial σ ℝ) * c ^ (2 * k + 1) * z +
        ((2 * k + 1 : ℕ) : MvPolynomial σ ℝ) * c ^ (2 * k + 2) := by
  induction k with
  | zero =>
    simp [tangentParts, weightedSquares]
    ring
  | succ k ih =>
    rw [tangentParts, weightedSquares_append, weightedSquares_mul, weightedSquares_singleton]
    push_cast at ih ⊢
    linear_combination z ^ 2 * ih

private theorem pow_mul_sub_bounds {σ : Type*} {z c : MvPolynomial σ ℝ} {d : ℕ}
    (hz : z.totalDegree ≤ d) (hc : c.totalDegree ≤ d) {D : ℝ}
    (hzD : coeffNorm1 z ≤ D) (hcD : coeffNorm1 c ≤ D) (k r : ℕ) :
    (c ^ k * (z ^ r - c ^ r)).totalDegree ≤ (k + r) * d ∧
      coeffNorm1 (c ^ k * (z ^ r - c ^ r)) ≤ 2 * D ^ (k + r) := by
  have hz' := totalDegree_pow_le_of_le r hz
  have hc' := totalDegree_pow_le_of_le r hc
  have hck := totalDegree_pow_le_of_le k hc
  have hdiff := coeffNorm1_sub_le_of_le (coeffNorm1_pow_le_of_le hzD r)
    (coeffNorm1_pow_le_of_le hcD r)
  constructor
  · rw [Nat.add_mul]
    exact (totalDegree_mul _ _).trans
      (Nat.add_le_add hck ((totalDegree_sub _ _).trans (max_le hz' hc')))
  · calc
      _ ≤ D ^ k * (D ^ r + D ^ r) :=
        coeffNorm1_mul_le_of_le (coeffNorm1_pow_le_of_le hcD k) hdiff
      _ = _ := by rw [pow_add]; ring

private theorem tangentParts_bounds {σ : Type*} {z c : MvPolynomial σ ℝ} {d : ℕ}
    (hz : z.totalDegree ≤ d) (hc : c.totalDegree ≤ d) {D : ℝ}
    (hzD : coeffNorm1 z ≤ D) (hcD : coeffNorm1 c ≤ D) (k : ℕ) :
    ∀ p ∈ tangentParts z c k, p.1 ≤ k ∧ p.2.totalDegree ≤ (k + 1) * d ∧
      coeffNorm1 p.2 ≤ 2 * D ^ (k + 1) := by
  induction k with
  | zero => simp [tangentParts]
  | succ k ih =>
    intro p hp
    simp only [tangentParts, List.mem_append, List.mem_map, List.mem_singleton] at hp
    rcases hp with ⟨q, hq, rfl⟩ | rfl
    · obtain ⟨hw, hdeg, hnorm⟩ := ih q hq
      refine ⟨hw.trans (Nat.le_succ _), (totalDegree_mul _ _).trans ?_, ?_⟩
      · rw [show k + 1 + 1 = 1 + (k + 1) by omega, Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add hz hdeg
      · calc
          _ ≤ D * (2 * D ^ (k + 1)) := coeffNorm1_mul_le_of_le hzD hnorm
          _ = _ := by rw [pow_succ]; ring
    · exact ⟨le_rfl, pow_mul_sub_bounds hz hc hzD hcD k 2⟩

private theorem eval_weightedSquares_lower {σ : Type*} (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (parts : List (ℕ × MvPolynomial σ ℝ)) {B : ℝ}
    (h : ∀ p ∈ parts, B ≤ L ((p.1 : MvPolynomial σ ℝ) * p.2 ^ 2)) :
    (parts.length : ℝ) * B ≤ L (weightedSquares parts) := by
  induction parts with
  | nil => simp [weightedSquares]
  | cons p rest ih =>
    have hp := h p List.mem_cons_self
    have hr := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    change ((rest.length + 1 : ℕ) : ℝ) * B ≤
      L ((p.1 : MvPolynomial σ ℝ) * p.2 ^ 2 + weightedSquares rest)
    rw [map_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith only [hp, hr]

/-- The even-power tangent gap at a polynomial has an explicit local square
defect. Both polynomials have degree at most d. -/
theorem decoder_tangentGap_lower {σ : Type*} (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (z c : MvPolynomial σ ℝ) (k d : ℕ) {D e : ℝ}
    (hz : z.totalDegree ≤ d) (hc : c.totalDegree ≤ d)
    (hzD : coeffNorm1 z ≤ D) (hcD : coeffNorm1 c ≤ D) (he : 0 ≤ e)
    (hpos : ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ (k + 1) * d →
      -(e * coeffNorm1 p ^ 2) ≤ L (p ^ 2)) :
    -(4 * e * ((k + 1 : ℕ) : ℝ) ^ 2 * D ^ (2 * k + 2)) ≤
      L (z ^ (2 * k + 2) - ((2 * k + 2 : ℕ) : MvPolynomial σ ℝ) * c ^ (2 * k + 1) * z +
        ((2 * k + 1 : ℕ) : MvPolynomial σ ℝ) * c ^ (2 * k + 2)) := by
  let parts := tangentParts z c k ++ [(k + 1, c ^ k * (z - c))]
  have hlen : parts.length = k + 1 := by simp [parts, tangentParts_length]
  have hbound (p : ℕ × MvPolynomial σ ℝ) (hp : p ∈ parts) :
      p.1 ≤ k + 1 ∧ p.2.totalDegree ≤ (k + 1) * d ∧ coeffNorm1 p.2 ≤ 2 * D ^ (k + 1) := by
    simp only [parts, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · obtain ⟨hw, hdeg, hsize⟩ := tangentParts_bounds hz hc hzD hcD k p hp
      exact ⟨hw.trans (Nat.le_succ _), hdeg, hsize⟩
    · simpa using (show k + 1 ≤ k + 1 ∧ _ from ⟨le_rfl,
        pow_mul_sub_bounds hz hc hzD hcD k 1⟩)
  have hlin (a : ℝ) (p : MvPolynomial σ ℝ) : L (C a * p) = a * L p := by
    rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
  have hD : 0 ≤ D := (coeffNorm1_nonneg z).trans hzD
  let s := 2 * D ^ (k + 1)
  let u := ((k + 1 : ℕ) : ℝ)
  have hbnd (p : ℕ × MvPolynomial σ ℝ) (hp : p ∈ parts) :
      -(e * s ^ 2 * u) ≤ L ((p.1 : MvPolynomial σ ℝ) * p.2 ^ 2) := by
    obtain ⟨hw, hd, hn⟩ := hbound p hp
    have hw' : (p.1 : ℝ) ≤ u := by dsimp [u]; exact_mod_cast hw
    have hs : coeffNorm1 p.2 ^ 2 ≤ s ^ 2 :=
      pow_le_pow_left₀ (coeffNorm1_nonneg _) hn 2
    have hε := mul_le_mul_of_nonneg_left hs he
    have hh : -(e * s ^ 2) ≤ L (p.2 ^ 2) := by linarith only [hε, hpos _ hd]
    rw [← C_eq_natCast, hlin]
    calc
      _ ≤ (p.1 : ℝ) * (-(e * s ^ 2)) := by
        have he' : 0 ≤ e * s ^ 2 := by positivity
        nlinarith only [mul_le_mul_of_nonneg_left hw' he']
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
  have hlow := eval_weightedSquares_lower L parts hbnd
  rw [hlen] at hlow
  have heq : weightedSquares parts =
      z ^ (2 * k + 2) - ((2 * k + 2 : ℕ) : MvPolynomial σ ℝ) * c ^ (2 * k + 1) * z +
        ((2 * k + 1 : ℕ) : MvPolynomial σ ℝ) * c ^ (2 * k + 2) := by
    dsimp only [parts]
    rw [weightedSquares_append, weightedSquares_singleton]
    exact tangentParts_eq z c k
  have hsize : s ^ 2 = 4 * D ^ (2 * k + 2) := by
    dsimp [s]
    rw [mul_pow, ← pow_mul, show (k + 1) * 2 = 2 * k + 2 by omega]
    norm_num
  rw [heq, hsize] at hlow
  convert hlow using 1
  unfold u
  ring

/-- Quantitative Jensen for an even power under a normalized functional with
an additive square-positivity defect. The gap uses only bounded-degree squares. -/
theorem decoder_approximateJensen {σ : Type*} (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (hL : L 1 = 1) (z : MvPolynomial σ ℝ) (k : ℕ) {D e : ℝ}
    (hz : z.totalDegree ≤ 1) (hzD : coeffNorm1 z ≤ D) (hb : |L z| ≤ D) (he : 0 ≤ e)
    (hpos : ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ k + 1 →
      -(e * coeffNorm1 p ^ 2) ≤ L (p ^ 2)) :
    (L z) ^ (2 * k + 2) ≤ L (z ^ (2 * k + 2)) + 4 * e * ((k + 1 : ℕ) : ℝ) ^ 2 * D ^ (2 * k + 2) := by
  let b := L z
  let c : MvPolynomial σ ℝ := C b
  have hc : c.totalDegree ≤ 1 := by simp [c]
  have hcD : coeffNorm1 c ≤ D := by simpa [c, b] using hb
  have hlow := decoder_tangentGap_lower L z c k 1 hz hc hzD hcD he
    (by simpa only [mul_one] using hpos)
  have hlin (a : ℝ) (p : MvPolynomial σ ℝ) : L (C a * p) = a * L p := by
    rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
  have hconst (a : ℝ) : L (C a) = a := by
    have hh := hlin a 1
    rwa [mul_one, hL, mul_one] at hh
  simp only [c, ← C_pow, ← C_eq_natCast, ← C_mul, map_add, map_sub, hlin, hconst] at hlow
  have hb' : b ^ (2 * k + 1) * b = b ^ (2 * k + 2) := (pow_succ _ _).symm
  change b ^ (2 * k + 2) ≤ _
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hlow ⊢
  have hbdef : L z = b := rfl
  rw [hbdef, mul_assoc (2 * (k : ℝ) + 2) (b ^ (2 * k + 1)) b, hb'] at hlow
  have hval : L (z ^ (2 * k + 2)) - (2 * (k : ℝ) + 2) * b ^ (2 * k + 2) +
        (2 * (k : ℝ) + 1) * b ^ (2 * k + 2) = L (z ^ (2 * k + 2)) - b ^ (2 * k + 2) := by ring
  rw [hval] at hlow
  linarith only [hlow]

/-- Multiply by the retained selector and divide by its first moment. -/
def decoderConditionedFunctional {σ : Type*} (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (w : MvPolynomial σ ℝ) : MvPolynomial σ ℝ →ₗ[ℝ] ℝ where
  toFun p := L (w * p) / L w
  map_add' p q := by rw [mul_add, map_add, add_div]
  map_smul' a p := by
    simp only [RingHom.id_apply, mul_smul_comm, map_smul, smul_eq_mul]
    ring

@[simp] theorem decoderConditionedFunctional_apply {σ : Type*} (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (w p : MvPolynomial σ ℝ) :
    decoderConditionedFunctional L w p = L (w * p) / L w := rfl

/-- The scalar Jensen numerator keeps the unconditioned error scale after multiplication
by the retained weight. This controls the conditioned directional power step. -/
theorem decoder_weightedJensen_numerator {σ : Type*} (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (w z : MvPolynomial σ ℝ) (k : ℕ) {D δ A B : ℝ}
    (hv : 0 < L w) (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hz : z.totalDegree ≤ 1) (hzD : coeffNorm1 z ≤ D)
    (hb : |decoderConditionedFunctional L w z| ≤ D)
    (hpos : ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ k + 1 →
      -(δ * A * coeffNorm1 p ^ 2) ≤ L ((w * p) ^ 2))
    (hbool : ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ k + 1 →
      |L (w * p ^ 2) - L ((w * p) ^ 2)| ≤ δ * B * coeffNorm1 p ^ 2) :
    L w * (decoderConditionedFunctional L w z) ^ (2 * k + 2) ≤
      L (w * z ^ (2 * k + 2)) +
        4 * δ * (A + B) * ((k + 1 : ℕ) : ℝ) ^ 2 * D ^ (2 * k + 2) := by
  let Li := decoderConditionedFunctional L w
  let v := L w
  let e := δ * (A + B) / v
  have hv' : 0 < v := hv
  have hL : Li 1 = 1 := by
    simp only [Li, decoderConditionedFunctional_apply, mul_one]
    exact div_self hv.ne'
  have he : 0 ≤ e := div_nonneg (mul_nonneg hδ (add_nonneg hA hB)) hv'.le
  have hLi (p : MvPolynomial σ ℝ) (hp : p.totalDegree ≤ k + 1) :
      -(e * coeffNorm1 p ^ 2) ≤ Li (p ^ 2) := by
    change -(e * coeffNorm1 p ^ 2) ≤ L (w * p ^ 2) / v
    rw [le_div_iff₀ hv']
    have heq : -(e * coeffNorm1 p ^ 2) * v = -(δ * (A + B) * coeffNorm1 p ^ 2) := by
      dsimp only [e]
      field_simp
    rw [heq]
    nlinarith only [hpos p hp, (abs_le.mp (hbool p hp)).1]
  have hj := decoder_approximateJensen Li hL z k hz hzD hb he hLi
  have hmul := mul_le_mul_of_nonneg_left hj hv'.le
  change v * Li z ^ (2 * k + 2) ≤
      L (w * z ^ (2 * k + 2)) + 4 * δ * (A + B) * ((k + 1 : ℕ) : ℝ) ^ 2 * D ^ (2 * k + 2)
  convert hmul using 1
  change _ = v * (L (w * z ^ (2 * k + 2)) / v + 4 * e * ((k + 1 : ℕ) : ℝ) ^ 2 * D ^ (2 * k + 2))
  dsimp only [e]
  field_simp

end

end ListDecoding
