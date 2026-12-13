module

public import ListDecoding.CertificateSubstitution
public import ListDecoding.DecoderJensen
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Explicit bounded squares for the numerical Hölder substitute of Lemma A.61. -/

@[expose] public section

open MvPolynomial SoS
open scoped BigOperators

namespace ListDecoding.CertificateHolder

variable {σ : Type*}

/-- The tangent gap at one for a power of a square is a sum of squares
with positive integer weights. -/
theorem powerTangentSquares {S : Type*} [CommRing S] (x : S) (k : ℕ) :
    (∑ j ∈ Finset.range k, ((k - j : ℕ) : S) * (x ^ j * (x ^ 2 - 1)) ^ 2) =
      x ^ (2 * k + 2) - ((k + 1 : ℕ) : S) * x ^ 2 + (k : S) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero]
    have hTerms :
        (∑ j ∈ Finset.range k, ((k + 1 - (j + 1) : ℕ) : S) * (x ^ (j + 1) * (x ^ 2 - 1)) ^ 2) =
          x ^ 2 * ∑ j ∈ Finset.range k, ((k - j : ℕ) : S) * (x ^ j * (x ^ 2 - 1)) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [show k + 1 - (j + 1) = k - j by omega, pow_succ x j]
      ring
    rw [hTerms, ih, show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by omega, pow_add]
    push_cast
    ring

/-- The numerical tangent gap has an explicit defect for each normalized,
bounded-coefficient functional. -/
theorem powerTangent_lower (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (hOne : L 1 = 1)
    (x : MvPolynomial σ ℝ) (k : ℕ) {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hxD : x.totalDegree ≤ 1) (hxB : coeffNorm1 x ≤ B)
    (hpos : ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ k + 1 →
      -(δ * coeffNorm1 p ^ 2) ≤ L (p ^ 2)) :
    -(4 * δ * ((k : ℝ) + 1) ^ 2 * B ^ (2 * k + 2)) ≤
      L (x ^ (2 * k + 2)) - ((k : ℝ) + 1) * L (x ^ 2) + (k : ℝ) := by
  let p (j : ℕ) := x ^ j * (x ^ 2 - 1)
  let c (j : ℕ) : ℝ := (k - j : ℕ)
  let bound := 2 * B ^ (k + 1)
  let residual := δ * bound ^ 2 * ((k : ℝ) + 1)
  have hp (j : ℕ) (hj : j ∈ Finset.range k) :
      (p j).totalDegree ≤ k + 1 ∧ coeffNorm1 (p j) ≤ bound := by
    have hj' : j < k := Finset.mem_range.mp hj
    have hD := totalDegree_pow_le_of_le j hxD
    have hD₂ := totalDegree_pow_le_of_le 2 hxD
    have hD' : (x ^ 2 - 1).totalDegree ≤ 2 := by
      exact (totalDegree_sub _ _).trans (by simpa using hD₂)
    have hn₁ := coeffNorm1_pow_le_of_le hxB j
    have hn₂ : coeffNorm1 (x ^ 2 - 1) ≤ 2 * B ^ 2 := by
      have h := coeffNorm1_sub_le (x ^ 2) (1 : MvPolynomial σ ℝ)
      rw [coeffNorm1_one] at h
      have hB₂ : 1 ≤ B ^ 2 := one_le_pow₀ hB
      linarith only [h, hB₂, coeffNorm1_pow_le_of_le hxB 2]
    constructor
    · exact (totalDegree_mul _ _).trans (by omega)
    · calc
        _ ≤ B ^ j * (2 * B ^ 2) := coeffNorm1_mul_le_of_le hn₁ hn₂
        _ = 2 * B ^ (j + 2) := by rw [pow_add]; ring
        _ ≤ bound := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (by omega)) (by norm_num)
  have hc (j : ℕ) : 0 ≤ c j := Nat.cast_nonneg _
  have hc' (j : ℕ) : c j ≤ (k : ℝ) + 1 := by
    unfold c
    have hj : (k - j : ℕ) ≤ k := Nat.sub_le _ _
    have hj' : (↑(k - j) : ℝ) ≤ k := by exact_mod_cast hj
    linarith only [hj']
  have hEach (j : ℕ) (hj : j ∈ Finset.range k) :
      -residual ≤ c j * L (p j ^ 2) := by
    obtain ⟨hd, hn⟩ := hp j hj
    have hNorm := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (coeffNorm1_nonneg _) hn 2) hδ
    have hLocal : -(δ * bound ^ 2) ≤ L (p j ^ 2) := by linarith only [hNorm, hpos _ hd]
    calc
      _ ≤ c j * (-(δ * bound ^ 2)) := by
        dsimp only [residual]
        have h := mul_le_mul_of_nonneg_right (hc' j) (by positivity : 0 ≤ δ * bound ^ 2)
        linarith only [h]
      _ ≤ _ := mul_le_mul_of_nonneg_left hLocal (hc j)
  have hSum := Finset.sum_le_sum (s := Finset.range k) fun j hj => hEach j hj
  have hEq := congrArg L (powerTangentSquares x k)
  simp only [map_sum, map_add, map_sub, ← C_eq_natCast, C_mul', map_smul, smul_eq_mul] at hEq
  have h₁ : L (C (k : ℝ)) = k := by
    rw [← mul_one (C (k : ℝ)), C_mul', map_smul, hOne, smul_eq_mul, mul_one]
  have hEq' :
      (∑ j ∈ Finset.range k, c j * L (p j ^ 2)) =
        L (x ^ (2 * k + 2)) - ((k : ℝ) + 1) * L (x ^ 2) + (k : ℝ) := by
    simpa only [p, c, h₁, Nat.cast_add, Nat.cast_one] using hEq
  rw [hEq', Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hSum
  have hResidual : residual = 4 * δ * B ^ (2 * k + 2) * ((k : ℝ) + 1) := by
    unfold residual bound
    rw [mul_pow, ← pow_mul, show (k + 1) * 2 = 2 * k + 2 by omega]
    ring
  rw [hResidual] at hSum
  have hScale : (0 : ℝ) ≤ 4 * δ * B ^ (2 * k + 2) * ((k : ℝ) + 1) := by positivity
  nlinarith only [hSum, mul_nonneg hScale (show (0 : ℝ) ≤ (k : ℝ) + 1 - k by ring_nf; norm_num)]

/-- Assemble the evaluated Hölder inequality for order `2*k+2` at any
positive reference scale. Its explicit error is valid for any normalized
functional with the given local defect for squares. -/
theorem holder_of_approximateSquares (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (hOne : L 1 = 1)
    (x : MvPolynomial σ ℝ) (k : ℕ) {ell B δ : ℝ} (hell : 0 < ell) (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hxD : x.totalDegree ≤ 1) (hxB : (Real.sqrt ell)⁻¹ * coeffNorm1 x ≤ B)
    (hpos : ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ k + 1 →
      -(δ * coeffNorm1 p ^ 2) ≤ L (p ^ 2)) :
    L (x ^ 2) ≤ (((k : ℝ) + 1)⁻¹ * (ell ^ k)⁻¹) * L (x ^ (2 * k + 2)) +
      (1 - ((k : ℝ) + 1)⁻¹) * ell + 4 * δ * ((k : ℝ) + 1) * ell * B ^ (2 * k + 2) := by
  let u := C ((Real.sqrt ell)⁻¹) * x
  have huD : u.totalDegree ≤ 1 := (totalDegree_C_mul_le _ _).trans hxD
  have huB : coeffNorm1 u ≤ B := by
    simpa only [u, coeffNorm1_C_mul, abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt ell)⁻¹)] using hxB
  have hu₂ : u ^ 2 = C ell⁻¹ * x ^ 2 := by
    unfold u
    rw [mul_pow, ← map_pow, inv_pow, Real.sq_sqrt hell.le]
  have huT : u ^ (2 * k + 2) = C ((ell⁻¹) ^ (k + 1)) * x ^ (2 * k + 2) := by
    rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul u, hu₂, mul_pow, ← map_pow, ← pow_mul]
  have hLin (c : ℝ) (p : MvPolynomial σ ℝ) : L (C c * p) = c * L p := by
    rw [C_mul', map_smul, smul_eq_mul]
  have h := powerTangent_lower L hOne u k hB hδ huD huB hpos
  rw [hu₂, huT, hLin, hLin] at h
  let q := (k : ℝ) + 1
  have hq : 0 < q := by unfold q; positivity
  have hs : 0 ≤ ell / q := by positivity
  have h' := mul_le_mul_of_nonneg_left h hs
  have hA : (ell / q) * (ell⁻¹) ^ (k + 1) = q⁻¹ * (ell ^ k)⁻¹ := by
    rw [pow_succ, inv_pow]
    field_simp
  have hB' : (ell / q) * (q * ell⁻¹) = 1 := by field_simp
  have hC : (ell / q) * (k : ℝ) = (1 - q⁻¹) * ell := by
    field_simp
    unfold q
    ring
  have hErr : (ell / q) * -(4 * δ * q ^ 2 * B ^ (2 * k + 2)) =
      -(4 * δ * q * ell * B ^ (2 * k + 2)) := by field_simp
  change (ell / q) * -(4 * δ * q ^ 2 * B ^ (2 * k + 2)) ≤
    (ell / q) * ((ell⁻¹) ^ (k + 1) * L (x ^ (2 * k + 2)) -
      q * (ell⁻¹ * L (x ^ 2)) + (k : ℝ)) at h'
  have hRhs :
      (ell / q) * ((ell⁻¹) ^ (k + 1) * L (x ^ (2 * k + 2)) -
        q * (ell⁻¹ * L (x ^ 2)) + (k : ℝ)) =
      (q⁻¹ * (ell ^ k)⁻¹) * L (x ^ (2 * k + 2)) - L (x ^ 2) + (1 - q⁻¹) * ell := by
    calc
      _ = ((ell / q) * (ell⁻¹) ^ (k + 1)) * L (x ^ (2 * k + 2)) -
          ((ell / q) * (q * ell⁻¹)) * L (x ^ 2) + (ell / q) * (k : ℝ) := by ring
      _ = _ := by rw [hA, hB', hC, one_mul]
  rw [hErr, hRhs] at h'
  change L (x ^ 2) ≤ (q⁻¹ * (ell ^ k)⁻¹) * L (x ^ (2 * k + 2)) +
    (1 - q⁻¹) * ell + 4 * δ * q * ell * B ^ (2 * k + 2)
  linarith only [h']

/-- The overlap normalization keeps every admissible square nonnegative up
to the sum of the selected local row defects, rescaled by the overlap. -/
theorem conditionedSelectorSquare_lower {ι : Type*}
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (I : Finset ι) (w : ι → σ)
    {D : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hLocal : ∀ i ∈ I, LocalCertificate L D (X (w i)) δ)
    (hOverlap : 0 < L (∑ i ∈ I, X (w i)))
    (p : MvPolynomial σ ℝ) (hD : 1 + 2 * p.totalDegree ≤ D) :
    -(δ * (I.card : ℝ) / L (∑ i ∈ I, X (w i)) * coeffNorm1 p ^ 2) ≤
      decoderConditionedFunctional L (∑ i ∈ I, X (w i)) (p ^ 2) := by
  let S : MvPolynomial σ ℝ := ∑ i ∈ I, X (w i)
  have hNorm := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (coeffNorm_nonneg p) (coeffNorm_le_coeffNorm1 p) 2) hδ
  have hEach (i : ι) (hi : i ∈ I) : -(δ * coeffNorm1 p ^ 2) ≤ L (X (w i) * p ^ 2) := by
    have h := hLocal i hi p (by simpa only [totalDegree_X] using hD)
    linarith only [hNorm, h]
  have hSum := Finset.sum_le_sum (s := I) hEach
  have h : -(δ * (I.card : ℝ) * coeffNorm1 p ^ 2) ≤ L (S * p ^ 2) := by
    unfold S
    rw [Finset.sum_mul, map_sum]
    rw [Finset.sum_const, nsmul_eq_mul] at hSum
    linarith only [hSum]
  change -(δ * (I.card : ℝ) / L S * coeffNorm1 p ^ 2) ≤ L (S * p ^ 2) / L S
  apply (le_div_iff₀ hOverlap).mpr
  change 0 < L S at hOverlap
  have hEq : -(δ * (I.card : ℝ) / L S * coeffNorm1 p ^ 2) * L S =
      -(δ * (I.card : ℝ) * coeffNorm1 p ^ 2) := by field_simp
  rw [hEq]
  exact h

/-- The A.61 substitution in the notation used by the A.64 bias calculation. -/
theorem holder_of_selector_certificate {ι : Type*}
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (I : Finset ι) (w : ι → σ)
    {D t k : ℕ} (ht : t = 2 * k + 2) (hD : t + 1 ≤ D)
    {δ ell B e : ℝ} (hδ : 0 ≤ δ) (hell : 0 < ell) (hB : 1 ≤ B)
    (hLocal : ∀ i ∈ I, LocalCertificate L D (X (w i)) δ)
    (hOverlap : 0 < L (∑ i ∈ I, X (w i)))
    (x : MvPolynomial σ ℝ) (hxD : x.totalDegree ≤ 1)
    (hxB : (Real.sqrt ell)⁻¹ * coeffNorm1 x ≤ B)
    (hBudget : 4 * (δ * (I.card : ℝ) / L (∑ i ∈ I, X (w i))) * ((k : ℝ) + 1) *
      ell * B ^ t ≤ e) :
    let L' := decoderConditionedFunctional L (∑ i ∈ I, X (w i))
    L' (x ^ 2) ≤ (2 / (t : ℝ)) * ell ^ (1 - (t : ℝ) / 2) * L' (x ^ t) +
      (1 - 2 / (t : ℝ)) * ell + e := by
  let L' := decoderConditionedFunctional L (∑ i ∈ I, X (w i))
  have hOne : L' 1 = 1 := by
    simp only [L', decoderConditionedFunctional_apply, mul_one, div_self hOverlap.ne']
  have hDefect : 0 ≤ δ * (I.card : ℝ) / L (∑ i ∈ I, X (w i)) := by positivity
  have h := holder_of_approximateSquares L' hOne x k hell hB hDefect hxD hxB (fun p hp =>
    conditionedSelectorSquare_lower L I w hδ hLocal hOverlap p (by omega))
  have htR : (t : ℝ) = 2 * ((k : ℝ) + 1) := by rw [ht]; push_cast; ring
  have htC : (2 : ℝ) / t = ((k : ℝ) + 1)⁻¹ := by rw [htR]; field_simp
  have htP : 1 - (t : ℝ) / 2 = -(k : ℝ) := by rw [htR]; ring
  have hPow : ell ^ (-(k : ℝ)) = (ell ^ k)⁻¹ := by
    rw [Real.rpow_neg hell.le, Real.rpow_natCast]
  change L' (x ^ 2) ≤ (2 / (t : ℝ)) * ell ^ (1 - (t : ℝ) / 2) * L' (x ^ t) +
    (1 - 2 / (t : ℝ)) * ell + e
  rw [htC, htP, hPow, ht] at *
  linarith only [h, hBudget]

end ListDecoding.CertificateHolder
