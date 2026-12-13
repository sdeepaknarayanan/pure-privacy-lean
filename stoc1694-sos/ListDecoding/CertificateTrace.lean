module

public import ListDecoding.DecoderMomentTransfer

/-! Evaluation of the cancellation and root proofs for the A.64 trace bound. -/

@[expose] public section

open MvPolynomial SoS
open scoped BigOperators

namespace ListDecoding.CertificateTrace

variable {σ : Type*} {d D : ℕ}

/-- A fixed-cap square proves cancellation with a linear residual loss. -/
theorem cancel_of_local {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    {δ K E : ℝ} (hδ : 0 ≤ δ) (hK : 0 < K) (hOne : L 1 = 1)
    (hpos : LocalCertificate L D 1 δ) (H : MvPolynomial σ ℝ)
    (hD : 2 * H.totalDegree ≤ D) (hUpper : L (H ^ 2) ≤ K * L H + E) :
    L H ≤ K + (E + δ * coeffNorm1 (H - C K) ^ 2) / K := by
  have hTest : (H - C K).totalDegree ≤ H.totalDegree :=
    (totalDegree_sub _ _).trans (by simp)
  have hLower := decoder_local_square_lower (p := H - C K) hδ hpos (by
    simp only [totalDegree_one]
    omega)
  have hLin (a : ℝ) (x : MvPolynomial σ ℝ) : L (C a * x) = a * L x := by
    rw [C_mul', map_smul, smul_eq_mul]
  have hConst (a : ℝ) : L (C a) = a := by
    rw [← mul_one (C a), hLin, hOne, mul_one]
  have hId : (H - C K) ^ 2 = H ^ 2 - C (2 * K) * H + C (K ^ 2) := by
    rw [map_mul, map_pow, map_ofNat]
    ring
  rw [one_mul, hId, map_add, map_sub, hLin, hConst] at hLower
  have h : (L H - K) * K ≤ E + δ * coeffNorm1 (H - C K) ^ 2 := by
    linarith only [hLower, hUpper]
  linarith only [(le_div_iff₀ hK).mpr h]

theorem sumSquarePower_mul_square_lower {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    {δ B : ℝ} (hδ : 0 ≤ δ) (hpos : LocalCertificate L D 1 δ)
    (p : Fin d → MvPolynomial σ ℝ) (b : ℕ)
    (hpD : ∀ i, (p i).totalDegree ≤ b) (hpB : ∀ i, coeffNorm1 (p i) ≤ B)
    (j : ℕ) (x : MvPolynomial σ ℝ) (hxD : 2 * (j * b + x.totalDegree) ≤ D) :
    -(δ * ((d : ℝ) * B ^ 2) ^ j * coeffNorm1 x ^ 2) ≤
      L ((∑ i, p i ^ 2) ^ j * x ^ 2) := by
  induction j generalizing x with
  | zero =>
    have h := decoder_local_square_lower (p := x) hδ hpos (by
      simpa only [zero_mul, zero_add, totalDegree_one] using hxD)
    simpa only [pow_zero, mul_one, one_mul] using h
  | succ j ih =>
    let q := ∑ i, p i ^ 2
    let e := δ * ((d : ℝ) * B ^ 2) ^ j * (B * coeffNorm1 x) ^ 2
    have hEach (i : Fin d) : -e ≤ L (q ^ j * (p i * x) ^ 2) := by
      have hdeg : (p i * x).totalDegree ≤ b + x.totalDegree :=
        (totalDegree_mul _ _).trans (add_le_add (hpD i) le_rfl)
      have hx : 2 * (j * b + (p i * x).totalDegree) ≤ D := by
        rw [show (j + 1) * b = j * b + b by rw [Nat.add_mul, Nat.one_mul]] at hxD
        omega
      have h := ih (p i * x) hx
      have hn := coeffNorm1_mul_le_of_le (hpB i) (le_rfl : coeffNorm1 x ≤ coeffNorm1 x)
      have hnorm := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (coeffNorm1_nonneg _) hn 2)
        (by positivity : 0 ≤ δ * ((d : ℝ) * B ^ 2) ^ j)
      exact (neg_le_neg hnorm).trans h
    have hId : q ^ (j + 1) * x ^ 2 = ∑ i, q ^ j * (p i * x) ^ 2 := by
      rw [pow_succ q]
      conv_lhs => rw [show q = ∑ i, p i ^ 2 by rfl, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    change -(δ * ((d : ℝ) * B ^ 2) ^ (j + 1) * coeffNorm1 x ^ 2) ≤ L (q ^ (j + 1) * x ^ 2)
    rw [hId, map_sum]
    calc
      _ = ∑ _ : Fin d, -e := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [pow_succ]
        unfold e
        ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => hEach i

/-- A power lies above its tangent. This form keeps the nonnegative powers
that are later expanded as products of the squares defining the norm. -/
theorem sumPowerTangent {S : Type*} [CommRing S] (q c : S) (k : ℕ) :
    (∑ j ∈ Finset.range k, ((k - j : ℕ) : S) * c ^ (k - 1 - j) * (q ^ j * (q - c) ^ 2)) =
      q ^ (k + 1) - ((k + 1 : ℕ) : S) * c ^ k * q + (k : S) * c ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.add_sub_cancel]
    have hTerms :
        (∑ j ∈ Finset.range k, ((k + 1 - (j + 1) : ℕ) : S) * c ^ (k + 1 - 1 - (j + 1)) *
          (q ^ (j + 1) * (q - c) ^ 2)) =
          q * ∑ j ∈ Finset.range k, ((k - j : ℕ) : S) * c ^ (k - 1 - j) *
          (q ^ j * (q - c) ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [show k + 1 - (j + 1) = k - j by omega,
        show k + 1 - 1 - (j + 1) = k - 1 - j by omega, pow_succ q j]
      ring
    simp only [Nat.add_sub_cancel] at hTerms
    rw [hTerms, ih, pow_succ q (k + 1), pow_succ c (k + 1), pow_succ c k]
    push_cast
    ring

/-- Apply the sum-of-squares root argument with its exact evaluated defect. -/
theorem trace_le_of_power {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    {δ B K E : ℝ} (hδ : 0 ≤ δ) (hK : 0 < K) (hOne : L 1 = 1)
    (hpos : LocalCertificate L D 1 δ)
    (p : Fin d → MvPolynomial σ ℝ) (b k : ℕ)
    (hpD : ∀ i, (p i).totalDegree ≤ b) (hpB : ∀ i, coeffNorm1 (p i) ≤ B)
    (hD : 2 * ((k + 1) * b) ≤ D)
    (hPower : L ((∑ i, p i ^ 2) ^ (k + 1)) ≤ K ^ (k + 1) + E) :
    let q := ∑ i, p i ^ 2
    let excess := δ * coeffNorm1 (q - C K) ^ 2 * ∑ j ∈ Finset.range k,
      ((k - j : ℕ) : ℝ) * K ^ (k - 1 - j) * ((d : ℝ) * B ^ 2) ^ j
    L q ≤ K + (E + excess) / (((k : ℝ) + 1) * K ^ k) := by
  intro q excess
  let A := (d : ℝ) * B ^ 2
  let a (j : ℕ) := ((k - j : ℕ) : ℝ) * K ^ (k - 1 - j)
  let x := q - C K
  have hq : q.totalDegree ≤ 2 * b := by
    apply totalDegree_finsetSum_le
    intro i _
    exact totalDegree_pow_le_of_le 2 (hpD i)
  have hx : x.totalDegree ≤ 2 * b :=
    (totalDegree_sub _ _).trans (max_le hq (by simp))
  have hLin (r : ℝ) (z : MvPolynomial σ ℝ) : L (C r * z) = r * L z := by
    rw [C_mul', map_smul, smul_eq_mul]
  have hConst (r : ℝ) : L (C r) = r := by
    rw [← mul_one (C r), hLin, hOne, mul_one]
  have hEach (j : ℕ) (hj : j ∈ Finset.range k) :
      -(δ * coeffNorm1 x ^ 2 * (a j * A ^ j)) ≤ L (C (a j) * (q ^ j * x ^ 2)) := by
    have hD' : 2 * (j * b + x.totalDegree) ≤ D := by
      have hj' := Finset.mem_range.mp hj
      apply le_trans _ hD
      apply Nat.mul_le_mul_left 2
      calc
        _ ≤ j * b + 2 * b := add_le_add le_rfl hx
        _ = (j + 2) * b := by rw [Nat.add_mul]
        _ ≤ _ := Nat.mul_le_mul_right b (by omega)
    have h := sumSquarePower_mul_square_lower hδ hpos p b hpD hpB j x hD'
    have ha : 0 ≤ a j := by unfold a; positivity
    rw [hLin]
    have hh := mul_le_mul_of_nonneg_left h ha
    change a j * -(δ * A ^ j * coeffNorm1 x ^ 2) ≤ _ at hh
    convert hh using 1
    ring
  have hEval :
      -excess ≤ L (∑ j ∈ Finset.range k, C (a j) * (q ^ j * x ^ 2)) := by
    have h := Finset.sum_le_sum (s := Finset.range k) hEach
    rw [map_sum]
    change -(δ * coeffNorm1 x ^ 2 * ∑ j ∈ Finset.range k, a j * A ^ j) ≤ _
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact h
  have hId :
      (∑ j ∈ Finset.range k, C (a j) * (q ^ j * x ^ 2)) =
        q ^ (k + 1) - C (((k : ℝ) + 1) * K ^ k) * q + C ((k : ℝ) * K ^ (k + 1)) := by
    unfold x
    have h₁ : C (((k : ℝ) + 1) * K ^ k) =
        ((k + 1 : ℕ) : MvPolynomial σ ℝ) * (C K) ^ k := by
      rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; rfl, map_mul, map_natCast, map_pow]
    have h₂ : C ((k : ℝ) * K ^ (k + 1)) =
        (k : MvPolynomial σ ℝ) * (C K) ^ (k + 1) := by
      rw [map_mul, map_natCast, map_pow]
    rw [h₁, h₂, ← sumPowerTangent]
    apply Finset.sum_congr rfl
    intro j _
    simp only [a, map_mul, map_natCast, map_pow]
  rw [hId, map_add, map_sub, hLin, hConst] at hEval
  have hDiv : 0 < ((k : ℝ) + 1) * K ^ k := by positivity
  have hPower' : L (q ^ (k + 1)) ≤ K ^ (k + 1) + E := hPower
  rw [pow_succ K] at hEval hPower'
  have h := (le_div_iff₀ hDiv).mpr (show
    (L q - K) * (((k : ℝ) + 1) * K ^ k) ≤ E + excess by linarith only [hEval, hPower'])
  linarith only [h]

/-- The A.64 trace conclusion from the evaluated moment relation at the
residual direction. Both losses are linear in the local residuals. -/
theorem trace_le_of_momentRelation {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    {δ B K E : ℝ} (hδ : 0 ≤ δ) (hK : 0 < K) (hOne : L 1 = 1)
    (hpos : LocalCertificate L D 1 δ)
    (p : Fin d → MvPolynomial σ ℝ) (b k : ℕ)
    (hpD : ∀ i, (p i).totalDegree ≤ b) (hpB : ∀ i, coeffNorm1 (p i) ≤ B)
    (hD : 4 * ((k + 1) * b) ≤ D)
    (hMoment : L ((∑ i, p i ^ 2) ^ (2 * k + 2)) ≤ K ^ (k + 1) *
      L ((∑ i, p i ^ 2) ^ (k + 1)) + E) :
    let q := ∑ i, p i ^ 2
    let E₁ := (E + δ * coeffNorm1 (q ^ (k + 1) - C (K ^ (k + 1))) ^ 2) / K ^ (k + 1)
    let E₂ := δ * coeffNorm1 (q - C K) ^ 2 * ∑ j ∈ Finset.range k,
      ((k - j : ℕ) : ℝ) * K ^ (k - 1 - j) * ((d : ℝ) * B ^ 2) ^ j
    L q ≤ K + (E₁ + E₂) / (((k : ℝ) + 1) * K ^ k) := by
  intro q E₁ E₂
  have hq : q.totalDegree ≤ 2 * b := by
    apply totalDegree_finsetSum_le
    intro i _
    exact totalDegree_pow_le_of_le 2 (hpD i)
  have hPower := totalDegree_pow_le_of_le (k + 1) hq
  have hD' : 2 * (q ^ (k + 1)).totalDegree ≤ D := by
    refine (Nat.mul_le_mul_left 2 hPower).trans ?_
    convert hD using 1
    ring
  have hSq : (q ^ (k + 1)) ^ 2 = q ^ (2 * k + 2) := by
    rw [← pow_mul]
    congr 1
    omega
  have hCancel := cancel_of_local hδ (pow_pos hK (k + 1)) hOne hpos (q ^ (k + 1)) hD'
    (by rw [hSq]; exact hMoment)
  exact trace_le_of_power hδ hK hOne hpos p b k hpD hpB (by omega) hCancel

end ListDecoding.CertificateTrace
