import SparseMean.Deficit.ApproxSound

/-!
# A polynomial bound on the error constant `mainK` (`DEFICIT.md` §5.3)

`SparseMean.Deficit.ApproxSound` proves Lemma 10.6 for approximate satisfaction with the error
`a * mainK ι X Xs T u μs ρ`, an expression in coefficient norms. Here `mainK` is bounded uniformly
over unit vectors `u` by an explicit polynomial in `n`, `d` and the data bounds.

Write `S = R∞ + R + 1`, where `|X_{i,b}|, |X⋆_{i,b}| ≤ R∞` and `|μ⋆_b| ≤ R`. With `‖u‖ = 1`
every `|u_b| ≤ 1`, so `|cᵢ| = |⟨X⋆ᵢ - μ⋆, u⟩| ≤ dS` and `‖xᵢ‖₁ ≤ dS`. Each piece is bounded through
`‖·‖₂ ≤ ‖·‖₁` and the submultiplicativity of `‖·‖₁`, with `κ_T ≤ 2n` for `0 ≤ T ≤ n`:

* `csK ≤ 18 B²` when every `‖fᵢ‖₁ ≤ B`,
* `selK ≤ (6n + 1)(dS)²`, `replK ≤ 2 (dS)²`, `n⁻¹ ‖r_B‖ nullK ≤ 12 (dS)²`,
* `mainK ≤ (36 n + 132)(dS)² ≤ Kmain n d R∞ R := 132 (n + 1) d² S²` (`mainK_le`).

`pEA_sound_poly` is `pEA_sound` for the DK encoding with the uniform error
`Eb = (8/5) a (3 Zdk + Kmain)`, and `pEA_sound_explicit` replaces `Zdk` by the polynomial of
`Zdk_le`.
-/

open MvPolynomial SoS
open scoped BigOperators

noncomputable section

namespace SparseMean.Deficit

variable {n d : ℕ}

/-- **The polynomial bound on `mainK`**: `132 (n + 1) d² (R∞ + R + 1)²`. -/
def Kmain (n d : ℕ) (Rinf R : ℝ) : ℝ := 132 * ((n : ℝ) + 1) * ((d : ℝ) * (Rinf + R + 1)) ^ 2

theorem Kmain_nonneg (n d : ℕ) (Rinf R : ℝ) : 0 ≤ Kmain n d Rinf R := by
  unfold Kmain; positivity

/-- The explicit polynomial of `Zdk_le`. -/
def ZdkPoly (d k : ℕ) (η : ℝ) : ℝ :=
  |1 + η * Real.log (1 / η)| + 4 * (d : ℝ) ^ 2 + (5 * d + 1) * (2 * d + 1 : ℝ) ^ 4 +
    (d + 2 * k + 2) * (2 * d + 1 : ℝ) ^ 6

/-! ### Elementary bounds -/

theorem abs_le_one_of_norm_eq_one {u : Vec d} (hu : ‖u‖ = 1) (b : Fin d) : |u b| ≤ 1 := by
  have := PiLp.norm_apply_le u b
  rw [Real.norm_eq_abs] at this
  linarith

theorem one_div_mul_cast_le (n : ℕ) : 1 / (n : ℝ) * n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · rw [one_div, inv_mul_cancel₀ (by positivity)]

theorem coeffNorm_cardPolyR_le_two_mul {ι : Type} {T : ℝ} (hT0 : 0 ≤ T) (hTn : T ≤ n) :
    coeffNorm (cardPolyR (n := n) (d := d) (ι := ι) T) ≤ 2 * n := by
  have h := coeffNorm_cardPolyR_le (n := n) (d := d) (ι := ι) T
  rw [abs_of_nonpos (by linarith)] at h
  linarith

/-- An average of polynomials of `‖·‖₁ ≤ B` has `‖·‖₁ ≤ B`. -/
theorem coeffNorm1_avg_le {σ : Type} (g : Fin n → MvPolynomial σ ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ i, coeffNorm1 (g i) ≤ B) : coeffNorm1 (C (1 / n : ℝ) * ∑ i, g i) ≤ B := by
  rw [coeffNorm1_C_mul, abs_of_nonneg (by positivity)]
  have h1 : coeffNorm1 (∑ i, g i) ≤ n * B :=
    (coeffNorm1_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hg i).trans (le_of_eq (by simp)))
  calc 1 / (n : ℝ) * coeffNorm1 (∑ i, g i) ≤ 1 / n * (n * B) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (1 / n * n) * B := by ring
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right (one_div_mul_cast_le n) hB
    _ = B := one_mul B

section Data

variable {ι : Type} {X Xs : Fin n → Vec d} {u μs : Vec d} {Rinf R : ℝ}

/-- `|⟨X⋆ᵢ - μ⋆, u⟩| ≤ dS`. -/
theorem abs_inner_le (hR0 : 0 ≤ Rinf) (hR : 0 ≤ R) (hXs : ∀ i b, |Xs i b| ≤ Rinf)
    (hμ : ∀ b, |μs b| ≤ R) (hu : ‖u‖ = 1) (i : Fin n) :
    |inner ℝ (Xs i - μs) u| ≤ d * (Rinf + R + 1) := by
  rw [inner_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb : ∀ b ∈ (Finset.univ : Finset (Fin d)), |(Xs i - μs) b * u b| ≤ Rinf + R + 1 :=
    fun b _ => by
      rw [abs_mul, PiLp.sub_apply]
      have h1 : |Xs i b - μs b| ≤ Rinf + R := (abs_sub _ _).trans (add_le_add (hXs i b) (hμ b))
      have h2 := abs_le_one_of_norm_eq_one hu b
      nlinarith [abs_nonneg (Xs i b - μs b), abs_nonneg (u b)]
  exact (Finset.sum_le_sum hb).trans (le_of_eq (by simp; ring))

/-- `‖xᵢ‖₁ ≤ dS`. -/
theorem coeffNorm1_xL_le (hR0 : 0 ≤ Rinf) (hμ : ∀ b, |μs b| ≤ R) (hu : ‖u‖ = 1) (i : Fin n) :
    coeffNorm1 (xL (ι := ι) u μs i) ≤ d * (Rinf + R + 1) := by
  unfold xL
  refine (coeffNorm1_sum_le _ _).trans ?_
  have hb : ∀ b ∈ (Finset.univ : Finset (Fin d)),
      coeffNorm1 (C (u b) * (yP (n := n) (ι := ι) i b - C (μs b))) ≤ Rinf + R + 1 := fun b _ => by
    rw [coeffNorm1_C_mul]
    have h1 : coeffNorm1 (yP (n := n) (d := d) (ι := ι) i b - C (μs b)) ≤ 1 + R :=
      coeffNorm1_sub_le_of_le (le_of_eq (by rw [yP, coeffNorm1_X]))
        (by rw [coeffNorm1_C]; exact hμ b)
    have h2 := abs_le_one_of_norm_eq_one hu b
    nlinarith [abs_nonneg (u b), coeffNorm1_nonneg (yP (n := n) (d := d) (ι := ι) i b - C (μs b))]
  exact (Finset.sum_le_sum hb).trans (le_of_eq (by simp; ring))

theorem coeffNorm1_bP_le (X Xs : Fin n → Vec d) (i : Fin n) :
    coeffNorm1 (bP (d := d) (ι := ι) (wStar X Xs) i) ≤ 2 := by
  unfold bP
  refine (coeffNorm1_sub_le _ _).trans ?_
  rw [coeffNorm1_one, coeffNorm1_C_mul, wP, coeffNorm1_X, abs_of_nonneg (wStar_nonneg X Xs i)]
  linarith [wStar_le_one X Xs i]

/-- `∑_b |u_b| (1 + |X_{i,b}|) ≤ dS`. -/
theorem sum_null_le (hR : 0 ≤ R) (hX : ∀ i b, |X i b| ≤ Rinf) (hu : ‖u‖ = 1) (i : Fin n) :
    ∑ b, |u b| * (1 + |X i b|) ≤ d * (Rinf + R + 1) := by
  have hb : ∀ b ∈ (Finset.univ : Finset (Fin d)), |u b| * (1 + |X i b|) ≤ Rinf + R + 1 :=
    fun b _ => by
      have h2 := abs_le_one_of_norm_eq_one hu b
      have := hX i b
      nlinarith [abs_nonneg (u b), abs_nonneg (X i b)]
  exact (Finset.sum_le_sum hb).trans (le_of_eq (by simp; ring))

theorem nullK_le (hR : 0 ≤ R) (hX : ∀ i b, |X i b| ≤ Rinf) (hu : ‖u‖ = 1) :
    nullK X u ≤ n * (d * (Rinf + R + 1)) :=
  (Finset.sum_le_sum fun i _ => sum_null_le hR hX hu i).trans (le_of_eq (by simp))

/-- `csK ≤ 18 B²` when every `‖fᵢ‖₁ ≤ B` and `0 ≤ T ≤ n`. -/
theorem csK_le {T : ℝ} (hT0 : 0 ≤ T) (hTn : T ≤ n) (f : Fin n → MvPolynomial (PVar n d ι) ℝ)
    {B : ℝ} (hf : ∀ i, coeffNorm1 (f i) ≤ B) : csK T f ≤ 18 * B ^ 2 := by
  have hκ := coeffNorm_cardPolyR_le_two_mul (n := n) (d := d) (ι := ι) hT0 hTn
  have hκ0 := coeffNorm_nonneg (cardPolyR (n := n) (d := d) (ι := ι) T)
  have hG : ∑ i, ∑ j, coeffNorm ((f i - f j) ^ 2) ≤ n * (n * (4 * B ^ 2)) := by
    have h : ∀ i j, coeffNorm ((f i - f j) ^ 2) ≤ 4 * B ^ 2 := fun i j =>
      (coeffNorm_le_coeffNorm1 _).trans ((coeffNorm1_pow_le_of_le
        (coeffNorm1_sub_le_of_le (hf i) (hf j)) 2).trans (le_of_eq (by ring)))
    exact (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j).trans
      (le_of_eq (by simp))
  have hF : ∑ i, coeffNorm (f i ^ 2) ≤ n * B ^ 2 := by
    have h : ∀ i, coeffNorm (f i ^ 2) ≤ B ^ 2 := fun i =>
      (coeffNorm_le_coeffNorm1 _).trans (coeffNorm1_pow_le_of_le (hf i) 2)
    exact (Finset.sum_le_sum fun i _ => h i).trans (le_of_eq (by simp))
  have hF0 : 0 ≤ ∑ i, coeffNorm (f i ^ 2) := Finset.sum_nonneg fun _ _ => coeffNorm_nonneg _
  unfold csK
  rw [show (2 : ℝ) / n = 2 * (1 / n) by ring]
  generalize ∑ i, ∑ j, coeffNorm ((f i - f j) ^ 2) = G at hG ⊢
  generalize ∑ i, coeffNorm (f i ^ 2) = F at hF hF0 ⊢
  generalize coeffNorm (cardPolyR (n := n) (d := d) (ι := ι) T) = κ at hκ hκ0 ⊢
  have ht := one_div_mul_cast_le n
  have ht0 : 0 ≤ 1 / (n : ℝ) * n := by positivity
  set m := 1 / (n : ℝ) with hm
  have hm0 : 0 ≤ m := by positivity
  have hin : 2 * G + 2 * (κ + 2 * n) * F ≤ 16 * (n : ℝ) ^ 2 * B ^ 2 := by
    have h1 : (κ + 2 * n) * F ≤ (4 * n) * (n * B ^ 2) :=
      mul_le_mul (by linarith) hF hF0 (by positivity)
    nlinarith
  have hmn2 : (m * n) ^ 2 ≤ 1 := by nlinarith
  calc m ^ 2 * (2 * G + 2 * (κ + 2 * n) * F) + 2 * m * F
      ≤ m ^ 2 * (16 * (n : ℝ) ^ 2 * B ^ 2) + 2 * m * (n * B ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hin (by positivity))
          (mul_le_mul_of_nonneg_left hF (by positivity))
    _ = 16 * B ^ 2 * (m * n) ^ 2 + 2 * B ^ 2 * (m * n) := by ring
    _ ≤ 16 * B ^ 2 * 1 + 2 * B ^ 2 * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hmn2 (by positivity))
          (mul_le_mul_of_nonneg_left ht (by positivity))
    _ = 18 * B ^ 2 := by ring

/-- `selK ≤ (6n + 1)(dS)²`. -/
theorem selK_le {T : ℝ} (hT0 : 0 ≤ T) (hTn : T ≤ n) (hR0 : 0 ≤ Rinf) (hR : 0 ≤ R)
    (hXs : ∀ i b, |Xs i b| ≤ Rinf) (hμ : ∀ b, |μs b| ≤ R) (hu : ‖u‖ = 1) :
    selK ι T Xs u μs ≤ (6 * n + 1) * (d * (Rinf + R + 1)) ^ 2 := by
  have hκ := coeffNorm_cardPolyR_le_two_mul (n := n) (d := d) (ι := ι) hT0 hTn
  have hκ0 := coeffNorm_nonneg (cardPolyR (n := n) (d := d) (ι := ι) T)
  have hc : ∑ i, inner ℝ (Xs i - μs) u ^ 2 ≤ n * (d * (Rinf + R + 1)) ^ 2 := by
    have h : ∀ i, inner ℝ (Xs i - μs) u ^ 2 ≤ (d * (Rinf + R + 1)) ^ 2 := fun i => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_inner_le hR0 hR hXs hμ hu i) 2
    exact (Finset.sum_le_sum fun i _ => h i).trans (le_of_eq (by simp))
  have hc0 : 0 ≤ ∑ i, inner ℝ (Xs i - μs) u ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold selK
  generalize ∑ i, inner ℝ (Xs i - μs) u ^ 2 = Cs at hc hc0 ⊢
  generalize coeffNorm (cardPolyR (n := n) (d := d) (ι := ι) T) = κ at hκ hκ0 ⊢
  have hQ0 : 0 ≤ ((d : ℝ) * (Rinf + R + 1)) ^ 2 := sq_nonneg _
  generalize ((d : ℝ) * (Rinf + R + 1)) ^ 2 = Q at hc hQ0 ⊢
  calc 1 / (n : ℝ) * Cs * (κ + 4 * n + 1) ≤ 1 / n * (n * Q) * (6 * n + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity)) (by linarith)
          (by positivity) (by positivity)
    _ = (1 / n * n) * (Q * (6 * n + 1)) := by ring
    _ ≤ 1 * (Q * (6 * n + 1)) :=
        mul_le_mul_of_nonneg_right (one_div_mul_cast_le n) (by positivity)
    _ = (6 * n + 1) * Q := by ring

/-- `replK ≤ 2 (dS)²`. -/
theorem replK_le (hR0 : 0 ≤ Rinf) (hR : 0 ≤ R) (hX : ∀ i b, |X i b| ≤ Rinf)
    (hXs : ∀ i b, |Xs i b| ≤ Rinf) (hμ : ∀ b, |μs b| ≤ R) (hu : ‖u‖ = 1) :
    replK ι X Xs u μs ≤ 2 * (d * (Rinf + R + 1)) ^ 2 := by
  have hS : 0 ≤ (d : ℝ) * (Rinf + R + 1) := by positivity
  have h : ∀ i, coeffNorm (xL (ι := ι) u μs i + C (inner ℝ (Xs i - μs) u)) *
      ∑ b, |u b| * (1 + |X i b|) ≤ 2 * (d * (Rinf + R + 1)) ^ 2 := fun i => by
    have h1 : coeffNorm (xL (ι := ι) u μs i + C (inner ℝ (Xs i - μs) u)) ≤
        2 * (d * (Rinf + R + 1)) :=
      (coeffNorm_le_coeffNorm1 _).trans ((coeffNorm1_add_le_of_le (b := d * (Rinf + R + 1)) (coeffNorm1_xL_le hR0 hμ hu i)
        (by rw [coeffNorm1_C]; exact abs_inner_le hR0 hR hXs hμ hu i)).trans (le_of_eq (by ring)))
    calc coeffNorm (xL (ι := ι) u μs i + C (inner ℝ (Xs i - μs) u)) *
          ∑ b, |u b| * (1 + |X i b|) ≤ 2 * (d * (Rinf + R + 1)) * (d * (Rinf + R + 1)) :=
          mul_le_mul h1 (sum_null_le hR hX hu i)
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 2 * (d * (Rinf + R + 1)) ^ 2 := by ring
  unfold replK
  have hsum := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i).trans
    (le_of_eq (by simp : ∑ _i : Fin n, 2 * ((d : ℝ) * (Rinf + R + 1)) ^ 2 =
      n * (2 * (d * (Rinf + R + 1)) ^ 2)))
  calc 1 / (n : ℝ) * ∑ i, coeffNorm (xL (ι := ι) u μs i + C (inner ℝ (Xs i - μs) u)) *
        ∑ b, |u b| * (1 + |X i b|) ≤ 1 / n * (n * (2 * (d * (Rinf + R + 1)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1 / n * n) * (2 * (d * (Rinf + R + 1)) ^ 2) := by ring
    _ ≤ 1 * (2 * (d * (Rinf + R + 1)) ^ 2) :=
        mul_le_mul_of_nonneg_right (one_div_mul_cast_le n) (by positivity)
    _ = 2 * (d * (Rinf + R + 1)) ^ 2 := one_mul _

/-- `‖r_B‖₁ ≤ 12 dS`. -/
theorem coeffNorm1_rBA_le (hR0 : 0 ≤ Rinf) (hR : 0 ≤ R) (hXs : ∀ i b, |Xs i b| ≤ Rinf)
    (hμ : ∀ b, |μs b| ≤ R) (hu : ‖u‖ = 1) :
    coeffNorm1 (rBA (ι := ι) X Xs u μs) ≤ 12 * (d * (Rinf + R + 1)) := by
  have hS : 0 ≤ (d : ℝ) * (Rinf + R + 1) := by positivity
  have hc := abs_inner_le hR0 hR hXs hμ hu
  have hx := coeffNorm1_xL_le (n := n) (ι := ι) hR0 hμ hu
  have hcbar : |cbarA Xs u μs| ≤ d * (Rinf + R + 1) := by
    have h := coeffNorm1_avg_le (σ := Fin 1) (fun i => C (inner ℝ (Xs i - μs) u)) hS
      (fun i => by rw [coeffNorm1_C]; exact hc i)
    rwa [← map_sum, ← C_mul, coeffNorm1_C] at h
  have hP1 : coeffNorm1 (P1A (ι := ι) X Xs u μs) ≤ 2 * (d * (Rinf + R + 1)) :=
    coeffNorm1_avg_le _ (by positivity) fun i =>
      coeffNorm1_mul_le_of_le (coeffNorm1_bP_le X Xs i) (hx i)
  have hP2 : coeffNorm1 (P2A (ι := ι) X Xs u μs) ≤ 2 * (d * (Rinf + R + 1)) :=
    coeffNorm1_avg_le _ (by positivity) fun i =>
      coeffNorm1_mul_le_of_le (coeffNorm1_bP_le X Xs i) (by rw [coeffNorm1_C]; exact hc i)
  have hN : coeffNorm1 (NA (ι := ι) X Xs u μs) ≤ 2 * (d * (Rinf + R + 1)) := by
    refine coeffNorm1_avg_le _ (by positivity) fun i => ?_
    rw [coeffNorm1_C_mul, abs_of_nonneg (wStar_nonneg X Xs i)]
    have h1 : coeffNorm1 (wP (d := d) (ι := ι) i * (xL u μs i - C (inner ℝ (Xs i - μs) u))) ≤
        1 * (d * (Rinf + R + 1) + d * (Rinf + R + 1)) :=
      coeffNorm1_mul_le_of_le (le_of_eq (by rw [wP, coeffNorm1_X]))
        (coeffNorm1_sub_le_of_le (hx i) (by rw [coeffNorm1_C]; exact hc i))
    have h2 := wStar_le_one X Xs i
    have h3 := wStar_nonneg X Xs i
    nlinarith [coeffNorm1_nonneg
      (wP (d := d) (ι := ι) i * (xL u μs i - C (inner ℝ (Xs i - μs) u)))]
  unfold rBA
  have h2 : (2 : MvPolynomial (PVar n d ι) ℝ) = C 2 := (map_ofNat C 2).symm
  rw [h2]
  have hin : coeffNorm1 (C (cbarA Xs u μs) + P1A (ι := ι) X Xs u μs - P2A X Xs u μs) ≤
      |cbarA Xs u μs| + 2 * (d * (Rinf + R + 1)) + 2 * (d * (Rinf + R + 1)) :=
    coeffNorm1_sub_le_of_le (coeffNorm1_add_le_of_le (le_of_eq (coeffNorm1_C _)) hP1) hP2
  refine (coeffNorm1_add_le _ _).trans ?_
  rw [coeffNorm1_C_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

/-- **The polynomial bound on `mainK`**: for data with coordinates at most `R∞`, `|μ⋆_b| ≤ R`,
a unit vector `u`, `0 ≤ T ≤ n` and `0 ≤ ρ ≤ 1`, `mainK ≤ 132 (n + 1) d² (R∞ + R + 1)²`. -/
theorem mainK_le {T ρ : ℝ} (hT0 : 0 ≤ T) (hTn : T ≤ n) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hR0 : 0 ≤ Rinf) (hR : 0 ≤ R) (hX : ∀ i b, |X i b| ≤ Rinf) (hXs : ∀ i b, |Xs i b| ≤ Rinf)
    (hμ : ∀ b, |μs b| ≤ R) (hu : ‖u‖ = 1) :
    mainK ι X Xs T u μs ρ ≤ Kmain n d Rinf R := by
  have hS : 0 ≤ (d : ℝ) * (Rinf + R + 1) := by positivity
  have hQ0 : 0 ≤ ((d : ℝ) * (Rinf + R + 1)) ^ 2 := sq_nonneg _
  -- the first term
  have h1 : 1 / (n : ℝ) * coeffNorm (rBA (ι := ι) X Xs u μs) * nullK X u ≤
      12 * (d * (Rinf + R + 1)) ^ 2 := by
    have hr := (coeffNorm_le_coeffNorm1 _).trans (coeffNorm1_rBA_le (ι := ι) (X := X) hR0 hR hXs hμ hu)
    have hnull := nullK_le hR hX hu
    have hnull0 : 0 ≤ nullK X u := Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by positivity
    calc 1 / (n : ℝ) * coeffNorm (rBA (ι := ι) X Xs u μs) * nullK X u ≤
          1 / n * (12 * (d * (Rinf + R + 1))) * (n * (d * (Rinf + R + 1))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr (by positivity)) hnull hnull0 (by positivity)
      _ = (1 / n * n) * (12 * (d * (Rinf + R + 1)) ^ 2) := by ring
      _ ≤ 1 * (12 * (d * (Rinf + R + 1)) ^ 2) :=
          mul_le_mul_of_nonneg_right (one_div_mul_cast_le n) (by positivity)
      _ = 12 * (d * (Rinf + R + 1)) ^ 2 := one_mul _
  -- the Cauchy–Schwarz terms
  have h2 : csK T (xL (n := n) (ι := ι) u μs) ≤ 18 * (d * (Rinf + R + 1)) ^ 2 :=
    csK_le hT0 hTn _ fun i => coeffNorm1_xL_le hR0 hμ hu i
  have h3 : csK T (fun i => (C (inner ℝ (Xs i - μs) u) : MvPolynomial (PVar n d ι) ℝ)) ≤
      18 * (d * (Rinf + R + 1)) ^ 2 :=
    csK_le hT0 hTn _ fun i => by rw [coeffNorm1_C]; exact abs_inner_le hR0 hR hXs hμ hu i
  -- the `ρ` terms
  have hrep := replK_le (ι := ι) hR0 hR hX hXs hμ hu
  have hsel := selK_le (ι := ι) hT0 hTn hR0 hR hXs hμ hu
  have h4 : ρ * (replK ι X Xs u μs + selK ι T Xs u μs) ≤
      (6 * n + 3) * (d * (Rinf + R + 1)) ^ 2 := by
    have hY : replK ι X Xs u μs + selK ι T Xs u μs ≤ (6 * n + 3) * (d * (Rinf + R + 1)) ^ 2 := by
      linarith
    have hY0 : 0 ≤ (6 * (n : ℝ) + 3) * (d * (Rinf + R + 1)) ^ 2 := by positivity
    nlinarith
  have h5 : ρ * selK ι T Xs u μs ≤ (6 * n + 1) * (d * (Rinf + R + 1)) ^ 2 := by
    have hY0 : 0 ≤ (6 * (n : ℝ) + 1) * (d * (Rinf + R + 1)) ^ 2 := by positivity
    nlinarith
  have hnQ : 0 ≤ (n : ℝ) * (d * (Rinf + R + 1)) ^ 2 := by positivity
  unfold mainK Kmain
  nlinarith

end Data

/-! ### Lemma 10.6, part 2, with the polynomial error -/

section Sound

variable {k : ℕ} {X Xs : Fin n → Vec d} {T : ℕ} {a : ℝ}
  {E : PseudoExpectation (PVar n d (DKAux d k)) 8}

/-- **Lemma 10.6, part 2, for approximate satisfaction of the DK encoding, with a polynomial
error**: for data with coordinates at most `R∞` and `‖μ⋆‖ ≤ R`, every `x` with
`‖x - Ẽ[μ]‖_{2,k} ≤ ψ(η)` has
`‖x - μ⋆‖_{2,k} ≤ (1 + √(20 + 10 C_res)) ψ(ρ) + √((8/5) a (3 Zdk + Kmain))`. -/
theorem pEA_sound_poly {ηc η Cres Rinf R : ℝ} {μs : Vec d}
    (hE : E.ApproxSatisfies (progSystemA (dkEncoding n d k ηc).eqs X (T : ℝ)) a) (ha : 0 ≤ a)
    (hn0 : (0 : ℝ) < n) (hη : 0 < η) (hρ8 : η + T / n ≤ 1 / 8) (hC : 0 ≤ Cres)
    (hres : Resilient k η Cres μs Xs) (hX : IsCorruption η Xs X)
    (hηc : ηc * Real.log (1 / ηc) ≤ 2 * (η * Real.log (1 / η)))
    (hR0 : 0 ≤ Rinf) (hXb : ∀ i b, |X i b| ≤ Rinf) (hXsb : ∀ i b, |Xs i b| ≤ Rinf)
    (hμ : ‖μs‖ ≤ R) (x : Vec d) (hx : sparseNorm k (x - pEMean E) ≤ psi η) :
    sparseNorm k (x - μs) ≤ (1 + Real.sqrt (20 + 10 * Cres)) * psi (η + T / n) +
      Real.sqrt (8 / 5 * a * (3 * Zdk n d k ηc + Kmain n d Rinf R)) := by
  have hTn0 : (0 : ℝ) ≤ T / n := by positivity
  have hρ0 : 0 ≤ η + T / n := by linarith
  have hρ1 : η + T / n ≤ 1 := by linarith
  have hTn : (T : ℝ) ≤ n := by
    have h : (T : ℝ) / n ≤ 1 := by linarith
    rwa [div_le_one hn0] at h
  have hR : 0 ≤ R := (norm_nonneg _).trans hμ
  have hμb : ∀ b, |μs b| ≤ R := fun b => by
    have := PiLp.norm_apply_le μs b
    rw [Real.norm_eq_abs] at this
    linarith
  have hZ := Zdk_nonneg (n := n) (d := d) (k := k) ηc
  have hK0 := Kmain_nonneg n d Rinf R
  refine pEA_sound hE ha hn0 hη hρ8 hC hres hX (s := 1 + ηc * Real.log (1 / ηc))
    (e₀ := a * Zdk n d k ηc) (by linarith) (by positivity)
    (fun u hu hs => pEA_P2 hE ha u hu hs) (fun u hu hs => ?_) x hx
  have hm := mainK_le (ι := DKAux d k) (X := X) (Xs := Xs) (T := (T : ℝ)) (ρ := η + T / n)
    (Nat.cast_nonneg T) hTn hρ0 hρ1 hR0 hR hXb hXsb hμb hu
  have h1 : (η + T / n) * (a * Zdk n d k ηc) ≤ a * Zdk n d k ηc :=
    mul_le_of_le_one_left (by positivity) hρ1
  have h2 : a * mainK (DKAux d k) X Xs (T : ℝ) u μs (η + T / n) ≤ a * Kmain n d Rinf R :=
    mul_le_mul_of_nonneg_left hm ha
  nlinarith

/-- **`pEA_sound_poly` with the explicit polynomial of `Zdk_le`**:
`√((8/5) a (3 ZdkPoly + Kmain))` with
`ZdkPoly = |1 + η̂ log(1/η̂)| + 4d² + (5d + 1)(2d + 1)⁴ + (d + 2k + 2)(2d + 1)⁶`. -/
theorem pEA_sound_explicit {ηc η Cres Rinf R : ℝ} {μs : Vec d}
    (hE : E.ApproxSatisfies (progSystemA (dkEncoding n d k ηc).eqs X (T : ℝ)) a) (ha : 0 ≤ a)
    (hn0 : (0 : ℝ) < n) (hη : 0 < η) (hρ8 : η + T / n ≤ 1 / 8) (hC : 0 ≤ Cres)
    (hres : Resilient k η Cres μs Xs) (hX : IsCorruption η Xs X)
    (hηc : ηc * Real.log (1 / ηc) ≤ 2 * (η * Real.log (1 / η)))
    (hR0 : 0 ≤ Rinf) (hXb : ∀ i b, |X i b| ≤ Rinf) (hXsb : ∀ i b, |Xs i b| ≤ Rinf)
    (hμ : ‖μs‖ ≤ R) (x : Vec d) (hx : sparseNorm k (x - pEMean E) ≤ psi η) :
    sparseNorm k (x - μs) ≤ (1 + Real.sqrt (20 + 10 * Cres)) * psi (η + T / n) +
      Real.sqrt (8 / 5 * a * (3 * ZdkPoly d k ηc + Kmain n d Rinf R)) := by
  have h := pEA_sound_poly hE ha hn0 hη hρ8 hC hres hX hηc hR0 hXb hXsb hμ x hx
  have hZ := Zdk_le (n := n) (d := d) (k := k) ηc
  have hs : Real.sqrt (8 / 5 * a * (3 * Zdk n d k ηc + Kmain n d Rinf R)) ≤
      Real.sqrt (8 / 5 * a * (3 * ZdkPoly d k ηc + Kmain n d Rinf R)) := by
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold ZdkPoly
    linarith
  linarith

end Sound

end SparseMean.Deficit
