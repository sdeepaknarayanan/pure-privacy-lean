module

public import MaxCut.AlgLaw

@[expose] public section

/-!
# Bounds on the data seen by the walk and the decoder

For weights `b = weightsOf s z` (`0 ≤ bᵢ`, `bᵢ² ≤ n`) and signs `Z = ±1/s`:

* `abs_sketch_le`: every valid functional has sketch coordinates at most `n³/s`;
* `norm_sketch_le`: its sketch has norm at most `n³`;
* `cut_coeff_le`, `pen_coeff_le`: the coefficient sums of the score problem are at most `n²` and
  `lp (n³ + |vₗ|)`.
-/

set_option autoImplicit false

open SoS.Solver PurePrivacy1694 PurePrivacy1694.SBMPartial PurePrivacy1694.SBMPartial.Grid

namespace MaxCut

open Classical

variable {n k : ℕ}

theorem weightsOf_nonneg' {s : ℕ} (z : Fin n → Fin n) (i : Fin n) : (0 : ℝ) ≤ br (weightsOf s z) i := by
  simp only [br]; exact_mod_cast weightsOf_nonneg s z i

theorem weightsOf_sq_le_n {s : ℕ} (hs : 0 < s) (z : Fin n → Fin n) (i : Fin n) :
    (br (weightsOf s z) i) ^ 2 ≤ n := by
  refine (weightsOf_sq_le hs z i).trans ?_
  exact_mod_cast (z i).isLt.le

theorem abs_signZ {s : ℕ} (hs : 0 < s) (ξ : Fin (s ^ 2) → Fin n → Fin n → Bool) (l i j) :
    |(Zr (signZ s ξ)) l i j| = 1 / s := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  simp only [Zr, signZ]
  split_ifs <;> push_cast <;> rw [abs_div] <;> simp [abs_of_pos hsR]

theorem abs_mul_le_of_sq {x y : ℝ} {c : ℝ} (hx : x ^ 2 ≤ c) (hy : y ^ 2 ≤ c) : |x * y| ≤ c := by
  rw [abs_mul]
  nlinarith [abs_nonneg x, abs_nonneg y, sq_abs x, sq_abs y, sq_nonneg (|x| - |y|)]

/-- Every valid functional has sketch coordinates at most `n³/s`. -/
theorem abs_sketch_le {s : ℕ} (hs : 0 < s) (ξ : Fin (s ^ 2) → Fin n → Fin n → Bool) {w : ℕ}
    (hw : 0 < 3 * n ^ 2 * w) (z : Fin n → Fin n) {L : Fnl n} {d : ℕ} (hL : Valid L d) (hd : 2 ≤ d)
    (l : Fin (s ^ 2)) :
    |sketch (Zr (signZ s ξ)) (weightS (br (weightsOf (3 * n ^ 2 * w) z)) * pmom L *
      weightS (br (weightsOf (3 * n ^ 2 * w) z))) l| ≤ n ^ 3 / s := by
  set b := br (weightsOf (3 * n ^ 2 * w) z)
  have hX := pmom_inElliptope hL hd
  have hterm : ∀ i j, |(Zr (signZ s ξ)) l i j * (b i * pmom L i j * b j)| ≤ n / s := by
    intro i j
    rw [abs_mul, abs_signZ hs]
    have h1 : |b i * b j| ≤ n := abs_mul_le_of_sq (weightsOf_sq_le_n hw z i) (weightsOf_sq_le_n hw z j)
    have h2 : |pmom L i j| ≤ 1 := abs_entry_le_one hX i j
    have : |b i * pmom L i j * b j| ≤ n := by
      rw [show b i * pmom L i j * b j = (b i * b j) * pmom L i j by ring, abs_mul]
      nlinarith [abs_nonneg (b i * b j), abs_nonneg (pmom L i j)]
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right this (by positivity)
  have e : sketch (Zr (signZ s ξ)) (weightS b * pmom L * weightS b) l =
      ∑ i, ∑ j, (Zr (signZ s ξ)) l i j * (b i * pmom L i j * b j) := by
    simp only [sketch, PiLp.toLp_apply, frob, weightS, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [e]
  calc |∑ i, ∑ j, (Zr (signZ s ξ)) l i j * (b i * pmom L i j * b j)|
      ≤ ∑ i, ∑ j, |(Zr (signZ s ξ)) l i j * (b i * pmom L i j * b j)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (n / s : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = n ^ 3 / s := by simp; ring

/-- Every valid functional has sketch norm at most `n³`. -/
theorem norm_sketch_le {s : ℕ} (hs : 0 < s) (ξ : Fin (s ^ 2) → Fin n → Fin n → Bool) {w : ℕ}
    (hw : 0 < 3 * n ^ 2 * w) (z : Fin n → Fin n) {L : Fnl n} {d : ℕ} (hL : Valid L d) (hd : 2 ≤ d) :
    ‖sketch (Zr (signZ s ξ)) (weightS (br (weightsOf (3 * n ^ 2 * w) z)) * pmom L *
      weightS (br (weightsOf (3 * n ^ 2 * w) z)))‖ ≤ n ^ 3 := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
  calc ∑ l, ‖sketch (Zr (signZ s ξ)) (weightS (br (weightsOf (3 * n ^ 2 * w) z)) * pmom L *
        weightS (br (weightsOf (3 * n ^ 2 * w) z))) l‖ ^ 2
      ≤ ∑ _l : Fin (s ^ 2), ((n : ℝ) ^ 3 / s) ^ 2 := Finset.sum_le_sum fun l _ ↦ by
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_sketch_le hs ξ hw z hL hd l) 2
    _ = ((n : ℝ) ^ 3) ^ 2 := by simp; field_simp

/-- Grid points are in the box. -/
theorem abs_pointQ_le {M : ℕ} (hM : 0 < M) {R : ℚ} (hR : 0 < R) (v : Vertex k M) (l : Fin k) :
    |((pointQ R v l : ℚ) : ℝ)| ≤ (R : ℝ) := by
  have h := point_mem_scoringBox hM (show (0 : ℝ) < R by exact_mod_cast hR) v l
  rw [← vr_pointQ] at h
  simpa [vr] using h

theorem cut_coeff_le (G : SimpleGraph (Fin n)) :
    ∑ i, ∑ j, |((cutA G i j : ℚ) : ℝ)| + |((cutC G : ℚ) : ℝ)| ≤ n ^ 2 := by
  have h1 : ∑ i, ∑ j, |((cutA G i j : ℚ) : ℝ)| = numEdges G / 2 := by
    have hm := sum_adjM_one G
    have e : ∀ i j, |((cutA G i j : ℚ) : ℝ)| = adjM G i j * 1 / 4 := by
      intro i j
      simp only [cutA]
      push_cast
      rw [adjQ_cast, abs_div, abs_of_nonneg (by unfold adjM; split_ifs <;> norm_num)]
      norm_num
    calc ∑ i, ∑ j, |((cutA G i j : ℚ) : ℝ)| = ∑ i, ∑ j, adjM G i j * 1 * (1 / 4) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [e]; ring
      _ = (∑ i, ∑ j, adjM G i j * 1) * (1 / 4) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
      _ = numEdges G / 2 := by rw [hm]; ring
  have h2 : |((cutC G : ℚ) : ℝ)| = numEdges G / 2 := by
    simp only [cutC]; push_cast
    rw [abs_neg, abs_of_nonneg (by positivity)]
  rw [h1, h2]
  linarith [numEdges_le G]

theorem pen_coeff_le {s : ℕ} (hs : 0 < s) (ξ : Fin (s ^ 2) → Fin n → Fin n → Bool) {w : ℕ}
    (hw : 0 < 3 * n ^ 2 * w) (z : Fin n → Fin n) {lp : ℚ} (hlp : 0 ≤ lp) (u : Fin (s ^ 2) → ℚ)
    (l : Fin (s ^ 2)) :
    ∑ i, ∑ j, |((penA (signZ s ξ) (weightsOf (3 * n ^ 2 * w) z) lp l i j : ℚ) : ℝ)| +
      |((penC lp u l : ℚ) : ℝ)| ≤ lp * (n ^ 3 + |(u l : ℝ)|) := by
  have hlpR : (0 : ℝ) ≤ lp := by exact_mod_cast hlp
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hterm : ∀ i j, |((penA (signZ s ξ) (weightsOf (3 * n ^ 2 * w) z) lp l i j : ℚ) : ℝ)| ≤ lp * n := by
    intro i j
    have hZ := abs_signZ hs ξ l i j
    have hb := abs_mul_le_of_sq (weightsOf_sq_le_n hw z i) (weightsOf_sq_le_n hw z j)
    simp only [penA]
    push_cast
    simp only [Zr, br] at hZ hb
    rw [show (lp : ℝ) * ((signZ s ξ l i j : ℚ) : ℝ) * (weightsOf (3 * n ^ 2 * w) z i : ℝ) *
        (weightsOf (3 * n ^ 2 * w) z j : ℝ) = lp * (((signZ s ξ l i j : ℚ) : ℝ) *
          ((weightsOf (3 * n ^ 2 * w) z i : ℝ) * (weightsOf (3 * n ^ 2 * w) z j : ℝ))) by ring,
      abs_mul, abs_mul, abs_of_nonneg hlpR, hZ]
    have : 1 / (s : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hsR
    have h0 := abs_nonneg ((weightsOf (3 * n ^ 2 * w) z i : ℝ) * (weightsOf (3 * n ^ 2 * w) z j : ℝ))
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (lp : ℝ) * (1 / s * |(weightsOf (3 * n ^ 2 * w) z i : ℝ) * (weightsOf (3 * n ^ 2 * w) z j : ℝ)|)
        ≤ lp * (1 * n) := by gcongr
      _ = lp * n := by ring
  have hsum : ∑ i, ∑ j, |((penA (signZ s ξ) (weightsOf (3 * n ^ 2 * w) z) lp l i j : ℚ) : ℝ)| ≤
      lp * n ^ 3 := by
    calc _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (lp : ℝ) * n :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
      _ = lp * n ^ 3 := by simp; ring
  have hC : |((penC lp u l : ℚ) : ℝ)| = lp * |(u l : ℝ)| := by
    simp only [penC]; push_cast; rw [abs_neg, abs_mul, abs_of_nonneg hlpR]
  rw [hC]; linarith

end MaxCut
