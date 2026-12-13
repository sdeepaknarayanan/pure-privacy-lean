module

public import MaxCut.GraphMatrix

/-!
# Lemmas 9.9 and 9.10: degree perturbation and weighted objective transfer

Positive weights `b`, with `wᵢ = bᵢ²`, `S = diag(b)`, `W = ∑ᵢ wᵢ` and `a = ∑ᵢ |dᵢ - wᵢ|`.

* `degree_perturbation` (Lemma 9.9, in the paired form the paper uses): for `Y ⪰ 0` with
  `Yᵢᵢ ≤ 1`, `|⟨N, D^{1/2} Y D^{1/2} - S Y S⟩| ≤ (√(2m) + √W) √a`.
* `weighted_transfer` (Lemma 9.10): if `r_τ(G) ≤ r'`, then every `X, X'` in the elliptope satisfy
  `|q_G(X') - q_G(X)| ≤ (√r'/4) ‖S(X' - X)S‖_F + τW/2 + (√(2m) + √W) √a / 2`.

The paper bounds `⟨N, ·⟩` through nuclear norms and `‖N‖_op ≤ 1`. Here the same bounds come from
`abs_frob_mul_transpose_le` and `abs_frob_le_of_quad_le`, which only use quadratic forms.
-/

@[expose] public section

open Matrix

namespace MaxCut

open Classical

variable {n : ℕ}

/-! ### Positive semidefinite matrices and the elliptope -/

/-- `X` is symmetric and positive semidefinite, written with quadratic forms. -/
def IsPSD (X : Matrix (Fin n) (Fin n) ℝ) : Prop := X.IsSymm ∧ ∀ y, 0 ≤ y ⬝ᵥ (X *ᵥ y)

/-- The elliptope `𝒦`: positive semidefinite with unit diagonal. -/
def InElliptope (X : Matrix (Fin n) (Fin n) ℝ) : Prop := IsPSD X ∧ ∀ i, X i i = 1

theorem IsPSD.isHermitian {X : Matrix (Fin n) (Fin n) ℝ} (h : IsPSD X) : X.IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact h.1

theorem IsPSD.eigenvalue_nonneg {X : Matrix (Fin n) (Fin n) ℝ} (h : IsPSD X) (j : Fin n) :
    0 ≤ h.isHermitian.eigenvalues j := by
  set hX := h.isHermitian
  set y := eigU hX *ᵥ Pi.single j 1
  have hz : eigCoord hX y = Pi.single j 1 := by
    rw [eigCoord, mulVec_mulVec, eigU_transpose_mul, one_mulVec]
  have := h.2 y
  rw [quad_eq_sum hX, hz] at this
  simpa [Pi.single_apply] using this

/-- Every positive semidefinite matrix is `V Vᵀ`. -/
theorem IsPSD.exists_eq_mul_transpose {X : Matrix (Fin n) (Fin n) ℝ} (h : IsPSD X) :
    ∃ V : Matrix (Fin n) (Fin n) ℝ, X = V * Vᵀ := by
  set hX := h.isHermitian
  refine ⟨eigU hX * diagonal (fun j ↦ Real.sqrt (hX.eigenvalues j)), ?_⟩
  rw [transpose_mul, diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _),
    diagonal_mul_diagonal]
  have : (fun j ↦ Real.sqrt (hX.eigenvalues j) * Real.sqrt (hX.eigenvalues j)) =
      id ∘ hX.eigenvalues := by
    funext j
    exact Real.mul_self_sqrt (h.eigenvalue_nonneg j)
  rw [this, ← Matrix.mul_assoc]
  exact (specFun_id hX).symm

theorem diag_mul_transpose (V : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (V * Vᵀ) i i = ∑ k, V i k ^ 2 := by
  rw [Matrix.mul_apply]
  simp [sq]

theorem frob_diagonal_mul_self (p : Fin n → ℝ) (V : Matrix (Fin n) (Fin n) ℝ) :
    frob (diagonal p * V) (diagonal p * V) = ∑ i, p i ^ 2 * (V * Vᵀ) i i := by
  simp only [frob, diagonal_mul, diag_mul_transpose, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

theorem frob_diagonal_conj (p : Fin n → ℝ) (M X : Matrix (Fin n) (Fin n) ℝ) :
    frob (diagonal p * M * diagonal p) X = frob M (diagonal p * X * diagonal p) := by
  simp only [frob, diagonal_mul, mul_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-! ### Weights -/

variable (G : SimpleGraph (Fin n)) (b : Fin n → ℝ)

/-- `S = diag(b)`. -/
noncomputable def weightS : Matrix (Fin n) (Fin n) ℝ := diagonal b

/-- `W = ∑ᵢ bᵢ²`. -/
noncomputable def weightSum : ℝ := ∑ i, b i ^ 2

/-- `a = ∑ᵢ |dᵢ - bᵢ²|`. -/
noncomputable def degreeError : ℝ := ∑ i, |(G.degree i : ℝ) - b i ^ 2|

theorem weightSum_nonneg : 0 ≤ weightSum b := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem degreeError_nonneg : 0 ≤ degreeError G b := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The relaxed objective `q_G(X) = m/2 - ⟨A, X⟩/4`. -/
noncomputable def objective (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (numEdges G : ℝ) / 2 - frob (adjM G) X / 4

theorem frob_adjM_eq (X : Matrix (Fin n) (Fin n) ℝ) :
    frob (adjM G) X = frob (normAdj G) (sqrtDeg G * X * sqrtDeg G) := by
  rw [adjM_eq, sqrtDeg, frob_diagonal_conj]

/-! ### Lemma 9.9 -/

/-- **Lemma 9.9**, paired with any symmetric `M` with `|yᵀ M y| ≤ ‖y‖²` (the unit ball of the
operator norm, so by duality this is the paper's nuclear-norm bound): for `Y = V Vᵀ` with
`Yᵢᵢ ≤ 1` and nonnegative weights, `|⟨M, D^{1/2} Y D^{1/2} - S Y S⟩| ≤ (√(2m) + √W) √a`. -/
theorem degree_perturbation_gen (hb : ∀ i, 0 ≤ b i) {M : Matrix (Fin n) (Fin n) ℝ}
    (hN : M.IsSymm) (hq : ∀ y : Fin n → ℝ, |y ⬝ᵥ (M *ᵥ y)| ≤ y ⬝ᵥ y)
    (V : Matrix (Fin n) (Fin n) ℝ) (hY : ∀ i, (V * Vᵀ) i i ≤ 1) :
    |frob M (sqrtDeg G * (V * Vᵀ) * sqrtDeg G - weightS b * (V * Vᵀ) * weightS b)| ≤
      (Real.sqrt (2 * numEdges G) + Real.sqrt (weightSum b)) * Real.sqrt (degreeError G b) := by
  set Dh := sqrtDeg G
  set S := weightS b
  set P := (Dh - S) * V
  have hDh : Dhᵀ = Dh := by simp [Dh, sqrtDeg]
  have hS : Sᵀ = S := by simp [S, weightS]
  have hid : Dh * (V * Vᵀ) * Dh - S * (V * Vᵀ) * S = P * (Dh * V)ᵀ + S * V * Pᵀ := by
    simp only [P, transpose_mul, hDh, hS, transpose_sub, Matrix.mul_assoc, Matrix.sub_mul,
      Matrix.mul_sub]
    abel
  have hDiff : Dh - S = diagonal fun i ↦ Real.sqrt (G.degree i) - b i := by
    simp [Dh, S, sqrtDeg, weightS, diagonal_sub]
  have hYnn : ∀ i, 0 ≤ (V * Vᵀ) i i := fun i ↦ by
    rw [diag_mul_transpose]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hP : frob P P ≤ degreeError G b := by
    rw [show P = diagonal (fun i ↦ Real.sqrt (G.degree i) - b i) * V by rw [← hDiff],
      frob_diagonal_mul_self, degreeError]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hd := Real.sq_sqrt (degree_nonneg G i)
    have hs := Real.sqrt_nonneg (G.degree i : ℝ)
    set sd := Real.sqrt (G.degree i : ℝ)
    have habs : |sd - b i| ≤ sd + b i := abs_le.2 ⟨by linarith [hb i], by linarith [hb i]⟩
    calc (sd - b i) ^ 2 * (V * Vᵀ) i i ≤ (sd - b i) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (hY i) (sq_nonneg _)
      _ = |sd - b i| * |sd - b i| := by rw [mul_one, abs_mul_abs_self, sq]
      _ ≤ |sd - b i| * (sd + b i) := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
      _ = |(G.degree i : ℝ) - b i ^ 2| := by
          rw [← hd, show sd ^ 2 - b i ^ 2 = (sd - b i) * (sd + b i) by ring, abs_mul,
            abs_of_nonneg (by linarith [hb i] : 0 ≤ sd + b i)]
  have hDV : frob (Dh * V) (Dh * V) ≤ 2 * numEdges G := by
    rw [show Dh = diagonal fun i ↦ Real.sqrt (G.degree i) from rfl, frob_diagonal_mul_self,
      ← sum_degree]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.sq_sqrt (degree_nonneg G i)]
    exact (mul_le_mul_of_nonneg_left (hY i) (degree_nonneg G i)).trans (by rw [mul_one])
  have hSV : frob (S * V) (S * V) ≤ weightSum b := by
    rw [show S = diagonal b from rfl, frob_diagonal_mul_self, weightSum]
    exact Finset.sum_le_sum fun i _ ↦
      (mul_le_mul_of_nonneg_left (hY i) (sq_nonneg _)).trans (by rw [mul_one])
  rw [hid, frob_add_right]
  calc |frob M (P * (Dh * V)ᵀ) + frob M (S * V * Pᵀ)|
      ≤ frobNorm P * frobNorm (Dh * V) + frobNorm (S * V) * frobNorm P :=
        (abs_add_le _ _).trans (add_le_add (abs_frob_mul_transpose_le hN hq _ _)
          (abs_frob_mul_transpose_le hN hq _ _))
    _ ≤ Real.sqrt (degreeError G b) * Real.sqrt (2 * numEdges G) +
          Real.sqrt (weightSum b) * Real.sqrt (degreeError G b) := by
        have h1 := Real.sqrt_le_sqrt hP
        have h2 := Real.sqrt_le_sqrt hDV
        have h3 := Real.sqrt_le_sqrt hSV
        simp only [frobNorm]
        gcongr
    _ = _ := by ring

/-- **Lemma 9.9**, paired with `N`. -/
theorem degree_perturbation (hb : ∀ i, 0 ≤ b i) (V : Matrix (Fin n) (Fin n) ℝ)
    (hY : ∀ i, (V * Vᵀ) i i ≤ 1) :
    |frob (normAdj G) (sqrtDeg G * (V * Vᵀ) * sqrtDeg G - weightS b * (V * Vᵀ) * weightS b)| ≤
      (Real.sqrt (2 * numEdges G) + Real.sqrt (weightSum b)) * Real.sqrt (degreeError G b) :=
  degree_perturbation_gen G b hb (normAdj_isSymm G) (abs_quad_normAdj_le G) V hY

/-! ### Lemma 9.10 -/

/-- The part of `N` with eigenvalues of absolute value greater than `τ`. -/
noncomputable def bigPart (τ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  specFun (normAdj_isHermitian G) fun x ↦ if τ < |x| then x else 0

theorem frob_bigPart_le (τ : ℝ) :
    frob (bigPart G τ) (bigPart G τ) ≤ thresholdRank τ G := by
  rw [bigPart, frob_specFun_self, thresholdRank, Finset.card_eq_sum_ones, Nat.cast_sum,
    Finset.sum_filter]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hle := abs_eigenvalue_le (normAdj_isHermitian G)
    (c := 1) (fun y ↦ by rw [one_mul]; exact abs_quad_normAdj_le G y) j
  split_ifs with h
  · simp only [Nat.cast_one]
    rw [← sq_abs]
    nlinarith [abs_nonneg ((normAdj_isHermitian G).eigenvalues j)]
  · simp

theorem quad_smallPart_le (τ : ℝ) (hτ : 0 ≤ τ) (y : Fin n → ℝ) :
    |y ⬝ᵥ ((normAdj G - bigPart G τ) *ᵥ y)| ≤ τ * (y ⬝ᵥ y) := by
  set hN := normAdj_isHermitian G
  have hsub : normAdj G - bigPart G τ =
      specFun hN (id - fun x ↦ if τ < |x| then x else 0) := by
    conv_lhs => rw [← specFun_id hN]
    exact specFun_sub hN _ _
  rw [hsub, quad_specFun, ← sum_eigCoord_sq hN, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (sq_nonneg (eigCoord hN y j))]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  simp only [Pi.sub_apply, id]
  split_ifs with h
  · simp [hτ]
  · simpa using (not_lt.1 h)

theorem trace_conj_psd {X : Matrix (Fin n) (Fin n) ℝ} (hX : InElliptope X) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ,
      weightS b * X * weightS b = B * Bᵀ ∧ frob B B = weightSum b := by
  obtain ⟨V, hV⟩ := hX.1.exists_eq_mul_transpose
  refine ⟨weightS b * V, ?_, ?_⟩
  · rw [hV, transpose_mul, show (weightS b)ᵀ = weightS b by simp [weightS]]
    simp only [Matrix.mul_assoc]
  · rw [weightS, frob_diagonal_mul_self, ← hV, weightSum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hX.2 i, mul_one]

/-- **Lemma 9.10** (weighted objective transfer). -/
theorem weighted_transfer {τ : ℝ} (hτ : 0 ≤ τ) {r' : ℝ} (hr : (thresholdRank τ G : ℝ) ≤ r')
    (hb : ∀ i, 0 ≤ b i) {X X' : Matrix (Fin n) (Fin n) ℝ} (hX : InElliptope X)
    (hX' : InElliptope X') :
    |objective G X' - objective G X| ≤
      Real.sqrt r' / 4 * frobNorm (weightS b * (X' - X) * weightS b) + τ * weightSum b / 2 +
        (Real.sqrt (2 * numEdges G) + Real.sqrt (weightSum b)) *
          Real.sqrt (degreeError G b) / 2 := by
  set S := weightS b
  set Dh := sqrtDeg G
  set N := normAdj G
  set E := (Real.sqrt (2 * numEdges G) + Real.sqrt (weightSum b)) * Real.sqrt (degreeError G b)
  -- the two degree-perturbation terms
  obtain ⟨V, hV⟩ := hX.1.exists_eq_mul_transpose
  obtain ⟨V', hV'⟩ := hX'.1.exists_eq_mul_transpose
  have hpert : ∀ (Z U : Matrix (Fin n) (Fin n) ℝ), InElliptope Z → Z = U * Uᵀ →
      |frob N (Dh * Z * Dh - S * Z * S)| ≤ E := by
    intro Z U hZ hU
    rw [hU]
    exact degree_perturbation G b hb U fun i ↦ by rw [← hU, hZ.2 i]
  -- the main term
  set Nb := bigPart G τ
  obtain ⟨B, hB, hBn⟩ := trace_conj_psd b hX
  obtain ⟨B', hB', hBn'⟩ := trace_conj_psd b hX'
  have hsmall : |frob (N - Nb) (S * (X' - X) * S)| ≤ 2 * τ * weightSum b := by
    have hdiff : S * (X' - X) * S = S * X' * S - S * X * S := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [hdiff, frob_sub_right, hB, hB']
    have h1 := abs_frob_le_of_quad_le (quad_smallPart_le G τ hτ) B'
    have h2 := abs_frob_le_of_quad_le (quad_smallPart_le G τ hτ) B
    rw [hBn'] at h1
    rw [hBn] at h2
    calc |frob (N - Nb) (B' * B'ᵀ) - frob (N - Nb) (B * Bᵀ)|
        ≤ |frob (N - Nb) (B' * B'ᵀ)| + |frob (N - Nb) (B * Bᵀ)| := abs_sub _ _
      _ ≤ _ := by linarith
  have hbig : |frob Nb (S * (X' - X) * S)| ≤
      Real.sqrt r' * frobNorm (S * (X' - X) * S) := by
    refine (abs_frob_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (frobNorm_nonneg _))
    exact Real.sqrt_le_sqrt ((frob_bigPart_le G τ).trans hr)
  -- assemble: 4 (q(X) - q(X')) = ⟨N, D^{1/2}(X' - X)D^{1/2}⟩
  have hkey : objective G X' - objective G X =
      -(frob Nb (S * (X' - X) * S) + frob (N - Nb) (S * (X' - X) * S) +
        frob N (Dh * X' * Dh - S * X' * S) - frob N (Dh * X * Dh - S * X * S)) / 4 := by
    simp only [objective, frob_adjM_eq]
    have e1 : frob Nb (S * (X' - X) * S) + frob (N - Nb) (S * (X' - X) * S) =
        frob N (S * (X' - X) * S) := by
      rw [← frob_add_left]; congr 1; abel
    rw [e1, ← frob_add_right, ← frob_sub_right]
    have e2 : S * (X' - X) * S + (Dh * X' * Dh - S * X' * S) - (Dh * X * Dh - S * X * S) =
        Dh * X' * Dh - Dh * X * Dh := by
      rw [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [e2, frob_sub_right]
    ring
  rw [hkey, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h1 := hpert X' V' hX' hV'
  have h2 := hpert X V hX hV
  have htri : |frob Nb (S * (X' - X) * S) + frob (N - Nb) (S * (X' - X) * S) +
      frob N (Dh * X' * Dh - S * X' * S) - frob N (Dh * X * Dh - S * X * S)| ≤
      Real.sqrt r' * frobNorm (S * (X' - X) * S) + 2 * τ * weightSum b + E + E := by
    refine (abs_sub _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    refine (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_
    linarith
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
  linarith

end MaxCut
