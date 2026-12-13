module

public import MaxCut.Rounding

/-!
# Lemma 9.16 (weighted propagation rounding): the expected cut

For positive weights `bᵢ`, `wᵢ = bᵢ²`, `W = ∑ wᵢ` and seed probabilities `pwᵢ = wᵢ / W`, and for
`L` valid in degree `6 + 2ℓ`:

`(1/ℓ) ∑_{h < ℓ} E[ecut(μ(L_h))] ≥ q_G(X(L)) - (W/4)(√(r/ℓ) + τ) - (√(2m) + √W) √a / 4`,

where `ecut(μ) = m/2 - ⟨A, μμᵀ⟩/4` is the expected value of the cut with independent signs of
means `μ`, `L_h` is the state after `h` conditioning steps, and `r_τ(G) ≤ r`. This is the paper's bound with
the uniformly random depth `h` written as the average over `h < ℓ`.

The fixed-condition bound is `ecut_ge`. It uses only the eigenvalues of `N` below `-τ`,
through `negPart`, and their number is at most `r_τ(G)`.
-/

@[expose] public section

open MvPolynomial Matrix

namespace MaxCut

variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- The expected value of the cut with independent signs of means `μ`. -/
noncomputable def ecut (μ : Fin n → ℝ) : ℝ :=
  (numEdges G : ℝ) / 2 - frob (adjM G) (vecMulVec μ μ) / 4

/-- The part of `N` with eigenvalues below `-τ`. -/
noncomputable def negPart (τ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  specFun (normAdj_isHermitian G) fun x ↦ if x < -τ then x else 0

theorem frob_negPart_le (τ : ℝ) (hτ : 0 ≤ τ) :
    frob (negPart G τ) (negPart G τ) ≤ thresholdRank τ G := by
  rw [negPart, frob_specFun_self, thresholdRank, Finset.card_eq_sum_ones, Nat.cast_sum,
    Finset.sum_filter]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hle := abs_eigenvalue_le (normAdj_isHermitian G)
    (c := 1) (fun y ↦ by rw [one_mul]; exact abs_quad_normAdj_le G y) j
  split_ifs with h h'
  · simp only [Nat.cast_one]
    rw [← sq_abs]
    nlinarith [abs_nonneg ((normAdj_isHermitian G).eigenvalues j)]
  · exfalso; exact h' (by rw [abs_of_neg (by linarith)]; linarith)
  · simp
  · simp

theorem quad_sub_negPart_ge (τ : ℝ) (hτ : 0 ≤ τ) (y : Fin n → ℝ) :
    -(τ * (y ⬝ᵥ y)) ≤ y ⬝ᵥ ((normAdj G - negPart G τ) *ᵥ y) := by
  set hN := normAdj_isHermitian G
  have hsub : normAdj G - negPart G τ = specFun hN (id - fun x ↦ if x < -τ then x else 0) := by
    conv_lhs => rw [← specFun_id hN]
    exact specFun_sub hN _ _
  rw [hsub, quad_specFun, ← sum_eigCoord_sq hN, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hz := sq_nonneg (eigCoord hN y j)
  simp only [Pi.sub_apply, id]
  split_ifs with h
  · simp only [sub_self, zero_mul]; nlinarith
  · simp only [sub_zero]; nlinarith [not_lt.1 h]

variable (b : Fin n → ℝ)

/-- The seed probabilities `pwᵢ = bᵢ² / W`. -/
noncomputable def seedProb : Fin n → ℝ := fun i ↦ b i ^ 2 / weightSum b

variable {G b}

theorem seedProb_nonneg (i : Fin n) : 0 ≤ seedProb b i := div_nonneg (sq_nonneg _) (weightSum_nonneg b)

theorem sum_seedProb (hW : 0 < weightSum b) : ∑ i, seedProb b i = 1 := by
  simp only [seedProb, ← Finset.sum_div]; exact div_self hW.ne'

/-- **The fixed-condition bound.** -/
theorem ecut_ge {L : Fnl n} {d : ℕ} (hL : Valid L d) (hd : 2 ≤ d) (hb : ∀ i, 0 ≤ b i)
    (hW : 0 < weightSum b) {τ r : ℝ} (hτ : 0 ≤ τ) (hr : (thresholdRank τ G : ℝ) ≤ r) :
    objective G (pmom L) -
        weightSum b / 4 * (Real.sqrt r * Real.sqrt (kappa (seedProb b) L) + τ) -
        (Real.sqrt (2 * numEdges G) + Real.sqrt (weightSum b)) *
          Real.sqrt (degreeError G b) / 4
      ≤ ecut G (mean L) := by
  set W := weightSum b
  set E := (Real.sqrt (2 * numEdges G) + Real.sqrt W) * Real.sqrt (degreeError G b)
  set Cv := pcov L
  set S := weightS b
  obtain ⟨V, hV⟩ := (pcov_isPSD hL hd).exists_eq_mul_transpose
  have hdiag : ∀ i, (V * Vᵀ) i i ≤ 1 := fun i ↦ by
    rw [← hV, pcov_diag hL hd]; nlinarith [sq_nonneg (mean L i)]
  -- `ecut = q(X) + ⟨A, C⟩/4`
  have h1 : ecut G (mean L) = objective G (pmom L) + frob (adjM G) Cv / 4 := by
    simp only [ecut, objective, pmom_eq, frob_add_right]; ring
  -- degree perturbation
  have hpert := degree_perturbation G b hb V hdiag
  rw [← hV] at hpert
  have h2 : frob (adjM G) Cv = frob (normAdj G) (S * Cv * S) +
      frob (normAdj G) (sqrtDeg G * Cv * sqrtDeg G - S * Cv * S) := by
    rw [frob_adjM_eq, ← frob_add_right]; congr 1; abel
  -- the spectral split with the negative part
  have hSC : S * Cv * S = (S * V) * (S * V)ᵀ := by
    rw [show Cv = V * Vᵀ from hV, transpose_mul, show Sᵀ = S by simp [S, weightS]]
    simp only [Matrix.mul_assoc]
  have htr : frob (S * V) (S * V) ≤ W := by
    rw [show S = diagonal b from rfl, frob_diagonal_mul_self, ← hV]
    simp only [W, weightSum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [pcov_diag hL hd]
    nlinarith [sq_nonneg (b i), sq_nonneg (mean L i)]
  have hsmall : -(τ * W) ≤ frob (normAdj G - negPart G τ) (S * Cv * S) := by
    rw [hSC]
    have := frob_ge_of_quad_ge (quad_sub_negPart_ge G τ hτ) (S * V)
    nlinarith
  have hfrobS : frobNorm (S * Cv * S) = W * Real.sqrt (kappa (seedProb b) L) := by
    have hW0 : W ≠ 0 := hW.ne'
    have hsq : frob (S * Cv * S) (S * Cv * S) = W ^ 2 * kappa (seedProb b) L := by
      simp only [frob, S, weightS, diagonal_mul, mul_diagonal, kappa, seedProb, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      field_simp
      rw [show weightSum b = W from rfl]
      field_simp
      simp only [Cv]
      ring
    rw [frobNorm, hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hW.le]
  have hbig : -(Real.sqrt r * (W * Real.sqrt (kappa (seedProb b) L))) ≤
      frob (negPart G τ) (S * Cv * S) := by
    have := abs_frob_le (negPart G τ) (S * Cv * S)
    rw [hfrobS] at this
    have hN : frobNorm (negPart G τ) ≤ Real.sqrt r :=
      Real.sqrt_le_sqrt ((frob_negPart_le G τ hτ).trans hr)
    have hnn : 0 ≤ W * Real.sqrt (kappa (seedProb b) L) := by positivity
    nlinarith [neg_abs_le (frob (negPart G τ) (S * Cv * S)), mul_le_mul_of_nonneg_right hN hnn]
  have hNsplit : frob (normAdj G) (S * Cv * S) =
      frob (negPart G τ) (S * Cv * S) + frob (normAdj G - negPart G τ) (S * Cv * S) := by
    rw [← frob_add_left]; congr 1; abel
  have hp := (abs_le.1 hpert).1
  rw [h1, h2, hNsplit]
  nlinarith

variable (G) in
/-- The cut polynomial `m/2 - ∑ᵢₖ Aᵢₖ xᵢ xₖ / 4`, whose value under `L` is `q_G(X(L))`. -/
noncomputable def cutPoly : Poly n :=
  C ((numEdges G : ℝ) / 2) - ∑ i, ∑ k, C (adjM G i k / 4) * (X i * X k)

variable (G) in
theorem totalDegree_cutPoly : (cutPoly G).totalDegree ≤ 2 := by
  refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ ↦ ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact totalDegree_X_mul_X i k

variable (G) in
theorem apply_cutPoly {L : Fnl n} (h1 : L 1 = 1) : L (cutPoly G) = objective G (pmom L) := by
  simp only [cutPoly, objective, frob, pmom, map_sub, map_sum, ← smul_eq_C_mul, map_smul,
    smul_eq_mul]
  rw [show (C ((numEdges G : ℝ) / 2) : Poly n) = ((numEdges G : ℝ) / 2) • 1 by
    rw [smul_eq_C_mul, mul_one], map_smul, h1, smul_eq_mul, mul_one, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Lemma 9.16**, averaged over the depth: for `L` valid in degree `6 + 2ℓ`, `ℓ ≥ 1`. -/
theorem rounding_bound {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {L : Fnl n} (hL : Valid L (6 + 2 * ℓ))
    (hb : ∀ i, 0 ≤ b i) (hW : 0 < weightSum b) {τ r : ℝ} (hτ : 0 ≤ τ) (hr0 : 0 ≤ r)
    (hr : (thresholdRank τ G : ℝ) ≤ r) :
    objective G (pmom L) - weightSum b / 4 * (Real.sqrt (r / ℓ) + τ) -
        (Real.sqrt (2 * numEdges G) + Real.sqrt (weightSum b)) *
          Real.sqrt (degreeError G b) / 4
      ≤ (∑ h ∈ Finset.range ℓ, expAfter (seedProb b) h (fun L' ↦ ecut G (mean L')) L) / ℓ := by
  set pw := seedProb b
  have hpw0 : ∀ j, 0 ≤ pw j := seedProb_nonneg
  have hpw1 : ∑ j, pw j = 1 := sum_seedProb hW
  set W := weightSum b
  set E := (Real.sqrt (2 * numEdges G) + Real.sqrt W) * Real.sqrt (degreeError G b)
  set q := objective G (pmom L)
  set K : ℕ → ℝ := fun h ↦ expAfter pw h (fun L' ↦ Real.sqrt (kappa pw L')) L
  -- each depth
  have hdepth : ∀ h < ℓ, q - W / 4 * (Real.sqrt r * K h + τ) - E / 4 ≤
      expAfter pw h (fun L' ↦ ecut G (mean L')) L := by
    intro h hh
    have hLh : Valid L (2 + 2 * h) := hL.mono (by omega)
    have hmono := expAfter_mono hpw0 hpw1 (D := 2)
      (F := fun L' ↦ objective G (pmom L') - W / 4 * (Real.sqrt r * Real.sqrt (kappa pw L') + τ) -
        E / 4)
      (G := fun L' ↦ ecut G (mean L'))
      (fun L' hL' ↦ ecut_ge hL' le_rfl hb hW hτ hr) h L hLh
    -- evaluate the left side by linearity
    have hlin : expAfter pw h (fun L' ↦ objective G (pmom L') -
        W / 4 * (Real.sqrt r * Real.sqrt (kappa pw L') + τ) - E / 4) L =
        q - W / 4 * (Real.sqrt r * K h + τ) - E / 4 := by
      have hfun : (fun L' : Fnl n ↦ objective G (pmom L') -
          W / 4 * (Real.sqrt r * Real.sqrt (kappa pw L') + τ) - E / 4) =
          (fun L' ↦ objective G (pmom L')) +
            ((-(W / 4 * Real.sqrt r)) • fun L' ↦ Real.sqrt (kappa pw L')) +
              fun _ ↦ -(W / 4 * τ) - E / 4 := by
        funext L'; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hfun, expAfter_add, expAfter_add, expAfter_smul,
        expAfter_const hpw0 hpw1 _ h L (hL.mono (by omega))]
      have hq : expAfter pw h (fun L' ↦ objective G (pmom L')) L = q := by
        have hc := expAfter_congr hpw0 hpw1 (D := 2) (F := fun L' ↦ objective G (pmom L'))
          (G := fun L' ↦ L' (cutPoly G)) (fun L' hL' ↦ (apply_cutPoly G hL'.1).symm) h L hLh
        rw [hc, expAfter_linear hpw0 hpw1 (totalDegree_cutPoly G) h L (hL.mono (by omega)),
          apply_cutPoly G hL.1]
      rw [hq]
      simp only [K]
      ring
    rw [← hlin]
    exact hmono
  -- the average of `√κ`
  have hK0 : ∀ h < ℓ, 0 ≤ K h := fun h hh ↦ by
    have := expAfter_mono hpw0 hpw1 (D := 0) (F := fun _ ↦ 0)
      (G := fun L' ↦ Real.sqrt (kappa pw L')) (fun _ _ ↦ Real.sqrt_nonneg _) h L
      (hL.mono (by omega))
    rwa [expAfter_const hpw0 hpw1 0 h L (hL.mono (by omega))] at this
  have hKsq : ∀ h < ℓ, K h ^ 2 ≤ expAfter pw h (kappa pw) L := fun h hh ↦ by
    have hj := expAfter_sq_le hpw0 hpw1 (fun L' ↦ Real.sqrt (kappa pw L')) h L
      (hL.mono (by omega))
    have hc := expAfter_congr hpw0 hpw1 (D := 2)
      (F := fun L' ↦ Real.sqrt (kappa pw L') ^ 2) (G := kappa pw)
      (fun L' _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg (hpw0 i) (hpw0 k)) (sq_nonneg _))) h L (hL.mono (by omega))
    simp only [K]
    rw [← hc]
    exact hj
  have hsumκ := sum_expAfter_kappa_le hpw0 hpw1 (ℓ := ℓ) (hL.mono (by omega))
  have hsumK : ∑ h ∈ Finset.range ℓ, K h ≤ Real.sqrt ℓ := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range ℓ) (fun _ ↦ (1 : ℝ)) K
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] at hcs
    have hK2 : ∑ h ∈ Finset.range ℓ, K h ^ 2 ≤ 1 :=
      (Finset.sum_le_sum fun h hh ↦ hKsq h (Finset.mem_range.1 hh)).trans hsumκ
    have hnn : 0 ≤ ∑ h ∈ Finset.range ℓ, K h :=
      Finset.sum_nonneg fun h hh ↦ hK0 h (Finset.mem_range.1 hh)
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt (hcs.trans (by nlinarith))
  -- average
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  rw [le_div_iff₀ hℓR]
  have hsum := Finset.sum_le_sum fun h hh ↦ hdepth h (Finset.mem_range.1 hh)
  have e : ∀ h, q - W / 4 * (Real.sqrt r * K h + τ) - E / 4 =
      (q - E / 4 - W / 4 * τ) - (W / 4 * Real.sqrt r) * K h := fun h ↦ by ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  have hrl : Real.sqrt (r / ℓ) * ℓ = Real.sqrt r * Real.sqrt ℓ := by
    rw [Real.sqrt_div hr0, div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.2 hℓR).ne']
    rw [mul_assoc, Real.mul_self_sqrt hℓR.le]
  have hW0 : 0 ≤ W := hW.le
  have hsr : 0 ≤ Real.sqrt r := Real.sqrt_nonneg _
  have key : W / 4 * Real.sqrt r * ∑ h ∈ Finset.range ℓ, K h ≤
      W / 4 * (Real.sqrt (r / ℓ) * ℓ) := by
    rw [hrl, ← mul_assoc]; gcongr
  nlinarith [key]

end MaxCut
