import Solutions.KSLocalBounds

set_option autoImplicit false

/-!
# The certificate matrix `Q_G` and its bounds on every graph

Source: STOC 2027 submission 1694, equation (8.18) on printed p.69, in the
normalization-free rational form (A.15) on p.223:

  `U_G = I + H_G / K₀`,  `h_G = U_G^k 𝟙`,
  `Q_G = W_G H_G W_G − (W_G H_G h_G)(W_G H_G h_G)ᵀ / max{n K₀ / (2k), h_Gᵀ H_G h_G} − s₀ I`.

This file defines `certQ` and proves the two bounds of (8.12) that hold on
EVERY graph: absolute row sums at most `K`, and entrywise `ℓ¹` distance at
most `L` between edge-adjacent graphs. The constants do not depend on the
number of vertices. They are derived from row, column and sensitivity bounds
for the walk matrix `W_G` and the filtered Bethe-Hessian `H_G`, which are
hypotheses here and are proved in other files (Lemma 8.7).

The paper's constants are `K = K_P + 2k C_F² / K₀ + s₀` and
`L = L_P + 4k C_F L_F / K₀ + 4k² C_F² L_N / K₀²`. The same expressions appear
below, with `C_F, L_F` the bounds for `F_G = W_G H_G U_G^k`, `K_P, L_P` those
for `W_G H_G W_G`, and `L_N` the sensitivity of `(U_G^k)ᵀ H_G U_G^k`.

Nothing here concerns the probabilistic half (8.13) of Proposition 8.5.
-/

open scoped BigOperators
open PurePrivacy1694.KSMain

namespace PurePrivacy1694.KSCert

variable {n : ℕ}

/-! ## Transposes, row sums and totals -/

theorem l1_transpose (M : Matrix (Fin n) (Fin n) ℝ) : l1 M.transpose = l1 M := by
  unfold l1
  simp only [Matrix.transpose_apply]
  exact Finset.sum_comm

theorem LocalBounds.transpose {F : Graph n → Matrix (Fin n) (Fin n) ℝ} {C L : ℝ}
    (h : LocalBounds F C L) : LocalBounds (fun G => (F G).transpose) C L where
  C_nonneg := h.C_nonneg
  L_nonneg := h.L_nonneg
  row G i := by simpa [Matrix.transpose_apply] using h.col G i
  col G j := by simpa [Matrix.transpose_apply] using h.row G j
  sens G G' hadj := by
    have e : (F G).transpose - (F G').transpose = (F G - F G').transpose :=
      (Matrix.transpose_sub _ _).symm
    rw [e, l1_transpose]
    exact h.sens G G' hadj

/-- The vector of row sums `M 𝟙`. -/
def rowSums (M : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ := fun i => ∑ j, M i j

/-- The sum of all entries `𝟙ᵀ M 𝟙`. -/
def total (M : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, M i j

theorem abs_rowSums_le {M : Matrix (Fin n) (Fin n) ℝ} {C : ℝ}
    (h : ∀ i, ∑ j, |M i j| ≤ C) (i : Fin n) : |rowSums M i| ≤ C :=
  (Finset.abs_sum_le_sum_abs _ _).trans (h i)

theorem sum_abs_rowSums_le {M : Matrix (Fin n) (Fin n) ℝ} {C : ℝ}
    (h : ∀ j, ∑ i, |M i j| ≤ C) : ∑ i, |rowSums M i| ≤ n * C := by
  calc ∑ i, |rowSums M i| ≤ ∑ i, ∑ j, |M i j| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, ∑ i, |M i j| := Finset.sum_comm
    _ ≤ ∑ _j : Fin n, C := Finset.sum_le_sum fun j _ => h j
    _ = n * C := by simp

theorem sum_abs_rowSums_sub_le (M N : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i, |rowSums M i - rowSums N i| ≤ l1 (M - N) := by
  unfold l1 rowSums
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  exact Finset.sum_congr rfl fun j _ => by rw [Matrix.sub_apply]

theorem abs_total_sub_le (M N : Matrix (Fin n) (Fin n) ℝ) :
    |total M - total N| ≤ l1 (M - N) := by
  unfold total l1
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  exact Finset.sum_congr rfl fun j _ => by rw [Matrix.sub_apply]

/-! ## The rank-one quotient `g gᵀ / den` -/

/-- The matrix with entries `g_i g_j / den`. -/
noncomputable def rankOneQuot (g : Fin n → ℝ) (den : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => g i * g j / den

theorem rankOneQuot_comm (g : Fin n → ℝ) (den : ℝ) (i j : Fin n) :
    rankOneQuot g den i j = rankOneQuot g den j i := by
  unfold rankOneQuot
  rw [mul_comm]

/-- Row sums of the rank-one quotient, when the denominator is at least `c > 0`. -/
theorem rankOneQuot_row {g : Fin n → ℝ} {den a s c : ℝ} (hc : 0 < c) (hden : c ≤ den)
    (ha : ∀ i, |g i| ≤ a) (hs : ∑ j, |g j| ≤ s) (i : Fin n) :
    ∑ j, |rankOneQuot g den i j| ≤ a * s / c := by
  have hden0 : 0 < den := hc.trans_le hden
  have hs0 : 0 ≤ s := (Finset.sum_nonneg fun j _ => abs_nonneg (g j)).trans hs
  have ha0 : 0 ≤ a := (abs_nonneg (g i)).trans (ha i)
  have hentry : ∀ j, |rankOneQuot g den i j| ≤ |g i| * |g j| / c := by
    intro j
    unfold rankOneQuot
    rw [abs_div, abs_mul, abs_of_pos hden0]
    exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hc hden
  calc ∑ j, |rankOneQuot g den i j| ≤ ∑ j, |g i| * |g j| / c :=
        Finset.sum_le_sum fun j _ => hentry j
    _ = |g i| * (∑ j, |g j|) / c := by
        rw [Finset.mul_sum, Finset.sum_div]
    _ ≤ a * s / c := by
        refine div_le_div_of_nonneg_right ?_ hc.le
        exact mul_le_mul (ha i) hs (Finset.sum_nonneg fun j _ => abs_nonneg _) ha0

/-- Sensitivity of the rank-one quotient: if `g, g'` have `ℓ¹` norm at most `s`
and differ by at most `δ` in `ℓ¹`, and the denominators are at least `c > 0` and
differ by at most `η`, then the two quotients differ by at most
`2 δ s / c + s² η / c²` in entrywise `ℓ¹` norm. -/
theorem rankOneQuot_l1_sub {g g' : Fin n → ℝ} {den den' s c δ η : ℝ} (hc : 0 < c)
    (hden : c ≤ den) (hden' : c ≤ den')
    (hs : ∑ j, |g j| ≤ s) (hs' : ∑ j, |g' j| ≤ s)
    (hδ : ∑ j, |g j - g' j| ≤ δ) (hη : |den - den'| ≤ η) :
    l1 (rankOneQuot g den - rankOneQuot g' den') ≤ 2 * δ * s / c + s ^ 2 * η / c ^ 2 := by
  have hden0 : 0 < den := hc.trans_le hden
  have hden0' : 0 < den' := hc.trans_le hden'
  have hs0 : 0 ≤ s := (Finset.sum_nonneg fun j _ => abs_nonneg (g j)).trans hs
  have hδ0 : 0 ≤ δ := (Finset.sum_nonneg fun j _ => abs_nonneg (g j - g' j)).trans hδ
  have hη0 : 0 ≤ η := (abs_nonneg _).trans hη
  -- the three pieces of the difference, entry by entry
  have hentry : ∀ i j, |rankOneQuot g den i j - rankOneQuot g' den' i j| ≤
      |g i - g' i| * |g j| / c + |g' i| * |g j - g' j| / c + |g' i| * |g' j| * η / c ^ 2 := by
    intro i j
    have hsplit : rankOneQuot g den i j - rankOneQuot g' den' i j =
        (g i - g' i) * g j / den + g' i * (g j - g' j) / den +
          g' i * g' j * ((den' - den) / (den * den')) := by
      unfold rankOneQuot
      field_simp
      ring
    rw [hsplit]
    have h1 : |(g i - g' i) * g j / den| ≤ |g i - g' i| * |g j| / c := by
      rw [abs_div, abs_mul, abs_of_pos hden0]
      exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hc hden
    have h2 : |g' i * (g j - g' j) / den| ≤ |g' i| * |g j - g' j| / c := by
      rw [abs_div, abs_mul, abs_of_pos hden0]
      exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hc hden
    have h3 : |g' i * g' j * ((den' - den) / (den * den'))| ≤ |g' i| * |g' j| * η / c ^ 2 := by
      have hprod : c ^ 2 ≤ den * den' := by
        rw [pow_two]
        exact mul_le_mul hden hden' hc.le hden0.le
      have hq : |(den' - den) / (den * den')| ≤ η / c ^ 2 := by
        rw [abs_div, abs_of_pos (mul_pos hden0 hden0'), abs_sub_comm]
        exact (div_le_div_of_nonneg_right hη (mul_pos hden0 hden0').le).trans
          (div_le_div_of_nonneg_left hη0 (pow_pos hc 2) hprod)
      rw [abs_mul, abs_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hq (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    exact (abs_add_three _ _ _).trans (add_le_add (add_le_add h1 h2) h3)
  -- sum the three pieces
  have hsum1 : ∑ i, ∑ j, |g i - g' i| * |g j| / c = (∑ i, |g i - g' i|) * (∑ j, |g j|) / c := by
    rw [Finset.sum_mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => (Finset.sum_div _ _ _).symm
  have hsum2 : ∑ i, ∑ j, |g' i| * |g j - g' j| / c =
      (∑ i, |g' i|) * (∑ j, |g j - g' j|) / c := by
    rw [Finset.sum_mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => (Finset.sum_div _ _ _).symm
  have hsum3 : ∑ i, ∑ j, |g' i| * |g' j| * η / c ^ 2 =
      (∑ i, |g' i|) * (∑ j, |g' j|) * η / c ^ 2 := by
    rw [Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.sum_div]
  have hg0 : 0 ≤ ∑ j, |g j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hg0' : 0 ≤ ∑ j, |g' j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hd0 : 0 ≤ ∑ j, |g j - g' j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  calc l1 (rankOneQuot g den - rankOneQuot g' den')
      = ∑ i, ∑ j, |rankOneQuot g den i j - rankOneQuot g' den' i j| := by
        unfold l1
        exact Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by rw [Matrix.sub_apply]
    _ ≤ ∑ i, ∑ j, (|g i - g' i| * |g j| / c + |g' i| * |g j - g' j| / c +
          |g' i| * |g' j| * η / c ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = (∑ i, |g i - g' i|) * (∑ j, |g j|) / c + (∑ i, |g' i|) * (∑ j, |g j - g' j|) / c +
          (∑ i, |g' i|) * (∑ j, |g' j|) * η / c ^ 2 := by
        simp only [Finset.sum_add_distrib]
        rw [hsum1, hsum2, hsum3]
    _ ≤ δ * s / c + s * δ / c + s * s * η / c ^ 2 := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact div_le_div_of_nonneg_right (mul_le_mul hδ hs hg0 hδ0) hc.le
        · exact div_le_div_of_nonneg_right (mul_le_mul hs' hδ hd0 hs0) hc.le
        · refine div_le_div_of_nonneg_right ?_ (pow_pos hc 2).le
          exact mul_le_mul_of_nonneg_right (mul_le_mul hs' hs' hg0' hs0) hη0
    _ = 2 * δ * s / c + s ^ 2 * η / c ^ 2 := by ring

/-! ## The certificate matrix -/

/-- `U_G = I + H_G / K₀`. -/
noncomputable def certU (B : ℕ) (t K₀ : ℝ) (G : Graph n) : Matrix (Fin n) (Fin n) ℝ :=
  1 + (1 / K₀) • filteredBetheHessian B t G

/-- The pivot `h_G = U_G^k 𝟙`. -/
noncomputable def certPivot (B k : ℕ) (t K₀ : ℝ) (G : Graph n) : Fin n → ℝ :=
  (certU B t K₀ G ^ k).mulVec fun _ => 1

/-- The vector `W_G H_G h_G`. -/
noncomputable def certVec (B ℓ k : ℕ) (t K₀ : ℝ) (G : Graph n) : Fin n → ℝ :=
  (walkMatrix B ℓ G * filteredBetheHessian B t G).mulVec (certPivot B k t K₀ G)

/-- The scalar `h_Gᵀ H_G h_G`. -/
noncomputable def certForm (B k : ℕ) (t K₀ : ℝ) (G : Graph n) : ℝ :=
  ∑ i, certPivot B k t K₀ G i * (filteredBetheHessian B t G).mulVec (certPivot B k t K₀ G) i

/-- The floored denominator `max{n K₀ / (2k), h_Gᵀ H_G h_G}` of (A.15). -/
noncomputable def certDen (B k : ℕ) (t K₀ : ℝ) (G : Graph n) : ℝ :=
  max ((n : ℝ) * K₀ / (2 * k)) (certForm B k t K₀ G)

/-- **The certificate matrix `Q_G`**, equation (A.15), equal to (8.18). -/
noncomputable def certQ (B ℓ k : ℕ) (t K₀ s₀ : ℝ) (G : Graph n) : Matrix (Fin n) (Fin n) ℝ :=
  walkMatrix B ℓ G * filteredBetheHessian B t G * walkMatrix B ℓ G
    - rankOneQuot (certVec B ℓ k t K₀ G) (certDen B k t K₀ G) - s₀ • 1

/-- `F_G = W_G H_G U_G^k`, whose row sums are the vector `W_G H_G h_G`. -/
noncomputable def certF (B ℓ k : ℕ) (t K₀ : ℝ) (G : Graph n) : Matrix (Fin n) (Fin n) ℝ :=
  walkMatrix B ℓ G * filteredBetheHessian B t G * certU B t K₀ G ^ k

/-- `N_G = (U_G^k)ᵀ H_G U_G^k`, whose entries sum to `h_Gᵀ H_G h_G`. -/
noncomputable def certN (B k : ℕ) (t K₀ : ℝ) (G : Graph n) : Matrix (Fin n) (Fin n) ℝ :=
  (certU B t K₀ G ^ k).transpose * filteredBetheHessian B t G * certU B t K₀ G ^ k

theorem mulVec_ones (M : Matrix (Fin n) (Fin n) ℝ) : (M.mulVec fun _ => 1) = rowSums M := by
  funext i
  simp [Matrix.mulVec, dotProduct, rowSums]

theorem certVec_eq (B ℓ k : ℕ) (t K₀ : ℝ) (G : Graph n) :
    certVec B ℓ k t K₀ G = rowSums (certF B ℓ k t K₀ G) := by
  unfold certVec certPivot certF
  rw [Matrix.mulVec_mulVec, mulVec_ones]

theorem certForm_eq (B k : ℕ) (t K₀ : ℝ) (G : Graph n) :
    certForm B k t K₀ G = total (certN B k t K₀ G) := by
  unfold certForm certPivot certN total
  rw [Matrix.mulVec_mulVec, mulVec_ones, mulVec_ones]
  simp only [rowSums]
  -- left: ∑ i, (∑ a, P i a) * (∑ b, (H * P) i b); right: ∑ a, ∑ b, (Pᵀ * H * P) a b
  have hR : ∀ a b : Fin n,
      ((certU B t K₀ G ^ k).transpose * filteredBetheHessian B t G * certU B t K₀ G ^ k) a b =
        ∑ i, (certU B t K₀ G ^ k) i a *
          (filteredBetheHessian B t G * certU B t K₀ G ^ k) i b := by
    intro a b
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.transpose_apply]
  simp only [hR]
  calc ∑ i, (∑ a, (certU B t K₀ G ^ k) i a) *
          ∑ b, (filteredBetheHessian B t G * certU B t K₀ G ^ k) i b
      = ∑ i, ∑ a, ∑ b, (certU B t K₀ G ^ k) i a *
          (filteredBetheHessian B t G * certU B t K₀ G ^ k) i b :=
        Finset.sum_congr rfl fun i _ => Finset.sum_mul_sum _ _ _ _
    _ = ∑ a, ∑ i, ∑ b, (certU B t K₀ G ^ k) i a *
          (filteredBetheHessian B t G * certU B t K₀ G ^ k) i b := Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ i, (certU B t K₀ G ^ k) i a *
          (filteredBetheHessian B t G * certU B t K₀ G ^ k) i b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm

/-! ## The bounds (8.12) -/

/-- **Equation (8.12).** Given row, column and sensitivity bounds for `W_G` and
`H_G` that are uniform in the number of vertices, the certificate matrix `Q_G`
has row and column sums at most `K` on every graph and changes by at most `L`
in entrywise `ℓ¹` norm under one edge edit. The constants `K, L` are the same
for every number of vertices. -/
theorem certQ_localBounds {CW LW CH LH : ℝ} (B ℓ k : ℕ) (t K₀ s₀ : ℝ)
    (hK₀ : 0 < K₀) (hk : 1 ≤ k)
    (hW : ∀ n : ℕ, LocalBounds (fun G : Graph n => walkMatrix B ℓ G) CW LW)
    (hH : ∀ n : ℕ, LocalBounds (fun G : Graph n => filteredBetheHessian B t G) CH LH) :
    ∃ K L : ℝ, ∀ n : ℕ, LocalBounds (fun G : Graph n => certQ B ℓ k t K₀ s₀ G) K L := by
  -- constants from the closure rules; none depends on `n`
  obtain ⟨CU, LU, hU⟩ : ∃ CU LU : ℝ, ∀ n : ℕ,
      LocalBounds (fun G : Graph n => certU B t K₀ G) CU LU :=
    ⟨_, _, fun n => LocalBounds.one.add ((hH n).smul (1 / K₀))⟩
  obtain ⟨CF, LF, hF⟩ : ∃ CF LF : ℝ, ∀ n : ℕ,
      LocalBounds (fun G : Graph n => certF B ℓ k t K₀ G) CF LF :=
    ⟨_, _, fun n => ((hW n).mul (hH n)).mul ((hU n).pow k)⟩
  obtain ⟨CP, LP, hP⟩ : ∃ CP LP : ℝ, ∀ n : ℕ,
      LocalBounds (fun G : Graph n =>
        walkMatrix B ℓ G * filteredBetheHessian B t G * walkMatrix B ℓ G) CP LP :=
    ⟨_, _, fun n => ((hW n).mul (hH n)).mul (hW n)⟩
  obtain ⟨CN, LN, hN⟩ : ∃ CN LN : ℝ, ∀ n : ℕ,
      LocalBounds (fun G : Graph n => certN B k t K₀ G) CN LN :=
    ⟨_, _, fun n => ((((hU n).pow k).transpose).mul (hH n)).mul ((hU n).pow k)⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hCF0 : 0 ≤ CF := (hF 0).C_nonneg
  have hLF0 : 0 ≤ LF := (hF 0).L_nonneg
  have hLN0 : 0 ≤ LN := (hN 0).L_nonneg
  -- the rank-one quotient, uniformly in `n`
  have hR : ∀ n : ℕ, LocalBounds
      (fun G : Graph n => rankOneQuot (certVec B ℓ k t K₀ G) (certDen B k t K₀ G))
      (2 * k * CF ^ 2 / K₀) (4 * k * CF * LF / K₀ + 4 * k ^ 2 * CF ^ 2 * LN / K₀ ^ 2) := by
    intro n
    have hC0 : 0 ≤ 2 * k * CF ^ 2 / K₀ := by positivity
    have hL0 : 0 ≤ 4 * k * CF * LF / K₀ + 4 * k ^ 2 * CF ^ 2 * LN / K₀ ^ 2 := by positivity
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      exact ⟨hC0, hL0, fun _ i => i.elim0, fun _ j => j.elim0, fun _ _ _ => by simpa [l1] using hL0⟩
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hc : 0 < (n : ℝ) * K₀ / (2 * k) := by positivity
      have hden : ∀ G : Graph n, (n : ℝ) * K₀ / (2 * k) ≤ certDen B k t K₀ G :=
        fun G => le_max_left _ _
      have ha : ∀ (G : Graph n) i, |certVec B ℓ k t K₀ G i| ≤ CF := by
        intro G i
        rw [certVec_eq]
        exact abs_rowSums_le ((hF n).row G) i
      have hs : ∀ G : Graph n, ∑ j, |certVec B ℓ k t K₀ G j| ≤ n * CF := by
        intro G
        rw [certVec_eq]
        exact sum_abs_rowSums_le ((hF n).col G)
      have hrow : ∀ (G : Graph n) i,
          ∑ j, |rankOneQuot (certVec B ℓ k t K₀ G) (certDen B k t K₀ G) i j| ≤
            2 * k * CF ^ 2 / K₀ := by
        intro G i
        refine (rankOneQuot_row hc (hden G) (ha G) (hs G) i).trans_eq ?_
        field_simp
      refine ⟨hC0, hL0, hrow, fun G j => ?_, fun G G' hadj => ?_⟩
      · have e : ∀ i, rankOneQuot (certVec B ℓ k t K₀ G) (certDen B k t K₀ G) i j =
            rankOneQuot (certVec B ℓ k t K₀ G) (certDen B k t K₀ G) j i :=
          fun i => rankOneQuot_comm _ _ i j
        simp only [e]
        exact hrow G j
      · have hδ : ∑ j, |certVec B ℓ k t K₀ G j - certVec B ℓ k t K₀ G' j| ≤ LF := by
          rw [certVec_eq, certVec_eq]
          exact (sum_abs_rowSums_sub_le _ _).trans ((hF n).sens G G' hadj)
        have hη : |certDen B k t K₀ G - certDen B k t K₀ G'| ≤ LN := by
          have h1 : |certDen B k t K₀ G - certDen B k t K₀ G'| ≤
              |certForm B k t K₀ G - certForm B k t K₀ G'| := by
            unfold certDen
            rw [max_comm _ (certForm B k t K₀ G), max_comm _ (certForm B k t K₀ G')]
            exact abs_max_sub_max_le_abs _ _ _
          refine h1.trans ?_
          rw [certForm_eq, certForm_eq]
          exact (abs_total_sub_le _ _).trans ((hN n).sens G G' hadj)
        refine (rankOneQuot_l1_sub hc (hden G) (hden G') (hs G) (hs G') hδ hη).trans_eq ?_
        field_simp
        ring
  exact ⟨_, _, fun n => ((hP n).sub (hR n)).sub (LocalBounds.one.smul s₀)⟩

end PurePrivacy1694.KSCert
