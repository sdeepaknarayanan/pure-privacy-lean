module

public import MaxCut.Transfer
public import SumOfSquares.Moments

/-!
# Pseudo-expectations on the hypercube and conditioning on one sign

A linear functional `L` on `ℝ[x₁, …, xₙ]` is **valid in degree `d`** (`Valid L d`) if `L 1 = 1`,
`L (g²) ≥ 0` for `2 deg g ≤ d` (sos-lean's `SoS.IsPosSemidef`), and `L (r (xᵢ² - 1)) = 0` for
`deg r + 2 ≤ d`. These are the degree-`d` pseudo-expectations satisfying `𝒜 = {xᵢ² = 1}`
(sos-lean's `SoS.PseudoExpectation.Satisfies` for `SoS.cubeSystem`); here they are kept as plain
functionals so that the rounding process lives on one type.

**Conditioning on `xⱼ = c`** (`cond L j c`) reweights by the square `p² = ((1 + c xⱼ)/2)²`:
`f ↦ L(p² f) / L(p²)`. The paper reweights by `p` itself, using `p² ≡ p` modulo `𝒜`; reweighting by
the square costs two degrees per step instead of one, which the formalized algorithm pays for with
a larger relaxation level. When `L(p²) = 0` the sign `c` has probability `0` and `cond` returns
`L` unchanged.

Main facts, for `L` valid in degree `d`:
* `valid_cond`: `cond L j c` is valid in degree `d - 2`;
* `prob_add`, `prob_nonneg`: the sign probabilities `π_c = L(p_c²)` are nonnegative and sum to `1`;
* `sum_prob_cond`: `∑_c π_c · (cond L j c) f = L f` for `deg f ≤ d/2 - 1` (conditioning preserves
  `L` on average);
* `mean_cond`: `π_c · (cond L j c)(xᵢ) = (μᵢ + c Xᵢⱼ)/2`;
* `pseudoMoment_inElliptope`: `X(L) = (L(xᵢ xⱼ))ᵢⱼ` lies in the elliptope (degree `d ≥ 2`);
* `pseudoCov`: the pseudocovariance `C = X - μμᵀ` is positive semidefinite with `Cᵢᵢ = 1 - μᵢ²`.
-/

@[expose] public section

open MvPolynomial Matrix

namespace MaxCut

variable {n : ℕ}

/-- Polynomials in `x₁, …, xₙ`. -/
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ

/-- Linear functionals on polynomials. -/
abbrev Fnl (n : ℕ) := Poly n →ₗ[ℝ] ℝ

/-- `L` is a degree-`d` pseudo-expectation satisfying `xᵢ² = 1`. -/
def Valid (L : Fnl n) (d : ℕ) : Prop :=
  L 1 = 1 ∧ SoS.IsPosSemidef L d ∧
    ∀ (i : Fin n) (r : Poly n), r.totalDegree + 2 ≤ d → L (r * (X i ^ 2 - 1)) = 0

theorem Valid.mono {L : Fnl n} {d d' : ℕ} (h : Valid L d) (hd : d' ≤ d) : Valid L d' :=
  ⟨h.1, h.2.1.mono hd, fun i r hr ↦ h.2.2 i r (hr.trans hd)⟩

/-! ### Degrees -/

theorem totalDegree_X_mul_X (i j : Fin n) : (X i * X j : Poly n).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (by simp [totalDegree_X])

/-- The sign `c ∈ {1, -1}` of a Boolean. -/
def sgn (c : Bool) : ℝ := if c then 1 else -1

theorem sgn_sq (c : Bool) : sgn c ^ 2 = 1 := by cases c <;> simp [sgn]

/-- `p_c = (1 + c xⱼ)/2`, the indicator of `xⱼ = c` on the hypercube. -/
noncomputable def indic (j : Fin n) (c : Bool) : Poly n := C (1 / 2) * (1 + C (sgn c) * X j)

theorem totalDegree_indic (j : Fin n) (c : Bool) : (indic j c).totalDegree ≤ 1 := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  exact (totalDegree_mul _ _).trans (by simp [totalDegree_X])

theorem indic_add (j : Fin n) : indic j true + indic j false = 1 := by
  simp only [indic, sgn, if_true, Bool.false_eq_true, if_false, map_neg, map_one]
  rw [← mul_add]
  have : (1 + 1 * X j + (1 + -1 * X j) : Poly n) = C 2 := by
    rw [map_ofNat]; ring
  rw [this, ← C_mul]
  norm_num

/-- `p_c² = p_c + ¼ (xⱼ² - 1)`. -/
theorem indic_sq (j : Fin n) (c : Bool) :
    indic j c * indic j c = indic j c + C (1 / 4) * (X j ^ 2 - 1) := by
  have hc : C (sgn c) * C (sgn c) = (1 : Poly n) := by
    rw [← C_mul, ← sq, sgn_sq, map_one]
  simp only [indic]
  have h4 : (C (1 / 2) * C (1 / 2) : Poly n) = C (1 / 4) := by rw [← C_mul]; norm_num
  have h2 : (C (1 / 2) : Poly n) = C (1 / 4) * 2 := by
    rw [show (2 : Poly n) = C 2 from (map_ofNat C 2).symm, ← C_mul]; norm_num
  linear_combination (1 + C (sgn c) * X j) ^ 2 * h4 + C (1 / 4) * X j ^ 2 * hc -
    (1 + C (sgn c) * X j) * h2

/-! ### Validity facts -/

variable {L : Fnl n} {d : ℕ}

/-- `L (p² f) = L (p f)` for `deg f + 2 ≤ d`. -/
theorem apply_indic_sq_mul (h : Valid L d) (j : Fin n) (c : Bool) {f : Poly n}
    (hf : f.totalDegree + 2 ≤ d) : L (indic j c * indic j c * f) = L (indic j c * f) := by
  rw [indic_sq, add_mul, map_add, add_eq_left,
    show C (1 / 4) * (X j ^ 2 - 1) * f = (f * C (1 / 4)) * (X j ^ 2 - 1) by ring]
  refine h.2.2 j _ (le_trans ?_ hf)
  have := totalDegree_mul f (C (1 / 4) : Poly n)
  simp only [totalDegree_C, add_zero] at this
  omega

theorem apply_X_sq (h : Valid L d) (hd : 2 ≤ d) (i : Fin n) : L (X i * X i) = 1 := by
  have := h.2.2 i 1 (by simpa using hd)
  rw [one_mul, map_sub, sub_eq_zero, sq] at this
  rw [this]; exact h.1

/-- The sign probability `π_c = L(p_c²)`. -/
noncomputable def prob (L : Fnl n) (j : Fin n) (c : Bool) : ℝ := L (indic j c * indic j c)

theorem prob_nonneg (h : Valid L d) (hd : 2 ≤ d) (j : Fin n) (c : Bool) : 0 ≤ prob L j c :=
  h.2.1 _ (by have := totalDegree_indic j c; omega)

theorem prob_eq (h : Valid L d) (hd : 2 ≤ d) (j : Fin n) (c : Bool) :
    prob L j c = L (indic j c) := by
  have := apply_indic_sq_mul h j c (f := 1) (by simpa using hd)
  simpa [prob] using this

theorem prob_add (h : Valid L d) (hd : 2 ≤ d) (j : Fin n) :
    prob L j true + prob L j false = 1 := by
  rw [prob_eq h hd, prob_eq h hd, ← map_add, indic_add, h.1]

/-- Conditioning `L` on `xⱼ = c`. -/
noncomputable def cond (L : Fnl n) (j : Fin n) (c : Bool) : Fnl n :=
  if prob L j c = 0 then L else (prob L j c)⁻¹ • (L ∘ₗ LinearMap.mulLeft ℝ (indic j c * indic j c))

theorem cond_apply_of_pos {j : Fin n} {c : Bool} (hp : prob L j c ≠ 0) (f : Poly n) :
    cond L j c f = L (indic j c * indic j c * f) / prob L j c := by
  simp [cond, hp, div_eq_inv_mul, mul_assoc]

theorem valid_cond (h : Valid L d) (hd : 2 ≤ d) (j : Fin n) (c : Bool) :
    Valid (cond L j c) (d - 2) := by
  by_cases hp : prob L j c = 0
  · simp only [cond, hp, if_true]; exact h.mono (Nat.sub_le _ _)
  have hpos : 0 < prob L j c := (prob_nonneg h hd j c).lt_of_ne' hp
  have hdeg := totalDegree_indic j c
  refine ⟨?_, fun g hg ↦ ?_, fun i r hr ↦ ?_⟩
  · rw [cond_apply_of_pos hp, mul_one]; exact div_self hp
  · rw [cond_apply_of_pos hp]
    refine div_nonneg ?_ hpos.le
    have : indic j c * indic j c * (g * g) = (indic j c * g) * (indic j c * g) := by ring
    rw [this]
    exact h.2.1 _ (by have := totalDegree_mul (indic j c) g; omega)
  · rw [cond_apply_of_pos hp, ← mul_assoc, h.2.2 i _ ?_, zero_div]
    have h1 := totalDegree_mul (indic j c * indic j c) r
    have h2 := totalDegree_mul (indic j c) (indic j c)
    omega

/-- **Conditioning preserves `L` on average**: `∑_c π_c (cond L j c) f = L f`, for
`2 (deg f + 1) ≤ d`. -/
theorem sum_prob_cond (h : Valid L d) (j : Fin n) {f : Poly n}
    (hf : 2 * (f.totalDegree + 1) ≤ d) :
    prob L j true * cond L j true f + prob L j false * cond L j false f = L f := by
  have hd : 2 ≤ d := by omega
  have term : ∀ c, prob L j c * cond L j c f = L (indic j c * f) := by
    intro c
    by_cases hp : prob L j c = 0
    · -- `L(p f) = 0` by Cauchy–Schwarz
      rw [hp, zero_mul]
      have hdeg := totalDegree_indic j c
      have hcs := h.2.1.sq_apply_mul_le (f := indic j c) (g := indic j c * f)
        (by omega) (by have := totalDegree_mul (indic j c) f; omega)
      have hp' : L (indic j c * indic j c) = 0 := hp
      rw [hp', zero_mul, ← mul_assoc, apply_indic_sq_mul h j c (by omega)] at hcs
      exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm hcs (sq_nonneg _)) |>.symm
    · rw [cond_apply_of_pos hp, mul_div_cancel₀ _ hp,
        apply_indic_sq_mul h j c (by omega)]
  rw [term, term, ← map_add, ← add_mul, indic_add, one_mul]

/-! ### Means and pseudomoments -/

/-- The means `μᵢ = L xᵢ`. -/
noncomputable def mean (L : Fnl n) (i : Fin n) : ℝ := L (X i)

/-- The pseudomoment matrix `X(L) = (L(xᵢ xⱼ))ᵢⱼ`. -/
noncomputable def pmom (L : Fnl n) : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ L (X i * X j)

/-- The pseudocovariance `C = X(L) - μμᵀ`. -/
noncomputable def pcov (L : Fnl n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ L (X i * X j) - mean L i * mean L j

theorem mean_cond (h : Valid L d) (hd : 4 ≤ d) (j : Fin n) (c : Bool) (i : Fin n) :
    prob L j c * mean (cond L j c) i = (mean L i + sgn c * L (X j * X i)) / 2 := by
  have hpi : L (indic j c * X i) = (mean L i + sgn c * L (X j * X i)) / 2 := by
    simp only [indic, mean]
    rw [show C (1 / 2) * (1 + C (sgn c) * X j) * X i =
      C (1 / 2) * X i + C (1 / 2 * sgn c) * (X j * X i) by rw [C_mul]; ring]
    rw [map_add, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul]
    ring
  by_cases hp : prob L j c = 0
  · -- both sides vanish
    rw [hp, zero_mul, ← hpi]
    have hdeg := totalDegree_indic j c
    have hcs := h.2.1.sq_apply_mul_le (f := indic j c) (g := X i)
      (by omega) (by simp [totalDegree_X]; omega)
    have hp' : L (indic j c * indic j c) = 0 := hp
    rw [hp', zero_mul] at hcs
    exact ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm hcs (sq_nonneg _))).symm
  · rw [mean, cond_apply_of_pos hp, mul_div_cancel₀ _ hp,
      apply_indic_sq_mul h j c (f := X i) (by simp [totalDegree_X]; omega), hpi]

/-- `yᵀ C y = L((∑ᵢ yᵢ (xᵢ - μᵢ))²)`. -/
theorem quad_pcov (h : Valid L d) (y : Fin n → ℝ) :
    y ⬝ᵥ (pcov L *ᵥ y) =
      L ((∑ i, C (y i) * (X i - C (mean L i))) * (∑ i, C (y i) * (X i - C (mean L i)))) := by
  rw [Finset.sum_mul_sum, map_sum]
  simp only [map_sum, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have e : C (y i) * (X i - C (mean L i)) * (C (y k) * (X k - C (mean L k))) =
      (y i * y k) • (X i * X k) - (y i * y k * mean L k) • X i -
        (y i * y k * mean L i) • X k + (y i * y k * mean L i * mean L k) • (1 : Poly n) := by
    simp only [smul_eq_C_mul, C_mul, mul_one]; ring
  rw [e]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, h.1, pcov, mean]
  ring

theorem totalDegree_lin (L : Fnl n) (y : Fin n → ℝ) :
    (∑ i, C (y i) * (X i - C (mean L i)) : Poly n).totalDegree ≤ 1 := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_sub _ _).trans (max_le (by simp [totalDegree_X]) (by simp))

theorem pcov_isPSD (h : Valid L d) (hd : 2 ≤ d) : IsPSD (pcov L) := by
  refine ⟨?_, fun y ↦ ?_⟩
  · ext i k; simp [pcov, mul_comm]
  · rw [quad_pcov h]
    exact h.2.1 _ (by have := totalDegree_lin L y; omega)

theorem pcov_diag (h : Valid L d) (hd : 2 ≤ d) (i : Fin n) :
    pcov L i i = 1 - mean L i ^ 2 := by
  simp [pcov, apply_X_sq h hd, sq]

theorem mean_sq_le_one (h : Valid L d) (hd : 2 ≤ d) (i : Fin n) : mean L i ^ 2 ≤ 1 := by
  have h1 := (pcov_isPSD h hd).2 (Pi.single i 1)
  have h2 : Pi.single i 1 ⬝ᵥ (pcov L *ᵥ Pi.single i 1) = pcov L i i := by
    simp [mulVec_single, dotProduct_single]
  rw [h2, pcov_diag h hd] at h1
  linarith

theorem pmom_eq (L : Fnl n) : pmom L = pcov L + vecMulVec (mean L) (mean L) := by
  ext i k; simp [pmom, pcov, vecMulVec_apply]

theorem pmom_inElliptope (h : Valid L d) (hd : 2 ≤ d) : InElliptope (pmom L) := by
  refine ⟨⟨?_, fun y ↦ ?_⟩, fun i ↦ ?_⟩
  · ext i k; simp [pmom, mul_comm]
  · rw [pmom_eq, add_mulVec, dotProduct_add]
    have h1 := (pcov_isPSD h hd).2 y
    have h2 : y ⬝ᵥ (vecMulVec (mean L) (mean L) *ᵥ y) = (y ⬝ᵥ mean L) ^ 2 := by
      have e : ∀ i, y i * ∑ k, mean L i * mean L k * y k =
          (y i * mean L i) * ∑ k, y k * mean L k := by
        intro i
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      simp only [dotProduct, mulVec, vecMulVec_apply, e, ← Finset.sum_mul, sq]
    rw [h2]
    positivity
  · simp [pmom, apply_X_sq h hd i]

end MaxCut
