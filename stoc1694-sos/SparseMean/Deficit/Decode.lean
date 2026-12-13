import SparseMean.Deficit.Oracle
import SparseMean.BasisPursuit

/-!
# Decoding by basis pursuit with the sum-of-squares solver (`PLAN.md`, row "Decoding")

Step 5 of Algorithm 10.19, decoding by basis pursuit (`numerical_implementation.tex`, lines
445–451), solved by the sos-lean solver as a degree-`2` problem. The indeterminates are
`zⱼ, sⱼ` (`BVar d = Fin d ⊕ Fin d`). For a sketch matrix `A`, a sketch `θ`, a radius `E`, an
`ℓ₁` bound `Lb` and a ball constant `B`, the system `bpSys` has the inequalities
* `sⱼ - zⱼ ≥ 0` and `sⱼ + zⱼ ≥ 0`;
* `E² - ∑ᵢ (∑ⱼ Aᵢⱼ zⱼ - θᵢ)² ≥ 0`;
* `Lb - ∑ⱼ sⱼ ≥ 0`;
* the ball `B - ∑ (zⱼ² + sⱼ²) ≥ 0`,

and no equations. The objective is linear, `Ẽ[∑ⱼ sⱼ]`, and the decoded point is `ẑⱼ = Ẽ[zⱼ]`.

* `SolverAnswerDeg`: the guarantee of `SoS.Solver.Correct` in degree `ℓ` (`SolverAnswer` is the
  case `ℓ = 8`, `solverAnswer_eq_deg`).
* `decode_fit_le`, `decode_l1_le`: first-moment consequences of approximate satisfaction.
* `ofPoint_satisfies_bpSys`: the evaluation at `(z, s) = (μ, |μ|)` satisfies `bpSys` exactly.
* `decode_error`: **the decoding guarantee**, `‖ẑ - μ‖₂ ≤ 6 (E + 2ξ)`, by `bp_stable`.
-/

open MvPolynomial SoS
open scoped BigOperators

noncomputable section

namespace SparseMean.Deficit

/-- The guarantee of `SoS.Solver.Correct` in degree `ℓ` for the system `A`, accuracies `(a, γ)` and
objective `obj`. -/
def SolverAnswerDeg {σ : Type*} (ℓ : ℕ) (A : System σ) (a γ : ℝ)
    (obj : PseudoExpectation σ ℓ → ℝ) : Option (PseudoExpectation σ ℓ) → Prop
  | some E => E.ApproxSatisfies A (a + γ) ∧
      ∀ E' : PseudoExpectation σ ℓ, E'.ApproxSatisfies A a → obj E ≤ obj E' + γ
  | none => ∀ E' : PseudoExpectation σ ℓ, ¬ E'.ApproxSatisfies A a

/-- `SolverAnswer` is the degree-`8` case of `SolverAnswerDeg`. -/
theorem solverAnswer_eq_deg {σ : Type*} (A : System σ) (a γ : ℝ)
    (obj : PseudoExpectation σ 8 → ℝ) : SolverAnswer A a γ obj = SolverAnswerDeg 8 A a γ obj := by
  funext ans
  cases ans <;> rfl

/-- The indeterminates of basis pursuit: `inl j = zⱼ`, `inr j = sⱼ`. -/
abbrev BVar (d : ℕ) := Fin d ⊕ Fin d

variable {d m : ℕ}

/-! ### The program -/

/-- `zⱼ`. -/
def bpZ (j : Fin d) : MvPolynomial (BVar d) ℝ := X (Sum.inl j)

/-- `sⱼ`. -/
def bpS (j : Fin d) : MvPolynomial (BVar d) ℝ := X (Sum.inr j)

/-- `sⱼ - zⱼ`. -/
def bpLo (j : Fin d) : MvPolynomial (BVar d) ℝ := bpS j - bpZ j

/-- `sⱼ + zⱼ`. -/
def bpHi (j : Fin d) : MvPolynomial (BVar d) ℝ := bpS j + bpZ j

/-- The residual `(A z - θ)ᵢ`. -/
def bpRes (A : Fin m → Fin d → ℝ) (θ : Fin m → ℝ) (i : Fin m) : MvPolynomial (BVar d) ℝ :=
  ∑ j, C (A i j) * bpZ j - C (θ i)

/-- `E² - ‖A z - θ‖²`. -/
def bpFit (A : Fin m → Fin d → ℝ) (θ : Fin m → ℝ) (E : ℝ) : MvPolynomial (BVar d) ℝ :=
  C (E ^ 2) - ∑ i, bpRes A θ i ^ 2

/-- `Lb - ∑ⱼ sⱼ`. -/
def bpL1 (Lb : ℝ) : MvPolynomial (BVar d) ℝ := C Lb - ∑ j, bpS j

/-- The ball `B - ∑ (zⱼ² + sⱼ²)`, in the form the solver requires. -/
def bpBall (B : ℝ) : MvPolynomial (BVar d) ℝ := C B - ∑ v, X v ^ 2

/-- **The basis-pursuit program**: the inequalities above and no equations. -/
def bpSys (A : Fin m → Fin d → ℝ) (θ : Fin m → ℝ) (E Lb B : ℝ) : System (BVar d) :=
  ⟨{bpFit A θ E, bpL1 Lb, bpBall B} ∪ Set.range bpLo ∪ Set.range bpHi, ∅⟩

/-- The linear objective `Ẽ[∑ⱼ sⱼ]`. -/
def bpObj (F : PseudoExpectation (BVar d) 2) : ℝ := F (∑ j, bpS j)

/-- The decoded point `ẑⱼ = Ẽ[zⱼ]`. -/
def bpDecode (F : PseudoExpectation (BVar d) 2) : Vec d := WithLp.toLp 2 fun j => F (bpZ j)

/-- The sketch matrix as a linear map. -/
def bpMap (A : Fin m → Fin d → ℝ) : Vec d →ₗ[ℝ] Vec m := matMap A

/-- The slack of the `ℓ₁` bound: `∑ⱼ (‖sⱼ - zⱼ‖₂ + ‖sⱼ + zⱼ‖₂)`. -/
def bpSlack (d : ℕ) : ℝ := ∑ j : Fin d, (coeffNorm (bpLo j) + coeffNorm (bpHi j))

/-- The point `(z, s) = (μ, |μ|)`. -/
def bpPoint (μ : Vec d) : BVar d → ℝ := Sum.elim (fun j => μ j) (fun j => |μ j|)

/-! ### Memberships and degrees -/

section Members

variable {A : Fin m → Fin d → ℝ} {θ : Fin m → ℝ} {E Lb B : ℝ}

theorem bpFit_mem : bpFit A θ E ∈ (bpSys A θ E Lb B).ineq :=
  Or.inl (Or.inl (Set.mem_insert _ _))
theorem bpL1_mem : bpL1 Lb ∈ (bpSys A θ E Lb B).ineq :=
  Or.inl (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
theorem bpLo_mem (j : Fin d) : bpLo j ∈ (bpSys A θ E Lb B).ineq :=
  Or.inl (Or.inr ⟨j, rfl⟩)
theorem bpHi_mem (j : Fin d) : bpHi j ∈ (bpSys A θ E Lb B).ineq :=
  Or.inr ⟨j, rfl⟩

end Members

theorem totalDegree_bpZ_le (j : Fin d) : (bpZ j).totalDegree ≤ 1 := by
  simp [bpZ]

theorem totalDegree_bpS_le (j : Fin d) : (bpS j).totalDegree ≤ 1 := by
  simp [bpS]

theorem totalDegree_bpLo_le (j : Fin d) : (bpLo j).totalDegree ≤ 2 :=
  (totalDegree_sub _ _).trans (max_le ((totalDegree_bpS_le j).trans (by norm_num))
    ((totalDegree_bpZ_le j).trans (by norm_num)))

theorem totalDegree_bpHi_le (j : Fin d) : (bpHi j).totalDegree ≤ 2 :=
  (totalDegree_add _ _).trans (max_le ((totalDegree_bpS_le j).trans (by norm_num))
    ((totalDegree_bpZ_le j).trans (by norm_num)))

theorem totalDegree_bpRes_le (A : Fin m → Fin d → ℝ) (θ : Fin m → ℝ) (i : Fin m) :
    (bpRes A θ i).totalDegree ≤ 1 := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ((totalDegree_C _).le.trans (by norm_num)))
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact totalDegree_bpZ_le j

theorem totalDegree_bpFit_le (A : Fin m → Fin d → ℝ) (θ : Fin m → ℝ) (E : ℝ) :
    (bpFit A θ E).totalDegree ≤ 2 := by
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_C _).le.trans (by norm_num)) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (totalDegree_pow _ _).trans ?_
  have := totalDegree_bpRes_le A θ i
  omega

theorem totalDegree_bpL1_le (Lb : ℝ) : (bpL1 (d := d) Lb).totalDegree ≤ 2 := by
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_C _).le.trans (by norm_num)) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  exact (totalDegree_bpS_le j).trans (by norm_num)

/-! ### First moments -/

/-- `Ẽ[q]² ≤ Ẽ[q²]` for a degree-`2` pseudoexpectation and `deg q ≤ 1`. -/
theorem bp_sq_apply_le {σ : Type*} (F : PseudoExpectation σ 2) {q : MvPolynomial σ ℝ}
    (hq : q.totalDegree ≤ 1) : F q ^ 2 ≤ F (q ^ 2) := by
  have hdeg : 2 * (q - C (F q)).totalDegree ≤ 2 := by
    have := totalDegree_sub_C_le (p := q) (r := F q)
    omega
  have h := F.map_mul_self_nonneg hdeg
  have e : (q - C (F q)) * (q - C (F q)) = q ^ 2 - C (2 * F q) * q + C (F q ^ 2) := by
    simp only [C_mul, C_pow, map_ofNat]; ring
  rw [e, map_add, map_sub, PseudoExpectation.map_C_mul, PseudoExpectation.map_C] at h
  nlinarith

theorem bpDecode_apply (F : PseudoExpectation (BVar d) 2) (j : Fin d) :
    bpDecode F j = F (bpZ j) := rfl

theorem apply_bpRes (F : PseudoExpectation (BVar d) 2) (A : Fin m → Fin d → ℝ)
    (θ : Fin m → ℝ) (i : Fin m) : F (bpRes A θ i) = ∑ j, A i j * bpDecode F j - θ i := by
  simp [bpRes, bpDecode_apply, map_sum, PseudoExpectation.map_C_mul]

variable {A : Fin m → Fin d → ℝ} {θ : Fin m → ℝ} {E Lb B a : ℝ} {F : PseudoExpectation (BVar d) 2}

/-- **The fit**: `‖A ẑ - θ‖² ≤ E² + a ‖E² - ‖A z - θ‖²‖₂`. -/
theorem decode_fit_le (hF : F.ApproxSatisfies (bpSys A θ E Lb B) a) :
    ∑ i, (∑ j, A i j * bpDecode F j - θ i) ^ 2 ≤ E ^ 2 + a * coeffNorm (bpFit A θ E) := by
  have h1 := hF.neg_le_apply_of_mem bpFit_mem (totalDegree_bpFit_le A θ E)
  have h2 : ∀ i, F (bpRes A θ i) ^ 2 ≤ F (bpRes A θ i ^ 2) := fun i =>
    bp_sq_apply_le F (totalDegree_bpRes_le A θ i)
  have h3 : F (bpFit A θ E) = E ^ 2 - ∑ i, F (bpRes A θ i ^ 2) := by
    rw [bpFit, map_sub, map_sum, PseudoExpectation.map_C]
  have h4 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
  simp only [apply_bpRes] at h4
  linarith

/-- **The `ℓ₁` norm**: `‖ẑ‖₁ ≤ Ẽ[∑ⱼ sⱼ] + a ∑ⱼ (‖sⱼ - zⱼ‖₂ + ‖sⱼ + zⱼ‖₂)`. -/
theorem decode_l1_le (hF : F.ApproxSatisfies (bpSys A θ E Lb B) a) (ha : 0 ≤ a) :
    l1Norm (bpDecode F) ≤ bpObj F + a * bpSlack d := by
  have hj : ∀ j, |bpDecode F j| ≤ F (bpS j) + a * (coeffNorm (bpLo j) + coeffNorm (bpHi j)) := by
    intro j
    have h1 := hF.neg_le_apply_of_mem (bpLo_mem j) (totalDegree_bpLo_le j)
    have h2 := hF.neg_le_apply_of_mem (bpHi_mem j) (totalDegree_bpHi_le j)
    have e1 : F (bpLo j) = F (bpS j) - F (bpZ j) := by rw [bpLo, map_sub]
    have e2 : F (bpHi j) = F (bpS j) + F (bpZ j) := by rw [bpHi, map_add]
    have hn1 := mul_nonneg ha (coeffNorm_nonneg (bpLo j))
    have hn2 := mul_nonneg ha (coeffNorm_nonneg (bpHi j))
    rw [bpDecode_apply, abs_le]
    constructor <;> nlinarith
  have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at this
  simpa [l1Norm, bpObj, bpSlack, map_sum] using this

/-! ### The point `(μ, |μ|)` -/

theorem norm_bpMap_sub (A : Fin m → Fin d → ℝ) (θ : Fin m → ℝ) (z : Vec d) :
    ‖bpMap A z - WithLp.toLp 2 θ‖ = Real.sqrt (∑ i, (∑ j, A i j * z j - θ i) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [bpMap, matMap, Real.norm_eq_abs, sq_abs]

/-- **The point evaluation** at `(z, s) = (μ, |μ|)` satisfies `bpSys` exactly when
`‖A μ - θ‖₂ ≤ E`, `‖μ‖₁ ≤ Lb` and `∑ⱼ (μⱼ² + |μⱼ|²) ≤ B`. -/
theorem ofPoint_satisfies_bpSys {μ : Vec d} (hfit : ‖bpMap A μ - WithLp.toLp 2 θ‖ ≤ E)
    (hl1 : l1Norm μ ≤ Lb) (hball : ∑ j, (μ j ^ 2 + |μ j| ^ 2) ≤ B) :
    (PseudoExpectation.ofPoint 2 (bpPoint μ)).Satisfies (bpSys A θ E Lb B) := by
  refine PseudoExpectation.satisfies_ofPoint (fun p hp => ?_) (fun h hh => by simp [bpSys] at hh)
  simp only [bpSys, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_range] at hp
  rcases hp with ((rfl | rfl | rfl) | ⟨j, rfl⟩) | ⟨j, rfl⟩
  · rw [norm_bpMap_sub, Real.sqrt_le_iff] at hfit
    have : eval (bpPoint μ) (bpFit A θ E) = E ^ 2 - ∑ i, (∑ j, A i j * μ j - θ i) ^ 2 := by
      simp [bpFit, bpRes, bpZ, bpPoint]
    rw [this]
    linarith [hfit.2]
  · have : eval (bpPoint μ) (bpL1 Lb) = Lb - l1Norm μ := by
      simp [bpL1, bpS, bpPoint, l1Norm]
    rw [this]
    linarith
  · have : eval (bpPoint μ) (bpBall (d := d) B) = B - ∑ j, (μ j ^ 2 + |μ j| ^ 2) := by
      simp [bpBall, bpPoint, Fintype.sum_sum_type, Finset.sum_add_distrib]
    rw [this]
    linarith
  · simp only [bpLo, bpS, bpZ, bpPoint, eval_sub, eval_X, Sum.elim_inl, Sum.elim_inr]
    linarith [le_abs_self (μ j)]
  · simp only [bpHi, bpS, bpZ, bpPoint, eval_add, eval_X, Sum.elim_inl, Sum.elim_inr]
    linarith [neg_abs_le (μ j)]

theorem bpObj_ofPoint (μ : Vec d) :
    bpObj (PseudoExpectation.ofPoint 2 (bpPoint μ)) = l1Norm μ := by
  simp [bpObj, bpS, bpPoint, l1Norm]

/-! ### The decoding guarantee -/

/-- When `(μ, |μ|)` is feasible, the solver does not answer `none`. -/
theorem solverAnswer_isSome {γ : ℝ} (ha : 0 ≤ a) {μ : Vec d}
    (hfit : ‖bpMap A μ - WithLp.toLp 2 θ‖ ≤ E) (hl1 : l1Norm μ ≤ Lb)
    (hball : ∑ j, (μ j ^ 2 + |μ j| ^ 2) ≤ B) {ans : Option (PseudoExpectation (BVar d) 2)}
    (hans : SolverAnswerDeg 2 (bpSys A θ E Lb B) a γ bpObj ans) : ans.isSome := by
  cases ans with
  | none =>
    exact absurd (((ofPoint_satisfies_bpSys hfit hl1 hball).approxSatisfies).weaken ha) (hans _)
  | some _ => rfl

/-- **Decoding** (`numerical_implementation.tex`, lines 445–451). Let `A` satisfy RIP at sparsity
`2k` with constant `1/10`, let `μ` be `k`-sparse with `‖A μ - θ‖₂ ≤ E`, `‖μ‖₁ ≤ Lb` and
`∑ⱼ (μⱼ² + |μⱼ|²) ≤ B`. If the solver answers `F` with accuracies `a, γ ≥ 0` small enough that
`E² + (a + γ) ‖E² - ‖Az - θ‖²‖₂ ≤ (E + ξ)²` and `(a + γ) ∑ⱼ (‖sⱼ - zⱼ‖₂ + ‖sⱼ + zⱼ‖₂) + γ ≤ ξ`,
then the decoded point satisfies `‖ẑ - μ‖₂ ≤ 6 (E + 2ξ)`. -/
theorem decode_error {k : ℕ} (hk : 0 < k) {γ ξ : ℝ} (ha : 0 ≤ a) (hγ : 0 ≤ γ)
    (hA : IsRIP (2 * k) (1 / 10) (bpMap A)) {μ : Vec d} (hμ : IsSparse k μ)
    (hfit : ‖bpMap A μ - WithLp.toLp 2 θ‖ ≤ E) (hl1 : l1Norm μ ≤ Lb)
    (hball : ∑ j, (μ j ^ 2 + |μ j| ^ 2) ≤ B)
    (hξfit : E ^ 2 + (a + γ) * coeffNorm (bpFit A θ E) ≤ (E + ξ) ^ 2)
    (hξl1 : (a + γ) * bpSlack d + γ ≤ ξ)
    (hans : SolverAnswerDeg 2 (bpSys A θ E Lb B) a γ bpObj (some F)) :
    ‖bpDecode F - μ‖ ≤ 6 * (E + 2 * ξ) := by
  have hE : 0 ≤ E := (norm_nonneg _).trans hfit
  have hS : 0 ≤ bpSlack d :=
    Finset.sum_nonneg fun j _ => add_nonneg (coeffNorm_nonneg _) (coeffNorm_nonneg _)
  have haγ : 0 ≤ a + γ := add_nonneg ha hγ
  have hξ : 0 ≤ ξ := by nlinarith [mul_nonneg haγ hS]
  have hpt := ((ofPoint_satisfies_bpSys hfit hl1 hball).approxSatisfies).weaken ha
  have hobj := hans.2 _ hpt
  rw [bpObj_ofPoint] at hobj
  have hz1 : ‖bpMap A (bpDecode F) - WithLp.toLp 2 θ‖ ≤ E + ξ := by
    rw [norm_bpMap_sub, Real.sqrt_le_left (by linarith)]
    exact (decode_fit_le hans.1).trans hξfit
  have hz2 : l1Norm (bpDecode F) ≤ l1Norm μ + ξ := by
    have := decode_l1_le hans.1 haγ
    linarith
  exact bp_stable hk hA hμ hξ hfit hz1 hz2

end SparseMean.Deficit
