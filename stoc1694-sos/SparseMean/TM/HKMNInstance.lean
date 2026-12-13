import SparseMean.TM.Problem
import SparseMean.Deficit.Instances
import SparseMean.Deficit.LowBall
import SparseMean.Bit.Cited
import SparseMean.Bit.QueryRound

/-!
# The deficit as a score of `HKMNPure` (T4, mathematics only)

`ASSEMBLY_PLAN.md` item T4 and `DEFICIT.md` §0.1. For a solver function `solve` that answers every
valid problem correctly (`SolverCorrect`), this file builds the score instance of `HKMNPure` and
proves every clause of `HKMNScore.Hyp` except the time bounds.

* `DPar`: the deficit's public constants (`n, d, m, k, R, ψ̄, B, r, ν_c, ν_ρ, κ, s̄`, the sampler's
  privacy parameter `ε`). The public input of the sampler is `SP Cst = Cst × List (List ℚ) × ℚ`,
  the constants (any type `Cst` with a projection `π : Cst → DPar`), the sketch as a rational
  matrix (row lists, read with `getD`), and `L̂`.
* `valid π p`: the rational parameter tests (`n ≥ 64`, `d, m ≥ 1`, `κ ≥ 4`, `ν_c, ν_ρ > 0`,
  `r ∈ (0, 1)`, `R ≥ 1`, `B ≥ 0`, `s̄ ∈ [1, 4/3]`, `ε ∈ (0, 1/2)`, and the sketch-norm condition
  `lbOK` that puts the low-scoring ball inside `Θ = B(0, 3R)`).
* `deficitScore π : HKMNScore (SP Cst) (List ℚ)`: `dim = m`, `bound = n`, and on valid `p` with
  `n` records `eps = ε`, `rIn = r`, `rOut = 3R`, score the deficit `σ_{X,L̂}(θ)` of
  `Deficit/Defs.lean` with the equations `dkEqs n d k η_c` at the level `η_c` of `s̄`
  (`etaC`); otherwise fixed parameters `1/4, 1/2, 2` and the score `0`. Records are read with
  `getD` (padded or truncated to length `d`): a per-record shape test would break sensitivity.
* `Ev π solve`: rejects (returns `n`) outside `Θ` exactly; returns `0` on invalid inputs; else
  rounds the query to `[θ]_q` (spacing `γ_q(ν_ρ, γ, m)`) and runs `bsearch` with accuracy `γ/2`
  on the test `testQ` computed from `solve` on `defProblem` at `[θ]_q`, with `Δ = min(γ/4, 1/κ)`
  and `γ_s = min(ν_c Δ/2, (ν_ρ Δ)²)`.
* `Lo π solve`: the profile search with `profProblem` (`γ_s = ν_c/(2κ)`, `Δ = 1/κ`, accuracy
  `1`), center `A Ẽ*[μ̃]` read from the solver's output moments at `T_hi`, or `0` when the test at
  `n` fails.
* `HKMNScore.HypMath`: the clauses of `Hyp` without the time bounds, for given `Ev`, `Lo`;
  `HKMNScore.HypMath.hyp` adds the time bounds back.
* **`hypMath_deficit`**: `SolverCorrect solve → (deficitScore π).HypMath (Ev π solve) (Lo π solve)`.

All tests and searches are computable functions of the rational input and the solver's raw
output (`momQ` reads first moments from the output polynomial), so the time bounds can be proved
for these very functions.
-/

open MvPolynomial SoS SoS.Solver SparseMean.Deficit
open scoped BigOperators

noncomputable section

namespace SparseMean.TM

/-! ### Public input and parameter tests -/

/-- The deficit's public constants. -/
structure DPar where
  n : ℕ
  d : ℕ
  m : ℕ
  k : ℕ
  R : ℚ
  psiB : ℚ
  ball : ℚ
  r : ℚ
  nuc : ℚ
  nur : ℚ
  kappa : ℕ
  sb : ℚ
  eps : ℚ

/-- The sampler's public input: constants, sketch (rows), `L̂`. -/
abbrev SP (Cst : Type) := Cst × List (List ℚ) × ℚ

/-- The solver answers every valid problem correctly. -/
def SolverCorrect (solve : Input → Output) : Prop :=
  ∀ P : Problem, P.Valid → ∀ η γ : ℚ, 0 < η → 0 < γ → Correct P η γ (solve (P, η, γ))

variable {Cst : Type} (π : Cst → DPar)

/-- The rational parameters of the deficit program. -/
def qpar (p : SP Cst) : QPar (π p.1).d (π p.1).m :=
  ⟨(π p.1).k, (π p.1).R, p.2.2, (π p.1).psiB, (π p.1).ball, (π p.1).r, (π p.1).nuc, (π p.1).nur,
    (π p.1).kappa, fun i j => (p.2.1.getD i []).getD j 0⟩

/-- The records, padded or truncated to `n × d`. -/
def dataQ (n d : ℕ) (Y : List (List ℚ)) : Fin n → Fin d → ℚ := fun i a => (Y.getD i []).getD a 0

/-- The rational slack `η(T) = ν_c 2^{⌊κT⌋}(1 + {κT})`. -/
def slackQ {d m : ℕ} (Q : QPar d m) (T : ℚ) : ℚ :=
  Q.nuc * ((2 : ℚ) ^ ⌊(Q.kappa : ℚ) * T⌋ * (1 + Int.fract ((Q.kappa : ℚ) * T)))

/-- The bound `4R² + ∑ᵢ (∑ⱼ |Aᵢⱼ|)²` on the coefficient norm of `4R² - ‖Aμ̃‖²`. -/
def normAW {d m : ℕ} (Q : QPar d m) : ℚ := 4 * Q.R ^ 2 + ∑ i, (∑ j, |Q.A i j|) ^ 2

/-- The solver accuracy of the low-ball search, `γ_s = ν_c/(2κ)`. -/
def gsLo {d m : ℕ} (Q : QPar d m) : ℚ := Q.nuc / (2 * Q.kappa)

/-- The low-ball condition `4R² + (η(n) + γ_s) W ≤ (3R - r)²`. -/
def lbOK (n : ℕ) {d m : ℕ} (Q : QPar d m) : Prop :=
  4 * Q.R ^ 2 + (slackQ Q n + gsLo Q) * normAW Q ≤ (3 * Q.R - Q.r) ^ 2

/-- The parameter tests. -/
def ValidP (p : SP Cst) : Prop :=
  64 ≤ (π p.1).n ∧ 1 ≤ (π p.1).d ∧ 1 ≤ (π p.1).m ∧ 4 ≤ (π p.1).kappa ∧ 0 < (π p.1).nuc ∧
    0 < (π p.1).nur ∧ 0 < (π p.1).r ∧ (π p.1).r < 1 ∧ 1 ≤ (π p.1).R ∧ 0 ≤ (π p.1).ball ∧
    1 ≤ (π p.1).sb ∧ (π p.1).sb ≤ 4 / 3 ∧ 0 < (π p.1).eps ∧ (π p.1).eps < 1 / 2 ∧
    lbOK (π p.1).n (qpar π p)

instance (p : SP Cst) : Decidable (ValidP π p) := by unfold ValidP lbOK; infer_instance

/-- The parameter tests, as a Boolean. -/
def valid (p : SP Cst) : Bool := decide (ValidP π p)

/-! ### The level `η_c` of `s̄` -/

open Classical in
/-- A level `η_c` with `1 + η_c log(1/η_c) = s̄`, if there is one. -/
def etaC (sb : ℚ) : ℝ :=
  if h : ∃ η : ℝ, (sb : ℝ) = 1 + η * Real.log (1 / η) then h.choose else 0

theorem exists_eta_level {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 4 / 3) :
    ∃ η : ℝ, s = 1 + η * Real.log (1 / η) := by
  set a := Real.exp (-1)
  have ha0 : 0 < a := Real.exp_pos _
  have ha1 : a ≤ 1 := by
    rw [show (1 : ℝ) = Real.exp 0 from Real.exp_zero.symm]
    exact Real.exp_le_exp.2 (by norm_num)
  have hcont : ContinuousOn (fun η : ℝ => η * Real.log (1 / η)) (Set.Icc a 1) := by
    refine continuousOn_id.mul (Real.continuousOn_log.comp (continuousOn_const.div continuousOn_id
      fun x hx => (lt_of_lt_of_le ha0 hx.1).ne') fun x hx => ?_)
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, one_div, inv_eq_zero]
    exact (lt_of_lt_of_le ha0 hx.1).ne'
  have hfa : a * Real.log (1 / a) = a := by
    simp only [a, one_div, Real.log_inv, Real.log_exp]; ring
  have he3 : (1 : ℝ) / 3 ≤ a := by
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have : a = 1 / Real.exp 1 := by simp [a, Real.exp_neg]
    rw [this, div_le_div_iff₀ (by norm_num) (Real.exp_pos 1)]
    linarith
  have hmem : s - 1 ∈ Set.Icc ((fun η : ℝ => η * Real.log (1 / η)) 1)
      ((fun η : ℝ => η * Real.log (1 / η)) a) := by
    simp only [div_one, Real.log_one, mul_zero, hfa]
    constructor <;> linarith
  obtain ⟨η, -, hη⟩ := intermediate_value_Icc' ha1 hcont hmem
  exact ⟨η, by simp only at hη; linarith⟩

theorem etaC_spec {sb : ℚ} (h1 : 1 ≤ sb) (h2 : sb ≤ 4 / 3) :
    (sb : ℝ) = 1 + etaC sb * Real.log (1 / etaC sb) := by
  have h : ∃ η : ℝ, (sb : ℝ) = 1 + η * Real.log (1 / η) :=
    exists_eta_level (by exact_mod_cast h1)
      (by have := (Rat.cast_le (K := ℝ)).2 h2; push_cast at this; exact this)
  unfold etaC
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

/-! ### Reading the solver's output -/

/-- The coefficient of the variable `v` in a raw polynomial over `N` variables: the sum of the
coefficients of its terms whose exponent list is the unit vector at `v`. -/
def momQ (N v : ℕ) (o : RawPoly) : ℚ :=
  ((o.filter fun t => decide (∀ i : Fin N, t.1.getD i 0 = if (i : ℕ) = v then 1 else 0)).map
    Prod.snd).sum

theorem coeff_toPoly_single {N : ℕ} (o : RawPoly) (v : Fin N) :
    (RawPoly.toPoly N o).coeff (Finsupp.single v 1) = (momQ N v o : ℝ) := by
  classical
  induction o with
  | nil => simp [momQ, toPoly_nil]
  | cons t o ih =>
    rw [toPoly_cons, coeff_add'', ih]
    have hprod : (∏ i : Fin N, (X i : MvPolynomial (Fin N) ℝ) ^ t.1.getD i 0) =
        monomial (Finsupp.indicator Finset.univ
          fun (i : Fin N) (_ : i ∈ Finset.univ) => t.1.getD i 0) 1 :=
      prod_X_pow (fun i : Fin N => t.1.getD i 0) Finset.univ
    rw [hprod, coeff_C_mul, coeff_monomial]
    have hiff : (Finsupp.indicator Finset.univ
        fun (i : Fin N) (_ : i ∈ Finset.univ) => t.1.getD i 0) =
        Finsupp.single v 1 ↔ ∀ i : Fin N, t.1.getD i 0 = if (i : ℕ) = v then 1 else 0 := by
      constructor
      · intro h i
        have := congrArg (· i) h
        simp only [Finsupp.indicator_apply, Finset.mem_univ, dite_true, Finsupp.single_apply]
          at this
        rw [this]
        by_cases hi : i = v
        · subst hi; simp
        · rw [ite_eq_right (Ne.symm hi), ite_eq_right (fun h' => hi (Fin.ext h'))]
      · intro h
        ext i
        simp only [Finsupp.indicator_apply, Finset.mem_univ, dite_true, Finsupp.single_apply]
        rw [h i]
        by_cases hi : i = v
        · subst hi; simp
        · rw [ite_eq_right (Ne.symm hi), ite_eq_right (fun h' => hi (Fin.ext h'))]
    by_cases hm : ∀ i : Fin N, t.1.getD i 0 = if (i : ℕ) = v then 1 else 0
    · have hd : decide (∀ i : Fin N, t.1.getD i 0 = if (i : ℕ) = v then 1 else 0) = true :=
        decide_eq_true hm
      rw [ite_eq_left (hiff.2 hm)]
      simp only [momQ, List.filter_cons, hd, ite_true, List.map_cons, List.sum_cons]
      push_cast; ring
    · have hd : decide (∀ i : Fin N, t.1.getD i 0 = if (i : ℕ) = v then 1 else 0) = false :=
        decide_eq_false hm
      rw [ite_eq_right (fun h => hm (hiff.1 h))]
      simp only [momQ, List.filter_cons, hd, Bool.false_eq_true, ite_false]
      ring

section Read

variable {n d k m : ℕ}

/-- A correct output `some o` is read as the restriction of a pseudoexpectation with the moments
`o`. -/
theorem readAns_of_correct {Q : QPar d m} {Xq : Fin n → Fin d → ℚ} {T sb : ℚ}
    {qs : List RawPoly} {η γ : ℚ} {o : RawPoly}
    (h : Correct (mkProblem n d k Q Xq T sb qs) η γ (some o)) :
    ∃ F : PseudoExpectation (Fin (numVars n d)) 8, HasMoments F (RawPoly.toPoly (numVars n d) o) ∧
      readAns n d k (some o) = some (pERestrict F (idx n d k).injective) := by
  obtain ⟨E, hM, -⟩ := h
  have hex : ∃ E : PseudoExpectation (Fin (numVars n d)) 8,
      HasMoments E (RawPoly.toPoly (numVars n d) o) := ⟨E, hM⟩
  refine ⟨hex.choose, hex.choose_spec, ?_⟩
  simp only [readAns, readPE, dite_eq_left hex, Option.map_some]

/-- The first moments of the read answer are the coefficients `momQ`. -/
theorem meanT_read {F : PseudoExpectation (Fin (numVars n d)) 8} {o : RawPoly}
    (hF : HasMoments F (RawPoly.toPoly (numVars n d) o)) (j : Fin d) :
    meanT (pERestrict F (idx n d k).injective) j = (momQ (numVars n d) (cPos n d 0 j) o : ℝ) := by
  set v := idx n d k (Sum.inr (Sum.inl (0, j)))
  have hv : (v : ℕ) = cPos n d 0 j := by rw [idx_cand]; rfl
  have h1 : meanT (pERestrict F (idx n d k).injective) j = F (X v) := by
    simp [meanT, muT, cand, pERestrict_apply, rename_X, v]
  rw [h1, show (X v : MvPolynomial (Fin (numVars n d)) ℝ) = monomial (Finsupp.single v 1) 1 from rfl,
    hF.1 _ (by rw [Finsupp.degree_single]; norm_num), coeff_toPoly_single, hv]

/-- The center `A Ẽ[μ̃]` read from the output `o`. -/
def centerQ (n d : ℕ) {m : ℕ} (A : Fin m → Fin d → ℚ) (o : RawPoly) (i : Fin m) : ℚ :=
  ∑ j : Fin d, A i j * momQ (numVars n d) (cPos n d 0 j) o

/-- The deficit test at `T` on the solver's output. -/
def testQ (n d : ℕ) {m : ℕ} (Q : QPar d m) (θ : Fin m → ℚ) (γs : ℚ) (out : Output) (T : ℚ) :
    Bool :=
  match out with
  | none => false
  | some o => decide (∑ i, (centerQ n d Q.A o i - θ i) ^ 2 ≤ (Q.r + Q.nur * T) ^ 2 + γs)

theorem center_read {F : PseudoExpectation (Fin (numVars n d)) 8} {o : RawPoly}
    (hF : HasMoments F (RawPoly.toPoly (numVars n d) o)) (Q : QPar d m) (i : Fin m) :
    ∑ j, Q.toParams.A i j * meanT (pERestrict F (idx n d k).injective) j =
      (centerQ n d Q.A o i : ℝ) := by
  simp only [centerQ, Rat.cast_sum, Rat.cast_mul, meanT_read hF]
  rfl

open Classical in
/-- The computable test agrees with `testOf` on correct outputs. -/
theorem testQ_eq {Q : QPar d m} {Xq : Fin n → Fin d → ℚ} {T sb : ℚ} {qs : List RawPoly}
    {η γ : ℚ} {out : Output} (h : Correct (mkProblem n d k Q Xq T sb qs) η γ out)
    (θ : Fin m → ℚ) (γs : ℚ) :
    testQ n d Q θ γs out T =
      decide (TestPass Q.toParams (fun i => (θ i : ℝ)) T γs (readAns n d k out)) := by
  cases out with
  | none =>
    simp only [testQ]
    symm
    rw [decide_eq_false_iff_not]
    rintro ⟨E, hE, -⟩
    exact absurd hE (by simp [readAns])
  | some o =>
    obtain ⟨F, hF, hread⟩ := readAns_of_correct h
    rw [hread]
    simp only [testQ]
    congr 1
    apply propext
    have hobj : proxObj Q.toParams (fun i => (θ i : ℝ)) (pERestrict F (idx n d k).injective) =
        ((∑ i, (centerQ n d Q.A o i - θ i) ^ 2 : ℚ) : ℝ) := by
      rw [proxObj, proxDist, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      push_cast
      simp only [center_read hF]
    constructor
    · intro hle
      refine ⟨_, rfl, ?_⟩
      rw [hobj]
      have := (Rat.cast_le (K := ℝ)).2 hle
      push_cast at this ⊢
      simpa [QPar.toParams] using this
    · rintro ⟨E, hE, hle⟩
      cases hE
      rw [hobj] at hle
      have h' : ((∑ i, (centerQ n d Q.A o i - θ i) ^ 2 : ℚ) : ℝ) ≤
          (((Q.r + Q.nur * T) ^ 2 + γs : ℚ) : ℝ) := by
        push_cast; simpa [QPar.toParams] using hle
      exact_mod_cast h'

open Classical in
/-- The profile test on the solver's output. -/
theorem isSome_eq {Q : QPar d m} {Xq : Fin n → Fin d → ℚ} {T sb : ℚ} {qs : List RawPoly}
    {η γ : ℚ} {out : Output} (h : Correct (mkProblem n d k Q Xq T sb qs) η γ out) :
    out.isSome = decide (TestPassNP (readAns n d k out)) := by
  cases out with
  | none => simp [readAns, TestPassNP]
  | some o =>
    obtain ⟨F, -, hread⟩ := readAns_of_correct h
    simp [hread, TestPassNP]

end Read

/-! ### The rational slack -/

theorem slackQ_cast {d m : ℕ} (Q : QPar d m) (T : ℚ) :
    ((slackQ Q T : ℚ) : ℝ) = slack Q.toParams T := by
  have h1 : ((Q.kappa : ℚ) * T : ℚ) = ((Q.kappa : ℝ) * (T : ℝ) : ℝ) := by push_cast; ring
  simp only [slackQ, slack, slackF, QPar.toParams]
  push_cast
  rw [← h1, Rat.floor_cast]

theorem slackQ_pos {d m : ℕ} {Q : QPar d m} (h : 0 < Q.nuc) (T : ℚ) : 0 < slackQ Q T := by
  have : (0 : ℝ) < slackQ Q T := by
    rw [slackQ_cast]; exact slack_pos _ (by simpa [QPar.toParams] using h) _
  exact_mod_cast this

/-! ### The coefficient norm of `4R² - ‖Aμ̃‖²` -/

theorem coeffNorm_normA_le {n d m : ℕ} {ι : Type} [Fintype ι] (R : ℝ) (A : Fin m → Fin d → ℝ) :
    coeffNorm (normA (n := n) (ι := ι) R A) ≤ 4 * R ^ 2 + ∑ i, (∑ j, |A i j|) ^ 2 := by
  refine (coeffNorm_le_coeffNorm1 _).trans ?_
  have hs : ∀ i, coeffNorm1 (sketchP (n := n) (ι := ι) A i) ≤ ∑ j, |A i j| := fun i =>
    (coeffNorm1_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
      refine (coeffNorm1_mul_le _ _).trans ?_
      rw [coeffNorm1_C, muT, cand, coeffNorm1_X, mul_one])
  refine coeffNorm1_sub_le_of_le (by rw [coeffNorm1_C, abs_of_nonneg (by positivity)])
    ((coeffNorm1_sum_le _ _).trans (Finset.sum_le_sum fun i _ => coeffNorm1_pow_le_of_le (hs i) 2))

/-! ### The score -/

/-- The equations `dkEqs n d k η_c` of the deficit program. -/
def eqsOf (p : SP Cst) : Set (MvPolynomial (DKVar (π p.1).n (π p.1).d (π p.1).k) ℝ) :=
  dkEqs (π p.1).n (π p.1).d (π p.1).k (etaC (π p.1).sb)

/-- The deficit `σ_{X,L̂}(θ)` for the public input `p` and the records `Y`. -/
def defAt (p : SP Cst) (Y : List (List ℚ)) (θ : Fin (π p.1).m → ℝ) : ℝ :=
  deficit (qpar π p).toParams (eqsOf π p) (vecOf (dataQ (π p.1).n (π p.1).d Y)) θ

/-- The total score: the deficit on valid inputs with `n` records, `0` otherwise. -/
def dscore (p : SP Cst) (Y : List (List ℚ)) (θ : EuclideanSpace ℝ (Fin (π p.1).m)) : ℝ :=
  if ValidP π p ∧ Y.length = (π p.1).n then defAt π p Y θ.ofLp else 0

/-- The outer radius `ρ = 3R` (`2` on invalid inputs). -/
def rOutQ (p : SP Cst) : ℚ := if ValidP π p then 3 * (π p.1).R else 2

/-- **The deficit score** handed to `HKMNPure`. -/
def deficitScore : SparseMean.Bit.HKMNScore (SP Cst) (List ℚ) where
  dim p := (π p.1).m
  bound p := (π p.1).n
  eps p := if ValidP π p then (π p.1).eps else 1 / 4
  rIn p := if ValidP π p then (π p.1).r else 1 / 2
  rOut := rOutQ π
  score := dscore π

open SparseMean.Bit

theorem rOut_pos (p : SP Cst) : 0 < (deficitScore π).rOut p := by
  show 0 < (if ValidP π p then 3 * (π p.1).R else 2)
  split_ifs with h
  · have := h.2.2.2.2.2.2.2.2.1; linarith
  · norm_num

theorem rIn_le_rOut (p : SP Cst) : (deficitScore π).rIn p ≤ (deficitScore π).rOut p := by
  show (if ValidP π p then (π p.1).r else 1 / 2) ≤ (if ValidP π p then 3 * (π p.1).R else 2)
  split_ifs with h
  · have := h.2.2.2.2.2.2.2.1; have := h.2.2.2.2.2.2.2.2.1; linarith
  · norm_num

theorem norm_toLp_sub {m : ℕ} (f g : Fin m → ℝ) :
    ‖(WithLp.toLp 2 (f - g) : EuclideanSpace ℝ (Fin m))‖ = Real.sqrt (∑ i, (f i - g i) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, sq_abs]

theorem norm_sq_eq {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) : ‖x‖ = Real.sqrt (∑ i, x.ofLp i ^ 2) := by
  rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, sq_abs]

theorem dist_eq_sqrt {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    dist x y = Real.sqrt (∑ i, (x.ofLp i - y.ofLp i) ^ 2) := by
  rw [EuclideanSpace.dist_eq]; simp [Real.dist_eq, sq_abs]

theorem mem_closedBall_zero_iff' {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    x ∈ Metric.closedBall 0 ρ ↔ ∑ i, x.ofLp i ^ 2 ≤ ρ ^ 2 := by
  rw [_root_.mem_closedBall_zero_iff, norm_sq_eq, Real.sqrt_le_iff]
  exact ⟨fun h => h.2, fun h => ⟨hρ, h⟩⟩

/-- A rational point is in `Θ` iff its rational squared norm is at most `ρ²`. -/
theorem vecOfList_mem_Theta (p : SP Cst) (θ : List ℚ) :
    vecOfList (π p.1).m θ ∈ (deficitScore π).Theta p ↔
      ∑ i : Fin (π p.1).m, (θ.getD i 0) ^ 2 ≤ (deficitScore π).rOut p ^ 2 := by
  change vecOfList (π p.1).m θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (π p.1).m))
    ((deficitScore π).rOut p : ℝ) ↔ _
  rw [mem_closedBall_zero_iff' _ (by exact_mod_cast (rOut_pos π p).le)]
  constructor
  · intro h; exact_mod_cast (show ((∑ i : Fin (π p.1).m, (θ.getD i 0) ^ 2 : ℚ) : ℝ) ≤
      (((deficitScore π).rOut p ^ 2 : ℚ) : ℝ) by push_cast; exact h)
  · intro h
    have := (Rat.cast_le (K := ℝ)).2 h
    push_cast at this
    exact this

/-! ### The clauses `params`, `range`, `sens`, `qconv` -/

theorem deficitScore_params (p : SP Cst) :
    0 < (deficitScore π).eps p ∧ (deficitScore π).eps p < 1 / 2 ∧ 0 < (deficitScore π).rIn p ∧
      (deficitScore π).rIn p < 1 ∧ 1 < (deficitScore π).rOut p := by
  show 0 < (if ValidP π p then (π p.1).eps else 1 / 4) ∧
    (if ValidP π p then (π p.1).eps else 1 / 4) < 1 / 2 ∧
    0 < (if ValidP π p then (π p.1).r else 1 / 2) ∧ (if ValidP π p then (π p.1).r else 1 / 2) < 1 ∧
    1 < (if ValidP π p then 3 * (π p.1).R else 2)
  split_ifs with h
  · obtain ⟨-, -, -, -, -, -, hr0, hr1, hR, -, -, -, he0, he1, -⟩ := h
    exact ⟨he0, he1, hr0, hr1, by linarith⟩
  · norm_num

theorem deficitScore_range (p : SP Cst) (Y : List (List ℚ)) (θ : EuclideanSpace ℝ (Fin (π p.1).m)) :
    0 ≤ (deficitScore π).score p Y θ ∧ (deficitScore π).score p Y θ ≤ (deficitScore π).bound p := by
  show 0 ≤ dscore π p Y θ ∧ dscore π p Y θ ≤ ((π p.1).n : ℝ)
  unfold dscore
  split_ifs with h
  · exact deficit_mem_Icc _
  · exact ⟨le_rfl, Nat.cast_nonneg _⟩

/-- `ReplaceOne` lists of records give neighboring data sets. -/
theorem neighbor_of_replaceOne {n d : ℕ} (hn : 0 < n) {Y Y' : List (List ℚ)}
    (h : ReplaceOne Y Y') : Neighbor (vecOf (dataQ n d Y)) (vecOf (dataQ n d Y')) := by
  obtain ⟨-, j, hj⟩ := h
  refine ⟨if hj' : j < n then ⟨j, hj'⟩ else ⟨0, hn⟩, fun i hi => ?_⟩
  have hij : (i : ℕ) ≠ j := by
    intro e
    by_cases hj' : j < n
    · rw [dite_eq_left_of_eq_true (eq_true hj')] at hi; exact hi (Fin.ext e)
    · exact hj' (e ▸ i.isLt)
  have hrow : Y.getD i [] = Y'.getD i [] := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hj i hij]
  simp only [vecOf, dataQ, hrow]

theorem deficitScore_sens (p : SP Cst) (Y Y' : List (List ℚ)) (h : ReplaceOne Y Y')
    (θ : EuclideanSpace ℝ (Fin (π p.1).m)) :
    |(deficitScore π).score p Y θ - (deficitScore π).score p Y' θ| ≤ 1 := by
  show |dscore π p Y θ - dscore π p Y' θ| ≤ 1
  unfold dscore
  rw [h.1]
  split_ifs with hv
  · obtain ⟨⟨hn, -, -, hκ, hnuc, hnur, -⟩, -⟩ := hv
    exact deficit_neighbor (P := (qpar π p).toParams) (eqs := eqsOf π p) (by omega)
      (show 2 ≤ (π p.1).kappa by omega) (by simpa [QPar.toParams, qpar] using hnuc.le)
      (by simpa [QPar.toParams, qpar] using hnur.le) (neighbor_of_replaceOne (by omega) h) _
  · simp

theorem deficitScore_qconv (p : SP Cst) (Y : List (List ℚ)) (θ₁ θ₂ : EuclideanSpace ℝ (Fin (π p.1).m))
    (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (deficitScore π).score p Y (t • θ₁ + (1 - t) • θ₂) ≤
      max ((deficitScore π).score p Y θ₁) ((deficitScore π).score p Y θ₂) := by
  show dscore π p Y (t • θ₁ + (1 - t) • θ₂) ≤ max (dscore π p Y θ₁) (dscore π p Y θ₂)
  unfold dscore
  split_ifs with hv
  · obtain ⟨⟨hn, -, -, hκ, hnuc, hnur, -⟩, -⟩ := hv
    have he : (t • θ₁ + (1 - t) • θ₂).ofLp = fun i => t * θ₁.ofLp i + (1 - t) * θ₂.ofLp i := by
      funext i; simp
    rw [defAt, he]
    exact deficit_quasiconvex (monoM (by omega)) (by omega) (show 2 ≤ (π p.1).kappa by omega)
      (by simpa [QPar.toParams, qpar] using hnuc.le) (by simpa [QPar.toParams, qpar] using hnur.le)
      _ _ h0 h1
  · simp

/-! ### The evaluator -/

/-- `Δ = min(γ/4, 1/κ)`. -/
def deltaQ (κ : ℕ) (γ : ℚ) : ℚ := min (γ / 4) (1 / κ)

/-- The solver accuracy `γ_s = min(ν_c Δ/2, (ν_ρ Δ)²)` of the evaluator. -/
def gsQ {d m : ℕ} (Q : QPar d m) (γ : ℚ) : ℚ :=
  min (Q.nuc * deltaQ Q.kappa γ / 2) ((Q.nur * deltaQ Q.kappa γ) ^ 2)

/-- The rational query list as a vector. -/
def qvec (m : ℕ) (θ : List ℚ) : Fin m → ℚ := fun j => θ.getD j 0

/-- The rounded query `[θ]_q`, with spacing `γ_q(ν, γ, m)`. -/
def roundQ (m : ℕ) (ν γ : ℚ) (θ : List ℚ) : Fin m → ℚ :=
  fun i => Bit.gammaQ ν γ m * Bit.qRoundRat (Bit.gammaQ ν γ m) (qvec m θ) i

/-- The deficit test of the evaluator at threshold `T`: the solver on `defProblem` at `[θ]_q`. -/
def defTest (solve : Input → Output) (n d k : ℕ) {m : ℕ} (Q : QPar d m) (Xq : Fin n → Fin d → ℚ)
    (sb : ℚ) (θ : List ℚ) (γ : ℚ) (T : ℚ) : Bool :=
  testQ n d Q (roundQ m Q.nur γ θ) (gsQ Q γ)
    (solve (defProblem n d k Q Xq T sb (roundQ m Q.nur γ θ), slackQ Q T, gsQ Q γ)) T

/-- The search of the evaluator, with accuracy `γ/2`. -/
def defSearch (solve : Input → Output) (n d k : ℕ) {m : ℕ} (Q : QPar d m)
    (Xq : Fin n → Fin d → ℚ) (sb : ℚ) (θ : List ℚ) (γ : ℚ) : ℚ :=
  bsearch (defTest solve n d k Q Xq sb θ γ) n (bsearchSteps n (γ / 2))

/-- `θ` is a point of `Θ ∩ ℚ^m`, tested exactly. -/
def InTheta (p : SP Cst) (θ : List ℚ) : Prop :=
  θ.length = (π p.1).m ∧ ∑ i : Fin (π p.1).m, (θ.getD i 0) ^ 2 ≤ rOutQ π p ^ 2

instance (p : SP Cst) (θ : List ℚ) : Decidable (InTheta π p θ) := by
  unfold InTheta; infer_instance

/-- **The evaluator.** Outside `Θ`: `n`. On invalid inputs: `0`. Otherwise the search. -/
def Ev (solve : Input → Output) (a : (SP Cst × List (List ℚ)) × (List ℚ × ℚ)) : ℚ :=
  if InTheta π a.1.1 a.2.1 then
    if ValidP π a.1.1 ∧ a.1.2.length = (π a.1.1.1).n then
      defSearch solve (π a.1.1.1).n (π a.1.1.1).d (π a.1.1.1).k (qpar π a.1.1)
        (dataQ (π a.1.1.1).n (π a.1.1.1).d a.1.2) (π a.1.1.1).sb a.2.1 a.2.2
    else 0
  else (π a.1.1.1).n

theorem sum_sq_sub_comm {m : ℕ} (f g : Fin m → ℝ) :
    ∑ i, (f i - g i) ^ 2 = ∑ i, (g i - f i) ^ 2 :=
  Finset.sum_congr rfl fun _ _ => by ring

/-- **Correctness of the search**: within `γ` of the deficit at the (unrounded) query. -/
theorem defSearch_correct {solve : Input → Output} (hsolve : SolverCorrect solve) {n d k m : ℕ}
    (Q : QPar d m) (Xq : Fin n → Fin d → ℚ) (sb : ℚ) {η : ℝ}
    (hs : (sb : ℝ) = 1 + η * Real.log (1 / η)) (θ : List ℚ) {γ : ℚ} (hn : 16 ≤ n) (hd : 1 ≤ d)
    (hm : 1 ≤ m) (hκ : 4 ≤ Q.kappa) (hnuc : 0 < Q.nuc) (hnur : 0 < Q.nur) (hr0 : 0 ≤ Q.r)
    (hR : Q.R ≠ 0) (hball : 0 ≤ Q.ball) (hγ : 0 < γ) :
    |((defSearch solve n d k Q Xq sb θ γ : ℚ) : ℝ) -
        deficit Q.toParams (dkEqs n d k η) (vecOf Xq) (fun i => ((qvec m θ i : ℚ) : ℝ))| ≤ γ := by
  have hM : MonoM Q.toParams (dkEqs n d k η) (vecOf Xq) := monoM (by omega)
  have hκ' : (4 : ℝ) ≤ Q.kappa := by exact_mod_cast hκ
  have hΔpos : 0 < deltaQ Q.kappa γ :=
    lt_min (by positivity) (by have : (0 : ℚ) < Q.kappa := by exact_mod_cast (by omega : 0 < Q.kappa)
                               positivity)
  have hΔγ : deltaQ Q.kappa γ ≤ γ / 4 := min_le_left _ _
  have hΔκ : deltaQ Q.kappa γ ≤ 1 / Q.kappa := min_le_right _ _
  have hgs : 0 < gsQ Q γ := lt_min (by positivity) (by positivity)
  have hgs1 : gsQ Q γ ≤ Q.nuc * deltaQ Q.kappa γ / 2 := min_le_left _ _
  have hgs2 : gsQ Q γ ≤ (Q.nur * deltaQ Q.kappa γ) ^ 2 := min_le_right _ _
  set θq := roundQ m Q.nur γ θ with hθq
  set Δ := deltaQ Q.kappa γ with hΔ
  set gs := gsQ Q γ with hgsdef
  have hcorr : ∀ T : ℚ, Correct (defProblem n d k Q Xq T sb θq) (slackQ Q T) gs
      (solve (defProblem n d k Q Xq T sb θq, slackQ Q T, gs)) := fun T =>
    hsolve _ (valid_defProblem (by omega) hd Q hR hball Xq T sb θq) _ _ (slackQ_pos hnuc T) hgs
  let ans : ℚ → Option (PseudoExpectation (DVar n d (DKAux d k)) 8) := fun T =>
    readAns n d k (solve (defProblem n d k Q Xq T sb θq, slackQ Q T, gs))
  have htest : defTest solve n d k Q Xq sb θ γ = testOf Q.toParams (fun i => (θq i : ℝ)) gs ans := by
    funext T
    exact testQ_eq (hcorr T) θq gs
  have hans : ∀ T : ℚ, 0 ≤ T → T ≤ n → SolverAnswer (sys Q.toParams (dkEqs n d k η) (vecOf Xq) T)
      (slack Q.toParams T) gs (proxObj Q.toParams (fun i => (θq i : ℝ))) (ans T) := fun T _ _ => by
    have := solverAnswer_defProblem Q Xq T sb θq η hs (hcorr T)
    rwa [slackQ_cast] at this
  have hΔ1 : (Δ : ℝ) ≤ 1 / (Q.toParams.kappa : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 hΔκ; push_cast at this; exact this
  have hg1 : 2 * (gs : ℝ) ≤ Q.toParams.nuc * Δ := by
    have := (Rat.cast_le (K := ℝ)).2 hgs1; push_cast at this
    show 2 * (gs : ℝ) ≤ (Q.nuc : ℝ) * Δ; linarith
  have hg2 : Real.sqrt (gs : ℝ) ≤ Q.toParams.nur * Δ := by
    have := (Rat.cast_le (K := ℝ)).2 hgs2; push_cast at this
    show Real.sqrt (gs : ℝ) ≤ (Q.nur : ℝ) * Δ
    have h0 : (0 : ℝ) ≤ (Q.nur : ℝ) * Δ := by
      have : (0 : ℝ) < Q.nur := by exact_mod_cast hnur
      have : (0 : ℝ) < Δ := by exact_mod_cast hΔpos
      positivity
    calc Real.sqrt (gs : ℝ) ≤ Real.sqrt (((Q.nur : ℝ) * Δ) ^ 2) := Real.sqrt_le_sqrt this
      _ = (Q.nur : ℝ) * Δ := Real.sqrt_sq h0
  have hnucP : (0 : ℝ) < Q.toParams.nuc := by show (0 : ℝ) < (Q.nuc : ℝ); exact_mod_cast hnuc
  have hnurP : (0 : ℝ) < Q.toParams.nur := by show (0 : ℝ) < (Q.nur : ℝ); exact_mod_cast hnur
  have hrP : (0 : ℝ) ≤ Q.toParams.r := by show (0 : ℝ) ≤ (Q.r : ℝ); exact_mod_cast hr0
  have h1 := deficit_eval hM (by omega) hκ hnucP hnurP hrP (γ := γ / 2) (by positivity) (by exact_mod_cast hgs.le) (by exact_mod_cast hΔpos.le) hΔ1 hg1 hg2
    ans hans
  rw [← htest] at h1
  -- the rounding
  set θR : Fin m → ℝ := fun i => ((qvec m θ i : ℚ) : ℝ) with hθR
  have hq : (fun i => (θq i : ℝ)) = fun i => (Bit.qPoint (Bit.gammaQ Q.nur γ m) θR i : ℝ) := by
    funext i
    simp only [hθq, roundQ, Bit.qPoint, hθR]
    rw [Bit.qRound_ratCast]
  have hdist : Real.sqrt (∑ i, ((θq i : ℝ) - θR i) ^ 2) ≤ (Q.nur : ℝ) * γ / 2 := by
    have := Bit.qPoint_dist_le_gammaQ hnur hγ hm θR
    have e := congrFun hq
    simp only [e]
    exact this
  have hnurR : (0 : ℝ) < Q.nur := by exact_mod_cast hnur
  have L1 := deficit_lipschitz hM (by omega) (show 2 ≤ Q.toParams.kappa by show 2 ≤ Q.kappa; omega)
    hnucP.le hnurP θR (fun i => (θq i : ℝ))
  have L2 := deficit_lipschitz hM (by omega) (show 2 ≤ Q.toParams.kappa by show 2 ≤ Q.kappa; omega)
    hnucP.le hnurP (fun i => (θq i : ℝ)) θR
  rw [norm_toLp_sub] at L1 L2
  rw [sum_sq_sub_comm] at L2
  have hb : Real.sqrt (∑ i, ((θq i : ℝ) - θR i) ^ 2) / Q.toParams.nur ≤ (γ : ℝ) / 2 := by
    show Real.sqrt (∑ i, ((θq i : ℝ) - θR i) ^ 2) / (Q.nur : ℝ) ≤ (γ : ℝ) / 2
    rw [div_le_iff₀ hnurR]; linarith
  have hΔγ' : (Δ : ℝ) ≤ (γ : ℝ) / 4 := by
    have := (Rat.cast_le (K := ℝ)).2 hΔγ; push_cast at this; exact this
  push_cast at h1
  unfold defSearch
  rw [abs_le] at h1 ⊢
  have hdef : deficit Q.toParams (dkEqs n d k η) (vecOf Xq) (fun i => ((qvec m θ i : ℚ) : ℝ)) =
      deficit Q.toParams (dkEqs n d k η) (vecOf Xq) θR := rfl
  rw [hdef]
  constructor <;> linarith [h1.1, h1.2]

/-- **The evaluation clause** of `Hyp`. -/
theorem ev_correct {solve : Input → Output} (hsolve : SolverCorrect solve) (p : SP Cst)
    (Y : List (List ℚ)) (θ : List ℚ) (γ : ℚ) (hlen : θ.length = (deficitScore π).dim p)
    (hθ : vecOfList ((deficitScore π).dim p) θ ∈ (deficitScore π).Theta p) (hγ : 0 < γ) :
    |(Ev π solve ((p, Y), (θ, γ)) : ℝ) -
        (deficitScore π).score p Y (vecOfList ((deficitScore π).dim p) θ)| ≤ γ := by
  have hin : InTheta π p θ := ⟨hlen, (vecOfList_mem_Theta π p θ).1 hθ⟩
  show |(Ev π solve ((p, Y), (θ, γ)) : ℝ) - dscore π p Y (vecOfList (π p.1).m θ)| ≤ γ
  unfold Ev dscore
  rw [ite_eq_left hin]
  split_ifs with hv
  · obtain ⟨⟨hn, hd, hm, hκ, hnuc, hnur, hr0, -, hR, hball, hsb1, hsb2, -⟩, -⟩ := hv
    exact defSearch_correct hsolve (qpar π p) _ _ (etaC_spec hsb1 hsb2) θ (by omega) hd hm hκ
      hnuc hnur hr0.le (by show (π p.1).R ≠ 0; exact ne_of_gt (by linarith)) hball hγ
  · simp only [Rat.cast_zero, sub_zero, abs_zero]; exact_mod_cast hγ.le

/-! ### The low-scoring ball -/

/-- The profile test at `T`: the solver on `profProblem` returns moments. -/
def profTest (solve : Input → Output) (n d k : ℕ) {m : ℕ} (Q : QPar d m) (Xq : Fin n → Fin d → ℚ)
    (sb : ℚ) (T : ℚ) : Bool :=
  (solve (profProblem n d k Q Xq T sb, slackQ Q T, gsLo Q)).isSome

/-- The center `A Ẽ[μ̃]` read from an output, `0` for `none`. -/
def centerList (n d : ℕ) {m : ℕ} (A : Fin m → Fin d → ℚ) : Output → List ℚ
  | some o => List.ofFn (centerQ n d A o)
  | none => List.replicate m 0

/-- The upper end `T_hi` of the profile search (accuracy `1`). -/
def loThr (solve : Input → Output) (n d k : ℕ) {m : ℕ} (Q : QPar d m) (Xq : Fin n → Fin d → ℚ)
    (sb : ℚ) : ℚ :=
  (bsearchLH (profTest solve n d k Q Xq sb) n (bsearchSteps n 1)).2

/-- The center of the low-scoring ball: `A Ẽ*[μ̃]` at `T_hi` if the test at `n` passes, else `0`. -/
def loCenter (solve : Input → Output) (n d k : ℕ) {m : ℕ} (Q : QPar d m)
    (Xq : Fin n → Fin d → ℚ) (sb : ℚ) : List ℚ :=
  if profTest solve n d k Q Xq sb n then
    centerList n d Q.A (solve (profProblem n d k Q Xq (loThr solve n d k Q Xq sb) sb,
      slackQ Q (loThr solve n d k Q Xq sb), gsLo Q))
  else List.replicate m 0

/-- **The low-ball function.** -/
def Lo (solve : Input → Output) (a : SP Cst × List (List ℚ)) : List ℚ :=
  if ValidP π a.1 ∧ a.2.length = (π a.1.1).n then
    loCenter solve (π a.1.1).n (π a.1.1).d (π a.1.1).k (qpar π a.1)
      (dataQ (π a.1.1).n (π a.1.1).d a.2) (π a.1.1).sb
  else List.replicate (π a.1.1).m 0

theorem ofLp_vecOfList_ofFn {m : ℕ} (f : Fin m → ℚ) :
    (vecOfList m (List.ofFn f)).ofLp = fun i => (f i : ℝ) := by
  funext i
  simp [vecOfList, List.getD_eq_getElem?_getD]

theorem vecOfList_replicate (m : ℕ) : vecOfList m (List.replicate m 0) = 0 := by
  ext i
  simp [vecOfList, List.getD_eq_getElem?_getD]

/-- **Correctness of the low-ball center** (`lowball`, `deficit_eq_n_of_test_fail`, and the
sketch-norm bound). -/
theorem loCenter_correct {solve : Input → Output} (hsolve : SolverCorrect solve) {n d k m : ℕ}
    (Q : QPar d m) (Xq : Fin n → Fin d → ℚ) (sb : ℚ) {η : ℝ}
    (hs : (sb : ℝ) = 1 + η * Real.log (1 / η)) (hn : 16 ≤ n) (hd : 1 ≤ d) (hκ : 4 ≤ Q.kappa)
    (hnuc : 0 < Q.nuc) (hnur : 0 < Q.nur) (hR : Q.R ≠ 0) (hball : 0 ≤ Q.ball)
    (hlb : lbOK n Q) :
    (loCenter solve n d k Q Xq sb).length = m ∧
      ∑ i, (vecOfList m (loCenter solve n d k Q Xq sb)).ofLp i ^ 2 ≤
        ((3 * Q.R - Q.r : ℚ) : ℝ) ^ 2 ∧
      ∀ θ' θ : EuclideanSpace ℝ (Fin m),
        dist θ' (vecOfList m (loCenter solve n d k Q Xq sb)) ≤ Q.r →
        deficit Q.toParams (dkEqs n d k η) (vecOf Xq) θ'.ofLp ≤
          deficit Q.toParams (dkEqs n d k η) (vecOf Xq) θ.ofLp + 1 := by
  have hM : MonoM Q.toParams (dkEqs n d k η) (vecOf Xq) := monoM (by omega)
  have hκQ : (0 : ℚ) < Q.kappa := by exact_mod_cast (by omega : 0 < Q.kappa)
  have hκR : (4 : ℝ) ≤ Q.kappa := by exact_mod_cast hκ
  have hgl : 0 < gsLo Q := by unfold gsLo; positivity
  have hnucP : (0 : ℝ) < Q.toParams.nuc := by show (0 : ℝ) < (Q.nuc : ℝ); exact_mod_cast hnuc
  have hnurP : (0 : ℝ) < Q.toParams.nur := by show (0 : ℝ) < (Q.nur : ℝ); exact_mod_cast hnur
  have hcorr : ∀ T : ℚ, Correct (profProblem n d k Q Xq T sb) (slackQ Q T) (gsLo Q)
      (solve (profProblem n d k Q Xq T sb, slackQ Q T, gsLo Q)) := fun T =>
    hsolve _ (valid_profProblem (by omega) hd Q hR hball Xq T sb) _ _ (slackQ_pos hnuc T) hgl
  let ans : ℚ → Option (PseudoExpectation (DVar n d (DKAux d k)) 8) := fun T =>
    readAns n d k (solve (profProblem n d k Q Xq T sb, slackQ Q T, gsLo Q))
  have htest : profTest solve n d k Q Xq sb = testNPOf ans := by
    funext T
    exact isSome_eq (hcorr T)
  have hans : ∀ T : ℚ, 0 ≤ T → T ≤ n → SolverAnswer (sys Q.toParams (dkEqs n d k η) (vecOf Xq) T)
      (slack Q.toParams T) (gsLo Q) (fun _ => 0) (ans T) := fun T _ _ => by
    have := solverAnswer_profProblem Q Xq T sb η hs (hcorr T)
    rwa [slackQ_cast] at this
  unfold loCenter loThr
  rw [htest]
  by_cases ht : testNPOf ans (n : ℚ) = true
  · rw [ite_eq_left ht]
    have hΔ1 : (1 / (Q.kappa : ℝ)) ≤ 1 / (Q.toParams.kappa : ℝ) := le_rfl
    have hg1 : 2 * ((gsLo Q : ℚ) : ℝ) ≤ Q.toParams.nuc * (1 / (Q.kappa : ℝ)) := by
      show 2 * ((gsLo Q : ℚ) : ℝ) ≤ (Q.nuc : ℝ) * (1 / (Q.kappa : ℝ))
      unfold gsLo; push_cast
      have : (0 : ℝ) < Q.kappa := by linarith
      field_simp; ring_nf; exact le_rfl
    obtain ⟨E, hE, hsat, hbd⟩ := lowball hM hn hκ hnucP hnurP.le (γs := ((gsLo Q : ℚ) : ℝ))
      (Δ := 1 / (Q.kappa : ℝ)) (by exact_mod_cast hgl.le) (by positivity) hΔ1 hg1 ans hans
      (bsearchSteps n 1) ht
    obtain ⟨-, g2, g3, g4, -⟩ := bsearchLH_spec (testNPOf ans) n (bsearchSteps n 1) ht
    set Th := (bsearchLH (testNPOf ans) n (bsearchSteps n 1)).2 with hTh
    have hcT := hcorr Th
    cases hout : solve (profProblem n d k Q Xq Th sb, slackQ Q Th, gsLo Q) with
    | none =>
      exfalso
      have : ans Th = none := by simp only [ans, hout, readAns]
      rw [this] at hE; exact absurd hE (by simp)
    | some o =>
      rw [hout] at hcT
      obtain ⟨F, hF, hread⟩ := readAns_of_correct hcT
      have hEF : E = pERestrict F (idx n d k).injective := by
        have : ans Th = some (pERestrict F (idx n d k).injective) := by
          simp only [ans, hout, hread]
        rw [this] at hE; exact (Option.some.inj hE).symm
      subst hEF
      have hc : (vecOfList m (centerList n d Q.A (some o))).ofLp =
          fun i => ∑ j, Q.toParams.A i j * meanT (pERestrict F (idx n d k).injective) j := by
        rw [centerList, ofLp_vecOfList_ofFn]
        funext i; rw [center_read hF Q i]
      refine ⟨by simp [centerList], ?_, ?_⟩
      · -- the sketch-norm bound
        rw [hc]
        have h1 := sketch_norm_sq_le hsat
        have h2 := coeffNorm_normA_le (n := n) (ι := DKAux d k) Q.toParams.R Q.toParams.A
        have hW : 4 * Q.toParams.R ^ 2 + ∑ i, (∑ j, |Q.toParams.A i j|) ^ 2 =
            ((normAW Q : ℚ) : ℝ) := by
          simp [normAW, QPar.toParams]
        rw [hW] at h2
        have hThn : (Th : ℝ) ≤ (n : ℝ) := by exact_mod_cast g4
        have h3 : slack Q.toParams Th ≤ slack Q.toParams n :=
          slack_mono _ hnucP.le (show 1 ≤ Q.kappa by omega) hThn
        have h4 : slack Q.toParams n = ((slackQ Q n : ℚ) : ℝ) := by
          rw [slackQ_cast]; push_cast; rfl
        have hlbR := (Rat.cast_le (K := ℝ)).2 hlb
        push_cast at hlbR
        have hsl0 : 0 ≤ slack Q.toParams Th := slack_nonneg _ hnucP.le _
        have hgl0 : (0 : ℝ) ≤ ((gsLo Q : ℚ) : ℝ) := by exact_mod_cast hgl.le
        have hcn := coeffNorm_nonneg (normA (n := n) (ι := DKAux d k) Q.toParams.R Q.toParams.A)
        have h5 : (slack Q.toParams Th + ((gsLo Q : ℚ) : ℝ)) *
            coeffNorm (normA (n := n) (ι := DKAux d k) Q.toParams.R Q.toParams.A) ≤
            (((slackQ Q n : ℚ) : ℝ) + ((gsLo Q : ℚ) : ℝ)) * ((normAW Q : ℚ) : ℝ) :=
          mul_le_mul (by linarith) h2 hcn (by linarith)
        have hR2 : Q.toParams.R = (Q.R : ℝ) := rfl
        rw [hR2] at h1 h5
        push_cast
        linarith
      · intro θ' θ hdist
        have hprox : proxDist Q.toParams (pERestrict F (idx n d k).injective) θ'.ofLp ≤
            Q.toParams.r := by
          have e : proxDist Q.toParams (pERestrict F (idx n d k).injective) θ'.ofLp =
              dist θ' (vecOfList m (centerList n d Q.A (some o))) := by
            rw [dist_eq_sqrt, hc, proxDist, sum_sq_sub_comm]
          rw [e]; exact hdist
        have hb := hbd θ.ofLp θ'.ofLp hprox
        have hq := (Rat.cast_le (K := ℝ)).2 (div_two_pow_bsearchSteps_le n 1 one_pos)
        push_cast at hq
        have hk : 1 / (Q.kappa : ℝ) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith
  · rw [ite_eq_right ht]
    have hfail : ¬ TestPassNP (ans (n : ℚ)) := by simpa [testNPOf] using ht
    have hansn := hans n (Nat.cast_nonneg _) le_rfl
    rw [Rat.cast_natCast] at hansn
    refine ⟨by simp, ?_, ?_⟩
    · rw [vecOfList_replicate]; simp; positivity
    · intro θ' θ _
      rw [deficit_eq_n_of_test_fail hM (by omega) (show 2 ≤ Q.toParams.kappa by
          show 2 ≤ Q.kappa; omega) hnucP.le hnurP.le hansn hfail θ'.ofLp,
        deficit_eq_n_of_test_fail hM (by omega) (show 2 ≤ Q.toParams.kappa by
          show 2 ≤ Q.kappa; omega) hnucP.le hnurP.le hansn hfail θ.ofLp]
      linarith

/-- `σ(θ') ≤ σ(θ) + 1` on `Θ` gives `σ(θ') ≤ inf_Θ σ + 1`. -/
theorem le_sInf_add_one {α : Type*} {S : Set α} (hS : S.Nonempty) (f : α → ℝ) {x : α}
    (h : ∀ θ ∈ S, f x ≤ f θ + 1) : f x ≤ sInf (f '' S) + 1 := by
  have : f x - 1 ≤ sInf (f '' S) :=
    le_csInf (hS.image f) (by rintro _ ⟨θ, hθ, rfl⟩; linarith [h θ hθ])
  linarith

/-- **The low-ball clause** of `Hyp`. -/
theorem lo_correct {solve : Input → Output} (hsolve : SolverCorrect solve) (p : SP Cst)
    (Y : List (List ℚ)) :
    (Lo π solve (p, Y)).length = (deficitScore π).dim p ∧
      Metric.closedBall (vecOfList ((deficitScore π).dim p) (Lo π solve (p, Y)))
          ((deficitScore π).rIn p) ⊆ (deficitScore π).Theta p ∧
      ∀ θ ∈ Metric.closedBall (vecOfList ((deficitScore π).dim p) (Lo π solve (p, Y)))
          ((deficitScore π).rIn p),
        (deficitScore π).score p Y θ ≤
          sInf ((deficitScore π).score p Y '' (deficitScore π).Theta p) + 1 := by
  have hne : ((deficitScore π).Theta p).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (by exact_mod_cast (rOut_pos π p).le)⟩
  by_cases hv : ValidP π p ∧ Y.length = (π p.1).n
  · have hLo : Lo π solve (p, Y) = loCenter solve (π p.1).n (π p.1).d (π p.1).k (qpar π p)
        (dataQ (π p.1).n (π p.1).d Y) (π p.1).sb := by
      unfold Lo; rw [ite_eq_left hv]
    have hvp := hv.1
    obtain ⟨hn, hd, -, hκ, hnuc, hnur, hr0, hr1, hR, hball, hsb1, hsb2, -, -, hlb⟩ := hv.1
    obtain ⟨hlen, hnorm, hlow⟩ := loCenter_correct hsolve (qpar π p)
      (dataQ (π p.1).n (π p.1).d Y) (π p.1).sb (etaC_spec hsb1 hsb2) (by omega) hd hκ hnuc hnur
      (by show (π p.1).R ≠ 0; exact ne_of_gt (by linarith)) hball hlb
    have hrIn : ((deficitScore π).rIn p : ℝ) = ((π p.1).r : ℝ) := by
      show (((if ValidP π p then (π p.1).r else 1 / 2 : ℚ)) : ℝ) = _
      rw [ite_eq_left hvp]
    have hrOut : ((deficitScore π).rOut p : ℝ) = 3 * ((π p.1).R : ℝ) := by
      show ((rOutQ π p : ℚ) : ℝ) = _
      unfold rOutQ; rw [ite_eq_left hvp]; push_cast; ring
    rw [hLo]
    refine ⟨hlen, ?_, ?_⟩
    · intro θ hθ
      rw [Metric.mem_closedBall, hrIn] at hθ
      rw [HKMNScore.Theta, Metric.mem_closedBall, hrOut]
      set c := vecOfList (π p.1).m (loCenter solve (π p.1).n (π p.1).d (π p.1).k (qpar π p)
        (dataQ (π p.1).n (π p.1).d Y) (π p.1).sb)
      have h3 : (0 : ℝ) ≤ 3 * ((π p.1).R : ℝ) - (π p.1).r := by
        have : ((π p.1).r : ℝ) < 1 := by exact_mod_cast hr1
        have : (1 : ℝ) ≤ (π p.1).R := by exact_mod_cast hR
        linarith
      have hc : ‖c‖ ≤ 3 * ((π p.1).R : ℝ) - (π p.1).r := by
        rw [norm_sq_eq, Real.sqrt_le_iff]
        refine ⟨h3, ?_⟩
        have := hnorm; push_cast at this; exact this
      have key : ∀ x : EuclideanSpace ℝ (Fin (π p.1).m), dist x c ≤ (π p.1).r →
          dist x 0 ≤ 3 * ((π p.1).R : ℝ) := fun x hx => by
        have h := dist_triangle x c 0
        rw [dist_zero_right c] at h
        linarith
      exact key θ hθ
    · intro θ' hθ'
      rw [Metric.mem_closedBall, hrIn] at hθ'
      refine le_sInf_add_one hne _ fun θ _ => ?_
      show dscore π p Y θ' ≤ dscore π p Y θ + 1
      unfold dscore
      rw [ite_eq_left hv, ite_eq_left hv]
      exact hlow θ' θ hθ'
  · have hLo : Lo π solve (p, Y) = List.replicate (π p.1).m 0 := by
      unfold Lo; rw [ite_eq_right hv]
    rw [hLo]
    refine ⟨by simp; rfl, ?_, ?_⟩
    · change Metric.closedBall (vecOfList (π p.1).m (List.replicate (π p.1).m 0))
        ((deficitScore π).rIn p : ℝ) ⊆ Metric.closedBall 0 ((deficitScore π).rOut p : ℝ)
      rw [vecOfList_replicate]
      exact Metric.closedBall_subset_closedBall (by exact_mod_cast rIn_le_rOut π p)
    · intro θ' _
      refine le_sInf_add_one hne _ fun θ _ => ?_
      show dscore π p Y θ' ≤ dscore π p Y θ + 1
      unfold dscore
      rw [ite_eq_right hv, ite_eq_right hv]; norm_num

/-! ### The clauses of `Hyp` without the time bounds -/

/-- **All clauses of `HKMNScore.Hyp` except the time bounds**, for a given evaluator `Ev` and
low-ball function `Lo`. -/
structure HypMath {P Rec : Type} (I : HKMNScore P Rec) (Ev : (P × List Rec) × (List ℚ × ℚ) → ℚ)
    (Lo : P × List Rec → List ℚ) : Prop where
  params : ∀ p, 0 < I.eps p ∧ I.eps p < 1 / 2 ∧ 0 < I.rIn p ∧ I.rIn p < 1 ∧ 1 < I.rOut p
  range : ∀ p Y, ∀ θ ∈ I.Theta p, 0 ≤ I.score p Y θ ∧ I.score p Y θ ≤ I.bound p
  sens : ∀ p Y Y', ReplaceOne Y Y' → ∀ θ ∈ I.Theta p, |I.score p Y θ - I.score p Y' θ| ≤ 1
  qconv : ∀ p Y, ∀ θ₁ ∈ I.Theta p, ∀ θ₂ ∈ I.Theta p, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    I.score p Y (t • θ₁ + (1 - t) • θ₂) ≤ max (I.score p Y θ₁) (I.score p Y θ₂)
  eval : ∀ p Y (θ : List ℚ) (γ : ℚ), θ.length = I.dim p → vecOfList (I.dim p) θ ∈ I.Theta p →
    0 < γ → |(Ev ((p, Y), (θ, γ)) : ℝ) - I.score p Y (vecOfList (I.dim p) θ)| ≤ γ
  lowBall : ∀ p Y, (Lo (p, Y)).length = I.dim p ∧
    Metric.closedBall (vecOfList (I.dim p) (Lo (p, Y))) (I.rIn p) ⊆ I.Theta p ∧
    ∀ θ ∈ Metric.closedBall (vecOfList (I.dim p) (Lo (p, Y))) (I.rIn p),
      I.score p Y θ ≤ sInf (I.score p Y '' I.Theta p) + 1

/-- `HypMath` and the time bounds give `Hyp`. -/
theorem HypMath.hyp {P Rec : Type} {I : HKMNScore P Rec} {Ev : (P × List Rec) × (List ℚ × ℚ) → ℚ}
    {Lo : P × List Rec → List ℚ} (h : HypMath I Ev Lo) (encP : P ↪ List Bool)
    (encR : Rec ↪ List Bool) {K E : ℕ}
    (hdim : Turing.MultiTapeTM.ComputableInTimeAndSpace I.dim encP Encoding.encNat
      (fun p => K * ((encP p).length + 1) ^ E) (fun p => K * ((encP p).length + 1) ^ E))
    (hbound : Turing.MultiTapeTM.ComputableInTimeAndSpace I.bound encP Encoding.encNat
      (fun p => K * ((encP p).length + 1) ^ E) (fun p => K * ((encP p).length + 1) ^ E))
    (heps : Turing.MultiTapeTM.ComputableInTimeAndSpace I.eps encP Encoding.encRat
      (fun p => K * ((encP p).length + 1) ^ E) (fun p => K * ((encP p).length + 1) ^ E))
    (hrIn : Turing.MultiTapeTM.ComputableInTimeAndSpace I.rIn encP Encoding.encRat
      (fun p => K * ((encP p).length + 1) ^ E) (fun p => K * ((encP p).length + 1) ^ E))
    (hrOut : Turing.MultiTapeTM.ComputableInTimeAndSpace I.rOut encP Encoding.encRat
      (fun p => K * ((encP p).length + 1) ^ E) (fun p => K * ((encP p).length + 1) ^ E))
    (hEv : Turing.MultiTapeTM.ComputableInTimeAndSpace Ev
      (Encoding.encPair (encSIn encP encR) (Encoding.encPair (Encoding.encList Encoding.encRat)
        Encoding.encRat)) Encoding.encRat
      (fun a => K * ((Encoding.encPair (encSIn encP encR) (Encoding.encPair
        (Encoding.encList Encoding.encRat) Encoding.encRat) a).length + I.size a.1.1 + 1) ^ E)
      (fun a => K * ((Encoding.encPair (encSIn encP encR) (Encoding.encPair
        (Encoding.encList Encoding.encRat) Encoding.encRat) a).length + I.size a.1.1 + 1) ^ E))
    (hLo : Turing.MultiTapeTM.ComputableInTimeAndSpace Lo (encSIn encP encR)
      (Encoding.encList Encoding.encRat)
      (fun a => K * ((encSIn encP encR a).length + I.size a.1 + 1) ^ E)
      (fun a => K * ((encSIn encP encR a).length + I.size a.1 + 1) ^ E)) :
    I.Hyp encP encR K E :=
  ⟨h.params, hdim, hbound, heps, hrIn, hrOut, h.range, h.sens, h.qconv, ⟨Ev, hEv, h.eval⟩,
    ⟨Lo, hLo, h.lowBall⟩⟩

/-- **The deficit score satisfies every clause of `Hyp` except the time bounds**, with the
evaluator `Ev π solve` and the low-ball function `Lo π solve`, for every correct solver. -/
theorem hypMath_deficit {solve : Input → Output} (hsolve : SolverCorrect solve) :
    HypMath (deficitScore π) (Ev π solve) (Lo π solve) where
  params := deficitScore_params π
  range p Y θ _ := deficitScore_range π p Y θ
  sens p Y Y' h θ _ := deficitScore_sens π p Y Y' h θ
  qconv p Y θ₁ _ θ₂ _ t h0 h1 := deficitScore_qconv π p Y θ₁ θ₂ t h0 h1
  eval p Y θ γ hlen hθ hγ := ev_correct π hsolve p Y θ γ hlen hθ hγ
  lowBall p Y := lo_correct π hsolve p Y

end SparseMean.TM
