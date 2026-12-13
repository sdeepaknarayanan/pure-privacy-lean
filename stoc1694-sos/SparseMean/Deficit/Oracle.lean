import SparseMean.Deficit.Defs

/-!
# The deficit test against an abstract solver (`DEFICIT.md` §4.1)

`SolverAnswer A a γ obj ans` is the guarantee of `SoS.Solver.Correct` (sos-lean,
`SumOfSquaresSolver/Spec.lean`), stated on pseudoexpectations rather than on encoded moments:
* an answer `some Ẽ` satisfies `A` up to `a + γ` and has objective at most `γ` above that of every
  pseudoexpectation satisfying `A` up to `a`;
* the answer `none` means that no pseudoexpectation satisfies `A` up to `a`.

The deficit test at threshold `T` passes iff the answer is `some Ẽ` with
`‖A Ẽ[μ̃] - θ‖² ≤ (r + ν_ρ T)² + γ`. Claims:
* (a) `T`-certifiability makes the test pass;
* (b) a passing test makes `θ` certifiable at `T + Δ`, given the slack growth that Lemma M and the
  schedule provide (hypotheses `hmono`, `hgrow`, `hprox` here).
-/

open MvPolynomial SoS
open scoped BigOperators

noncomputable section

namespace SparseMean.Deficit

/-- The guarantee of `SoS.Solver.Correct` for the system `A`, accuracies `(a, γ)` and objective
`obj`. -/
def SolverAnswer {σ : Type*} (A : System σ) (a γ : ℝ) (obj : PseudoExpectation σ 8 → ℝ) :
    Option (PseudoExpectation σ 8) → Prop
  | some E => E.ApproxSatisfies A (a + γ) ∧
      ∀ E' : PseudoExpectation σ 8, E'.ApproxSatisfies A a → obj E ≤ obj E' + γ
  | none => ∀ E' : PseudoExpectation σ 8, ¬ E'.ApproxSatisfies A a

variable {n d m : ℕ} {ι : Type} [Fintype ι]

/-- The deficit objective `‖A Ẽ[μ̃] - θ‖²`, the solver's sum of squared first moments. -/
def proxObj (P : Params d m) (θ : Fin m → ℝ) (E : PseudoExpectation (DVar n d ι) 8) : ℝ :=
  proxDist P E θ ^ 2

/-- The deficit test at `T` passes on the answer `ans`. -/
def TestPass (P : Params d m) (θ : Fin m → ℝ) (T γ : ℝ)
    (ans : Option (PseudoExpectation (DVar n d ι) 8)) : Prop :=
  ∃ E, ans = some E ∧ proxObj P θ E ≤ (P.r + P.nur * T) ^ 2 + γ

/-- The profile test at `T` passes on the answer `ans`: some answer. -/
def TestPassNP (ans : Option (PseudoExpectation (DVar n d ι) 8)) : Prop := ans.isSome

variable {P : Params d m} {eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)} {X : Fin n → Vec d}

/-- **Claim (a)**: if `θ` is `T`-certifiable, the test at `T` passes. -/
theorem testPass_of_cert {θ : Fin m → ℝ} {T γ : ℝ}
    {ans : Option (PseudoExpectation (DVar n d ι) 8)}
    (hans : SolverAnswer (sys P eqs X T) (slack P T) γ (proxObj P θ) ans)
    (hc : Cert P eqs X θ T) : TestPass P θ T γ ans := by
  obtain ⟨E', hE', hprox⟩ := hc
  cases ans with
  | none => exact absurd hE' (hans E')
  | some E =>
    refine ⟨E, rfl, ?_⟩
    have h1 := hans.2 E' hE'
    have h2 : proxObj P θ E' ≤ (P.r + P.nur * T) ^ 2 := by
      unfold proxObj
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hprox 2
    linarith

/-- **Claim (a), profile**: if the program is feasible at `T`, the profile test passes. -/
theorem testPassNP_of_certNP {T γ : ℝ} {obj : PseudoExpectation (DVar n d ι) 8 → ℝ}
    {ans : Option (PseudoExpectation (DVar n d ι) 8)}
    (hans : SolverAnswer (sys P eqs X T) (slack P T) γ obj ans) (hc : CertNP P eqs X T) :
    TestPassNP ans := by
  obtain ⟨E', hE'⟩ := hc
  cases ans with
  | none => exact absurd hE' (hans E')
  | some E => rfl

/-- **Claim (b)**: if the test at `T` passes, `θ` is certifiable at `T + Δ`. The hypotheses are
monotonicity of the program in `T` with the factor `1 + 2Δ/√n` (Lemma M), the slack growth
`(η(T) + γ)(1 + 2Δ/√n) ≤ η(T + Δ)`, and `√γ ≤ ν_ρ Δ`. -/
theorem cert_of_testPass {θ : Fin m → ℝ} {T γ Δ : ℝ} (hγ : 0 ≤ γ) (hr : 0 ≤ P.r + P.nur * T)
    (hmono : ∀ (E : PseudoExpectation (DVar n d ι) 8) (a : ℝ), 0 ≤ a →
      E.ApproxSatisfies (sys P eqs X T) a →
        E.ApproxSatisfies (sys P eqs X (T + Δ)) (a * (1 + 2 * Δ / Real.sqrt n)))
    (hslack : 0 ≤ slack P T)
    (hgrow : (slack P T + γ) * (1 + 2 * Δ / Real.sqrt n) ≤ slack P (T + Δ))
    (hprox : Real.sqrt γ ≤ P.nur * Δ)
    {ans : Option (PseudoExpectation (DVar n d ι) 8)}
    (hans : SolverAnswer (sys P eqs X T) (slack P T) γ (proxObj P θ) ans)
    (hpass : TestPass P θ T γ ans) : Cert P eqs X θ (T + Δ) := by
  obtain ⟨E, rfl, hobj⟩ := hpass
  refine ⟨E, ?_, ?_⟩
  · exact (hmono E _ (by linarith) hans.1).weaken hgrow
  · have h1 : proxDist P E θ ≤ Real.sqrt ((P.r + P.nur * T) ^ 2 + γ) := by
      rw [show proxDist P E θ = Real.sqrt (proxDist P E θ ^ 2) from
        (Real.sqrt_sq (Real.sqrt_nonneg _)).symm]
      exact Real.sqrt_le_sqrt hobj
    have h2 : Real.sqrt ((P.r + P.nur * T) ^ 2 + γ) ≤ (P.r + P.nur * T) + Real.sqrt γ := by
      rw [Real.sqrt_le_left]
      · nlinarith [Real.sq_sqrt hγ, Real.sqrt_nonneg γ]
      · positivity
    linarith

/-- **Claim (b), profile.** -/
theorem certNP_of_testPassNP {T γ Δ : ℝ} {obj : PseudoExpectation (DVar n d ι) 8 → ℝ}
    (hγ : 0 ≤ γ)
    (hmono : ∀ (E : PseudoExpectation (DVar n d ι) 8) (a : ℝ), 0 ≤ a →
      E.ApproxSatisfies (sys P eqs X T) a →
        E.ApproxSatisfies (sys P eqs X (T + Δ)) (a * (1 + 2 * Δ / Real.sqrt n)))
    (hslack : 0 ≤ slack P T)
    (hgrow : (slack P T + γ) * (1 + 2 * Δ / Real.sqrt n) ≤ slack P (T + Δ))
    {ans : Option (PseudoExpectation (DVar n d ι) 8)}
    (hans : SolverAnswer (sys P eqs X T) (slack P T) γ obj ans)
    (hpass : TestPassNP ans) : CertNP P eqs X (T + Δ) := by
  cases ans with
  | none => exact absurd hpass (by simp [TestPassNP])
  | some E => exact ⟨E, (hmono E _ (by linarith) hans.1).weaken hgrow⟩

end SparseMean.Deficit
