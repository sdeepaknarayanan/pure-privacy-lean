import SparseMean.Deficit.Props
import SparseMean.Deficit.Oracle
import SparseMean.Deficit.Search

/-!
# Computing the deficit and the profile with an abstract solver (`DEFICIT.md` §4)

Given the solver's answers at all rational thresholds `T ∈ [0, n]`, each with the guarantee
`SolverAnswer` of `SoS.Solver.Correct`, the binary search `bsearch` on the deficit test
(`TestPass`) returns `σ_{X,L}(θ)` up to `γ/2 + Δ`. The same search on the profile test returns
`f_X(L)` up to `γ/2 + Δ`. The step `Δ` must satisfy `Δ ≤ 1/κ`, `2γ_s ≤ ν_c Δ` and
`√γ_s ≤ ν_ρ Δ` (claim (b) of §4.1, with `n ≥ 16`, `κ ≥ 4`).
-/

open MvPolynomial SoS
open scoped BigOperators

noncomputable section

namespace SparseMean.Deficit

variable {n d m : ℕ} {ι : Type} [Fintype ι]
variable {P : Params d m} {eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)} {X : Fin n → Vec d}

/-- **The slack growth of claim (b)**: `(η(T) + γ_s)(1 + 2Δ/√n) ≤ η(T + Δ)` for `n ≥ 16`,
`κ ≥ 4`, `0 ≤ Δ ≤ 1/κ` and `2γ_s ≤ ν_c Δ` (F1, F3). -/
theorem slack_growth (hn : 16 ≤ n) (hκ : 4 ≤ P.kappa) (hnuc : 0 < P.nuc) {T Δ γ : ℝ}
    (hT : 0 ≤ T) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / P.kappa) (hγ0 : 0 ≤ γ)
    (hγ : 2 * γ ≤ P.nuc * Δ) :
    (slack P T + γ) * (1 + 2 * Δ / Real.sqrt n) ≤ slack P (T + Δ) := by
  have hsq : (4 : ℝ) ≤ Real.sqrt n := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hκ' : (4 : ℝ) ≤ P.kappa := by exact_mod_cast hκ
  have hfac : 2 * Δ / Real.sqrt n ≤ Δ / 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hfac0 : 0 ≤ 2 * Δ / Real.sqrt n := by positivity
  have hΔle : Δ ≤ 1 / 4 := hΔ1.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have h1 := slack_add_ge P hnuc.le (by omega) (T := T) hΔ0 hΔ1
  have h2 : P.nuc ≤ slack P T := by
    have := one_le_slackF P.kappa hT
    unfold slack; nlinarith
  have hκΔ : 2 * Δ ≤ P.kappa * Δ / 2 := by nlinarith
  nlinarith

open Classical in
/-- The deficit test as a Boolean function of the threshold. -/
def testOf (P : Params d m) (θ : Fin m → ℝ) (γs : ℝ)
    (ans : ℚ → Option (PseudoExpectation (DVar n d ι) 8)) (T : ℚ) : Bool :=
  decide (TestPass P θ T γs (ans T))

open Classical in
/-- The profile test as a Boolean function of the threshold. -/
def testNPOf (ans : ℚ → Option (PseudoExpectation (DVar n d ι) 8)) (T : ℚ) : Bool :=
  decide (TestPassNP (ans T))

/-- **The deficit to `γ/2 + Δ`.** -/
theorem deficit_eval (hM : MonoM P eqs X) (hn : 16 ≤ n) (hκ : 4 ≤ P.kappa) (hnuc : 0 < P.nuc)
    (hnur : 0 < P.nur) (hr : 0 ≤ P.r) {θ : Fin m → ℝ} {γ : ℚ} {γs Δ : ℝ} (hγ : 0 < γ)
    (hγs : 0 ≤ γs) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / P.kappa) (hg1 : 2 * γs ≤ P.nuc * Δ)
    (hg2 : Real.sqrt γs ≤ P.nur * Δ)
    (ans : ℚ → Option (PseudoExpectation (DVar n d ι) 8))
    (hans : ∀ T : ℚ, 0 ≤ T → T ≤ n →
      SolverAnswer (sys P eqs X T) (slack P T) γs (proxObj P θ) (ans T)) :
    |((bsearch (testOf P θ γs ans) n (bsearchSteps n γ) : ℚ) : ℝ) - deficit P eqs X θ| ≤
      (γ : ℝ) / 2 + Δ := by
  have hn4 : 4 ≤ n := by omega
  have hκ2 : 2 ≤ P.kappa := by omega
  have hmem := deficit_mem_Icc (P := P) (eqs := eqs) (X := X) θ
  refine bsearch_spec_gamma _ n γ hγ _ Δ hmem.1 hmem.2 hΔ0 (fun T h0 hTn hlt => ?_)
    (fun T h0 hTn hpass => ?_)
  · have hTn' : (T : ℝ) ≤ n := by exact_mod_cast hTn
    have hc := cert_of_deficit_lt hM hn4 hκ2 hnuc.le hnur.le hlt hTn'
    simpa [testOf] using testPass_of_cert (hans T h0 hTn) hc
  · have hpass' : TestPass P θ T γs (ans T) := by simpa [testOf] using hpass
    have hT0 : (0 : ℝ) ≤ T := by exact_mod_cast h0
    have hc : Cert P eqs X θ ((T : ℝ) + Δ) :=
      cert_of_testPass hγs (by positivity)
        (fun E a ha hE => hM E T Δ a hΔ0 ha hE) (slack_nonneg P hnuc.le _)
        (slack_growth hn hκ hnuc hT0 hΔ0 hΔ1 hγs hg1) hg2 (hans T h0 hTn) hpass'
    by_cases hle : (T : ℝ) + Δ ≤ n
    · exact deficit_le_of_cert ⟨by linarith, hle⟩ hc
    · push Not at hle; linarith [hmem.2]

/-- **The profile to `γ/2 + Δ`.** -/
theorem profile_eval (hM : MonoM P eqs X) (hn : 16 ≤ n) (hκ : 4 ≤ P.kappa) (hnuc : 0 < P.nuc)
    {γ : ℚ} {γs Δ : ℝ} (hγ : 0 < γ) (hγs : 0 ≤ γs) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1 / P.kappa)
    (hg1 : 2 * γs ≤ P.nuc * Δ) {obj : PseudoExpectation (DVar n d ι) 8 → ℝ}
    (ans : ℚ → Option (PseudoExpectation (DVar n d ι) 8))
    (hans : ∀ T : ℚ, 0 ≤ T → T ≤ n → SolverAnswer (sys P eqs X T) (slack P T) γs obj (ans T)) :
    |((bsearch (testNPOf ans) n (bsearchSteps n γ) : ℚ) : ℝ) - profile P eqs X| ≤
      (γ : ℝ) / 2 + Δ := by
  have hn4 : 4 ≤ n := by omega
  have hκ2 : 2 ≤ P.kappa := by omega
  have hmem := profile_mem_Icc (P := P) (eqs := eqs) (X := X)
  have hup : ∀ T T', CertNP P eqs X T → T ≤ T' → T' ≤ (n : ℝ) → CertNP P eqs X T' :=
    fun _ _ hc hle _ => certNP_mono hM hn4 hκ2 hnuc.le hc hle
  refine bsearch_spec_gamma _ n γ hγ _ Δ hmem.1 hmem.2 hΔ0 (fun T h0 hTn hlt => ?_)
    (fun T h0 hTn hpass => ?_)
  · have hTn' : (T : ℝ) ≤ n := by exact_mod_cast hTn
    have hc : CertNP P eqs X T := of_thr_lt hup hlt hTn'
    simpa [testNPOf] using testPassNP_of_certNP (hans T h0 hTn) hc
  · have hpass' : TestPassNP (ans T) := by simpa [testNPOf] using hpass
    have hT0 : (0 : ℝ) ≤ T := by exact_mod_cast h0
    have hc : CertNP P eqs X ((T : ℝ) + Δ) :=
      certNP_of_testPassNP hγs (fun E a ha hE => hM E T Δ a hΔ0 ha hE)
        (slack_nonneg P hnuc.le _) (slack_growth hn hκ hnuc hT0 hΔ0 hΔ1 hγs hg1)
        (hans T h0 hTn) hpass'
    by_cases hle : (T : ℝ) + Δ ≤ n
    · exact thr_le ⟨by linarith, hle⟩ hc
    · push Not at hle; linarith [hmem.2]

end SparseMean.Deficit
