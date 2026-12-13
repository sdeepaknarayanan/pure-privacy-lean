import SparseMean.Deficit.Eval
import SparseMean.Deficit.FirstMoment

/-!
# The low-scoring ball (`DEFICIT.md` §3.5, Lemma B)

Run the profile search (no proximity) on the abstract solver's answers.
* If the test at `n` fails, the deficit is `n` everywhere.
* Otherwise, let `Ẽ*` be the answer at the search's upper end `T_hi`. Every `θ'` with
  `‖A Ẽ*[μ̃] - θ'‖ ≤ r` has `σ(θ') ≤ σ(θ) + n/2^steps + Δ` for every `θ`. Moreover
  `‖A Ẽ*[μ̃]‖² ≤ 4R² + (η(T_hi) + γ_s)‖4R² - ‖Aμ̃‖²‖`, which places the ball inside
  `Θ = B(0, 3R)` once the slack is small.
-/

open MvPolynomial SoS
open scoped BigOperators

noncomputable section

namespace SparseMean.Deficit

variable {n d m : ℕ} {ι : Type} [Fintype ι]
variable {P : Params d m} {eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)} {X : Fin n → Vec d}

/-- If the profile test at `n` fails, the deficit is `n` everywhere. -/
theorem deficit_eq_n_of_test_fail (hM : MonoM P eqs X) (hn : 4 ≤ n) (hκ : 2 ≤ P.kappa)
    (hnuc : 0 ≤ P.nuc) (hnur : 0 ≤ P.nur) {γs : ℝ} {obj : PseudoExpectation (DVar n d ι) 8 → ℝ}
    {ans : Option (PseudoExpectation (DVar n d ι) 8)}
    (hans : SolverAnswer (sys P eqs X n) (slack P n) γs obj ans) (hfail : ¬ TestPassNP ans)
    (θ : Fin m → ℝ) : deficit P eqs X θ = n := by
  have hmem := deficit_mem_Icc (P := P) (eqs := eqs) (X := X) θ
  refine le_antisymm hmem.2 (not_lt.1 fun hlt => hfail ?_)
  obtain ⟨E, hE, -⟩ := cert_of_deficit_lt hM hn hκ hnuc hnur hlt le_rfl
  exact testPassNP_of_certNP hans ⟨E, hE⟩

/-- **Lemma B**: the low-scoring ball. -/
theorem lowball (hM : MonoM P eqs X) (hn : 16 ≤ n) (hκ : 4 ≤ P.kappa) (hnuc : 0 < P.nuc)
    (hnur : 0 ≤ P.nur) {γs Δ : ℝ} (hγs : 0 ≤ γs) (hΔ0 : 0 ≤ Δ)
    (hΔ1 : Δ ≤ 1 / P.kappa) (hg1 : 2 * γs ≤ P.nuc * Δ) {obj : PseudoExpectation (DVar n d ι) 8 → ℝ}
    (ans : ℚ → Option (PseudoExpectation (DVar n d ι) 8))
    (hans : ∀ T : ℚ, 0 ≤ T → T ≤ n → SolverAnswer (sys P eqs X T) (slack P T) γs obj (ans T))
    (steps : ℕ) (htest : testNPOf ans (n : ℚ) = true) :
    ∃ E, ans (bsearchLH (testNPOf ans) n steps).2 = some E ∧
      E.ApproxSatisfies (sys P eqs X ((bsearchLH (testNPOf ans) n steps).2 : ℝ))
        (slack P ((bsearchLH (testNPOf ans) n steps).2 : ℝ) + γs) ∧
      ∀ θ θ' : Fin m → ℝ, proxDist P E θ' ≤ P.r →
        deficit P eqs X θ' ≤ deficit P eqs X θ + (n : ℝ) / 2 ^ steps + Δ := by
  have hn4 : 4 ≤ n := by omega
  have hκ2 : 2 ≤ P.kappa := by omega
  set p := bsearchLH (testNPOf ans) n steps with hp
  obtain ⟨g1, g2, g3, g4, -⟩ := bsearchLH_spec (testNPOf ans) n steps htest
  have hpass : TestPassNP (ans p.2) := by simpa [testNPOf] using g1
  obtain ⟨E, hE⟩ : ∃ E, ans p.2 = some E := Option.isSome_iff_exists.1 hpass
  have hans' := hans p.2 (g2.trans g3) g4
  rw [hE] at hans'
  refine ⟨E, hE, hans'.1, fun θ θ' hprox => ?_⟩
  -- bounds from the search, with `σ := profile`
  have hup : ∀ T T', CertNP P eqs X T → T ≤ T' → T' ≤ (n : ℝ) → CertNP P eqs X T' :=
    fun _ _ hc hle _ => certNP_mono hM hn4 hκ2 hnuc.le hc hle
  have hpm := profile_mem_Icc (P := P) (eqs := eqs) (X := X)
  obtain ⟨hlo, -, hgap⟩ := bsearchLH_bounds (testNPOf ans) n steps (profile P eqs X) Δ hpm.1
    (fun T h0 hTn hlt => by
      have hTn' : (T : ℝ) ≤ n := by exact_mod_cast hTn
      have hc : CertNP P eqs X T := of_thr_lt hup hlt hTn'
      simpa [testNPOf] using testPassNP_of_certNP (hans T h0 hTn) hc)
    (fun T h0 hTn hpass => by
      have hpass' : TestPassNP (ans T) := by simpa [testNPOf] using hpass
      have hT0 : (0 : ℝ) ≤ T := by exact_mod_cast h0
      have hc : CertNP P eqs X ((T : ℝ) + Δ) :=
        certNP_of_testPassNP hγs (fun E a ha hE => hM E T Δ a hΔ0 ha hE)
          (slack_nonneg P hnuc.le _) (slack_growth hn hκ hnuc hT0 hΔ0 hΔ1 hγs hg1)
          (hans T h0 hTn) hpass'
      by_cases hle : (T : ℝ) + Δ ≤ n
      · exact thr_le ⟨by linarith, hle⟩ hc
      · push Not at hle; linarith [hpm.2])
    htest
  have hgap' : ((p.2 : ℚ) : ℝ) - (p.1 : ℝ) ≤ (n : ℝ) / 2 ^ steps := by
    have := (Rat.cast_le (K := ℝ)).2 hgap
    simpa [Rat.cast_sub, Rat.cast_div, Rat.cast_pow] using this
  have hT0 : (0 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast g2.trans g3
  -- `θ'` is certifiable at `T_hi + Δ`
  have hc : Cert P eqs X θ' ((p.2 : ℝ) + Δ) := by
    refine ⟨E, ?_, ?_⟩
    · exact (hM E p.2 Δ _ hΔ0 (by linarith [slack_nonneg P hnuc.le (p.2 : ℝ)]) hans'.1).weaken
        (slack_growth hn hκ hnuc hT0 hΔ0 hΔ1 hγs hg1)
    · nlinarith
  have hσ' : deficit P eqs X θ' ≤ (p.2 : ℝ) + Δ := by
    by_cases hle : (p.2 : ℝ) + Δ ≤ n
    · exact deficit_le_of_cert ⟨by linarith, hle⟩ hc
    · push Not at hle; linarith [(deficit_mem_Icc (P := P) (eqs := eqs) (X := X) θ').2]
  have hσ : (p.1 : ℝ) ≤ deficit P eqs X θ :=
    hlo.trans (profile_le_deficit hM hn4 hκ2 hnuc.le hnur θ)
  linarith

end SparseMean.Deficit
