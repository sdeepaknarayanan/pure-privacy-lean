import SparseMean.Deficit.Props
import SparseMean.Deficit.Shift
import SparseMean.Deficit.Sens

/-!
# Lemmas M and L discharge the hypotheses of `Props`

* `monoM`: Lemma M (`approxSatisfies_sys_add`, for `n ≥ 2`) is the hypothesis `MonoM`.
* `monoL`: Lemma L (`approxSatisfies_sys_L`, for `d ≥ 1`), followed by Lemma M over `1/κ`. The
  factor is `√2 (1 + 2/(κ√n)) ≤ 2 = η(T + 1/κ)/η(T)` for `κ ≥ 4`, `n ≥ 16`.
-/

open MvPolynomial SoS
open scoped BigOperators

noncomputable section

namespace SparseMean.Deficit

variable {n d m : ℕ} {ι : Type} [Fintype ι]
variable {P : Params d m} {eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)} {X : Fin n → Vec d}

/-- **Lemma M** as the hypothesis `MonoM`. -/
theorem monoM (hn : 2 ≤ n) : MonoM P eqs X :=
  fun _ _ _ _ hδ ha hE => approxSatisfies_sys_add hn hδ ha hE

/-- **Lemma L** as the hypothesis `MonoL`: from `L` to `L' ≥ L`, the profile condition moves from
`T` to `T + 1/κ`. -/
theorem monoL (hn : 16 ≤ n) (hd : 1 ≤ d) (hκ : 4 ≤ P.kappa) (hnuc : 0 ≤ P.nuc) (hL : 0 ≤ P.L)
    {L' : ℝ} (hLL : P.L ≤ L') : MonoL P { P with L := L' } eqs X := by
  intro T ⟨E, hE⟩
  have h1 := approxSatisfies_sys_L hd (T := T) hL hLL (slack_nonneg P hnuc T) hE
  have h2 := approxSatisfies_sys_add (P := { P with L := L' }) (by omega) (T := T)
    (δ := 1 / P.kappa) (by positivity) (mul_nonneg (Real.sqrt_nonneg 2) (slack_nonneg P hnuc T)) h1
  refine ⟨E, h2.weaken ?_⟩
  have hsq : (4 : ℝ) ≤ Real.sqrt n := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hκ' : (4 : ℝ) ≤ P.kappa := by exact_mod_cast hκ
  have hfac : 2 * (1 / (P.kappa : ℝ)) / Real.sqrt n ≤ 1 / 8 := by
    rw [div_le_iff₀ (by linarith)]
    have : 1 / (P.kappa : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    nlinarith
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hslack : slack { P with L := L' } (T + 1 / P.kappa) = 2 * slack P T := by
    have := slack_add_inv P (by omega) T
    simpa [slack] using this
  show Real.sqrt 2 * slack P T * (1 + 2 * (1 / (P.kappa : ℝ)) / Real.sqrt n) ≤
    slack { P with L := L' } (T + 1 / P.kappa)
  rw [hslack]
  have h0 := slack_nonneg P hnuc T
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith [mul_le_mul_of_nonneg_left hfac (mul_nonneg hs0 h0)]

/-- **Approximate monotonicity of the profile in `L`**: `f(L') ≤ f(L) + 1/κ`. -/
theorem profile_le_of_L_le (hn : 16 ≤ n) (hd : 1 ≤ d) (hκ : 4 ≤ P.kappa) (hnuc : 0 ≤ P.nuc)
    (hL : 0 ≤ P.L) {L' : ℝ} (hLL : P.L ≤ L') :
    profile { P with L := L' } eqs X ≤ profile P eqs X + 1 / P.kappa :=
  profile_monoL (monoM (by omega)) (by omega) (by omega) hnuc (monoL hn hd hκ hnuc hL hLL)

/-- **Lemma S** as the hypothesis `SensS`: for data sets that differ only in record `j`,
certificates transfer from `X` at `T` to `X'` at `T + 1` (`η(T+1) = 2^κ η(T) ≥ 4 η(T)`). -/
theorem sensS (hn : 6 ≤ n) (hκ : 2 ≤ P.kappa) (hnuc : 0 ≤ P.nuc) (hnur : 0 ≤ P.nur)
    {X' : Fin n → Vec d} (j : Fin n) (hX : ∀ i, i ≠ j → X i = X' i) : SensS P eqs X X' := by
  intro θ T ⟨E, hE, hprox⟩
  have h := approxSatisfies_pEJ P eqs j hX hn (slack_nonneg P hnuc T) T hE
  refine ⟨pEJ E j, h.weaken ?_, ?_⟩
  · rw [slack_add_one]
    have h4 : (4 : ℝ) ≤ 2 ^ P.kappa := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ P.kappa := pow_le_pow_right₀ (by norm_num) hκ
    exact mul_le_mul_of_nonneg_right h4 (slack_nonneg P hnuc T)
  · have : proxDist P (pEJ E j) θ = proxDist P E θ := by
      simp only [proxDist, meanT_pEJ]
    rw [this]; nlinarith

/-- **Sensitivity `1` of the deficit** (`DEFICIT.md` §3.2), for neighboring data sets. -/
theorem deficit_neighbor (hn : 6 ≤ n) (hκ : 2 ≤ P.kappa) (hnuc : 0 ≤ P.nuc) (hnur : 0 ≤ P.nur)
    {X' : Fin n → Vec d} (hX : Neighbor X X') (θ : Fin m → ℝ) :
    |deficit P eqs X θ - deficit P eqs X' θ| ≤ 1 := by
  obtain ⟨j, hj⟩ := hX
  have h1 := deficit_sens (monoM (P := P) (eqs := eqs) (X := X) (by omega)) (by omega) hκ hnuc
    hnur (sensS hn hκ hnuc hnur j hj) θ
  have h2 := deficit_sens (monoM (P := P) (eqs := eqs) (X := X') (by omega)) (by omega) hκ hnuc
    hnur (sensS hn hκ hnuc hnur j fun i hi => (hj i hi).symm) θ
  rw [abs_le]; constructor <;> linarith

/-- **Sensitivity `1` of the profile.** -/
theorem profile_neighbor (hn : 6 ≤ n) (hκ : 2 ≤ P.kappa) (hnuc : 0 ≤ P.nuc)
    {X' : Fin n → Vec d} (hX : Neighbor X X') :
    |profile P eqs X - profile P eqs X'| ≤ 1 := by
  obtain ⟨j, hj⟩ := hX
  have tr : ∀ {Y Y' : Fin n → Vec d}, (∀ i, i ≠ j → Y i = Y' i) →
      profile P eqs Y' ≤ profile P eqs Y + 1 := fun {Y Y'} hY =>
    thr_le_add (Nat.cast_nonneg n) zero_le_one
      (fun _ _ hc hle _ => certNP_mono (monoM (P := P) (eqs := eqs) (X := Y) (by omega))
        (by omega) hκ hnuc hc hle)
      fun T _ _ ⟨E, hE⟩ => ⟨pEJ E j, (approxSatisfies_pEJ P eqs j hY hn
        (slack_nonneg P hnuc T) T hE).weaken (by
          rw [slack_add_one]
          have h4 : (4 : ℝ) ≤ 2 ^ P.kappa := by
            calc (4 : ℝ) = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ P.kappa := pow_le_pow_right₀ (by norm_num) hκ
          exact mul_le_mul_of_nonneg_right h4 (slack_nonneg P hnuc T))⟩
  have h1 := tr hj
  have h2 := tr (Y := X') (Y' := X) fun i hi => (hj i hi).symm
  rw [abs_le]; constructor <;> linarith

end SparseMean.Deficit
