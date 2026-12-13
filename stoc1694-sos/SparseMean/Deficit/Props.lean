import SparseMean.Deficit.Slack
import SparseMean.Deficit.Convex
import SparseMean.Deficit.Inf

/-!
# The properties of the deficit (`DEFICIT.md` §3)

Range, monotonicity of certifiability in `T`, quasi-convexity, the Lipschitz bound in `θ`,
sensitivity `1`, and the profile versions.

The three program-level lemmas are hypotheses here, in the forms `MonoM`, `SensS`, `MonoL`, and
are discharged by `SparseMean/Deficit/Shift.lean` (Lemmas M and L) and
`SparseMean/Deficit/Sens.lean` (Lemma S):
* Lemma M: monotonicity of the program in `T`, with the factor `1 + 2δ/√n`;
* Lemma S: substitution of `w_j ↦ 0`;
* Lemma L: monotonicity in `L`.
-/

open MvPolynomial SoS
open scoped BigOperators

noncomputable section

namespace SparseMean.Deficit

variable {n d m : ℕ} {ι : Type} [Fintype ι]

/-- Lemma M, as a property of the data. -/
def MonoM (P : Params d m) (eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ))
    (X : Fin n → Vec d) : Prop :=
  ∀ (E : PseudoExpectation (DVar n d ι) 8) (T δ a : ℝ), 0 ≤ δ → 0 ≤ a →
    E.ApproxSatisfies (sys P eqs X T) a →
      E.ApproxSatisfies (sys P eqs X (T + δ)) (a * (1 + 2 * δ / Real.sqrt n))

variable {P : Params d m} {eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)} {X : Fin n → Vec d}

theorem deficit_eq_thr (θ : Fin m → ℝ) : deficit P eqs X θ = thr n (Cert P eqs X θ) := rfl

theorem profile_eq_thr : profile P eqs X = thr n (CertNP P eqs X) := rfl

/-- **Range.** -/
theorem deficit_mem_Icc (θ : Fin m → ℝ) : deficit P eqs X θ ∈ Set.Icc (0 : ℝ) n :=
  thr_mem_Icc (Nat.cast_nonneg n)

theorem profile_mem_Icc : profile P eqs X ∈ Set.Icc (0 : ℝ) n :=
  thr_mem_Icc (Nat.cast_nonneg n)

/-- The slack factor of Lemma M is covered by the schedule: `(1 + 2δ/√n) η(T) ≤ η(T + δ)` for
`n ≥ 4`, `κ ≥ 2` (F4). -/
theorem slack_factor_le (hn : 4 ≤ n) (hκ : 2 ≤ P.kappa) (hnuc : 0 ≤ P.nuc) {T δ : ℝ}
    (hδ : 0 ≤ δ) : slack P T * (1 + 2 * δ / Real.sqrt n) ≤ slack P (T + δ) := by
  have hsq : (2 : ℝ) ≤ Real.sqrt n := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have h1 : 2 * δ / Real.sqrt n ≤ δ := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have h2 := slack_add_ge_one_add (P := P) hnuc hκ (T := T) hδ
  have h3 : 0 ≤ slack P T := slack_nonneg P hnuc T
  nlinarith

/-- A feasible pseudoexpectation stays feasible at larger thresholds (Lemma M and F4). -/
theorem feasible_mono (hM : MonoM P eqs X) (hn : 4 ≤ n) (hκ : 2 ≤ P.kappa) (hnuc : 0 ≤ P.nuc)
    {E : PseudoExpectation (DVar n d ι) 8} {T T' : ℝ} (hE : Feasible P eqs X T E)
    (hTT : T ≤ T') : Feasible P eqs X T' E := by
  have hδ : 0 ≤ T' - T := by linarith
  have h := hM E T (T' - T) (slack P T) hδ (slack_nonneg P hnuc T) hE
  rw [show T + (T' - T) = T' by ring] at h
  refine h.weaken ?_
  have := slack_factor_le (P := P) hn hκ hnuc (T := T) hδ
  rwa [show T + (T' - T) = T' by ring] at this

/-- **Certifiability is monotone in `T`** (Lemma M). -/
theorem cert_mono (hM : MonoM P eqs X) (hn : 4 ≤ n) (hκ : 2 ≤ P.kappa) (hnuc : 0 ≤ P.nuc)
    (hnur : 0 ≤ P.nur) {θ : Fin m → ℝ} {T T' : ℝ} (hc : Cert P eqs X θ T) (hTT : T ≤ T') :
    Cert P eqs X θ T' := by
  obtain ⟨E, hE, hprox⟩ := hc
  have hδ : 0 ≤ T' - T := by linarith
  have h := hM E T (T' - T) (slack P T) hδ (slack_nonneg P hnuc T) hE
  rw [show T + (T' - T) = T' by ring] at h
  refine ⟨E, h.weaken ?_, ?_⟩
  · have := slack_factor_le (P := P) hn hκ hnuc (T := T) hδ
    rwa [show T + (T' - T) = T' by ring] at this
  · nlinarith

theorem certNP_mono (hM : MonoM P eqs X) (hn : 4 ≤ n) (hκ : 2 ≤ P.kappa) (hnuc : 0 ≤ P.nuc)
    {T T' : ℝ} (hc : CertNP P eqs X T) (hTT : T ≤ T') : CertNP P eqs X T' := by
  obtain ⟨E, hE⟩ := hc
  have hδ : 0 ≤ T' - T := by linarith
  have h := hM E T (T' - T) (slack P T) hδ (slack_nonneg P hnuc T) hE
  rw [show T + (T' - T) = T' by ring] at h
  refine ⟨E, h.weaken ?_⟩
  have := slack_factor_le (P := P) hn hκ hnuc (T := T) hδ
  rwa [show T + (T' - T) = T' by ring] at this

/-- Every certifiable `T` bounds the deficit; above the deficit, every `T ≤ n` is certifiable. -/
theorem deficit_le_of_cert {θ : Fin m → ℝ} {T : ℝ} (hT : T ∈ Set.Icc (0 : ℝ) n)
    (hc : Cert P eqs X θ T) : deficit P eqs X θ ≤ T := thr_le hT hc

theorem cert_of_deficit_lt (hM : MonoM P eqs X) (hn : 4 ≤ n) (hκ : 2 ≤ P.kappa)
    (hnuc : 0 ≤ P.nuc) (hnur : 0 ≤ P.nur) {θ : Fin m → ℝ} {T : ℝ}
    (hlt : deficit P eqs X θ < T) (hTn : T ≤ n) : Cert P eqs X θ T :=
  of_thr_lt (fun _ _ hc hle _ => cert_mono hM hn hκ hnuc hnur hc hle) hlt hTn

/-- The profile is at most the deficit. -/
theorem profile_le_deficit (hM : MonoM P eqs X) (hn : 4 ≤ n) (hκ : 2 ≤ P.kappa)
    (hnuc : 0 ≤ P.nuc) (hnur : 0 ≤ P.nur) (θ : Fin m → ℝ) :
    profile P eqs X ≤ deficit P eqs X θ :=
  thr_mono (Nat.cast_nonneg n) (fun _ _ hc hle _ => cert_mono hM hn hκ hnuc hnur hc hle)
    (fun _ _ _ ⟨E, hE, _⟩ => ⟨E, hE⟩)

/-- **Quasi-convexity** (Lemma Q). -/
theorem deficit_quasiconvex (hM : MonoM P eqs X) (hn : 4 ≤ n) (hκ : 2 ≤ P.kappa)
    (hnuc : 0 ≤ P.nuc) (hnur : 0 ≤ P.nur) (θ₁ θ₂ : Fin m → ℝ) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) :
    deficit P eqs X (fun i => t * θ₁ i + (1 - t) * θ₂ i) ≤
      max (deficit P eqs X θ₁) (deficit P eqs X θ₂) := by
  by_contra hcon
  push Not at hcon
  have hmem := deficit_mem_Icc (P := P) (eqs := eqs) (X := X) (fun i => t * θ₁ i + (1 - t) * θ₂ i)
  obtain ⟨T, hT1, hT2⟩ := exists_between hcon
  have hTn : T ≤ n := le_trans hT2.le hmem.2
  obtain ⟨E₁, hE₁, hp₁⟩ :=
    cert_of_deficit_lt hM hn hκ hnuc hnur (lt_of_le_of_lt (le_max_left _ _) hT1) hTn
  obtain ⟨E₂, hE₂, hp₂⟩ :=
    cert_of_deficit_lt hM hn hκ hnuc hnur (lt_of_le_of_lt (le_max_right _ _) hT1) hTn
  have hT0 : 0 ≤ T := le_trans (deficit_mem_Icc θ₁).1 (le_trans (le_max_left _ _) hT1.le)
  have hc : Cert P eqs X (fun i => t * θ₁ i + (1 - t) * θ₂ i) T := by
    refine ⟨pEConvex E₁ E₂ h0 h1, pEConvex_approxSatisfies h0 h1 hE₁ hE₂, ?_⟩
    have := proxDist_pEConvex_le P (E₁ := E₁) (E₂ := E₂) h0 h1 θ₁ θ₂
    have h1t : 0 ≤ 1 - t := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hp₁ h0, mul_le_mul_of_nonneg_left hp₂ h1t]
  have := deficit_le_of_cert ⟨hT0, hTn⟩ hc
  linarith

/-- **Lipschitz bound** in `θ`: `σ(θ') ≤ σ(θ) + ‖θ' - θ‖/ν_ρ`. -/
theorem deficit_lipschitz (hM : MonoM P eqs X) (hn : 4 ≤ n) (hκ : 2 ≤ P.kappa)
    (hnuc : 0 ≤ P.nuc) (hnur : 0 < P.nur) (θ θ' : Fin m → ℝ) :
    deficit P eqs X θ' ≤ deficit P eqs X θ +
      ‖(WithLp.toLp 2 (θ' - θ) : EuclideanSpace ℝ (Fin m))‖ / P.nur := by
  set D := ‖(WithLp.toLp 2 (θ' - θ) : EuclideanSpace ℝ (Fin m))‖ / P.nur
  have hD : 0 ≤ D := div_nonneg (norm_nonneg _) hnur.le
  refine thr_le_add (Nat.cast_nonneg n) hD
    (fun _ _ hc hle _ => cert_mono hM hn hκ hnuc hnur.le hc hle) fun T _ _ hc => ?_
  obtain ⟨E, hE, hp⟩ := hc
  refine ⟨E, feasible_mono hM hn hκ hnuc hE (le_add_of_nonneg_right hD), ?_⟩
  have h1 := proxDist_le_add P E θ θ'
  have h2 : P.nur * D = ‖(WithLp.toLp 2 (θ' - θ) : EuclideanSpace ℝ (Fin m))‖ := by
    simp only [D]; field_simp
  nlinarith

/-- Lemma S, as a property of a pair of data sets. -/
def SensS (P : Params d m) (eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ))
    (X X' : Fin n → Vec d) : Prop :=
  ∀ (θ : Fin m → ℝ) (T : ℝ), Cert P eqs X θ T → Cert P eqs X' θ (T + 1)

/-- **Sensitivity**: `σ_{X'}(θ) ≤ σ_X(θ) + 1` when certificates transfer from `X` at `T` to `X'`
at `T + 1` (Lemma S). -/
theorem deficit_sens (hM : MonoM P eqs X) (hn : 4 ≤ n) (hκ : 2 ≤ P.kappa) (hnuc : 0 ≤ P.nuc)
    (hnur : 0 ≤ P.nur) {X' : Fin n → Vec d} (hS : SensS P eqs X X') (θ : Fin m → ℝ) :
    deficit P eqs X' θ ≤ deficit P eqs X θ + 1 :=
  thr_le_add (Nat.cast_nonneg n) zero_le_one
    (fun _ _ hc hle _ => cert_mono hM hn hκ hnuc hnur hc hle) fun T _ _ hc => hS θ T hc

/-- Lemma L, as a property of two radii. -/
def MonoL (P P' : Params d m) (eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ))
    (X : Fin n → Vec d) : Prop :=
  ∀ T : ℝ, CertNP P eqs X T → CertNP P' eqs X (T + 1 / P.kappa)

/-- **Approximate monotonicity of the profile in `L`**: `f(L') ≤ f(L) + 1/κ`. -/
theorem profile_monoL (hM : MonoM P eqs X) (hn : 4 ≤ n) (hκ : 2 ≤ P.kappa) (hnuc : 0 ≤ P.nuc)
    {P' : Params d m} (hL : MonoL P P' eqs X) :
    profile P' eqs X ≤ profile P eqs X + 1 / P.kappa :=
  thr_le_add (Nat.cast_nonneg n) (by positivity)
    (fun _ _ hc hle _ => certNP_mono hM hn hκ hnuc hc hle) fun T _ _ hc => hL T hc

end SparseMean.Deficit
