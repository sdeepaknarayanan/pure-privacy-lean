import SparseMean.Robust.Bound
import SparseMean.SoS.DK
import SumOfSquares.Soundness

/-!
# Lemma 10.6 from resilience, and Theorem 10.1 from Lemma 10.21

* `certMeans_sound`: the deterministic content of **Lemma 10.6** (`lem:sparse-sound`): for every
  encoding with the paper's properties, if the uncorrupted points are `η`-resilient around a
  `μ⋆` with `‖μ⋆‖₂ ≤ R` and `‖A(μ⋆)‖₂ ≤ 2R`, then every `η`-corruption satisfies both conclusions
  with `C_rob = 1 + √(15 + 10 C_res)`.
* `soundConclusions_paper`: the same for `paperFamily`.
* `sparseSound_paper`: `GaussianResilient → SparseSound paperFamily`.
* `theorem10_1`: `GaussianResilient → SparseRIP → Theorem10_1_Law paperFamily`.
-/

open MvPolynomial SoS
open scoped BigOperators

noncomputable section

namespace SparseMean

variable {n d : ℕ}

/-- (P2) inside the program: `Ẽ[1 + η log(1/η) - uᵀ Σ_Y u] ≥ 0`. -/
theorem pE_P2 {k : ℕ} {η : ℝ} (enc : SparseEncoding n d k η) {X : Fin n → Vec d} {T : ℕ}
    {E : PseudoExpectation (PVar n d enc.Aux) 8} (hE : E.Satisfies (progSystem enc.eqs X T))
    (u : Vec d) (hu : ‖u‖ = 1) (hs : IsSparse k u) :
    0 ≤ E (C (1 + η * Real.log (1 / η)) - ∑ a, ∑ b, C (u a * u b) * covP a b) := by
  obtain ⟨Z, hZ⟩ := enc.derive u hu hs
  have h := hZ.rename_vars (Sum.inr : (Fin n × Fin d) ⊕ enc.Aux → PVar n d enc.Aux)
  have hsub : System.map (MvPolynomial.X ∘ (Sum.inr : (Fin n × Fin d) ⊕ enc.Aux → PVar n d enc.Aux))
      (⟨∅, enc.eqs⟩ : System _) ≤ progSystem enc.eqs X T := by
    refine ⟨by simp [System.map], ?_⟩
    rintro _ ⟨e, he, rfl⟩
    simp only [progSystem, Set.mem_union, Set.mem_image]
    exact Or.inr ⟨e, he, by rw [rename_eq_aeval]⟩
  have := Derives.apply_nonneg hE (by norm_num) (Derives.of_subset hsub h)
  rwa [rename_targetPoly] at this

/-- `Ẽ[⟨μ - μ⋆, u⟩] = ⟨Ẽ[μ] - μ⋆, u⟩`. -/
theorem pE_mP {ι : Type} (E : PseudoExpectation (PVar n d ι) 8) (u μs : Vec d) :
    E (mP u μs) = inner ℝ (pEMean E - μs) u := by
  rw [mP, map_sum, inner_eq_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [PseudoExpectation.map_C_mul, map_sub, PseudoExpectation.map_C]
  simp [pEMean]
  ring

/-- **The bound in a fixed direction** (end of the proof of Lemma 10.6):
`⟨Ẽ[μ] - μ⋆, u⟩² ≤ (15 + 10 C_res) ψ(ρ)²`. -/
theorem pE_direction_bound {k : ℕ} {η Cres : ℝ} (enc : SparseEncoding n d k η)
    {X Xs : Fin n → Vec d} {T : ℕ} {μs : Vec d}
    {E : PseudoExpectation (PVar n d enc.Aux) 8} (hE : E.Satisfies (progSystem enc.eqs X T))
    (hn0 : (0 : ℝ) < n) (hη : 0 < η) (hρ8 : η + T / n ≤ 1 / 8)
    (hres : Resilient k η Cres μs Xs) (hX : IsCorruption η Xs X) (u : Vec d) (hu : ‖u‖ = 1)
    (hs : IsSparse k u) :
    inner ℝ (pEMean E - μs) u ^ 2 ≤ (15 + 10 * Cres) * psi (η + T / n) ^ 2 := by
  set ρ := η + T / n with hρ
  have hTn0 : (0 : ℝ) ≤ T / n := by positivity
  have hηρ : η ≤ ρ := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hmain := pE_main_ineq hE hn0.ne' hn0 hη hρ8 hres hX u hu hs (pE_P2 enc hE u hu hs)
  set M := E (mP u μs ^ 2)
  -- pseudoexpectation Cauchy–Schwarz
  have hCS : E (mP u μs) ^ 2 ≤ M := by
    have h := pE_sq_nonneg (E := E) (p := mP u μs - C (E (mP u μs)))
      ((DegLE.sum _ fun a _ => DegLE.C_mul _ ((DegLE.C_mul _ (DegLE.sum _ fun i _ => DegLE.yP i a)).sub
        (DegLE.C _))).sub (DegLE.C _) |>.mono (by norm_num))
    have e : (mP (n := n) (ι := enc.Aux) u μs - C (E (mP u μs))) ^ 2 =
        mP u μs ^ 2 - C (2 * E (mP u μs)) * mP u μs + C (E (mP u μs) ^ 2) := by
      rw [C_mul, C_pow, map_ofNat]; ring
    rw [e, map_add, map_sub, PseudoExpectation.map_C_mul, PseudoExpectation.map_C] at h
    nlinarith
  rw [← pE_mP]
  -- the real bounds
  have h1 : psi η ^ 2 ≤ psi ρ ^ 2 :=
    pow_le_pow_left₀ (psi_nonneg hη.le) (psi_mono hη hηρ hρ8) 2
  have h2 : η * Real.log (1 / η) ≤ ρ * Real.log (1 / ρ) := xlog_mono hη hηρ hρ8
  have h3 : psi ρ ^ 2 = ρ ^ 2 * Real.log (1 / ρ) := psi_sq hρ0 (by linarith)
  have hRHS : 3 * psi η ^ 2 + 6 * ρ * (η * Real.log (1 / η)) +
      6 * Cres * (ρ ^ 2 * Real.log (1 / ρ)) ≤ (9 + 6 * Cres) * psi ρ ^ 2 := by
    have : 6 * ρ * (η * Real.log (1 / η)) ≤ 6 * (ρ ^ 2 * Real.log (1 / ρ)) := by
      have := mul_le_mul_of_nonneg_left h2 hρ0.le; nlinarith
    rw [h3] at h1 ⊢; nlinarith
  have hM0 : 0 ≤ M := le_trans (sq_nonneg _) hCS
  have hpsi0 : 0 ≤ psi ρ ^ 2 := sq_nonneg _
  have : M ≤ (15 + 10 * Cres) * psi ρ ^ 2 := by
    have h58 : 5 / 8 * M ≤ (1 - 3 * ρ) * M := mul_le_mul_of_nonneg_right (by linarith) hM0
    nlinarith
  linarith

/-- **Lemma 10.6** (`lem:sparse-sound`), deterministic content, for every encoding: if `X⋆` is
`η`-resilient around `μ⋆` with constant `C_res ≥ 0`, `‖μ⋆‖₂ ≤ R` and `‖A(μ⋆)‖₂ ≤ 2R`, then every
`η`-corruption `X` of `X⋆` satisfies (1) `μ⋆ ∈ 𝓜_T(X)` for `⌊ηn⌋ ≤ T ≤ n`, and (2)
`‖μ̃ - μ⋆‖_{2,k} ≤ (1 + √(15 + 10 C_res)) ψ(ρ)` for `μ̃ ∈ 𝓜_T(X)`, `ρ = η + T/n ≤ 1/8`. -/
theorem certMeans_sound {m k : ℕ} {R η Cres : ℝ} (enc : SparseEncoding n d k η)
    (A : Vec d →ₗ[ℝ] Vec m) {μs : Vec d} {Xs : Fin n → Vec d} (hn : 0 < n) (hη : 0 < η)
    (hC : 0 ≤ Cres) (hres : Resilient k η Cres μs Xs) (hμR : ‖μs‖ ≤ R)
    (hAμ : ‖A μs‖ ≤ 2 * R) (X : Fin n → Vec d) (hX : IsCorruption η Xs X) :
    (∀ T : ℕ, T ≤ n → ⌊η * n⌋₊ ≤ T → μs ∈ certMeans enc.eqs k R η A X T) ∧
    (∀ T : ℕ, T ≤ n → η + T / n ≤ 1 / 8 → ∀ x ∈ certMeans enc.eqs k R η A X T,
      sparseNorm k (x - μs) ≤ (1 + Real.sqrt (15 + 10 * Cres)) * psi (η + T / n)) := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun T hT hfl => ?_, fun T hT hρ8 x hx => ?_⟩
  · -- part 1: the uncorrupted samples are a solution
    obtain ⟨aux, haux⟩ := enc.extend Xs hres.2.2.2
    set y : PVar n d enc.Aux → ℝ :=
      Sum.elim (wStar X Xs) (Sum.elim (fun p => Xs p.1 p.2) aux)
    have hy : y ∘ Sum.inr = yAssign Xs aux := by
      funext v; rcases v with v | v <;> simp [y, yAssign]
    have hcorr : (Finset.univ.filter fun i => X i ≠ Xs i).card ≤ T :=
      (Nat.le_floor hX).trans hfl
    have hsat : (PseudoExpectation.ofPoint 8 y).Satisfies (progSystem enc.eqs X T) := by
      refine PseudoExpectation.satisfies_ofPoint (fun p hp => ?_) (fun h hh => ?_)
      · simp only [progSystem, Set.mem_singleton_iff] at hp
        subst hp
        have hsum : ∑ i, wStar X Xs i = n - ((Finset.univ.filter fun i => X i ≠ Xs i).card : ℝ) := by
          rw [← sum_one_sub_wStar]; simp
        simp only [cardPoly, wP, map_add, map_sum, eval_X, eval_C, y, Sum.elim_inl, hsum]
        have : ((Finset.univ.filter fun i => X i ≠ Xs i).card : ℝ) ≤ T := by exact_mod_cast hcorr
        linarith
      · simp only [progSystem, Set.mem_union, Set.mem_range, Set.mem_image] at hh
        rcases hh with (⟨i, rfl⟩ | ⟨p, rfl⟩) | ⟨e, he, rfl⟩
        · simp only [wP, map_sub, map_pow, eval_X, y, Sum.elim_inl]
          have := wStar_mul_self X Xs i; nlinarith
        · simp only [wP, yP, map_mul, map_sub, eval_X, eval_C, y, Sum.elim_inl, Sum.elim_inr]
          unfold wStar; split_ifs with h
          · rw [h]; ring
          · ring
        · rw [eval_rename, hy]; exact haux e he
    refine ⟨_, hsat, ?_, hμR, hAμ⟩
    have hmean : pEMean (PseudoExpectation.ofPoint 8 y) = (1 / n : ℝ) • ∑ i, Xs i := by
      ext a
      simp [pEMean, meanP, yP, y, map_sum, Finset.sum_apply]
    rw [hmean, ← sparseNorm_neg, neg_sub]
    exact hres.1
  · -- part 2: the bound in every sparse direction
    obtain ⟨E, hE, h1, -, -⟩ := hx
    have hTn0 : (0 : ℝ) ≤ T / n := by positivity
    have hdir : sparseNorm k (pEMean E - μs) ≤ Real.sqrt (15 + 10 * Cres) * psi (η + T / n) := by
      refine sparseNorm_le_of_inner _ (mul_nonneg (Real.sqrt_nonneg _) (psi_nonneg (by linarith)))
        fun u hu hs => ?_
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact pE_direction_bound enc hE hn0 hη hρ8 hres hX u hu hs
    have hψ : psi η ≤ psi (η + T / n) := psi_mono hη (by linarith) hρ8
    have e : x - μs = (x - pEMean E) + (pEMean E - μs) := by abel
    rw [e]
    refine (sparseNorm_add_le k _ _).trans ?_
    nlinarith

/-- Lemma 10.6, deterministic content, for the paper's family of certifiable means. -/
theorem soundConclusions_paper {m k : ℕ} {R η Cres : ℝ} (A : Vec d →ₗ[ℝ] Vec m) {μs : Vec d}
    {Xs : Fin n → Vec d} (hn : 0 < n) (hη : 0 < η) (hC : 0 ≤ Cres)
    (hres : Resilient k η Cres μs Xs) (hμR : ‖μs‖ ≤ R) (hAμ : ‖A μs‖ ≤ 2 * R)
    (X : Fin n → Vec d) (hX : IsCorruption η Xs X) :
    SoundConclusions paperFamily k R η (1 + Real.sqrt (15 + 10 * Cres)) A μs X :=
  certMeans_sound (dkEncoding n d k η) A hn hη hC hres hμR hAμ X hX

/-- **Lemma 10.6** for the paper's family, from Lemma 10.21 (`GaussianResilient`). -/
theorem sparseSound_paper (hG : GaussianResilient) : SparseSound paperFamily := by
  obtain ⟨C, Cres, hC, hCres, hG⟩ := hG
  refine ⟨C, 1 + Real.sqrt (15 + 10 * Cres), hC, by positivity, ?_⟩
  intro n d m k R η β A μs hk hkd hd hR hη hη8 hβ hβ1 hμ hμR hAμ hn
  have hnpos : 0 < n := by
    have hlogd : 0 < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
    have hlogb : 0 < Real.log (1 / β) := Real.log_pos (by rw [lt_div_iff₀ hβ]; linarith)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hpsi := psi_pos hη hη8
    have : 0 < C * (k ^ 2 * Real.log d + Real.log (1 / β)) / psi η ^ 2 := by positivity
    exact_mod_cast lt_of_lt_of_le this hn
  refine le_trans (MeasureTheory.measure_mono fun Xs hXs => ?_) (hG n d k η β μs hk hkd hd hη hη8 hβ hβ1 hn)
  intro hres
  exact hXs fun X hX =>
    soundConclusions_paper A hnpos hη hCres.le hres hμR hAμ X hX

/-- **Theorem 10.1** at law level for the paper's algorithm (the family of certifiable means of
Definition 10.3 with the encoding of Section 10.2), from Lemma 10.21 and Fact 6.26. -/
theorem theorem10_1 (hG : GaussianResilient) (hR : SparseRIP) :
    Theorem10_1_Law paperFamily :=
  theorem10_1_law_paper (sparseSound_paper hG) hR

end SparseMean
