import SparseMean.Radius
import SparseMean.RadiusPaper
import SparseMean.Crossing
import SparseMean.Bit.RadiusImpl

/-!
# Radius selection for an abstract profile

`radius_select` (`SparseMean/Radius.lean`) is stated for the ideal law's exact profile. Its utility proof
uses only two properties of the profile `f : ℝ → ℝ` (for the target `μ⋆` with `L⋆ = ‖μ⋆‖₁`):
* (W) witness: `L⋆ ≤ L → f L ≤ η n`;
* (S) soundness: `0 ≤ L → f L ≤ n/32 + n/128 → L⋆ ≤ L + C₀ √k`.
No range, monotonicity or integrality of `f` is used. Here the proof is redone for an abstract `f`
with these two hypotheses, a general exponent `a > 0` per stage (the ideal law has `a = ε/8`), general
`δ₀ > 0`, `C₀` and grid sizes `J_c`, `J_f`.

## Main results

* `radius_select_abs`: the bad pairs of the two exact crossing laws have mass at most `β`.
* `radius_select_abs_M1`: the same with the ideal law's grid sizes, `δ₀ = delta0 C_rob η`, `C₀ = constC0 C_rob`
  and `μ⋆` sparse with `‖μ⋆‖₂ ≤ R`.
* `radius_select_abs_perturbed`, `radius_select_abs_perturbed'`: for laws pointwise at most
  `e^{κ₁}`, `e^{κ₂}` (or `e^{κ}`, `e^{κ}`) times the exact ones, as given by
  `SparseMean.Bit.radiusImpl_le_exact`, the bad mass is at most `e^{κ₁ + κ₂} β` (or `e^{2κ} β`).
* `Bit.exactProb_eq_expMass_gen`: `exactProb a` is `expMass … a`, for every `a`.
-/

open scoped BigOperators

noncomputable section

namespace SparseMean

variable {d : ℕ}

/-! ### The laws and the good event for an abstract profile -/

/-- The coarse crossing law of an abstract profile `f` (target `n/32`, exponent `a`). -/
def coarseMassF (f : ℝ → ℝ) (k n : ℕ) (a : ℝ) (Jc : ℕ) (j : Fin (Jc + 1)) : ℝ :=
  expMass (fun i : Fin (Jc + 1) => crossScore (fun i => f (coarseGrid k i)) ((n : ℝ) / 32) i) a j

/-- The fine crossing law of `f` after coarse index `j₁` (target `2 η n`, exponent `a`). -/
def fineMassF (f : ℝ → ℝ) (k n : ℕ) (η δ0 a : ℝ) (Jf j₁ : ℕ) (j : Fin (Jf + 1)) : ℝ :=
  expMass (fun i : Fin (Jf + 1) =>
    crossScore (fun i => f (fineGrid k δ0 (coarseGrid k j₁) i)) (2 * η * n) i) a j

/-- The conclusion of Lemma 10.11 for the radius `L` and the profile `f`. -/
def RadiusGoodF (f : ℝ → ℝ) (k n : ℕ) (η δ0 : ℝ) (μs : Vec d) (L : ℝ) : Prop :=
  f L ≤ 5 / 2 * η * n ∧ L ≤ l1Norm μs + Real.sqrt k * δ0

/-! ### Elementary facts -/

theorem log_two_div_pos {β : ℝ} (hβ : 0 < β) (hβ2 : β < 2) : 0 < Real.log (1 / (β / 2)) :=
  Real.log_pos (by rw [lt_div_iff₀ (by positivity)]; linarith)

theorem crossTau_pos (J : ℕ) {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (hβ2 : β < 2) :
    0 < (Real.log ((J : ℝ) + 1) + Real.log (1 / (β / 2))) / a := by
  have h1 : 0 ≤ Real.log ((J : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)])
  exact div_pos (by linarith [log_two_div_pos hβ hβ2]) ha

/-! ### A two-stage bound -/

open Classical in
/-- Two-stage union bound: if the first stage is bad with mass `≤ β₁`, the second stage is bad
with mass `≤ β₂` after every good first index, and two good indices give a good pair, then the bad
pairs have mass `≤ β₁ + β₂`. -/
theorem two_stage_bad_le {J₁ J₂ : ℕ} {β₁ β₂ : ℝ} (c : Fin (J₁ + 1) → ℝ)
    (p : Fin (J₁ + 1) → Fin (J₂ + 1) → ℝ) (G : Fin (J₁ + 1) → Fin (J₂ + 1) → Prop)
    (B₁ : Fin (J₁ + 1) → Prop) (B₂ : Fin (J₁ + 1) → Fin (J₂ + 1) → Prop) (hβ₂ : 0 ≤ β₂)
    (hc0 : ∀ j, 0 ≤ c j) (hc1 : ∑ j, c j = 1) (hp0 : ∀ j₁ j₂, 0 ≤ p j₁ j₂)
    (hp1 : ∀ j₁, ∑ j₂, p j₁ j₂ = 1)
    (h1 : ∑ j ∈ Finset.univ.filter B₁, c j ≤ β₁)
    (h2 : ∀ j₁, ¬ B₁ j₁ → ∑ j ∈ Finset.univ.filter (B₂ j₁), p j₁ j ≤ β₂)
    (hG : ∀ j₁ j₂, ¬ B₁ j₁ → ¬ B₂ j₁ j₂ → G j₁ j₂) :
    ∑ q ∈ Finset.univ.filter (fun q : Fin (J₁ + 1) × Fin (J₂ + 1) => ¬ G q.1 q.2),
      c q.1 * p q.1 q.2 ≤ β₁ + β₂ := by
  have hsplit : ∀ j₁, ∑ j₂, (if ¬ G j₁ j₂ then c j₁ * p j₁ j₂ else 0) ≤
      (if B₁ j₁ then c j₁ else 0) + c j₁ * β₂ := by
    intro j₁
    by_cases hb : B₁ j₁
    · simp only [hb, ↓reduceIte]
      calc ∑ j₂, (if ¬ G j₁ j₂ then c j₁ * p j₁ j₂ else 0) ≤ ∑ j₂, c j₁ * p j₁ j₂ :=
            Finset.sum_le_sum fun j₂ _ => by
              by_cases hg : G j₁ j₂
              · simp only [hg, not_true_eq_false, ↓reduceIte]
                exact mul_nonneg (hc0 j₁) (hp0 j₁ j₂)
              · simp only [hg, not_false_eq_true, ↓reduceIte, le_refl]
        _ = c j₁ := by rw [← Finset.mul_sum, hp1, mul_one]
        _ ≤ c j₁ + c j₁ * β₂ := le_add_of_nonneg_right (mul_nonneg (hc0 j₁) hβ₂)
    · simp only [hb, ↓reduceIte, zero_add]
      calc ∑ j₂, (if ¬ G j₁ j₂ then c j₁ * p j₁ j₂ else 0)
          ≤ ∑ j₂ ∈ Finset.univ.filter (B₂ j₁), c j₁ * p j₁ j₂ := by
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun j₂ _ => ?_
            by_cases hg : G j₁ j₂
            · simp only [hg, not_true_eq_false, ↓reduceIte]
              split_ifs
              · exact mul_nonneg (hc0 j₁) (hp0 j₁ j₂)
              · exact le_rfl
            · have hb2 : B₂ j₁ j₂ := by
                by_contra h
                exact hg (hG j₁ j₂ hb h)
              simp only [hg, not_false_eq_true, ↓reduceIte, hb2, le_refl]
        _ = c j₁ * ∑ j₂ ∈ Finset.univ.filter (B₂ j₁), p j₁ j₂ := by rw [Finset.mul_sum]
        _ ≤ c j₁ * β₂ := mul_le_mul_of_nonneg_left (h2 j₁ hb) (hc0 j₁)
  calc ∑ q ∈ Finset.univ.filter (fun q : Fin (J₁ + 1) × Fin (J₂ + 1) => ¬ G q.1 q.2),
        c q.1 * p q.1 q.2
      = ∑ j₁, ∑ j₂, (if ¬ G j₁ j₂ then c j₁ * p j₁ j₂ else 0) := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
    _ ≤ ∑ j₁, ((if B₁ j₁ then c j₁ else 0) + c j₁ * β₂) :=
        Finset.sum_le_sum fun j₁ _ => hsplit j₁
    _ = ∑ j ∈ Finset.univ.filter B₁, c j + β₂ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hc1, one_mul, Finset.sum_filter]
    _ ≤ β₁ + β₂ := by linarith

/-! ### The coarse stage -/

/-- The coarse tail: the indices with score above `τ_c` have mass at most `β/2`. Uses (W). -/
theorem coarse_tail_abs {k n Jc : ℕ} {f : ℝ → ℝ} {η a β : ℝ} {μs : Vec d} (hη64 : η ≤ 1 / 64)
    (ha : 0 < a) (hβ : 0 < β) (hJc : l1Norm μs ≤ coarseGrid k Jc)
    (hW : ∀ L, l1Norm μs ≤ L → f L ≤ η * n) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (Jc + 1) =>
        (Real.log ((Jc : ℝ) + 1) + Real.log (1 / (β / 2))) / a <
          crossScore (fun i => f (coarseGrid k i)) ((n : ℝ) / 32) j),
      coarseMassF f k n a Jc j ≤ β / 2 := by
  have hfJ : f (coarseGrid k Jc) ≤ (n : ℝ) / 32 := by
    have h1 := hW _ hJc
    have h2 : η * n ≤ 1 / 64 * n := mul_le_mul_of_nonneg_right hη64 (Nat.cast_nonneg n)
    have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  obtain ⟨j0, hj0⟩ := crossScore_exists_zero (J := Jc) (f := fun i => f (coarseGrid k i)) hfJ
  exact expMass_tail (s := fun i : Fin (Jc + 1) =>
    crossScore (fun i => f (coarseGrid k i)) ((n : ℝ) / 32) i) ha hj0 (by positivity)

/-- A good coarse index brackets `L⋆`. Uses (W) and (S). -/
theorem coarse_good_abs {k n : ℕ} {f : ℝ → ℝ} {η τc C0 : ℝ} {μs : Vec d} (hη64 : η ≤ 1 / 64)
    (hn : (0 : ℝ) < n) (hW : ∀ L, l1Norm μs ≤ L → f L ≤ η * n)
    (hS : ∀ L, 0 ≤ L → f L ≤ n / 32 + n / 128 → l1Norm μs ≤ L + C0 * Real.sqrt k)
    (hτc : τc ≤ n / 128) {j1 : ℕ}
    (hΓ : crossScore (fun i => f (coarseGrid k i)) ((n : ℝ) / 32) j1 ≤ τc) :
    max 0 (coarseGrid k j1 - Real.sqrt k) ≤ l1Norm μs ∧
      l1Norm μs ≤ coarseGrid k j1 + C0 * Real.sqrt k := by
  obtain ⟨hup, hlow⟩ := crossScore_le_imp hΓ
  have hup' : f (coarseGrid k j1) ≤ n / 32 + τc := hup
  have hLs0 := l1Norm_nonneg μs
  have hsk := Real.sqrt_nonneg (k : ℝ)
  refine ⟨max_le hLs0 ?_, hS _ (coarseGrid_nonneg k j1) (by linarith)⟩
  by_cases hj : 1 ≤ j1
  · have h1 : n / 32 - τc ≤ f (coarseGrid k (j1 - 1)) := hlow hj
    by_contra hcon
    push Not at hcon
    have hgrid : coarseGrid k (j1 - 1) = coarseGrid k j1 - Real.sqrt k := by
      unfold coarseGrid
      rw [Nat.cast_sub hj]
      ring
    have h2 := hW (coarseGrid k (j1 - 1)) (by rw [hgrid]; exact hcon.le)
    have h3 : η * n ≤ 1 / 64 * n := mul_le_mul_of_nonneg_right hη64 hn.le
    linarith
  · have h0 : j1 = 0 := by omega
    subst h0
    simp only [coarseGrid, Nat.cast_zero, zero_mul, zero_sub]
    linarith

/-! ### The fine stage -/

/-- The top of the fine grid is above `L⋆`. -/
theorem fine_top_abs {k : ℕ} {δ0 C0 Lc Ls : ℝ} {Jf : ℕ} (hδ0 : 0 < δ0)
    (hJf : (1 + C0) / δ0 + 1 ≤ Jf) (hLp : Ls ≤ Lc + C0 * Real.sqrt k) :
    Ls ≤ fineGrid k δ0 Lc Jf := by
  unfold fineGrid
  have hsk := Real.sqrt_nonneg (k : ℝ)
  have h1 : ((1 + C0) / δ0 + 1) * Real.sqrt k * δ0 ≤ (Jf : ℝ) * Real.sqrt k * δ0 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJf hsk) hδ0.le
  have h2 : ((1 + C0) / δ0 + 1) * Real.sqrt k * δ0 =
      (1 + C0) * Real.sqrt k + Real.sqrt k * δ0 := by
    calc ((1 + C0) / δ0 + 1) * Real.sqrt k * δ0
        = ((1 + C0) / δ0 * δ0) * Real.sqrt k + Real.sqrt k * δ0 := by ring
      _ = (1 + C0) * Real.sqrt k + Real.sqrt k * δ0 := by rw [div_mul_cancel₀ _ hδ0.ne']
  have h3 := le_max_right 0 (Lc - Real.sqrt k)
  have h4 : 0 ≤ Real.sqrt k * δ0 := mul_nonneg hsk hδ0.le
  linarith

/-- The fine tail: the indices with score above `τ_f` have mass at most `β/2`. Uses (W). -/
theorem fine_tail_abs {k n Jf : ℕ} {f : ℝ → ℝ} {η a β δ0 Lc : ℝ} {μs : Vec d} (hη : 0 < η)
    (ha : 0 < a) (hβ : 0 < β) (htop : l1Norm μs ≤ fineGrid k δ0 Lc Jf)
    (hW : ∀ L, l1Norm μs ≤ L → f L ≤ η * n) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (Jf + 1) =>
        (Real.log ((Jf : ℝ) + 1) + Real.log (1 / (β / 2))) / a <
          crossScore (fun i => f (fineGrid k δ0 Lc i)) (2 * η * n) j),
      expMass (fun i : Fin (Jf + 1) =>
        crossScore (fun i => f (fineGrid k δ0 Lc i)) (2 * η * n) i) a j ≤ β / 2 := by
  have hfJ : f (fineGrid k δ0 Lc Jf) ≤ 2 * η * n := by
    have h1 := hW _ htop
    have h2 : 0 ≤ η * n := mul_nonneg hη.le (Nat.cast_nonneg n)
    linarith
  obtain ⟨j0, hj0⟩ := crossScore_exists_zero (J := Jf) (f := fun i => f (fineGrid k δ0 Lc i)) hfJ
  exact expMass_tail (s := fun i : Fin (Jf + 1) =>
    crossScore (fun i => f (fineGrid k δ0 Lc i)) (2 * η * n) i) ha hj0 (by positivity)

/-- A good fine index gives a good radius. Uses (W). -/
theorem fine_good_abs {k n : ℕ} {f : ℝ → ℝ} {η τf δ0 Lc : ℝ} {μs : Vec d} (hη : 0 < η)
    (hn : (0 : ℝ) < n) (hδ0 : 0 ≤ δ0) (hW : ∀ L, l1Norm μs ≤ L → f L ≤ η * n)
    (hτf : τf ≤ η * n / 2) (hLm : max 0 (Lc - Real.sqrt k) ≤ l1Norm μs) {j2 : ℕ}
    (hΓ : crossScore (fun i => f (fineGrid k δ0 Lc i)) (2 * η * n) j2 ≤ τf) :
    RadiusGoodF f k n η δ0 μs (fineGrid k δ0 Lc j2) := by
  obtain ⟨hup, hlow⟩ := crossScore_le_imp hΓ
  have hup' : f (fineGrid k δ0 Lc j2) ≤ 2 * η * n + τf := hup
  have hηn : 0 < η * n := mul_pos hη hn
  have hskδ : 0 ≤ Real.sqrt k * δ0 := mul_nonneg (Real.sqrt_nonneg _) hδ0
  refine ⟨by linarith, ?_⟩
  by_cases hj : 1 ≤ j2
  · have h1 : 2 * η * n - τf ≤ f (fineGrid k δ0 Lc (j2 - 1)) := hlow hj
    have hlt : fineGrid k δ0 Lc (j2 - 1) < l1Norm μs := by
      by_contra hcon
      push Not at hcon
      have := hW _ hcon
      linarith
    have hstep : fineGrid k δ0 Lc j2 = fineGrid k δ0 Lc (j2 - 1) + Real.sqrt k * δ0 := by
      unfold fineGrid
      rw [Nat.cast_sub hj]
      ring
    rw [hstep]
    linarith
  · have h0 : j2 = 0 := by omega
    subst h0
    simp only [fineGrid, Nat.cast_zero, zero_mul, add_zero]
    linarith

/-! ### Radius selection for an abstract profile -/

open Classical in
/-- **Radius selection for an abstract profile** (utility part of Lemma 10.11). The profile `f`
satisfies (W) `hW` and (S) `hS`; each stage uses the exponent `a`. The slack conditions are
`τ_c ≤ n/128` and `τ_f ≤ η n/2` with `τ = (log(J+1) + log(2/β))/a`. The bad pairs have total mass
at most `β`. -/
theorem radius_select_abs {k n Jc Jf : ℕ} {f : ℝ → ℝ} {η a β δ0 C0 : ℝ} {μs : Vec d}
    (hη : 0 < η) (hη64 : η ≤ 1 / 64) (ha : 0 < a) (hβ : 0 < β) (hβ2 : β < 2) (hδ0 : 0 < δ0)
    (hJf : (1 + C0) / δ0 + 1 ≤ Jf) (hJc : l1Norm μs ≤ coarseGrid k Jc)
    (hW : ∀ L, l1Norm μs ≤ L → f L ≤ η * n)
    (hS : ∀ L, 0 ≤ L → f L ≤ n / 32 + n / 128 → l1Norm μs ≤ L + C0 * Real.sqrt k)
    (hτc : (Real.log ((Jc : ℝ) + 1) + Real.log (1 / (β / 2))) / a ≤ n / 128)
    (hτf : (Real.log ((Jf : ℝ) + 1) + Real.log (1 / (β / 2))) / a ≤ η * n / 2) :
    ∑ q ∈ Finset.univ.filter (fun q : Fin (Jc + 1) × Fin (Jf + 1) =>
        ¬ RadiusGoodF f k n η δ0 μs (fineGrid k δ0 (coarseGrid k q.1) q.2)),
      coarseMassF f k n a Jc q.1 * fineMassF f k n η δ0 a Jf q.1 q.2 ≤ β := by
  have hn : (0 : ℝ) < n := by
    have := crossTau_pos Jc ha hβ hβ2
    linarith
  have h := two_stage_bad_le (β₁ := β / 2) (β₂ := β / 2) (coarseMassF f k n a Jc)
    (fun j₁ j₂ => fineMassF f k n η δ0 a Jf j₁ j₂)
    (fun j₁ j₂ => RadiusGoodF f k n η δ0 μs (fineGrid k δ0 (coarseGrid k j₁) j₂))
    (fun j => (Real.log ((Jc : ℝ) + 1) + Real.log (1 / (β / 2))) / a <
      crossScore (fun i => f (coarseGrid k i)) ((n : ℝ) / 32) j)
    (fun j₁ j => (Real.log ((Jf : ℝ) + 1) + Real.log (1 / (β / 2))) / a <
      crossScore (fun i => f (fineGrid k δ0 (coarseGrid k j₁) i)) (2 * η * n) j)
    (by positivity) (fun _ => expMass_nonneg _ _ _) (sum_expMass _ _)
    (fun _ _ => expMass_nonneg _ _ _) (fun _ => sum_expMass _ _)
    (coarse_tail_abs hη64 ha hβ hJc hW)
    (fun j₁ hj₁ => fine_tail_abs hη ha hβ
      (fine_top_abs hδ0 hJf (coarse_good_abs hη64 hn hW hS hτc (not_lt.1 hj₁)).2) hW)
    (fun j₁ j₂ hj₁ hj₂ => fine_good_abs hη hn hδ0.le hW hτf
      (coarse_good_abs hη64 hn hW hS hτc (not_lt.1 hj₁)).1 (not_lt.1 hj₂))
  linarith

open Classical in
/-- `radius_select_abs` with the ideal law's grid sizes `J_c = ⌈R⌉`, `J_f = ⌈(1 + C₀)/δ₀⌉ + 1`, with
`δ₀ = delta0 C_rob η`, `C₀ = constC0 C_rob`, and `μ⋆` `k`-sparse with `‖μ⋆‖₂ ≤ R`. -/
theorem radius_select_abs_M1 {k n : ℕ} {f : ℝ → ℝ} {R η a β Crob : ℝ} {μs : Vec d}
    (hη : 0 < η) (hη64 : η ≤ 1 / 64) (ha : 0 < a) (hβ : 0 < β) (hβ2 : β < 2) (hC : 0 < Crob)
    (hμ : IsSparse k μs) (hμR : ‖μs‖ ≤ R)
    (hW : ∀ L, l1Norm μs ≤ L → f L ≤ η * n)
    (hS : ∀ L, 0 ≤ L → f L ≤ n / 32 + n / 128 →
      l1Norm μs ≤ L + constC0 Crob * Real.sqrt k)
    (hτc : (Real.log ((coarseJ R : ℝ) + 1) + Real.log (1 / (β / 2))) / a ≤ n / 128)
    (hτf : (Real.log ((fineJ Crob η : ℝ) + 1) + Real.log (1 / (β / 2))) / a ≤ η * n / 2) :
    ∑ q ∈ Finset.univ.filter (fun q : Fin (coarseJ R + 1) × Fin (fineJ Crob η + 1) =>
        ¬ RadiusGoodF f k n η (delta0 Crob η) μs (radiusOf k Crob η q.1 q.2)),
      coarseMassF f k n a (coarseJ R) q.1 *
        fineMassF f k n η (delta0 Crob η) a (fineJ Crob η) q.1 q.2 ≤ β := by
  have hδ0 : 0 < delta0 Crob η := mul_pos hC (psi_pos (by linarith) (by linarith))
  have hJf : (1 + constC0 Crob) / delta0 Crob η + 1 ≤ (fineJ Crob η : ℝ) := by
    unfold fineJ
    push_cast
    linarith [Nat.le_ceil ((1 + constC0 Crob) / delta0 Crob η)]
  have hsk := Real.sqrt_nonneg (k : ℝ)
  have hJc : l1Norm μs ≤ coarseGrid k (coarseJ R) :=
    calc l1Norm μs ≤ Real.sqrt k * ‖μs‖ := l1Norm_le_sqrt_mul_norm hμ
      _ ≤ Real.sqrt k * R := mul_le_mul_of_nonneg_left hμR hsk
      _ ≤ coarseGrid k (coarseJ R) := by
        unfold coarseGrid coarseJ
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (Nat.le_ceil R) hsk
  exact radius_select_abs hη hη64 ha hβ hβ2 hδ0 hJf hJc hW hS hτc hτf

/-! ### Laws within a factor of the exact ones -/

open Classical in
/-- If the implemented coarse and fine laws are pointwise at most `e^{κ₁}` and `e^{κ₂}` times the
exact crossing laws (as in `SparseMean.Bit.radiusImpl_le_exact`), the bad pairs have mass at most
`e^{κ₁ + κ₂} β`. -/
theorem radius_select_abs_perturbed {k n Jc Jf : ℕ} {f : ℝ → ℝ} {η a β δ0 C0 κ₁ κ₂ : ℝ}
    {μs : Vec d} (hη : 0 < η) (hη64 : η ≤ 1 / 64) (ha : 0 < a) (hβ : 0 < β) (hβ2 : β < 2)
    (hδ0 : 0 < δ0) (hJf : (1 + C0) / δ0 + 1 ≤ Jf) (hJc : l1Norm μs ≤ coarseGrid k Jc)
    (hW : ∀ L, l1Norm μs ≤ L → f L ≤ η * n)
    (hS : ∀ L, 0 ≤ L → f L ≤ n / 32 + n / 128 → l1Norm μs ≤ L + C0 * Real.sqrt k)
    (hτc : (Real.log ((Jc : ℝ) + 1) + Real.log (1 / (β / 2))) / a ≤ n / 128)
    (hτf : (Real.log ((Jf : ℝ) + 1) + Real.log (1 / (β / 2))) / a ≤ η * n / 2)
    (pc : Fin (Jc + 1) → ℝ) (pf : Fin (Jc + 1) → Fin (Jf + 1) → ℝ)
    (hpc : ∀ j, pc j ≤ Real.exp κ₁ * coarseMassF f k n a Jc j)
    (hpf0 : ∀ j₁ j, 0 ≤ pf j₁ j)
    (hpf : ∀ j₁ j, pf j₁ j ≤ Real.exp κ₂ * fineMassF f k n η δ0 a Jf j₁ j) :
    ∑ q ∈ Finset.univ.filter (fun q : Fin (Jc + 1) × Fin (Jf + 1) =>
        ¬ RadiusGoodF f k n η δ0 μs (fineGrid k δ0 (coarseGrid k q.1) q.2)),
      pc q.1 * pf q.1 q.2 ≤ Real.exp (κ₁ + κ₂) * β := by
  have hex := radius_select_abs hη hη64 ha hβ hβ2 hδ0 hJf hJc hW hS hτc hτf
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hex (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  have hc0 : 0 ≤ Real.exp κ₁ * coarseMassF f k n a Jc q.1 :=
    mul_nonneg (Real.exp_pos _).le (expMass_nonneg _ _ _)
  calc pc q.1 * pf q.1 q.2
      ≤ (Real.exp κ₁ * coarseMassF f k n a Jc q.1) *
          (Real.exp κ₂ * fineMassF f k n η δ0 a Jf q.1 q.2) :=
        mul_le_mul (hpc q.1) (hpf q.1 q.2) (hpf0 q.1 q.2) hc0
    _ = Real.exp (κ₁ + κ₂) *
          (coarseMassF f k n a Jc q.1 * fineMassF f k n η δ0 a Jf q.1 q.2) := by
        rw [Real.exp_add]
        ring

open Classical in
/-- `radius_select_abs_perturbed` with one factor `e^{κ}` per stage: bad mass `≤ e^{2κ} β`. -/
theorem radius_select_abs_perturbed' {k n Jc Jf : ℕ} {f : ℝ → ℝ} {η a β δ0 C0 κ : ℝ}
    {μs : Vec d} (hη : 0 < η) (hη64 : η ≤ 1 / 64) (ha : 0 < a) (hβ : 0 < β) (hβ2 : β < 2)
    (hδ0 : 0 < δ0) (hJf : (1 + C0) / δ0 + 1 ≤ Jf) (hJc : l1Norm μs ≤ coarseGrid k Jc)
    (hW : ∀ L, l1Norm μs ≤ L → f L ≤ η * n)
    (hS : ∀ L, 0 ≤ L → f L ≤ n / 32 + n / 128 → l1Norm μs ≤ L + C0 * Real.sqrt k)
    (hτc : (Real.log ((Jc : ℝ) + 1) + Real.log (1 / (β / 2))) / a ≤ n / 128)
    (hτf : (Real.log ((Jf : ℝ) + 1) + Real.log (1 / (β / 2))) / a ≤ η * n / 2)
    (pc : Fin (Jc + 1) → ℝ) (pf : Fin (Jc + 1) → Fin (Jf + 1) → ℝ)
    (hpc : ∀ j, pc j ≤ Real.exp κ * coarseMassF f k n a Jc j)
    (hpf0 : ∀ j₁ j, 0 ≤ pf j₁ j)
    (hpf : ∀ j₁ j, pf j₁ j ≤ Real.exp κ * fineMassF f k n η δ0 a Jf j₁ j) :
    ∑ q ∈ Finset.univ.filter (fun q : Fin (Jc + 1) × Fin (Jf + 1) =>
        ¬ RadiusGoodF f k n η δ0 μs (fineGrid k δ0 (coarseGrid k q.1) q.2)),
      pc q.1 * pf q.1 q.2 ≤ Real.exp (2 * κ) * β := by
  have h := radius_select_abs_perturbed hη hη64 ha hβ hβ2 hδ0 hJf hJc hW hS hτc hτf pc pf hpc
    hpf0 hpf
  rwa [show κ + κ = 2 * κ by ring] at h

end SparseMean

namespace SparseMean.Bit

/-- For every exponent `a`, the exact law of `RadiusLaw.lean` on the crossing score is the
crossing law `expMass (crossScore …) a` (the shape of `coarseMassF` and `fineMassF`). -/
theorem exactProb_eq_expMass_gen {D : Type*} {J : ℕ} (f : D → ℕ → ℝ) (b : ℚ) (a : ℝ) (x : D)
    (j : Fin (J + 1)) :
    exactProb a (radiusScore f b) x j =
      expMass (fun i : Fin (J + 1) => crossScore (fun i => f x i) b i) a j := by
  simp only [exactProb, expMass, radiusScore, neg_mul]

end SparseMean.Bit
