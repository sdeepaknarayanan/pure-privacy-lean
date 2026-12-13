import SparseMean.Assembly.RadiusDeficit
import SparseMean.Assembly.RadiusCoins
import SparseMean.Bit.RadiusLaw

/-!
# Rational radii, rational level weights and the level-probability floor

The radius machine needs rational inputs. This file supplies them.

1. **Rational grids.** `radius_select_abs` (`RadiusDeficit.lean`) uses the ideal law's grids with step `√k`.
   Here the grids have a general step `h ≥ 0` and a general fine ratio `δ > 0`
   (`coarseGridH h j = j h`, `fineGridH h δ Lc j = max 0 (Lc - h) + j h δ`), and
   `radius_select_step` is `radius_select_abs` with `√k` replaced by `h` and `δ₀` by `δ`.
   `radius_select_rat` takes rational `h ∈ [√k, 2√k]` and `δ ∈ [δ₀, 2δ₀]`, keeps the ideal law's hypotheses
   (S) and the number of fine steps, and concludes `L̂ ≤ ‖μ⋆‖₁ + 4 √k δ₀`
   (`RadiusGoodF … (4 δ₀)`). The grid points are the rationals `coarseGridQ`, `fineGridQ`.
   `stepQ k = ⌊√k⌋ + 1` is a rational step in `[√k, 2√k]` for `k ≥ 1`.
2. **Rational level weights.** `expNegQ x T = 1 / S^m`, with `m = ⌈x⌉₊ + 1` and `S` the
   partial Taylor sum of `e^{x/m}` with `T` terms, approximates `e^{-x}` from above;
   `oneSubExpNegQ u T = 1 - expNegQ u T` approximates `1 - e^{-u}` with a relative error
   (the geometric factorization `E^m - 1 = (E - 1) ∑ E^i`). `levelWeightApprox a τ L l` uses
   `T = levelTerms a τ L = ⌈log₂ ⌈K/τ⌉⌉ + 2` terms, `K = ⌈aL/8⌉₊ + ⌈a/8⌉₊ + 3`, and is within
   `e^{±τ}` of `levelWeight a L l` (`levelWeightApprox_bounds`).
3. **Level-probability floor.** With weights within `e^{±τ}` of `levelWeight` and nonempty
   intervals of size at most `N`, every nonempty level has probability at least
   `p₀ = e^{-2τ} (1 - e^{-a/8}) e^{-aL/8} / N` (`levelProb_floor`). `p₀Q a τ L N` is a positive
   rational lower bound on `p₀` (`p₀Q_le`, `p₀Q_pos`), and `levelBitsQ L p ζ` is a computable
   version of `levelBits` (`levelBitsQ_eq`).
-/

open scoped BigOperators
open Finset

namespace SparseMean

variable {d : ℕ}

/-! ### Grids with a general step -/

section Grids

/-- The coarse grid with step `h`: `j h`. -/
noncomputable def coarseGridH (h : ℝ) (j : ℕ) : ℝ := j * h

/-- The fine grid with step `h δ` after the coarse point `Lc`: `max 0 (Lc - h) + j h δ`. -/
noncomputable def fineGridH (h δ Lc : ℝ) (j : ℕ) : ℝ := max 0 (Lc - h) + j * h * δ

/-- The rational coarse grid point `j h`. -/
def coarseGridQ (h : ℚ) (j : ℕ) : ℚ := j * h

/-- The rational fine grid point `max 0 (Lc - h) + j h δ`. -/
def fineGridQ (h δ Lc : ℚ) (j : ℕ) : ℚ := max 0 (Lc - h) + j * h * δ

theorem coarseGridQ_cast (h : ℚ) (j : ℕ) : ((coarseGridQ h j : ℚ) : ℝ) = coarseGridH h j := by
  simp [coarseGridQ, coarseGridH]

theorem fineGridQ_cast (h δ : ℚ) (j₁ j : ℕ) :
    ((fineGridQ h δ (coarseGridQ h j₁) j : ℚ) : ℝ) = fineGridH h δ (coarseGridH h j₁) j := by
  simp [fineGridQ, fineGridH, coarseGridQ, coarseGridH, Rat.cast_max]

/-- The coarse crossing law on the grid with step `h`. -/
noncomputable def coarseMassH (f : ℝ → ℝ) (n : ℕ) (a h : ℝ) (Jc : ℕ) (j : Fin (Jc + 1)) : ℝ :=
  expMass (fun i : Fin (Jc + 1) => crossScore (fun i => f (coarseGridH h i)) ((n : ℝ) / 32) i) a j

/-- The fine crossing law on the grid with step `h δ` after coarse index `j₁`. -/
noncomputable def fineMassH (f : ℝ → ℝ) (n : ℕ) (η h δ a : ℝ) (Jf j₁ : ℕ) (j : Fin (Jf + 1)) :
    ℝ :=
  expMass (fun i : Fin (Jf + 1) =>
    crossScore (fun i => f (fineGridH h δ (coarseGridH h j₁) i)) (2 * η * n) i) a j

/-- The good event with fine step `h δ`. -/
def RadiusGoodH (f : ℝ → ℝ) (n : ℕ) (η h δ : ℝ) (μs : Vec d) (L : ℝ) : Prop :=
  f L ≤ 5 / 2 * η * n ∧ L ≤ l1Norm μs + h * δ

theorem coarseGridH_nonneg {h : ℝ} (hh : 0 ≤ h) (j : ℕ) : 0 ≤ coarseGridH h j := by
  unfold coarseGridH
  positivity

/-- The coarse tail on the grid with step `h`. Uses (W). -/
theorem coarse_tail_step {n Jc : ℕ} {f : ℝ → ℝ} {η a β h : ℝ} {μs : Vec d}
    (hη64 : η ≤ 1 / 64) (ha : 0 < a) (hβ : 0 < β) (hJc : l1Norm μs ≤ coarseGridH h Jc)
    (hW : ∀ L, l1Norm μs ≤ L → f L ≤ η * n) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (Jc + 1) =>
        (Real.log ((Jc : ℝ) + 1) + Real.log (1 / (β / 2))) / a <
          crossScore (fun i => f (coarseGridH h i)) ((n : ℝ) / 32) j),
      coarseMassH f n a h Jc j ≤ β / 2 := by
  have hfJ : f (coarseGridH h Jc) ≤ (n : ℝ) / 32 := by
    have h1 := hW _ hJc
    have h2 : η * n ≤ 1 / 64 * n := mul_le_mul_of_nonneg_right hη64 (Nat.cast_nonneg n)
    have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  obtain ⟨j0, hj0⟩ := crossScore_exists_zero (J := Jc) (f := fun i => f (coarseGridH h i)) hfJ
  exact expMass_tail (s := fun i : Fin (Jc + 1) =>
    crossScore (fun i => f (coarseGridH h i)) ((n : ℝ) / 32) i) ha hj0 (by positivity)

/-- A good coarse index brackets `L⋆` on the grid with step `h`. Uses (W) and (S). -/
theorem coarse_good_step {n : ℕ} {f : ℝ → ℝ} {η τc C0 h : ℝ} {μs : Vec d} (hh : 0 ≤ h)
    (hη64 : η ≤ 1 / 64) (hn : (0 : ℝ) < n) (hW : ∀ L, l1Norm μs ≤ L → f L ≤ η * n)
    (hS : ∀ L, 0 ≤ L → f L ≤ n / 32 + n / 128 → l1Norm μs ≤ L + C0 * h)
    (hτc : τc ≤ n / 128) {j1 : ℕ}
    (hΓ : crossScore (fun i => f (coarseGridH h i)) ((n : ℝ) / 32) j1 ≤ τc) :
    max 0 (coarseGridH h j1 - h) ≤ l1Norm μs ∧ l1Norm μs ≤ coarseGridH h j1 + C0 * h := by
  obtain ⟨hup, hlow⟩ := crossScore_le_imp hΓ
  have hup' : f (coarseGridH h j1) ≤ n / 32 + τc := hup
  have hLs0 := l1Norm_nonneg μs
  refine ⟨max_le hLs0 ?_, hS _ (coarseGridH_nonneg hh j1) (by linarith)⟩
  by_cases hj : 1 ≤ j1
  · have h1 : n / 32 - τc ≤ f (coarseGridH h (j1 - 1)) := hlow hj
    by_contra hcon
    push Not at hcon
    have hgrid : coarseGridH h (j1 - 1) = coarseGridH h j1 - h := by
      unfold coarseGridH
      rw [Nat.cast_sub hj]
      ring
    have h2 := hW (coarseGridH h (j1 - 1)) (by rw [hgrid]; exact hcon.le)
    have h3 : η * n ≤ 1 / 64 * n := mul_le_mul_of_nonneg_right hη64 hn.le
    linarith
  · have h0 : j1 = 0 := by omega
    subst h0
    simp only [coarseGridH, Nat.cast_zero, zero_mul, zero_sub]
    linarith

/-- The top of the fine grid with step `h δ` is above `L⋆`. -/
theorem fine_top_step {δ C0 Lc Ls h : ℝ} {Jf : ℕ} (hh : 0 ≤ h) (hδ : 0 < δ)
    (hJf : (1 + C0) / δ + 1 ≤ Jf) (hLp : Ls ≤ Lc + C0 * h) :
    Ls ≤ fineGridH h δ Lc Jf := by
  unfold fineGridH
  have h1 : ((1 + C0) / δ + 1) * h * δ ≤ (Jf : ℝ) * h * δ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJf hh) hδ.le
  have h2 : ((1 + C0) / δ + 1) * h * δ = (1 + C0) * h + h * δ := by
    calc ((1 + C0) / δ + 1) * h * δ = ((1 + C0) / δ * δ) * h + h * δ := by ring
      _ = (1 + C0) * h + h * δ := by rw [div_mul_cancel₀ _ hδ.ne']
  have h3 := le_max_right 0 (Lc - h)
  have h4 : 0 ≤ h * δ := mul_nonneg hh hδ.le
  linarith

/-- The fine tail on the grid with step `h δ`. Uses (W). -/
theorem fine_tail_step {n Jf : ℕ} {f : ℝ → ℝ} {η a β δ Lc h : ℝ} {μs : Vec d} (hη : 0 < η)
    (ha : 0 < a) (hβ : 0 < β) (htop : l1Norm μs ≤ fineGridH h δ Lc Jf)
    (hW : ∀ L, l1Norm μs ≤ L → f L ≤ η * n) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (Jf + 1) =>
        (Real.log ((Jf : ℝ) + 1) + Real.log (1 / (β / 2))) / a <
          crossScore (fun i => f (fineGridH h δ Lc i)) (2 * η * n) j),
      expMass (fun i : Fin (Jf + 1) =>
        crossScore (fun i => f (fineGridH h δ Lc i)) (2 * η * n) i) a j ≤ β / 2 := by
  have hfJ : f (fineGridH h δ Lc Jf) ≤ 2 * η * n := by
    have h1 := hW _ htop
    have h2 : 0 ≤ η * n := mul_nonneg hη.le (Nat.cast_nonneg n)
    linarith
  obtain ⟨j0, hj0⟩ := crossScore_exists_zero (J := Jf) (f := fun i => f (fineGridH h δ Lc i)) hfJ
  exact expMass_tail (s := fun i : Fin (Jf + 1) =>
    crossScore (fun i => f (fineGridH h δ Lc i)) (2 * η * n) i) ha hj0 (by positivity)

/-- A good fine index gives a good radius on the grid with step `h δ`. Uses (W). -/
theorem fine_good_step {n : ℕ} {f : ℝ → ℝ} {η τf δ Lc h : ℝ} {μs : Vec d} (hh : 0 ≤ h)
    (hη : 0 < η) (hn : (0 : ℝ) < n) (hδ : 0 ≤ δ) (hW : ∀ L, l1Norm μs ≤ L → f L ≤ η * n)
    (hτf : τf ≤ η * n / 2) (hLm : max 0 (Lc - h) ≤ l1Norm μs) {j2 : ℕ}
    (hΓ : crossScore (fun i => f (fineGridH h δ Lc i)) (2 * η * n) j2 ≤ τf) :
    RadiusGoodH f n η h δ μs (fineGridH h δ Lc j2) := by
  obtain ⟨hup, hlow⟩ := crossScore_le_imp hΓ
  have hup' : f (fineGridH h δ Lc j2) ≤ 2 * η * n + τf := hup
  have hηn : 0 < η * n := mul_pos hη hn
  have hhδ : 0 ≤ h * δ := mul_nonneg hh hδ
  refine ⟨by linarith, ?_⟩
  by_cases hj : 1 ≤ j2
  · have h1 : 2 * η * n - τf ≤ f (fineGridH h δ Lc (j2 - 1)) := hlow hj
    have hlt : fineGridH h δ Lc (j2 - 1) < l1Norm μs := by
      by_contra hcon
      push Not at hcon
      have := hW _ hcon
      linarith
    have hstep : fineGridH h δ Lc j2 = fineGridH h δ Lc (j2 - 1) + h * δ := by
      unfold fineGridH
      rw [Nat.cast_sub hj]
      ring
    rw [hstep]
    linarith
  · have h0 : j2 = 0 := by omega
    subst h0
    simp only [fineGridH, Nat.cast_zero, zero_mul, add_zero]
    linarith

open Classical in
/-- **Radius selection on grids with a general step** (`radius_select_abs` with `√k` replaced by
a step `h ≥ 0` and `δ₀` by `δ > 0`). The soundness hypothesis is `‖μ⋆‖₁ ≤ L + C₀ h`, the coarse
grid reaches `‖μ⋆‖₁` (`‖μ⋆‖₁ ≤ J_c h`), and `J_f ≥ (1 + C₀)/δ + 1`. The bad pairs, whose radius
fails `f L̂ ≤ (5/2) η n` or `L̂ ≤ ‖μ⋆‖₁ + h δ`, have mass at most `β`. -/
theorem radius_select_step {n Jc Jf : ℕ} {f : ℝ → ℝ} {η a β h δ C0 : ℝ} {μs : Vec d}
    (hh : 0 ≤ h) (hη : 0 < η) (hη64 : η ≤ 1 / 64) (ha : 0 < a) (hβ : 0 < β) (hβ2 : β < 2)
    (hδ : 0 < δ) (hJf : (1 + C0) / δ + 1 ≤ Jf) (hJc : l1Norm μs ≤ coarseGridH h Jc)
    (hW : ∀ L, l1Norm μs ≤ L → f L ≤ η * n)
    (hS : ∀ L, 0 ≤ L → f L ≤ n / 32 + n / 128 → l1Norm μs ≤ L + C0 * h)
    (hτc : (Real.log ((Jc : ℝ) + 1) + Real.log (1 / (β / 2))) / a ≤ n / 128)
    (hτf : (Real.log ((Jf : ℝ) + 1) + Real.log (1 / (β / 2))) / a ≤ η * n / 2) :
    ∑ q ∈ Finset.univ.filter (fun q : Fin (Jc + 1) × Fin (Jf + 1) =>
        ¬ RadiusGoodH f n η h δ μs (fineGridH h δ (coarseGridH h q.1) q.2)),
      coarseMassH f n a h Jc q.1 * fineMassH f n η h δ a Jf q.1 q.2 ≤ β := by
  have hn : (0 : ℝ) < n := by
    have := crossTau_pos Jc ha hβ hβ2
    linarith
  have key := two_stage_bad_le (β₁ := β / 2) (β₂ := β / 2) (coarseMassH f n a h Jc)
    (fun j₁ j₂ => fineMassH f n η h δ a Jf j₁ j₂)
    (fun j₁ j₂ => RadiusGoodH f n η h δ μs (fineGridH h δ (coarseGridH h j₁) j₂))
    (fun j => (Real.log ((Jc : ℝ) + 1) + Real.log (1 / (β / 2))) / a <
      crossScore (fun i => f (coarseGridH h i)) ((n : ℝ) / 32) j)
    (fun j₁ j => (Real.log ((Jf : ℝ) + 1) + Real.log (1 / (β / 2))) / a <
      crossScore (fun i => f (fineGridH h δ (coarseGridH h j₁) i)) (2 * η * n) j)
    (by positivity) (fun _ => expMass_nonneg _ _ _) (sum_expMass _ _)
    (fun _ _ => expMass_nonneg _ _ _) (fun _ => sum_expMass _ _)
    (coarse_tail_step hη64 ha hβ hJc hW)
    (fun j₁ hj₁ => fine_tail_step hη ha hβ
      (fine_top_step hh hδ hJf (coarse_good_step hh hη64 hn hW hS hτc (not_lt.1 hj₁)).2) hW)
    (fun j₁ j₂ hj₁ hj₂ => fine_good_step hh hη hn hδ.le hW hτf
      (coarse_good_step hh hη64 hn hW hS hτc (not_lt.1 hj₁)).1 (not_lt.1 hj₂))
  linarith

open Classical in
/-- **Radius selection on rational grids.** The step `h` and the fine ratio `δ` are rationals with
`√k ≤ h ≤ 2√k` and `δ₀ ≤ δ ≤ 2δ₀`; the hypotheses are the ideal law's: (W), (S) with `C₀ √k`, the coarse
reach `‖μ⋆‖₁ ≤ J_c √k` and `J_f ≥ (1 + C₀)/δ₀ + 1`. The grid points are the rationals
`fineGridQ h δ (coarseGridQ h j₁) j₂`, and the bad pairs, whose radius fails
`f L̂ ≤ (5/2) η n` or `L̂ ≤ ‖μ⋆‖₁ + 4 √k δ₀`, have mass at most `β`. -/
theorem radius_select_rat {k n Jc Jf : ℕ} {f : ℝ → ℝ} {η a β δ0 C0 : ℝ} {h δ : ℚ} {μs : Vec d}
    (hη : 0 < η) (hη64 : η ≤ 1 / 64) (ha : 0 < a) (hβ : 0 < β) (hβ2 : β < 2) (hδ0 : 0 < δ0)
    (hC0 : 0 ≤ C0) (hh1 : Real.sqrt k ≤ h) (hh2 : (h : ℝ) ≤ 2 * Real.sqrt k)
    (hδ1 : δ0 ≤ δ) (hδ2 : (δ : ℝ) ≤ 2 * δ0)
    (hJf : (1 + C0) / δ0 + 1 ≤ Jf) (hJc : l1Norm μs ≤ coarseGrid k Jc)
    (hW : ∀ L, l1Norm μs ≤ L → f L ≤ η * n)
    (hS : ∀ L, 0 ≤ L → f L ≤ n / 32 + n / 128 → l1Norm μs ≤ L + C0 * Real.sqrt k)
    (hτc : (Real.log ((Jc : ℝ) + 1) + Real.log (1 / (β / 2))) / a ≤ n / 128)
    (hτf : (Real.log ((Jf : ℝ) + 1) + Real.log (1 / (β / 2))) / a ≤ η * n / 2) :
    ∑ q ∈ Finset.univ.filter (fun q : Fin (Jc + 1) × Fin (Jf + 1) =>
        ¬ RadiusGoodF f k n η (4 * δ0) μs (fineGridQ h δ (coarseGridQ h q.1) q.2)),
      coarseMassH f n a h Jc q.1 * fineMassH f n η h δ a Jf q.1 q.2 ≤ β := by
  have hsk := Real.sqrt_nonneg (k : ℝ)
  have hh : (0 : ℝ) ≤ h := hsk.trans hh1
  have hδ : (0 : ℝ) < δ := hδ0.trans_le hδ1
  have hJf' : (1 + C0) / (δ : ℝ) + 1 ≤ Jf := by
    have : (1 + C0) / (δ : ℝ) ≤ (1 + C0) / δ0 :=
      div_le_div_of_nonneg_left (by linarith) hδ0 hδ1
    linarith
  have hJc' : l1Norm μs ≤ coarseGridH h Jc := by
    refine hJc.trans ?_
    unfold coarseGrid coarseGridH
    exact mul_le_mul_of_nonneg_left hh1 (Nat.cast_nonneg _)
  have hS' : ∀ L, 0 ≤ L → f L ≤ n / 32 + n / 128 → l1Norm μs ≤ L + C0 * h := fun L hL hf => by
    have := hS L hL hf
    have := mul_le_mul_of_nonneg_left hh1 hC0
    linarith
  have key := radius_select_step hh hη hη64 ha hβ hβ2 hδ hJf' hJc' hW hS' hτc hτf
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ =>
    mul_nonneg (expMass_nonneg _ _ _) (expMass_nonneg _ _ _)) key
  intro q hq
  simp only [mem_filter, mem_univ, true_and] at hq ⊢
  intro hgood
  apply hq
  rw [fineGridQ_cast]
  refine ⟨hgood.1, hgood.2.trans ?_⟩
  have : (h : ℝ) * δ ≤ (2 * Real.sqrt k) * (2 * δ0) :=
    mul_le_mul hh2 hδ2 hδ.le (by positivity)
  linarith

/-- A rational step in `[√k, 2√k]`: `⌊√k⌋ + 1`. -/
def stepQ (k : ℕ) : ℚ := Nat.sqrt k + 1

theorem sqrt_le_stepQ (k : ℕ) : Real.sqrt k ≤ (stepQ k : ℝ) := by
  have h1 : (k : ℝ) < ((Nat.sqrt k : ℝ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' k
  have h2 : Real.sqrt k ≤ (Nat.sqrt k : ℝ) + 1 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, h1.le⟩
  simpa [stepQ] using h2

theorem stepQ_le_two_sqrt {k : ℕ} (hk : 1 ≤ k) : (stepQ k : ℝ) ≤ 2 * Real.sqrt k := by
  have h1 : 1 ≤ Nat.sqrt k := Nat.le_sqrt.mpr (by omega)
  have h2 : ((Nat.sqrt k : ℝ)) ^ 2 ≤ k := by exact_mod_cast Nat.sqrt_le' k
  have h3 : (Nat.sqrt k : ℝ) ≤ Real.sqrt k := Real.le_sqrt_of_sq_le h2
  have h4 : (1 : ℝ) ≤ Nat.sqrt k := by exact_mod_cast h1
  simp only [stepQ, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
  linarith

end Grids

end SparseMean

namespace SparseMean.Bit

/-! ### Rational approximations of the exponential -/

section ExpApprox

/-- The partial Taylor sum `∑_{i < T} yⁱ / i!`. -/
def taylorQ (y : ℚ) (T : ℕ) : ℚ := ∑ i ∈ range T, y ^ i / (i.factorial : ℚ)

/-- The number of reduction factors `m = ⌈x⌉₊ + 1`, so that `x/m < 1`. -/
def redQ (x : ℚ) : ℕ := ⌈x⌉₊ + 1

/-- The Taylor sum `S` of `e^{x/m}` with `T` terms. -/
def sQ (x : ℚ) (T : ℕ) : ℚ := taylorQ (x / redQ x) T

/-- The approximation `1 / S^m` of `e^{-x}` (from above). -/
def expNegQ (x : ℚ) (T : ℕ) : ℚ := 1 / sQ x T ^ redQ x

/-- The approximation `1 - 1 / S^m` of `1 - e^{-u}` (relative error). -/
def oneSubExpNegQ (u : ℚ) (T : ℕ) : ℚ := 1 - expNegQ u T

/-- The Taylor error factor `ρ_T = (T + 1)/(T! T)`. -/
def rhoQ (T : ℕ) : ℚ := (T + 1) / (T.factorial * T)

/-- The rational level weight with `T` Taylor terms. -/
def levelWeightQ (a : ℚ) (L T l : ℕ) : ℚ :=
  if l < L then expNegQ (a * l / 8) T * oneSubExpNegQ (a / 8) T else expNegQ (a * L / 8) T

/-- The total number of reduction factors that the error must cover. -/
def levelK (a : ℚ) (L : ℕ) : ℕ := ⌈a * L / 8⌉₊ + ⌈a / 8⌉₊ + 3

/-- The number of Taylor terms `⌈log₂ ⌈K/τ⌉₊⌉ + 2`. -/
def levelTerms (a τ : ℚ) (L : ℕ) : ℕ := Nat.clog 2 ⌈(levelK a L : ℚ) / τ⌉₊ + 2

/-- **The rational level weights**, within `e^{±τ}` of `levelWeight a L l`. -/
def levelWeightApprox (a τ : ℚ) (L l : ℕ) : ℚ := levelWeightQ a L (levelTerms a τ L) l

/-! #### One Taylor step -/

theorem one_add_le_taylor {y : ℝ} (hy0 : 0 ≤ y) {T : ℕ} (hT : 2 ≤ T) :
    1 + y ≤ ∑ i ∈ range T, y ^ i / (i.factorial : ℝ) := by
  obtain ⟨n, rfl⟩ : ∃ n, T = n + 2 := ⟨T - 2, by omega⟩
  rw [sum_range_succ', sum_range_succ']
  have : 0 ≤ ∑ i ∈ range n, y ^ (i + 1 + 1) / ((i + 1 + 1).factorial : ℝ) :=
    sum_nonneg fun i _ => by positivity
  simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one, pow_zero,
    Nat.factorial_zero]
  linarith

/-- One Taylor step on `[0, 1]`: `1 + y ≤ S ≤ e^y` and `e^y - 1 ≤ (S - 1)(1 + ρ_T)`. -/
theorem taylor_step {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) {T : ℕ} (hT : 2 ≤ T) :
    1 + y ≤ ∑ i ∈ range T, y ^ i / (i.factorial : ℝ) ∧
      ∑ i ∈ range T, y ^ i / (i.factorial : ℝ) ≤ Real.exp y ∧
      Real.exp y - 1 ≤
        (∑ i ∈ range T, y ^ i / (i.factorial : ℝ) - 1) * (1 + (rhoQ T : ℝ)) := by
  set S := ∑ i ∈ range T, y ^ i / (i.factorial : ℝ) with hS
  have h1 := one_add_le_taylor hy0 hT
  have h2 : S ≤ Real.exp y := Real.sum_le_exp_of_nonneg hy0 T
  have h3 := Real.exp_bound' hy0 hy1 (n := T) (by omega)
  have hρ : (rhoQ T : ℝ) = ((T : ℝ) + 1) / ((T.factorial : ℝ) * T) := by
    simp [rhoQ]
  have hρ0 : 0 ≤ (rhoQ T : ℝ) := by rw [hρ]; positivity
  have hyT : y ^ T ≤ y := pow_le_of_le_one hy0 hy1 (by omega)
  have h4 : y ^ T * ((T : ℝ) + 1) / ((T.factorial : ℝ) * T) ≤ y * (rhoQ T : ℝ) := by
    rw [mul_div_assoc, ← hρ]
    exact mul_le_mul_of_nonneg_right hyT hρ0
  have h5 : y * (rhoQ T : ℝ) ≤ (S - 1) * (rhoQ T : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hρ0
  refine ⟨h1, h2, ?_⟩
  nlinarith

/-- Powers: from `S ≤ E`, `E - 1 ≤ (S - 1) c`, `1 ≤ S`, `1 ≤ c`:
`S^m ≤ E^m ≤ c^m S^m` and `E^m - 1 ≤ c^{m+1} (S^m - 1)`. -/
theorem pow_sandwich {S E c : ℝ} (hS : 1 ≤ S) (hSE : S ≤ E) (hc : 1 ≤ c)
    (hE : E - 1 ≤ (S - 1) * c) (m : ℕ) :
    S ^ m ≤ E ^ m ∧ E ^ m ≤ c ^ m * S ^ m ∧ E ^ m - 1 ≤ c ^ (m + 1) * (S ^ m - 1) := by
  have hS0 : 0 ≤ S := by linarith
  have hEc : E ≤ c * S := by nlinarith
  refine ⟨pow_le_pow_left₀ hS0 hSE m, ?_, ?_⟩
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) hEc m
  · have hsum : ∑ i ∈ range m, E ^ i ≤ c ^ m * ∑ i ∈ range m, S ^ i := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      have hi' : i ≤ m := (mem_range.mp hi).le
      calc E ^ i ≤ (c * S) ^ i := pow_le_pow_left₀ (by linarith) hEc i
        _ = c ^ i * S ^ i := mul_pow _ _ _
        _ ≤ c ^ m * S ^ i :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc hi') (pow_nonneg hS0 i)
    have hE0 : 0 ≤ E - 1 := by linarith
    have hsE : 0 ≤ ∑ i ∈ range m, E ^ i := sum_nonneg fun i _ => pow_nonneg (by linarith) i
    rw [← geom_sum_mul E m, ← geom_sum_mul S m]
    calc (∑ i ∈ range m, E ^ i) * (E - 1)
        ≤ (c ^ m * ∑ i ∈ range m, S ^ i) * ((S - 1) * c) :=
          mul_le_mul hsum hE hE0 (by positivity)
      _ = c ^ (m + 1) * ((∑ i ∈ range m, S ^ i) * (S - 1)) := by ring

/-! #### Range reduction -/

theorem redQ_pos (x : ℚ) : 0 < redQ x := Nat.succ_pos _

/-- The reduced argument `x/m` is in `[0, 1]`. -/
theorem red_arg {x : ℚ} (hx : 0 ≤ x) :
    0 ≤ ((x / redQ x : ℚ) : ℝ) ∧ ((x / redQ x : ℚ) : ℝ) ≤ 1 := by
  have hm : (0 : ℚ) < redQ x := by exact_mod_cast redQ_pos x
  have hle : x ≤ redQ x := by
    have := Nat.le_ceil x
    simp only [redQ, Nat.cast_add, Nat.cast_one]
    linarith
  constructor
  · exact_mod_cast div_nonneg hx hm.le
  · exact_mod_cast (div_le_one hm).mpr hle

theorem exp_red (x : ℚ) :
    Real.exp x = Real.exp ((x / redQ x : ℚ) : ℝ) ^ redQ x := by
  rw [← Real.exp_natCast_mul]
  congr 1
  have hm : (redQ x : ℝ) ≠ 0 := by exact_mod_cast (redQ_pos x).ne'
  push_cast
  field_simp

theorem sQ_cast (x : ℚ) (T : ℕ) :
    (sQ x T : ℝ) = ∑ i ∈ range T, ((x / redQ x : ℚ) : ℝ) ^ i / (i.factorial : ℝ) := by
  simp [sQ, taylorQ]

theorem rhoQ_nonneg (T : ℕ) : 0 ≤ rhoQ T := by
  unfold rhoQ
  positivity

/-- The reduced sandwich: with `S = sQ x T`, `m = redQ x`, `c = 1 + ρ_T`,
`1 ≤ S`, `S^m ≤ e^x ≤ c^m S^m` and `e^x - 1 ≤ c^{m+1} (S^m - 1)`. -/
theorem exp_sandwich {x : ℚ} (hx : 0 ≤ x) {T : ℕ} (hT : 2 ≤ T) :
    1 ≤ (sQ x T : ℝ) ∧ (sQ x T : ℝ) ^ redQ x ≤ Real.exp x ∧
      Real.exp x ≤ (1 + (rhoQ T : ℝ)) ^ redQ x * (sQ x T : ℝ) ^ redQ x ∧
      Real.exp x - 1 ≤ (1 + (rhoQ T : ℝ)) ^ (redQ x + 1) * ((sQ x T : ℝ) ^ redQ x - 1) := by
  obtain ⟨hy0, hy1⟩ := red_arg hx
  obtain ⟨t1, t2, t3⟩ := taylor_step hy0 hy1 hT
  rw [← sQ_cast] at t1 t2 t3
  have hc : (1 : ℝ) ≤ 1 + (rhoQ T : ℝ) := by
    have : (0 : ℝ) ≤ rhoQ T := by exact_mod_cast rhoQ_nonneg T
    linarith
  obtain ⟨p1, p2, p3⟩ := pow_sandwich (by linarith) t2 hc t3 (redQ x)
  rw [← exp_red] at p1 p2 p3
  exact ⟨by linarith, p1, p2, p3⟩

theorem one_lt_sQ {x : ℚ} (hx : 0 < x) {T : ℕ} (hT : 2 ≤ T) : 1 < (sQ x T : ℝ) := by
  obtain ⟨hy0, hy1⟩ := red_arg hx.le
  have h1 := one_add_le_taylor hy0 hT
  rw [← sQ_cast] at h1
  have hpos : (0 : ℝ) < ((x / redQ x : ℚ) : ℝ) := by
    have : (0 : ℚ) < x / redQ x := div_pos hx (by exact_mod_cast redQ_pos x)
    exact_mod_cast this
  linarith

/-- `e^{-x} ≤ expNegQ x T ≤ c^m e^{-x}`. -/
theorem expNegQ_bounds {x : ℚ} (hx : 0 ≤ x) {T : ℕ} (hT : 2 ≤ T) :
    Real.exp (-(x : ℝ)) ≤ (expNegQ x T : ℝ) ∧
      (expNegQ x T : ℝ) ≤ (1 + (rhoQ T : ℝ)) ^ redQ x * Real.exp (-(x : ℝ)) := by
  obtain ⟨s1, s2, s3, -⟩ := exp_sandwich hx hT
  have hP : (0 : ℝ) < (sQ x T : ℝ) ^ redQ x := pow_pos (by linarith) _
  have hcast : (expNegQ x T : ℝ) = 1 / (sQ x T : ℝ) ^ redQ x := by
    simp [expNegQ]
  rw [hcast, Real.exp_neg]
  constructor
  · rw [← one_div]
    exact one_div_le_one_div_of_le hP s2
  · rw [← div_eq_mul_inv, div_le_div_iff₀ hP (Real.exp_pos _), one_mul]
    exact s3

/-- `1 - e^{-u} ≤ c^{m+1} · oneSubExpNegQ u T` and `oneSubExpNegQ u T ≤ c^m (1 - e^{-u})`. -/
theorem oneSubExpNegQ_bounds {u : ℚ} (hu : 0 ≤ u) {T : ℕ} (hT : 2 ≤ T) :
    1 - Real.exp (-(u : ℝ)) ≤ (1 + (rhoQ T : ℝ)) ^ (redQ u + 1) * (oneSubExpNegQ u T : ℝ) ∧
      (oneSubExpNegQ u T : ℝ) ≤ (1 + (rhoQ T : ℝ)) ^ redQ u * (1 - Real.exp (-(u : ℝ))) := by
  obtain ⟨s0, s2, s3, s4⟩ := exp_sandwich hu hT
  set P := (sQ u T : ℝ) ^ redQ u with hPdef
  set E := Real.exp (u : ℝ) with hEdef
  set c := (1 + (rhoQ T : ℝ)) with hcdef
  have hP1 : 1 ≤ P := one_le_pow₀ s0
  have hP : 0 < P := by linarith
  have hE : 0 < E := Real.exp_pos _
  have hc : (1 : ℝ) ≤ c := by
    have : (0 : ℝ) ≤ rhoQ T := by exact_mod_cast rhoQ_nonneg T
    simp only [hcdef]
    linarith
  have hcast : (oneSubExpNegQ u T : ℝ) = (P - 1) / P := by
    simp only [oneSubExpNegQ, expNegQ, hPdef]
    push_cast
    field_simp
  have hG : 1 - Real.exp (-(u : ℝ)) = (E - 1) / E := by
    rw [Real.exp_neg, ← hEdef]
    field_simp
  rw [hcast, hG]
  constructor
  · rw [← mul_div_assoc, div_le_div_iff₀ hE hP]
    have h1 : (E - 1) * P ≤ (E - 1) * E := mul_le_mul_of_nonneg_left s2 (by linarith)
    have h2 : (E - 1) * E ≤ c ^ (redQ u + 1) * (P - 1) * E := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right s4 hE.le |>.trans_eq (by ring)
    linarith
  · rw [← mul_div_assoc, div_le_div_iff₀ hP hE]
    have h1 : (P - 1) * E ≤ (P - 1) * (c ^ redQ u * P) :=
      mul_le_mul_of_nonneg_left s3 (by linarith)
    have h2 : (P - 1) * (c ^ redQ u * P) ≤ c ^ redQ u * (E - 1) * P := by
      have hcp : 0 ≤ c ^ redQ u * P := by positivity
      nlinarith
    linarith

theorem expNegQ_nonneg {x : ℚ} (hx : 0 ≤ x) {T : ℕ} (hT : 2 ≤ T) : 0 ≤ expNegQ x T := by
  have h := (expNegQ_bounds hx hT).1
  have : (0 : ℝ) ≤ expNegQ x T := (Real.exp_pos _).le.trans h
  exact_mod_cast this

theorem oneSubExpNegQ_nonneg {u : ℚ} (hu : 0 ≤ u) {T : ℕ} (hT : 2 ≤ T) :
    0 ≤ oneSubExpNegQ u T := by
  obtain ⟨s0, -, -, -⟩ := exp_sandwich hu hT
  have hP1 : (1 : ℝ) ≤ (sQ u T : ℝ) ^ redQ u := one_le_pow₀ s0
  have : (0 : ℝ) ≤ oneSubExpNegQ u T := by
    have hcast : (oneSubExpNegQ u T : ℝ) = 1 - 1 / (sQ u T : ℝ) ^ redQ u := by
      simp [oneSubExpNegQ, expNegQ]
    rw [hcast, sub_nonneg, div_le_one (by linarith)]
    exact hP1
  exact_mod_cast this

/-! #### The number of terms -/

theorem two_le_levelTerms (a τ : ℚ) (L : ℕ) : 2 ≤ levelTerms a τ L := by
  unfold levelTerms
  omega

/-- `K ρ_T ≤ τ` for the chosen number of terms. -/
theorem levelK_mul_rho_le {a τ : ℚ} (hτ : 0 < τ) (L : ℕ) :
    (levelK a L : ℝ) * (rhoQ (levelTerms a τ L) : ℝ) ≤ τ := by
  set K := levelK a L
  set n := Nat.clog 2 ⌈(K : ℚ) / τ⌉₊
  have hT : levelTerms a τ L = n + 2 := rfl
  rw [hT]
  have hfact : 2 ^ (n + 1) ≤ (n + 2).factorial := by
    have := Nat.factorial_mul_pow_le_factorial (m := 1) (n := n + 1)
    simpa [show 1 + (n + 1) = n + 2 by omega] using this
  have hclog : ⌈(K : ℚ) / τ⌉₊ ≤ 2 ^ n := Nat.le_pow_clog one_lt_two _
  have hKτ : (K : ℝ) / τ ≤ 2 ^ n := by
    have h1 : (K : ℚ) / τ ≤ 2 ^ n :=
      (Nat.le_ceil _).trans (by exact_mod_cast hclog)
    exact_mod_cast h1
  have hF : (2 : ℝ) * 2 ^ n ≤ ((n + 2).factorial : ℝ) := by
    have : (2 : ℝ) ^ (n + 1) ≤ ((n + 2).factorial : ℝ) := by exact_mod_cast hfact
    rw [pow_succ] at this
    linarith
  have hτr : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hFpos : (0 : ℝ) < ((n + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hρ : (rhoQ (n + 2) : ℝ) ≤ 2 / ((n + 2).factorial : ℝ) := by
    have e : (rhoQ (n + 2) : ℝ) = (((n + 2 : ℕ) : ℝ) + 1) / (((n + 2).factorial : ℝ) *
        ((n + 2 : ℕ) : ℝ)) := by
      simp [rhoQ]
    rw [e, div_le_div_iff₀ (by positivity) hFpos]
    push_cast
    nlinarith
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  calc (K : ℝ) * (rhoQ (n + 2) : ℝ) ≤ K * (2 / ((n + 2).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hρ hK0
    _ ≤ τ := by
        rw [div_le_iff₀ hτr] at hKτ
        rw [← mul_div_assoc, div_le_iff₀ hFpos]
        nlinarith

/-- `(1 + ρ_T)^K ≤ e^{τ}` for the chosen number of terms. -/
theorem pow_levelK_le_exp {a τ : ℚ} (hτ : 0 < τ) (L : ℕ) :
    (1 + (rhoQ (levelTerms a τ L) : ℝ)) ^ levelK a L ≤ Real.exp τ := by
  have hρ0 : (0 : ℝ) ≤ rhoQ (levelTerms a τ L) := by exact_mod_cast rhoQ_nonneg _
  calc (1 + (rhoQ (levelTerms a τ L) : ℝ)) ^ levelK a L
      ≤ Real.exp (rhoQ (levelTerms a τ L) : ℝ) ^ levelK a L := by
        refine pow_le_pow_left₀ (by linarith) ?_ _
        have := Real.add_one_le_exp (rhoQ (levelTerms a τ L) : ℝ)
        linarith
    _ = Real.exp ((levelK a L : ℝ) * (rhoQ (levelTerms a τ L) : ℝ)) :=
        (Real.exp_natCast_mul _ _).symm
    _ ≤ Real.exp τ := Real.exp_le_exp.mpr (levelK_mul_rho_le hτ L)

theorem redQ_le_levelK {a : ℚ} (ha : 0 ≤ a) {L l : ℕ} (hl : l ≤ L) :
    redQ (a * l / 8) + redQ (a / 8) + 1 ≤ levelK a L ∧ redQ (a * L / 8) ≤ levelK a L := by
  have h1 : ⌈a * l / 8⌉₊ ≤ ⌈a * L / 8⌉₊ := by
    refine Nat.ceil_mono ?_
    have : (l : ℚ) ≤ L := by exact_mod_cast hl
    have := mul_le_mul_of_nonneg_left this ha
    linarith
  unfold redQ levelK
  omega

/-! #### The level weights -/

/-- **Rational level weights.** For rational `a ≥ 0` and `τ > 0`, the rational weight
`levelWeightApprox a τ L l` is within `e^{±τ}` of `levelWeight a L l` for every `l ≤ L`. -/
theorem levelWeightApprox_bounds {a τ : ℚ} (ha : 0 ≤ a) (hτ : 0 < τ) {L l : ℕ} (hl : l ≤ L) :
    Real.exp (-(τ : ℝ)) * levelWeight a L l ≤ (levelWeightApprox a τ L l : ℝ) ∧
      (levelWeightApprox a τ L l : ℝ) ≤ Real.exp τ * levelWeight a L l := by
  set T := levelTerms a τ L
  have hT : 2 ≤ T := two_le_levelTerms a τ L
  set c := 1 + (rhoQ T : ℝ) with hcdef
  have hc : (1 : ℝ) ≤ c := by
    have : (0 : ℝ) ≤ rhoQ T := by exact_mod_cast rhoQ_nonneg T
    simp only [hcdef]
    linarith
  have hcK : c ^ levelK a L ≤ Real.exp τ := pow_levelK_le_exp hτ L
  have hcK' : Real.exp (-(τ : ℝ)) * c ^ levelK a L ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hcK (Real.exp_pos (-(τ : ℝ))).le
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
  obtain ⟨hK1, hK2⟩ := redQ_le_levelK ha hl
  have hpow : ∀ m, m ≤ levelK a L → c ^ m ≤ c ^ levelK a L := fun m hm =>
    pow_le_pow_right₀ hc hm
  unfold levelWeightApprox levelWeightQ levelWeight
  by_cases hlL : l < L
  · rw [ite_eq_left hlL, ite_eq_left hlL]
    have hx : 0 ≤ a * l / 8 := by positivity
    have hu : 0 ≤ a / 8 := by positivity
    obtain ⟨q1, q2⟩ := expNegQ_bounds hx hT
    obtain ⟨o1, o2⟩ := oneSubExpNegQ_bounds hu hT
    have hxr : ((a * l / 8 : ℚ) : ℝ) = (a : ℝ) * l / 8 := by push_cast; ring
    have hur : ((a / 8 : ℚ) : ℝ) = (a : ℝ) / 8 := by push_cast; ring
    rw [hxr] at q1 q2
    rw [hur] at o1 o2
    have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
    have hG : 0 ≤ 1 - Real.exp (-((a : ℝ) / 8)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have hA : (0 : ℝ) ≤ (oneSubExpNegQ (a / 8) T : ℝ) := by
      exact_mod_cast oneSubExpNegQ_nonneg hu hT
    set e := Real.exp (-((a : ℝ) * l / 8))
    set G := 1 - Real.exp (-((a : ℝ) / 8))
    set Q := (expNegQ (a * l / 8) T : ℝ)
    set A := (oneSubExpNegQ (a / 8) T : ℝ)
    have he : 0 < e := Real.exp_pos _
    have hQ : 0 ≤ Q := he.le.trans q1
    push_cast
    constructor
    · -- `e G ≤ Q c^{m_u+1} A ≤ c^K Q A`
      have h1 : e * G ≤ Q * (c ^ (redQ (a / 8) + 1) * A) :=
        mul_le_mul q1 o1 hG hQ
      have h2 : c ^ (redQ (a / 8) + 1) ≤ c ^ levelK a L := hpow _ (by omega)
      have h3 : e * G ≤ c ^ levelK a L * (Q * A) := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hA) hQ
        nlinarith
      have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-(τ : ℝ))).le
      have h5 : Real.exp (-(τ : ℝ)) * (c ^ levelK a L * (Q * A)) ≤ Q * A := by
        rw [← mul_assoc]
        have := mul_le_mul_of_nonneg_right hcK' (mul_nonneg hQ hA)
        linarith
      linarith
    · -- `Q A ≤ c^{m_l} e c^{m_u} G ≤ c^K e G`
      have h1 : Q * A ≤ (c ^ redQ (a * l / 8) * e) * (c ^ redQ (a / 8) * G) :=
        mul_le_mul q2 o2 hA (by positivity)
      have h2 : c ^ redQ (a * l / 8) * c ^ redQ (a / 8) ≤ c ^ levelK a L := by
        rw [← pow_add]
        exact hpow _ (by omega)
      have h3 : (c ^ redQ (a * l / 8) * e) * (c ^ redQ (a / 8) * G) =
          (c ^ redQ (a * l / 8) * c ^ redQ (a / 8)) * (e * G) := by ring
      have h4 := mul_le_mul_of_nonneg_right (h2.trans hcK) (mul_nonneg he.le hG)
      linarith
  · rw [ite_eq_right hlL, ite_eq_right hlL]
    have hx : 0 ≤ a * L / 8 := by positivity
    obtain ⟨q1, q2⟩ := expNegQ_bounds hx hT
    have hxr : ((a * L / 8 : ℚ) : ℝ) = (a : ℝ) * L / 8 := by push_cast; ring
    rw [hxr] at q1 q2
    have he : 0 < Real.exp (-((a : ℝ) * L / 8)) := Real.exp_pos _
    constructor
    · have : Real.exp (-(τ : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by
        have : (0 : ℝ) < τ := by exact_mod_cast hτ
        linarith)
      have := mul_le_mul_of_nonneg_right this he.le
      linarith
    · have h2 := hpow _ hK2
      have := mul_le_mul_of_nonneg_right (h2.trans hcK) he.le
      linarith

/-- The rational level weights are nonnegative. -/
theorem levelWeightApprox_nonneg {a τ : ℚ} (ha : 0 ≤ a) (hτ : 0 < τ) {L l : ℕ} (hl : l ≤ L) :
    0 ≤ levelWeightApprox a τ L l := by
  have h1 := (levelWeightApprox_bounds ha hτ hl).1
  have h2 : (0 : ℝ) ≤ Real.exp (-(τ : ℝ)) * levelWeight a L l :=
    mul_nonneg (Real.exp_pos _).le (levelWeight_nonneg (by exact_mod_cast ha) L l)
  exact_mod_cast h2.trans h1

end ExpApprox

/-! ### The level-probability floor -/

section Floor

variable {L : ℕ}

/-- The smallest level weight is at least `(1 - e^{-a/8}) e^{-aL/8}`. -/
theorem levelWeight_ge_min {a : ℝ} (ha : 0 ≤ a) {l : ℕ} (hl : l ≤ L) :
    (1 - Real.exp (-(a / 8))) * Real.exp (-(a * L / 8)) ≤ levelWeight a L l := by
  have hG0 : 0 ≤ 1 - Real.exp (-(a / 8)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hG1 : 1 - Real.exp (-(a / 8)) ≤ 1 := by linarith [Real.exp_pos (-(a / 8))]
  unfold levelWeight
  split_ifs with hlL
  · rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hG0
    have : (l : ℝ) ≤ L := by exact_mod_cast hl
    have := mul_le_mul_of_nonneg_left this ha
    linarith
  · have := mul_le_mul_of_nonneg_right hG1 (Real.exp_pos (-(a * L / 8))).le
    linarith

/-- The level weights sum to `1`. -/
theorem sum_levelWeight (a : ℝ) : ∑ l : Fin (L + 1), levelWeight a L l = 1 := by
  have h := sum_tail_levelWeight a (L := L) (m := 0) (Nat.zero_le L)
  have hu : tailLevels L 0 = univ := by
    ext l
    simp [tailLevels]
  rw [hu] at h
  simpa using h

/-- The floor `p₀ = e^{-2τ} (1 - e^{-a/8}) e^{-aL/8} / N`. -/
noncomputable def levelFloor (a τ : ℝ) (L N : ℕ) : ℝ :=
  Real.exp (-(2 * τ)) * (1 - Real.exp (-(a / 8))) * Real.exp (-(a * L / 8)) / N

/-- **Level-probability floor.** If the rational weights are within `e^{±τ}` of `levelWeight` and
every interval has at most `N` indices, every nonempty level has probability at least
`p₀ = e^{-2τ} (1 - e^{-a/8}) e^{-aL/8} / N`. -/
theorem levelProb_floor {a τ : ℝ} (ha : 0 < a) {N : ℕ} {w : Fin (L + 1) → ℚ}
    {iv : Fin (L + 1) → ℕ × ℕ}
    (hlo : ∀ l : Fin (L + 1), Real.exp (-τ) * levelWeight a L l ≤ w l)
    (hhi : ∀ l : Fin (L + 1), (w l : ℝ) ≤ Real.exp τ * levelWeight a L l)
    (hN : ∀ l, (iv l).2 ≤ N) (l : Fin (L + 1)) (hl : 0 < (iv l).2) :
    levelFloor a τ L N ≤ levelProb w iv l := by
  have hc0 : ∀ l : Fin (L + 1), 0 ≤ levelWeight a L l := fun l => levelWeight_nonneg ha.le L l
  have hw0 : ∀ l, (0 : ℝ) ≤ w l := fun l =>
    (mul_nonneg (Real.exp_pos _).le (hc0 l)).trans (hlo l)
  set cmin := (1 - Real.exp (-(a / 8))) * Real.exp (-(a * L / 8)) with hcmin
  have hcmin0 : 0 < cmin := by
    refine mul_pos (sub_pos.mpr ?_) (Real.exp_pos _)
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hcl : cmin ≤ levelWeight a L l := levelWeight_ge_min ha.le (Nat.lt_succ_iff.mp l.isLt)
  have hM1 : (1 : ℝ) ≤ ((iv l).2 : ℝ) := by exact_mod_cast hl
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hl.trans_le (hN l)
  -- numerator
  have hnum : Real.exp (-τ) * cmin ≤ (w l : ℝ) * ((iv l).2 : ℝ) := by
    have h1 : Real.exp (-τ) * cmin ≤ w l :=
      (mul_le_mul_of_nonneg_left hcl (Real.exp_pos _).le).trans (hlo l)
    have := mul_le_mul_of_nonneg_left hM1 (hw0 l)
    linarith
  -- denominator
  have hZ : ((levelTotal w iv : ℚ) : ℝ) ≤ Real.exp τ * N := by
    have e : ((levelTotal w iv : ℚ) : ℝ) = ∑ l, (w l : ℝ) * ((iv l).2 : ℝ) := by
      simp [levelTotal, levelMass]
    rw [e]
    calc ∑ l, (w l : ℝ) * ((iv l).2 : ℝ)
        ≤ ∑ l : Fin (L + 1), (Real.exp τ * levelWeight a L (l : ℕ)) * N :=
          sum_le_sum fun l _ => mul_le_mul (hhi l) (by exact_mod_cast hN l)
            (Nat.cast_nonneg _) (mul_nonneg (Real.exp_pos _).le (hc0 l))
      _ = Real.exp τ * N * ∑ l : Fin (L + 1), levelWeight a L l := by
          rw [mul_sum]
          exact sum_congr rfl fun _ _ => by ring
      _ = Real.exp τ * N := by rw [sum_levelWeight, mul_one]
  have hnumpos : 0 < (w l : ℝ) * ((iv l).2 : ℝ) :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hcmin0) hnum
  have hZpos : (0 : ℝ) < ((levelTotal w iv : ℚ) : ℝ) := by
    have e : ((levelTotal w iv : ℚ) : ℝ) = ∑ l, (w l : ℝ) * ((iv l).2 : ℝ) := by
      simp [levelTotal, levelMass]
    rw [e]
    exact lt_of_lt_of_le hnumpos (single_le_sum (fun l _ => mul_nonneg (hw0 l)
      (Nat.cast_nonneg _)) (mem_univ l))
  have hprob : ((levelProb w iv l : ℚ) : ℝ) =
      (w l : ℝ) * ((iv l).2 : ℝ) / ((levelTotal w iv : ℚ) : ℝ) := by
    simp [levelProb, levelMass]
  rw [hprob, le_div_iff₀ hZpos]
  have hfloor : levelFloor a τ L N = Real.exp (-τ) * cmin / (Real.exp τ * N) := by
    unfold levelFloor
    rw [hcmin, show -(2 * τ) = -τ + -τ by ring, Real.exp_add, Real.exp_neg τ]
    field_simp
  rw [hfloor]
  have hEN : 0 < Real.exp τ * N := mul_pos (Real.exp_pos _) hNpos
  calc Real.exp (-τ) * cmin / (Real.exp τ * N) * ((levelTotal w iv : ℚ) : ℝ)
      ≤ Real.exp (-τ) * cmin / (Real.exp τ * N) * (Real.exp τ * N) :=
        mul_le_mul_of_nonneg_left hZ (div_nonneg (mul_nonneg (Real.exp_pos _).le hcmin0.le)
          hEN.le)
    _ = Real.exp (-τ) * cmin := by field_simp
    _ ≤ (w l : ℝ) * ((iv l).2 : ℝ) := hnum

/-- The floor for the rational weights `levelWeightApprox`. -/
theorem levelProb_floor_approx {a τ : ℚ} (ha : 0 < a) (hτ : 0 < τ) {N : ℕ}
    {iv : Fin (L + 1) → ℕ × ℕ} (hN : ∀ l, (iv l).2 ≤ N) (l : Fin (L + 1))
    (hl : 0 < (iv l).2) :
    levelFloor a τ L N ≤ levelProb (fun l : Fin (L + 1) => levelWeightApprox a τ L l) iv l :=
  levelProb_floor (by exact_mod_cast ha)
    (fun l => (levelWeightApprox_bounds ha.le hτ (Nat.lt_succ_iff.mp l.isLt)).1)
    (fun l => (levelWeightApprox_bounds ha.le hτ (Nat.lt_succ_iff.mp l.isLt)).2) hN l hl

end Floor

/-! ### A rational lower bound on the floor and the computable level bits -/

section FloorQ

/-- A rational lower bound `1 / (c^m S^m)` on `e^{-x}`. -/
def expNegLoQ (x : ℚ) (T : ℕ) : ℚ := 1 / ((1 + rhoQ T) ^ redQ x * sQ x T ^ redQ x)

/-- A rational lower bound `(1 - 1/S^m) / c^m` on `1 - e^{-u}`. -/
def oneSubLoQ (u : ℚ) (T : ℕ) : ℚ := oneSubExpNegQ u T / (1 + rhoQ T) ^ redQ u

/-- **The rational floor** `p₀Q ≤ e^{-2τ} (1 - e^{-a/8}) e^{-aL/8} / N`. -/
def p₀Q (a τ : ℚ) (L N : ℕ) : ℚ :=
  expNegLoQ (2 * τ) (levelTerms a τ L) * oneSubLoQ (a / 8) (levelTerms a τ L) *
    expNegLoQ (a * L / 8) (levelTerms a τ L) / N

theorem expNegLoQ_le {x : ℚ} (hx : 0 ≤ x) {T : ℕ} (hT : 2 ≤ T) :
    (expNegLoQ x T : ℝ) ≤ Real.exp (-(x : ℝ)) ∧ 0 < (expNegLoQ x T : ℝ) := by
  obtain ⟨s0, -, s3, -⟩ := exp_sandwich hx hT
  have hc : (0 : ℝ) < 1 + (rhoQ T : ℝ) := by
    have : (0 : ℝ) ≤ rhoQ T := by exact_mod_cast rhoQ_nonneg T
    linarith
  have hD : (0 : ℝ) < (1 + (rhoQ T : ℝ)) ^ redQ x * (sQ x T : ℝ) ^ redQ x :=
    mul_pos (pow_pos hc _) (pow_pos (by linarith) _)
  have hcast : (expNegLoQ x T : ℝ) = 1 / ((1 + (rhoQ T : ℝ)) ^ redQ x * (sQ x T : ℝ) ^ redQ x) := by
    simp [expNegLoQ]
  rw [hcast, Real.exp_neg, ← one_div]
  exact ⟨one_div_le_one_div_of_le (Real.exp_pos _) s3, one_div_pos.mpr hD⟩

theorem oneSubLoQ_le {u : ℚ} (hu : 0 < u) {T : ℕ} (hT : 2 ≤ T) :
    (oneSubLoQ u T : ℝ) ≤ 1 - Real.exp (-(u : ℝ)) ∧ 0 < (oneSubLoQ u T : ℝ) := by
  obtain ⟨-, o2⟩ := oneSubExpNegQ_bounds hu.le hT
  have hc : (0 : ℝ) < 1 + (rhoQ T : ℝ) := by
    have : (0 : ℝ) ≤ rhoQ T := by exact_mod_cast rhoQ_nonneg T
    linarith
  have hcm : (0 : ℝ) < (1 + (rhoQ T : ℝ)) ^ redQ u := pow_pos hc _
  have hcast : (oneSubLoQ u T : ℝ) = (oneSubExpNegQ u T : ℝ) / (1 + (rhoQ T : ℝ)) ^ redQ u := by
    simp [oneSubLoQ]
  have hA : (0 : ℝ) < oneSubExpNegQ u T := by
    have h1 := one_lt_sQ hu hT
    have hP : (1 : ℝ) < (sQ u T : ℝ) ^ redQ u := one_lt_pow₀ h1 (redQ_pos u).ne'
    have e : (oneSubExpNegQ u T : ℝ) = 1 - 1 / (sQ u T : ℝ) ^ redQ u := by
      simp [oneSubExpNegQ, expNegQ]
    rw [e, sub_pos, div_lt_one (by linarith)]
    exact hP
  rw [hcast]
  refine ⟨?_, div_pos hA hcm⟩
  rw [div_le_iff₀ hcm, mul_comm]
  exact o2

/-- `p₀Q a τ L N` is a positive lower bound on the floor `levelFloor a τ L N`. -/
theorem p₀Q_le {a τ : ℚ} (ha : 0 < a) (hτ : 0 < τ) (L : ℕ) {N : ℕ} (hN : 0 < N) :
    (p₀Q a τ L N : ℝ) ≤ levelFloor a τ L N ∧ 0 < (p₀Q a τ L N : ℝ) := by
  have hT := two_le_levelTerms a τ L
  obtain ⟨e1, e1p⟩ := expNegLoQ_le (x := 2 * τ) (by positivity) hT
  obtain ⟨o1, o1p⟩ := oneSubLoQ_le (u := a / 8) (by positivity) hT
  obtain ⟨e2, e2p⟩ := expNegLoQ_le (x := a * L / 8) (by positivity) hT
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hcast : (p₀Q a τ L N : ℝ) = (expNegLoQ (2 * τ) (levelTerms a τ L) : ℝ) *
      (oneSubLoQ (a / 8) (levelTerms a τ L) : ℝ) *
      (expNegLoQ (a * L / 8) (levelTerms a τ L) : ℝ) / N := by
    simp [p₀Q]
  have r1 : ((2 * τ : ℚ) : ℝ) = 2 * (τ : ℝ) := by push_cast; ring
  have r2 : ((a / 8 : ℚ) : ℝ) = (a : ℝ) / 8 := by push_cast; ring
  have r3 : ((a * L / 8 : ℚ) : ℝ) = (a : ℝ) * L / 8 := by push_cast; ring
  rw [r1] at e1
  rw [r2] at o1
  rw [r3] at e2
  rw [hcast]
  refine ⟨?_, by positivity⟩
  unfold levelFloor
  refine div_le_div_of_nonneg_right ?_ hNr.le
  exact mul_le_mul (mul_le_mul e1 o1 o1p.le (Real.exp_pos _).le) e2 e2p.le
    (mul_nonneg (Real.exp_pos _).le (o1.trans' o1p.le))

theorem p₀Q_pos {a τ : ℚ} (ha : 0 < a) (hτ : 0 < τ) (L : ℕ) {N : ℕ} (hN : 0 < N) :
    0 < p₀Q a τ L N := by
  exact_mod_cast (p₀Q_le ha hτ L hN).2

/-- The rational floor bounds every nonempty level probability of the rational weights. -/
theorem p₀Q_le_levelProb {L : ℕ} {a τ : ℚ} (ha : 0 < a) (hτ : 0 < τ) {N : ℕ}
    {iv : Fin (L + 1) → ℕ × ℕ} (hN : ∀ l, (iv l).2 ≤ N) (l : Fin (L + 1))
    (hl : 0 < (iv l).2) :
    (p₀Q a τ L N : ℝ) ≤ levelProb (fun l : Fin (L + 1) => levelWeightApprox a τ L l) iv l :=
  (p₀Q_le ha hτ L (hl.trans_le (hN l))).1.trans (levelProb_floor_approx ha hτ hN l hl)

/-- The number of bits `⌈log₂ ⌈A/c⌉⌉` for rationals (computable). -/
def bitsForQ (A c : ℚ) : ℕ := Nat.clog 2 ⌈A / c⌉₊

/-- The computable level bits. -/
def levelBitsQ (L : ℕ) (p₀ ζ : ℚ) : ℕ := bitsForQ ((L : ℚ) + 1) (ζ / 4 * p₀)

/-- The computable index bits. -/
def indexBitsQ (N : ℕ) (ζ : ℚ) : ℕ := bitsForQ (N : ℚ) (ζ / 4)

theorem natCeil_ratCast (q : ℚ) : ⌈(q : ℝ)⌉₊ = ⌈q⌉₊ := by
  rw [← Int.ceil_toNat, ← Int.ceil_toNat, Rat.ceil_cast]

theorem bitsForQ_eq (A c : ℚ) : bitsForQ A c = bitsFor (A : ℝ) (c : ℝ) := by
  unfold bitsForQ bitsFor
  rw [← natCeil_ratCast]
  push_cast
  rfl

theorem levelBitsQ_eq (L : ℕ) (p₀ ζ : ℚ) : levelBitsQ L p₀ ζ = levelBits L (p₀ : ℝ) (ζ : ℝ) := by
  unfold levelBitsQ levelBits
  rw [bitsForQ_eq]
  push_cast
  rfl

theorem indexBitsQ_eq (N : ℕ) (ζ : ℚ) : indexBitsQ N ζ = indexBits N (ζ : ℝ) := by
  unfold indexBitsQ indexBits
  rw [bitsForQ_eq]
  push_cast
  rfl

end FloorQ

end SparseMean.Bit
