module

public import ListDecoding.ScoreMixture
public import ListDecoding.LatticeVolume

/-!
# The score-sampler utility loss from the exact lattice mass
-/

@[expose] public section

open Finset

namespace ListDecoding

theorem ideal_badScore_mass_le {ι : Type} {G good bad : Finset ι}
    {lam optimum gap err : ℝ} {levels : ℕ} (hlam : 0 < lam)
    (hopt : 0 ≤ optimum - gap) (hgood : good ⊆ G) (hbad : bad ⊆ G)
    (hnonempty : good.Nonempty) {score : ι → ℕ → ℝ}
    (hhigh : ∃ j < levels, ∀ x ∈ good, optimum - err ≤ score x (j + 1))
    (hlow : ∀ x ∈ bad, ∀ j < levels, score x (j + 1) ≤ optimum - gap) :
    (∑ x ∈ bad, ScoreMixture.density lam levels (score x)) /
        (∑ x ∈ G, ScoreMixture.density lam levels (score x)) ≤
      (ScoreMixture.baseline lam + levels) * Real.exp (-lam * (gap - err)) *
        ((G.card : ℝ) / good.card) := by
  classical
  let ρ x := ScoreMixture.density lam levels (score x)
  have hρ (x : ι) : 0 < ρ x := add_pos_of_pos_of_nonneg (ScoreMixture.baseline_pos hlam)
    (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _)
  have hweight (x : ι) (hx : x ∈ bad) :
      ρ x ≤ (ScoreMixture.baseline lam + levels) * Real.exp (lam * (optimum - gap)) := by
    have h := Finset.sum_le_sum (s := Finset.range levels) (fun j hj =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hlow x hx j (Finset.mem_range.mp hj)) hlam.le))
    have hbase : ScoreMixture.baseline lam ≤ ScoreMixture.baseline lam * Real.exp (lam * (optimum - gap)) :=
      le_mul_of_one_le_right (ScoreMixture.baseline_pos hlam).le
        (Real.one_le_exp (mul_nonneg hlam.le hopt))
    change ScoreMixture.baseline lam + _ ≤ _
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    rw [add_mul]
    exact add_le_add hbase h
  have hupper : ∑ x ∈ bad, ρ x ≤
      (G.card : ℝ) * ((ScoreMixture.baseline lam + levels) * Real.exp (lam * (optimum - gap))) := by
    calc
      _ ≤ ∑ _x ∈ bad, (ScoreMixture.baseline lam + levels) * Real.exp (lam * (optimum - gap)) :=
        sum_le_sum hweight
      _ = (bad.card : ℝ) * _ := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hbad) (by
        positivity [ScoreMixture.baseline_pos hlam])
  obtain ⟨j, hj, hs⟩ := hhigh
  have hlower : (good.card : ℝ) * Real.exp (lam * (optimum - err)) ≤ ∑ x ∈ G, ρ x := by
    calc
      _ = ∑ _x ∈ good, Real.exp (lam * (optimum - err)) := by simp [nsmul_eq_mul]
      _ ≤ ∑ x ∈ good, ρ x := by
        apply sum_le_sum
        intro x hx
        have hscore := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs x hx) hlam.le)
        have hsub := single_le_sum (s := range levels)
          (f := fun i => Real.exp (lam * score x (i + 1)))
          (fun _ _ => Real.exp_nonneg _) (mem_range.mpr hj)
        exact hscore.trans (hsub.trans (le_add_of_nonneg_left (ScoreMixture.baseline_pos hlam).le))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hgood (fun i _ _ => (hρ i).le)
  have hgpos : (0 : ℝ) < good.card := by exact_mod_cast card_pos.mpr hnonempty
  calc
    _ ≤ ((G.card : ℝ) * ((ScoreMixture.baseline lam + levels) * Real.exp (lam * (optimum - gap)))) /
        ((good.card : ℝ) * Real.exp (lam * (optimum - err))) :=
      div_le_div₀ (by positivity [ScoreMixture.baseline_pos hlam]) hupper
        (mul_pos hgpos (Real.exp_pos _)) hlower
    _ = _ := by
      rw [show -lam * (gap - err) = lam * (optimum - gap) - lam * (optimum - err) by ring,
        Real.exp_sub]
      ring

end ListDecoding
