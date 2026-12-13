import SparseMean.Statement

/-!
# The crossing mechanism (Lemma 10.12, `lem:sparse-crossing`)

The finite exponential mechanism `expMass`, its likelihood-ratio bound (privacy), its tail
bound (utility), and the properties of the crossing score `Γ`.
-/

open scoped BigOperators

noncomputable section

namespace SparseMean

variable {J : ℕ}

theorem expSum_pos (s : Fin (J + 1) → ℝ) (lam : ℝ) : 0 < ∑ i, Real.exp (-lam * s i) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem expMass_nonneg (s : Fin (J + 1) → ℝ) (lam : ℝ) (j : Fin (J + 1)) :
    0 ≤ expMass s lam j :=
  div_nonneg (Real.exp_pos _).le (expSum_pos s lam).le

theorem sum_expMass (s : Fin (J + 1) → ℝ) (lam : ℝ) : ∑ j, expMass s lam j = 1 := by
  unfold expMass
  rw [← Finset.sum_div, div_self (expSum_pos s lam).ne']

/-- Likelihood ratio of the exponential mechanism: if the scores differ by at most `1`
everywhere, the masses differ by at most a factor `e^{2λ}`. -/
theorem expMass_le_exp_mul {s s' : Fin (J + 1) → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (h : ∀ j, |s j - s' j| ≤ 1) (j : Fin (J + 1)) :
    expMass s lam j ≤ Real.exp (2 * lam) * expMass s' lam j := by
  have hnum : Real.exp (-lam * s j) ≤ Real.exp lam * Real.exp (-lam * s' j) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := (abs_le.1 (h j)).2
    nlinarith [(abs_le.1 (h j)).1]
  have hden : Real.exp (-lam) * ∑ i, Real.exp (-lam * s' i) ≤ ∑ i, Real.exp (-lam * s i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [(abs_le.1 (h i)).1, (abs_le.1 (h i)).2]
  have hZ := expSum_pos s lam
  have hZ' := expSum_pos s' lam
  unfold expMass
  rw [div_le_iff₀ hZ, mul_comm (Real.exp (2 * lam)), mul_assoc, div_mul_eq_mul_div,
    le_div_iff₀ hZ']
  have e : Real.exp (2 * lam) = Real.exp lam * Real.exp lam := by rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp lam * Real.exp (-lam) = 1 := by rw [← Real.exp_add]; simp
  calc Real.exp (-lam * s j) * ∑ i, Real.exp (-lam * s' i)
      ≤ Real.exp lam * Real.exp (-lam * s' j) * ∑ i, Real.exp (-lam * s' i) :=
        mul_le_mul_of_nonneg_right hnum hZ'.le
    _ = Real.exp (-lam * s' j) * (Real.exp lam * Real.exp lam) *
          (Real.exp (-lam) * ∑ i, Real.exp (-lam * s' i)) := by
        linear_combination
          (-(Real.exp lam * Real.exp (-lam * s' j) * ∑ i, Real.exp (-lam * s' i))) * e2
    _ ≤ Real.exp (-lam * s' j) * (Real.exp lam * Real.exp lam) * ∑ i, Real.exp (-lam * s i) :=
        mul_le_mul_of_nonneg_left hden (by positivity)
    _ = _ := by rw [e]; ring

/-- Tail of the exponential mechanism (proof of Lemma 10.12): if one of the scores vanishes, the indices of score above `τ = (log(J+1) + log(1/β))/λ` have total mass
at most `β`. -/
theorem expMass_tail {s : Fin (J + 1) → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {j0 : Fin (J + 1)} (hj0 : s j0 = 0) {β : ℝ} (hβ : 0 < β) :
    ∑ j ∈ Finset.univ.filter
        (fun j => (Real.log (J + 1) + Real.log (1 / β)) / lam < s j), expMass s lam j ≤ β := by
  set τ := (Real.log (J + 1) + Real.log (1 / β)) / lam
  have hZ : 1 ≤ ∑ i, Real.exp (-lam * s i) := by
    have := Finset.single_le_sum (f := fun i => Real.exp (-lam * s i))
      (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ j0)
    simpa [hj0] using this
  have hJ : (0 : ℝ) < J + 1 := by positivity
  have hexp : Real.exp (-lam * τ) = β / (J + 1) := by
    have : -lam * τ = -(Real.log (J + 1) + Real.log (1 / β)) := by
      simp only [τ]; field_simp
    rw [this, Real.exp_neg, Real.exp_add, Real.exp_log hJ, Real.exp_log (by positivity)]
    field_simp
  have hterm : ∀ j ∈ Finset.univ.filter (fun j => τ < s j), expMass s lam j ≤ β / (J + 1) := by
    intro j hj
    have hj' : τ < s j := (Finset.mem_filter.1 hj).2
    unfold expMass
    rw [div_le_iff₀ (lt_of_lt_of_le one_pos hZ)]
    calc Real.exp (-lam * s j) ≤ Real.exp (-lam * τ) :=
          Real.exp_le_exp.2 (by nlinarith)
      _ = β / (J + 1) := hexp
      _ ≤ β / (J + 1) * ∑ i, Real.exp (-lam * s i) :=
          le_mul_of_one_le_right (by positivity) hZ
  calc ∑ j ∈ Finset.univ.filter (fun j => τ < s j), expMass s lam j
      ≤ ∑ _j ∈ Finset.univ.filter (fun j => τ < s j), β / (J + 1) := Finset.sum_le_sum hterm
    _ ≤ ∑ _j : Fin (J + 1), β / (J + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => by positivity
    _ = β := by simp; field_simp

/-! ### The crossing score -/

theorem crossScore_nonneg (f : ℕ → ℝ) (b : ℝ) (j : ℕ) : 0 ≤ crossScore f b j := by
  unfold crossScore; split_ifs <;> exact le_max_right _ _

/-- The crossing score has sensitivity `1` (proof of Lemma 10.12). -/
theorem crossScore_lip {f f' : ℕ → ℝ} (h : ∀ i, |f i - f' i| ≤ 1) (b : ℝ) (j : ℕ) :
    |crossScore f b j - crossScore f' b j| ≤ 1 := by
  unfold crossScore
  split_ifs
  · refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ (by simp))
    simpa using h 0
  · refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ (by simp))
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · simpa using h j
    · have := h (j - 1)
      rw [abs_sub_comm] at this
      simpa [abs_sub_comm] using this

/-- If `f(L_J) ≤ b`, the first index `j⋆` with `f(L_{j⋆}) ≤ b` has score `0`. -/
theorem crossScore_exists_zero {f : ℕ → ℝ} {b : ℝ} (hJ : f J ≤ b) :
    ∃ j0 : Fin (J + 1), crossScore f b j0 = 0 := by
  classical
  have hex : ∃ j, f j ≤ b := ⟨J, hJ⟩
  set j := Nat.find hex
  have hjJ : j ≤ J := Nat.find_min' hex hJ
  refine ⟨⟨j, Nat.lt_succ_of_le hjJ⟩, ?_⟩
  have hfj : f j ≤ b := Nat.find_spec hex
  show crossScore f b j = 0
  unfold crossScore
  split_ifs with h0
  · rw [h0] at hfj; exact max_eq_right (by linarith)
  · have hprev : ¬ f (j - 1) ≤ b := Nat.find_min hex (by omega)
    push Not at hprev
    exact max_eq_right (max_le (by linarith) (by linarith))

/-- Reading off the conclusion of Lemma 10.12 from `Γ(j) ≤ τ`. -/
theorem crossScore_le_imp {f : ℕ → ℝ} {b τ : ℝ} {j : ℕ} (h : crossScore f b j ≤ τ) :
    f j ≤ b + τ ∧ (1 ≤ j → b - τ ≤ f (j - 1)) := by
  unfold crossScore at h
  split_ifs at h with h0
  · subst h0
    exact ⟨by linarith [le_max_left (f 0 - b) 0], fun h1 => absurd h1 (by norm_num)⟩
  · have h1 := le_trans (le_max_left _ _) h
    exact ⟨by linarith [le_max_left (f j - b) (b - f (j - 1))],
      fun _ => by linarith [le_max_right (f j - b) (b - f (j - 1))]⟩

end SparseMean
