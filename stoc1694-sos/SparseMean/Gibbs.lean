import SparseMean.Statement

/-!
# Laws with density proportional to `g` (step 4 and Fact 10.15)

* `gibbs_apply`, `gibbs_isProbability`: the normalized law.
* `gibbs_le_of_le`: the likelihood-ratio bound behind the exponential mechanism
  (Corollary 6.8, `cor:exponential-mechanism`), for arbitrary (possibly non-measurable) events.
* `gibbs_tail`: **Fact 10.15** (`fact:sparse-em`) with `C = 8`, proved here by dyadic peeling.
  The paper attributes it to Hopkins, Kamath, Majid and Narayanan (2023), Theorem 4.1, in a form
  they do not state, so it is proved rather than cited.
-/

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

namespace SparseMean

variable {m : ℕ}

theorem gibbs_apply (Θ : Set (Vec m)) (g : Vec m → ℝ≥0∞) (B : Set (Vec m)) :
    gibbs Θ g B = (∫⁻ θ in Θ, g θ)⁻¹ * ∫⁻ θ in B, g θ ∂(volume.restrict Θ) := by
  simp [gibbs, withDensity_apply']

theorem gibbs_isProbability {Θ : Set (Vec m)} {g : Vec m → ℝ≥0∞}
    (h0 : ∫⁻ θ in Θ, g θ ≠ 0) (htop : ∫⁻ θ in Θ, g θ ≠ ⊤) : IsProbabilityMeasure (gibbs Θ g) :=
  ⟨by rw [gibbs_apply, Measure.restrict_univ]; exact ENNReal.inv_mul_cancel h0 htop⟩

/-- Likelihood-ratio bound: if `g ≤ c g'` and `g' ≤ c g` pointwise, the normalized laws satisfy
`P_g(B) ≤ c² P_{g'}(B)` for every set `B`. -/
theorem gibbs_le_of_le {Θ : Set (Vec m)} {g g' : Vec m → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hc0 : c ≠ 0) (hg : ∀ θ, g θ ≤ c * g' θ) (hg' : ∀ θ, g' θ ≤ c * g θ)
    (B : Set (Vec m)) :
    gibbs Θ g B ≤ c * c * gibbs Θ g' B := by
  rw [gibbs_apply, gibbs_apply]
  set Z := ∫⁻ θ in Θ, g θ
  set Z' := ∫⁻ θ in Θ, g' θ
  have hZZ : Z' ≤ Z * c := by
    calc Z' ≤ ∫⁻ θ in Θ, c * g θ := lintegral_mono hg'
      _ = c * Z := lintegral_const_mul' c _ hc
      _ = Z * c := mul_comm _ _
  have hinv : Z⁻¹ ≤ c * Z'⁻¹ := by
    have h1 : Z' / c ≤ Z := ENNReal.div_le_of_le_mul hZZ
    have h2 := ENNReal.inv_le_inv.2 h1
    rwa [ENNReal.inv_div (Or.inl hc) (Or.inl hc0), div_eq_mul_inv] at h2
  have hB : ∫⁻ θ in B, g θ ∂(volume.restrict Θ) ≤ c * ∫⁻ θ in B, g' θ ∂(volume.restrict Θ) := by
    calc ∫⁻ θ in B, g θ ∂(volume.restrict Θ) ≤ ∫⁻ θ in B, c * g' θ ∂(volume.restrict Θ) :=
          lintegral_mono hg
      _ = _ := lintegral_const_mul' c _ hc
  calc Z⁻¹ * ∫⁻ θ in B, g θ ∂(volume.restrict Θ)
      ≤ (c * Z'⁻¹) * (c * ∫⁻ θ in B, g' θ ∂(volume.restrict Θ)) := mul_le_mul' hinv hB
    _ = c * c * (Z'⁻¹ * ∫⁻ θ in B, g' θ ∂(volume.restrict Θ)) := by ring

/-- `V_t = vol{θ ∈ Θ : S(θ) ≤ t}`. -/
def sublevelVol (Θ : Set (Vec m)) (S : Vec m → ℝ) (t : ℝ) : ℝ :=
  (volume (Θ ∩ {θ | S θ ≤ t})).toReal

/-- **Fact 10.15** (`fact:sparse-em`, accuracy of the sampler) with `C = 8`. Let
`S : Θ → [0, N]` have null-measurable sublevel sets, and let `θ` have density proportional to
`e^{-ε S(θ)}` on `Θ` (finite volume). Let `η, β ∈ (0, 1)` and `V_{η'} = vol{θ ∈ Θ : S(θ) ≤ η'N}`.
If `V_η > 0` and `N ≥ 8 (log(V_{η'}/V_η) + log(1/(βη)))/(εη')` for all `η' ∈ [η, 1]`, then
`S(θ) ≤ 2ηN` with probability at least `1 - β`. -/
theorem gibbs_tail (Θ : Set (Vec m)) (hΘ : MeasurableSet Θ) (hfin : volume Θ ≠ ⊤)
    (S : Vec m → ℝ) (N : ℝ) (hN : 0 ≤ N) (hS0 : ∀ θ ∈ Θ, 0 ≤ S θ) (hS : ∀ θ ∈ Θ, S θ ≤ N)
    (hmeas : ∀ t, NullMeasurableSet {θ | S θ ≤ t} (volume.restrict Θ))
    {ε η β : ℝ} (hε : 0 < ε) (hη : 0 < η) (hη1 : η < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hV : 0 < sublevelVol Θ S (η * N))
    (hn : ∀ η' : ℝ, η ≤ η' → η' ≤ 1 →
      8 * (Real.log (sublevelVol Θ S (η' * N) / sublevelVol Θ S (η * N)) +
        Real.log (1 / (β * η))) / (ε * η') ≤ N) :
    gibbs Θ (fun θ => ENNReal.ofReal (Real.exp (-ε * S θ))) {θ | ¬ S θ ≤ 2 * η * N} ≤
      ENNReal.ofReal β := by
  classical
  set μ := volume.restrict Θ with hμ
  set g : Vec m → ℝ≥0∞ := fun θ => ENNReal.ofReal (Real.exp (-ε * S θ)) with hg
  set Vη := sublevelVol Θ S (η * N)
  have hμt : ∀ t, μ {θ | S θ ≤ t} = volume (Θ ∩ {θ | S θ ≤ t}) := fun t => by
    rw [hμ, Measure.restrict_apply' hΘ, Set.inter_comm]
  have hVfin : ∀ t, volume (Θ ∩ {θ | S θ ≤ t}) ≠ ⊤ := fun t =>
    ne_top_of_le_ne_top hfin (measure_mono Set.inter_subset_left)
  have hVeq : ∀ t, μ {θ | S θ ≤ t} = ENNReal.ofReal (sublevelVol Θ S t) := fun t => by
    rw [hμt, sublevelVol, ENNReal.ofReal_toReal (hVfin t)]
  have hVmono : ∀ t t', t ≤ t' → sublevelVol Θ S t ≤ sublevelVol Θ S t' := fun t t' h =>
    ENNReal.toReal_mono (hVfin t') (measure_mono (Set.inter_subset_inter_right _
      fun θ (hθ : S θ ≤ t) => (show S θ ≤ t' from hθ.trans h)))
  -- the normalizer
  set Z := ∫⁻ θ in Θ, g θ
  have hZlow : ENNReal.ofReal (Real.exp (-ε * (η * N)) * Vη) ≤ Z := by
    calc ENNReal.ofReal (Real.exp (-ε * (η * N)) * Vη)
        = ENNReal.ofReal (Real.exp (-ε * (η * N))) * μ {θ | S θ ≤ η * N} := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le, hVeq]
      _ = ∫⁻ θ, {θ | S θ ≤ η * N}.indicator
            (fun _ => ENNReal.ofReal (Real.exp (-ε * (η * N)))) θ ∂μ :=
          (lintegral_indicator_const₀ (hmeas _) _).symm
      _ ≤ ∫⁻ θ, g θ ∂μ := lintegral_mono fun θ => by
          by_cases h : S θ ≤ η * N
          · simp only [Set.indicator, Set.mem_ofPred_eq, h, ↓reduceIte, hg]
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))
          · simp [Set.indicator, h]
  have hZ0 : Z ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le ?_ hZlow)
    exact ENNReal.ofReal_pos.2 (mul_pos (Real.exp_pos _) hV)
  have hZtop : Z ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := μ Set.univ) ?_ ?_
    · rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; exact hfin
    · calc Z ≤ ∫⁻ _θ, 1 ∂μ := lintegral_mono_ae ((ae_restrict_mem hΘ).mono fun θ hθ => by
            simp only [hg]
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (by nlinarith [hS0 θ hθ])))
        _ = μ Set.univ := by simp
  -- the number of dyadic shells
  have hexK : ∃ K : ℕ, 1 ≤ (2 : ℝ) ^ K * η := by
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (1 / η) (by norm_num : (1 : ℝ) < 2)
    exact ⟨K, by rw [div_lt_iff₀ hη] at hK; linarith⟩
  set K := Nat.find hexK
  have hKmin : ∀ j, j < K → (2 : ℝ) ^ j * η < 1 := fun j hj => not_le.1 (Nat.find_min hexK hj)
  have hK1 : 1 ≤ K := by
    by_contra h
    have : K = 0 := by omega
    have := Nat.find_spec hexK
    rw [show Nat.find hexK = 0 from by omega, pow_zero, one_mul] at this
    linarith
  set c : ℕ → ℝ := fun j => Real.exp (-ε * ((2 : ℝ) ^ j * η * N))
  set ηp : ℕ → ℝ := fun j => min ((2 : ℝ) ^ (j + 1) * η) 1
  set Aj : ℕ → Set (Vec m) := fun j => {θ | S θ ≤ ηp j * N}
  -- pointwise peeling
  have hpoint : ∀ θ ∈ Θ, {θ | S θ ≤ 2 * η * N}ᶜ.indicator g θ ≤
      ∑ j ∈ Finset.Ico 1 K, (Aj j).indicator (fun _ => ENNReal.ofReal (c j)) θ := by
    intro θ hθ
    by_cases hb : S θ ≤ 2 * η * N
    · simp [Set.indicator, hb]
    · push Not at hb
      have hNpos : 0 < N := by
        by_contra h
        have : N = 0 := le_antisymm (not_lt.1 h) hN
        have := hS θ hθ
        nlinarith
      have hex : ∃ j : ℕ, S θ ≤ (2 : ℝ) ^ (j + 1) * η * N := by
        refine ⟨K, (hS θ hθ).trans ?_⟩
        have := Nat.find_spec hexK
        have h2 : (2 : ℝ) ^ K * η ≤ (2 : ℝ) ^ (K + 1) * η := by
          rw [pow_succ]; nlinarith [pow_pos (two_pos (α := ℝ)) K]
        nlinarith
      set j := Nat.find hex
      have hjspec : S θ ≤ (2 : ℝ) ^ (j + 1) * η * N := Nat.find_spec hex
      have hj1 : 1 ≤ j := by
        by_contra h
        have h0 : j = 0 := by omega
        rw [h0] at hjspec
        simp at hjspec
        linarith
      have hjlow : (2 : ℝ) ^ j * η * N < S θ := by
        have := Nat.find_min hex (show j - 1 < j by omega)
        push Not at this
        rwa [show j - 1 + 1 = j by omega] at this
      have hjK : j < K := by
        by_contra h
        push Not at h
        have hK := Nat.find_spec hexK
        have : (2 : ℝ) ^ K * η ≤ (2 : ℝ) ^ j * η :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) hη.le
        have := hS θ hθ
        nlinarith
      have hjA : θ ∈ Aj j := by
        show S θ ≤ ηp j * N
        simp only [ηp]
        rw [min_mul_of_nonneg _ _ hN, one_mul]
        exact le_min hjspec (hS θ hθ)
      have hmem : j ∈ Finset.Ico 1 K := Finset.mem_Ico.2 ⟨hj1, hjK⟩
      calc {θ | S θ ≤ 2 * η * N}ᶜ.indicator g θ = g θ := by
            simp [Set.indicator, not_le.2 hb]
        _ ≤ ENNReal.ofReal (c j) :=
            ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))
        _ = (Aj j).indicator (fun _ => ENNReal.ofReal (c j)) θ := by simp [Set.indicator, hjA]
        _ ≤ _ := Finset.single_le_sum (f := fun j => (Aj j).indicator
              (fun _ => ENNReal.ofReal (c j)) θ) (fun _ _ => bot_le) hmem
  -- the bad mass
  have hbad : ∫⁻ θ in {θ | ¬ S θ ≤ 2 * η * N}, g θ ∂μ ≤
      ENNReal.ofReal (∑ j ∈ Finset.Ico 1 K, c j * sublevelVol Θ S (ηp j * N)) := by
    have hset : {θ | ¬ S θ ≤ 2 * η * N} = {θ | S θ ≤ 2 * η * N}ᶜ := rfl
    rw [hset, ← lintegral_indicator₀ (hmeas _).compl]
    calc ∫⁻ θ, {θ | S θ ≤ 2 * η * N}ᶜ.indicator g θ ∂μ
        ≤ ∫⁻ θ, ∑ j ∈ Finset.Ico 1 K, (Aj j).indicator (fun _ => ENNReal.ofReal (c j)) θ ∂μ :=
          lintegral_mono_ae ((ae_restrict_mem hΘ).mono hpoint)
      _ = ∑ j ∈ Finset.Ico 1 K, ∫⁻ θ, (Aj j).indicator (fun _ => ENNReal.ofReal (c j)) θ ∂μ :=
          lintegral_finsetSum' _ fun j _ => aemeasurable_const.indicator₀ (hmeas _)
      _ = ∑ j ∈ Finset.Ico 1 K, ENNReal.ofReal (c j * sublevelVol Θ S (ηp j * N)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [lintegral_indicator_const₀ (hmeas _), ENNReal.ofReal_mul (Real.exp_pos _).le]
          show _ * μ {θ | S θ ≤ ηp j * N} = _
          rw [hVeq]
      _ = _ := (ENNReal.ofReal_sum_of_nonneg fun j _ =>
          mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg).symm
  -- the real estimate, shell by shell
  have hℓ : 0 < Real.log (1 / (β * η)) :=
    Real.log_pos (by rw [lt_div_iff₀ (by positivity)]; nlinarith)
  have hterm : ∀ j ∈ Finset.Ico 1 K, c j * sublevelVol Θ S (ηp j * N) ≤
      (β * η) ^ 2 * (Real.exp (-ε * (η * N)) * Vη) := by
    intro j hj
    obtain ⟨hj1, hjK⟩ := Finset.mem_Ico.1 hj
    have h2j : (2 : ℝ) ≤ 2 ^ j := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj1
    have hηp1 : ηp j ≤ 1 := min_le_right _ _
    have hηp2 : ηp j ≤ 2 ^ (j + 1) * η := min_le_left _ _
    have hηpη : η ≤ ηp j := le_min (by
      rw [pow_succ]; nlinarith [pow_pos (two_pos (α := ℝ)) j]) hη1.le
    have hVj : Vη ≤ sublevelVol Θ S (ηp j * N) := hVmono _ _ (by nlinarith)
    have hVjpos : 0 < sublevelVol Θ S (ηp j * N) := lt_of_lt_of_le hV hVj
    set L := Real.log (sublevelVol Θ S (ηp j * N) / Vη)
    have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hV]; linarith)
    have hVL : sublevelVol Θ S (ηp j * N) = Vη * Real.exp L := by
      rw [Real.exp_log (by positivity)]; field_simp
    have hnj := hn (ηp j) hηpη hηp1
    have hηppos : 0 < ηp j := lt_of_lt_of_le hη hηpη
    rw [div_le_iff₀ (by positivity)] at hnj
    -- `ε (2^j - 1) η N ≥ 2 (L + ℓ)`
    have hshell : 2 * (L + Real.log (1 / (β * η))) ≤ ε * ((2 ^ j - 1) * η * N) := by
      have : ηp j ≤ 4 * ((2 ^ j - 1) * η) := by
        rw [pow_succ] at hηp2; nlinarith
      have : ε * ηp j * N ≤ ε * (4 * ((2 ^ j - 1) * η)) * N := by gcongr
      nlinarith
    have hexp2 : Real.exp (-(2 * Real.log (1 / (β * η)))) = (β * η) ^ 2 := by
      rw [show -(2 * Real.log (1 / (β * η))) = 2 * Real.log (β * η) by
        rw [one_div, Real.log_inv]; ring]
      rw [show 2 * Real.log (β * η) = Real.log ((β * η) ^ 2) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by positivity)]
    calc c j * sublevelVol Θ S (ηp j * N)
        = Real.exp (-ε * (η * N)) * Vη * Real.exp (L - ε * ((2 ^ j - 1) * η * N)) := by
          have e1 : Real.exp (-ε * ((2 : ℝ) ^ j * η * N)) = Real.exp (-ε * (η * N)) *
              Real.exp (-(ε * ((2 ^ j - 1) * η * N))) := by rw [← Real.exp_add]; congr 1; ring
          have e2 : Real.exp (L - ε * ((2 ^ j - 1) * η * N)) = Real.exp L *
              Real.exp (-(ε * ((2 ^ j - 1) * η * N))) := by rw [← Real.exp_add]; congr 1
          simp only [c]
          rw [hVL, e1, e2]; ring
      _ ≤ Real.exp (-ε * (η * N)) * Vη * Real.exp (-(2 * Real.log (1 / (β * η)))) := by
          gcongr; linarith
      _ = _ := by rw [hexp2]; ring
  have hsum : ∑ j ∈ Finset.Ico 1 K, c j * sublevelVol Θ S (ηp j * N) ≤
      β * (Real.exp (-ε * (η * N)) * Vη) := by
    have hKη : ((K : ℝ) - 1) * η ≤ 1 := by
      have h1 := hKmin (K - 1) (by omega)
      have h2 : ((K - 1 : ℕ) : ℝ) < 2 ^ (K - 1) := by exact_mod_cast Nat.lt_two_pow_self
      have h3 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub hK1]; simp
      rw [h3] at h2
      nlinarith
    have hE : 0 ≤ Real.exp (-ε * (η * N)) * Vη := by positivity
    calc ∑ j ∈ Finset.Ico 1 K, c j * sublevelVol Θ S (ηp j * N)
        ≤ ∑ _j ∈ Finset.Ico 1 K, (β * η) ^ 2 * (Real.exp (-ε * (η * N)) * Vη) :=
          Finset.sum_le_sum hterm
      _ = ((K : ℝ) - 1) * ((β * η) ^ 2 * (Real.exp (-ε * (η * N)) * Vη)) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hK1]; simp
      _ ≤ β * (Real.exp (-ε * (η * N)) * Vη) := by
          have : ((K : ℝ) - 1) * (β * η) ^ 2 ≤ β := by
            have hβη : β * η ≤ 1 := by nlinarith
            calc ((K : ℝ) - 1) * (β * η) ^ 2 = (((K : ℝ) - 1) * η) * (β * (β * η)) := by ring
              _ ≤ 1 * (β * 1) := by
                  have : 0 ≤ ((K : ℝ) - 1) * η := by
                    have : (1 : ℝ) ≤ K := by exact_mod_cast hK1
                    nlinarith
                  gcongr
              _ = β := by ring
          nlinarith
  -- conclude
  rw [gibbs_apply]
  calc Z⁻¹ * ∫⁻ θ in {θ | ¬ S θ ≤ 2 * η * N}, g θ ∂μ
      ≤ Z⁻¹ * ENNReal.ofReal (β * (Real.exp (-ε * (η * N)) * Vη)) :=
        mul_le_mul_right (hbad.trans (ENNReal.ofReal_le_ofReal hsum)) _
    _ ≤ Z⁻¹ * (ENNReal.ofReal β * Z) := by
        rw [ENNReal.ofReal_mul hβ.le]; exact mul_le_mul_right (mul_le_mul_right hZlow _) _
    _ = ENNReal.ofReal β := by
        rw [mul_comm (ENNReal.ofReal β), ← mul_assoc, ENNReal.inv_mul_cancel hZ0 hZtop, one_mul]

end SparseMean
