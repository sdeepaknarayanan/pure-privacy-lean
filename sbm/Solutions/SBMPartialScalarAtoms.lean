import Solutions.SBMPartialScalarLaw
import Solutions.SBMPartialLaplaceEval

set_option autoImplicit false

open MeasureTheory Set

namespace PurePrivacy1694.SBMPartial.Scalar

/-- The upper midpoint of the cell around index `i`. -/
noncomputable def cut (J i : ℕ) : ℝ := ((i : ℝ) + 1 / 2) / J

private theorem below_cut_preimage {N J i : ℕ} (hJ : 0 < J) (hi : i < N * J) :
    round N J ⁻¹' {j : Fin (N * J + 1) | j.val ≤ i} = Iic (cut J i) := by
  ext x
  exact round_le_iff hJ hi x

private theorem singleton_first {N J : ℕ} {j : Fin (N * J + 1)} (hj : j.val = 0) :
    ({j} : Set (Fin (N * J + 1))) = {i | i.val ≤ 0} := by
  ext i
  simp only [mem_singleton_iff, mem_ofPred_eq, Nat.le_zero]
  exact ⟨fun h => h ▸ hj, fun h => Fin.ext (h.trans hj.symm)⟩

private theorem singleton_last {N J : ℕ} {j : Fin (N * J + 1)}
    (hj : j.val = N * J) (hn : 0 < N * J) :
    ({j} : Set (Fin (N * J + 1))) = {i | i.val ≤ N * J - 1}ᶜ := by
  ext i
  simp only [mem_singleton_iff, mem_compl_iff, mem_ofPred_eq]
  have hi := i.isLt
  exact ⟨fun h => by subst i; omega, fun h => Fin.ext (by omega)⟩

private theorem singleton_middle {N J : ℕ} {j : Fin (N * J + 1)} (hj : 0 < j.val) :
    ({j} : Set (Fin (N * J + 1))) = {i | i.val ≤ j.val} \ {i | i.val ≤ j.val - 1} := by
  ext i
  simp only [mem_singleton_iff, mem_sdiff, mem_ofPred_eq]
  exact ⟨fun h => by subst i; omega, fun h => Fin.ext (by omega)⟩

/-- The exact cumulative-distribution formulas used to compute scalar atom
intervals. The first and last atoms include the two clamping tails. -/
theorem roundedAtom_formula {N J : ℕ} (hN : 0 < N) (hJ : 0 < J)
    {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) (j : Fin (N * J + 1)) :
    (roundedLaw N J ρ t hρ : Measure (Fin (N * J + 1))).real {j} =
      if j.val = 0 then Laplace.cdfAt ρ (cut J 0 - t)
      else if j.val = N * J then 1 - Laplace.cdfAt ρ (cut J (N * J - 1) - t)
      else Laplace.cdfAt ρ (cut J j.val - t) - Laplace.cdfAt ρ (cut J (j.val - 1) - t) := by
  let μ := (roundedLaw N J ρ t hρ : Measure (Fin (N * J + 1)))
  have hc := mul_pos hN hJ
  have hadd {i : ℕ} (hi : i < N * J) :
      μ.real {q | q.val ≤ i} = Laplace.cdfAt ρ (cut J i - t) :=
    (roundedLaw_cdf hJ hi hρ t).trans (Laplace.cdfAt_eq_measure hρ t _).symm
  change μ.real {j} = _
  by_cases hj0 : j.val = 0
  · rw [if_pos hj0, singleton_first hj0, hadd hc]
  by_cases hjn : j.val = N * J
  · rw [if_neg hj0, if_pos hjn, singleton_last hjn hc]
    have hcompl := measureReal_add_measureReal_compl (μ := μ)
      (s := {i | i.val ≤ N * J - 1}) MeasurableSet.of_discrete
    rw [hadd (by omega : N * J - 1 < N * J)] at hcompl
    have hμ : μ.real univ = 1 := by simp [μ, measureReal_def]
    linarith only [hcompl, hμ]
  · have hj : 0 < j.val := by omega
    have hjm : j.val < N * J := by have := j.isLt; omega
    have hsub : {i : Fin (N * J + 1) | i.val ≤ j.val - 1} ⊆ {i | i.val ≤ j.val} := by
      intro i hi
      exact (show i.val ≤ j.val - 1 from hi).trans (Nat.sub_le _ _)
    rw [if_neg hj0, if_neg hjn, singleton_middle hj,
      measureReal_sdiff hsub MeasurableSet.of_discrete]
    rw [hadd hjm, hadd (by omega : j.val - 1 < N * J)]


private theorem interval_mass_lower {ρ t : ℝ} (hρ : 0 < ρ) {N : ℕ}
    (ht : t ∈ Icc 0 (N : ℝ)) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ N) (hab : a ≤ b) :
    (ρ / 2) * Real.exp (-ρ * ((N : ℝ) + 1)) * (b - a) ≤
      (Laplace.law ρ t).real (Ioc a b) := by
  have hprob := Laplace.isProbability ρ t hρ
  let c := (ρ / 2) * Real.exp (-ρ * ((N : ℝ) + 1))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hle : ENNReal.ofReal (c * (b - a)) ≤ Laplace.law ρ t (Ioc a b) := by
    rw [Laplace.law, withDensity_apply _ measurableSet_Ioc]
    have hp : (∫⁻ _ in Ioc a b, ENNReal.ofReal c) ≤
        ∫⁻ x in Ioc a b, ENNReal.ofReal (Laplace.density ρ t x) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      apply ENNReal.ofReal_le_ofReal
      have hx0 := ha.trans hx.1.le
      have hxN := hx.2.trans hb
      have hnorm : |x - t| ≤ (N : ℝ) + 1 := by
        apply abs_le.mpr
        constructor <;> linarith only [ht.1, ht.2, hx0, hxN]
      unfold c Laplace.density
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hnorm (neg_nonpos.mpr hρ.le)))
        (by positivity)
    rwa [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, ← ENNReal.ofReal_mul hc] at hp
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hle
  rw [ENNReal.toReal_ofReal (mul_nonneg hc (sub_nonneg.mpr hab))] at hreal
  exact hreal

/-- The public lower bound on every rounded scalar atom, including endpoints.
The paper's assumption `ρ/J ≤ 1/4` is stronger than the `ρ ≤ J` used here. -/
theorem roundedAtom_floor {N J : ℕ} (hN : 0 < N) (hJ : 0 < J)
    {ρ : ℝ} (hρ : 0 < ρ) (hρJ : ρ ≤ J) {t : ℝ} (ht : t ∈ Icc 0 (N : ℝ))
    (j : Fin (N * J + 1)) :
    (ρ / (2 * (J : ℝ))) * Real.exp (-ρ * ((N : ℝ) + 1)) ≤
      (roundedLaw N J ρ t hρ : Measure (Fin (N * J + 1))).real {j} := by
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have hc := mul_pos hN hJ
  have hprob := Laplace.isProbability ρ t hρ
  have he :
      (ρ / (2 * (J : ℝ))) * Real.exp (-ρ * ((N : ℝ) + 1)) ≤
        (1 / 2) * Real.exp (-ρ * (N : ℝ)) := by
    apply mul_le_mul _ _ (Real.exp_pos _).le (by norm_num)
    · apply (div_le_iff₀ (by positivity)).mpr
      linarith only [hρJ]
    · apply Real.exp_le_exp.mpr
      nlinarith only [hρ]
  rw [roundedLaw_real_apply]
  by_cases h0 : j.val = 0
  · rw [singleton_first h0, below_cut_preimage hJ hc]
    have hcut : 0 ≤ cut J 0 := by unfold cut; positivity
    have hmass : (Laplace.law ρ t).real (Iic 0) =
        (1 / 2) * Real.exp (ρ * (0 - t)) := by
      rw [measureReal_def, Laplace.lower_mass hρ ht.1, ENNReal.toReal_ofReal (by positivity)]
    refine he.trans ?_
    calc
      _ ≤ (Laplace.law ρ t).real (Iic 0) := by
        rw [hmass]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_left ht.2 hρ.le
        linarith only [h]
      _ ≤ _ := measureReal_mono (Iic_subset_Iic.mpr hcut)
  by_cases hlast : j.val = N * J
  · rw [singleton_last hlast hc, preimage_compl,
      below_cut_preimage hJ (by omega : N * J - 1 < N * J), compl_Iic]
    have hcut : cut J (N * J - 1) ≤ N := by
      unfold cut
      apply (div_le_iff₀ hJR).mpr
      rw [Nat.cast_sub (by omega : 1 ≤ N * J)]
      push_cast
      linarith
    have hmass : (Laplace.law ρ t).real (Ioi (N : ℝ)) =
        (1 / 2) * Real.exp (-ρ * ((N : ℝ) - t)) := by
      rw [measureReal_def, Laplace.upper_mass hρ ht.2, ENNReal.toReal_ofReal (by positivity)]
    refine he.trans ?_
    calc
      _ ≤ (Laplace.law ρ t).real (Ioi (N : ℝ)) := by
        rw [hmass]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.mpr
        have h := mul_nonneg hρ.le ht.1
        nlinarith only [h]
      _ ≤ _ := measureReal_mono (Ioi_subset_Ioi hcut)
  · have hj : 0 < j.val := by omega
    have hjm : j.val < N * J := by have := j.isLt; omega
    have hle : cut J j.val ≤ N := by
      unfold cut
      apply (div_le_iff₀ hJR).mpr
      have h' : (j.val : ℝ) + 1 ≤ (N : ℝ) * J := by exact_mod_cast (Nat.succ_le_of_lt hjm)
      linarith only [h']
    have hwidth : cut J j.val - cut J (j.val - 1) = 1 / (J : ℝ) := by
      unfold cut
      rw [Nat.cast_sub (by omega : 1 ≤ j.val), Nat.cast_one]
      ring
    have hmono : cut J (j.val - 1) ≤ cut J j.val := by
      have h := (show 0 ≤ (1 : ℝ) / J by positivity)
      linarith only [hwidth, h]
    rw [singleton_middle hj, preimage_sdiff, below_cut_preimage hJ hjm,
      below_cut_preimage hJ (by omega : j.val - 1 < N * J), Iic_sdiff_Iic]
    have h := interval_mass_lower hρ ht (by unfold cut; positivity) hle hmono
    rw [hwidth] at h
    convert h using 1
    ring

end PurePrivacy1694.SBMPartial.Scalar
