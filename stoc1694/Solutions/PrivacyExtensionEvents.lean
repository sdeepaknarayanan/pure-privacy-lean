import Solutions.PrivacyExtensionScalar

set_option autoImplicit false

namespace PurePrivacy1694

/-- Mixing at a fixed depth preserves the certified privacy comparison. -/
theorem mix_fixed_privacy (R s t u p q ε : ℝ) (hR : 1 ≤ R)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (hε : 0 ≤ ε)
    (hpq : p ≤ Real.exp ε * q) :
    mix R s t u p ≤ Real.exp ε * mix R s t u q := by
  have hw0 := weight_nonneg R s t hR hs ht
  have hw1 := weight_le_one R s t hR
  have he := Real.one_le_exp hε
  have hp := mul_le_mul_of_nonneg_left hpq hw0
  have hu' : (1 - weight R s t) * u ≤
      Real.exp ε * ((1 - weight R s t) * u) := by
    exact le_mul_of_one_le_left (mul_nonneg (sub_nonneg.mpr hw1) hu) he
  unfold mix
  nlinarith

theorem mix_change_le_of_abs_le_one (R s t t' u p : ℝ) (hR : 1 ≤ R)
    (hs : 0 ≤ s) (ht' : 0 ≤ t') (hu : 0 ≤ u)
    (hp : 0 ≤ p) (hpu : p ≤ R * u) (hdepth : |t - t'| ≤ 1) :
    mix R s t u p ≤ Real.exp s * mix R s t' u p := by
  apply (mix_change_le R s t t' u p hR hs hp hpu).trans
  apply mul_le_mul_of_nonneg_right
  · apply Real.exp_le_exp.mpr
    nlinarith
  · exact mix_nonneg R s t' u p hR hs ht' hu hp

/-- Event probabilities of (5.1), before packaging them as probability measures. -/
noncomputable def extendedMass {D : Type*} (cert : D → Prop) (depth p : D → ℝ)
    (R s u : ℝ) (d : D) : ℝ := by
  classical
  exact if cert d then mix R s (depth d) u (p d) else u

/-- All adjacency cases of Lemma 5.1, including both boundary directions.
Source: submitted paper #1694, PDF pp.29–30 (printed pp.28–29).
This event-level lemma does not require discreteness or a density. -/
theorem extendedMass_private {D : Type*} (cert : D → Prop) (adj : D → D → Prop)
    (depth p : D → ℝ) (R s u ε : ℝ)
    (hR : 1 ≤ R) (hs : 0 ≤ s) (hu : 0 ≤ u) (hε : 0 ≤ ε)
    (hdepth0 : ∀ d, 0 ≤ depth d)
    (hout : ∀ d, ¬cert d → depth d = 0)
    (hstable : ∀ d d', adj d d' → |depth d - depth d'| ≤ 1)
    (hp0 : ∀ d, cert d → 0 ≤ p d)
    (hdom : ∀ d, cert d → p d ≤ R * u)
    (hpriv : ∀ d d', cert d → cert d' → adj d d' → p d ≤ Real.exp ε * p d')
    (d d' : D) (hadj : adj d d') :
    extendedMass cert depth p R s u d ≤
      Real.exp (ε + s) * extendedMass cert depth p R s u d' := by
  classical
  have he : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hs' : 1 ≤ Real.exp (ε + s) := Real.one_le_exp (add_nonneg hε hs)
  by_cases hc : cert d <;> by_cases hc' : cert d'
  · simp only [extendedMass, hc, hc', if_true]
    calc
      mix R s (depth d) u (p d) ≤ Real.exp ε * mix R s (depth d) u (p d') :=
        mix_fixed_privacy R s (depth d) u (p d) (p d') ε hR hs (hdepth0 d) hu hε
          (hpriv d d' hc hc' hadj)
      _ ≤ Real.exp ε * (Real.exp s * mix R s (depth d') u (p d')) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact mix_change_le_of_abs_le_one R s (depth d) (depth d') u (p d')
          hR hs (hdepth0 d') hu (hp0 d' hc') (hdom d' hc') (hstable d d' hadj)
      _ = Real.exp (ε + s) * mix R s (depth d') u (p d') := by
        rw [Real.exp_add]; ring
  · simp only [extendedMass, hc, hc', if_true, if_false]
    have hd : |depth d - 0| ≤ 1 := by simpa only [hout d' hc'] using hstable d d' hadj
    have hm := mix_change_le_of_abs_le_one R s (depth d) 0 u (p d)
      hR hs le_rfl hu (hp0 d hc) (hdom d hc) hd
    rw [mix_zero R s u (p d)] at hm
    apply hm.trans
    apply mul_le_mul_of_nonneg_right _ hu
    apply Real.exp_le_exp.mpr
    linarith
  · simp only [extendedMass, hc, hc', if_true, if_false]
    have hd : |0 - depth d'| ≤ 1 := by simpa only [hout d hc] using hstable d d' hadj
    have hm := mix_change_le_of_abs_le_one R s 0 (depth d') u (p d')
      hR hs (hdepth0 d') hu (hp0 d' hc') (hdom d' hc') hd
    rw [mix_zero R s u (p d')] at hm
    apply hm.trans
    apply mul_le_mul_of_nonneg_right
    · apply Real.exp_le_exp.mpr
      linarith
    · exact mix_nonneg R s (depth d') u (p d') hR hs (hdepth0 d') hu (hp0 d' hc')
  · simp only [extendedMass, hc, hc', if_false]
    exact le_mul_of_one_le_left hu hs'

end PurePrivacy1694
