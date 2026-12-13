import Solutions.SBMFiniteWalk

set_option autoImplicit false

open scoped BigOperators
open SBM1694FiniteWalk

namespace PurePrivacy1694.SBMPartial.Mixing

variable {S : Type*} [Fintype S]

/-- Detailed balance for a finite kernel. -/
def Reversible (P : S → PMF S) (π : PMF S) : Prop :=
  ∀ x y, mass π x * mass (P x) y = mass π y * mass (P y) x

/-- Holding at the current state has probability at least one half. -/
def Lazy (P : S → PMF S) : Prop :=
  ∀ x, 1 / 2 ≤ mass (P x) x

noncomputable def act (P : S → PMF S) (f : S → ℝ) (x : S) : ℝ :=
  ∑ y, mass (P x) y * f y

noncomputable def mean (π : PMF S) (f : S → ℝ) : ℝ :=
  ∑ x, mass π x * f x

noncomputable def normSq (π : PMF S) (f : S → ℝ) : ℝ :=
  ∑ x, mass π x * f x ^ 2

noncomputable def form (P : S → PMF S) (π : PMF S) (f g : S → ℝ) : ℝ :=
  ∑ x, ∑ y, mass π x * mass (P x) y * (f x * g y)

/-- A Dirichlet form lower bound on the mean-zero subspace. -/
def HasGap (P : S → PMF S) (π : PMF S) (gap : ℝ) : Prop :=
  ∀ f, mean π f = 0 → gap * normSq π f ≤ normSq π f - form P π f f

private theorem normSq_nonneg (π : PMF S) (f : S → ℝ) : 0 ≤ normSq π f :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (mass_nonneg _ _) (sq_nonneg _))

private theorem stationary {P : S → PMF S} {π : PMF S} (hP : Reversible P π)
    (y : S) : ∑ x, mass π x * mass (P x) y = mass π y := by
  simp_rw [hP _ y]
  rw [← Finset.mul_sum, mass_sum, mul_one]

theorem mean_act {P : S → PMF S} {π : PMF S} (hP : Reversible P π)
    (f : S → ℝ) : mean π (act P f) = mean π f := by
  simp only [mean, act, Finset.mul_sum]
  simp_rw [← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, stationary hP]

private theorem form_swap {P : S → PMF S} {π : PMF S} (hP : Reversible P π)
    (f g : S → ℝ) : form P π f g = form P π g f := by
  unfold form
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  rw [hP x y, mul_comm (f x) (g y)]

private theorem form_apply_left (P : S → PMF S) (π : PMF S) (f g : S → ℝ) :
    form P π f g = ∑ x, mass π x * f x * act P g x := by
  unfold form act
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

private theorem form_nonneg {P : S → PMF S} {π : PMF S}
    (hP : Reversible P π) (hL : Lazy P) (f : S → ℝ) :
    0 ≤ form P π f f := by
  classical
  let w : S → S → ℝ :=
    fun x y => mass π x * mass (P x) y - if x = y then mass π x / 2 else 0
  have hw (x y : S) : 0 ≤ w x y := by
    by_cases h : x = y
    · subst y
      simpa [w, sub_nonneg, mul_comm (mass π x), div_eq_mul_inv] using
        (mul_le_mul_of_nonneg_left (hL x) (mass_nonneg π x))
    · simp [w, h, mul_nonneg (mass_nonneg _ _) (mass_nonneg _ _)]
  have hrow (x : S) : ∑ y, w x y = mass π x / 2 := by
    simp only [w, Finset.sum_sub_distrib, ← Finset.mul_sum, mass_sum, mul_one]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ x)]
    ring
  have hsym (x y : S) : w x y = w y x := by
    by_cases h : x = y
    · subst y
      rfl
    · simp only [w, h, Ne.symm h, if_false, sub_zero]
      exact hP x y
  have hcol (y : S) : ∑ x, w x y = mass π y / 2 := by
    calc
      (∑ x, w x y) = ∑ x, w y x := Finset.sum_congr rfl (fun x _ => hsym x y)
      _ = _ := hrow y
  have hdiag (x : S) : ∑ y, (if x = y then mass π x / 2 else 0) * (f x * f y) =
      (mass π x / 2) * f x ^ 2 := by
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ x), pow_two]
  have hcross :
      (∑ x, ∑ y, w x y * (f x * f y)) = form P π f f - normSq π f / 2 := by
    unfold form normSq
    simp only [w, sub_mul, Finset.sum_sub_distrib, hdiag, Finset.sum_div]
    simp only [div_mul_eq_mul_div]
  have hleft : (∑ x, ∑ y, w x y * f x ^ 2) = normSq π f / 2 := by
    simp_rw [← Finset.sum_mul, hrow, div_mul_eq_mul_div, ← Finset.sum_div]
    rfl
  have hright : (∑ x, ∑ y, w x y * f y ^ 2) = normSq π f / 2 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hcol, div_mul_eq_mul_div, ← Finset.sum_div]
    rfl
  have hidentity :
      (∑ x, ∑ y, w x y * (f x + f y) ^ 2) = 2 * form P π f f := by
    simp only [add_sq, mul_add, Finset.sum_add_distrib]
    have hmid :
        (∑ x, ∑ y, w x y * (2 * f x * f y)) =
          2 * (∑ x, ∑ y, w x y * (f x * f y)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    rw [hleft, hright, hmid, hcross]
    ring
  have hn : 0 ≤ ∑ x, ∑ y, w x y * (f x + f y) ^ 2 :=
    Finset.sum_nonneg (fun x _ => Finset.sum_nonneg
      (fun y _ => mul_nonneg (hw x y) (sq_nonneg _)))
  linarith

private theorem form_cauchy {P : S → PMF S} {π : PMF S}
    (hP : Reversible P π) (hL : Lazy P) (f g : S → ℝ) :
    form P π f g ^ 2 ≤ form P π f f * form P π g g := by
  have hquad (t : ℝ) :
      form P π (fun x => t * f x + g x) (fun x => t * f x + g x) =
        form P π f f * (t * t) + (2 * form P π f g) * t + form P π g g := by
    have hexpand :
        form P π (fun x => t * f x + g x) (fun x => t * f x + g x) =
          form P π f f * (t * t) + form P π f g * t +
          form P π g f * t + form P π g g := by
      unfold form
      simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    rw [hexpand, form_swap hP g f]
    ring
  have hq (t : ℝ) : 0 ≤
      form P π f f * (t * t) + (2 * form P π f g) * t + form P π g g := by
    rw [← hquad]
    exact form_nonneg hP hL _
  have hdisc := discrim_le_zero hq
  unfold discrim at hdisc
  nlinarith only [hdisc]

/-- A reversible lazy step contracts the squared mean-zero norm by
the square of one minus the Dirichlet gap. -/
theorem normSq_act_le {P : S → PMF S} {π : PMF S} {gap : ℝ}
    (hP : Reversible P π) (hL : Lazy P) (hgap : HasGap P π gap) (hgap1 : gap ≤ 1)
    (f : S → ℝ) (hf : mean π f = 0) :
    normSq π (act P f) ≤ (1 - gap) ^ 2 * normSq π f := by
  let g := act P f
  have hg : mean π g = 0 := (mean_act hP f).trans hf
  have hbound (u : S → ℝ) (hu : mean π u = 0) :
      form P π u u ≤ (1 - gap) * normSq π u := by
    linarith only [hgap u hu]
  have hfg : form P π g f = normSq π g := by
    rw [form_apply_left]
    unfold normSq
    apply Finset.sum_congr rfl
    intro x _
    change mass π x * g x * g x = mass π x * g x ^ 2
    ring
  have hC := form_cauchy hP hL g f
  rw [hfg] at hC
  have hp : 0 ≤ (1 - gap) * normSq π g :=
    mul_nonneg (sub_nonneg.mpr hgap1) (normSq_nonneg π g)
  have hb : form P π g g * form P π f f ≤
      ((1 - gap) * normSq π g) * ((1 - gap) * normSq π f) :=
    mul_le_mul (hbound g hg) (hbound f hf) (form_nonneg hP hL f) hp
  by_cases hzero : normSq π g = 0
  · rw [show act P f = g from rfl, hzero]
    exact mul_nonneg (sq_nonneg _) (normSq_nonneg π f)
  · have hpos := lt_of_le_of_ne (normSq_nonneg π g) (Ne.symm hzero)
    apply le_of_mul_le_mul_left _ hpos
    calc
      normSq π g * normSq π g = normSq π g ^ 2 := (pow_two _).symm
      _ ≤ ((1 - gap) * normSq π g) * ((1 - gap) * normSq π f) := hC.trans hb
      _ = normSq π g * ((1 - gap) ^ 2 * normSq π f) := by ring


/-- The centered density of the current law with respect to the invariant law. -/
noncomputable def centeredDensity (π p : PMF S) (x : S) : ℝ :=
  mass p x / mass π x - 1

omit [Fintype S] in
private theorem mass_mul_centeredDensity (π p : PMF S) (hπ : ∀ x, 0 < mass π x)
    (x : S) : mass π x * centeredDensity π p x = mass p x - mass π x := by
  unfold centeredDensity
  field_simp [(hπ x).ne']

private theorem mean_centeredDensity (π p : PMF S) (hπ : ∀ x, 0 < mass π x) :
    mean π (centeredDensity π p) = 0 := by
  simp only [mean, mass_mul_centeredDensity π p hπ, Finset.sum_sub_distrib, mass_sum, sub_self]

private theorem centeredDensity_bind {P : S → PMF S} {π : PMF S} (hP : Reversible P π)
    (p : PMF S) (hπ : ∀ x, 0 < mass π x) :
    centeredDensity π (p.bind P) = act P (centeredDensity π p) := by
  funext y
  apply mul_left_cancel₀ (hπ y).ne'
  rw [mass_mul_centeredDensity π _ hπ, mass_bind]
  calc
    (∑ x, mass p x * mass (P x) y) - mass π y =
        ∑ x, (mass p x - mass π x) * mass (P x) y := by
      simp only [sub_mul, Finset.sum_sub_distrib, stationary hP]
    _ = mass π y * act P (centeredDensity π p) y := by
      unfold act
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [← mass_mul_centeredDensity π p hπ x, mul_right_comm, hP x y, mul_assoc]

private theorem normSq_centeredDensity_pure (π : PMF S) (s : S)
    (hπ : ∀ x, 0 < mass π x) :
    normSq π (centeredDensity π (PMF.pure s)) = (mass π s)⁻¹ - 1 := by
  classical
  unfold normSq
  have hstep (x : S) :
      mass π x * centeredDensity π (PMF.pure s) x ^ 2 =
      mass π x + (if x = s then (mass π s)⁻¹ - 2 else 0) := by
    by_cases hx : x = s
    · subst x
      simp only [centeredDensity, mass, PMF.pure_apply, if_true, ENNReal.toReal_one]
      change mass π s * (1 / mass π s - 1) ^ 2 = mass π s + ((mass π s)⁻¹ - 2)
      field_simp [(hπ s).ne']
      ring
    · simp [centeredDensity, mass, PMF.pure_apply, hx]
  simp_rw [hstep, Finset.sum_add_distrib, mass_sum]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ s)]
  ring

private theorem tv_le_sqrt_normSq (π p : PMF S) (hπ : ∀ x, 0 < mass π x) :
    totalVariation p π ≤ Real.sqrt (normSq π (centeredDensity π p)) / 2 := by
  let f := centeredDensity π p
  have hterm (x : S) : |mass p x - mass π x| =
      Real.sqrt (mass π x) * Real.sqrt (mass π x * f x ^ 2) := by
    rw [← mass_mul_centeredDensity π p hπ x, abs_mul, abs_of_nonneg (mass_nonneg π x)]
    change mass π x * |f x| = _
    rw [Real.sqrt_mul (mass_nonneg π x), ← mul_assoc, Real.mul_self_sqrt (mass_nonneg π x),
      Real.sqrt_sq_eq_abs]
  have hcs := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset S)
    (fun x => mass_nonneg π x) (fun x => mul_nonneg (mass_nonneg π x) (sq_nonneg (f x)))
  rw [mass_sum, Real.sqrt_one, one_mul] at hcs
  unfold totalVariation
  simp_rw [hterm]
  exact div_le_div_of_nonneg_right hcs (by norm_num)

omit [Fintype S] in
private theorem walkLaw_succ_bind (P : S → PMF S) (t : ℕ) (s : S) :
    walkLaw P (t + 1) s = (walkLaw P t s).bind P := by
  induction t generalizing s with
  | zero => simp [walkLaw, PMF.pure_bind, PMF.bind_pure]
  | succ t ih =>
      rw [walkLaw, walkLaw, PMF.bind_bind]
      congr 1
      funext x
      exact ih x

/-- Total-variation mixing from a point mass with the exact exponential rate
given by the Dirichlet gap, for the walk law used by the tape sampler. -/
theorem totalVariation_walkLaw_le {P : S → PMF S} {π : PMF S} {gap : ℝ}
    (hP : Reversible P π) (hL : Lazy P) (hgap : HasGap P π gap) (hgap1 : gap ≤ 1)
    (hπ : ∀ x, 0 < mass π x) (s : S) (t : ℕ) :
    totalVariation (walkLaw P t s) π ≤
      (1 / 2) * Real.sqrt ((mass π s)⁻¹ - 1) * Real.exp (-gap * t) := by
  have hdecay :
      normSq π (centeredDensity π (walkLaw P t s)) ≤
        ((1 - gap) ^ 2) ^ t * ((mass π s)⁻¹ - 1) := by
    induction t with
    | zero => simp [walkLaw, normSq_centeredDensity_pure π s hπ]
    | succ t ih =>
        rw [walkLaw_succ_bind, centeredDensity_bind hP _ hπ]
        exact (normSq_act_le hP hL hgap hgap1
          _ (mean_centeredDensity π _ hπ)).trans (by
            rw [pow_succ' ((1 - gap) ^ 2) t, mul_assoc]
            exact mul_le_mul_of_nonneg_left ih (sq_nonneg _))
  have hnon : 0 ≤ 1 - gap := sub_nonneg.mpr hgap1
  have hp : (1 - gap) ^ t ≤ Real.exp (-gap * t) := by
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hnon (by linarith [Real.add_one_le_exp (-gap)]) t
  calc
    _ ≤ Real.sqrt (normSq π (centeredDensity π (walkLaw P t s))) / 2 :=
      tv_le_sqrt_normSq π _ hπ
    _ ≤ Real.sqrt (((1 - gap) ^ 2) ^ t * ((mass π s)⁻¹ - 1)) / 2 :=
      div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hdecay) (by norm_num)
    _ = (1 / 2) * Real.sqrt ((mass π s)⁻¹ - 1) * (1 - gap) ^ t := by
      rw [← pow_mul, mul_comm 2 t, pow_mul, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (pow_nonneg hnon _)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

end PurePrivacy1694.SBMPartial.Mixing
