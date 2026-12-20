import Solutions.KSMainStatement

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped BigOperators
open PurePrivacy1694.KSMain

namespace PurePrivacy1694.KSCert

variable {n : ℕ}

/-!
# Comparing expectations under two stochastic block models

`sbm_integral_sub_le` is the hybrid argument for products of Bernoulli measures:
the parameters are switched one coordinate at a time. `sum_abs_edgeProb_sub_le`
bounds the total change of the edge probabilities when few labels change.
Nothing is assumed.
-/

/-! ## Products of Bernoulli measures -/

/-- Splitting off the first coordinate of a product of Bernoulli measures. -/
private theorem integral_pi_bernoulli_succ {N : ℕ} (p : Fin (N + 1) → unitInterval)
    (f : (Fin (N + 1) → Bool) → ℝ) :
    ∫ ω, f ω ∂(Measure.pi fun i => bernoulliMeasure true false (p i)) =
      (1 - (p 0 : ℝ)) *
          (∫ ω, f (Fin.cons false ω)
            ∂(Measure.pi fun i : Fin N => bernoulliMeasure true false (p i.succ))) +
        (p 0 : ℝ) *
          (∫ ω, f (Fin.cons true ω)
            ∂(Measure.pi fun i : Fin N => bernoulliMeasure true false (p i.succ))) := by
  calc
    _ = ∫ ω : Bool × (Fin N → Bool), f (Fin.cons ω.1 ω.2)
        ∂((bernoulliMeasure true false (p 0)).prod
          (Measure.pi fun i => bernoulliMeasure true false (p i.succ))) := by
      rw [← ((measurePreserving_piFinSuccAbove
        (fun i => bernoulliMeasure true false (p i)) 0).symm).integral_comp']
      simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.insertNth_zero, Fin.zero_succAbove, Equiv.coe_fn_mk, cast_eq]
    _ = _ := by
      rw [integral_prod _ (Integrable.of_finite), integral_bernoulliMeasure]
      simp only [smul_eq_mul]
      ring

/-- The hybrid bound for a product of Bernoulli measures indexed by `Fin N`. -/
private theorem fin_pi_bernoulli_integral_sub_le {N : ℕ} (p q : Fin N → unitInterval)
    (f : (Fin N → Bool) → ℝ) {c : ℝ}
    (hf : ∀ (i : Fin N) (ω ω' : Fin N → Bool), (∀ j, j ≠ i → ω j = ω' j) → |f ω - f ω'| ≤ c) :
    |(∫ ω, f ω ∂(Measure.pi fun i => bernoulliMeasure true false (p i))) -
        ∫ ω, f ω ∂(Measure.pi fun i => bernoulliMeasure true false (q i))| ≤
      c * ∑ i, |(p i : ℝ) - (q i : ℝ)| := by
  induction N with
  | zero =>
    have hpq : p = q := funext fun i => i.elim0
    subst hpq
    simp
  | succ N ih =>
    have hrestrict : ∀ b : Bool, ∀ (i : Fin N) (ω ω' : Fin N → Bool),
        (∀ j, j ≠ i → ω j = ω' j) →
          |f (Fin.cons b ω) - f (Fin.cons b ω')| ≤ c := by
      intro b i ω ω' h
      refine hf i.succ (Fin.cons b ω) (Fin.cons b ω') fun j => ?_
      refine Fin.cases ?_ (fun k => ?_) j
      · intro _
        simp
      · intro hj
        simp only [Fin.cons_succ]
        exact h k fun hk => hj (congrArg Fin.succ hk)
    have h0 := ih (fun i => p i.succ) (fun i => q i.succ) (fun ω => f (Fin.cons false ω))
      (hrestrict false)
    have h1 := ih (fun i => p i.succ) (fun i => q i.succ) (fun ω => f (Fin.cons true ω))
      (hrestrict true)
    have hmean :
        |(∫ ω, f (Fin.cons true ω)
            ∂(Measure.pi fun i : Fin N => bernoulliMeasure true false (q i.succ))) -
          ∫ ω, f (Fin.cons false ω)
            ∂(Measure.pi fun i : Fin N => bernoulliMeasure true false (q i.succ))| ≤ c := by
      rw [← integral_sub (Integrable.of_finite) (Integrable.of_finite)]
      refine abs_integral_le_integral_abs.trans ?_
      calc
        _ ≤ ∫ _ω, c ∂(Measure.pi fun i : Fin N => bernoulliMeasure true false (q i.succ)) := by
          refine integral_mono (Integrable.of_finite) (Integrable.of_finite) fun ω => ?_
          refine hf 0 (Fin.cons true ω) (Fin.cons false ω) fun j hj => ?_
          exact Fin.cases (fun h => False.elim (h rfl)) (fun _ _ => rfl) j hj
        _ = c := by simp
    rw [integral_pi_bernoulli_succ p f, integral_pi_bernoulli_succ q f, Fin.sum_univ_succ]
    generalize (∫ ω, f (Fin.cons false ω)
      ∂(Measure.pi fun i : Fin N => bernoulliMeasure true false (p i.succ))) = A0p at h0 ⊢
    generalize (∫ ω, f (Fin.cons true ω)
      ∂(Measure.pi fun i : Fin N => bernoulliMeasure true false (p i.succ))) = A1p at h1 ⊢
    generalize (∫ ω, f (Fin.cons false ω)
      ∂(Measure.pi fun i : Fin N => bernoulliMeasure true false (q i.succ))) = A0q
      at h0 hmean ⊢
    generalize (∫ ω, f (Fin.cons true ω)
      ∂(Measure.pi fun i : Fin N => bernoulliMeasure true false (q i.succ))) = A1q
      at h1 hmean ⊢
    generalize (∑ i : Fin N, |((p i.succ : unitInterval) : ℝ) - (q i.succ : ℝ)|) = S at h0 h1 ⊢
    have hp0 : (0 : ℝ) ≤ p 0 := (p 0).property.1
    have hp1 : (0 : ℝ) ≤ 1 - p 0 := sub_nonneg.mpr (p 0).property.2
    have hsplit : (1 - (p 0 : ℝ)) * A0p + (p 0 : ℝ) * A1p -
        ((1 - (q 0 : ℝ)) * A0q + (q 0 : ℝ) * A1q) =
        (1 - (p 0 : ℝ)) * (A0p - A0q) + (p 0 : ℝ) * (A1p - A1q) +
          ((p 0 : ℝ) - (q 0 : ℝ)) * (A1q - A0q) := by ring
    rw [hsplit]
    calc
      _ ≤ |(1 - (p 0 : ℝ)) * (A0p - A0q)| + |(p 0 : ℝ) * (A1p - A1q)| +
          |((p 0 : ℝ) - (q 0 : ℝ)) * (A1q - A0q)| := abs_add_three _ _ _
      _ = (1 - (p 0 : ℝ)) * |A0p - A0q| + (p 0 : ℝ) * |A1p - A1q| +
          |(p 0 : ℝ) - (q 0 : ℝ)| * |A1q - A0q| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hp1, abs_of_nonneg hp0]
      _ ≤ (1 - (p 0 : ℝ)) * (c * S) + (p 0 : ℝ) * (c * S) +
          |(p 0 : ℝ) - (q 0 : ℝ)| * c := by
        gcongr
      _ = c * (|(p 0 : ℝ) - (q 0 : ℝ)| + S) := by ring

/-- Expectations of a function with coordinate sensitivity `c` under two products of
Bernoulli measures differ by at most `c` times the total change of the parameters. -/
theorem pi_bernoulli_integral_sub_le {ι : Type*} [Fintype ι] (p q : ι → unitInterval)
    (f : (ι → Bool) → ℝ) {c : ℝ}
    (hf : ∀ (i : ι) (ω ω' : ι → Bool), (∀ j, j ≠ i → ω j = ω' j) → |f ω - f ω'| ≤ c) :
    |(∫ ω, f ω ∂(Measure.pi fun i => bernoulliMeasure true false (p i))) -
        ∫ ω, f ω ∂(Measure.pi fun i => bernoulliMeasure true false (q i))| ≤
      c * ∑ i, |(p i : ℝ) - (q i : ℝ)| := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hp := (measurePreserving_piCongrLeft (α := fun _ : ι => Bool)
    (μ := fun i => bernoulliMeasure true false (p i)) e).integral_comp' f
  have hq := (measurePreserving_piCongrLeft (α := fun _ : ι => Bool)
    (μ := fun i => bernoulliMeasure true false (q i)) e).integral_comp' f
  rw [← hp, ← hq, ← Equiv.sum_comp e fun i => |(p i : ℝ) - (q i : ℝ)|]
  refine fin_pi_bernoulli_integral_sub_le (fun i => p (e i)) (fun i => q (e i))
    (fun ω => f (MeasurableEquiv.piCongrLeft (fun _ : ι => Bool) e ω)) ?_
  intro i ω ω' h
  refine hf (e i) _ _ fun j hj => ?_
  obtain ⟨j', rfl⟩ := e.surjective j
  rw [MeasurableEquiv.piCongrLeft_apply_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  exact h j' fun hj' => hj (congrArg e hj')

/-! ## The stochastic block model -/

/-- Expectations of a function with edge sensitivity `c` under two SBMs differ
by at most `c` times the total change of the edge probabilities. -/
theorem sbm_integral_sub_le (d γ : ℝ) (x y : Label n) (f : Graph n → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ G G' : Graph n, EdgeAdjacent G G' → |f G - f G'| ≤ c) :
    |(∫ G, f G ∂sbmMeasure d γ x) - ∫ G, f G ∂sbmMeasure d γ y| ≤
      c * ∑ e : Edge n, |(edgeProb d γ x e : ℝ) - (edgeProb d γ y e : ℝ)| := by
  unfold sbmMeasure
  refine pi_bernoulli_integral_sub_le _ _ f fun e G G' h => ?_
  by_cases hG : G e = G' e
  · have hGG' : G = G' := funext fun e' => by
      by_cases he : e' = e
      · rw [he]
        exact hG
      · exact h e' he
    rw [hGG']
    simpa using hc
  · exact hf G G' ⟨e, hG, h⟩

/-! ## Total change of the edge probabilities -/

private theorem abs_sign_mul_sub_le (a b a' b' : Bool) :
    |sign a * sign b - sign a' * sign b'| ≤ |sign a - sign a'| + |sign b - sign b'| := by
  cases a <;> cases b <;> cases a' <;> cases b' <;> norm_num [sign]

private theorem abs_sign_sub (a b : Bool) :
    |sign a - sign b| = if a ≠ b then 2 else 0 := by
  cases a <;> cases b <;> norm_num [sign]

/-- One edge probability changes by at most `d γ / n` times the change of the two end signs. -/
private theorem abs_edgeProb_sub_le (hn : 0 < n) {d γ : ℝ} (hd : 0 ≤ d) (hγ : 0 ≤ γ)
    (x y : Label n) (e : Edge n) :
    |(edgeProb d γ x e : ℝ) - (edgeProb d γ y e : ℝ)| ≤
      d * γ / n * (|sign (x e.val.1) - sign (y e.val.1)| +
        |sign (x e.val.2) - sign (y e.val.2)|) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcoef : 0 ≤ d * γ / n := by positivity
  change |max 0 (min 1 (d / n * (1 + γ * sign (x e.val.1) * sign (x e.val.2)))) -
      max 0 (min 1 (d / n * (1 + γ * sign (y e.val.1) * sign (y e.val.2))))| ≤ _
  calc
    _ ≤ |min 1 (d / n * (1 + γ * sign (x e.val.1) * sign (x e.val.2))) -
        min 1 (d / n * (1 + γ * sign (y e.val.1) * sign (y e.val.2)))| := by
      rw [max_comm 0, max_comm 0]
      exact abs_max_sub_max_le_abs _ _ _
    _ ≤ |d / n * (1 + γ * sign (x e.val.1) * sign (x e.val.2)) -
        d / n * (1 + γ * sign (y e.val.1) * sign (y e.val.2))| := by
      simpa using abs_min_sub_min_le_max 1
        (d / n * (1 + γ * sign (x e.val.1) * sign (x e.val.2))) 1
        (d / n * (1 + γ * sign (y e.val.1) * sign (y e.val.2)))
    _ = d * γ / n * |sign (x e.val.1) * sign (x e.val.2) -
        sign (y e.val.1) * sign (y e.val.2)| := by
      rw [← abs_of_nonneg hcoef, ← abs_mul]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (abs_sign_mul_sub_le _ _ _ _) hcoef

/-- Summing a vertex weight over both endpoints of every pair counts each vertex
at most `n` times. -/
private theorem sum_edge_endpoints_le (δ : Fin n → ℝ) (hδ : ∀ i, 0 ≤ δ i) :
    ∑ e : Edge n, (δ e.val.1 + δ e.val.2) ≤ n * ∑ i, δ i := by
  have hsub : ∑ e : Edge n, (δ e.val.1 + δ e.val.2) =
      ∑ ij ∈ Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 < ij.2), (δ ij.1 + δ ij.2) :=
    (Finset.sum_subtype (Finset.univ.filter fun ij : Fin n × Fin n => ij.1 < ij.2)
      (by simp) (fun ij => δ ij.1 + δ ij.2)).symm
  rw [hsub, Finset.sum_filter, Fintype.sum_prod_type]
  calc
    ∑ i, ∑ j, (if i < j then δ i + δ j else 0)
        = ∑ i, ∑ j, (if i < j then δ i else 0) + ∑ i, ∑ j, (if i < j then δ j else 0) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    _ = ∑ i, ∑ j, (if i < j then δ i else 0) + ∑ i, ∑ j, (if j < i then δ i else 0) := by
      rw [Finset.sum_comm (f := fun i j => if i < j then δ j else 0)]
    _ = ∑ i, ∑ j, ((if i < j then δ i else 0) + (if j < i then δ i else 0)) := by
      simp only [Finset.sum_add_distrib]
    _ ≤ ∑ i, ∑ _j : Fin n, δ i := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split_ifs with h1 h2
      · exact absurd h2 (lt_asymm h1)
      · simp
      · simp
      · simpa using hδ i
    _ = n * ∑ i, δ i := by
      simp [Finset.mul_sum]

/-- Changing at most `k` labels changes the edge probabilities by at most `2 d γ k` in total. -/
theorem sum_abs_edgeProb_sub_le (hn : 0 < n) {d γ : ℝ} (hd : 0 ≤ d) (hγ : 0 ≤ γ)
    (x y : Label n) (k : ℕ) (hxy : (Finset.univ.filter fun i => x i ≠ y i).card ≤ k) :
    ∑ e : Edge n, |(edgeProb d γ x e : ℝ) - (edgeProb d γ y e : ℝ)| ≤ 2 * d * γ * k := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hδsum : ∑ i, |sign (x i) - sign (y i)| =
      2 * ((Finset.univ.filter fun i => x i ≠ y i).card : ℝ) := by
    simp only [abs_sign_sub]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  calc
    ∑ e : Edge n, |(edgeProb d γ x e : ℝ) - (edgeProb d γ y e : ℝ)|
        ≤ ∑ e : Edge n, d * γ / n * (|sign (x e.val.1) - sign (y e.val.1)| +
            |sign (x e.val.2) - sign (y e.val.2)|) :=
      Finset.sum_le_sum fun e _ => abs_edgeProb_sub_le hn hd hγ x y e
    _ = d * γ / n * ∑ e : Edge n, (|sign (x e.val.1) - sign (y e.val.1)| +
          |sign (x e.val.2) - sign (y e.val.2)|) := by
      rw [Finset.mul_sum]
    _ ≤ d * γ / n * (n * ∑ i, |sign (x i) - sign (y i)|) :=
      mul_le_mul_of_nonneg_left
        (sum_edge_endpoints_le (fun i => |sign (x i) - sign (y i)|) fun i => abs_nonneg _)
        (by positivity)
    _ = 2 * d * γ * ((Finset.univ.filter fun i => x i ≠ y i).card : ℝ) := by
      rw [hδsum]
      field_simp
    _ ≤ 2 * d * γ * k :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hxy) (by positivity)

end PurePrivacy1694.KSCert
