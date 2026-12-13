import Solutions.KSBernstein

/-!
# Independent sparse Bernoulli bounded differences

Source: submitted STOC 2027 paper 1694, “Pure privacy for structured problems
in polynomial time”, Lemma 8.4, printed page 66 (PDF page 67).

The probability law is an actual finite product of Bernoulli measures.  The
proof exposes its coordinates recursively; it assumes neither a martingale
tail estimate nor a concentration conclusion.
-/

open MeasureTheory ProbabilityTheory Finset

namespace KS1694SparseConcentration

noncomputable def law {N : ℕ} (p : Fin N → unitInterval) : Measure (Fin N → Bool) :=
  Measure.pi (fun i => bernoulliMeasure true false (p i))

instance law_probability {N : ℕ} (p : Fin N → unitInterval) : IsProbabilityMeasure (law p) := by
  unfold law
  infer_instance

/-- Changing a single coordinate changes the function by at most `c`. -/
def CoordinateBound {N : ℕ} (f : (Fin N → Bool) → ℝ) (c : ℝ) : Prop :=
  ∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c

theorem integral_succ {N : ℕ} (p : Fin (N + 1) → unitInterval)
    (f : (Fin (N + 1) → Bool) → ℝ) :
    ∫ x, f x ∂law p =
      (1 - (p 0 : ℝ)) * (∫ x, f (Fin.cons false x) ∂law (fun i => p i.succ)) +
      (p 0 : ℝ) * (∫ x, f (Fin.cons true x) ∂law (fun i => p i.succ)) := by
  unfold law
  calc
    _ = ∫ x : Bool × (Fin N → Bool), f (Fin.cons x.1 x.2)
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

theorem coordinateBound_restrict {N : ℕ} {f : (Fin (N + 1) → Bool) → ℝ}
    {c : ℝ} (hf : CoordinateBound f c) (b : Bool) :
    CoordinateBound (fun x => f (Fin.cons b x)) c := by
  intro i x y hxy
  apply hf i.succ (Fin.cons b x) (Fin.cons b y)
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · intro _; simp
  · intro hj
    simp only [Fin.cons_succ]
    exact hxy k (fun h => hj (congrArg Fin.succ h))

/-- Coupling the same unrevealed coordinates bounds the difference of tail means. -/
theorem mean_difference_le {N : ℕ} (p : Fin N → unitInterval)
    {f : (Fin (N + 1) → Bool) → ℝ} {c : ℝ} (hf : CoordinateBound f c) :
    |(∫ x, f (Fin.cons true x) ∂law p) -
      (∫ x, f (Fin.cons false x) ∂law p)| ≤ c := by
  rw [← integral_sub (Integrable.of_finite) (Integrable.of_finite)]
  apply (abs_integral_le_integral_abs).trans
  calc
    _ ≤ ∫ _x, c ∂law p := by
      apply integral_mono (Integrable.of_finite) (Integrable.of_finite)
      intro x
      apply hf 0 (Fin.cons true x) (Fin.cons false x)
      intro j hj
      exact Fin.cases (fun h => False.elim (h rfl)) (fun _ _ => rfl) j hj
    _ = c := by simp

/-- Iterating the two-point MGF bound over an actual product law. -/
theorem centered_mgf_le {N : ℕ} (p : Fin N → unitInterval)
    (f : (Fin N → Bool) → ℝ) {c θ : ℝ} (hf : CoordinateBound f c)
    (hθ : 0 ≤ θ) (hθc : θ * c < 3) :
    (∫ x, Real.exp (θ * ((∫ y, f y ∂law p) - f x)) ∂law p) ≤
      Real.exp ((θ ^ 2 * c ^ 2 / (2 * (1 - θ * c / 3))) * ∑ i, (p i : ℝ)) := by
  induction N with
  | zero =>
    have hfconst : f = fun _ => f (fun i => Fin.elim0 i) := by
      funext x
      congr 1
      exact Subsingleton.elim _ _
    rw [hfconst]
    simp
  | succ N ih =>
    let q : Fin N → unitInterval := fun i => p i.succ
    let f0 : (Fin N → Bool) → ℝ := fun x => f (Fin.cons false x)
    let f1 : (Fin N → Bool) → ℝ := fun x => f (Fin.cons true x)
    let m0 := ∫ x, f0 x ∂law q
    let m1 := ∫ x, f1 x ∂law q
    let m := ∫ x, f x ∂law p
    let B := θ ^ 2 * c ^ 2 / (2 * (1 - θ * c / 3))
    have hm : m = (1 - (p 0 : ℝ)) * m0 + (p 0 : ℝ) * m1 := integral_succ p f
    have h0 := ih q f0 (coordinateBound_restrict hf false)
    have h1 := ih q f1 (coordinateBound_restrict hf true)
    have hmean : |m1 - m0| ≤ c := mean_difference_le q hf
    have hcoin := KS1694Bernstein.bernoulli_mgf_le (p 0).property hmean hθ hθc
    have hsplit0 :
        (∫ x, Real.exp (θ * (m - f0 x)) ∂law q) =
          Real.exp (θ * (p 0 : ℝ) * (m1 - m0)) *
            (∫ x, Real.exp (θ * (m0 - f0 x)) ∂law q) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      rw [← Real.exp_add, hm]
      congr 1
      ring
    have hsplit1 :
        (∫ x, Real.exp (θ * (m - f1 x)) ∂law q) =
          Real.exp (-θ * (1 - (p 0 : ℝ)) * (m1 - m0)) *
            (∫ x, Real.exp (θ * (m1 - f1 x)) ∂law q) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      rw [← Real.exp_add, hm]
      congr 1
      ring
    rw [integral_succ]
    change (1 - (p 0 : ℝ)) * (∫ x, Real.exp (θ * (m - f0 x)) ∂law q) +
      (p 0 : ℝ) * (∫ x, Real.exp (θ * (m - f1 x)) ∂law q) ≤ _
    rw [hsplit0, hsplit1]
    calc
      _ ≤ (1 - (p 0 : ℝ)) * (Real.exp (θ * (p 0 : ℝ) * (m1 - m0)) *
          Real.exp (B * ∑ i, (q i : ℝ))) +
          (p 0 : ℝ) * (Real.exp (-θ * (1 - (p 0 : ℝ)) * (m1 - m0)) *
          Real.exp (B * ∑ i, (q i : ℝ))) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h0 (Real.exp_nonneg _)) (sub_nonneg.mpr (p 0).property.2)
        · exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)) (p 0).property.1
      _ = ((1 - (p 0 : ℝ)) * Real.exp (θ * (p 0 : ℝ) * (m1 - m0)) +
          (p 0 : ℝ) * Real.exp (-θ * (1 - (p 0 : ℝ)) * (m1 - m0))) *
          Real.exp (B * ∑ i, (q i : ℝ)) := by ring
      _ ≤ Real.exp (θ ^ 2 * (p 0 : ℝ) * c ^ 2 / (2 * (1 - θ * c / 3))) *
          Real.exp (B * ∑ i, (q i : ℝ)) :=
        mul_le_mul_of_nonneg_right hcoin (Real.exp_nonneg _)
      _ = _ := by
        rw [← Real.exp_add, Fin.sum_univ_succ]
        congr 1
        dsimp [B, q]
        ring

/-- Bernstein lower tail for coordinate-sensitive functions of independent
Bernoulli bits.  The variance bound is `c² ∑ pᵢ`; no tail estimate is assumed. -/
theorem lower_tail {N : ℕ} (p : Fin N → unitInterval)
    (f : (Fin N → Bool) → ℝ) {c v t : ℝ} (hf : CoordinateBound f c)
    (hc : 0 ≤ c) (hv : 0 < v) (ht : 0 < t)
    (hvar : c ^ 2 * ∑ i, (p i : ℝ) ≤ v) :
    (law p).real {x | f x ≤ (∫ y, f y ∂law p) - t} ≤
      Real.exp (-t ^ 2 / (2 * (v + c * t / 3))) := by
  let A := v + c * t / 3
  let θ := t / A
  have hA : 0 < A := by dsimp [A]; positivity
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hθc : θ * c < 3 := by
    dsimp [θ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hA]
    dsimp [A]
    nlinarith
  have hden : 0 < 2 * (1 - θ * c / 3) := by linarith
  have hmgf :
      (∫ x, Real.exp (θ * ((∫ y, f y ∂law p) - f x)) ∂law p) ≤
        Real.exp (θ ^ 2 * v / (2 * (1 - θ * c / 3))) := by
    apply (centered_mgf_le p f hf hθ hθc).trans
    apply Real.exp_le_exp.mpr
    calc
      _ = (θ ^ 2 / (2 * (1 - θ * c / 3))) * (c ^ 2 * ∑ i, (p i : ℝ)) := by ring
      _ ≤ (θ ^ 2 / (2 * (1 - θ * c / 3))) * v :=
        mul_le_mul_of_nonneg_left hvar (div_nonneg (sq_nonneg _) hden.le)
      _ = _ := by ring
  have hchernoff := measure_ge_le_exp_mul_mgf
    (μ := law p) (X := fun x => (∫ y, f y ∂law p) - f x)
    t hθ (Integrable.of_finite)
  have hevent : {x | f x ≤ (∫ y, f y ∂law p) - t} =
      {x | t ≤ (∫ y, f y ∂law p) - f x} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [hevent]
  apply hchernoff.trans
  calc
    _ ≤ Real.exp (-θ * t) * Real.exp (θ ^ 2 * v / (2 * (1 - θ * c / 3))) :=
      mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _)
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      have hcomp : 1 - θ * c / 3 = v / A := by
        dsimp [θ, A]
        field_simp
        ring
      rw [hcomp]
      change -(t / A) * t + (t / A) ^ 2 * v / (2 * (v / A)) = -t ^ 2 / (2 * A)
      field_simp
      ring

/-- The source's variance estimate from the number and probabilities of graph edges. -/
theorem graph_variance_le {n : ℕ} (hn : 0 < n) (p : Fin (n.choose 2) → unitInterval)
    {d Λ : ℝ} (hd : 0 ≤ d) (hp : ∀ i, (p i : ℝ) ≤ 2 * d / n) :
    (Λ / n) ^ 2 * ∑ i, (p i : ℝ) ≤ d * Λ ^ 2 / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : ∑ i, (p i : ℝ) ≤ d * n := by
    calc
      _ ≤ ∑ _i : Fin (n.choose 2), 2 * d / n := Finset.sum_le_sum (fun i _ => hp i)
      _ = (n : ℝ) * ((n : ℝ) - 1) / 2 * (2 * d / n) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Nat.cast_choose_two]
      _ = d * ((n : ℝ) - 1) := by field_simp <;> ring
      _ ≤ d * n := by nlinarith
  calc
    _ ≤ (Λ / n) ^ 2 * (d * n) := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = _ := by field_simp <;> ring

/-- **Submitted Lemma 8.4, sparse bounded differences**, with its exact exponent.
`Fin (n.choose 2)` enumerates the unordered graph edges.  Its independent bit law
has the given edge probabilities; the variance estimate is derived here from
`pᵢ ≤ 2d/n`, rather than required as an additional assumption. -/
theorem lemma8_4 {n : ℕ} (hn : 0 < n)
    (p : Fin (n.choose 2) → unitInterval) (f : (Fin (n.choose 2) → Bool) → ℝ)
    {d Λ t : ℝ} (hd : 0 < d) (hΛ : 0 < Λ) (ht : 0 < t)
    (hp : ∀ i, (p i : ℝ) ≤ 2 * d / n) (hf : CoordinateBound f (Λ / n)) :
    (law p).real {x | f x ≤ (∫ y, f y ∂law p) - t} ≤
      Real.exp (-(n : ℝ) * t ^ 2 / (2 * (d * Λ ^ 2 + Λ * t / 3))) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hv : 0 < d * Λ ^ 2 / n := by positivity
  have h := lower_tail p f hf (show 0 ≤ Λ / n by positivity) hv ht
    (graph_variance_le hn p hd.le hp)
  convert h using 1
  congr 1
  field_simp

end KS1694SparseConcentration
