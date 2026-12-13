module

public import MaxCut.RoundTab
public import MaxCut.DyadicCat
public import CslibFrontier.Probability.Product

@[expose] public section

/-!
# Composing stages

* `coins_take_drop`: reading the first `a` coins, then the next `b`, is a bind of independent
  coin laws;
* `coins_map_take`: unread coins do not matter;
* `bind_apply_le`, `map_apply_le`: pointwise likelihood-ratio bounds compose through `bind` and
  `map`;
* `bind_toOuterMeasure_le`: an event bound through `bind`, outside a bad set of inputs;
* `pi_forall_mem`: independent coordinates all land in `S` with the product probability.
-/

set_option autoImplicit false

open scoped ENNReal

namespace MaxCut

theorem coins_take_drop {β : Type*} (a b : ℕ) (f : List Bool → List Bool → β) :
    (coins (a + b)).map (fun l ↦ f (l.take a) (l.drop a)) =
      (coins a).bind fun r ↦ (coins b).map (f r) := by
  rw [coins_add, PMF.map_bind]
  refine bind_congr_support _ fun r hr ↦ ?_
  rw [mem_support_coins] at hr
  rw [PMF.map_comp]
  congr 1
  funext r'
  simp [Function.comp, List.take_left' hr, List.drop_left' hr]

theorem coins_map_take (a b : ℕ) : (coins (a + b)).map (List.take a) = coins a := by
  have h := coins_take_drop a b (fun r _ ↦ r)
  have e : (fun l : List Bool ↦ (fun (r : List Bool) (_ : List Bool) ↦ r) (l.take a) (l.drop a)) =
      List.take a := rfl
  rw [e] at h
  rw [h]
  conv_rhs => rw [← PMF.bind_pure (coins a)]
  refine congrArg _ (funext fun r ↦ ?_)
  exact PMF.map_const _ _

/-! ### Pointwise ratios -/

theorem bind_apply_le {α β : Type*} {p p' : PMF α} {K K' : α → PMF β} {c d : ℝ≥0∞}
    (hp : ∀ x, p x ≤ c * p' x) (hK : ∀ x y, K x y ≤ d * K' x y) (y : β) :
    (p.bind K) y ≤ c * d * (p'.bind K') y := by
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x ↦ ?_
  calc p x * K x y ≤ (c * p' x) * (d * K' x y) := mul_le_mul' (hp x) (hK x y)
    _ = c * d * (p' x * K' x y) := by ring

theorem map_apply_le {α β : Type*} {p p' : PMF α} {c : ℝ≥0∞} (hp : ∀ x, p x ≤ c * p' x)
    (f : α → β) (y : β) : (p.map f) y ≤ c * (p'.map f) y := by
  rw [PMF.map, PMF.map]
  have := bind_apply_le (K := PMF.pure ∘ f) (K' := PMF.pure ∘ f) (d := 1) hp
    (fun x y ↦ by rw [one_mul]) y
  rwa [mul_one] at this

theorem ofReal_exp_add (a b : ℝ) :
    ENNReal.ofReal (Real.exp (a + b)) = ENNReal.ofReal (Real.exp a) * ENNReal.ofReal (Real.exp b) := by
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

/-! ### Events -/

theorem toOuterMeasure_le_one {α : Type*} (p : PMF α) (S : Set α) : p.toOuterMeasure S ≤ 1 := by
  have h := p.toOuterMeasure.mono (Set.subset_univ S)
  have h1 : p.toOuterMeasure Set.univ = 1 := by
    rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
  exact h.trans h1.le

theorem bind_toOuterMeasure_le {α β : Type*} (p : PMF α) (K : α → PMF β) (B : Set α)
    (E : Set β) {c : ℝ≥0∞} (hK : ∀ x ∉ B, (K x).toOuterMeasure E ≤ c) :
    (p.bind K).toOuterMeasure E ≤ p.toOuterMeasure B + c := by
  rw [PMF.toOuterMeasure_bind_apply]
  calc ∑' x, p x * (K x).toOuterMeasure E
      ≤ ∑' x, (B.indicator p x + p x * c) := ENNReal.tsum_le_tsum fun x ↦ by
        by_cases hx : x ∈ B
        · rw [Set.indicator_of_mem hx]
          calc p x * (K x).toOuterMeasure E ≤ p x * 1 := by
                gcongr; exact toOuterMeasure_le_one _ _
            _ ≤ p x + p x * c := by rw [mul_one]; exact le_self_add
        · rw [Set.indicator_of_notMem hx, zero_add]
          gcongr; exact hK x hx
    _ = p.toOuterMeasure B + c := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
          PMF.toOuterMeasure_apply]

theorem toOuterMeasure_mono' {α : Type*} (p : PMF α) {S T : Set α} (h : S ⊆ T) :
    p.toOuterMeasure S ≤ p.toOuterMeasure T := p.toOuterMeasure.mono h

/-! ### Independent attempts -/

theorem pi_forall_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {β : Type*} [Fintype β]
    (p : ι → PMF β) (S : Set β) :
    (Cslib.Probability.PMF.pi p).toOuterMeasure {x | ∀ i, x i ∈ S} =
      ∏ i, (p i).toOuterMeasure S := by
  classical
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  simp_rw [PMF.toOuterMeasure_apply, tsum_fintype]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : ∀ i, x i ∈ S
  · rw [Set.indicator_of_mem (show x ∈ {x | ∀ i, x i ∈ S} from hx), Cslib.Probability.PMF.pi_apply]
    exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx i) _).symm
  · rw [Set.indicator_of_notMem (show x ∉ {x | ∀ i, x i ∈ S} from hx)]
    push Not at hx
    obtain ⟨i, hi⟩ := hx
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm

end MaxCut
