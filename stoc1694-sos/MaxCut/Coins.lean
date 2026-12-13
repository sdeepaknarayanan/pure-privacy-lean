module

public import Cslib.Probability.PMF
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Fair coins

`coins m` is the law of `m` independent fair coins, as a list. The statement of Theorem 9.1 runs
an algorithm on `coins (c |x|)` (`MaxCut.lawOf`). For the analysis the coin string is cut into
blocks, one per stage of the algorithm:

* `coins_add`: `m + m'` coins are `m` coins followed by `m'` independent coins;
* `coins_apply`: every list of length `m` has mass `2⁻ᵐ`.
-/

@[expose] public section

open scoped ENNReal

namespace MaxCut

/-- `m` independent fair coins, as a list. -/
noncomputable def coins (m : ℕ) : PMF (List Bool) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin m → Bool)).map List.ofFn

theorem coins_apply (m : ℕ) (l : List Bool) :
    coins m l = if l.length = m then ((2 : ℝ≥0∞) ^ m)⁻¹ else 0 := by
  classical
  rw [coins, PMF.map_apply]
  split_ifs with hl
  · rw [tsum_eq_single (fun i : Fin m ↦ l.get ⟨i, by omega⟩)]
    · rw [if_pos]
      · simp [Fintype.card_fun]
      · apply List.ext_get <;> simp [hl]
    · intro f hf
      rw [if_neg]
      intro h
      apply hf
      subst h
      funext i
      simp
  · refine ENNReal.tsum_eq_zero.2 fun f ↦ ?_
    rw [if_neg]
    intro h
    exact hl (by rw [h, List.length_ofFn])

theorem mem_support_coins {m : ℕ} {l : List Bool} : l ∈ (coins m).support ↔ l.length = m := by
  rw [PMF.mem_support_iff, coins_apply]
  split_ifs with h <;> simp [h]

/-- **Blocks of coins**: `m + m'` fair coins are `m` fair coins followed by `m'` independent
fair coins. -/
theorem coins_add (m m' : ℕ) :
    coins (m + m') = (coins m).bind fun r ↦ (coins m').map fun r' ↦ r ++ r' := by
  classical
  ext l
  rw [coins_apply, PMF.bind_apply]
  split_ifs with hl
  · rw [tsum_eq_single (l.take m)]
    · rw [PMF.map_apply, tsum_eq_single (l.drop m)]
      · rw [if_pos (List.take_append_drop m l).symm, coins_apply, coins_apply,
          if_pos (by simp [hl]), if_pos (by simp [hl]), pow_add, ENNReal.mul_inv]
        · left; exact pow_ne_zero _ two_ne_zero
        · left; exact ENNReal.pow_ne_top ENNReal.ofNat_ne_top
      · intro r' hr'
        rw [if_neg]
        intro h
        apply hr'
        rw [h, List.drop_left' (by rw [List.length_take]; omega)]
    · intro r hr
      by_cases hlen : r.length = m
      · rw [PMF.map_apply]
        refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun r' ↦ ?_)
        rw [if_neg]
        intro h
        apply hr
        rw [h, List.take_left' hlen]
      · rw [coins_apply, if_neg hlen, zero_mul]
  · refine (ENNReal.tsum_eq_zero.2 fun r ↦ ?_).symm
    rw [PMF.map_apply]
    by_cases hr : r.length = m
    · refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun r' ↦ ?_)
      by_cases hr' : r'.length = m'
      · rw [if_neg]
        intro h
        exact hl (by rw [h, List.length_append, hr, hr'])
      · rw [coins_apply, if_neg hr']; simp
    · rw [coins_apply, if_neg hr, zero_mul]

end MaxCut
