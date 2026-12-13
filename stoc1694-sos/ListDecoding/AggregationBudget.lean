module

public import ListDecoding.AggregationUtility
public import ListDecoding.FiniteParameters

/-!
# The finite aggregation count budget

The logarithm of the rescaled DensestBall input is bounded by a constant times
the logarithm in the frozen lower bound on the number of blocks.
-/

@[expose] public section

namespace ListDecoding

private theorem aggregation_log_le {x z : ℝ} (hx : 4 ≤ x) (hz : 0 < z) (hle : z ≤ 325 * x) :
    Real.log z ≤ 6 * Real.log x := by
  have h325 : (325 : ℝ) ≤ x ^ 5 := by
    calc (325 : ℝ) ≤ (4 : ℝ) ^ 5 := by norm_num
      _ ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) hx _
  calc
    _ ≤ Real.log (x ^ 6) := Real.log_le_log hz (by
      rw [pow_succ']
      nlinarith [mul_le_mul_of_nonneg_right h325 (show 0 ≤ x by linarith)])
    _ = _ := by rw [Real.log_pow]; norm_num

theorem finiteAggregation_budget {d n T r q : ℕ} (p : Parameters)
    {rho : ℚ} {C Cball : ℝ}
    (hn : 0 < n) (hd : 0 < d) (hq : q ≤ d) (hqr : q ≤ r)
    (hα : 0 < p.α) (hα₁ : p.α ≤ 1) (hε : 0 < p.ε) (hβ : 0 < p.β)
    (hβ₁ : p.β ≤ 1 / 2) (hR : 1 ≤ p.R) (hρ : 1 ≤ rho)
    (hCb : 0 ≤ Cball) (hC : 4 * 8 * 81 ^ 2 * 6 * Cball ≤ C)
    (hblocks : C * r / ((p.ε : ℝ) * (p.α : ℝ) ^ 2) *
      Real.log (2 * n * d * (p.R : ℝ) / ((p.α : ℝ) * p.β)) ≤ T) :
    (AggregationParameters.mk q (aggregationSlots p.α) rho p.R (p.ε / 2) (p.β / 4)).densestCountLoss Cball
      ≤ (T : ℝ) / 4 := by
  let α : ℝ := p.α
  let ε : ℝ := p.ε
  let β : ℝ := p.β
  let R : ℝ := p.R
  let ρ : ℝ := rho
  let S : ℝ := aggregationSlots p.α
  have ha0 : 0 < α := by dsimp [α]; exact_mod_cast hα
  have ha1 : α ≤ 1 := by dsimp [α]; exact_mod_cast hα₁
  have he0 : 0 < ε := by dsimp [ε]; exact_mod_cast hε
  have hb0 : 0 < β := by dsimp [β]; exact_mod_cast hβ
  have hb1 : β ≤ 1 / 2 := by
    have hi := (Rat.cast_le (K := ℝ)).mpr hβ₁
    simpa [β] using hi
  have hR1 : 1 ≤ R := by dsimp [R]; exact_mod_cast hR
  have hρ1 : 1 ≤ ρ := by dsimp [ρ]; exact_mod_cast hρ
  have hs0 : 0 < S := by dsimp [S]; exact_mod_cast aggregationSlots_pos hα
  have hs : S ≤ 81 / α := by
    have h := twice_aggregationSlots_le hα hα₁
    have ht : (((2 * aggregationSlots p.α : ℕ)) : ℝ) ≤ 162 / (p.α : ℝ) := by
      exact_mod_cast h
    push_cast at ht
    change 2 * S ≤ 162 / α at ht
    rw [show (162 : ℝ) / α = 2 * (81 / α) by ring] at ht
    linarith
  let x : ℝ := 2 * n * d * R / (α * β)
  let z : ℝ := 2 + 8 * S * q * R / (β * ρ)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hx : 4 ≤ x := by
    apply (le_div_iff₀ (mul_pos ha0 hb0)).mpr
    calc
      4 * (α * β) ≤ 4 * (1 * (1 / 2)) := by gcongr
      _ = (2 : ℝ) := by norm_num
      _ ≤ _ := by
        calc (2 : ℝ) = 2 * 1 * 1 * 1 := by norm_num
          _ ≤ _ := by gcongr
  have hq' : (q : ℝ) ≤ d := by exact_mod_cast hq
  have hr' : (q : ℝ) ≤ r := by exact_mod_cast hqr
  have hz0 : 0 < z := by dsimp [z]; positivity
  have hz : z ≤ 325 * x := by
    have hsmall : 8 * S * q * R / (β * ρ) ≤ 324 * x := by
      calc
        _ ≤ 8 * (81 / α) * d * R / (β * 1) := by gcongr
        _ = 324 * (2 * 1 * d * R / (α * β)) := by field_simp; ring
        _ ≤ _ := by dsimp [x]; gcongr
    dsimp [z]
    linarith
  have hlog := aggregation_log_le hx hz0 hz
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hz1 : 1 ≤ z := by
    dsimp [z]
    linarith [show 0 ≤ 8 * S * q * R / (β * ρ) by positivity]
  have hzlog0 := Real.log_nonneg hz1
  have hSsq : S ^ 2 ≤ (81 / α) ^ 2 := pow_le_pow_left₀ hs0.le hs _
  have hraw : (AggregationParameters.mk q (aggregationSlots p.α) rho p.R
      (p.ε / 2) (p.β / 4)).densestCountLoss Cball =
      Cball * q * (8 * S ^ 2 / ε) * Real.log z := by
    unfold AggregationParameters.densestCountLoss AggregationParameters.densestInput
    dsimp only
    push_cast
    change Cball * q / ((ε / 2) / (4 * S ^ 2)) *
      Real.log (2 + q / ((β / 4 / (2 * S)) * (ρ / R))) = _
    have hz' : 2 + (q : ℝ) / ((β / 4 / (2 * S)) * (ρ / R)) = z := by
      dsimp [z]
      field_simp
      ring
    rw [hz']
    field_simp
    ring
  rw [hraw]
  have hstage : Cball * q * (8 * S ^ 2 / ε) * Real.log z ≤
      Cball * r * (8 * (81 / α) ^ 2 / ε) * (6 * Real.log x) := by
    gcongr
  refine hstage.trans ?_
  have ha := mul_le_mul_of_nonneg_right hC
    (show 0 ≤ (r : ℝ) / (ε * α ^ 2) * Real.log x by positivity)
  change C * r / (ε * α ^ 2) * Real.log x ≤ T at hblocks
  have hform : 4 * (Cball * r * (8 * (81 / α) ^ 2 / ε) * (6 * Real.log x)) =
      (4 * 8 * 81 ^ 2 * 6 * Cball) * (r / (ε * α ^ 2) * Real.log x) := by
    field_simp
  rw [← hform] at ha
  rw [mul_div_assoc, mul_assoc] at hblocks
  linarith only [ha, hblocks]

private theorem encList_length_sublist {A : Type} (enc : A ↪ List Bool) {xs ys : List A}
    (h : xs.Sublist ys) :
    (Turing.MultiTapeTM.encList enc xs).length ≤ (Turing.MultiTapeTM.encList enc ys).length := by
  rw [Turing.MultiTapeTM.length_encList, Turing.MultiTapeTM.length_encList]
  induction h with
  | slnil => simp
  | cons a h ih =>
    simp only [List.map_cons, List.sum_cons]
    omega
  | cons_cons a h ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem encList_length_sort {xs : List (List ℚ)} :
    let enc : List ℚ ↪ List Bool := SoS.Solver.Encoding.encList SoS.Solver.Encoding.encRat
    (Turing.MultiTapeTM.encList enc (Multiset.sort (xs : Multiset (List ℚ)))).length =
      (Turing.MultiTapeTM.encList enc xs).length := by
  dsimp only
  have hperm : (Multiset.sort (xs : Multiset (List ℚ))).Perm xs :=
    Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)
  rw [Turing.MultiTapeTM.length_encList, Turing.MultiTapeTM.length_encList]
  exact (hperm.map _).sum_eq

/-- Pruning can only reduce the encoded size of the multiset presented to DensestBall. -/
theorem densestInput_length_le_of_sublist (p : AggregationParameters) {xs ys : Output}
    (h : xs.Sublist ys) :
    (Cited.encDensestBallInput (p.densestInput xs)).length ≤
      (Cited.encDensestBallInput (p.densestInput ys)).length := by
  unfold Cited.encDensestBallInput AggregationParameters.densestInput
  dsimp only
  change (Turing.MultiTapeTM.encPair _ (Turing.MultiTapeTM.encPair _
    (Turing.MultiTapeTM.encPair _ (Turing.MultiTapeTM.encPair _
      (Turing.MultiTapeTM.encList (SoS.Solver.Encoding.encList SoS.Solver.Encoding.encRat)))))
      (_, _, _, _, Multiset.sort (xs.map (List.map (· / p.bound)) : Multiset (List ℚ)))).length ≤
    (Turing.MultiTapeTM.encPair _ (Turing.MultiTapeTM.encPair _
    (Turing.MultiTapeTM.encPair _ (Turing.MultiTapeTM.encPair _
      (Turing.MultiTapeTM.encList (SoS.Solver.Encoding.encList SoS.Solver.Encoding.encRat)))))
      (_, _, _, _, Multiset.sort (ys.map (List.map (· / p.bound)) : Multiset (List ℚ)))).length
  simp only [Turing.MultiTapeTM.length_encPair, encList_length_sort]
  gcongr
  exact encList_length_sublist _ (h.map _)

/-- One padding estimate for the unpruned input covers every subsequent round. -/
theorem densestBallBudget_le_of_sublist (p : AggregationParameters) (K D : ℕ) {xs ys : Output}
    (h : xs.Sublist ys) :
    Cited.densestBallBudget K D (p.densestInput xs) ≤
      Cited.densestBallBudget K D (p.densestInput ys) := by
  unfold Cited.densestBallBudget
  simp only [AggregationParameters.densestInput]
  have hL := densestInput_length_le_of_sublist p h
  unfold AggregationParameters.densestInput at hL
  gcongr

end ListDecoding
