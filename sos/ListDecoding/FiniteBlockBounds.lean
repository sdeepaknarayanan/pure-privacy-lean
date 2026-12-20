module

public import ListDecoding.BlockInlierPoint
public import ListDecoding.ModelScale
public import ListDecoding.PublicRoots

/-! Public parameter and data bounds for the certified block decoder. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace ListDecoding

theorem finiteBlockRadius_exact (c : FiniteConstants) (p : Parameters) (n d T ell : ℕ) :
    let b := (chooseFiniteParameters c p n d T ell).block
    ((((b.layout.size + 1 : ℕ) : ℝ) * (1 + (b.layout.records : ℝ) + (b.Rbar : ℝ) ^ 2)) ^
      (b.degree / 2)) + 1 = (b.momentRadius : ℝ) := by
  dsimp only [chooseFiniteParameters]
  push_cast
  rfl

theorem finiteBlockDegree_bounds (c : FiniteConstants) (p : Parameters) (n d T ell : ℕ)
    (hc : 5 ≤ c.degreeMultiplier) (ht : 2 ≤ p.t) (heven : Even p.t) :
    let b := (chooseFiniteParameters c p n d T ell).block
    3 * (b.layout.order + 1) ≤ b.degree ∧ Even b.degree := by
  change 3 * (p.t + 1) ≤ c.degreeMultiplier * p.t ∧ Even (c.degreeMultiplier * p.t)
  have h := Nat.mul_le_mul_right p.t hc
  exact ⟨by omega, heven.mul_left _⟩

theorem finiteBlockGramScale_exact (c : FiniteConstants) (p : Parameters) (n d T ell : ℕ) :
    let b := (chooseFiniteParameters c p n d T ell).block
    (b.momentUpper : ℝ) * (((b.layout.dimension + b.layout.order : ℕ) : ℝ) ^
      (b.layout.order / 2)) = (b.momentGramScale : ℝ) := by
  dsimp only [chooseFiniteParameters]
  push_cast
  rfl

/-- The public magnitude used by the finite block threshold. -/
def finiteBlockMagnitude (p : Parameters) (n : ℕ) : ℚ :=
  (n : ℚ) * (finiteSketchRank p : ℚ) * finiteFarBound p n

theorem finiteBlockMagnitude_bounds (c : FiniteConstants) (p : Parameters) (n d T ell : ℕ)
    (hn : 3 ≤ n) (ht : p.t ≤ n) (hrank : 1 ≤ finiteSketchRank p) (hR : 1 ≤ p.R) :
    let b := (chooseFiniteParameters c p n d T ell).block
    let B := (finiteBlockMagnitude p n : ℝ)
    3 ≤ B ∧ (n : ℝ) ≤ B ∧ (b.layout.dimension : ℝ) ≤ B ∧ (b.layout.records : ℝ) ≤ B ∧
      (b.layout.order : ℝ) ≤ B ∧ 0 ≤ b.Rbar ∧ (b.Rbar : ℝ) ≤ B := by
  let Rbar := (finiteFarBound p n : ℝ)
  let r := (finiteSketchRank p : ℝ)
  let B := (finiteBlockMagnitude p n : ℝ)
  have hRbarQ : (1 : ℚ) ≤ finiteFarBound p n := by
    unfold finiteFarBound
    exact hR.trans (le_add_of_nonneg_right (by positivity))
  have hRbar : 1 ≤ Rbar := by dsimp only [Rbar]; exact_mod_cast hRbarQ
  have hr : 1 ≤ r := by dsimp only [r]; exact_mod_cast hrank
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : (1 : ℝ) ≤ n := by linarith only [hn']
  have hEq : B = (n : ℝ) * r * Rbar := by dsimp [B, finiteBlockMagnitude, r, Rbar]; push_cast; rfl
  have hNR : (n : ℝ) ≤ (n : ℝ) * r := le_mul_of_one_le_right (by positivity) hr
  have hRB : (n : ℝ) * r ≤ (n : ℝ) * r * Rbar :=
    le_mul_of_one_le_right (mul_nonneg (by positivity) (by linarith only [hr])) hRbar
  have hnB := hNR.trans (hRB.trans_eq hEq.symm)
  have hrB : r ≤ B := by
    exact (le_mul_of_one_le_left (by linarith only [hr]) hn₁).trans (hRB.trans_eq hEq.symm)
  have hFarB : Rbar ≤ B := by
    have hnR : 1 ≤ (n : ℝ) * r := hn₁.trans hNR
    exact (le_mul_of_one_le_left (by linarith only [hRbar]) hnR).trans_eq hEq.symm
  have hRbarQ₀ : 0 ≤ finiteFarBound p n := by linarith only [hRbarQ]
  exact ⟨hn'.trans hnB, hnB, (show ((min (finiteSketchRank p) d : ℕ) : ℝ) ≤ r by
    dsimp only [r]
    exact_mod_cast (min_le_left (finiteSketchRank p) d)).trans hrB,
    (show ((n / T : ℕ) : ℝ) ≤ n by exact_mod_cast Nat.div_le_self n T).trans hnB,
    (show (p.t : ℝ) ≤ n by exact_mod_cast ht).trans hnB, hRbarQ₀, hFarB⟩

theorem finiteBlockMoment_bounds (c : FiniteConstants) (p : Parameters) (n d T ell : ℕ)
    (hα : 0 < p.α) (hαn : (1 : ℚ) ≤ p.α * n) (ht : 2 ≤ p.t) (heven : Even p.t)
    {B : ℝ} (hB : 3 ≤ B) (hn : (n : ℝ) ≤ B) (htB : (p.t : ℝ) ≤ B)
    (hq : ((min (finiteSketchRank p) d : ℕ) : ℝ) ≤ B) :
    let b := (chooseFiniteParameters c p n d T ell).block
    0 < b.momentUpper ∧ 0 < b.momentGramScale ∧
      (b.momentUpper : ℝ) ≤ B ^ (4 * b.layout.order) ∧
      (b.momentGramScale : ℝ) ≤ B ^ (8 * b.layout.order) := by
  let D : ℚ := if p.model = .additive then 1 else p.α
  have hD : 0 < D := by dsimp [D]; split <;> positivity
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hB₀ : 0 ≤ B := by linarith only [hB]
  have hB₁ : 1 ≤ B := by linarith only [hB]
  have hDinv : (D : ℝ)⁻¹ ≤ B := by
    by_cases hModel : p.model = .additive
    · simpa [D, hModel] using hB₁
    · have hh : 1 ≤ ((p.α : ℚ) : ℝ) * (n : ℝ) := by exact_mod_cast hαn
      have hi : (D : ℝ)⁻¹ ≤ n := (inv_le_iff_one_le_mul₀' hD').mpr (by simpa [D, hModel] using hh)
      exact hi.trans hn
  have hteq : 2 * (p.t / 2) = p.t := by obtain ⟨k, hk⟩ := heven; omega
  have hB_sq : (2 : ℝ) * B ≤ B ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ B by linarith only [hB]) hB₀
    simpa only [pow_two] using hh
  have htp : (p.t : ℝ) ^ (p.t / 2) ≤ B ^ p.t := by
    have h₁ : (p.t : ℝ) ≤ B ^ 2 := by
      exact htB.trans ((le_mul_of_one_le_left hB₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hB_sq)
    have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) p.t) h₁ (p.t / 2)
    simpa only [← pow_mul B, hteq] using h₂
  have h2p : (2 : ℝ) ^ p.t ≤ B ^ p.t := pow_le_pow_left₀ (by norm_num) (by linarith only [hB]) _
  have hqp : (((min (finiteSketchRank p) d + p.t : ℕ) : ℝ)) ^ (p.t / 2) ≤ B ^ p.t := by
    have hq' : (((min (finiteSketchRank p) d + p.t : ℕ) : ℝ)) ≤ B ^ 2 := by
      rw [Nat.cast_add]
      exact (add_le_add hq htB).trans ((two_mul B).symm.le.trans hB_sq)
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _) hq' (p.t / 2)
    simpa only [← pow_mul B, hteq] using hp
  let b := (chooseFiniteParameters c p n d T ell).block
  have hbt : 0 < b.momentUpper := by
    have ht₀ : (0 : ℚ) < p.t := by exact_mod_cast (show 0 < p.t by omega)
    change 0 < 3 * (2 : ℚ) ^ p.t * ((p.t : ℚ) ^ (p.t / 2) / D)
    positivity
  have hM : (b.momentUpper : ℝ) ≤ B ^ (4 * p.t) := by
    have hrepr : (b.momentUpper : ℝ) = 3 * (2 : ℝ) ^ p.t * ((p.t : ℝ) ^ (p.t / 2) * (D : ℝ)⁻¹) := by
      change ((3 * (2 : ℚ) ^ p.t * ((p.t : ℚ) ^ (p.t / 2) / D) : ℚ) : ℝ) = _
      push_cast
      rw [div_eq_mul_inv]
    rw [hrepr]
    calc
      _ ≤ B * B ^ p.t * (B ^ p.t * B) := by gcongr
      _ = B ^ (2 * p.t + 2) := by
        rw [show 2 * p.t + 2 = ((1 + p.t) + (p.t + 1)) by omega, pow_add B (1 + p.t),
          pow_add B 1, pow_add B p.t 1, pow_one]
      _ ≤ _ := pow_le_pow_right₀ hB₁ (by omega)
  have hqpos : (0 : ℚ) < ((min (finiteSketchRank p) d + p.t : ℕ) : ℚ) := by
    rw [Nat.cast_add]
    have htp : (0 : ℚ) < p.t := by exact_mod_cast (show 0 < p.t by omega)
    positivity
  refine ⟨hbt, ?_, hM, ?_⟩
  · change 0 < b.momentUpper * ((min (finiteSketchRank p) d + p.t : ℕ) : ℚ) ^ (p.t / 2)
    positivity
  · rw [← finiteBlockGramScale_exact c p n d T ell]
    change (b.momentUpper : ℝ) * (((min (finiteSketchRank p) d + p.t : ℕ) : ℝ) ^ (p.t / 2)) ≤ B ^ (8 * p.t)
    calc
      _ ≤ B ^ (4 * p.t) * B ^ p.t := by gcongr
      _ = B ^ (5 * p.t) := by rw [← pow_add, show 4 * p.t + p.t = 5 * p.t by omega]
      _ ≤ _ := pow_le_pow_right₀ hB₁ (by omega)

theorem finiteBlockThreshold_bounds (c : FiniteConstants) (p : Parameters) (n d T ell : ℕ)
    (hc : 62 ≤ c.precisionMultiplier) (ht : 2 ≤ p.t) (heven : Even p.t)
    (hB : 1 ≤ finiteBlockMagnitude p n) :
    let a := chooseFiniteParameters c p n d T ell
    let B := (finiteBlockMagnitude p n : ℝ)
    0 < a.threshold ∧ a.threshold ≤ 1 / 4 ∧ 0 < a.radialAccuracy ∧
      (a.radialAccuracy : ℝ) = 1 / 2 ^ (n + 20) ∧
      (a.threshold : ℝ) * B ^ (30 * a.block.layout.order) ≤ 1 / (100 * B ^ 2) := by
  let num := (2 : ℚ) ^ (-((n + 20 : ℕ) : ℤ))
  let B := finiteBlockMagnitude p n
  let exp := c.precisionMultiplier * (p.t / 2)
  have hNum : 0 < num := by dsimp only [num]; positivity
  have hNum100 : num ≤ 1 / 100 := by
    dsimp only [num]
    rw [zpow_neg, zpow_natCast]
    have h₀ : (0 : ℚ) < 2 ^ (n + 20) := by positivity
    apply (inv_le_iff_one_le_mul₀ h₀).mpr
    have h₂ : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ (n + 20) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h₃ := mul_le_mul_of_nonneg_left h₂ (by norm_num : (0 : ℚ) ≤ 1 / 100)
    norm_num at h₃
    linarith only [h₃]
  have hPowB : 1 ≤ B ^ exp := one_le_pow₀ hB
  have hBPow : 0 < B ^ exp := by linarith only [hPowB]
  have hThreshold : num / B ^ exp ≤ num := div_le_self hNum.le hPowB
  have hExpEven : 2 * (p.t / 2) = p.t := by obtain ⟨k, hk⟩ := heven; omega
  have hExp : 30 * p.t + 2 ≤ exp := by
    calc
      30 * p.t + 2 ≤ 62 * (p.t / 2) := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ hc
  have hB₂ : 0 < B ^ 2 := pow_pos (lt_of_lt_of_le (by norm_num) hB) _
  have hE : num / B ^ exp * B ^ (30 * p.t) ≤ (1 : ℚ) / (100 * B ^ 2) := by
    have hPow : B ^ (30 * p.t) * B ^ 2 ≤ B ^ exp := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hB hExp
    have hFrac : 0 ≤ num / B ^ exp := div_nonneg hNum.le hBPow.le
    have he : num / B ^ exp * (B ^ (30 * p.t) * B ^ 2) ≤ num :=
      (mul_le_mul_of_nonneg_left hPow hFrac).trans_eq (div_mul_cancel₀ num hBPow.ne')
    rw [div_mul_eq_div_div]
    apply (le_div_iff₀ hB₂).mpr
    rw [mul_assoc]
    exact he.trans hNum100
  change 0 < num / B ^ exp ∧ num / B ^ exp ≤ 1 / 4 ∧ 0 < num ∧ (num : ℝ) = 1 / 2 ^ (n + 20) ∧
      ((num / B ^ exp : ℚ) : ℝ) * (B : ℝ) ^ (30 * p.t) ≤ 1 / (100 * (B : ℝ) ^ 2)
  refine ⟨div_pos hNum hBPow, hThreshold.trans (hNum100.trans (by norm_num)), hNum, ?_, ?_⟩
  · dsimp only [num]
    rw [zpow_neg, zpow_natCast]
    push_cast
    rw [one_div]
  · exact_mod_cast hE

theorem finiteBlockCategorical_budget (c : FiniteConstants) (p : Parameters) (n d T ell : ℕ)
    (hn : 0 < n) (hα : 0 < p.α) (l : ℕ) (hl : l + 1 ≤ n)
    (hH : 0 < (chooseFiniteParameters c p n d T ell).threshold)
    (hH' : (chooseFiniteParameters c p n d T ell).threshold ≤ 1 / 4)
    (hτ : 0 < (chooseFiniteParameters c p n d T ell).radialAccuracy) :
    let f := chooseFiniteParameters c p n d T ell
    ((l + 1 : ℝ) ^ 2 * (2 ^ f.candidateDrawWidth : ℝ)⁻¹) ≤
      (f.radialAccuracy : ℝ) / f.aggregation.candidatesPerBlock := by
  let f := chooseFiniteParameters c p n d T ell
  let S := aggregationSlots p.α
  let x : ℚ := ((8 * n * n * S : ℕ) : ℚ) / (f.threshold * f.radialAccuracy)
  have hS : 0 < S := aggregationSlots_pos hα
  have hx : 0 < x := by dsimp only [x]; exact div_pos (by positivity) (mul_pos hH hτ)
  have hSR : (0 : ℝ) < S := by dsimp only [S]; exact_mod_cast hS
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hTR : (0 : ℝ) < f.radialAccuracy := by exact_mod_cast hτ
  have hHR : (f.threshold : ℝ) ≤ 1 / 4 := by
    have hh := (Rat.cast_le (K := ℝ)).mpr hH'
    norm_num at hh
    exact hh
  have hwidth : f.candidateDrawWidth = MaxCut.clogQ x + 1 := rfl
  have htwo : (2 : ℝ) ^ MaxCut.clogQ x ≤ 2 ^ f.candidateDrawWidth := by
    rw [hwidth]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hbase : (2 : ℝ) ^ MaxCut.clogQ x > 0 := by positivity
  have hinv := (inv_anti₀ hbase htwo).trans (MaxCut.inv_two_pow_clogQ_le hx)
  have hlR : (l + 1 : ℝ) ≤ n := by exact_mod_cast hl
  have hSfull : f.aggregation.candidatesPerBlock = S := rfl
  change (l + 1 : ℝ) ^ 2 * (2 ^ f.candidateDrawWidth : ℝ)⁻¹ ≤ (f.radialAccuracy : ℝ) / S
  calc
    _ ≤ (n : ℝ) ^ 2 * (1 / (x : ℝ)) := by gcongr
    _ = (f.threshold : ℝ) * (f.radialAccuracy : ℝ) / (8 * S) := by
      dsimp only [x]
      push_cast
      have hh : (f.threshold : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
      field_simp
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) hSR]
      have hh := mul_le_mul_of_nonneg_right (show (f.threshold : ℝ) ≤ 8 by linarith only [hHR])
        (mul_nonneg hTR.le hSR.le)
      nlinarith only [hh]

theorem finiteBlockCount_bounds (c : FiniteConstants) (p : Parameters) (n d T ell : ℕ)
    (hα : 0 < p.α) (hα₁ : p.α ≤ 1) (hShape : BlockShape p n T) :
    let b := (chooseFiniteParameters c p n d T ell).block
    4 ≤ n ∧ (1 : ℚ) ≤ p.α * n ∧ 0 < b.layout.records ∧ 0 < b.inliers ∧
    (1 : ℝ) / n ≤ (b.inliers : ℝ) / b.layout.records ∧
    (p.α : ℝ) / 8 ≤ (b.inliers : ℝ) / b.layout.records := by
  let m := n / T
  let k := inlierCount (p.α / 4) m
  have hT : 0 < T := hShape.1
  have hm : T * m = n := Nat.mul_div_cancel' hShape.2.1
  have hmQ : (T : ℚ) * (m : ℚ) = n := by exact_mod_cast hm
  have hmR : (T : ℝ) * (m : ℝ) = n := by exact_mod_cast hm
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hαn : (4 : ℝ) ≤ (p.α : ℝ) * (m : ℝ) := by
    have h := hShape.2.2
    rw [← hmR] at h
    have h' : (T : ℝ) * 4 ≤ (T : ℝ) * ((p.α : ℝ) * (m : ℝ)) := by linarith only [h]
    exact le_of_mul_le_mul_left h' hTR
  have hαnQ : (4 : ℚ) ≤ p.α * (m : ℚ) := by exact_mod_cast hαn
  have hm4 : 4 ≤ m := by
    have hαm := mul_le_mul_of_nonneg_right hα₁ (Nat.cast_nonneg (α := ℚ) m)
    rw [one_mul] at hαm
    exact_mod_cast hαnQ.trans hαm
  have hmn : m ≤ n := Nat.div_le_self n T
  have hkpos : 0 < k := by
    dsimp only [k, inlierCount]
    apply Nat.floor_pos.mpr
    linarith only [hαnQ]
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
  have hmP : 0 < m := by omega
  have hnP : 0 < n := by omega
  have hmR' : (0 : ℝ) < m := by exact_mod_cast hmP
  have hnR' : (0 : ℝ) < n := by exact_mod_cast hnP
  have hFrac : (1 : ℝ) / n ≤ (k : ℝ) / m := by
    have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact (div_le_div_of_nonneg_left (by norm_num) hmR' hmnR).trans (div_le_div_of_nonneg_right hkR hmR'.le)
  have hαF : (p.α : ℝ) / 8 ≤ (k : ℝ) / m := by
    have h := Nat.lt_floor_add_one ((p.α / 4) * (m : ℚ))
    change (p.α / 4) * (m : ℚ) < (k : ℚ) + 1 at h
    have h' := (Rat.cast_lt (K := ℝ)).mpr h
    push_cast at h'
    apply (le_div_iff₀ hmR').mpr
    linarith only [h', hkR]
  have hαN : (1 : ℚ) ≤ p.α * n := by
    have hmN : (m : ℚ) ≤ n := by exact_mod_cast hmn
    exact (by norm_num : (1 : ℚ) ≤ 4).trans (hαnQ.trans (mul_le_mul_of_nonneg_left hmN hα.le))
  exact ⟨hm4.trans hmn, hαN, hmP, hkpos, hFrac, hαF⟩

theorem finiteBlockRank_two_le (p : Parameters) (ht : 2 ≤ p.t) (hα : 0 < p.α) (hα₁ : p.α ≤ 1) :
    2 ≤ finiteSketchRank p := by
  rw [finiteSketchRank_eq p (by omega) hα, rank]
  have htR : (2 : ℝ) ≤ p.t := by exact_mod_cast ht
  have ha : (0 : ℝ) < p.α := by exact_mod_cast hα
  have ha₁ : (p.α : ℝ) ≤ 1 := by exact_mod_cast hα₁
  have hpow : (1 : ℝ) ≤ (p.α : ℝ) ^ (-2 + 2 / (p.t : ℝ)) := by
    have ht' : 0 < (p.t : ℝ) := by linarith only [htR]
    have hdiv : (2 : ℝ) / p.t ≤ 1 := (div_le_iff₀ ht').mpr (by simpa only [one_mul] using htR)
    have he : -2 + 2 / (p.t : ℝ) ≤ 0 := by linarith only [hdiv]
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos ha ha₁ he
  have hlow : (2 : ℝ) ≤ (if p.model = .additive then 12 else 17) *
      (p.α : ℝ) ^ (-2 + 2 / (p.t : ℝ)) := by split <;> nlinarith only [hpow]
  simpa only [Nat.ceil_ofNat] using Nat.ceil_mono hlow

theorem finiteBlockOrder_le_n {p : Parameters} {n d T : ℕ} {C_RIP c_RIP C : ℝ}
    (hC : 1 ≤ C) (hp : p.Valid n d 1) (hShape : BlockShape p n T)
    (hSamples : PreciseSamples C_RIP c_RIP C p n d T) : p.t ≤ n := by
  obtain ⟨hn, _, ht, _, hα, hα₁, _, _, hβ, hβ₁, _, _⟩ := hp
  let r := rank p.model (p.α : ℝ) p.t
  have hr : 2 ≤ r := by
    dsimp only [r]
    rw [← finiteSketchRank_eq p (by omega) hα]
    exact finiteBlockRank_two_le p ht hα hα₁
  let D := subsampleFactor p.t r
  have htD : p.t ≤ D := by
    dsimp only [D, subsampleFactor]
    split
    · omega
    · have hpow := Nat.pow_le_pow_left hr p.t
      have hle := Nat.lt_two_pow_self (n := p.t)
      omega
  have hαR : (0 : ℝ) < p.α := by exact_mod_cast hα
  have hαR₁ : (p.α : ℝ) ≤ 1 := by exact_mod_cast hα₁
  have hβR : (0 : ℝ) < p.β := by exact_mod_cast hβ
  have hβR₁ : (p.β : ℝ) ≤ 1 / 2 := by
    have hh := (Rat.cast_le (K := ℝ)).mpr hβ₁
    norm_num at hh
    exact hh
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 1 ≤ Real.log (3 * (n : ℝ) / p.β) := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos _)
    refine Real.exp_one_lt_three.le.trans ((le_div_iff₀ hβR).mpr ?_)
    linarith only [hnR, hβR₁]
  have hTR : (1 : ℝ) ≤ T := by exact_mod_cast hShape.1
  have hsample : C * (D : ℝ) / (p.α : ℝ) * Real.log (3 * (n : ℝ) / p.β) ≤ (n : ℝ) / T := hSamples.2.2
  have hDn : (D : ℝ) ≤ n := by
    calc
      _ ≤ C * (D : ℝ) := le_mul_of_one_le_left (by positivity) hC
      _ ≤ C * (D : ℝ) / (p.α : ℝ) := by
        exact le_div_self (by positivity) hαR hαR₁
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hL
      _ ≤ _ := hsample
      _ ≤ _ := div_le_self (by positivity) hTR
  exact htD.trans (by exact_mod_cast hDn)

theorem modelMomentScale_one_le (p : Parameters) (ht : 2 ≤ p.t) (hα : 0 < p.α) (hα₁ : p.α ≤ 1) :
    1 ≤ modelMomentScale p := by
  have ha : (0 : ℝ) < p.α := by exact_mod_cast hα
  have ha₁ : (p.α : ℝ) ≤ 1 := by exact_mod_cast hα₁
  have htR : (1 : ℝ) ≤ p.t := by exact_mod_cast (show 1 ≤ p.t by omega)
  unfold modelMomentScale
  have he : -(if p.model = .additive then (0 : ℝ) else 1) / (p.t : ℝ) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg _)
    split <;> norm_num
  have hpow : (1 : ℝ) ≤ (p.α : ℝ) ^ (-(if p.model = .additive then (0 : ℝ) else 1) / (p.t : ℝ)) := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos ha ha₁ he
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr htR) hpow

theorem finiteBlockMomentUpper_eq (c : FiniteConstants) (p : Parameters) (n d T ell : ℕ)
    (ht : 0 < p.t) (heven : Even p.t) (hα : 0 < p.α) :
    ((chooseFiniteParameters c p n d T ell).block.momentUpper : ℝ) =
      (2 * (3 : ℝ) ^ (1 / (p.t : ℝ)) * modelMomentScale p) ^ p.t := by
  have ht' : (p.t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have h3 : ((3 : ℝ) ^ (1 / (p.t : ℝ))) ^ p.t = 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), div_mul_cancel₀ _ ht', Real.rpow_one]
  rw [mul_pow, mul_pow, h3, modelMomentScale_pow p ht heven hα]
  change ((3 * (2 : ℚ) ^ p.t * finiteModelMomentPower p : ℚ) : ℝ) = _
  push_cast
  ring

private theorem real_rationalNormSq {d : ℕ} (x : QPoint d) : (rationalNormSq x : ℝ) = ‖ofRat x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, rationalNormSq, List.sum_ofFn]
  push_cast
  rfl

theorem clipPoint_norm_le {d : ℕ} (R : ℚ) (hR : 0 ≤ R) (x : QPoint d) :
    ‖ofRat (clipPoint R x)‖ ≤ (R : ℝ) := by
  have hR' : (0 : ℝ) ≤ R := by exact_mod_cast hR
  unfold clipPoint
  split
  · rename_i hx
    apply (sq_le_sq₀ (norm_nonneg _) hR').mp
    rw [← real_rationalNormSq]
    exact_mod_cast hx
  · have h0 : ofRat (0 : QPoint d) = 0 := by
      apply PiLp.ext
      intro j
      change ((0 : ℚ) : ℝ) = 0
      exact Rat.cast_zero
    rw [h0, norm_zero]
    exact hR'

theorem subsetMean_of_bounded_norm {m d : ℕ} (X : Data m d) (I : Finset (Fin m))
    (hI : I.Nonempty) {R : ℝ} (h : ∀ i ∈ I, ‖X i‖ ≤ R) : ‖Cited.subsetMean X I‖ ≤ R := by
  have hcard : 0 < (I.card : ℝ) := by exact_mod_cast hI.card_pos
  have hsum : ‖∑ i ∈ I, X i‖ ≤ (I.card : ℝ) * R := by
    calc
      _ ≤ ∑ i ∈ I, ‖X i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ I, R := sum_le_sum h
      _ = _ := by simp
  unfold Cited.subsetMean
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcard)]
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard.le)).trans_eq (by field_simp)

theorem decoderBlockData_sum_eq_subsetMean (a : RawCertificate.Layout) (obs : ℕ → ℕ → ℚ)
    (I : Finset (Fin a.records)) (hI : I.Nonempty) (j : Fin a.dimension) :
    (∑ i ∈ I, (obs i j : ℝ)) = (I.card : ℝ) * (Cited.subsetMean (decoderBlockData a obs) I) j := by
  let l : Vec a.dimension →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single j (1 : ℝ))
  have hl (x : Vec a.dimension) : l x = x j := by simp [l, EuclideanSpace.inner_single_left]
  have hcard : (I.card : ℝ) ≠ 0 := by exact_mod_cast hI.card_pos.ne'
  change (∑ i ∈ I, decoderBlockData a obs i j) = _
  simp_rw [← hl]
  rw [Cited.subsetMean, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul, map_sum]

end ListDecoding
