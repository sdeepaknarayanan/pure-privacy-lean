import SparseMean.Bit.RadiusImpl
import MaxCut.DyadicCat
import MaxCut.Compose

/-!
# The radius draw from fair coins

`RadiusLaw.lean` defines the implemented radius law `implProb` as an exact real mixture
(`implProb_eq_mixture`): level `l` with probability `∝ ĉ_l |I_l|`, then a uniform index of
`I_l`. This file samples it from fair coins, following `sections/sampling/main.tex` (line 50):
categorical sampling with relative tolerance, then `b` bits `J` and the index `⌊M J / 2^b⌋`.

## The machine (`radiusDraw`)

Inputs: rational weights `w l` (the `ĉ_l`) and intervals `iv l = (s, M)`, standing for the
indices `s, …, s + M - 1` (`InIv`).
* The first `q` coins pick a level by `MaxCut.pick` with the exact rational probabilities
  `levelProb l = w l M_l / ∑_{l'} w_{l'} M_{l'}`; the remainder `none` goes to the top level.
* The next `b` coins, read as an integer `J < 2^b`, give the index `s + ⌊M J / 2^b⌋`.

## Main results

* `idxLaw_in`, `idxLaw_out`: inside the interval each index has probability within `2^{-b}` of
  `1/M`; outside a nonempty interval the probability is `0`.
* `radiusLaw_bounds`: with `(L + 1) 2^{-q} ≤ η p₀` and `M_l 2^{-b} ≤ β`, the coin law is
  within the factors `(1 - η)(1 - β)` and `(1 + η)(1 + β)` of the exact mixture `mixProb`. Here
  `p₀` is a lower bound on the probabilities of the levels with nonempty intervals. Empty levels
  have probability `0` and are never drawn; the remainder mass `≤ (L + 1) 2^{-q}` lands on the
  top level and is absorbed in the factor `1 + η`.
* `radiusLaw_envelope`: with `η = β = ζ/4` and `0 ≤ ζ ≤ 2`, pointwise within `e^{±ζ}`.
* `implProb_eq_mixProb`: `mixProb` is `implProb` when `ĉ = w` and `I_l` is the interval `iv l`.
* `radiusCoins_dp`, `radiusCoins_le_exact`, `exact_le_radiusCoins`, `radiusCoins_out`: under a
  `LevelHyp` with privacy `ε_rad = a ⌈8(Δ + 4γ)⌉₊/4 + 4τ` (`implLaw_dp`), the coin law is
  `(ε_rad + 2ζ, 0)`-differentially private and pointwise within `e^{±(κ + ζ)}`,
  `κ = 2τ + a(4γ + 1/8)`, of the exact exponential mechanism, and vanishes beyond the range.
* `radiusCoins_dp_bits`, `radiusCoins_envelope_bits`: the same with the explicit budget
  `q = ⌈log₂ ⌈4(L + 1)/(ζ p₀)⌉⌉` (`levelBits`) and `b = ⌈log₂ ⌈4N/ζ⌉⌉` (`indexBits`), `N` the
  number of indices, for `0 < ζ ≤ 2` and `p₀ > 0`.
-/

open Finset
open scoped ENNReal
open SBM1694FiniteWalk PurePrivacy1694.SBM

namespace SparseMean.Bit

/-! ### Near-uniform indices: counting -/

/-- `⌈c T / M⌉`, as a natural number. -/
def ceilIdx (M T c : ℕ) : ℕ := (c * T + M - 1) / M

lemma div_lt_iff_lt_ceilIdx {M T : ℕ} (hM : 0 < M) (hT : 0 < T) (t c : ℕ) :
    M * t / T < c ↔ t < ceilIdx M T c := by
  rw [Nat.div_lt_iff_lt_mul hT, ceilIdx, Nat.lt_iff_add_one_le (m := t),
    Nat.le_div_iff_mul_le hM, add_mul, one_mul, mul_comm M t]
  omega

lemma mul_ceilIdx_le (M T c : ℕ) : M * ceilIdx M T c ≤ c * T + M - 1 :=
  Nat.mul_div_le _ _

lemma le_mul_ceilIdx {M : ℕ} (hM : 0 < M) (T c : ℕ) : c * T ≤ M * ceilIdx M T c := by
  have h := Nat.lt_mul_div_succ (c * T + M - 1) hM
  rw [ceilIdx]
  rw [mul_add, mul_one] at h
  omega

lemma ceilIdx_le {M : ℕ} (hM : 0 < M) (T : ℕ) {c : ℕ} (hc : c ≤ M) : ceilIdx M T c ≤ T := by
  rw [ceilIdx, Nat.div_le_iff_le_mul_add_pred hM]
  have : c * T ≤ M * T := Nat.mul_le_mul_right T hc
  omega

lemma ceilIdx_mono (M T : ℕ) {c c' : ℕ} (h : c ≤ c') : ceilIdx M T c ≤ ceilIdx M T c' := by
  unfold ceilIdx
  refine Nat.div_le_div_right ?_
  have : c * T ≤ c' * T := Nat.mul_le_mul_right T h
  omega

lemma filter_div_eq {M T k : ℕ} (hM : 0 < M) (hT : 0 < T) (hk : k < M) :
    (range T).filter (fun t => M * t / T = k) = Ico (ceilIdx M T k) (ceilIdx M T (k + 1)) := by
  ext t
  simp only [mem_filter, mem_range, mem_Ico]
  have h1 := div_lt_iff_lt_ceilIdx hM hT t k
  have h2 := div_lt_iff_lt_ceilIdx hM hT t (k + 1)
  have h3 := ceilIdx_le hM T (show k + 1 ≤ M by omega)
  omega

/-- The count `c` of a fiber satisfies `T - M < M c < T + M`. -/
lemma count_bounds {M : ℕ} (hM : 0 < M) (T k : ℕ) :
    T < M * (ceilIdx M T (k + 1) - ceilIdx M T k) + M ∧
      M * (ceilIdx M T (k + 1) - ceilIdx M T k) < T + M := by
  have h0 := mul_ceilIdx_le M T k
  have h1 := mul_ceilIdx_le M T (k + 1)
  have h2 := le_mul_ceilIdx hM T k
  have h3 := le_mul_ceilIdx hM T (k + 1)
  have hm := ceilIdx_mono M T (Nat.le_succ k)
  have hm' : M * ceilIdx M T k ≤ M * ceilIdx M T (k + 1) := Nat.mul_le_mul_left M hm
  rw [Nat.mul_sub, add_mul, one_mul] at *
  omega

/-! ### The machine -/

/-- An interval `iv = (s, M)` stands for the indices `s, s + 1, …, s + M - 1`. -/
def InIv (iv : ℕ × ℕ) (n : ℕ) : Prop := iv.1 ≤ n ∧ n < iv.1 + iv.2

instance (iv : ℕ × ℕ) : DecidablePred (InIv iv) := fun n => by
  unfold InIv
  infer_instance

variable {L : ℕ}

/-- The unnormalized level mass `ĉ_l |I_l|`. -/
def levelMass (w : Fin (L + 1) → ℚ) (iv : Fin (L + 1) → ℕ × ℕ) (l : Fin (L + 1)) : ℚ :=
  w l * (iv l).2

/-- The normalizer `∑_l ĉ_l |I_l|`. -/
def levelTotal (w : Fin (L + 1) → ℚ) (iv : Fin (L + 1) → ℕ × ℕ) : ℚ :=
  ∑ l, levelMass w iv l

/-- The exact rational level probabilities `ĉ_l |I_l| / ∑_{l'} ĉ_{l'} |I_{l'}|`. -/
def levelProb (w : Fin (L + 1) → ℚ) (iv : Fin (L + 1) → ℕ × ℕ) (l : Fin (L + 1)) : ℚ :=
  levelMass w iv l / levelTotal w iv

/-- The `b`-bit integer read from the first `b` coins (little-endian). -/
def bitsVal (b : ℕ) (r : List Bool) : ℕ :=
  (blockEquivFin b (MaxCut.blockOf b r)).val

/-- The near-uniform index of the interval `(s, M)` from a `b`-bit integer `J`:
`s + ⌊M J / 2^b⌋`. -/
def indexDraw (iv : ℕ × ℕ) (b J : ℕ) : ℕ :=
  iv.1 + iv.2 * J / 2 ^ b

/-- The level of an outcome of `pick`: the remainder `none` goes to the top level. -/
def levelOf (o : Option (Fin (L + 1))) : Fin (L + 1) :=
  o.getD (Fin.last L)

/-- **The radius draw from fair coins.** The first `q` coins pick a level with the rational
probabilities `levelProb` (`MaxCut.pick`, remainder to the top level); the next `b` coins give a
near-uniform index of that level's interval. -/
def radiusDraw (w : Fin (L + 1) → ℚ) (iv : Fin (L + 1) → ℕ × ℕ) (q b : ℕ) (coins : List Bool) :
    ℕ :=
  indexDraw (iv (levelOf (MaxCut.pick q (levelProb w iv) (MaxCut.blockOf q (coins.take q))))) b
    (bitsVal b (coins.drop q))

/-- The law of the radius draw under `q + b` fair coins. -/
noncomputable def radiusLaw (w : Fin (L + 1) → ℚ) (iv : Fin (L + 1) → ℕ × ℕ) (q b : ℕ) :
    PMF ℕ :=
  (MaxCut.coins (q + b)).map (radiusDraw w iv q b)

/-- The exact mixture: level `l` with probability `levelProb l`, then a uniform index of its
interval. -/
noncomputable def mixProb (w : Fin (L + 1) → ℚ) (iv : Fin (L + 1) → ℕ × ℕ) (n : ℕ) : ℝ :=
  ∑ l, (levelProb w iv l : ℝ) * (if InIv (iv l) n then (((iv l).2 : ℕ) : ℝ)⁻¹ else 0)

/-! ### The index law -/

/-- The law of `indexDraw` on a uniform `b`-bit integer. -/
noncomputable def idxLaw (iv : ℕ × ℕ) (b : ℕ) : PMF ℕ :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ b))).map fun t => indexDraw iv b t.val

theorem coins_map_index (iv : ℕ × ℕ) (b : ℕ) :
    (MaxCut.coins b).map (fun r => indexDraw iv b (bitsVal b r)) = idxLaw iv b := by
  have h : (fun r => indexDraw iv b (bitsVal b r)) =
      (fun t : Fin (2 ^ b) => indexDraw iv b t.val) ∘ (blockEquivFin b) ∘ (MaxCut.blockOf b) :=
    rfl
  rw [h, ← PMF.map_comp, ← PMF.map_comp, MaxCut.coins_map_blockOf, blockEquivFin_uniform]
  rfl

lemma card_filter_fin (T : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (univ.filter fun t : Fin T => P t).card = ((range T).filter P).card := by
  rw [card_filter, card_filter, Fin.sum_univ_eq_sum_range (fun i => if P i then 1 else 0)]

theorem idxLaw_toReal (iv : ℕ × ℕ) (b n : ℕ) :
    (idxLaw iv b n).toReal =
      (((range (2 ^ b)).filter fun t => indexDraw iv b t = n).card : ℝ) / 2 ^ b := by
  rw [idxLaw, PMF.map_apply, tsum_fintype]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [← sum_filter, sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
  simp_rw [eq_comm (a := n)]
  rw [card_filter_fin (2 ^ b) (fun t => indexDraw iv b t = n)]
  simp [div_eq_mul_inv]

/-- Outside a nonempty interval the index law vanishes. -/
theorem idxLaw_out {iv : ℕ × ℕ} (hM : 0 < iv.2) (b : ℕ) {n : ℕ} (hn : ¬ InIv iv n) :
    (idxLaw iv b n).toReal = 0 := by
  rw [idxLaw_toReal]
  have hT : 0 < 2 ^ b := Nat.two_pow_pos b
  have hempty : (range (2 ^ b)).filter (fun t => indexDraw iv b t = n) = ∅ := by
    refine filter_eq_empty_iff.mpr fun t ht heq => hn ?_
    have hlt : iv.2 * t / 2 ^ b < iv.2 := by
      rw [Nat.div_lt_iff_lt_mul hT]
      exact Nat.mul_lt_mul_of_pos_left (mem_range.mp ht) hM
    unfold indexDraw at heq
    unfold InIv
    generalize iv.2 * t / 2 ^ b = d at hlt heq
    omega
  rw [hempty, card_empty]
  simp

lemma fiber_eq {iv : ℕ × ℕ} (b : ℕ) {n : ℕ} (hn : InIv iv n) :
    (range (2 ^ b)).filter (fun t => indexDraw iv b t = n) =
      Ico (ceilIdx iv.2 (2 ^ b) (n - iv.1)) (ceilIdx iv.2 (2 ^ b) (n - iv.1 + 1)) := by
  obtain ⟨h1, h2⟩ := hn
  rw [← filter_div_eq (by omega) (Nat.two_pow_pos b) (by omega)]
  refine filter_congr fun t _ => ?_
  unfold indexDraw
  omega

/-- Inside the interval, each index has probability within `2^{-b}` of `1/M`. -/
theorem idxLaw_in {iv : ℕ × ℕ} (b : ℕ) {n : ℕ} (hn : InIv iv n) :
    ((iv.2 : ℕ) : ℝ)⁻¹ - ((2 : ℝ) ^ b)⁻¹ ≤ (idxLaw iv b n).toReal ∧
      (idxLaw iv b n).toReal ≤ ((iv.2 : ℕ) : ℝ)⁻¹ + ((2 : ℝ) ^ b)⁻¹ := by
  have hM : 0 < iv.2 := by
    obtain ⟨h1, h2⟩ := hn
    omega
  rw [idxLaw_toReal, fiber_eq b hn, Nat.card_Ico]
  set c := ceilIdx iv.2 (2 ^ b) (n - iv.1 + 1) - ceilIdx iv.2 (2 ^ b) (n - iv.1)
  obtain ⟨hc1, hc2⟩ := count_bounds hM (2 ^ b) (n - iv.1)
  have hr1 : ((2 : ℝ) ^ b) < (iv.2 : ℝ) * c + iv.2 := by exact_mod_cast hc1
  have hr2 : (iv.2 : ℝ) * c < (2 : ℝ) ^ b + iv.2 := by exact_mod_cast hc2
  have hMr : (0 : ℝ) < iv.2 := by exact_mod_cast hM
  have hTr : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have e1 : (c : ℝ) / 2 ^ b - (((iv.2 : ℕ) : ℝ)⁻¹ + ((2 : ℝ) ^ b)⁻¹) =
      ((iv.2 : ℝ) * c - (2 ^ b + iv.2)) / ((iv.2 : ℝ) * 2 ^ b) := by
    field_simp
  have e2 : (((iv.2 : ℕ) : ℝ)⁻¹ - ((2 : ℝ) ^ b)⁻¹) - (c : ℝ) / 2 ^ b =
      ((2 ^ b - iv.2) - (iv.2 : ℝ) * c) / ((iv.2 : ℝ) * 2 ^ b) := by
    field_simp
  have hd : (0 : ℝ) < (iv.2 : ℝ) * 2 ^ b := mul_pos hMr hTr
  constructor
  · have : ((2 ^ b - iv.2) - (iv.2 : ℝ) * c) / ((iv.2 : ℝ) * 2 ^ b) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    linarith
  · have : ((iv.2 : ℝ) * c - (2 ^ b + iv.2)) / ((iv.2 : ℝ) * 2 ^ b) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    linarith

/-! ### The law as a mixture -/

section Law

variable {w : Fin (L + 1) → ℚ} {iv : Fin (L + 1) → ℕ × ℕ} {q b : ℕ}

/-- The coin law: the rounded level law of `pick`, then the index law of the chosen level. -/
theorem radiusLaw_eq (hsum : (transitionCounts q (levelProb w iv)).sum = 2 ^ q) :
    radiusLaw w iv q b =
      (roundedOptionLaw q (levelProb w iv) hsum).bind fun o => idxLaw (iv (levelOf o)) b := by
  have h1 := MaxCut.coins_take_drop q b fun r r' =>
    indexDraw (iv (levelOf (MaxCut.pick q (levelProb w iv) (MaxCut.blockOf q r)))) b
      (bitsVal b r')
  unfold radiusLaw
  rw [show radiusDraw w iv q b = fun l => indexDraw (iv (levelOf (MaxCut.pick q (levelProb w iv)
      (MaxCut.blockOf q (l.take q))))) b (bitsVal b (l.drop q)) from rfl, h1]
  simp_rw [coins_map_index]
  rw [← MaxCut.blockLaw_map_pick q _ hsum, ← MaxCut.coins_map_blockOf q, PMF.map_comp,
    PMF.bind_map]
  rfl

/-- The coin law as a real mixture over the outcomes of `pick`. -/
theorem radiusLaw_toReal (hsum : (transitionCounts q (levelProb w iv)).sum = 2 ^ q) (n : ℕ) :
    (radiusLaw w iv q b n).toReal =
      mass (roundedOptionLaw q (levelProb w iv) hsum) none *
          (idxLaw (iv (Fin.last L)) b n).toReal +
        ∑ l, mass (roundedOptionLaw q (levelProb w iv) hsum) (some l) *
          (idxLaw (iv l) b n).toReal := by
  rw [radiusLaw_eq hsum, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun o _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _), Fintype.sum_option]
  simp only [ENNReal.toReal_mul, mass, levelOf, Option.getD_none, Option.getD_some]

end Law

/-! ### The rational level probabilities -/

section Levels

variable {w : Fin (L + 1) → ℚ} {iv : Fin (L + 1) → ℕ × ℕ}

lemma levelTotal_nonneg (hw : ∀ l, 0 ≤ w l) : 0 ≤ levelTotal w iv :=
  sum_nonneg fun l _ => mul_nonneg (hw l) (Nat.cast_nonneg _)

lemma levelProb_nonneg (hw : ∀ l, 0 ≤ w l) (l : Fin (L + 1)) : 0 ≤ levelProb w iv l :=
  div_nonneg (mul_nonneg (hw l) (Nat.cast_nonneg _)) (levelTotal_nonneg hw)

lemma sum_levelProb (hZ : 0 < levelTotal w iv) : ∑ l, (levelProb w iv l : ℝ) = 1 := by
  have h : ∑ l, levelProb w iv l = 1 := by
    simp only [levelProb]
    rw [← sum_div]
    exact div_self hZ.ne'
  exact_mod_cast h

lemma levelProb_eq_zero (l : Fin (L + 1)) (h : (iv l).2 = 0) : levelProb w iv l = 0 := by
  simp [levelProb, levelMass, h]

variable (q : ℕ)

lemma mass_some (hsum : (transitionCounts q (levelProb w iv)).sum = 2 ^ q) (l : Fin (L + 1)) :
    mass (roundedOptionLaw q (levelProb w iv) hsum) (some l) =
      (dyadicProbability q (levelProb w iv l) : ℝ) := by
  rw [roundedOptionLaw_mass]
  rfl

lemma dyadic_bounds (hw : ∀ l, 0 ≤ w l) (l : Fin (L + 1)) :
    0 ≤ (dyadicProbability q (levelProb w iv l) : ℝ) ∧
      (dyadicProbability q (levelProb w iv l) : ℝ) ≤ levelProb w iv l ∧
      (levelProb w iv l : ℝ) - dyadicProbability q (levelProb w iv l) ≤ ((2 : ℝ) ^ q)⁻¹ := by
  have h := dyadicProbability_bounds q (levelProb w iv l) (levelProb w iv l) 0
    (by exact_mod_cast levelProb_nonneg hw l) le_rfl (by simp)
  refine ⟨by exact_mod_cast dyadicProbability_nonneg q _, h.1, by linarith [h.2]⟩

/-- The remainder mass of `pick` is at most `(L + 1) 2^{-q}`. -/
lemma mass_none_le (hw : ∀ l, 0 ≤ w l) (hZ : 0 < levelTotal w iv)
    (hsum : (transitionCounts q (levelProb w iv)).sum = 2 ^ q) :
    mass (roundedOptionLaw q (levelProb w iv) hsum) none ≤ ((L : ℝ) + 1) * ((2 : ℝ) ^ q)⁻¹ := by
  rw [roundedOptionLaw_mass]
  simp only [withRemainder]
  have h2 : ∑ l, ((levelProb w iv l : ℝ) - dyadicProbability q (levelProb w iv l)) ≤
      ((L : ℝ) + 1) * ((2 : ℝ) ^ q)⁻¹ := by
    calc ∑ l, ((levelProb w iv l : ℝ) - dyadicProbability q (levelProb w iv l))
        ≤ ∑ _l : Fin (L + 1), ((2 : ℝ) ^ q)⁻¹ :=
          sum_le_sum fun l _ => (dyadic_bounds q hw l).2.2
      _ = ((L : ℝ) + 1) * ((2 : ℝ) ^ q)⁻¹ := by simp
  rw [sum_sub_distrib, sum_levelProb hZ] at h2
  exact h2

end Levels

/-! ### Termwise bounds -/

section Terms

/-- The indicator weight `[n ∈ I] / M` of the uniform law on an interval. -/
noncomputable def unifAt (iv : ℕ × ℕ) (n : ℕ) : ℝ :=
  if InIv iv n then ((iv.2 : ℕ) : ℝ)⁻¹ else 0

lemma unifAt_nonneg (iv : ℕ × ℕ) (n : ℕ) : 0 ≤ unifAt iv n := by
  unfold unifAt
  split_ifs <;> positivity

lemma inv_add_inv_le {M T β : ℝ} (hM : 0 < M) (h : M * T⁻¹ ≤ β) :
    M⁻¹ + T⁻¹ ≤ (1 + β) * M⁻¹ := by
  have e : T⁻¹ = (M * T⁻¹) * M⁻¹ := by field_simp
  have := mul_le_mul_of_nonneg_right h (inv_pos.mpr hM).le
  linarith

lemma le_inv_sub_inv {M T β : ℝ} (hM : 0 < M) (h : M * T⁻¹ ≤ β) :
    (1 - β) * M⁻¹ ≤ M⁻¹ - T⁻¹ := by
  have e : T⁻¹ = (M * T⁻¹) * M⁻¹ := by field_simp
  have := mul_le_mul_of_nonneg_right h (inv_pos.mpr hM).le
  linarith

variable (iv : ℕ × ℕ) (b n : ℕ) {β : ℝ} (hb : (iv.2 : ℝ) * ((2 : ℝ) ^ b)⁻¹ ≤ β)
include hb

/-- A level term of the coin law is at most `(1 + β)` times the exact term. -/
lemma term_upper (hβ0 : 0 ≤ β) {d lo : ℝ} (hd0 : 0 ≤ d) (hdl : d ≤ lo) (hz : iv.2 = 0 → d = 0) :
    d * (idxLaw iv b n).toReal ≤ (1 + β) * (lo * unifAt iv n) := by
  have hlo : 0 ≤ lo := hd0.trans hdl
  rcases Nat.eq_zero_or_pos iv.2 with h0 | hM
  · rw [hz h0, zero_mul]
    exact mul_nonneg (by linarith) (mul_nonneg hlo (unifAt_nonneg iv n))
  · unfold unifAt
    by_cases hn : InIv iv n
    · rw [ite_eq_left hn]
      have hMr : (0 : ℝ) < iv.2 := by exact_mod_cast hM
      have hK := (idxLaw_in b hn).2.trans (inv_add_inv_le hMr hb)
      calc d * (idxLaw iv b n).toReal ≤ lo * ((1 + β) * ((iv.2 : ℕ) : ℝ)⁻¹) :=
            mul_le_mul hdl hK ENNReal.toReal_nonneg hlo
        _ = (1 + β) * (lo * ((iv.2 : ℕ) : ℝ)⁻¹) := by ring
    · rw [ite_eq_right hn, idxLaw_out hM b hn]
      simp

/-- The remainder term is at most `η (1 + β)` times the exact top-level term. -/
lemma none_upper (hM : 0 < iv.2) {m lo p₀ η : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ η * p₀)
    (hp : p₀ ≤ lo) (hη : 0 ≤ η) :
    m * (idxLaw iv b n).toReal ≤ η * (1 + β) * (lo * unifAt iv n) := by
  unfold unifAt
  by_cases hn : InIv iv n
  · rw [ite_eq_left hn]
    have hMr : (0 : ℝ) < iv.2 := by exact_mod_cast hM
    have hK := (idxLaw_in b hn).2.trans (inv_add_inv_le hMr hb)
    have hm' : m ≤ η * lo := hm.trans (mul_le_mul_of_nonneg_left hp hη)
    calc m * (idxLaw iv b n).toReal ≤ (η * lo) * ((1 + β) * ((iv.2 : ℕ) : ℝ)⁻¹) :=
          mul_le_mul hm' hK ENNReal.toReal_nonneg (hm0.trans hm')
      _ = η * (1 + β) * (lo * ((iv.2 : ℕ) : ℝ)⁻¹) := by ring
  · rw [ite_eq_right hn, idxLaw_out hM b hn]
    simp

/-- A level term of the coin law is at least `(1 - η)(1 - β)` times the exact term. -/
lemma term_lower {d lo p₀ η ε : ℝ} (hd0 : 0 ≤ d) (hdl : lo - d ≤ ε) (hε : ε ≤ η * p₀)
    (hp : 0 < iv.2 → p₀ ≤ lo) (hη0 : 0 ≤ η) (hβ1 : β ≤ 1) :
    (1 - η) * (1 - β) * (lo * unifAt iv n) ≤ d * (idxLaw iv b n).toReal := by
  unfold unifAt
  by_cases hn : InIv iv n
  · rw [ite_eq_left hn]
    have hM : 0 < iv.2 := by
      obtain ⟨h1, h2⟩ := hn
      omega
    have hMr : (0 : ℝ) < iv.2 := by exact_mod_cast hM
    have hK := (le_inv_sub_inv hMr hb).trans (idxLaw_in b hn).1
    have hd : (1 - η) * lo ≤ d := by
      have := mul_le_mul_of_nonneg_left (hp hM) hη0
      linarith
    calc (1 - η) * (1 - β) * (lo * ((iv.2 : ℕ) : ℝ)⁻¹)
        = ((1 - η) * lo) * ((1 - β) * ((iv.2 : ℕ) : ℝ)⁻¹) := by ring
      _ ≤ d * (idxLaw iv b n).toReal :=
          mul_le_mul hd hK (mul_nonneg (by linarith) (inv_pos.mpr hMr).le) hd0
  · rw [ite_eq_right hn]
    simp only [mul_zero]
    exact mul_nonneg hd0 ENNReal.toReal_nonneg

end Terms

/-! ### The envelope -/

section Envelope

variable {w : Fin (L + 1) → ℚ} {iv : Fin (L + 1) → ℕ × ℕ} {q b : ℕ}

lemma dyadic_zero_of_empty (q : ℕ) (l : Fin (L + 1)) (h : (iv l).2 = 0) :
    (dyadicProbability q (levelProb w iv l) : ℝ) = 0 := by
  rw [levelProb_eq_zero l h]
  simp [dyadicProbability, dyadicCount]

/-- **The coin law against the exact mixture, with tolerances `η` and `β`.** If the remainder
mass `(L + 1) 2^{-q}` is at most `η p₀`, where `p₀` bounds the nonempty level probabilities
from below, and `M_l 2^{-b} ≤ β` for every level, then the coin law is within the factors
`(1 - η)(1 - β)` and `(1 + η)(1 + β)` of the exact mixture. -/
theorem radiusLaw_bounds (hw : ∀ l, 0 ≤ w l) (hZ : 0 < levelTotal w iv)
    (htop : 0 < (iv (Fin.last L)).2) {p₀ η β : ℝ}
    (hp₀ : ∀ l, 0 < (iv l).2 → p₀ ≤ levelProb w iv l) (hη0 : 0 ≤ η) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (hq : ((L : ℝ) + 1) * ((2 : ℝ) ^ q)⁻¹ ≤ η * p₀)
    (hb : ∀ l, ((iv l).2 : ℝ) * ((2 : ℝ) ^ b)⁻¹ ≤ β) (n : ℕ) :
    (1 - η) * (1 - β) * mixProb w iv n ≤ (radiusLaw w iv q b n).toReal ∧
      (radiusLaw w iv q b n).toReal ≤ (1 + η) * (1 + β) * mixProb w iv n := by
  have hlo : ∀ l, (0 : ℝ) ≤ levelProb w iv l := fun l => by exact_mod_cast levelProb_nonneg hw l
  have hsum := MaxCut.transitionCounts_sum_of q (levelProb w iv) (levelProb_nonneg hw)
    (sum_levelProb hZ).le
  have hmix : mixProb w iv n = ∑ l, (levelProb w iv l : ℝ) * unifAt (iv l) n := rfl
  rw [radiusLaw_toReal hsum, hmix]
  simp only [mass_some q hsum]
  have hm0 := mass_nonneg (roundedOptionLaw q (levelProb w iv) hsum) none
  have hm := (mass_none_le q hw hZ hsum).trans hq
  have h2q : ((2 : ℝ) ^ q)⁻¹ ≤ η * p₀ := by
    refine le_trans ?_ hq
    have : (0 : ℝ) ≤ ((2 : ℝ) ^ q)⁻¹ := by positivity
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith
  constructor
  · rw [mul_sum]
    refine le_trans (sum_le_sum fun l _ => term_lower (iv l) b n (hb l)
      (dyadic_bounds q hw l).1 (dyadic_bounds q hw l).2.2 h2q (hp₀ l) hη0 hβ1) ?_
    exact le_add_of_nonneg_left (mul_nonneg hm0 ENNReal.toReal_nonneg)
  · have htopterm : (levelProb w iv (Fin.last L) : ℝ) * unifAt (iv (Fin.last L)) n ≤
        ∑ l, (levelProb w iv l : ℝ) * unifAt (iv l) n :=
      single_le_sum (fun l _ => mul_nonneg (hlo l) (unifAt_nonneg _ _)) (mem_univ _)
    have h1 := none_upper (iv (Fin.last L)) b n (hb _) htop hm0 hm (hp₀ _ htop) hη0
    have h2 : ∑ l, (dyadicProbability q (levelProb w iv l) : ℝ) * (idxLaw (iv l) b n).toReal ≤
        ∑ l, (1 + β) * ((levelProb w iv l : ℝ) * unifAt (iv l) n) :=
      sum_le_sum fun l _ => term_upper (iv l) b n (hb l) hβ0 (dyadic_bounds q hw l).1
        (dyadic_bounds q hw l).2.1 (dyadic_zero_of_empty q l)
    rw [← mul_sum] at h2
    have h3 := mul_le_mul_of_nonneg_left htopterm (mul_nonneg hη0 (by linarith : (0 : ℝ) ≤ 1 + β))
    nlinarith

/-- `e^{-2x} ≤ 1 - x` for `0 ≤ x ≤ 1/2`. -/
lemma exp_neg_two_mul_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-(2 * x)) ≤ 1 - x := by
  have h := Real.add_one_le_exp (2 * x)
  have h1 : 1 ≤ (1 - x) * Real.exp (2 * x) := by
    have := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ 1 - x)
    nlinarith
  have h2 : Real.exp (-(2 * x)) * Real.exp (2 * x) = 1 := by
    rw [← Real.exp_add]
    simp
  have h3 := Real.exp_pos (-(2 * x))
  nlinarith

/-- `(1 + ζ/4)^2 ≤ e^{ζ}`. -/
lemma one_add_sq_le_exp {ζ : ℝ} (hζ : 0 ≤ ζ) : (1 + ζ / 4) * (1 + ζ / 4) ≤ Real.exp ζ := by
  have h := Real.add_one_le_exp (ζ / 4)
  have h2 : Real.exp (ζ / 4) * Real.exp (ζ / 4) ≤ Real.exp ζ := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have h0 : (0 : ℝ) ≤ 1 + ζ / 4 := by linarith
  have := mul_le_mul h h (by linarith) (Real.exp_pos _).le
  linarith

/-- `e^{-ζ} ≤ (1 - ζ/4)^2` for `0 ≤ ζ ≤ 2`. -/
lemma exp_neg_le_one_sub_sq {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ2 : ζ ≤ 2) :
    Real.exp (-ζ) ≤ (1 - ζ / 4) * (1 - ζ / 4) := by
  have h := exp_neg_two_mul_le (x := ζ / 4) (by linarith) (by linarith)
  have e : Real.exp (-ζ) = Real.exp (-(2 * (ζ / 4))) * Real.exp (-(2 * (ζ / 4))) := by
    rw [← Real.exp_add]
    ring_nf
  rw [e]
  exact mul_le_mul h h (Real.exp_pos _).le (by linarith)

/-- **The coin law is within `e^{±ζ}` of the exact mixture.** Conditions:
`(L + 1) 2^{-q} ≤ (ζ/4) p₀` and `M_l 2^{-b} ≤ ζ/4` for every level, `0 ≤ ζ ≤ 2`. -/
theorem radiusLaw_envelope (hw : ∀ l, 0 ≤ w l) (hZ : 0 < levelTotal w iv)
    (htop : 0 < (iv (Fin.last L)).2) {p₀ ζ : ℝ}
    (hp₀ : ∀ l, 0 < (iv l).2 → p₀ ≤ levelProb w iv l) (hζ0 : 0 ≤ ζ) (hζ2 : ζ ≤ 2)
    (hq : ((L : ℝ) + 1) * ((2 : ℝ) ^ q)⁻¹ ≤ ζ / 4 * p₀)
    (hb : ∀ l, ((iv l).2 : ℝ) * ((2 : ℝ) ^ b)⁻¹ ≤ ζ / 4) (n : ℕ) :
    Real.exp (-ζ) * mixProb w iv n ≤ (radiusLaw w iv q b n).toReal ∧
      (radiusLaw w iv q b n).toReal ≤ Real.exp ζ * mixProb w iv n := by
  have h := radiusLaw_bounds hw hZ htop hp₀ (by linarith) (by linarith) (by linarith) hq hb n
  have hmix : 0 ≤ mixProb w iv n := sum_nonneg fun l _ =>
    mul_nonneg (by exact_mod_cast levelProb_nonneg hw l) (unifAt_nonneg _ _)
  exact ⟨(mul_le_mul_of_nonneg_right (exp_neg_le_one_sub_sq hζ0 hζ2) hmix).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_right (one_add_sq_le_exp hζ0) hmix)⟩

end Envelope

/-! ### The mixture is the implemented law of `RadiusLaw` -/

section Link

variable {D : Type*} {N : ℕ}

lemma card_eq_of_iv (I : Finset (Fin N)) (iv : ℕ × ℕ) (hI : ∀ j : Fin N, j ∈ I ↔ InIv iv j)
    (hN : iv.1 + iv.2 ≤ N) : I.card = iv.2 := by
  have hmap : I.map Fin.valEmbedding = Ico iv.1 (iv.1 + iv.2) := by
    ext n
    simp only [mem_map, Fin.valEmbedding_apply, mem_Ico]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact (hI j).mp hj
    · intro h
      exact ⟨⟨n, by omega⟩, (hI _).mpr h, rfl⟩
  rw [← card_map Fin.valEmbedding, hmap, Nat.card_Ico]
  omega

/-- If the implemented weights are the rationals `w` and the level sets are the intervals `iv`,
the implemented law `implProb` is the mixture `mixProb`. -/
theorem implProb_eq_mixProb {ĉ : D → Fin (L + 1) → ℝ} {I : D → Fin (L + 1) → Finset (Fin N)}
    (x : D) (w : Fin (L + 1) → ℚ) (iv : Fin (L + 1) → ℕ × ℕ) (hĉ : ∀ l, ĉ x l = w l)
    (hI : ∀ l (j : Fin N), j ∈ I x l ↔ InIv (iv l) j) (hN : ∀ l, (iv l).1 + (iv l).2 ≤ N)
    (j : Fin N) : implProb ĉ I x j = mixProb w iv j := by
  have hcard : ∀ l, ((I x l).card : ℝ) = (((iv l).2 : ℕ) : ℝ) := fun l => by
    rw [card_eq_of_iv _ _ (hI l) (hN l)]
  have hden : ∑ j', implWeight ĉ I x j' = (levelTotal w iv : ℝ) := by
    rw [LevelHyp.sum_implWeight]
    simp only [levelTotal, levelMass]
    push_cast
    exact sum_congr rfl fun l _ => by rw [hĉ, hcard]
  rw [LevelHyp.implProb_eq_mixture, hden]
  refine sum_congr rfl fun l _ => ?_
  rw [hcard, hĉ]
  have hlp : (levelProb w iv l : ℝ) = (w l : ℝ) * (((iv l).2 : ℕ) : ℝ) / levelTotal w iv := by
    simp only [levelProb, levelMass]
    push_cast
    rfl
  rw [hlp]
  by_cases hj : j ∈ I x l
  · rw [ite_eq_left hj, ite_eq_left ((hI l j).mp hj)]
  · rw [ite_eq_right hj, ite_eq_right fun h => hj ((hI l j).mpr h)]

/-- The mixture vanishes beyond the index range. -/
theorem mixProb_eq_zero (w : Fin (L + 1) → ℚ) (iv : Fin (L + 1) → ℕ × ℕ)
    (hN : ∀ l, (iv l).1 + (iv l).2 ≤ N) {n : ℕ} (hn : N ≤ n) : mixProb w iv n = 0 := by
  refine sum_eq_zero fun l _ => ?_
  have : ¬ InIv (iv l) n := fun h => by
    have := hN l
    unfold InIv at h
    omega
  rw [ite_eq_right this, mul_zero]

end Link

/-! ### Privacy and accuracy of the coin law -/

section Consequences

variable {D : Type*} {N : ℕ} {Adj : D → D → Prop} {a γ τ Δ : ℝ} {Γ : D → Fin N → ℝ}
  {ĉ : D → Fin (L + 1) → ℝ} {I : D → Fin (L + 1) → Finset (Fin N)}

/-- The machine's rational inputs represent the level weights and level sets of `RadiusLaw`. -/
structure CoinHyp (ĉ : D → Fin (L + 1) → ℝ) (I : D → Fin (L + 1) → Finset (Fin N))
    (w : D → Fin (L + 1) → ℚ) (iv : D → Fin (L + 1) → ℕ × ℕ) : Prop where
  weight : ∀ x l, ĉ x l = w x l
  mem : ∀ x l (j : Fin N), j ∈ I x l ↔ InIv (iv x l) j
  inRange : ∀ x l, (iv x l).1 + (iv x l).2 ≤ N

variable {w : D → Fin (L + 1) → ℚ} {iv : D → Fin (L + 1) → ℕ × ℕ}
  (h : LevelHyp Adj L a γ τ Δ Γ ĉ I) (hc : CoinHyp ĉ I w iv)
include h hc

lemma CoinHyp.w_nonneg (x : D) (l : Fin (L + 1)) : 0 ≤ w x l := by
  have h1 := h.weight_lo x l
  have h2 := mul_nonneg (Real.exp_pos (-τ)).le (levelWeight_nonneg h.a_pos.le L l)
  rw [hc.weight] at h1
  exact_mod_cast h2.trans h1

lemma CoinHyp.total_pos [NeZero N] (x : D) : 0 < levelTotal (w x) (iv x) := by
  have hpos : 0 < ∑ j, implWeight ĉ I x j :=
    sum_pos (fun j _ => h.implWeight_pos x j) univ_nonempty
  have hden : ∑ j, implWeight ĉ I x j = (levelTotal (w x) (iv x) : ℝ) := by
    rw [LevelHyp.sum_implWeight]
    simp only [levelTotal, levelMass]
    push_cast
    exact sum_congr rfl fun l _ => by
      rw [hc.weight, card_eq_of_iv _ _ (hc.mem x l) (hc.inRange x l)]
  rw [hden] at hpos
  exact_mod_cast hpos

lemma CoinHyp.top_pos [NeZero N] (x : D) : 0 < (iv x (Fin.last L)).2 := by
  rw [← card_eq_of_iv _ _ (hc.mem x (Fin.last L)) (hc.inRange x (Fin.last L)), h.top x,
    card_univ, Fintype.card_fin]
  exact Nat.pos_of_neZero N

variable {q b : ℕ} {p₀ ζ : ℝ}
  (hp₀ : ∀ x l, 0 < (iv x l).2 → p₀ ≤ levelProb (w x) (iv x) l) (hζ0 : 0 ≤ ζ) (hζ2 : ζ ≤ 2)
  (hq : ((L : ℝ) + 1) * ((2 : ℝ) ^ q)⁻¹ ≤ ζ / 4 * p₀) (hb : (N : ℝ) * ((2 : ℝ) ^ b)⁻¹ ≤ ζ / 4)
include hp₀ hζ0 hζ2 hq hb

/-- The envelope of the coin law at the data set `x`. -/
theorem CoinHyp.envelope [NeZero N] (x : D) (n : ℕ) :
    Real.exp (-ζ) * mixProb (w x) (iv x) n ≤ (radiusLaw (w x) (iv x) q b n).toReal ∧
      (radiusLaw (w x) (iv x) q b n).toReal ≤ Real.exp ζ * mixProb (w x) (iv x) n := by
  refine radiusLaw_envelope (hc.w_nonneg h x) (hc.total_pos h x) (hc.top_pos h x) (hp₀ x)
    hζ0 hζ2 hq (fun l => le_trans ?_ hb) n
  have hM : (((iv x l).2 : ℕ) : ℝ) ≤ N := by
    have := hc.inRange x l
    exact_mod_cast (show (iv x l).2 ≤ N by omega)
  exact mul_le_mul_of_nonneg_right hM (by positivity)

omit hp₀ hζ0 hζ2 hq hb in
lemma CoinHyp.mix_le_of_adj [NeZero N] {x x' : D} (hadj : Adj x x') (n : ℕ) :
    mixProb (w x) (iv x) n ≤ Real.exp (a * (⌈8 * (Δ + 4 * γ)⌉₊ : ℕ) / 4 + 4 * τ) *
      mixProb (w x') (iv x') n := by
  by_cases hn : n < N
  · have e := fun y => implProb_eq_mixProb (ĉ := ĉ) (I := I) y (w y) (iv y) (hc.weight y)
      (hc.mem y) (hc.inRange y) ⟨n, hn⟩
    rw [← e x, ← e x']
    exact h.implProb_le_of_adj hadj _
  · rw [mixProb_eq_zero _ _ (hc.inRange x) (not_lt.mp hn),
      mixProb_eq_zero _ _ (hc.inRange x') (not_lt.mp hn), mul_zero]

/-- **Privacy of the coin law.** With `ε_rad = a ⌈8(Δ + 4γ)⌉₊/4 + 4τ` the privacy of
`implLaw_dp`, the coin law is `(ε_rad + 2ζ, 0)`-differentially private. -/
theorem radiusCoins_dp [NeZero N] :
    Cslib.Privacy.DifferentiallyPrivate Adj (fun x => radiusLaw (w x) (iv x) q b)
      (a * (⌈8 * (Δ + 4 * γ)⌉₊ : ℕ) / 4 + 4 * τ + 2 * ζ) 0 := by
  rw [Cslib.Privacy.DifferentiallyPrivate.iff_apply_le]
  intro x x' hadj n
  set ε := a * (⌈8 * (Δ + 4 * γ)⌉₊ : ℕ) / 4 + 4 * τ
  have e1 := (hc.envelope h hp₀ hζ0 hζ2 hq hb x n).2
  have e2 := hc.mix_le_of_adj h hadj n
  have e3 := (hc.envelope h hp₀ hζ0 hζ2 hq hb x' n).1
  have e3' : mixProb (w x') (iv x') n ≤
      Real.exp ζ * (radiusLaw (w x') (iv x') q b n).toReal := by
    have := mul_le_mul_of_nonneg_left e3 (Real.exp_pos ζ).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
  have key : (radiusLaw (w x) (iv x) q b n).toReal ≤
      Real.exp (ε + 2 * ζ) * (radiusLaw (w x') (iv x') q b n).toReal := by
    have hexp : Real.exp (ε + 2 * ζ) = Real.exp ζ * (Real.exp ε * Real.exp ζ) := by
      rw [← Real.exp_add, ← Real.exp_add]
      ring_nf
    rw [hexp]
    calc (radiusLaw (w x) (iv x) q b n).toReal ≤ Real.exp ζ * mixProb (w x) (iv x) n := e1
      _ ≤ Real.exp ζ * (Real.exp ε * mixProb (w x') (iv x') n) :=
          mul_le_mul_of_nonneg_left e2 (Real.exp_pos ζ).le
      _ ≤ Real.exp ζ * (Real.exp ε * (Real.exp ζ * (radiusLaw (w x') (iv x') q b n).toReal)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e3' (Real.exp_pos ε).le)
            (Real.exp_pos ζ).le
      _ = Real.exp ζ * (Real.exp ε * Real.exp ζ) * (radiusLaw (w x') (iv x') q b n).toReal := by
          ring
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ n),
    ← ENNReal.ofReal_toReal (PMF.apply_ne_top (radiusLaw (w x') (iv x') q b) n),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal key

/-- **Accuracy, upper bound.** With `κ = 2τ + a(4γ + 1/8)`, the coin law at `j` is at most
`e^{κ + ζ}` times the exact exponential mechanism. -/
theorem radiusCoins_le_exact [NeZero N] (x : D) (j : Fin N) :
    (radiusLaw (w x) (iv x) q b j).toReal ≤
      Real.exp (2 * τ + a * (4 * γ + 1 / 8) + ζ) * exactProb a Γ x j := by
  have e1 := (hc.envelope h hp₀ hζ0 hζ2 hq hb x j).2
  rw [← implProb_eq_mixProb x (w x) (iv x) (hc.weight x) (hc.mem x) (hc.inRange x)] at e1
  have e2 := mul_le_mul_of_nonneg_left (h.implProb_le_exact x j) (Real.exp_pos ζ).le
  rw [Real.exp_add, mul_comm (Real.exp (2 * τ + a * (4 * γ + 1 / 8))) (Real.exp ζ), mul_assoc]
  exact e1.trans e2

/-- **Accuracy, lower bound.** With `κ = 2τ + a(4γ + 1/8)`, the coin law at `j` is at least
`e^{-(κ + ζ)}` times the exact exponential mechanism. -/
theorem exact_le_radiusCoins [NeZero N] (x : D) (j : Fin N) :
    Real.exp (-(2 * τ + a * (4 * γ + 1 / 8) + ζ)) * exactProb a Γ x j ≤
      (radiusLaw (w x) (iv x) q b j).toReal := by
  have e1 := (hc.envelope h hp₀ hζ0 hζ2 hq hb x j).1
  rw [← implProb_eq_mixProb x (w x) (iv x) (hc.weight x) (hc.mem x) (hc.inRange x)] at e1
  have e2 := mul_le_mul_of_nonneg_left (h.exact_le_implProb x j) (Real.exp_pos (-ζ)).le
  rw [neg_add, Real.exp_add, mul_comm (Real.exp (-(2 * τ + a * (4 * γ + 1 / 8))))
    (Real.exp (-ζ)), mul_assoc]
  exact e2.trans e1

/-- The coin law vanishes beyond the index range. -/
theorem radiusCoins_out [NeZero N] (x : D) {n : ℕ} (hn : N ≤ n) :
    radiusLaw (w x) (iv x) q b n = 0 := by
  have e1 := (hc.envelope h hp₀ hζ0 hζ2 hq hb x n).2
  rw [mixProb_eq_zero _ _ (hc.inRange x) hn, mul_zero] at e1
  have h0 : (radiusLaw (w x) (iv x) q b n).toReal = 0 := le_antisymm e1 ENNReal.toReal_nonneg
  rcases (ENNReal.toReal_eq_zero_iff _).mp h0 with h1 | h1
  · exact h1
  · exact absurd h1 (PMF.apply_ne_top _ n)

end Consequences

/-! ### Explicit coin budgets -/

section Bits

/-- The number of bits `⌈log₂ ⌈A / c⌉⌉` that makes `A 2^{-k} ≤ c`. -/
noncomputable def bitsFor (A c : ℝ) : ℕ := Nat.clog 2 ⌈A / c⌉₊

lemma mul_inv_two_pow_bitsFor_le {A c : ℝ} (hc : 0 < c) :
    A * ((2 : ℝ) ^ bitsFor A c)⁻¹ ≤ c := by
  have h1 : A / c ≤ (2 : ℝ) ^ bitsFor A c := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast Nat.le_pow_clog one_lt_two _
  rw [div_le_iff₀ hc] at h1
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  linarith

/-- The level bits `q = ⌈log₂ ⌈4(L + 1)/(ζ p₀)⌉⌉`. -/
noncomputable def levelBits (L : ℕ) (p₀ ζ : ℝ) : ℕ := bitsFor ((L : ℝ) + 1) (ζ / 4 * p₀)

/-- The index bits `b = ⌈log₂ ⌈4N/ζ⌉⌉`. -/
noncomputable def indexBits (N : ℕ) (ζ : ℝ) : ℕ := bitsFor (N : ℝ) (ζ / 4)

lemma levelBits_spec {p₀ ζ : ℝ} (hp₀ : 0 < p₀) (hζ : 0 < ζ) :
    ((L : ℝ) + 1) * ((2 : ℝ) ^ levelBits L p₀ ζ)⁻¹ ≤ ζ / 4 * p₀ :=
  mul_inv_two_pow_bitsFor_le (by positivity)

lemma indexBits_spec (N : ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    (N : ℝ) * ((2 : ℝ) ^ indexBits N ζ)⁻¹ ≤ ζ / 4 :=
  mul_inv_two_pow_bitsFor_le (by positivity)

variable {D : Type*} {N : ℕ} [NeZero N] {Adj : D → D → Prop} {a γ τ Δ : ℝ}
  {Γ : D → Fin N → ℝ} {ĉ : D → Fin (L + 1) → ℝ} {I : D → Fin (L + 1) → Finset (Fin N)}
  {w : D → Fin (L + 1) → ℚ} {iv : D → Fin (L + 1) → ℕ × ℕ}
  (h : LevelHyp Adj L a γ τ Δ Γ ĉ I) (hc : CoinHyp ĉ I w iv) {p₀ ζ : ℝ}
  (hp₀ : ∀ x l, 0 < (iv x l).2 → p₀ ≤ levelProb (w x) (iv x) l) (hp₀0 : 0 < p₀)
  (hζ0 : 0 < ζ) (hζ2 : ζ ≤ 2)
include h hc hp₀ hp₀0 hζ0 hζ2

/-- **Privacy with the explicit budget** `q = levelBits L p₀ ζ`, `b = indexBits N ζ`. -/
theorem radiusCoins_dp_bits :
    Cslib.Privacy.DifferentiallyPrivate Adj
      (fun x => radiusLaw (w x) (iv x) (levelBits L p₀ ζ) (indexBits N ζ))
      (a * (⌈8 * (Δ + 4 * γ)⌉₊ : ℕ) / 4 + 4 * τ + 2 * ζ) 0 :=
  radiusCoins_dp h hc hp₀ hζ0.le hζ2 (levelBits_spec hp₀0 hζ0) (indexBits_spec N hζ0)

/-- **Accuracy with the explicit budget**: within `e^{±(κ + ζ)}` of the exact mechanism,
`κ = 2τ + a(4γ + 1/8)`. -/
theorem radiusCoins_envelope_bits (x : D) (j : Fin N) :
    Real.exp (-(2 * τ + a * (4 * γ + 1 / 8) + ζ)) * exactProb a Γ x j ≤
        (radiusLaw (w x) (iv x) (levelBits L p₀ ζ) (indexBits N ζ) j).toReal ∧
      (radiusLaw (w x) (iv x) (levelBits L p₀ ζ) (indexBits N ζ) j).toReal ≤
        Real.exp (2 * τ + a * (4 * γ + 1 / 8) + ζ) * exactProb a Γ x j :=
  ⟨exact_le_radiusCoins h hc hp₀ hζ0.le hζ2 (levelBits_spec hp₀0 hζ0) (indexBits_spec N hζ0) x j,
    radiusCoins_le_exact h hc hp₀ hζ0.le hζ2 (levelBits_spec hp₀0 hζ0) (indexBits_spec N hζ0) x j⟩

end Bits

end SparseMean.Bit
