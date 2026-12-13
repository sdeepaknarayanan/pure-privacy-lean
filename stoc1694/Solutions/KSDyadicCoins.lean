import Solutions.SBMDyadicSampler
import Solutions.SBMFinitePrivacy
import Solutions.SBMFiniteWalk
import Solutions.SBMTransitionAccuracy

/-!
# Dyadic coins and the adaptive union bound (Lemma A.30, coin part)

Submitted paper #1694, "Pure privacy for structured problems in polynomial time",
Lemma A.30 (Bounded evaluation and dyadic coins), printed p.240 (PDF pp.241–242).
This file proves the coin assertions of that lemma. The interval evaluations of
square roots, logarithms, exponentials and trigonometric functions are not treated here.

* `dyadicCoin a b` is the law of `decide (U < a)` for `U` uniform on `Fin (2^b)`.
  `dyadicCoinOfBits_law` shows that it is the law of an executable function of
  `b` fair bits, reusing `PurePrivacy1694.SBM.ticketOfBits`.
* `bernoulliCoin p` is the ideal coin. For `a ≤ 2^b` the finite coin is exactly the
  ideal coin of the dyadic probability `a / 2^b` (`dyadicCoin_eq_bernoulliCoin`).
* `coinCoupling p q` is the monotone coupling `(1[U < p], 1[U < q])` of the paper's
  proof, written as a PMF on `Bool × Bool`. Its mismatch mass is `|p - q|`.
* The coupling inequality `totalVariation_le_mismatch` holds for every finite
  coupling, and gives `TV(bernoulliCoin p, dyadicCoin a b) ≤ η`.
* `adaptiveLaw` runs a finite sequence of adaptive kernels on finite state types
  `S 0, S 1, …` (which may record the whole history). The hybrid argument
  `adaptiveLaw_totalVariation_le` bounds the TV distance of two such processes by the
  sum of the stepwise TV bounds. `coinHistoryLaw_totalVariation_le` is the version for
  the law of the whole history of an adaptive sequence of coins.
* `nearestDyadicNumerator` is the paper's rounding to the grid `2^{-(k+2)} ℤ ∩ [0,1]`.

Total variation is `SBM1694FiniteWalk.totalVariation` (half the `ℓ¹` distance of the
real masses), so every output type is finite.
-/

set_option autoImplicit false

namespace PurePrivacy1694.KSFinite

open scoped BigOperators ENNReal
open SBM1694FiniteWalk

/-! ### Generic finite-PMF helpers -/

section Helpers

private theorem pmf_eq_of_mass {α : Type*} (p r : PMF α)
    (h : ∀ a, mass p a = mass r a) : p = r := by
  ext a
  exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top a) (r.apply_ne_top a)).mp (h a)

private theorem mass_false_eq (p : PMF Bool) : mass p false = 1 - mass p true := by
  have h := mass_sum p
  rw [Fintype.sum_bool] at h
  linarith

private theorem pmf_bool_eq_of_mass_true (p r : PMF Bool)
    (h : mass p true = mass r true) : p = r := by
  apply pmf_eq_of_mass
  intro b
  cases b
  · rw [mass_false_eq, mass_false_eq, h]
  · exact h

private theorem mass_bind_gen {α β : Type*} [Fintype α] (p : PMF α) (K : α → PMF β)
    (t : β) : mass (p.bind K) t = ∑ s, mass p s * mass (K s) t := by
  classical
  unfold mass
  rw [PMF.bind_apply, tsum_fintype]
  rw [ENNReal.toReal_sum (fun s _ => ENNReal.mul_ne_top (p.apply_ne_top s)
    ((K s).apply_ne_top t))]
  simp only [ENNReal.toReal_mul]

end Helpers

/-! ### The ideal and the finite coin -/

section Coins

/-- The ideal coin of probability `p`; the probability is clipped to `[0,1]` so that
the definition is total, and it equals `p` whenever `p ∈ [0,1]`. -/
noncomputable def bernoulliCoin (p : ℝ) : PMF Bool :=
  PMF.ofFintype
    (fun b => if b then min (ENNReal.ofReal p) 1 else 1 - min (ENNReal.ofReal p) 1)
    (by simp [add_tsub_cancel_of_le (min_le_right _ (1 : ℝ≥0∞))])

/-- The ideal coin shows `true` with probability `p`. -/
theorem mass_bernoulliCoin_true {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    mass (bernoulliCoin p) true = p := by
  have h1 : ENNReal.ofReal p ≤ 1 := ENNReal.ofReal_le_one.mpr hp.2
  simp [mass, bernoulliCoin, min_eq_left h1, ENNReal.toReal_ofReal hp.1]

/-- The ideal coin shows `false` with probability `1 - p`. -/
theorem mass_bernoulliCoin_false {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    mass (bernoulliCoin p) false = 1 - p := by
  rw [mass_false_eq, mass_bernoulliCoin_true hp]

/-- The finite coin: compare a uniform `b`-bit integer `U` with the numerator `a`. -/
noncomputable def dyadicCoin (a b : ℕ) : PMF Bool :=
  (PMF.uniformOfFintype (Fin (2 ^ b))).map (fun U => decide (U.val < a))

private theorem card_lt_numerator (a b : ℕ) :
    (Finset.univ.filter fun U : Fin (2 ^ b) => true = decide (U.val < a)).card =
      min a (2 ^ b) := by
  have h := Fin.card_filter_val_lt (n := 2 ^ b) (m := a)
  rw [min_comm] at h
  simpa only [eq_comm (a := true), decide_eq_true_eq] using h

/-- The finite coin shows `true` with probability `min a 2^b / 2^b`. -/
theorem dyadicCoin_apply_true (a b : ℕ) :
    dyadicCoin a b true = ((min a (2 ^ b) : ℕ) : ℝ≥0∞) / ((2 ^ b : ℕ) : ℝ≥0∞) := by
  classical
  unfold dyadicCoin
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_lt_numerator,
    div_eq_mul_inv]

/-- The real probability of `true` for the finite coin is `min a 2^b / 2^b`. -/
theorem mass_dyadicCoin_true (a b : ℕ) :
    mass (dyadicCoin a b) true = (min a (2 ^ b) : ℕ) / (2 : ℝ) ^ b := by
  rw [mass, dyadicCoin_apply_true, ENNReal.toReal_div]
  simp

/-- Executable form of the finite coin: read `b` fair bits as an integer and compare it
with `a`. -/
def dyadicCoinOfBits (a b : ℕ) (bits : Fin b → Fin 2) : Bool :=
  decide ((PurePrivacy1694.SBM.ticketOfBits b bits).val < a)

/-- The executable coin applied to `b` uniform fair bits has law `dyadicCoin a b`. -/
theorem dyadicCoinOfBits_law (a b : ℕ) :
    (PMF.uniformOfFintype (Fin b → Fin 2)).map (dyadicCoinOfBits a b) = dyadicCoin a b := by
  have hcomp : dyadicCoinOfBits a b =
      (fun U : Fin (2 ^ b) => decide (U.val < a)) ∘ PurePrivacy1694.SBM.ticketOfBits b := rfl
  rw [hcomp, ← PMF.map_comp, PurePrivacy1694.SBM.ticketOfBits_uniform]
  rfl

private theorem dyadic_mem_Icc {a b : ℕ} (hab : a ≤ 2 ^ b) :
    (a : ℝ) / 2 ^ b ∈ Set.Icc (0 : ℝ) 1 := by
  have hpos : (0 : ℝ) < 2 ^ b := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hpos]
  exact_mod_cast hab

/-- For `a ≤ 2^b` the finite coin is exactly the ideal coin of probability `a / 2^b`. -/
theorem dyadicCoin_eq_bernoulliCoin {a b : ℕ} (hab : a ≤ 2 ^ b) :
    dyadicCoin a b = bernoulliCoin ((a : ℝ) / 2 ^ b) := by
  apply pmf_bool_eq_of_mass_true
  rw [mass_dyadicCoin_true, mass_bernoulliCoin_true (dyadic_mem_Icc hab), min_eq_left hab]

end Coins

/-! ### The coupling and the total-variation consequence -/

section Coupling

private noncomputable def couplingWeight (p q : ℝ) : Bool × Bool → ℝ
  | (true, true) => min p q
  | (true, false) => max (p - q) 0
  | (false, true) => max (q - p) 0
  | (false, false) => 1 - max p q

private theorem couplingWeight_nonneg {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (x : Bool × Bool) : 0 ≤ couplingWeight p q x := by
  obtain ⟨hp0, hp1⟩ := hp
  obtain ⟨hq0, hq1⟩ := hq
  rcases x with ⟨_ | _, _ | _⟩
  · simp [couplingWeight, hp1, hq1]
  · simp [couplingWeight]
  · simp [couplingWeight]
  · simp [couplingWeight, hp0, hq0]

private theorem couplingWeight_sum (p q : ℝ) : ∑ x, couplingWeight p q x = 1 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [couplingWeight]
  rcases le_total p q with h | h
  · rw [min_eq_left h, max_eq_right h, max_eq_right (by linarith : p - q ≤ 0),
      max_eq_left (by linarith : 0 ≤ q - p)]
    ring
  · rw [min_eq_right h, max_eq_left h, max_eq_left (by linarith : 0 ≤ p - q),
      max_eq_right (by linarith : q - p ≤ 0)]
    ring

/-- The monotone coupling `(1[U < p], 1[U < q])`, `U` uniform on `[0,1]`, of the ideal
coins of probabilities `p, q ∈ [0,1]`, as a PMF on pairs of outcomes. -/
noncomputable def coinCoupling (p q : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) : PMF (Bool × Bool) :=
  PMF.ofFintype (fun x => ENNReal.ofReal (couplingWeight p q x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => couplingWeight_nonneg hp hq x),
      couplingWeight_sum]
    simp)

private theorem mass_coinCoupling {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (x : Bool × Bool) :
    mass (coinCoupling p q hp hq) x = couplingWeight p q x :=
  ENNReal.toReal_ofReal (couplingWeight_nonneg hp hq x)

/-- The first marginal of the coupling is the ideal coin of probability `p`. -/
theorem coinCoupling_fst {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (coinCoupling p q hp hq).map Prod.fst = bernoulliCoin p := by
  apply pmf_bool_eq_of_mass_true
  rw [PurePrivacy1694.SBM.mass_map, mass_bernoulliCoin_true hp, Fintype.sum_prod_type,
    Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [mass_coinCoupling, couplingWeight]
  rcases le_total p q with h | h
  · simp [min_eq_left h, max_eq_right (by linarith : p - q ≤ 0)]
  · simp [min_eq_right h, max_eq_left (by linarith : 0 ≤ p - q)]

/-- The second marginal of the coupling is the ideal coin of probability `q`. -/
theorem coinCoupling_snd {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (coinCoupling p q hp hq).map Prod.snd = bernoulliCoin q := by
  apply pmf_bool_eq_of_mass_true
  rw [PurePrivacy1694.SBM.mass_map, mass_bernoulliCoin_true hq, Fintype.sum_prod_type,
    Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [mass_coinCoupling, couplingWeight]
  rcases le_total p q with h | h
  · simp [min_eq_left h, max_eq_left (by linarith : 0 ≤ q - p)]
  · simp [min_eq_right h, max_eq_right (by linarith : q - p ≤ 0)]

/-- The coupled coins disagree with probability exactly `|p - q|`. -/
theorem coinCoupling_mismatch {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    PurePrivacy1694.SBM.eventMass (mass (coinCoupling p q hp hq)) {x | x.1 ≠ x.2} =
      |p - q| := by
  classical
  unfold PurePrivacy1694.SBM.eventMass
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [mass_coinCoupling, couplingWeight]
  rcases le_total p q with h | h
  · simp [max_eq_right (by linarith : p - q ≤ 0), max_eq_left (by linarith : 0 ≤ q - p),
      abs_of_nonpos (by linarith : p - q ≤ 0)]
  · simp [max_eq_left (by linarith : 0 ≤ p - q), max_eq_right (by linarith : q - p ≤ 0),
      abs_of_nonneg (by linarith : 0 ≤ p - q)]

/-- Coupling inequality on a finite space: the TV distance of the two marginals is at
most the mass of the mismatch event. -/
theorem totalVariation_le_mismatch {α : Type*} [Fintype α] [DecidableEq α]
    (γ : PMF (α × α)) :
    totalVariation (γ.map Prod.fst) (γ.map Prod.snd) ≤
      PurePrivacy1694.SBM.eventMass (mass γ) {x | x.1 ≠ x.2} := by
  classical
  set m : α × α → ℝ := mass γ
  have hmnn : ∀ x, 0 ≤ m x := fun x => mass_nonneg γ x
  have hterm (s : α) (x : α × α) :
      |(if s = x.1 then m x else 0) - (if s = x.2 then m x else 0)| ≤
        if x.1 ≠ x.2 then (if s = x.1 then m x else 0) + (if s = x.2 then m x else 0)
        else 0 := by
    by_cases hx : x.1 = x.2
    · simp [hx]
    · rw [if_pos hx]
      have h1 : 0 ≤ (if s = x.1 then m x else 0) := by split_ifs <;> simp [hmnn]
      have h2 : 0 ≤ (if s = x.2 then m x else 0) := by split_ifs <;> simp [hmnn]
      rw [abs_sub_le_iff]
      constructor <;> linarith
  have hpoint (s : α) :
      |mass (γ.map Prod.fst) s - mass (γ.map Prod.snd) s| ≤
        ∑ x, if x.1 ≠ x.2 then (if s = x.1 then m x else 0) + (if s = x.2 then m x else 0)
          else 0 := by
    rw [PurePrivacy1694.SBM.mass_map, PurePrivacy1694.SBM.mass_map, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => hterm s x)
  have hcol (x : α × α) :
      (∑ s, if x.1 ≠ x.2 then (if s = x.1 then m x else 0) + (if s = x.2 then m x else 0)
        else 0) = 2 * (if x.1 ≠ x.2 then m x else 0) := by
    by_cases hx : x.1 = x.2
    · simp [hx]
    · simp only [if_pos hx, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        if_true]
      ring
  have hsum : (∑ s, |mass (γ.map Prod.fst) s - mass (γ.map Prod.snd) s|) ≤
      2 * ∑ x, (if x.1 ≠ x.2 then m x else 0) := by
    calc
      _ ≤ ∑ s, ∑ x, (if x.1 ≠ x.2 then
            (if s = x.1 then m x else 0) + (if s = x.2 then m x else 0) else 0) :=
        Finset.sum_le_sum fun s _ => hpoint s
      _ = ∑ x, ∑ s, (if x.1 ≠ x.2 then
            (if s = x.1 then m x else 0) + (if s = x.2 then m x else 0) else 0) :=
        Finset.sum_comm
      _ = _ := by simp_rw [hcol, ← Finset.mul_sum]
  have hev : PurePrivacy1694.SBM.eventMass m {x | x.1 ≠ x.2} =
      ∑ x, (if x.1 ≠ x.2 then m x else 0) := by
    unfold PurePrivacy1694.SBM.eventMass
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x.1 = x.2 <;> simp [hx]
  rw [hev]
  unfold totalVariation
  linarith

/-- Exact TV distance between two ideal coins. -/
theorem totalVariation_bernoulliCoin {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    totalVariation (bernoulliCoin p) (bernoulliCoin q) = |p - q| := by
  unfold totalVariation
  rw [Fintype.sum_bool, mass_bernoulliCoin_true hp, mass_bernoulliCoin_true hq,
    mass_bernoulliCoin_false hp, mass_bernoulliCoin_false hq,
    show 1 - p - (1 - q) = -(p - q) by ring, abs_neg]
  ring

/-- Lemma A.30 (coupling): a coupling of the ideal coin of probability `p` with the finite
dyadic coin whose mismatch probability is `|p - a/2^b| ≤ η`. -/
theorem dyadicCoin_coupling {p η : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {a b : ℕ}
    (hab : a ≤ 2 ^ b) (hη : |p - (a : ℝ) / 2 ^ b| ≤ η) :
    ∃ γ : PMF (Bool × Bool), γ.map Prod.fst = bernoulliCoin p ∧
      γ.map Prod.snd = dyadicCoin a b ∧
      PurePrivacy1694.SBM.eventMass (mass γ) {x | x.1 ≠ x.2} = |p - (a : ℝ) / 2 ^ b| ∧
      PurePrivacy1694.SBM.eventMass (mass γ) {x | x.1 ≠ x.2} ≤ η := by
  refine ⟨coinCoupling p ((a : ℝ) / 2 ^ b) hp (dyadic_mem_Icc hab), coinCoupling_fst _ _,
    ?_, coinCoupling_mismatch _ _, ?_⟩
  · rw [coinCoupling_snd, dyadicCoin_eq_bernoulliCoin hab]
  · rw [coinCoupling_mismatch]
    exact hη

/-- Exact TV distance between the ideal coin and the finite dyadic coin. -/
theorem totalVariation_bernoulliCoin_dyadicCoin {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {a b : ℕ} (hab : a ≤ 2 ^ b) :
    totalVariation (bernoulliCoin p) (dyadicCoin a b) = |p - (a : ℝ) / 2 ^ b| := by
  rw [dyadicCoin_eq_bernoulliCoin hab, totalVariation_bernoulliCoin hp (dyadic_mem_Icc hab)]

/-- Lemma A.30 (TV form): the ideal coin and the finite dyadic coin are within `η` in
total variation; the proof goes through the coupling inequality. -/
theorem totalVariation_dyadicCoin_le {p η : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {a b : ℕ}
    (hab : a ≤ 2 ^ b) (hη : |p - (a : ℝ) / 2 ^ b| ≤ η) :
    totalVariation (bernoulliCoin p) (dyadicCoin a b) ≤ η := by
  obtain ⟨γ, h1, h2, -, hle⟩ := dyadicCoin_coupling hp hab hη
  rw [← h1, ← h2]
  exact (totalVariation_le_mismatch γ).trans hle

end Coupling

/-! ### Rounding to the dyadic grid -/

section Rounding

/-- Numerator of the nearest point of the grid `2^{-(k+2)} ℤ ∩ [0,1]` to `x`: round
`x · 2^(k+2)` to the nearest integer and clamp it to `[0, 2^(k+2)]`. -/
noncomputable def nearestDyadicNumerator (k : ℕ) (x : ℝ) : ℕ :=
  min (round (x * 2 ^ (k + 2))).toNat (2 ^ (k + 2))

/-- Executable rational version of `nearestDyadicNumerator`, for a rational enclosure
point `x`. -/
def nearestDyadicNumeratorRat (k : ℕ) (x : ℚ) : ℕ :=
  min (round (x * 2 ^ (k + 2))).toNat (2 ^ (k + 2))

/-- The rational rounding agrees with the real rounding at the cast point. -/
theorem nearestDyadicNumeratorRat_eq (k : ℕ) (x : ℚ) :
    nearestDyadicNumeratorRat k x = nearestDyadicNumerator k (x : ℝ) := by
  unfold nearestDyadicNumeratorRat nearestDyadicNumerator
  rw [← Rat.round_cast (α := ℝ)]
  push_cast
  rfl

/-- The rounded numerator lies on the grid of `[0,1]`. -/
theorem nearestDyadicNumerator_le (k : ℕ) (x : ℝ) :
    nearestDyadicNumerator k x ≤ 2 ^ (k + 2) :=
  min_le_right _ _

private theorem abs_sub_clamp_le {y r N : ℝ} (hy0 : 0 ≤ y) (hyN : y ≤ N) :
    |y - min (max r 0) N| ≤ |y - r| := by
  rcases le_total r 0 with h | h
  · rw [max_eq_right h, min_eq_left (hy0.trans hyN), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left h]
    rcases le_total r N with h' | h'
    · rw [min_eq_left h']
    · rw [min_eq_right h', abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith

private theorem nearestDyadicNumerator_cast (k : ℕ) (x : ℝ) :
    (nearestDyadicNumerator k x : ℝ) =
      min (max ((round (x * 2 ^ (k + 2)) : ℤ) : ℝ) 0) ((2 : ℝ) ^ (k + 2)) := by
  unfold nearestDyadicNumerator
  rw [Nat.cast_min]
  congr 1
  · have h := Int.toNat_eq_max (round (x * 2 ^ (k + 2)))
    have h' : (((round (x * 2 ^ (k + 2))).toNat : ℤ) : ℝ) =
        ((max (round (x * 2 ^ (k + 2))) 0 : ℤ) : ℝ) := by rw [h]
    push_cast at h'
    exact h'
  · push_cast
    rfl

/-- Lemma A.30 (rounding): if `p ∈ [0,1]` and `|x - p| ≤ 2^{-(k+2)}`, then the nearest grid
point `a / 2^(k+2)` to `x` in `[0,1]` satisfies `|p - a / 2^(k+2)| ≤ 2^{-k}`. -/
theorem abs_sub_nearestDyadic_le {p x : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : ℕ)
    (hx : |x - p| ≤ (2 : ℝ) ^ (-((k : ℤ) + 2))) :
    |p - (nearestDyadicNumerator k x : ℝ) / 2 ^ (k + 2)| ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
  set N : ℝ := (2 : ℝ) ^ (k + 2) with hN
  have hNpos : 0 < N := by positivity
  have hNk : N = 4 * (2 : ℝ) ^ k := by rw [hN, pow_add]; ring
  have hzk : (2 : ℝ) ^ (-((k : ℤ) + 2)) = N⁻¹ := by
    rw [hN, show -((k : ℤ) + 2) = -(((k + 2 : ℕ)) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast]
  have hzk' : (2 : ℝ) ^ (-(k : ℤ)) = ((2 : ℝ) ^ k)⁻¹ := by rw [zpow_neg, zpow_natCast]
  rw [hzk] at hx
  rw [hzk']
  set r : ℤ := round (x * N) with hr
  have hround : |x * N - r| ≤ 1 / 2 := abs_sub_round (x * N)
  have hxN : |x * N - p * N| ≤ 1 := by
    rw [← sub_mul, abs_mul, abs_of_pos hNpos]
    calc |x - p| * N ≤ N⁻¹ * N := mul_le_mul_of_nonneg_right hx hNpos.le
      _ = 1 := inv_mul_cancel₀ hNpos.ne'
  have hcast : (nearestDyadicNumerator k x : ℝ) = min (max (r : ℝ) 0) N :=
    nearestDyadicNumerator_cast k x
  have hclamp : |p * N - min (max (r : ℝ) 0) N| ≤ |p * N - r| :=
    abs_sub_clamp_le (mul_nonneg hp.1 hNpos.le) (by nlinarith [hp.2])
  have htri : |p * N - r| ≤ 3 / 2 := by
    calc |p * N - r| = |(x * N - r) - (x * N - p * N)| := by ring_nf
      _ ≤ |x * N - r| + |x * N - p * N| := abs_sub _ _
      _ ≤ 1 / 2 + 1 := add_le_add hround hxN
      _ = 3 / 2 := by norm_num
  have hdiv : |p - (nearestDyadicNumerator k x : ℝ) / N| =
      |p * N - min (max (r : ℝ) 0) N| / N := by
    rw [hcast, show p - min (max (r : ℝ) 0) N / N = (p * N - min (max (r : ℝ) 0) N) / N by
      field_simp, abs_div, abs_of_pos hNpos]
  have h4 : ((2 : ℝ) ^ k)⁻¹ * N = 4 := by
    rw [hNk]
    field_simp
  rw [hdiv, div_le_iff₀ hNpos, h4]
  linarith

/-- Existence form of the rounding step, with the explicit numerator for the exact
point `x = p`. -/
theorem exists_dyadic_approx {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    ∃ a : ℕ, a ≤ 2 ^ (k + 2) ∧ |p - (a : ℝ) / 2 ^ (k + 2)| ≤ (2 : ℝ) ^ (-(k : ℤ)) :=
  ⟨nearestDyadicNumerator k p, nearestDyadicNumerator_le k p,
    abs_sub_nearestDyadic_le hp k (by simp; positivity)⟩

/-- Lemma A.30 (single coin, end to end): from an enclosure point `x` with
`|x - p| ≤ 2^{-(k+2)}`, the finite coin on `k + 2` fair bits is within `2^{-k}` of the
ideal coin in total variation. -/
theorem totalVariation_roundedCoin_le {p x : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (k : ℕ)
    (hx : |x - p| ≤ (2 : ℝ) ^ (-((k : ℤ) + 2))) :
    totalVariation (bernoulliCoin p) (dyadicCoin (nearestDyadicNumerator k x) (k + 2)) ≤
      (2 : ℝ) ^ (-(k : ℤ)) :=
  totalVariation_dyadicCoin_le hp (nearestDyadicNumerator_le k x)
    (abs_sub_nearestDyadic_le hp k hx)

end Rounding

/-! ### Adaptive sequences: the hybrid argument -/

section Hybrid

variable {α β : Type*} [Fintype α] [Fintype β]

/-- A common post-processing kernel does not increase total variation. -/
theorem totalVariation_bind_kernel_le (p r : PMF α) (K : α → PMF β) :
    totalVariation (p.bind K) (r.bind K) ≤ totalVariation p r := by
  classical
  have hpoint (t : β) : |mass (p.bind K) t - mass (r.bind K) t| ≤
      ∑ s, |mass p s - mass r s| * mass (K s) t := by
    rw [mass_bind_gen, mass_bind_gen, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro s _
    rw [← sub_mul, abs_mul, abs_of_nonneg (mass_nonneg (K s) t)]
  have hsum : (∑ t, |mass (p.bind K) t - mass (r.bind K) t|) ≤ ∑ s, |mass p s - mass r s| := by
    calc
      _ ≤ ∑ t, ∑ s, |mass p s - mass r s| * mass (K s) t :=
        Finset.sum_le_sum fun t _ => hpoint t
      _ = ∑ s, |mass p s - mass r s| * ∑ t, mass (K s) t := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
      _ = _ := by simp_rw [mass_sum, mul_one]
  unfold totalVariation
  linarith

/-- With a common input law, total variation is at most the average stepwise total
variation of the two kernels. -/
theorem totalVariation_bind_input_le (p : PMF α) (K L : α → PMF β) :
    totalVariation (p.bind K) (p.bind L) ≤ ∑ s, mass p s * totalVariation (K s) (L s) := by
  classical
  have hpoint (t : β) : |mass (p.bind K) t - mass (p.bind L) t| ≤
      ∑ s, mass p s * |mass (K s) t - mass (L s) t| := by
    rw [mass_bind_gen, mass_bind_gen, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro s _
    rw [← mul_sub, abs_mul, abs_of_nonneg (mass_nonneg p s)]
  have hsum : (∑ t, |mass (p.bind K) t - mass (p.bind L) t|) ≤
      ∑ s, mass p s * ∑ t, |mass (K s) t - mass (L s) t| := by
    calc
      _ ≤ ∑ t, ∑ s, mass p s * |mass (K s) t - mass (L s) t| :=
        Finset.sum_le_sum fun t _ => hpoint t
      _ = _ := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
  have hrhs : ∑ s, mass p s * totalVariation (K s) (L s) =
      (∑ s, mass p s * ∑ t, |mass (K s) t - mass (L s) t|) / 2 := by
    unfold totalVariation
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [hrhs]
  unfold totalVariation
  linarith

/-- One hybrid step: replace the input law and the kernel; the error is the input TV plus
a bound on the kernel TV over the support of the first input law. -/
theorem totalVariation_bind_bind_le (p r : PMF α) (K L : α → PMF β) {η : ℝ}
    (hrow : ∀ s, p s ≠ 0 → totalVariation (K s) (L s) ≤ η) :
    totalVariation (p.bind K) (r.bind L) ≤ totalVariation p r + η := by
  have havg : ∑ s, mass p s * totalVariation (K s) (L s) ≤ η := by
    calc
      _ ≤ ∑ s, mass p s * η := by
        apply Finset.sum_le_sum
        intro s _
        by_cases hs : p s = 0
        · simp [mass, hs]
        · exact mul_le_mul_of_nonneg_left (hrow s hs) (mass_nonneg p s)
      _ = η := by rw [← Finset.sum_mul, mass_sum, one_mul]
  have h1 := (totalVariation_bind_input_le p K L).trans havg
  have h2 := totalVariation_bind_kernel_le p r L
  have h3 := totalVariation_triangle (p.bind K) (p.bind L) (r.bind L)
  linarith

end Hybrid

section Adaptive

variable {S : ℕ → Type*} [∀ j, Fintype (S j)]

/-- The law of the state after `J` adaptive steps: step `j` draws the next state from
`K j s`, where the state `s : S j` may record the whole history. -/
noncomputable def adaptiveLaw (K : ∀ j, S j → PMF (S (j + 1))) (μ : PMF (S 0)) :
    ∀ J, PMF (S J)
  | 0 => μ
  | J + 1 => (adaptiveLaw K μ J).bind (K J)

/-- Lemma A.30 (adaptive union bound, general form): if at each step `j < J` the two
kernels are within `δ j` in TV on the support of the first process, the laws after `J`
steps are within `TV(μ, ν) + ∑ δ j`. -/
theorem adaptiveLaw_totalVariation_le (K L : ∀ j, S j → PMF (S (j + 1)))
    (μ ν : PMF (S 0)) (δ : ℕ → ℝ) (J : ℕ)
    (hstep : ∀ j < J, ∀ s, adaptiveLaw K μ j s ≠ 0 →
      totalVariation (K j s) (L j s) ≤ δ j) :
    totalVariation (adaptiveLaw K μ J) (adaptiveLaw L ν J) ≤
      totalVariation μ ν + ∑ j ∈ Finset.range J, δ j := by
  induction J with
  | zero => simp [adaptiveLaw]
  | succ J ih =>
    have hprev := ih (fun j hj s hs => hstep j (Nat.lt_succ_of_lt hj) s hs)
    have hlast := totalVariation_bind_bind_le (adaptiveLaw K μ J) (adaptiveLaw L ν J)
      (K J) (L J) (hstep J (Nat.lt_succ_self J))
    simp only [adaptiveLaw, Finset.sum_range_succ]
    linarith

/-- Lemma A.30 (adaptive union bound, uniform form): with a common start and stepwise TV
at most `δ j` uniformly over states, the laws after `J` steps are within `∑_{j<J} δ j`. -/
theorem adaptiveLaw_totalVariation_le_sum (K L : ∀ j, S j → PMF (S (j + 1)))
    (μ : PMF (S 0)) (δ : ℕ → ℝ) (J : ℕ)
    (hstep : ∀ j < J, ∀ s, totalVariation (K j s) (L j s) ≤ δ j) :
    totalVariation (adaptiveLaw K μ J) (adaptiveLaw L μ J) ≤ ∑ j ∈ Finset.range J, δ j := by
  have h := adaptiveLaw_totalVariation_le K L μ μ δ J (fun j hj s _ => hstep j hj s)
  simpa using h

/-- A step that flips a coin with law `coin j s` and moves to `next j s b`. -/
noncomputable def coinStep (coin : ∀ j, S j → PMF Bool) (next : ∀ j, S j → Bool → S (j + 1)) :
    ∀ j, S j → PMF (S (j + 1)) :=
  fun j s => (coin j s).map (next j s)

/-- Adaptive sequence of coins: if the ideal and finite coins at step `j` are within `δ j`
in TV for every state, the state laws after `J` steps are within `∑_{j<J} δ j`. -/
theorem coinProcess_totalVariation_le (ideal finite : ∀ j, S j → PMF Bool)
    (next : ∀ j, S j → Bool → S (j + 1)) (μ : PMF (S 0)) (δ : ℕ → ℝ) (J : ℕ)
    (hcoin : ∀ j < J, ∀ s, totalVariation (ideal j s) (finite j s) ≤ δ j) :
    totalVariation (adaptiveLaw (coinStep ideal next) μ J)
        (adaptiveLaw (coinStep finite next) μ J) ≤ ∑ j ∈ Finset.range J, δ j := by
  apply adaptiveLaw_totalVariation_le_sum
  intro j hj s
  exact (PurePrivacy1694.SBM.totalVariation_map_le _ _ _).trans (hcoin j hj s)

/-- Lemma A.30 (adaptive dyadic coins): replacing every ideal coin of probability
`prob j s ∈ [0,1]` by the dyadic coin `num j s / 2^(bits j s)` with error at most `δ j`
changes the state law after `J` steps by at most `∑_{j<J} δ j` in TV. -/
theorem dyadicCoinProcess_totalVariation_le (prob : ∀ j, S j → ℝ)
    (num bits : ∀ j, S j → ℕ) (next : ∀ j, S j → Bool → S (j + 1)) (μ : PMF (S 0))
    (δ : ℕ → ℝ) (J : ℕ)
    (hprob : ∀ j < J, ∀ s, prob j s ∈ Set.Icc (0 : ℝ) 1)
    (hnum : ∀ j < J, ∀ s, num j s ≤ 2 ^ bits j s)
    (herr : ∀ j < J, ∀ s, |prob j s - (num j s : ℝ) / 2 ^ bits j s| ≤ δ j) :
    totalVariation (adaptiveLaw (coinStep (fun j s => bernoulliCoin (prob j s)) next) μ J)
        (adaptiveLaw (coinStep (fun j s => dyadicCoin (num j s) (bits j s)) next) μ J) ≤
      ∑ j ∈ Finset.range J, δ j :=
  coinProcess_totalVariation_le _ _ next μ δ J fun j hj s =>
    totalVariation_dyadicCoin_le (hprob j hj s) (hnum j hj s) (herr j hj s)

/-- Adaptive rounded coins: if step `j` rounds an enclosure point `x j s` of `prob j s`
with error `2^{-(k j + 2)}`, the state law after `J` steps moves by at most
`∑_{j<J} 2^{-k j}` in TV. -/
theorem roundedCoinProcess_totalVariation_le (prob x : ∀ j, S j → ℝ) (k : ℕ → ℕ)
    (next : ∀ j, S j → Bool → S (j + 1)) (μ : PMF (S 0)) (J : ℕ)
    (hprob : ∀ j < J, ∀ s, prob j s ∈ Set.Icc (0 : ℝ) 1)
    (hx : ∀ j < J, ∀ s, |x j s - prob j s| ≤ (2 : ℝ) ^ (-((k j : ℤ) + 2))) :
    totalVariation (adaptiveLaw (coinStep (fun j s => bernoulliCoin (prob j s)) next) μ J)
        (adaptiveLaw (coinStep (fun j s =>
          dyadicCoin (nearestDyadicNumerator (k j) (x j s)) (k j + 2)) next) μ J) ≤
      ∑ j ∈ Finset.range J, (2 : ℝ) ^ (-(k j : ℤ)) :=
  coinProcess_totalVariation_le _ _ next μ _ J fun j hj s =>
    totalVariation_roundedCoin_le (hprob j hj s) (k j) (hx j hj s)

end Adaptive

section History

/-- The law of the whole history `Fin J → Bool` of an adaptive sequence of `J` coins,
where coin `j` has law `coin j h` given the history `h` of the first `j` coins. -/
noncomputable def coinHistoryLaw (coin : ∀ j, (Fin j → Bool) → PMF Bool) (J : ℕ) :
    PMF (Fin J → Bool) :=
  adaptiveLaw (S := fun j => Fin j → Bool)
    (coinStep (S := fun j => Fin j → Bool) coin (fun _ h b => Fin.snoc h b))
    (PMF.pure finZeroElim) J

/-- Lemma A.30 (adaptive union bound for histories): if every conditional coin pair at
step `j` is within `δ j` in TV, the laws of the whole histories of `J` coins are within
`∑_{j<J} δ j`. -/
theorem coinHistoryLaw_totalVariation_le (ideal finite : ∀ j, (Fin j → Bool) → PMF Bool)
    (δ : ℕ → ℝ) (J : ℕ)
    (hcoin : ∀ j < J, ∀ h, totalVariation (ideal j h) (finite j h) ≤ δ j) :
    totalVariation (coinHistoryLaw ideal J) (coinHistoryLaw finite J) ≤
      ∑ j ∈ Finset.range J, δ j :=
  coinProcess_totalVariation_le (S := fun j => Fin j → Bool) ideal finite _ _ δ J hcoin

end History

end PurePrivacy1694.KSFinite
