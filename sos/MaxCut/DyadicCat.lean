module

public import MaxCut.Coins
public import Solutions.SBMTransitionAccuracy
public import Solutions.SBMFinitePrivacy

@[expose] public section

/-!
# Coin blocks and dyadic categorical draws

The algorithm reads its coins as a `List Bool`. This file connects coin lists to the bit blocks of
the ported samplers, and gives a categorical sampler for exact rational probabilities.

* `coins_map_blockOf`: the first `q` of `q` fair coins form a uniform `q`-bit block;
* `coins_map_toBlocks`: `T q` fair coins, cut into `T` blocks, are the ported `tapeLaw q T`;
* `pick`: a draw from rational probabilities `p (some i) = lower i`, `p none = 1 - ∑ lower`, from one
  `q`-bit block (the ported floor-and-remainder table `transitionCounts`), with law
  `roundedOptionLaw` (`blockLaw_map_pick`);
* `pick_envelope`: if every ideal atom is at least `p₀` and `(m + 1) 2^{-q} ≤ a p₀ / 16`, `a ≤ 1`,
  each executed atom is within the factor `e^{±a}` of the ideal one.
-/

set_option autoImplicit false

open scoped ENNReal
open SBM1694FiniteWalk PurePrivacy1694.SBM

namespace MaxCut

/-! ### Blocks of coins -/

/-- The first `q` coins of a list, as a block (missing coins read as `false`). -/
def blockOf (q : ℕ) (l : List Bool) : BitBlock q := fun i ↦ l.getD i false

theorem blockOf_ofFn {q : ℕ} (f : Fin q → Bool) : blockOf q (List.ofFn f) = f := by
  funext i
  simp [blockOf]

theorem coins_map_blockOf (q : ℕ) : (coins q).map (blockOf q) = blockLaw q := by
  rw [coins, PMF.map_comp]
  have : (blockOf q ∘ List.ofFn) = id := funext fun f ↦ blockOf_ofFn f
  rw [this, PMF.map_id]
  rfl

theorem bind_congr_support {α β : Type*} (p : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext x
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha
    simp [ha]

/-- Cut a list into `T` blocks of `q` coins. -/
def toBlocks (q : ℕ) : ℕ → List Bool → List (BitBlock q)
  | 0, _ => []
  | T + 1, l => blockOf q (l.take q) :: toBlocks q T (l.drop q)

theorem coins_map_toBlocks (q T : ℕ) : (coins (T * q)).map (toBlocks q T) = tapeLaw q T := by
  induction T with
  | zero =>
    show (coins (0 * q)).map (fun _ ↦ []) = PMF.pure []
    exact PMF.map_const _ _
  | succ T ih =>
    rw [show (T + 1) * q = q + T * q by ring, coins_add, PMF.map_bind, tapeLaw]
    have h1 : ∀ r ∈ (coins q).support, ((coins (T * q)).map fun r' ↦ r ++ r').map (toBlocks q (T + 1)) =
        ((tapeLaw q T).map (List.cons (blockOf q r))) := by
      intro r hr
      rw [mem_support_coins] at hr
      rw [PMF.map_comp, ← ih, PMF.map_comp]
      congr 1
      funext r'
      simp only [Function.comp, toBlocks, List.take_left' hr, List.drop_left' hr]
    rw [bind_congr_support _ h1, ← coins_map_blockOf q, PMF.bind_map]
    rfl

/-! ### Categorical draws -/

/-- A draw among `Option (Fin m)` from one block, with the floor-and-remainder table of `lower`. -/
def pick {m : ℕ} (q : ℕ) (lower : Fin m → ℚ) (b : BitBlock q) : Option (Fin m) :=
  PurePrivacy1694.SBM.optionIndex m (selectTicket (transitionCounts q lower) (blockEquivFin q b).val)

theorem blockLaw_map_pick {m : ℕ} (q : ℕ) (lower : Fin m → ℚ)
    (hsum : (transitionCounts q lower).sum = 2 ^ q) :
    (blockLaw q).map (pick q lower) = roundedOptionLaw q lower hsum := by
  have h1 : ticketLaw (transitionCounts q lower) (by rw [hsum]; positivity) =
      (Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ q))).map
        (fun r ↦ selectTicket (transitionCounts q lower) r.val) := by
    rw [← dyadicSample_law q _ hsum, ← ticketOfBits_uniform q, PMF.map_comp]
    rfl
  unfold roundedOptionLaw pick
  rw [h1, PMF.map_comp, ← blockEquivFin_uniform q, PMF.map_comp]
  rfl

/-- The ideal law of the rational table: `p (some i) = lower i`, `p none = 1 - ∑ᵢ lower i`. -/
noncomputable def idealAtom {m : ℕ} (lower : Fin m → ℚ) : Option (Fin m) → ℝ :=
  withRemainder fun i ↦ (lower i : ℝ)

theorem abs_mass_sub_idealAtom_le {m : ℕ} (q : ℕ) (lower : Fin m → ℚ)
    (hlo : ∀ i, 0 ≤ lower i) (hsum1 : ∑ i, (lower i : ℝ) ≤ 1)
    (hsum : (transitionCounts q lower).sum = 2 ^ q) (o : Option (Fin m)) :
    |mass (roundedOptionLaw q lower hsum) o - idealAtom lower o| ≤ (m + 1) * (2 ^ q : ℝ)⁻¹ := by
  have hb : ∀ i, (dyadicProbability q (lower i) : ℝ) ≤ lower i ∧
      (lower i : ℝ) - dyadicProbability q (lower i) ≤ (2 ^ q : ℝ)⁻¹ := fun i ↦ by
    have h := dyadicProbability_bounds q (lower i) (lower i) 0 (by exact_mod_cast hlo i) le_rfl
      (by simp)
    exact ⟨h.1, by linarith [h.2]⟩
  have hq : (0 : ℝ) ≤ (2 ^ q : ℝ)⁻¹ := by positivity
  rw [roundedOptionLaw_mass]
  cases o with
  | some i =>
    simp only [withRemainder, idealAtom]
    rw [abs_le]
    constructor <;> nlinarith [(hb i).1, (hb i).2, (show (0 : ℝ) ≤ m from Nat.cast_nonneg m)]
  | none =>
    simp only [withRemainder, idealAtom]
    have h1 : ∑ i, (dyadicProbability q (lower i) : ℝ) ≤ ∑ i, (lower i : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ (hb i).1
    have h2 : ∑ i, (lower i : ℝ) - ∑ i, (dyadicProbability q (lower i) : ℝ) ≤ m * (2 ^ q : ℝ)⁻¹ := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ i, ((lower i : ℝ) - dyadicProbability q (lower i)) ≤ ∑ _i : Fin m, (2 ^ q : ℝ)⁻¹ :=
            Finset.sum_le_sum fun i _ ↦ (hb i).2
        _ = m * (2 ^ q : ℝ)⁻¹ := by simp
    rw [abs_le]
    constructor <;> nlinarith

/-- **The executed draw is within `e^{±a}` of the rational law.** -/
theorem pick_envelope {m : ℕ} (q : ℕ) (lower : Fin m → ℚ) (hlo : ∀ i, 0 ≤ lower i)
    (hsum1 : ∑ i, (lower i : ℝ) ≤ 1) (hsum : (transitionCounts q lower).sum = 2 ^ q)
    {p₀ a : ℝ} (hp₀ : 0 ≤ p₀) (hfloor : ∀ o, p₀ ≤ idealAtom lower o) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hq : (m + 1) * (2 ^ q : ℝ)⁻¹ ≤ a * p₀ / 16) (o : Option (Fin m)) :
    Real.exp (-a) * idealAtom lower o ≤ mass (roundedOptionLaw q lower hsum) o ∧
      mass (roundedOptionLaw q lower hsum) o ≤ Real.exp a * idealAtom lower o :=
  exp_envelope_of_abs_error _ _ p₀ _ a hp₀ (hfloor o) ha ha1
    (abs_mass_sub_idealAtom_le q lower hlo hsum1 hsum o) hq

/-- The table sums to `2^q` as soon as the rational probabilities sum to at most one. -/
theorem transitionCounts_sum_of {m : ℕ} (q : ℕ) (lower : Fin m → ℚ) (hlo : ∀ i, 0 ≤ lower i)
    (hsum1 : ∑ i, (lower i : ℝ) ≤ 1) : (transitionCounts q lower).sum = 2 ^ q :=
  transitionCounts_sum q lower (fun i ↦ lower i) (fun i ↦ by exact_mod_cast hlo i)
    (fun _ ↦ le_rfl) hsum1

/-! ### Reading coins into any finite index set -/

/-- Read the coin at position `e x` for each `x`. -/
def readBits {ι : Type*} {N : ℕ} (e : ι ≃ Fin N) (l : List Bool) : ι → Bool :=
  fun x ↦ l.getD (e x) false

theorem coins_map_readBits {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} (e : ι ≃ Fin N) :
    (coins N).map (readBits e) = Cslib.Probability.PMF.uniformOfFintype (ι → Bool) := by
  rw [coins, PMF.map_comp]
  have h : readBits e ∘ List.ofFn = (Equiv.arrowCongr e (Equiv.refl Bool)).symm := by
    funext f x
    simp [readBits, Equiv.arrowCongr]
  rw [h]
  exact PurePrivacy1694.SBM.map_uniform_equiv _

/-- Uniform laws are carried to uniform laws by equivalences. -/
theorem map_uniform_equiv' {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ≃ β) :
    (Cslib.Probability.PMF.uniformOfFintype α).map e = Cslib.Probability.PMF.uniformOfFintype β :=
  PurePrivacy1694.SBM.map_uniform_equiv e

end MaxCut
