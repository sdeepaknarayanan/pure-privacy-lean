module

public import MaxCut.DyadicCat
public import CslibFrontier.Probability.Product
public import CslibFrontier.Privacy.DifferentialPrivacy.Basic

@[expose] public section

/-!
# Multiplicative envelopes of laws

`Envelope p q a`: every atom of `q` is within the factor `e^{±a}` of the corresponding atom of `p`.
The executed samplers are envelopes of ideal laws; the notion survives maps, products and binds,
moves pure privacy from `p` to `q` at the cost `2a` (`Envelope.private`), and bounds every event
probability of `q` by `e^a` times that of `p` (`Envelope.toOuterMeasure_le`).
-/

set_option autoImplicit false

open scoped ENNReal

namespace MaxCut

/-- `q` is within `e^{±a}` of `p`, atom by atom. -/
def Envelope {α : Type*} (p q : PMF α) (a : ℝ) : Prop :=
  ∀ x, q x ≤ ENNReal.ofReal (Real.exp a) * p x ∧ p x ≤ ENNReal.ofReal (Real.exp a) * q x

namespace Envelope

variable {α β : Type*}

theorem refl (p : PMF α) {a : ℝ} (ha : 0 ≤ a) : Envelope p p a := fun x ↦ by
  have : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp a) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp ha)
  exact ⟨le_mul_of_one_le_left (zero_le) this, le_mul_of_one_le_left (zero_le) this⟩

theorem mono {p q : PMF α} {a b : ℝ} (h : Envelope p q a) (hab : a ≤ b) : Envelope p q b :=
  fun x ↦ by
    have : ENNReal.ofReal (Real.exp a) ≤ ENNReal.ofReal (Real.exp b) :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hab)
    exact ⟨(h x).1.trans (by gcongr), (h x).2.trans (by gcongr)⟩

theorem symm {p q : PMF α} {a : ℝ} (h : Envelope p q a) : Envelope q p a := fun x ↦ ⟨(h x).2, (h x).1⟩

theorem toOuterMeasure_le {p q : PMF α} {a : ℝ} (h : Envelope p q a) (S : Set α) :
    q.toOuterMeasure S ≤ ENNReal.ofReal (Real.exp a) * p.toOuterMeasure S := by
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x ↦ ?_
  by_cases hx : x ∈ S
  · simp only [Set.indicator_of_mem hx]; exact (h x).1
  · simp [Set.indicator_of_notMem hx]

theorem map {p q : PMF α} {a : ℝ} (h : Envelope p q a) (f : α → β) :
    Envelope (p.map f) (q.map f) a := fun y ↦ by
  classical
  rw [PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  constructor
  · refine ENNReal.tsum_le_tsum fun x ↦ ?_
    split_ifs
    · exact (h x).1
    · simp
  · refine ENNReal.tsum_le_tsum fun x ↦ ?_
    split_ifs
    · exact (h x).2
    · simp

theorem bind {p p' : PMF α} {K K' : α → PMF β} {a b : ℝ} (hp : Envelope p p' a)
    (hK : ∀ x, Envelope (K x) (K' x) b) : Envelope (p.bind K) (p'.bind K') (a + b) := fun y ↦ by
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  have e : ENNReal.ofReal (Real.exp (a + b)) =
      ENNReal.ofReal (Real.exp a) * ENNReal.ofReal (Real.exp b) := by
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  constructor
  · refine ENNReal.tsum_le_tsum fun x ↦ ?_
    calc p' x * K' x y ≤ (ENNReal.ofReal (Real.exp a) * p x) *
          (ENNReal.ofReal (Real.exp b) * K x y) := mul_le_mul' (hp x).1 (hK x y).1
      _ = _ := by rw [e]; ring
  · refine ENNReal.tsum_le_tsum fun x ↦ ?_
    calc p x * K x y ≤ (ENNReal.ofReal (Real.exp a) * p' x) *
          (ENNReal.ofReal (Real.exp b) * K' x y) := mul_le_mul' (hp x).2 (hK x y).2
      _ = _ := by rw [e]; ring

theorem pi {ι : Type*} [Fintype ι] {γ : ι → Type*} [∀ i, Finite (γ i)]
    {p q : ∀ i, PMF (γ i)} {a : ι → ℝ} (h : ∀ i, Envelope (p i) (q i) (a i)) :
    Envelope (Cslib.Probability.PMF.pi p) (Cslib.Probability.PMF.pi q) (∑ i, a i) := fun z ↦ by
  simp only [Cslib.Probability.PMF.pi_apply]
  have e : ENNReal.ofReal (Real.exp (∑ i, a i)) = ∏ i, ENNReal.ofReal (Real.exp (a i)) := by
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le]
  rw [e, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact ⟨Finset.prod_le_prod' fun i _ ↦ (h i (z i)).1, Finset.prod_le_prod' fun i _ ↦ (h i (z i)).2⟩

/-- **Privacy moves to an envelope**, at the cost `2a`. -/
theorem private_of {D : Type*} {Adj : D → D → Prop} {p q : D → PMF α} {ε a : ℝ}
    (hp : ∀ ⦃x y⦄, Adj x y → ∀ r, p x r ≤ ENNReal.ofReal (Real.exp ε) * p y r)
    (h : ∀ x, Envelope (p x) (q x) a) :
    ∀ ⦃x y⦄, Adj x y → ∀ r, q x r ≤ ENNReal.ofReal (Real.exp (ε + 2 * a)) * q y r := by
  intro x y hxy r
  have e : ENNReal.ofReal (Real.exp (ε + 2 * a)) = ENNReal.ofReal (Real.exp a) *
      (ENNReal.ofReal (Real.exp ε) * ENNReal.ofReal (Real.exp a)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← Real.exp_add, ← Real.exp_add]
    ring_nf
  calc q x r ≤ ENNReal.ofReal (Real.exp a) * p x r := (h x r).1
    _ ≤ ENNReal.ofReal (Real.exp a) * (ENNReal.ofReal (Real.exp ε) * p y r) := by
        gcongr; exact hp hxy r
    _ ≤ ENNReal.ofReal (Real.exp a) * (ENNReal.ofReal (Real.exp ε) *
          (ENNReal.ofReal (Real.exp a) * q y r)) := by gcongr; exact (h y r).2
    _ = _ := by rw [e]; ring

/-- An envelope from real masses on a finite type. -/
theorem of_mass {α : Type*} [Fintype α] {p q : PMF α} {a : ℝ}
    (h : ∀ x, Real.exp (-a) * SBM1694FiniteWalk.mass p x ≤ SBM1694FiniteWalk.mass q x ∧
      SBM1694FiniteWalk.mass q x ≤ Real.exp a * SBM1694FiniteWalk.mass p x) :
    Envelope p q a := fun x ↦ by
  have hp := PMF.apply_ne_top p x
  have hq := PMF.apply_ne_top q x
  obtain ⟨h1, h2⟩ := h x
  unfold SBM1694FiniteWalk.mass at h1 h2
  constructor
  · rw [← ENNReal.ofReal_toReal hq, ← ENNReal.ofReal_toReal hp,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal h2
  · rw [← ENNReal.ofReal_toReal hq, ← ENNReal.ofReal_toReal hp,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have : Real.exp a * (Real.exp (-a) * (p x).toReal) = (p x).toReal := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [← this]
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

end Envelope

end MaxCut
