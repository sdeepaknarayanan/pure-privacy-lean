import MaxCut.TM.ParamsCert
import SparseMean.Assembly.Constants
import SparseMean.Bit.Statement

/-!
# Polynomial-time certificates for the rational constants (`TM_PLAN.md`, item C1)

The rational stand-ins of `SparseMean/Assembly/Constants.lean` are computable in polynomial time
(cslib-frontier's `ComputableInPolyTime`), with rationals in `encRat`, naturals in binary
(`encNat`) and counters in unary (`encUnary`):

* `log2Floor_polyTime`, `sqrtLogQ_polyTime`, `etaQ_polyTime`, `psiQ_polyTime`, `logUpQ_polyTime`,
  `sbarQ_polyTime`, `delta0Q_polyTime`;
* `mThreshQ_polyTime`, `mBarQ_polyTime`, `mQ_polyTime` (the sketch dimension, in binary);
* `ln2Sum_polyTime`, `ln2Hi_polyTime` (the number of terms in unary), `ln2Terms_polyTime`,
  `sqrtTwoLogUpQ_polyTime`, `twoSqrtUpQ_polyTime`, `RbarQ_polyTime`.

Each has a primed form for composition (`@[fun_prop]`). The definitions are used as they are; only
`ln2Sum` (a `Finset` sum) is rewritten as a list sum (`ln2Sum_eq_list`).

The encodings of `SparseMean/Bit/Statement.lean` (`Encoding.encNat`, `Encoding.encRat`, ...) are
those of cslib-frontier by definition (`stmt_encNat_eq`, `stmt_encRat_eq`, ...), so these
certificates hold verbatim for the statement's encodings.
-/

open Turing.MultiTapeTM

namespace SparseMean.TM

/-! ### The statement's encodings are cslib-frontier's -/

theorem stmt_encNat_eq : Encoding.encNat = Turing.MultiTapeTM.encNat := by ext n; rfl

theorem stmt_encUnary_eq : Encoding.encUnary = Turing.MultiTapeTM.encUnary := by ext n; rfl

theorem stmt_encInt_eq : Encoding.encInt = Turing.MultiTapeTM.encIntBin := by ext z; rfl

theorem stmt_encRat_eq : Encoding.encRat = Turing.MultiTapeTM.encRat := by ext q; rfl

theorem stmt_encBool_eq : Encoding.encBool = Turing.MultiTapeTM.encBool := by ext b; rfl

theorem stmt_encBits_eq : Encoding.encBits = Turing.MultiTapeTM.encBits := by ext w; rfl

theorem stmt_frame_eq (w : List Bool) : Encoding.frame w = Turing.MultiTapeTM.frame w := rfl

theorem stmt_encPair_eq {α β : Type} (a : α ↪ List Bool) (b : β ↪ List Bool) :
    Encoding.encPair a b = Turing.MultiTapeTM.encPair a b := by ext p; rfl

theorem stmt_encList_eq {α : Type} (a : α ↪ List Bool) :
    Encoding.encList a = Turing.MultiTapeTM.encList a := by ext l; rfl

/-! ### Floors and logarithms -/

theorem natFloor_eq (x : ℚ) : ⌊x⌋₊ = (Rat.floor x).toNat := by
  rw [← Int.floor_toNat]; rfl

theorem natFloor_polyTime : ComputableInPolyTime (fun x : ℚ ↦ ⌊x⌋₊) encRat encNat := by
  simp only [natFloor_eq]
  exact ComputableInPolyTime.intBin_toNat.comp ComputableInPolyTime.rat_floor

@[fun_prop]
theorem natFloor_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℚ}
    (hf : ComputableInPolyTime f input encRat) :
    ComputableInPolyTime (fun a ↦ ⌊f a⌋₊) input encNat := natFloor_polyTime.comp hf

/-- `t = ⌊log₂ ⌊y⌋⌋`, in unary (it is at most the bit length of `y`). -/
theorem log2Floor_polyTime : ComputableInPolyTime log2Floor encRat encUnary := by
  unfold log2Floor
  exact ComputableInPolyTime.binary_log_two.comp natFloor_polyTime

@[fun_prop]
theorem log2Floor_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℚ}
    (hf : ComputableInPolyTime f input encRat) :
    ComputableInPolyTime (fun a ↦ log2Floor (f a)) input encUnary := log2Floor_polyTime.comp hf

/-- A unary counter as a rational. -/
@[fun_prop]
theorem unaryCastQ_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a ↦ (f a : ℚ)) input encRat :=
  ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hf)

/-! ### `η̄`, `ψ̄`, `s̄`, `δ̄₀` -/

theorem sqrtLogQ_polyTime : ComputableInPolyTime sqrtLogQ encRat encRat := by
  unfold sqrtLogQ
  polytime

@[fun_prop]
theorem sqrtLogQ_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℚ}
    (hf : ComputableInPolyTime f input encRat) :
    ComputableInPolyTime (fun a ↦ sqrtLogQ (f a)) input encRat := sqrtLogQ_polyTime.comp hf

/-- **`η̄ = c α / s`**, as a function of `(c, α)`. -/
theorem etaQ_polyTime :
    ComputableInPolyTime (fun p : ℚ × ℚ ↦ etaQ p.1 p.2) (encPair encRat encRat) encRat := by
  unfold etaQ
  polytime

@[fun_prop]
theorem etaQ_polyTime' {α : Type} {input : α ↪ List Bool} {f g : α → ℚ}
    (hf : ComputableInPolyTime f input encRat) (hg : ComputableInPolyTime g input encRat) :
    ComputableInPolyTime (fun a ↦ etaQ (f a) (g a)) input encRat := etaQ_polyTime.comp (hf.prod hg)

/-- `η̄` for a fixed constant `c`, as a function of `α`. -/
theorem etaQ_const_polyTime (c : ℚ) : ComputableInPolyTime (etaQ c) encRat encRat :=
  etaQ_polyTime' (ComputableInPolyTime.const c) ComputableInPolyTime.id'

theorem psiQ_polyTime : ComputableInPolyTime psiQ encRat encRat := by
  unfold psiQ
  polytime

@[fun_prop]
theorem psiQ_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℚ}
    (hf : ComputableInPolyTime f input encRat) :
    ComputableInPolyTime (fun a ↦ psiQ (f a)) input encRat := psiQ_polyTime.comp hf

theorem logUpQ_polyTime : ComputableInPolyTime logUpQ encRat encRat := by
  unfold logUpQ
  exact ComputableInPolyTime.rat_add' (unaryCastQ_polyTime' (log2Floor_polyTime'
    (ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1) ComputableInPolyTime.id')))
    (ComputableInPolyTime.const 1)

@[fun_prop]
theorem logUpQ_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℚ}
    (hf : ComputableInPolyTime f input encRat) :
    ComputableInPolyTime (fun a ↦ logUpQ (f a)) input encRat := logUpQ_polyTime.comp hf

theorem sbarQ_polyTime : ComputableInPolyTime sbarQ encRat encRat := by
  unfold sbarQ
  polytime

@[fun_prop]
theorem sbarQ_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℚ}
    (hf : ComputableInPolyTime f input encRat) :
    ComputableInPolyTime (fun a ↦ sbarQ (f a)) input encRat := sbarQ_polyTime.comp hf

/-- **`δ̄₀ = C_rob ψ̄(7x)`**, as a function of `(C_rob, x)`. -/
theorem delta0Q_polyTime :
    ComputableInPolyTime (fun p : ℚ × ℚ ↦ delta0Q p.1 p.2) (encPair encRat encRat) encRat := by
  unfold delta0Q
  polytime

@[fun_prop]
theorem delta0Q_polyTime' {α : Type} {input : α ↪ List Bool} {f g : α → ℚ}
    (hf : ComputableInPolyTime f input encRat) (hg : ComputableInPolyTime g input encRat) :
    ComputableInPolyTime (fun a ↦ delta0Q (f a) (g a)) input encRat :=
  delta0Q_polyTime.comp (hf.prod hg)

/-! ### The sketch dimension -/

/-- The arguments `(C_A, d, k, β)` of the sketch dimension. -/
abbrev encMArgs : ℚ × ℕ × ℕ × ℚ ↪ List Bool := encPair encRat (encPair encNat (encPair encNat encRat))

theorem mThreshQ_polyTime :
    ComputableInPolyTime (fun p : ℚ × ℕ × ℕ × ℚ ↦ mThreshQ p.1 p.2.1 p.2.2.1 p.2.2.2) encMArgs
      encRat := by
  unfold mThreshQ
  polytime

theorem mBarQ_polyTime :
    ComputableInPolyTime (fun p : ℚ × ℕ × ℕ × ℚ ↦ mBarQ p.1 p.2.1 p.2.2.1 p.2.2.2) encMArgs
      encNat := by
  unfold mBarQ
  have h := MaxCut.TM.natCeil_polyTime.comp mThreshQ_polyTime
  have h2 := ComputableInPolyTime.binary_sqrt' h
  polytime

/-- **The sketch dimension `m = min {d, m̄}`**, in binary. -/
theorem mQ_polyTime :
    ComputableInPolyTime (fun p : ℚ × ℕ × ℕ × ℚ ↦ mQ p.1 p.2.1 p.2.2.1 p.2.2.2) encMArgs encNat := by
  unfold mQ
  simp only [min_def]
  have hd : ComputableInPolyTime (fun p : ℚ × ℕ × ℕ × ℚ ↦ p.2.1) encMArgs encNat := by polytime
  simpa only [decide_eq_true_eq] using
    (ComputableInPolyTime.binary_le' hd mBarQ_polyTime).ite' hd mBarQ_polyTime

@[fun_prop]
theorem mQ_polyTime' {α : Type} {input : α ↪ List Bool} {f₁ f₄ : α → ℚ} {f₂ f₃ : α → ℕ}
    (h₁ : ComputableInPolyTime f₁ input encRat) (h₂ : ComputableInPolyTime f₂ input encNat)
    (h₃ : ComputableInPolyTime f₃ input encNat) (h₄ : ComputableInPolyTime f₄ input encRat) :
    ComputableInPolyTime (fun a ↦ mQ (f₁ a) (f₂ a) (f₃ a) (f₄ a)) input encNat :=
  mQ_polyTime.comp (h₁.prod (h₂.prod (h₃.prod h₄)))

/-! ### The zeroing radius -/

theorem list_sum_map_range_rat (f : ℕ → ℚ) (q : ℕ) :
    ((List.range q).map f).sum = ∑ i ∈ Finset.range q, f i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- `ln2Sum` as a list sum. -/
theorem ln2Sum_eq_list (N : ℕ) :
    ln2Sum N = ((List.range N).map fun i : ℕ ↦ (1 / 2 : ℚ) ^ (i + 1) / ((i : ℚ) + 1)).sum := by
  rw [list_sum_map_range_rat]; rfl

attribute [local fun_prop] MaxCut.TM.ratSum_polyTime'

/-- `∑_{i < N} 2^{-(i+1)}/(i+1)`, with `N` in unary. -/
theorem ln2Sum_polyTime : ComputableInPolyTime ln2Sum encUnary encRat := by
  have e : ln2Sum = fun N ↦ ((List.range N).map fun i : ℕ ↦ (1 / 2 : ℚ) ^ (i + 1) / ((i : ℚ) + 1)).sum :=
    funext ln2Sum_eq_list
  rw [e]
  polytime

@[fun_prop]
theorem ln2Sum_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a ↦ ln2Sum (f a)) input encRat := ln2Sum_polyTime.comp hf

theorem ln2Hi_polyTime : ComputableInPolyTime ln2Hi encUnary encRat := by
  unfold ln2Hi
  polytime

@[fun_prop]
theorem ln2Hi_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a ↦ ln2Hi (f a)) input encRat := ln2Hi_polyTime.comp hf

theorem ln2Terms_polyTime : ComputableInPolyTime ln2Terms encUnary encUnary := by
  unfold ln2Terms
  polytime

@[fun_prop]
theorem ln2Terms_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a ↦ ln2Terms (f a)) input encUnary := ln2Terms_polyTime.comp hf

theorem sqrtTwoLogUpQ_polyTime : ComputableInPolyTime sqrtTwoLogUpQ encRat encRat := by
  unfold sqrtTwoLogUpQ
  have ht : ComputableInPolyTime (fun y : ℚ ↦ log2Floor (y ^ 16)) encRat encUnary :=
    log2Floor_polyTime' (ComputableInPolyTime.rat_pow' ComputableInPolyTime.id'
      (ComputableInPolyTime.const 16))
  have hu := ln2Hi_polyTime' (ln2Terms_polyTime' ht)
  have hX : ComputableInPolyTime
      (fun y : ℚ ↦ 32 * ((log2Floor (y ^ 16) : ℚ) + 1) * ln2Hi (ln2Terms (log2Floor (y ^ 16))))
      encRat encRat :=
    ComputableInPolyTime.rat_mul' (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 32)
      (ComputableInPolyTime.rat_add' (unaryCastQ_polyTime' ht) (ComputableInPolyTime.const 1))) hu
  have hq := ComputableInPolyTime.binary_sqrt' (MaxCut.TM.natCeil_polyTime.comp hX)
  exact ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_add'
    (ComputableInPolyTime.rat_natCast.comp hq) (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.const 16)

@[fun_prop]
theorem sqrtTwoLogUpQ_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℚ}
    (hf : ComputableInPolyTime f input encRat) :
    ComputableInPolyTime (fun a ↦ sqrtTwoLogUpQ (f a)) input encRat :=
  sqrtTwoLogUpQ_polyTime.comp hf

theorem twoSqrtUpQ_polyTime : ComputableInPolyTime twoSqrtUpQ encNat encRat := by
  unfold twoSqrtUpQ
  polytime

@[fun_prop]
theorem twoSqrtUpQ_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f input encNat) :
    ComputableInPolyTime (fun a ↦ twoSqrtUpQ (f a)) input encRat := twoSqrtUpQ_polyTime.comp hf

/-- The arguments `(R, n, d, β)` of the zeroing radius. -/
abbrev encRArgs : ℚ × ℕ × ℕ × ℚ ↪ List Bool := encPair encRat (encPair encNat (encPair encNat encRat))

/-- **The zeroing radius `R̄_alg + 1`.** -/
theorem RbarQ_polyTime :
    ComputableInPolyTime (fun p : ℚ × ℕ × ℕ × ℚ ↦ RbarQ p.1 p.2.1 p.2.2.1 p.2.2.2) encRArgs
      encRat := by
  unfold RbarQ
  polytime

@[fun_prop]
theorem RbarQ_polyTime' {α : Type} {input : α ↪ List Bool} {f₁ f₄ : α → ℚ} {f₂ f₃ : α → ℕ}
    (h₁ : ComputableInPolyTime f₁ input encRat) (h₂ : ComputableInPolyTime f₂ input encNat)
    (h₃ : ComputableInPolyTime f₃ input encNat) (h₄ : ComputableInPolyTime f₄ input encRat) :
    ComputableInPolyTime (fun a ↦ RbarQ (f₁ a) (f₂ a) (f₃ a) (f₄ a)) input encRat :=
  RbarQ_polyTime.comp (h₁.prod (h₂.prod (h₃.prod h₄)))

/-! ### The record mesh `ℓ₀` -/

/-- **The mesh `ℓ₀ = ⌈log₂ ⌈20k/η⌉⌉`** (`meshOf`), in unary, as a function of `(k, η)`. -/
theorem meshOf_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℚ ↦ SparseMean.Bit.meshOf p.1 p.2) (encPair encNat encRat)
      encUnary := by
  unfold SparseMean.Bit.meshOf
  polytime

end SparseMean.TM
