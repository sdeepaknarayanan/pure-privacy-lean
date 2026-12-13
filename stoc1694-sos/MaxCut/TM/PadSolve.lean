module

public import SumOfSquaresSolver.Spec
public import CslibFrontier.Tactic.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max

@[expose] public section

/-!
# The solver under a unary pad

sos-lean's solver runs within `timeBound C x = (|P|+2)^{C(ℓ+1)} (|η,γ|+2)^C` steps, a bound whose
exponent grows with the degree `ℓ` of the problem. `padSolve C solve (N, x)` runs it only when this
bound is at most `N`, and otherwise answers `none`. With `N` given in unary, `padSolve` is
computable in polynomial time (`padSolve_polyTime`): the test is decided by capped unary arithmetic
(`capTB`), and the solver's time is charged to the pad.

The encodings of `SumOfSquaresSolver/Spec.lean` agree by definition with those of cslib-frontier
(`encPair_eq`, `encNat_eq`, `encRat_eq`, ...).
-/

set_option autoImplicit false

open Turing.MultiTapeTM SoS.Solver

namespace MaxCut.TM

/-! ### The encodings agree -/

theorem frame_eq (w : List Bool) : SoS.Solver.Encoding.frame w = Turing.MultiTapeTM.frame w := rfl

theorem encPair_eq {α β : Type} (a : α ↪ List Bool) (b : β ↪ List Bool) :
    SoS.Solver.Encoding.encPair a b = Turing.MultiTapeTM.encPair a b := by
  ext p; rfl

theorem encList_eq {α : Type} (a : α ↪ List Bool) :
    SoS.Solver.Encoding.encList a = Turing.MultiTapeTM.encList a := by
  ext l; rfl

theorem encNat_eq : SoS.Solver.Encoding.encNat = Turing.MultiTapeTM.encNat := by
  ext n; rfl

theorem encOption_eq {α : Type} (a : α ↪ List Bool) :
    SoS.Solver.Encoding.encOption a = Turing.MultiTapeTM.encOption a := by
  ext o; rfl

theorem encInt_eq : SoS.Solver.Encoding.encInt = Turing.MultiTapeTM.encIntBin := by
  ext z; rfl

theorem encRat_eq : SoS.Solver.Encoding.encRat = Turing.MultiTapeTM.encRat := by
  ext q; rfl

/-! ### Capped powers -/

/-- `min (bᵉ) (cap + 1)`, by multiplying with capping. -/
def capPow (cap b e : ℕ) : ℕ := (List.range e).foldl (fun acc _ ↦ min (acc * b) (cap + 1)) (min 1 (cap + 1))

theorem capPow_eq {cap b : ℕ} (hb : 1 ≤ b) (e : ℕ) : capPow cap b e = min (b ^ e) (cap + 1) := by
  induction e with
  | zero => simp [capPow]
  | succ e ih =>
    simp only [capPow, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih, pow_succ]
    rcases le_total (b ^ e) (cap + 1) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]
      have : cap + 1 ≤ b ^ e * b := h.trans (Nat.le_mul_of_pos_right _ hb)
      have : cap + 1 ≤ (cap + 1) * b := Nat.le_mul_of_pos_right _ hb
      omega

/-- The capped power, with its parameters carried in the state. -/
def capStep (s : ℕ × ℕ × ℕ) (_ : ℕ) : ℕ × ℕ × ℕ := (min (s.1 * s.2.1) (s.2.2 + 1), s.2.1, s.2.2)

theorem capPow_eq_fold (cap b e : ℕ) :
    capPow cap b e = ((List.range e).foldl capStep (min 1 (cap + 1), b, cap)).1 := by
  unfold capPow
  suffices h : ∀ (l : List ℕ) (a : ℕ), (l.foldl capStep (a, b, cap)) =
      (l.foldl (fun acc _ ↦ min (acc * b) (cap + 1)) a, b, cap) by rw [h]
  intro l
  induction l with
  | nil => intro a; rfl
  | cons x l ih => intro a; simp only [List.foldl_cons, capStep]; exact ih _

theorem capStep_polyTime : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × ℕ ↦ capStep p.1 p.2)
    (encPair (encPair encUnary (encPair encUnary encUnary)) encUnary)
    (encPair encUnary (encPair encUnary encUnary)) := by
  unfold capStep
  polytime

theorem capFold_spec (cap b : ℕ) (l : List ℕ) (a : ℕ) (ha : a ≤ cap + 1) :
    (l.foldl capStep (a, b, cap)).1 ≤ cap + 1 ∧ (l.foldl capStep (a, b, cap)).2 = (b, cap) := by
  induction l generalizing a with
  | nil => exact ⟨ha, rfl⟩
  | cons x l ih => exact ih _ (min_le_right _ _)

theorem capPow_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ ↦ capPow x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encUnary)) encUnary := by
  have hfold : ComputableInPolyTime
      (fun x : ℕ × ℕ × ℕ ↦ (List.range x.2.2).foldl capStep (min 1 (x.1 + 1), x.2.1, x.1))
      (encPair encUnary (encPair encUnary encUnary)) (encPair encUnary (encPair encUnary encUnary)) := by
    refine ComputableInPolyTime.foldl' (encA := encUnary) (encL := encList encUnary)
      (B := fun x : ℕ × ℕ × ℕ ↦ 2 * (x.1 + 1) + 2 * x.2.1 + x.1 + 3) ?_ ?_ capStep_polyTime ?_ ?_
    · polytime
    · polytime
    · refine PolyBounded.of_forall_le 4 1 fun x ↦ ?_
      simp only [length_encPair, encUnary_apply, List.length_replicate, pow_one]
      omega
    · intro x i _
      obtain ⟨h1, h2⟩ := capFold_spec x.1 x.2.1 ((List.range x.2.2).take i) (min 1 (x.1 + 1))
        (min_le_right _ _)
      set st := ((List.range x.2.2).take i).foldl capStep (min 1 (x.1 + 1), x.2.1, x.1)
      have : st = (st.1, x.2.1, x.1) := by rw [← h2]
      rw [this]
      simp only [length_encPair, encUnary_apply, List.length_replicate]
      omega
  have h := (ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp hfold
  have e : (fun x : ℕ × ℕ × ℕ ↦ capPow x.1 x.2.1 x.2.2) = fun x ↦
      ((List.range x.2.2).foldl capStep (min 1 (x.1 + 1), x.2.1, x.1)).1 :=
    funext fun x ↦ capPow_eq_fold _ _ _
  rw [e]
  exact h

/-! ### The test `timeBound C x ≤ N` -/

/-- The rest of a problem, after its two leading numbers. -/
abbrev restEnc : ((List RawPoly × List RawPoly) × (RawPoly × List RawPoly)) ↪ List Bool :=
  SoS.Solver.Encoding.encPair
    (SoS.Solver.Encoding.encPair (SoS.Solver.Encoding.encList encRawPoly)
      (SoS.Solver.Encoding.encList encRawPoly))
    (SoS.Solver.Encoding.encPair encRawPoly (SoS.Solver.Encoding.encList encRawPoly))

theorem encProblem_eq : encProblem =
    Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat restEnc) := by
  ext p; rfl

theorem encInput_eq : encInput =
    Turing.MultiTapeTM.encPair encProblem
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encRat Turing.MultiTapeTM.encRat) := by
  ext x; rfl

/-- The capped time bound. -/
def capTB (C N : ℕ) (x : Input) : ℕ :=
  min (capPow N ((encProblem x.1).length + 2) (C * (min x.1.2.1 N + 1)) *
    capPow N ((Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encRat Turing.MultiTapeTM.encRat
      x.2).length + 2) C) (N + 1)

theorem min_mul_min_le_iff {x y N : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    min (min x (N + 1) * min y (N + 1)) (N + 1) ≤ N ↔ x * y ≤ N := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    rcases le_total x (N + 1) with h1 | h1 <;> rcases le_total y (N + 1) with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2] at h; omega
    · rw [min_eq_left h1, min_eq_right h2] at h
      have : N + 1 ≤ x * (N + 1) := Nat.le_mul_of_pos_left _ hx
      omega
    · rw [min_eq_right h1, min_eq_left h2] at h
      have : N + 1 ≤ (N + 1) * y := Nat.le_mul_of_pos_right _ hy
      omega
    · rw [min_eq_right h1, min_eq_right h2] at h
      have : N + 1 ≤ (N + 1) * (N + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
  · intro h
    have hx' : x ≤ N := (Nat.le_mul_of_pos_right _ hy).trans h
    have hy' : y ≤ N := (Nat.le_mul_of_pos_left _ hx).trans h
    rw [min_eq_left (by omega : x ≤ N + 1), min_eq_left (by omega : y ≤ N + 1)]
    omega

theorem capTB_le_iff {C : ℕ} (hC : 1 ≤ C) (N : ℕ) (x : Input) :
    capTB C N x ≤ N ↔ timeBound C x ≤ N := by
  unfold capTB timeBound
  set L1 := (encProblem x.1).length + 2
  set L2 := (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encRat Turing.MultiTapeTM.encRat
    x.2).length + 2
  have hL1 : 2 ≤ L1 := by omega
  have hL2 : 1 ≤ L2 := by omega
  have hb : L2 ^ C ≥ 1 := Nat.one_le_pow _ _ hL2
  have hL2' : ((SoS.Solver.Encoding.encPair SoS.Solver.Encoding.encRat SoS.Solver.Encoding.encRat)
      x.2).length + 2 = L2 := rfl
  have hdeg : x.1.degree = x.1.2.1 := rfl
  rw [capPow_eq (by omega), capPow_eq hL2, hL2', hdeg]
  rcases le_total x.1.2.1 N with hd | hd
  · rw [min_eq_left hd]
    exact min_mul_min_le_iff (Nat.one_le_pow _ _ (by omega)) hb
  · rw [min_eq_right hd]
    have h1 : N + 1 ≤ L1 ^ (C * (N + 1)) := by
      calc N + 1 ≤ 2 ^ (N + 1) := Nat.lt_two_pow_self.le
        _ ≤ 2 ^ (C * (N + 1)) := Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ hC)
        _ ≤ L1 ^ (C * (N + 1)) := Nat.pow_le_pow_left hL1 _
    have h2 : N + 1 ≤ L1 ^ (C * (x.1.2.1 + 1)) :=
      h1.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by omega)))
    rw [min_eq_right h1]
    constructor
    · intro h
      have : N + 1 ≤ (N + 1) * min (L2 ^ C) (N + 1) :=
        Nat.le_mul_of_pos_right _ (lt_min (by omega) (by omega))
      rw [min_eq_right (show N + 1 ≤ (N + 1) * min (L2 ^ C) (N + 1) from this)] at h
      omega
    · intro h
      have : N + 1 ≤ L1 ^ (C * (x.1.2.1 + 1)) * L2 ^ C := h2.trans (Nat.le_mul_of_pos_right _ hb)
      omega

/-! ### Certificates -/

variable {α : Type} {input : α ↪ List Bool}

@[fun_prop]
theorem capPow_polyTime' {cap b e : α → ℕ} (hcap : ComputableInPolyTime cap input encUnary)
    (hb : ComputableInPolyTime b input encUnary) (he : ComputableInPolyTime e input encUnary) :
    ComputableInPolyTime (fun a ↦ capPow (cap a) (b a) (e a)) input encUnary :=
  capPow_polyTime.comp (hcap.prod (hb.prod he))

theorem unary_le_test {l r : α → ℕ} (hl : ComputableInPolyTime l input encUnary)
    (hr : ComputableInPolyTime r input encUnary) :
    ComputableInPolyTime (fun a ↦ decide (l a ≤ r a)) input encBool := by
  have h := ComputableInPolyTime.unary_eq' (ComputableInPolyTime.unary_sub' hl hr)
    (ComputableInPolyTime.const (encIn := input) (encOut := encUnary) 0)
  have e : (fun a ↦ decide (l a ≤ r a)) = fun a ↦ decide (l a - r a = 0) := by
    funext a; simp [Nat.sub_eq_zero_iff_le]
  rw [e]; exact h

/-- The test `capTB C N x ≤ N` is decided in polynomial time. -/
theorem capTB_test_polyTime (C : ℕ) :
    ComputableInPolyTime (fun p : ℕ × Input ↦ decide (capTB C p.1 p.2 ≤ p.1))
      (Turing.MultiTapeTM.encPair encUnary encInput) encBool := by
  have hN : ComputableInPolyTime (fun p : ℕ × Input ↦ p.1)
      (Turing.MultiTapeTM.encPair encUnary encInput) encUnary := ComputableInPolyTime.fst _ _
  have hx : ComputableInPolyTime (fun p : ℕ × Input ↦ p.2)
      (Turing.MultiTapeTM.encPair encUnary encInput)
      (Turing.MultiTapeTM.encPair encProblem
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encRat Turing.MultiTapeTM.encRat)) := by
    rw [← encInput_eq]; exact ComputableInPolyTime.snd _ _
  have hP : ComputableInPolyTime (fun p : ℕ × Input ↦ p.2.1)
      (Turing.MultiTapeTM.encPair encUnary encInput) encProblem :=
    (ComputableInPolyTime.fst _ _).comp hx
  have hacc : ComputableInPolyTime (fun p : ℕ × Input ↦ p.2.2)
      (Turing.MultiTapeTM.encPair encUnary encInput)
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encRat Turing.MultiTapeTM.encRat) :=
    (ComputableInPolyTime.snd _ _).comp hx
  have hP' : ComputableInPolyTime (fun p : ℕ × Input ↦ p.2.1)
      (Turing.MultiTapeTM.encPair encUnary encInput)
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat restEnc)) := by
    rw [← encProblem_eq]; exact hP
  have hdeg : ComputableInPolyTime (fun p : ℕ × Input ↦ p.2.1.2.1)
      (Turing.MultiTapeTM.encPair encUnary encInput) Turing.MultiTapeTM.encNat :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hP')
  have hL1 : ComputableInPolyTime (fun p : ℕ × Input ↦ (encProblem p.2.1).length)
      (Turing.MultiTapeTM.encPair encUnary encInput) encUnary :=
    (ComputableInPolyTime.encoding_length encProblem).comp hP
  have hL2 : ComputableInPolyTime (fun p : ℕ × Input ↦
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encRat Turing.MultiTapeTM.encRat p.2.2).length)
      (Turing.MultiTapeTM.encPair encUnary encInput) encUnary :=
    (ComputableInPolyTime.encoding_length _).comp hacc
  have hmin : ComputableInPolyTime (fun p : ℕ × Input ↦ min p.1 p.2.1.2.1)
      (Turing.MultiTapeTM.encPair encUnary encInput) encUnary :=
    ComputableInPolyTime.binary_min_unary' hN hdeg
  have hcap : ComputableInPolyTime (fun p : ℕ × Input ↦ capTB C p.1 p.2)
      (Turing.MultiTapeTM.encPair encUnary encInput) encUnary := by
    have e : (fun p : ℕ × Input ↦ capTB C p.1 p.2) = fun p ↦
        min (capPow p.1 ((encProblem p.2.1).length + 2) (C * (min p.1 p.2.1.2.1 + 1)) *
          capPow p.1 ((Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encRat
            Turing.MultiTapeTM.encRat p.2.2).length + 2) C) (p.1 + 1) := by
      funext p; unfold capTB; rw [min_comm p.2.1.2.1]
    rw [e]
    have hc : ComputableInPolyTime (fun _ : ℕ × Input ↦ C)
        (Turing.MultiTapeTM.encPair encUnary encInput) encUnary := ComputableInPolyTime.const _
    have h2 : ComputableInPolyTime (fun _ : ℕ × Input ↦ 2)
        (Turing.MultiTapeTM.encPair encUnary encInput) encUnary := ComputableInPolyTime.const _
    have h1 : ComputableInPolyTime (fun _ : ℕ × Input ↦ 1)
        (Turing.MultiTapeTM.encPair encUnary encInput) encUnary := ComputableInPolyTime.const _
    have ha := capPow_polyTime' hN (ComputableInPolyTime.unary_add' hL1 h2)
      (ComputableInPolyTime.unary_mul' hc (ComputableInPolyTime.unary_add' hmin h1))
    have hb := capPow_polyTime' hN (ComputableInPolyTime.unary_add' hL2 h2) hc
    exact ComputableInPolyTime.unary_min' (ComputableInPolyTime.unary_mul' ha hb)
      (ComputableInPolyTime.unary_add' hN h1)
  exact unary_le_test hcap hN

/-! ### The padded solver -/

/-- Run the solver when its time bound fits in the pad. -/
def padSolve (C : ℕ) (solve : Input → Output) (p : ℕ × Input) : Output :=
  if timeBound C p.2 ≤ p.1 then solve p.2 else none

/-- **The padded solver is computable in polynomial time.** -/
theorem padSolve_polyTime {C : ℕ} (hC : 1 ≤ C) {solve : Input → Output}
    (hs : Turing.MultiTapeTM.ComputableInTimeAndSpace solve encInput encOutput (timeBound C)
      (fun x ↦ timeBound C x + (encInput x).length)) :
    ComputableInPolyTime (padSolve C solve) (Turing.MultiTapeTM.encPair encUnary encInput)
      encOutput := by
  set E := Turing.MultiTapeTM.encPair encUnary encInput
  have hcondP : ComputableInPolyTime (fun p : ℕ × Input ↦ decide (timeBound C p.2 ≤ p.1)) E
      encBool := by
    have e : (fun p : ℕ × Input ↦ decide (timeBound C p.2 ≤ p.1)) =
        fun p ↦ decide (capTB C p.1 p.2 ≤ p.1) := by
      funext p; simp [capTB_le_iff hC]
    rw [e]; exact capTB_test_polyTime C
  obtain ⟨Tc, Sc, hTc, hSc, hcO⟩ := hcondP.exists_computableInO
  have hsO : ComputableInO solve encInput encOutput (timeBound C)
      (fun x ↦ timeBound C x + (encInput x).length) :=
    ComputableInO.of_bounds hs 1 (fun _ ↦ by omega) (fun _ ↦ by omega)
      (fun x ↦ by have := hs.length_le x; omega)
  have hfO := hsO.comp (ComputableInO.snd encUnary encInput)
  have hgO := ComputableInO.const (encIn := E) (encMid := encOutput) (none : Output)
  have hite := ComputableInO.ite hcO hfO hgO
  have hlen : ∀ p : ℕ × Input, p.1 ≤ (E p).length := fun p ↦ by
    simp only [E, length_encPair, encUnary_apply, List.length_replicate]; omega
  have hlen2 : ∀ p : ℕ × Input, (encInput p.2).length ≤ (E p).length := fun p ↦ by
    simp only [E, length_encPair]; omega
  have hpoly := hite.computableInPolyTime
    ((hTc.add ((PolyBounded.self).add (PolyBounded.self))).mono fun p ↦ by
      beta_reduce
      split_ifs with h
      · have h1 := hlen p
        have h3 : (Turing.MultiTapeTM.encPair encUnary encInput p).length = (E p).length := rfl
        simp only [decide_eq_true_eq] at h
        simp only [Function.comp_apply] at *
        omega
      · omega)
    ((hSc.add ((PolyBounded.self).add ((PolyBounded.self).add PolyBounded.self))).mono fun p ↦ by
      beta_reduce
      split_ifs with h
      · have h1 := hlen p
        have h2 := hlen2 p
        have h3 : (Turing.MultiTapeTM.encPair encUnary encInput p).length = (E p).length := rfl
        simp only [decide_eq_true_eq] at h
        simp only [Function.comp_apply] at *
        omega
      · omega)
  have e : padSolve C solve = fun p ↦ if decide (timeBound C p.2 ≤ p.1) then
      (solve ∘ Prod.snd) p else none := by
    funext p; simp [padSolve]
  rw [e]; exact hpoly

end MaxCut.TM
