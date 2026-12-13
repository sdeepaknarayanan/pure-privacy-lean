module

public import ListDecoding.FiniteParameters
public import MaxCut.TM.ParamsCert
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! Exact binary root search and dyadic parameter arithmetic. -/

@[expose] public section

open Turing.MultiTapeTM

namespace ListDecoding

private def natBracketStep (test : ℕ → Bool) (state : ℕ × ℕ) : ℕ × ℕ :=
  if state.2 ≤ state.1 + 1 then state
  else
    let middle := (state.1 + state.2) / 2
    if test middle then (state.1, middle) else (middle, state.2)

private theorem searchNatInterval_as_fold (test : ℕ → Bool) (fuel lower upper : ℕ) :
    searchNatInterval test fuel lower upper =
      ((List.replicate fuel true).foldl (fun state _ => natBracketStep test state) (lower, upper)).2 := by
  induction fuel generalizing lower upper with
  | zero => rfl
  | succ fuel ih =>
    rw [searchNatInterval, List.replicate_succ, List.foldl_cons]
    unfold natBracketStep
    by_cases h : upper ≤ lower + 1
    · simp only [ite_eq_left h]
      have hfix (l : List Bool) :
          l.foldl (fun state _ => natBracketStep test state) (lower, upper) = (lower, upper) := by
        induction l with
        | nil => rfl
        | cons v l ih =>
          rw [List.foldl_cons]
          simp only [natBracketStep, ite_eq_left h]
          exact ih
      change upper = ((List.replicate fuel true).foldl
        (fun state _ => natBracketStep test state) (lower, upper)).2
      rw [hfix]
    · simp only [ite_eq_right h]
      split <;> exact ih _ _

private theorem natBracketStep_properties (test : ℕ → Bool) (state : ℕ × ℕ)
    (h : state.1 ≤ state.2) :
    (natBracketStep test state).1 ≤ (natBracketStep test state).2 ∧
      (natBracketStep test state).2 ≤ state.2 := by
  unfold natBracketStep
  split
  · exact ⟨h, le_rfl⟩
  · dsimp only
    split <;> exact ⟨by omega, by omega⟩

private theorem natBracketFold_properties (test : ℕ → Bool) (bits : List Bool) (state : ℕ × ℕ)
    (h : state.1 ≤ state.2) :
    let r := bits.foldl (fun state _ => natBracketStep test state) state
    r.1 ≤ r.2 ∧ r.2 ≤ state.2 := by
  induction bits generalizing state with
  | nil => exact ⟨h, le_rfl⟩
  | cons b bs ih =>
    have hh := natBracketStep_properties test state h
    have hn := ih _ hh.1
    exact ⟨hn.1, hn.2.trans hh.2⟩

/-- Compile the exact bounded natural search with binary endpoints and a unary depth. -/
theorem searchNatInterval_polyTime {A : Type} {encA : A ↪ List Bool} {test : A → ℕ → Bool}
    {fuel lower upper : A → ℕ}
    (ht : ComputableInPolyTime (fun v : A × ℕ => test v.1 v.2) (encPair encA encNat) encBool)
    (hf : ComputableInPolyTime fuel encA encUnary)
    (hl : ComputableInPolyTime lower encA encNat) (hu : ComputableInPolyTime upper encA encNat)
    (hle : ∀ a, lower a ≤ upper a) :
    ComputableInPolyTime (fun a => searchNatInterval (test a) (fuel a) (lower a) (upper a))
      encA encNat := by
  let bracket := encPair encNat encNat
  have hstep : ComputableInPolyTime (fun v : (A × (ℕ × ℕ)) × Bool => natBracketStep (test v.1.1) v.1.2)
      (encPair (encPair encA bracket) encBool) bracket := by
    let left := ComputableInPolyTime.fst (encPair encA bracket) encBool
    let pair := (ComputableInPolyTime.snd encA bracket).comp left
    have hlo := (ComputableInPolyTime.fst encNat encNat).comp pair
    have hhi := (ComputableInPolyTime.snd encNat encNat).comp pair
    have hnear := ComputableInPolyTime.binary_le.comp (hhi.prod
      (ComputableInPolyTime.binary_add' hlo (ComputableInPolyTime.const 1)))
    have hmid := ComputableInPolyTime.binary_shiftRight'
      (ComputableInPolyTime.binary_add' hlo hhi) (ComputableInPolyTime.const 1)
    have ht' := ht.comp (((ComputableInPolyTime.fst encA bracket).comp left).prod hmid)
    exact (ComputableInPolyTime.ite hnear pair (ComputableInPolyTime.ite ht' (hlo.prod hmid) (hmid.prod hhi))).of_enc_eq
      fun v => by simp only [natBracketStep, Nat.shiftRight_eq_div_pow, pow_one, Function.comp_def,
        decide_eq_true_eq]
  let B (a : A) := 3 * (encNat (upper a)).length + 1
  have hb : PolyBounded (fun a => (encA a).length) B :=
    ((PolyBounded.const 3).mul hu.polyBounded_length).add (PolyBounded.const 1)
  have hh := ComputableInPolyTime.foldlWith (encA := encBool) (encL := encList encBool) (encB := bracket)
    (step := fun a state _ => natBracketStep (test a) state) ComputableInPolyTime.id'
    (ComputableInPolyTime.replicate hf (ComputableInPolyTime.const true))
    (hl.prod hu) hstep (B := B) hb (fun a i _ => by
      let r := ((List.replicate (fuel a) true).take i).foldl (fun state _ => natBracketStep (test a) state)
        (lower a, upper a)
      have hr := natBracketFold_properties (test a) ((List.replicate (fuel a) true).take i)
        (lower a, upper a) (hle a)
      have h1 : (encNat r.1).length ≤ (encNat (upper a)).length := length_encNat_mono (hr.1.trans hr.2)
      have h2 : (encNat r.2).length ≤ (encNat (upper a)).length := length_encNat_mono hr.2
      change (encPair encNat encNat r).length ≤ B a
      rw [length_encPair]
      change 2 * (encNat r.1).length + 1 + (encNat r.2).length ≤ 3 * (encNat (upper a)).length + 1
      omega)
  exact hh.snd'.of_enc_eq fun a => congrArg encNat
    (searchNatInterval_as_fold (test a) (fuel a) (lower a) (upper a))

/-- Root computation keeps its potentially large search endpoints in binary. -/
theorem ceilPowerRoot_binary_polyTime {A : Type} {encA : A ↪ List Bool}
    {power : A → ℕ} {value : A → ℚ}
    (hp : ComputableInPolyTime power encA encUnary) (hv : ComputableInPolyTime value encA encRat) :
    ComputableInPolyTime (fun a => ceilPowerRoot (power a) (value a)) encA encNat := by
  let n (a : A) := max 1 ⌈value a⌉₊
  have hceil := MaxCut.TM.natCeil_polyTime' hv
  have hN : ComputableInPolyTime n encA encNat := by
    refine (ComputableInPolyTime.ite (ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.const 1) hceil) hceil (ComputableInPolyTime.const 1)).of_enc_eq fun a => ?_
    by_cases h : 1 < ⌈value a⌉₊
    · simp [n, h, h.le]
    · simp [n, h, le_of_not_gt]
  let test (a : A) (x : ℕ) := decide (value a ≤ (x : ℚ) ^ (power a))
  have hTest : ComputableInPolyTime (fun v : A × ℕ => test v.1 v.2) (encPair encA encNat) encBool := by
    let fst := ComputableInPolyTime.fst encA encNat
    have hval := ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.snd encA encNat)
    exact ComputableInPolyTime.rat_le' (hv.comp fst) (ComputableInPolyTime.rat_pow' hval (hp.comp fst))
  have hSearch := searchNatInterval_polyTime (test := test) hTest
    (ComputableInPolyTime.binary_clog_two.comp hN) (ComputableInPolyTime.const 0) hN
    (fun a => Nat.zero_le (n a))
  exact (ComputableInPolyTime.ite (ComputableInPolyTime.rat_le' hv (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.const 0) hSearch).of_enc_eq fun a => by
      simp only [ceilPowerRoot, test, n, Function.comp_def, decide_eq_true_eq]

/-- A known unary magnitude bound turns the binary root into a unary field reader. -/
theorem ceilPowerRoot_polyTime {A : Type} {encA : A ↪ List Bool} {power bound : A → ℕ} {value : A → ℚ}
    (hp : ComputableInPolyTime power encA encUnary) (hv : ComputableInPolyTime value encA encRat)
    (hb : ComputableInPolyTime bound encA encUnary) (hle : ∀ a, ceilPowerRoot (power a) (value a) ≤ bound a) :
    ComputableInPolyTime (fun a => ceilPowerRoot (power a) (value a)) encA encUnary :=
  (ComputableInPolyTime.binary_min_unary' hb (ceilPowerRoot_binary_polyTime hp hv)).of_enc_eq
    fun a => congrArg encUnary (Nat.min_eq_right (hle a)).symm

end ListDecoding
