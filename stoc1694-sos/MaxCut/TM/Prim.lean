module

public import MaxCut.TM.RatSum
public import MaxCut.Algorithm
public import MaxCut.DyadicCat
public import MaxCut.ReleaseConcrete
public import MaxCut.SelectConcrete
public import MaxCut.RoundConcrete
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends

@[expose] public section

/-!
# Sampling primitives on lists

List versions of the draws used by the algorithm, with polynomial-time certificates:

* `bitsVal q l`: the value of the first `q` coins (`bitsVal_eq`: the ticket of `blockOf q l`);
* `countsL q lower`: the ticket table (`countsL_eq`: `transitionCounts`);
* `selectF`: ticket selection as a fold (`selectF_eq`: `selectTicket`);
* `pickIdx q lower l`: the selected index, with `pick_eq` relating it to `pick`.
-/

set_option autoImplicit false

open Turing.MultiTapeTM SBM1694FiniteWalk PurePrivacy1694.SBM

namespace MaxCut.TM

/-! ### Coin blocks -/

/-- The value of the first `q` coins, least significant first. -/
def bitsVal (q : ℕ) (l : List Bool) : ℕ :=
  ((List.range q).map fun i ↦ (if l.getD i false then 1 else 0) * 2 ^ i).sum

theorem list_sum_map_range (f : ℕ → ℕ) (q : ℕ) :
    ((List.range q).map f).sum = ∑ i ∈ Finset.range q, f i := by
  induction q with
  | zero => simp
  | succ q ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem bitsVal_eq (q : ℕ) (l : List Bool) : bitsVal q l = (blockEquivFin q (blockOf q l)).val := by
  rw [blockEquivFin, Equiv.trans_apply, finFunctionFinEquiv_apply, bitsVal, list_sum_map_range,
    ← Fin.sum_univ_eq_sum_range (fun i ↦ (if l.getD i false then 1 else 0) * 2 ^ i) q]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Equiv.piCongrRight_apply, Pi.map_apply, blockOf]
  cases l.getD (↑i) false <;> rfl

theorem bitsVal_polyTime : ComputableInPolyTime (fun p : ℕ × List Bool ↦ bitsVal p.1 p.2)
    (encPair encUnary encBits) encNat := by
  unfold bitsVal
  polytime

/-! ### Ticket tables -/

/-- The ticket table of a list of lower bounds. -/
def countsL (q : ℕ) (lower : List ℚ) : List ℕ :=
  lower.map (dyadicCount q) ++ [2 ^ q - (lower.map (dyadicCount q)).sum]

theorem countsL_eq {m : ℕ} (q : ℕ) (lower : Fin m → ℚ) :
    transitionCounts q lower = countsL q (List.ofFn lower) := by
  simp [transitionCounts, countsL, List.map_ofFn, Function.comp_def]

theorem dyadicCount_eq (q : ℕ) (x : ℚ) :
    dyadicCount q x = (Rat.floor ((2 : ℚ) ^ q * (if 0 ≤ x then x else 0))).toNat := by
  unfold dyadicCount
  rw [← Int.floor_toNat]
  by_cases h : 0 ≤ x
  · rw [if_pos h, max_eq_right h]; rfl
  · rw [if_neg h, max_eq_left (not_le.1 h).le]; rfl

theorem dyadicCount_polyTime : ComputableInPolyTime (fun p : ℕ × ℚ ↦ dyadicCount p.1 p.2)
    (encPair encUnary encRat) encNat := by
  simp only [dyadicCount_eq]
  have h : ComputableInPolyTime (fun p : ℕ × ℚ ↦ Rat.floor ((2 : ℚ) ^ p.1 * (if 0 ≤ p.2 then p.2 else 0)))
      (encPair encUnary encRat) encIntBin := by polytime
  exact ComputableInPolyTime.intBin_toNat.comp h

@[fun_prop]
theorem dyadicCount_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {g : α → ℚ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encRat) :
    ComputableInPolyTime (fun a ↦ dyadicCount (f a) (g a)) input encNat :=
  dyadicCount_polyTime.comp (hf.prod hg)

theorem countsL_polyTime : ComputableInPolyTime (fun p : ℕ × List ℚ ↦ countsL p.1 p.2)
    (encPair encUnary (encList encRat)) (encList encNat) := by
  have e : (fun p : ℕ × List ℚ ↦ countsL p.1 p.2) = fun p ↦
      p.2.map (fun x ↦ dyadicCount p.1 x) ++
        [2 ^ p.1 - (p.2.map (fun x ↦ dyadicCount p.1 x)).sum] := rfl
  rw [e]
  polytime

/-! ### Ticket selection -/

/-- One step of `selectTicket`, as a fold: the state is (remaining ticket, index, done). -/
def selStep (s : ℕ × ℕ × Bool) (c : ℕ) : ℕ × ℕ × Bool :=
  if s.2.2 then s else if s.1 < c then (s.1, s.2.1, true) else (s.1 - c, s.2.1 + 1, false)

/-- `selectTicket` as a fold. -/
def selectF (cs : List ℕ) (r : ℕ) : ℕ := (cs.foldl selStep (r, 0, false)).2.1

theorem foldl_selStep_done (cs : List ℕ) (r i : ℕ) :
    cs.foldl selStep (r, i, true) = (r, i, true) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.foldl_cons]; exact ih

theorem selectF_aux (cs : List ℕ) (r i : ℕ) :
    (cs.foldl selStep (r, i, false)).2.1 = i + selectTicket cs r := by
  induction cs generalizing r i with
  | nil => simp [selectTicket]
  | cons c cs ih =>
    rw [List.foldl_cons]
    by_cases h : r < c
    · have e : selStep (r, i, false) c = (r, i, true) := by simp [selStep, h]
      rw [e, foldl_selStep_done]
      simp [selectTicket, h]
    · have e : selStep (r, i, false) c = (r - c, i + 1, false) := by simp [selStep, h]
      rw [e, ih]
      simp only [selectTicket, h, ite_false]
      omega

theorem selectF_eq (cs : List ℕ) (r : ℕ) : selectF cs r = selectTicket cs r := by
  simp [selectF, selectF_aux]

theorem foldl_selStep_le (cs : List ℕ) (s : ℕ × ℕ × Bool) :
    (cs.foldl selStep s).1 ≤ s.1 ∧ (cs.foldl selStep s).2.1 ≤ s.2.1 + cs.length := by
  induction cs generalizing s with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (selStep s c)
    have e1 : (selStep s c).1 ≤ s.1 := by unfold selStep; split_ifs <;> simp
    have e2 : (selStep s c).2.1 ≤ s.2.1 + 1 := by unfold selStep; split_ifs <;> simp
    simp only [List.length_cons]
    omega

theorem selStep_polyTime : ComputableInPolyTime (fun p : (ℕ × ℕ × Bool) × ℕ ↦ selStep p.1 p.2)
    (encPair (encPair encNat (encPair encUnary encBool)) encNat)
    (encPair encNat (encPair encUnary encBool)) := by
  unfold selStep
  polytime

theorem selectF_polyTime : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ selectF p.1 p.2)
    (encPair (encList encNat) encNat) encUnary := by
  unfold selectF
  have h : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ p.1.foldl selStep (p.2, 0, false))
      (encPair (encList encNat) encNat) (encPair encNat (encPair encUnary encBool)) := by
    refine ComputableInPolyTime.foldl' (encA := encNat) (encL := encList encNat)
      (B := fun p ↦ 3 * (encPair (encList encNat) encNat p).length + 20)
      (ComputableInPolyTime.fst _ _) (by polytime) selStep_polyTime ?_ ?_
    · exact PolyBounded.of_forall_le 23 1 fun p ↦ by simp only [pow_one]; omega
    · intro p i _
      obtain ⟨h1, h2⟩ := foldl_selStep_le (p.1.take i) (p.2, 0, false)
      have h3 : (p.1.take i).length ≤ p.1.length := List.length_take_le' _ _
      have h4 : p.1.length ≤ (encList encNat p.1).length := length_le_length_encList _ _
      have h5 := length_encNat_mono h1
      rw [length_encPair, length_encPair, encBool_apply, length_encPair, encUnary_apply]
      simp only [List.length_singleton, List.length_replicate] at *
      omega
  exact (ComputableInPolyTime.snd _ _).fst'.comp h

@[fun_prop]
theorem bitsVal_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {g : α → List Bool}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encBits) :
    ComputableInPolyTime (fun a ↦ bitsVal (f a) (g a)) input encNat :=
  bitsVal_polyTime.comp (hf.prod hg)

@[fun_prop]
theorem countsL_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {g : α → List ℚ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input (encList encRat)) :
    ComputableInPolyTime (fun a ↦ countsL (f a) (g a)) input (encList encNat) :=
  countsL_polyTime.comp (hf.prod hg)

@[fun_prop]
theorem selectF_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → List ℕ} {g : α → ℕ}
    (hf : ComputableInPolyTime f input (encList encNat)) (hg : ComputableInPolyTime g input encNat) :
    ComputableInPolyTime (fun a ↦ selectF (f a) (g a)) input encUnary :=
  selectF_polyTime.comp (hf.prod hg)

/-! ### Draws -/

/-- The index selected by `pick`, on lists. -/
def pickIdx (q : ℕ) (lower : List ℚ) (l : List Bool) : ℕ := selectF (countsL q lower) (bitsVal q l)

theorem pick_eq {m : ℕ} (q : ℕ) (lower : Fin m → ℚ) (l : List Bool) :
    pick q lower (blockOf q l) = optionIndex m (pickIdx q (List.ofFn lower) l) := by
  rw [pick, pickIdx, selectF_eq, bitsVal_eq, countsL_eq]

theorem ofFn_val {β : Type*} (m : ℕ) (g : ℕ → β) :
    List.ofFn (fun i : Fin m ↦ g i) = (List.range m).map g := by
  apply List.ext_getElem <;> simp

theorem oe_symm_optionIndex {n : ℕ} (hn : 0 < n) (j : ℕ) :
    (((oe hn).symm (optionIndex (n - 1) j) : Fin n) : ℕ) = if j < n - 1 then j + 1 else 0 := by
  unfold optionIndex oe
  split_ifs with h
  · simp [finSuccEquiv_symm_some]
  · simp [finSuccEquiv_symm_none]

/-- `pick` followed by `(oe hn).symm`, on lists. -/
def drawL (n : ℕ) (j : ℕ) : ℕ := if j < n - 1 then j + 1 else 0

/-- The weight `β^{-|z - d|}`, with the distance in unary. -/
theorem degWt_eq (β : ℚ) (d z : ℕ) :
    degWt β d z = β⁻¹ ^ (if z ≤ d then d - z else z - d) := by
  unfold degWt
  congr 1
  split_ifs with h <;> omega

def degNormL (n : ℕ) (β : ℚ) (d : ℕ) : ℚ :=
  ((List.range n).map fun z ↦ β⁻¹ ^ (if z ≤ d then d - z else z - d)).sum

def degLowerL (n : ℕ) (β : ℚ) (d : ℕ) : List ℚ :=
  (List.range (n - 1)).map fun i ↦
    β⁻¹ ^ (if i + 1 ≤ d then d - (i + 1) else i + 1 - d) / degNormL n β d

theorem degNorm_eq (n : ℕ) (β : ℚ) (d : ℕ) : degNorm n β d = degNormL n β d := by
  rw [degNorm, degNormL, ← ofFn_val, List.sum_ofFn]
  simp only [degWt_eq]

theorem degLower_eq {n : ℕ} (hn : 0 < n) (β : ℚ) (d : ℕ) :
    List.ofFn (degLower hn β d) = degLowerL n β d := by
  rw [degLowerL, ← ofFn_val]
  congr 1
  funext i
  have e : (((oe hn).symm (some i) : Fin n) : ℕ) = i + 1 := by
    simp [oe, finSuccEquiv_symm_some]
  simp only [degLower, degProb, degNorm_eq, degWt_eq, e]

/-- One released degree, on lists. -/
def degDrawL (n q : ℕ) (β : ℚ) (d : ℕ) (l : List Bool) : ℕ := drawL n (pickIdx q (degLowerL n β d) l)

theorem degDraw_eq {n : ℕ} (hn : 0 < n) (q : ℕ) (β : ℚ) (d : ℕ) (l : List Bool) :
    ((degDraw hn q β d (blockOf q l) : Fin n) : ℕ) = degDrawL n q β d l := by
  rw [degDraw, pick_eq, degLower_eq, oe_symm_optionIndex]
  rfl

/-- A sign draw, on lists. -/
def signDrawL (q : ℕ) (p : ℚ) (l : List Bool) : Bool := decide (pickIdx q [p] l < 1)

theorem signDraw_eq (q : ℕ) (p : ℚ) (l : List Bool) :
    signDraw q p (blockOf q l) = signDrawL q p l := by
  rw [signDraw, pick_eq, signDrawL]
  have e : List.ofFn (fun _ : Fin 1 ↦ p) = [p] := rfl
  rw [e]
  unfold optionIndex
  split_ifs with h <;> simp [h]

/-- A categorical draw, on lists: `pr` lists the probabilities of `0, …, N - 1`. -/
def catDrawL (N q : ℕ) (pr : List ℚ) (l : List Bool) : ℕ := drawL N (pickIdx q (pr.drop 1) l)

theorem catDraw_eq {N : ℕ} (hN : 0 < N) (q : ℕ) (pr : Fin N → ℚ) (l : List Bool) :
    ((catDraw hN q pr (blockOf q l) : Fin N) : ℕ) = catDrawL N q (List.ofFn pr) l := by
  have e : List.ofFn (fun i : Fin (N - 1) ↦ pr ((oe hN).symm (some i))) = (List.ofFn pr).drop 1 := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [oe, finSuccEquiv_symm_some]
  rw [catDraw, pick_eq, oe_symm_optionIndex, catDrawL, drawL, e]

/-! ### Certificates of the draws -/

theorem pickIdx_polyTime :
    ComputableInPolyTime (fun p : (ℕ × List ℚ) × List Bool ↦ pickIdx p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encRat)) encBits) encUnary := by
  unfold pickIdx
  polytime

@[fun_prop]
theorem pickIdx_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {g : α → List ℚ}
    {h : α → List Bool}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input (encList encRat))
    (hh : ComputableInPolyTime h input encBits) :
    ComputableInPolyTime (fun a ↦ pickIdx (f a) (g a) (h a)) input encUnary :=
  pickIdx_polyTime.comp ((hf.prod hg).prod hh)

theorem drawL_polyTime : ComputableInPolyTime (fun p : ℕ × ℕ ↦ drawL p.1 p.2)
    (encPair encUnary encUnary) encUnary := by
  unfold drawL
  polytime

@[fun_prop]
theorem drawL_polyTime' {α : Type} {input : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ drawL (f a) (g a)) input encUnary :=
  drawL_polyTime.comp (hf.prod hg)

attribute [fun_prop] ratSum_polyTime'

theorem degNormL_polyTime : ComputableInPolyTime (fun p : ℕ × ℚ × ℕ ↦ degNormL p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair encRat encUnary)) encRat := by
  unfold degNormL
  polytime

@[fun_prop]
theorem degNormL_polyTime' {α : Type} {input : α ↪ List Bool} {f h : α → ℕ} {g : α → ℚ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encRat)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ degNormL (f a) (g a) (h a)) input encRat :=
  degNormL_polyTime.comp (hf.prod (hg.prod hh))

theorem degDrawL_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℚ × ℕ) × List Bool ↦
        degDrawL p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2)
      (encPair (encPair encUnary encUnary) (encPair (encPair encRat encUnary) encBits)) encUnary := by
  unfold degDrawL degLowerL
  polytime

theorem signDrawL_polyTime : ComputableInPolyTime (fun p : (ℕ × ℚ) × List Bool ↦ signDrawL p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encRat) encBits) encBool := by
  have hr : ComputableInPolyTime (fun p : (ℕ × ℚ) × List Bool ↦ List.replicate 1 p.1.2)
      (encPair (encPair encUnary encRat) encBits) (encList encRat) := by polytime
  have hp := pickIdx_polyTime' (ComputableInPolyTime.fst _ _).fst' hr (ComputableInPolyTime.snd _ _)
  exact ComputableInPolyTime.unary_lt' hp (ComputableInPolyTime.const 1)

theorem catDrawL_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℚ × List Bool ↦ catDrawL p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encUnary) (encPair (encList encRat) encBits)) encUnary := by
  unfold catDrawL
  polytime

/-! ### Equality of binary naturals -/

/-- `decide (a = b)`. -/
def natEqB (a b : ℕ) : Bool := decide (a = b)

theorem natEqB_polyTime : ComputableInPolyTime (fun p : ℕ × ℕ ↦ natEqB p.1 p.2) (encPair encNat encNat) encBool := by
  have h1 := ComputableInPolyTime.binary_lt' (ComputableInPolyTime.fst encNat encNat)
    (ComputableInPolyTime.snd encNat encNat)
  have h2 := ComputableInPolyTime.binary_lt' (ComputableInPolyTime.snd encNat encNat)
    (ComputableInPolyTime.fst encNat encNat)
  have e : (fun p : ℕ × ℕ ↦ natEqB p.1 p.2) = fun p ↦ !(decide (p.1 < p.2)) && !(decide (p.2 < p.1)) := by
    funext p; unfold natEqB
    by_cases h : p.1 < p.2 <;> by_cases h' : p.2 < p.1 <;> simp [h, h'] <;> omega
  rw [e]
  polytime

@[fun_prop]
theorem natEqB_polyTime' {α : Type} {input : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f input encNat) (hg : ComputableInPolyTime g input encNat) :
    ComputableInPolyTime (fun a ↦ natEqB (f a) (g a)) input encBool := natEqB_polyTime.comp (hf.prod hg)

end MaxCut.TM
