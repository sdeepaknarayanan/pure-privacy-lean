module

public import Cslib.Probability.PMF
public import Mathlib

@[expose] public section

set_option autoImplicit false

/-!
Executable categorical selection from a bounded fair-bit block.
This is the cumulative-table step used in submitted Lemmas A.16 and A.19,
"Pure privacy for structured problems in polynomial time", paper #1694,
printed pp.213 and 218.

`selectTicket` scans integer masses. It never enumerates the ticket space.
`expandedTickets` is used ONLY in the proof of its output law.
The scan bound counts comparisons/subtractions, not their bit implementation;
it is not a claim that the complete SBM algorithm has been verified in bit time.
-/

open scoped ENNReal

namespace PurePrivacy1694.SBM

/-- Select an atom by subtracting integer masses from a ticket.
Out-of-range tickets have a total, specified default behavior. -/
def selectTicket : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, r => if r < c then 0 else 1 + selectTicket cs (r - c)

/-- The actual number of table entries inspected by `selectTicket`. -/
def selectInspections : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, r => if r < c then 1 else 1 + selectInspections cs (r - c)

theorem selectInspections_le (cs : List ℕ) (r : ℕ) :
    selectInspections cs r ≤ cs.length := by
  induction cs generalizing r with
  | nil => simp [selectInspections]
  | cons c cs ih =>
    simp only [selectInspections, List.length_cons]
    split
    · omega
    · have := ih (r - c)
      omega

theorem selectTicket_lt_length (cs : List ℕ) (r : ℕ) (hr : r < cs.sum) :
    selectTicket cs r < cs.length := by
  induction cs generalizing r with
  | nil => simp at hr
  | cons c cs ih =>
    simp only [selectTicket, List.length_cons]
    split
    · omega
    · have hrem : r - c < cs.sum := by simp only [List.sum_cons] at hr; omega
      have := ih (r - c) hrem
      omega

/-- Proof-only enumeration of the outputs of all tickets. -/
def expandedTickets : List ℕ → List ℕ
  | [] => []
  | c :: cs => List.replicate c 0 ++ (expandedTickets cs).map Nat.succ

theorem map_selectTicket_range (cs : List ℕ) :
    (List.range cs.sum).map (selectTicket cs) = expandedTickets cs := by
  induction cs with
  | nil => simp [expandedTickets]
  | cons c cs ih =>
    rw [List.sum_cons, List.range_add, List.map_append, List.map_map]
    have hfirst : (List.range c).map (selectTicket (c :: cs)) = List.replicate c 0 := by
      apply List.eq_replicate_iff.mpr
      constructor
      · simp
      · intro x hx
        rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
        simp [selectTicket, List.mem_range.mp hr]
    have hrest : (List.range cs.sum).map (selectTicket (c :: cs) ∘ (c + ·)) =
        ((List.range cs.sum).map (selectTicket cs)).map Nat.succ := by
      rw [List.map_map]
      apply List.map_congr_left
      intro r _
      simp [selectTicket, Nat.not_lt.mpr (Nat.le_add_right c r), Nat.add_comm]
    rw [hfirst, hrest, ih]
    rfl

theorem count_expandedTickets (cs : List ℕ) (i : ℕ) :
    (expandedTickets cs).count i = cs[i]?.getD 0 := by
  induction cs generalizing i with
  | nil => simp [expandedTickets]
  | cons c cs ih =>
    cases i with
    | zero =>
      have hz : ((expandedTickets cs).map Nat.succ).count 0 = 0 := by
        apply List.count_eq_zero.mpr
        simp
      simp [expandedTickets, hz]
    | succ i =>
      simp only [expandedTickets, List.count_append, List.count_replicate]
      rw [List.count_map_of_injective _ Nat.succ Nat.succ_injective i]
      simpa using ih i

theorem ticket_fiber_card (cs : List ℕ) (i : ℕ) :
    ((Finset.range cs.sum).filter fun r => selectTicket cs r = i).card =
      cs[i]?.getD 0 := by
  have hc := count_expandedTickets cs i
  rw [← map_selectTicket_range cs] at hc
  have hn := (List.nodup_range (n := cs.sum)).card_eq_countP
    (P := fun r => selectTicket cs r = i)
  simpa only [List.toFinset_range, List.count_eq_countP, List.countP_map,
    Function.comp_def, beq_iff_eq] using hn
      |>.trans (by simpa only [List.count_eq_countP, List.countP_map,
        Function.comp_def, Bool.beq_eq_decide_eq] using hc)

/-- The probability law induced by a uniform ticket and the executable scan. -/
noncomputable def ticketLaw (cs : List ℕ) (hpos : 0 < cs.sum) : PMF ℕ :=
  letI : NeZero cs.sum := ⟨Nat.ne_of_gt hpos⟩
  (Cslib.Probability.PMF.uniformOfFintype (Fin cs.sum)).map (fun r => selectTicket cs r.val)

theorem ticketLaw_apply (cs : List ℕ) (hpos : 0 < cs.sum) (i : ℕ) :
    ticketLaw cs hpos i = (cs[i]?.getD 0 : ℝ≥0∞) / (cs.sum : ℝ≥0∞) := by
  classical
  let : NeZero cs.sum := ⟨Nat.ne_of_gt hpos⟩
  unfold ticketLaw
  rw [PMF.map_apply, tsum_fintype]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun r =>
    if i = selectTicket cs r then (cs.sum : ℝ≥0∞)⁻¹ else 0)]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hf : (Finset.range cs.sum).filter (fun r => i = selectTicket cs r) =
      (Finset.range cs.sum).filter (fun r => selectTicket cs r = i) := by
    ext r
    simp [eq_comm]
  rw [hf]
  rw [ticket_fiber_card]
  rfl

/-- Any finite equivalence transports a uniform law to the uniform law. -/
theorem map_uniform_equiv {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (e : α ≃ β) :
    (Cslib.Probability.PMF.uniformOfFintype α).map e = Cslib.Probability.PMF.uniformOfFintype β := by
  classical
  ext b : 1
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a ha
    have hne : b ≠ e a := by
      intro h
      apply ha
      exact (e.symm_apply_eq.mpr h).symm
    simp [hne]

/-- A block of `q` binary digits, interpreted in little-endian order. -/
def ticketOfBits (q : ℕ) : (Fin q → Fin 2) → Fin (2 ^ q) := finFunctionFinEquiv

theorem ticketOfBits_uniform (q : ℕ) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin q → Fin 2)).map (ticketOfBits q) =
      Cslib.Probability.PMF.uniformOfFintype (Fin (2 ^ q)) :=
  map_uniform_equiv finFunctionFinEquiv

/-- Executable selection from a fixed-size binary input block. -/
def dyadicSample (q : ℕ) (cs : List ℕ) (bits : Fin q → Fin 2) : ℕ :=
  selectTicket cs (ticketOfBits q bits).val

theorem dyadicSample_law (q : ℕ) (cs : List ℕ) (hsum : cs.sum = 2 ^ q) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin q → Fin 2)).map (dyadicSample q cs) =
      ticketLaw cs (by rw [hsum]; positivity) := by
  have hmap := congrArg (fun p : PMF (Fin (2 ^ q)) =>
    p.map (fun r => selectTicket cs r.val)) (ticketOfBits_uniform q)
  rw [PMF.map_comp] at hmap
  change (Cslib.Probability.PMF.uniformOfFintype (Fin q → Fin 2)).map (dyadicSample q cs) = _ at hmap
  rw [hmap]
  classical
  ext i : 1
  rw [ticketLaw_apply, PMF.map_apply, tsum_fintype]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun r =>
    if i = selectTicket cs r then ((2 ^ q : ℕ) : ℝ≥0∞)⁻¹ else 0)]
  rw [← hsum, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hf : (Finset.range cs.sum).filter (fun r => i = selectTicket cs r) =
      (Finset.range cs.sum).filter (fun r => selectTicket cs r = i) := by
    ext r
    simp [eq_comm]
  rw [hf, ticket_fiber_card]
  rfl

/-- Exact atom probabilities of the bounded-bit categorical sampler. -/
theorem dyadicSample_probability (q : ℕ) (cs : List ℕ) (hsum : cs.sum = 2 ^ q) (i : ℕ) :
    ((Cslib.Probability.PMF.uniformOfFintype (Fin q → Fin 2)).map (dyadicSample q cs)) i =
      (cs[i]?.getD 0 : ℝ≥0∞) / (2 ^ q : ℕ) := by
  rw [dyadicSample_law q cs hsum, ticketLaw_apply, hsum]

end PurePrivacy1694.SBM
