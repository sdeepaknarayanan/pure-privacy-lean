import Solutions.SBMTransitionAccuracy
import Solutions.KSRunTape
import Solutions.PolyListOps

set_option autoImplicit false

namespace PurePrivacy1694.SBMPartial

open Polynomial PolyComputable KST81

private abbrev TicketState := List ℕ × ℕ × ℕ
private abbrev CountCodec := Codec.list Codec.nat
private abbrev TicketStateCodec := CountCodec.prod (Codec.nat.prod unaryCodec)

private def ticketStep (s : TicketState) : TicketState :=
  if s.1.isEmpty then s
  else if s.2.1 < s.1.headD 0 then s
  else (s.1.tail, s.2.1 - s.1.headD 0, s.2.2 + 1)

private theorem pc_ticketStep : PolyComputable TicketStateCodec TicketStateCodec ticketStep := by
  have ls : PolyComputable TicketStateCodec CountCodec (fun s => s.1) := fst
  have r : PolyComputable TicketStateCodec Codec.nat (fun s => s.2.1) := fst.comp snd
  have a : PolyComputable TicketStateCodec unaryCodec (fun s => s.2.2) := snd.comp snd
  have c := (list_headD 0).comp ls
  have le := nat_le.comp (c.pair r)
  have advance := (list_tail.comp ls).pair ((nat_sub.comp (r.pair c)).pair (pc_unarySucc.comp a))
  have h := cond (list_isEmpty.comp ls) id (cond le advance id)
  refine h.congr ?_
  intro s
  by_cases hzero : s.1.isEmpty
  · simp [ticketStep, hzero]
  · by_cases hl : s.2.1 < s.1.headD 0
    · simp only [ticketStep, hzero, if_false, Prod.fst, Prod.snd, hl, if_true,
        not_le.mpr hl, decide_false] <;> rfl
    · simp only [ticketStep, hzero, if_false, Prod.fst, Prod.snd, hl, if_true,
        le_of_not_gt hl, decide_true] <;> rfl

private theorem ticketStep_length (s : TicketState) :
    (TicketStateCodec.encode (ticketStep s)).length ≤ (TicketStateCodec.encode s).length + 1 := by
  rcases s with ⟨l, r, i⟩
  cases l with
  | nil => simp [ticketStep]
  | cons c cs =>
      by_cases h : r < c
      · simp [ticketStep, h]
      · have hsize := Nat.size_le_size (Nat.sub_le r c)
        simp only [TicketStateCodec, CountCodec, ticketStep, List.isEmpty_cons, Bool.false_eq_true, if_false, List.headD_cons, h, List.tail_cons,
          Codec.prod_encode_length, Codec.nat_encode_length, Codec.list_encode_cons,
          List.length_cons, bitPair_length, unaryCodec_length]
        omega

private theorem ticketStep_iterate_length (s : TicketState) (j : ℕ) :
    (TicketStateCodec.encode (ticketStep^[j] s)).length ≤
      (TicketStateCodec.encode s).length + j := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (ticketStep_length _).trans (by omega)

private theorem ticketStep_iterate_fixed (s : TicketState) (h : ticketStep s = s) (j : ℕ) :
    ticketStep^[j] s = s := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, h, ih]

private theorem ticketStep_run (l : List ℕ) (r i : ℕ) :
    let s := ticketStep^[l.length] (l, r, i)
    ticketStep s = s ∧ s.2.2 = i + SBM.selectTicket l r := by
  induction l generalizing r i with
  | nil => simp [ticketStep, SBM.selectTicket]
  | cons c cs ih =>
      by_cases h : r < c
      · have hf : ticketStep (c :: cs, r, i) = (c :: cs, r, i) := by simp [ticketStep, h]
        rw [ticketStep_iterate_fixed _ hf]
        exact ⟨hf, by simp [SBM.selectTicket, h]⟩
      · have hmove : ticketStep (c :: cs, r, i) = (cs, r - c, i + 1) := by simp [ticketStep, h]
        simp only [List.length_cons, Function.iterate_succ_apply, hmove, SBM.selectTicket, h,
          if_false]
        obtain ⟨hf, hi⟩ := ih (r - c) (i + 1)
        exact ⟨hf, by omega⟩

/-- The same subtract-until-found ticket selector used by the two scalar
releases and by every grid-walk transition has polynomial bit cost. -/
theorem poly_selectTicket :
    PolyComputable (CountCodec.prod Codec.nat) Codec.nat
      (fun p : List ℕ × ℕ => SBM.selectTicket p.1 p.2) := by
  have run : PolyComputable TicketStateCodec TicketStateCodec
      (fun s => ticketStep^[s.1.length] s) :=
    pc_ticketStep.iterate_fixed X (X + X) (fun s => by
      have hs : s.1.length ≤ (TicketStateCodec.encode s).length := by
        have := Codec.list_encode_length Codec.nat s.1
        simp only [TicketStateCodec, CountCodec, Codec.prod_encode_length]
        omega
      refine ⟨s.1.length, by simpa using hs, rfl, (ticketStep_run s.1 s.2.1 s.2.2).1, ?_⟩
      intro j hj
      simp only [eval_add, eval_X]
      exact (ticketStep_iterate_length s j).trans (by omega))
  let prep : PolyComputable (CountCodec.prod Codec.nat) TicketStateCodec
      (fun p => (p.1, p.2, 0)) := fst.pair (snd.pair (const 0))
  have out : PolyComputable TicketStateCodec unaryCodec (fun s => s.2.2) := snd.comp snd
  refine (pc_unaryToNat.comp (out.comp (run.comp prep))).congr ?_
  intro p
  simpa using (ticketStep_run p.1 p.2 0).2

end PurePrivacy1694.SBMPartial
