import Solutions.SBMPartialGridCoordinates
import Solutions.SBMPartialTableCost

set_option autoImplicit false

namespace PurePrivacy1694.SBMPartial.Grid

open Polynomial PolyComputable KST81 SBM1694FiniteWalk

set_option maxHeartbeats 1600000

private theorem length_set_le (l : List ℕ) (i a : ℕ)
    (ha : a.size ≤ (l[i]?.getD 0).size + 1) :
    (vertexCodec.encode (l.set i a)).length ≤ (vertexCodec.encode l).length + 2 := by
  induction l generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.getD_some] at ha
      simp only [List.set_cons_zero, vertexCodec, Codec.list_encode_cons,
        Codec.nat_encode_length, List.length_cons, bitPair_length]
      omega
    | succ i =>
      simp only [List.getElem?_cons_succ] at ha
      have h := ih i ha
      simp only [List.set_cons_succ, vertexCodec, Codec.list_encode_cons,
        Codec.nat_encode_length, List.length_cons, bitPair_length] at h ⊢
      omega

private theorem moveVertex_size (M : ℕ) (v : List ℕ) (i : ℕ) :
    (vertexCodec.encode (moveVertex M v i)).length ≤ (vertexCodec.encode v).length + 2 := by
  unfold moveVertex
  apply length_set_le
  let n := v[i / 2]?.getD 0
  change (stepCoordinate M n (decide (i % 2 = 1))).size ≤ n.size + 1
  unfold stepCoordinate
  split_ifs
  · exact size_add_le n 1
  · omega
  · exact (Nat.size_le_size (Nat.sub_le n 1)).trans (Nat.le_succ _)

variable {σ : Type} {cs : Codec σ}

abbrev TapeState (σ : Type) := ℕ × List Bool × σ × List ℕ × List (List Bool)

def tapeStateCodec (cs : Codec σ) : Codec (TapeState σ) :=
  Codec.nat.prod (Codec.bits.prod (cs.prod (vertexCodec.prod (Codec.list Codec.bits))))

/-- Each step consumes a whole block and uses the same certified lower table
as the law-level finite walk. Exhausting the supplied blocks is a fixed point. -/
def tapeStep (lower : σ × List ℕ → List ℚ) (s : TapeState σ) : TapeState σ :=
  if s.2.2.2.2.isEmpty then s else
    (s.1, s.2.1, s.2.2.1,
      moveVertex s.1 s.2.2.2.1
        (sampleTable s.2.1.length (lower (s.2.2.1, s.2.2.2.1)) (s.2.2.2.2.headD [])),
      s.2.2.2.2.tail)

private theorem poly_tapeStep {lower : σ × List ℕ → List ℚ}
    (hl : PolyComputable (cs.prod vertexCodec) (Codec.list ratCodec) lower) :
    PolyComputable (tapeStateCodec cs) (tapeStateCodec cs) (tapeStep lower) := by
  let C := tapeStateCodec cs
  have m : PolyComputable C Codec.nat (fun s => s.1) := fst
  have q : PolyComputable C Codec.bits (fun s => s.2.1) := fst.comp snd
  have e : PolyComputable C cs (fun s => s.2.2.1) := fst.comp (snd.comp snd)
  have v : PolyComputable C vertexCodec (fun s => s.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have bs : PolyComputable C (Codec.list Codec.bits) (fun s => s.2.2.2.2) :=
    snd.comp (snd.comp (snd.comp snd))
  have tab := hl.comp (e.pair v)
  have ticket := poly_sampleTable.comp ((q.pair tab).pair ((list_headD []).comp bs))
  have nxt := poly_moveVertex.comp (m.pair (v.pair ticket))
  have advance := m.pair (q.pair (e.pair (nxt.pair (list_tail.comp bs))))
  exact (cond (list_isEmpty.comp bs) id advance).congr fun s => by cases h : s.2.2.2.2.isEmpty <;>
    simp [tapeStep, h]

private theorem tapeStep_size (lower : σ × List ℕ → List ℚ) (s : TapeState σ) :
    ((tapeStateCodec cs).encode (tapeStep lower s)).length ≤
      ((tapeStateCodec cs).encode s).length + 4 := by
  rcases s with ⟨m, q, e, v, bs⟩
  by_cases h : bs.isEmpty
  · simp [tapeStep, h]
  · have hv := moveVertex_size m v (sampleTable q.length (lower (e, v)) (bs.headD []))
    have ht : ((Codec.list Codec.bits).encode bs.tail).length ≤
        ((Codec.list Codec.bits).encode bs).length := by
      cases bs <;> simp [Codec.list_encode_cons, bitPair_length] <;> omega
    simp only [tapeStep, h, Bool.false_eq_true, if_false, tapeStateCodec, Codec.prod_encode_length, Prod.fst, Prod.snd]
    omega

private theorem tapeIter_size (lower : σ × List ℕ → List ℚ) (s : TapeState σ) (j : ℕ) :
    ((tapeStateCodec cs).encode ((tapeStep lower)^[j] s)).length ≤
      ((tapeStateCodec cs).encode s).length + 4 * j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (tapeStep_size lower _).trans (by omega)

/-- An encoded grid run consumes at most the supplied number of blocks.
The length of the encoded list bounds the binary iteration counter. -/
theorem poly_tapeRun {lower : σ × List ℕ → List ℚ}
    (hl : PolyComputable (cs.prod vertexCodec) (Codec.list ratCodec) lower) :
    ∃ run : ℕ × TapeState σ → TapeState σ,
      PolyComputable (Codec.nat.prod (tapeStateCodec cs)) (tapeStateCodec cs) run ∧
      ∀ j s, j ≤ s.2.2.2.2.length → run (j,s) = (tapeStep lower)^[j] s := by
  obtain ⟨runTape, hp, hvalid⟩ := pc_natIter (poly_tapeStep hl) (4 * X) (by
    intro s j
    simp only [eval_mul, eval_ofNat, eval_X]
    have h := tapeIter_size (cs := cs) lower s j
    omega)
  refine ⟨runTape, hp, fun j s hj => hvalid j s ?_⟩
  have h := Codec.list_encode_length Codec.bits s.2.2.2.2
  simp only [tapeStateCodec, Codec.prod_encode_length]
  omega

theorem tapeStep_simulates {k M q : ℕ} (lower : σ × List ℕ → List ℚ) (e : σ)
    (p : Vertex k M → Fin (2 * k) → ℚ)
    (h : ∀ v, lower (e, encodeVertex v) = List.ofFn (p v))
    (v : Vertex k M) (bit : BitBlock q) (remaining : List (List Bool)) :
    tapeStep lower (M, KST81.unary q, e, encodeVertex v, List.ofFn bit :: remaining) =
      (M, KST81.unary q, e,
        encodeVertex (SBM.roundedNeighborStep p directionNext v bit), remaining) := by
  simp only [tapeStep, List.isEmpty_cons, Bool.false_eq_true, if_false, List.headD_cons, List.tail_cons,
    KST81.unary, List.length_replicate, h, sampleTable_eq]
  let i := SBM.selectTicket (SBM.transitionCounts q (p v)) (blockEquivFin q bit).val
  change (M, unary q, e, moveVertex M (encodeVertex v) i, remaining) =
    (M, unary q, e, encodeVertex (SBM.neighborDecode directionNext v (SBM.optionIndex (2 * k) i)), remaining)
  have hm : moveVertex M (encodeVertex v) i =
      encodeVertex (SBM.neighborDecode directionNext v (SBM.optionIndex (2 * k) i)) := by
    unfold SBM.optionIndex
    split_ifs with hi
    · exact moveVertex_eq v ⟨i, hi⟩
    · unfold moveVertex
      apply List.set_eq_of_length_le
      simp only [encodeVertex_length]
      omega
  rw [hm]

/-- The encoded loop and the paper's finite Markov walk agree on every tape. -/
theorem tapeRun_simulates {k M q : ℕ} (lower : σ × List ℕ → List ℚ) (e : σ)
    (p : Vertex k M → Fin (2 * k) → ℚ)
    (h : ∀ v, lower (e, encodeVertex v) = List.ofFn (p v))
    (v : Vertex k M) (blocks : List (BitBlock q)) :
    (tapeStep lower)^[blocks.length]
        (M, unary q, e, encodeVertex v, blocks.map List.ofFn) =
      (M, unary q, e, encodeVertex (run (SBM.roundedNeighborStep p directionNext) v blocks), []) := by
  induction blocks generalizing v with
  | nil => rfl
  | cons bit remaining ih =>
    simp only [List.length_cons, Function.iterate_succ_apply, List.map_cons, run,
      tapeStep_simulates lower e p h, ih]

end PurePrivacy1694.SBMPartial.Grid
