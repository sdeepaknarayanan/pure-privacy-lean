import Solutions.SBMPartialTicketCost
import Solutions.KSRunWalk
import Solutions.PolyEvalArithmetic

set_option autoImplicit false

namespace PurePrivacy1694.SBMPartial

open Polynomial PolyComputable KST81

private abbrev Counts := Codec.list Codec.nat
private abbrev SubtractCodec := Counts.prod Codec.nat

def subtractTable (l : List ℕ) (d : ℕ) : ℕ := l.foldl (· - ·) d

theorem subtractTable_eq (l : List ℕ) (d : ℕ) : subtractTable l d = d - l.sum := by
  induction l generalizing d with
  | nil => simp [subtractTable]
  | cons c l ih =>
      simpa only [subtractTable, List.foldl_cons, List.sum_cons, Nat.sub_sub] using ih (d - c)

private def subtractStep (p : List ℕ × ℕ) : List ℕ × ℕ :=
  (p.1.tail, p.2 - p.1.headD 0)

private theorem pc_subtractStep : PolyComputable SubtractCodec SubtractCodec subtractStep :=
  (list_tail.comp fst).pair (nat_sub.comp (snd.pair ((list_headD 0).comp fst)))

private theorem subtractStep_length (p : List ℕ × ℕ) :
    (SubtractCodec.encode (subtractStep p)).length ≤ (SubtractCodec.encode p).length := by
  rcases p with ⟨l, d⟩
  cases l with
  | nil => simp [subtractStep]
  | cons c l =>
      have hs := Nat.size_le_size (Nat.sub_le d c)
      simp only [subtractStep, List.tail_cons, List.headD_cons, SubtractCodec, Counts,
        Codec.prod_encode_length, Codec.list_encode_cons, Codec.nat_encode_length,
        List.length_cons, bitPair_length]
      omega

private theorem subtractStep_iterate (l : List ℕ) (d : ℕ) :
    subtractStep^[l.length] (l, d) = ([], subtractTable l d) := by
  induction l generalizing d with
  | nil => simp [subtractTable]
  | cons c l ih =>
      rw [List.length_cons, Function.iterate_succ_apply]
      exact ih (d - c)

theorem poly_subtractTable :
    PolyComputable SubtractCodec Codec.nat (fun p : List ℕ × ℕ => subtractTable p.1 p.2) := by
  have run : PolyComputable SubtractCodec SubtractCodec
      (fun p => ([], subtractTable p.1 p.2)) := by
    refine pc_subtractStep.iterate_fixed_of_le X subtractStep_length ?_
    intro p
    refine ⟨p.1.length, ?_, subtractStep_iterate p.1 p.2, ?_⟩
    · have := Codec.list_encode_length Codec.nat p.1
      simp only [SubtractCodec, Counts, eval_X, Codec.prod_encode_length]
      omega
    · simp [subtractStep]
  exact snd.comp run

private abbrev ScaledCountCodec := Codec.nat.prod (Codec.nat.prod ratCodec)

private theorem poly_oneCount :
    PolyComputable ScaledCountCodec Codec.nat
      (fun p : ℕ × ℕ × ℚ => ⌊(p.1 : ℚ) * max 0 p.2.2⌋₊) := by
  have hd : PolyComputable ScaledCountCodec ratCodec (fun p => (p.1 : ℚ)) :=
    pc_runNatRat.comp fst
  have hr : PolyComputable ScaledCountCodec ratCodec (fun p => p.2.2) := snd.comp snd
  have hmax : PolyComputable ScaledCountCodec ratCodec (fun p => max 0 p.2.2) := by
    refine (cond (ratArithContract.le.comp ((const 0).pair hr)) hr (const 0)).congr ?_
    intro p
    by_cases h : 0 ≤ p.2.2
    · simp [h, max_eq_right h]
    · simp [h, max_eq_left (le_of_not_ge h)]
  exact pc_runNatFloor.comp (ratArithContract.mul.comp (hd.pair hmax))

private abbrev LowerTableCodec := Codec.nat.prod (Codec.list ratCodec)

private def integerTable (d : ℕ) (l : List ℚ) : List ℕ :=
  l.map (fun r => ⌊(d : ℚ) * max 0 r⌋₊)

private theorem poly_integerTable :
    PolyComputable LowerTableCodec Counts (fun p : ℕ × List ℚ => integerTable p.1 p.2) := by
  refine (list_mapWithIndex poly_oneCount).congr ?_
  intro p
  apply List.ext_getElem (by simp [integerTable])
  intro i hi hj
  simp [integerTable]

private theorem poly_finishTable :
    PolyComputable LowerTableCodec Counts
      (fun p : ℕ × List ℚ => integerTable p.1 p.2 ++ [subtractTable (integerTable p.1 p.2) p.1]) := by
  have hD : PolyComputable LowerTableCodec Codec.nat (fun p => p.1) := fst
  have hrest := poly_subtractTable.comp (poly_integerTable.pair hD)
  have hlast : PolyComputable LowerTableCodec Counts
      (fun p => [subtractTable (integerTable p.1 p.2) p.1]) :=
    list_cons.comp (hrest.pair (const []))
  exact list_append.comp (poly_integerTable.pair hlast)

/-- Form the exact rounded integer table from a unary precision word and a
list of certified lower endpoints. -/
def tableCounts (q : ℕ) (l : List ℚ) : List ℕ :=
  let c := integerTable (2 ^ q) l
  c ++ [subtractTable c (2 ^ q)]

theorem tableCounts_eq {m : ℕ} (q : ℕ) (l : Fin m → ℚ) :
    tableCounts q (List.ofFn l) = SBM.transitionCounts q l := by
  simp [tableCounts, integerTable, subtractTable_eq, SBM.transitionCounts, SBM.dyadicCount,
    List.map_ofFn, Nat.cast_pow, Function.comp_def]

theorem poly_tableCounts :
    PolyComputable (Codec.bits.prod (Codec.list ratCodec)) Counts
      (fun p : List Bool × List ℚ => tableCounts p.1.length p.2) := by
  exact (poly_finishTable.comp ((PolyEval.poly_pow2Unary.comp fst).pair snd)).congr
    (fun _ => rfl)


/-- Read an actual Boolean tape and select its atom index from the rounded
table. The precision is supplied in unary. -/
def sampleTable (q : ℕ) (lower : List ℚ) (tape : List Bool) : ℕ :=
  SBM.selectTicket (tableCounts q lower) (ofBits tape)

theorem sampleTable_eq {m q : ℕ} (lower : Fin m → ℚ) (tape : Fin q → Bool) :
    sampleTable q (List.ofFn lower) (List.ofFn tape) =
      SBM.selectTicket (SBM.transitionCounts q lower)
        (SBM1694FiniteWalk.blockEquivFin q tape).val := by
  rw [sampleTable, tableCounts_eq, blockEquivFin_val]

theorem poly_sampleTable :
    PolyComputable ((Codec.bits.prod (Codec.list ratCodec)).prod Codec.bits) Codec.nat
      (fun p : (List Bool × List ℚ) × List Bool => sampleTable p.1.1.length p.1.2 p.2) := by
  exact (poly_selectTicket.comp ((poly_tableCounts.comp fst).pair (nat_ofBits.comp snd))).congr
    (fun _ => rfl)

end PurePrivacy1694.SBMPartial
