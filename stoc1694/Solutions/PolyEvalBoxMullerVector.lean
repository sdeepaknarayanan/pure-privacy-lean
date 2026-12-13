import Solutions.PolyEvalBoxMullerExecutable
import Solutions.PolyListOps

set_option autoImplicit false

/-! Polynomial bit cost of the entire rational Box–Muller vector. -/

namespace PurePrivacy1694.PolyEval

open PolyComputable PolyRational

/-- Rational coordinates from the tape, whose pair count is the ceiling of half
the output dimension. A word supplies that dimension by its length. -/
def bmVectorRat (q : ℕ) (t : List (ℕ × ℕ)) (dimension : List Bool) : List ℚ :=
  dimension.mapIdx fun i _ => bmCoordinateRat q (decide (i % 2 ≠ 0)) (t[i / 2]?.getD (0, 0))

private abbrev tapeCodec := Codec.list (Codec.nat.prod Codec.nat)
private abbrev ctxCodec := Codec.bits.prod tapeCodec
private abbrev itemCodec := ctxCodec.prod (Codec.nat.prod Codec.bool)

private theorem poly_bmVectorEntry : PolyComputable itemCodec citedCodec
    (fun p => bmCoordinateRat p.1.1.length (decide (p.2.1 % 2 ≠ 0))
      (p.1.2[p.2.1 / 2]?.getD (0, 0))) := by
  obtain ⟨half, hHalf, eHalf⟩ := nat_div2
  obtain ⟨odd, hOdd, eOdd⟩ := nat_mod2
  obtain ⟨get, hGet, eGet⟩ := list_getD (c := Codec.nat.prod Codec.nat) (0, 0)
  obtain ⟨coordinate, hCoordinate, eCoordinate⟩ := poly_bmCoordinateRat
  let index (u : List Bool) := bitFst (bitSnd u)
  let tape (u : List Bool) := bitSnd (bitFst u)
  let precision (u : List Bool) := bitFst (bitFst u)
  let entry (u : List Bool) := get (bitPair (tape u) (half (index u)))
  have hIndex : PolyBit index := PolyBit.comp PolyBit.fst PolyBit.snd
  have hTape : PolyBit tape := PolyBit.comp PolyBit.snd PolyBit.fst
  have hPrecision : PolyBit precision := PolyBit.comp PolyBit.fst PolyBit.fst
  have hEntry : PolyBit entry :=
    PolyBit.comp hGet (PolyBit.pair hTape (PolyBit.comp hHalf hIndex))
  refine ⟨fun u => coordinate (bitPair (precision u) (bitPair (odd (index u)) (entry u))),
    PolyBit.comp hCoordinate (PolyBit.pair hPrecision
      (PolyBit.pair (PolyBit.comp hOdd hIndex) hEntry)), ?_⟩
  intro p
  have found := eGet (p.1.2, p.2.1 / 2)
  have parity (n : ℕ) : decide (n % 2 = 1) = decide (n % 2 ≠ 0) :=
    decide_eq_decide.mpr (by omega)
  simp only [Codec.prod_encode] at found
  simp only [index, tape, precision, entry, Codec.prod_encode, bitFst_bitPair, bitSnd_bitPair]
  rw [eHalf, eOdd, found]
  simp only [parity]
  exact eCoordinate (p.1.1, decide (p.2.1 % 2 ≠ 0), p.1.2[p.2.1 / 2]?.getD (0, 0))

/-- Produce every coordinate in polynomial bit time from the encoded tape,
the dimension word and the precision word. -/
theorem poly_bmVectorRat :
    PolyComputable (ctxCodec.prod (Codec.list Codec.bool)) (Codec.list citedCodec)
      (fun p => bmVectorRat p.1.1.length p.1.2 p.2) :=
  list_mapWithIndex poly_bmVectorEntry

/-- Encoding exact finite pair indices supplies the intended real-valued
finite Box–Muller evaluator at every output coordinate. -/
theorem bmVectorRat_cast (q d : ℕ)
    (t : Fin (KSFinite.numPairs d) → Fin (KSFinite.gridSize q) × Fin (KSFinite.gridSize q)) :
    (bmVectorRat q (List.ofFn fun j => ((t j).1.val, (t j).2.val)) (List.replicate d false)).map
        (fun a : ℚ => (a : ℝ)) =
      List.ofFn (fun i => finiteBMApprox q d t i) := by
  apply List.ext_getElem (by simp [bmVectorRat])
  intro j hj _
  have hj' : j < d := by simpa [bmVectorRat] using hj
  have hpair : j / 2 < KSFinite.numPairs d := (KSFinite.pairIdx d ⟨j, hj'⟩).isLt
  simp only [bmVectorRat, List.getElem_map, List.getElem_mapIdx, List.getElem_ofFn]
  have ht : j / 2 <
      (List.ofFn fun k : Fin (KSFinite.numPairs d) => ((t k).1.val, (t k).2.val)).length := by
    simpa using hpair
  rw [List.getElem?_eq_getElem ht, Option.getD_some, List.getElem_ofFn]
  exact (finiteBMApprox_coordinate q d t ⟨j, hj'⟩).symm

end PurePrivacy1694.PolyEval
