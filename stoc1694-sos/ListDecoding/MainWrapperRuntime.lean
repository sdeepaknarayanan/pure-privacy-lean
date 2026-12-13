module

public import ListDecoding.InputCodecRuntime
public import ListDecoding.MainWrapper
public import MaxCut.TM.Prim
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-!
# Bit complexity of the main wrapper

The preprocessing lengths are bounded by the number of recorded rows, even for malformed
but canonically encoded parameters. No unary conversion of the selected block count is needed.
-/

@[expose] public section

open Turing.MultiTapeTM

set_option maxHeartbeats 800000

namespace ListDecoding

private abbrev encRecords : Output ↪ List Bool := encList (encList encRat)

private theorem encMainInput_eq : encInput =
    encPair encNat (encPair encBool (encPair encNat (encPair encNat
      (encPair encRat (encPair encRat (encPair encRat (encPair encRat encRecords))))))) := rfl

/-- Compute the exact retained inlier fraction by binary rational arithmetic and integer floor. -/
theorem preprocessedAlpha_polyTime :
    ComputableInPolyTime (fun p : ℚ × ℕ => preprocessedAlpha p.1 p.2)
      (encPair encRat encNat) encRat := by
  unfold preprocessedAlpha preprocessedCount
  simp only [← Int.floor_toNat]
  apply ComputableInPolyTime.rat_div'
  · apply ComputableInPolyTime.rat_natCast.comp
    apply ComputableInPolyTime.intBin_toNat.comp
    apply ComputableInPolyTime.rat_floor.comp
    polytime
  · exact ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.snd encRat encNat)

/-- Preprocessing is polynomial on the frozen binary input and a binary block count. -/
theorem prepareMainInput_polyTime :
    ComputableInPolyTime (fun p : Input × ℕ => prepareMainInput p.1 p.2)
      (encPair encInput encNat) encInput := by
  let X (p : Input × ℕ) := inputRecords p.1
  let n' (p : Input × ℕ) := p.2 * ((X p).length / p.2)
  have hX : ComputableInPolyTime X (encPair encInput encNat) encRecords := by
    unfold X inputRecords
    rw [encMainInput_eq]
    fun_prop
  have hcount := (ComputableInPolyTime.length_list (encList encRat)).comp hX
  have hT := ComputableInPolyTime.snd encInput encNat
  have hnum : ComputableInPolyTime n' (encPair encInput encNat) encNat :=
    ComputableInPolyTime.binary_mul.comp (hT.prod
      (ComputableInPolyTime.binary_div' (ComputableInPolyTime.unary_to_binary.comp hcount) hT))
  have hUnary : ComputableInPolyTime n' (encPair encInput encNat) encUnary :=
    ComputableInPolyTime.binary_to_unary_bounded hnum hcount
      (fun p => truncation_le (X p).length p.2)
  have hα0 : ComputableInPolyTime (fun p : Input × ℕ => p.1.2.2.2.2.1)
      (encPair encInput encNat) encRat := by rw [encMainInput_eq]; fun_prop
  have hα : ComputableInPolyTime
      (fun p : Input × ℕ => preprocessedAlpha p.1.2.2.2.2.1 (n' p))
      (encPair encInput encNat) encRat :=
    preprocessedAlpha_polyTime.comp (hα0.prod hnum)
  have hhalf : ComputableInPolyTime (fun xs : List ℚ => xs.map (· / 2))
      (encList encRat) (encList encRat) :=
    ComputableInPolyTime.map (ComputableInPolyTime.rat_div'
      ComputableInPolyTime.id' (ComputableInPolyTime.const 2))
  have hrecords := (ComputableInPolyTime.map hhalf).comp (hX.listTakeWithInput hUnary)
  change ComputableInPolyTime
    (fun p : Input × ℕ =>
      (p.1.1, p.1.2.1, p.1.2.2.1, p.2, preprocessedAlpha p.1.2.2.2.2.1 (n' p),
        p.1.2.2.2.2.2.1, p.1.2.2.2.2.2.2.1, p.1.2.2.2.2.2.2.2.1,
        ((X p).take (n' p)).map (List.map (· / 2))))
    (encPair encInput encNat) encInput
  rw [encMainInput_eq] at *
  apply ComputableInPolyTime.prod
  · fun_prop
  apply ComputableInPolyTime.prod
  · fun_prop
  apply ComputableInPolyTime.prod
  · fun_prop
  apply ComputableInPolyTime.prod hT
  apply ComputableInPolyTime.prod hα
  apply ComputableInPolyTime.prod
  · fun_prop
  apply ComputableInPolyTime.prod
  · fun_prop
  apply ComputableInPolyTime.prod
  · fun_prop
  exact hrecords

/-- Restoring the original coordinate scale is polynomial in the encoded result. -/
theorem doubleOutput_polyTime : ComputableInPolyTime doubleOutput encOutput encOutput := by
  change ComputableInPolyTime (fun l : Output => l.map (List.map fun x : ℚ => 2 * x))
    encRecords encRecords
  exact ComputableInPolyTime.map
    (ComputableInPolyTime.map (ComputableInPolyTime.rat_mul'
      (ComputableInPolyTime.const 2) ComputableInPolyTime.id'))

end ListDecoding
