module

public import ListDecoding.MainGateRuntime
public import ListDecoding.MainWrapperRuntime

/-!
# Polynomial composition of the main wrapper

The unary pad bounds the public dimension and moment order before the main branch is
run. The precise program also receives that pad. On admitted words the wrapper is
exactly the original rational main program with the corresponding precise backend.
-/

@[expose] public section

open Turing.MultiTapeTM

set_option maxHeartbeats 1000000

namespace ListDecoding

private abbrev encRecordList : Output ↪ List Bool := encList (encList encRat)

private theorem encInput_layout : encInput =
    encPair encNat (encPair encBool (encPair encNat (encPair encNat
      (encPair encRat (encPair encRat (encPair encRat (encPair encRat encRecordList))))))) := rfl

/-- Read the public header, capping the two unary fields at the supplied size. -/
def paddedMainFields (pad : ℕ) (x : Input) : MainPublicFields × (ℕ × ℕ) :=
  let (d, strong, t, _, α, ε, β, R, X) := x
  ((strong, min pad t, α, ε, β, R), X.length, min pad d)

theorem paddedMainFields_polyTime :
    ComputableInPolyTime (fun p : ℕ × Input => paddedMainFields p.1 p.2)
      (encPair encUnary encInput) encMainGateInput := by
  unfold paddedMainFields encMainGateInput encMainPublicFields
  rw [encInput_layout]
  dsimp only
  apply ComputableInPolyTime.prod
  · apply ComputableInPolyTime.prod
    · fun_prop
    apply ComputableInPolyTime.prod
    · exact ComputableInPolyTime.binary_min_unary' (by fun_prop) (by fun_prop)
    fun_prop
  · apply ComputableInPolyTime.prod
    · exact (ComputableInPolyTime.length_list (encList encRat)).comp (by fun_prop)
    · exact ComputableInPolyTime.binary_min_unary' (by fun_prop) (by fun_prop)

/-- Choose the public block count over the padded header fields. -/
def paddedChosenBlock (K : ℕ) (C : ℚ) (pad : ℕ) (x : Input) : Option ℕ :=
  let v := paddedMainFields pad x
  chooseMainBlock K C (mainPublicParams v.1) v.2.1 v.2.2

theorem paddedChosenBlock_eq (K : ℕ) (C : ℚ) {pad : ℕ} (x : Input)
    (hd : x.1 ≤ pad) (ht : x.2.2.1 ≤ pad) :
    paddedChosenBlock K C pad x = chosenBlock (chooseMainBlock K C) x := by
  rcases x with ⟨d, strong, t, _, α, ε, β, R, X⟩
  unfold paddedChosenBlock paddedMainFields chosenBlock inputParameters inputRecords mainPublicParams
  simp only [Nat.min_eq_right hd, Nat.min_eq_right ht]

theorem paddedChosenBlock_polyTime (K : ℕ) (C : ℚ) :
    ComputableInPolyTime (fun p : ℕ × Input => paddedChosenBlock K C p.1 p.2)
      (encPair encUnary encInput) (encOption encNat) := by
  have h := ComputableInPolyTime.ite (mainSampleGate_polyTime K)
    ((ComputableInPolyTime.optionSome encNat).comp (rationalMainBlockCount_polyTime C))
    (ComputableInPolyTime.const none)
  exact h.comp paddedMainFields_polyTime

/-- Check the binary public dimension and moment order against the unary pad. -/
def paddedMainAdmitted (pad : ℕ) (x : Input) : Bool :=
  decide (x.1 ≤ pad ∧ x.2.2.1 ≤ pad)

private theorem paddedMainAdmitted_polyTime :
    ComputableInPolyTime (fun p : ℕ × Input => paddedMainAdmitted p.1 p.2)
      (encPair encUnary encInput) encBool := by
  unfold paddedMainAdmitted
  rw [encInput_layout]
  apply ComputableInPolyTime.decide_and
  · exact ComputableInPolyTime.binary_le' (by fun_prop)
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))
  · exact ComputableInPolyTime.binary_le' (by fun_prop)
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop))

/-- Run the main wrapper after decoding its word. -/
def runPaddedMainTyped (A : ℕ → Program) (K : ℕ) (C : ℚ) (pad : ℕ)
    (x : Input) (coins : List Bool) : Output :=
  if paddedMainAdmitted pad x then
    (paddedChosenBlock K C pad x).elim [zeroPoint (min pad x.1)] fun T =>
      doubleOutput ((A pad).run (encInput (prepareMainInput x T)) coins)
  else []

/-- A padded execution checks its two header bounds and supplies the same pad to the backend. -/
def runPaddedMainWrapper (A : ℕ → Program) (K : ℕ) (C : ℚ)
    (pad : ℕ) (word coins : List Bool) : Output :=
  (decodeInput word).elim [] fun x => runPaddedMainTyped A K C pad x coins

/-- The supplied pad does not alter any execution with both header values in range. -/
theorem runPaddedMainWrapper_eq (A : ℕ → Program) (K : ℕ) (C : ℚ)
    (pad : ℕ) (word coins : List Bool)
    (h : ∀ x, decodeInput word = some x → x.1 ≤ pad ∧ x.2.2.1 ≤ pad) :
    runPaddedMainWrapper A K C pad word coins = (rationalMainProgram (A pad) K C).run word coins := by
  change runPaddedMainWrapper A K C pad word coins =
    runMainWrapper (A pad) (chooseMainBlock K C) word coins
  unfold runPaddedMainWrapper runMainWrapper
  cases hx : decodeInput word with
  | none => rfl
  | some x =>
    obtain ⟨hd, ht⟩ := h x hx
    simp only [Option.elim_some, runPaddedMainTyped, paddedMainAdmitted, hd, ht, and_self,
      decide_true, ite_true, Nat.min_eq_right hd, paddedChosenBlock_eq K C x hd ht]
    cases chosenBlock (chooseMainBlock K C) x <;> rfl

theorem runPaddedMainWrapper_eq_encInput (A : ℕ → Program) (K : ℕ) (C : ℚ)
    {pad : ℕ} (x : Input) (coins : List Bool)
    (hd : x.1 ≤ pad) (ht : x.2.2.1 ≤ pad) :
    runPaddedMainWrapper A K C pad (encInput x) coins =
      (rationalMainProgram (A pad) K C).run (encInput x) coins := by
  apply runPaddedMainWrapper_eq
  intro y h
  rw [decodeInput_encInput] at h
  obtain rfl := Option.some.inj h
  exact ⟨hd, ht⟩

abbrev encPaddedMainRun : (ℕ × (List Bool × List Bool)) ↪ List Bool :=
  encPair encUnary (encPair encBits encBits)

private theorem runPaddedMainTyped_polyTime (A : ℕ → Program) (K : ℕ) (C : ℚ)
    (hA : ComputableInPolyTime
      (fun p : ℕ × (List Bool × List Bool) => (A p.1).run p.2.1 p.2.2)
      encPaddedMainRun encOutput) :
    ComputableInPolyTime (fun p : (ℕ × (List Bool × List Bool)) × Input =>
      runPaddedMainTyped A K C p.1.1 p.2 p.1.2.2)
      (encPair encPaddedMainRun encInput) encOutput := by
  let enc := encPair encPaddedMainRun encInput
  let arg (p : (ℕ × (List Bool × List Bool)) × Input) := (p.1.1, p.2)
  have harg : ComputableInPolyTime arg enc (encPair encUnary encInput) := by
    unfold arg enc encPaddedMainRun
    fun_prop
  have hzero : ComputableInPolyTime
      (fun p : (ℕ × (List Bool × List Bool)) × Input => [zeroPoint (min p.1.1 p.2.1)])
      enc encOutput := by
    change ComputableInPolyTime (fun p : (ℕ × (List Bool × List Bool)) × Input =>
      [zeroPoint (min p.1.1 p.2.1)]) enc encRecordList
    apply ComputableInPolyTime.cons' _ (ComputableInPolyTime.const [])
    unfold zeroPoint
    apply ComputableInPolyTime.replicate _ (ComputableInPolyTime.const 0)
    unfold enc encPaddedMainRun
    rw [encInput_layout]
    exact ComputableInPolyTime.binary_min_unary' (by fun_prop) (by fun_prop)
  have hrun : ComputableInPolyTime
      (fun p : ((ℕ × (List Bool × List Bool)) × Input) × ℕ =>
        doubleOutput ((A p.1.1.1).run (encInput (prepareMainInput p.1.2 p.2)) p.1.1.2.2))
      (encPair enc encNat) encOutput := by
    apply doubleOutput_polyTime.comp
    refine hA.comp (g := fun (p : ((ℕ × (List Bool × List Bool)) × Input) × ℕ) =>
      (p.1.1.1, encInput (prepareMainInput p.1.2 p.2), p.1.1.2.2)) ?_
    apply ComputableInPolyTime.prod
    · unfold enc encPaddedMainRun
      fun_prop
    apply ComputableInPolyTime.prod
    · have hprep : ComputableInPolyTime
          (fun p : ((ℕ × (List Bool × List Bool)) × Input) × ℕ =>
            prepareMainInput p.1.2 p.2) (encPair enc encNat) encInput :=
        prepareMainInput_polyTime.comp
          (g := fun (p : ((ℕ × (List Bool × List Bool)) × Input) × ℕ) => (p.1.2, p.2))
          (encIn := encPair enc encNat) (by unfold enc; fun_prop)
      exact hprep.of_enc_eq fun _ => rfl
    · unfold enc encPaddedMainRun
      fun_prop
  unfold runPaddedMainTyped
  exact ComputableInPolyTime.ite (paddedMainAdmitted_polyTime.comp harg)
    ((paddedChosenBlock_polyTime K C).comp harg |>.optionElimWithInput hzero hrun)
    (ComputableInPolyTime.const [])

/-- A polynomial precise backend composes with the original rational main program on the
admitted padded domain. -/
theorem runPaddedMainWrapper_polyTime (A : ℕ → Program) (K : ℕ) (C : ℚ)
    (hA : ComputableInPolyTime
      (fun p : ℕ × (List Bool × List Bool) => (A p.1).run p.2.1 p.2.2)
      encPaddedMainRun encOutput) :
    ComputableInPolyTime (fun p : ℕ × (List Bool × List Bool) =>
      runPaddedMainWrapper A K C p.1 p.2.1 p.2.2) encPaddedMainRun encOutput := by
  unfold runPaddedMainWrapper
  exact (decodeInput_polyTime.comp (by unfold encPaddedMainRun; fun_prop)).optionElimWithInput
    (ComputableInPolyTime.const []) (runPaddedMainTyped_polyTime A K C hA)

end ListDecoding
