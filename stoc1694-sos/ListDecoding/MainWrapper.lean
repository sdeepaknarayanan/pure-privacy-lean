module

public import ListDecoding.InputCodec
public import ListDecoding.MainPreprocessing
public import ListDecoding.Aggregation
public import ListDecoding.MainLaw
public import Mathlib.Data.Fin.Tuple.Take

/-!
# Executable reduction from the precise program to the main program

The block chooser reads only public parameters and the shape. On a successful
choice the wrapper halves the retained prefix and doubles the output. The supplied
coin tape is passed intact to the precise program.
-/

@[expose] public section

namespace ListDecoding

/-- Decode the public portion of the main input. -/
def inputParameters (x : Input) : Parameters :=
  let (_, strong, t, _, α, ε, β, R, _) := x
  ⟨if strong then .strong else .additive, t, α, ε, β, R⟩

def inputRecords (x : Input) : Output :=
  let (_, _, _, _, _, _, _, _, X) := x
  X

def prepareMainInput (x : Input) (T : ℕ) : Input :=
  let (d, strong, t, _, α, ε, β, R, X) := x
  let n' := T * (X.length / T)
  (d, strong, t, T, preprocessedAlpha α n', ε, β, R,
    (X.take n').map (List.map (· / 2)))

theorem inputParameters_mkInput {n d : ℕ} (p : Parameters) (T : ℕ) (X : QData n d) :
    inputParameters (mkInput p T X) = p := by
  cases p with
  | mk model t α ε β R => cases model <;> rfl

theorem inputRecords_mkInput {n d : ℕ} (p : Parameters) (T : ℕ) (X : QData n d) :
    (inputRecords (mkInput p T X)).length = n := by
  simp [inputRecords, mkInput]

theorem truncation_le (n T : ℕ) : T * (n / T) ≤ n := by
  have := Nat.div_add_mod n T
  omega

theorem prepareMainInput_mkInput {n d : ℕ} (p : Parameters) (X : QData n d) (T : ℕ) :
    let n' := T * (n / T)
    prepareMainInput (mkInput p 0 X) T =
      mkInput {p with α := preprocessedAlpha p.α n'} T (halfQPrefix (truncation_le n T) X) := by
  dsimp only [prepareMainInput, mkInput]
  rw [List.length_ofFn, ← Fin.ofFn_take_eq_take_ofFn (truncation_le n T)]
  simp only [Fin.take, List.map_ofFn, Function.comp_def]
  rfl

/-- The public decision chooses the block count, or uses the fixed zero output. -/
def chosenBlock (chooseBlock : Parameters → ℕ → ℕ → Option ℕ) (x : Input) : Option ℕ :=
  chooseBlock (inputParameters x) (inputRecords x).length x.1

def runMainWrapper (A : Program) (chooseBlock : Parameters → ℕ → ℕ → Option ℕ)
    (word coins : List Bool) : Output :=
  match decodeInput word with
  | none => []
  | some x =>
    match chosenBlock chooseBlock x with
    | none => [zeroPoint x.1]
    | some T => doubleOutput (A.run (encInput (prepareMainInput x T)) coins)

/-- The machine-facing program for the main reduction. -/
def mainWrapper (A : Program) (chooseBlock : Parameters → ℕ → ℕ → Option ℕ) : Program where
  run := runMainWrapper A chooseBlock
  coinCount x := match chosenBlock chooseBlock x with
    | none => 0
    | some T => A.coinCount (prepareMainInput x T)

private theorem lawOf_eq_coins_map (A : Program) (x : Input) :
    lawOf A x = (MaxCut.coins (A.coinCount x)).map (A.run (encInput x)) := by
  simp only [lawOf, MaxCut.coins, PMF.map_comp, Function.comp_def]

theorem mainWrapper_law {n d : ℕ} (A : Program) (chooseBlock : Parameters → ℕ → ℕ → Option ℕ)
    (p : Parameters) (X : QData n d) {T : ℕ} (hT : chooseBlock p n d = some T) :
    let n' := T * (n / T)
    lawOf (mainWrapper A chooseBlock) (mkInput p 0 X) =
      preprocessedLaw (truncation_le n T)
        (fun Y : QData n' d => lawOf A (mkInput
          {p with α := preprocessedAlpha p.α n'} T Y)) X := by
  have hchosen : chosenBlock chooseBlock (mkInput p 0 X) = some T := by
    rw [chosenBlock, inputParameters_mkInput, inputRecords_mkInput]
    exact hT
  simp only [lawOf_eq_coins_map, mainWrapper, hchosen, preprocessedLaw, PMF.map_comp,
    prepareMainInput_mkInput, Function.comp_def]
  congr 1
  funext bits
  simp [runMainWrapper, hchosen, prepareMainInput_mkInput]

theorem mainWrapper_fallback_law {n d : ℕ} (A : Program)
    (chooseBlock : Parameters → ℕ → ℕ → Option ℕ) (p : Parameters) (X : QData n d)
    (hT : chooseBlock p n d = none) :
    lawOf (mainWrapper A chooseBlock) (mkInput p 0 X) = PMF.pure [zeroPoint d] := by
  have hchosen : chosenBlock chooseBlock (mkInput p 0 X) = none := by
    rw [chosenBlock, inputParameters_mkInput, inputRecords_mkInput]
    exact hT
  rw [lawOf_eq_coins_map]
  have hrun : runMainWrapper A chooseBlock (encInput (mkInput p 0 X)) =
      Function.const _ [zeroPoint d] := by
    funext bits
    simp [runMainWrapper, hchosen]
    rfl
  simp [mainWrapper, hchosen, hrun, PMF.map_const]

/-- The exact rational sample gate and block chooser are the public branch of the main program. -/
def chooseMainBlock (K : ℕ) (C : ℚ) (p : Parameters) (n d : ℕ) : Option ℕ :=
  if mainSampleGate K p n d then some (rationalMainBlockCount C p n d) else none

def rationalMainProgram (A : Program) (K : ℕ) (C : ℚ) : Program :=
  mainWrapper A (chooseMainBlock K C)

theorem rationalMainProgram_law {n d : ℕ} (A : Program) (K : ℕ) (C : ℚ)
    (p : Parameters) (X : QData n d) :
    lawOf (rationalMainProgram A K C) (mkInput p 0 X) = rationalMainLaw A K C p X := by
  unfold rationalMainProgram
  by_cases h : mainSampleGate K p n d = true
  · rw [mainWrapper_law A (chooseMainBlock K C) p X (T := rationalMainBlockCount C p n d)
      (by simp [chooseMainBlock, h])]
    simp only [rationalMainLaw, ite_eq_left h]
    rfl
  · rw [mainWrapper_fallback_law A (chooseMainBlock K C) p X (by simp [chooseMainBlock, h])]
    simp [rationalMainLaw, h, zeroPoint]

end ListDecoding
