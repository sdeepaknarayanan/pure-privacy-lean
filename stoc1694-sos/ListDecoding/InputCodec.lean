module

public import ListDecoding.OracleReplay

/-!
# Executable decoders for the frozen binary layouts

The same framed decoding used for the oracle calls reads the main rational dataset,
its public parameters, and the output list. The canonical check rejects malformed
words while leaving the frozen embeddings intact.
-/

@[expose] public section

namespace ListDecoding

open Turing.MultiTapeTM

def readPair {A B : Type} (a : List Bool → Option A) (b : List Bool → Option B)
    (w : List Bool) : Option (A × B) := do
  let x ← a (unframe w)
  let y ← b (dropFrame w)
  return (x, y)

private theorem readPair_encPair {A B : Type} {a : List Bool → Option A}
    {b : List Bool → Option B} {e₁ : A ↪ List Bool} {e₂ : B ↪ List Bool}
    (ha : ∀ x, a (e₁ x) = some x) (hb : ∀ y, b (e₂ y) = some y) (xy : A × B) :
    readPair a b (Encoding.encPair e₁ e₂ xy) = some xy := by
  change (do let x ← a (unframe (frame (e₁ xy.1) ++ e₂ xy.2))
             let y ← b (dropFrame (frame (e₁ xy.1) ++ e₂ xy.2))
             return (x, y)) = _
  rw [unframe_frame_append, dropFrame_frame_append, ha, hb]
  rfl

def readList {A : Type} (decode : List Bool → Option A) (w : List Bool) :
    Option (List A) :=
  (frames w).mapM decode

private theorem readList_encList {A : Type} {decode : List Bool → Option A} {enc : A ↪ List Bool}
    (h : ∀ a, decode (enc a) = some a) (xs : List A) :
    readList decode (Encoding.encList enc xs) = some xs := by
  change (frames (Turing.MultiTapeTM.encList enc xs)).mapM decode = _
  rw [frames_encList]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [h, ih]

def inputFields : List Bool → Option Input :=
  readPair (fun w => some (ofBits w)) <|
  readPair (fun w => some (w.headD false)) <|
  readPair (fun w => some (ofBits w)) <|
  readPair (fun w => some (ofBits w)) <|
  readPair decodeHKMNRat <| readPair decodeHKMNRat <| readPair decodeHKMNRat <|
  readPair decodeHKMNRat (readList (readList decodeHKMNRat))

/-- Decode the binary input only when it is in the frozen embedding's image. -/
def decodeInput (w : List Bool) : Option Input :=
  (inputFields w).filter (fun x => decide (encInput x = w))

@[simp] theorem decodeInput_encInput (x : Input) : decodeInput (encInput x) = some x := by
  have hnat (n : ℕ) : some (ofBits (Encoding.encNat n)) = some n := by
    exact congrArg some (ofBits_encNat n)
  have hbool (b : Bool) : some ((Encoding.encBool b : List Bool).headD false) = some b := rfl
  have hi : inputFields (encInput x) = some x := by
    unfold inputFields encInput
    apply readPair_encPair hnat
    intro _
    apply readPair_encPair hbool
    intro _
    apply readPair_encPair hnat
    intro _
    apply readPair_encPair hnat
    intro _
    apply readPair_encPair decodeHKMNRat_encRat
    intro _
    apply readPair_encPair decodeHKMNRat_encRat
    intro _
    apply readPair_encPair decodeHKMNRat_encRat
    intro _
    apply readPair_encPair decodeHKMNRat_encRat
    exact readList_encList (readList_encList decodeHKMNRat_encRat)
  simp [decodeInput, hi, Option.filter]

/-- Decode an output list using the same rational framing. -/
def decodeOutput (w : List Bool) : Option Output :=
  (readList (readList decodeHKMNRat) w).filter (fun x => decide (encOutput x = w))

@[simp] theorem decodeOutput_encOutput (x : Output) : decodeOutput (encOutput x) = some x := by
  unfold decodeOutput encOutput
  rw [readList_encList (readList_encList decodeHKMNRat_encRat)]
  simp [Option.filter]

end ListDecoding
