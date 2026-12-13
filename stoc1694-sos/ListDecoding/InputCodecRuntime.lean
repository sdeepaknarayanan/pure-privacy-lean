module

public import ListDecoding.InputCodec
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat

/-!
# Bit complexity of the input and output codecs

The deterministic machines use the frozen bit layouts and reject the same malformed
words as the executable decoders, with polynomial time and encoded output length.
-/

@[expose] public section

open Turing.MultiTapeTM

namespace ListDecoding

private def ratCandidate (word : List Bool) : Option ℚ :=
  some ((decodeIntBin (unframe word) : ℚ) / (ofBits (dropFrame word) : ℚ))

private def ratPartialDecoder : PartialDecoder encRat :=
  PartialDecoder.checked ratCandidate (fun q => by
    change ratCandidate (Encoding.encRat q) = some q
    have h := decodeHKMNRat_encRat q
    simp only [decodeHKMNRat] at h
    split at h
    · exact h
    · contradiction) (by
      have hnum := computableInPolyTime_decodeIntBin.comp ComputableInPolyTime.unframe
      have hden := ComputableInPolyTime.bitsToNat.comp ComputableInPolyTime.dropFrame
      have hquot := ComputableInPolyTime.rat_div'
        (ComputableInPolyTime.rat_intCast.comp hnum) (ComputableInPolyTime.rat_natCast.comp hden)
      exact (ComputableInPolyTime.optionSome encRat).comp hquot)

/-- Rational decoding, including the canonical-word check, is plain polynomial time. -/
theorem decodeHKMNRat_polyTime :
    ComputableInPolyTime decodeHKMNRat encBits (encOption encRat) :=
  ratPartialDecoder.computable

theorem exists_rationalListDecoder :
    ∃ decode : List Bool → Option (List ℚ),
      ComputableInPolyTime decode encBits (encOption (encList encRat)) ∧
        ∀ xs, decode (encList encRat xs) = some xs := by
  let d := PartialDecoder.list ratPartialDecoder
  exact ⟨d.decode, d.computable, fun xs => (d.decode_eq_some_iff (encList encRat xs) xs).mpr rfl⟩

private def outputPartialDecoder : PartialDecoder encOutput :=
  PartialDecoder.list (PartialDecoder.list ratPartialDecoder)

private def inputPartialDecoder : PartialDecoder encInput :=
  let nat := PartialDecoder.ofDecoder Decoder.nat
  let bool := PartialDecoder.ofDecoder Decoder.bool
  let rat := ratPartialDecoder
  PartialDecoder.pair nat <| PartialDecoder.pair bool <| PartialDecoder.pair nat <|
    PartialDecoder.pair nat <| PartialDecoder.pair rat <| PartialDecoder.pair rat <|
    PartialDecoder.pair rat <| PartialDecoder.pair rat outputPartialDecoder

private theorem decodeInput_eq_some_iff (word : List Bool) (x : Input) :
    decodeInput word = some x ↔ encInput x = word := by
  constructor
  · intro hx
    cases h : inputFields word with
    | none => simp [decodeInput, h] at hx
    | some y =>
      simp only [decodeInput, h, Option.filter] at hx
      split at hx
      · obtain rfl := Option.some.inj hx
        simpa using ‹decide (encInput y = word) = true›
      · contradiction
  · rintro rfl
    exact decodeInput_encInput x

private theorem decodeOutput_eq_some_iff (word : List Bool) (x : Output) :
    decodeOutput word = some x ↔ encOutput x = word := by
  constructor
  · intro hx
    cases h : readList (readList decodeHKMNRat) word with
    | none => simp [decodeOutput, h] at hx
    | some y =>
      simp only [decodeOutput, h, Option.filter] at hx
      split at hx
      · obtain rfl := Option.some.inj hx
        simpa using ‹decide (encOutput y = word) = true›
      · contradiction
  · rintro rfl
    exact decodeOutput_encOutput x

/-- The decoder is polynomial on all input words, with the exact checked behavior. -/
theorem decodeInput_polyTime :
    ComputableInPolyTime decodeInput encBits (encOption encInput) := by
  convert inputPartialDecoder.computable using 1
  funext word
  apply Option.ext
  intro x
  rw [decodeInput_eq_some_iff,
    inputPartialDecoder.decode_eq_some_iff]

/-- The list of rational output records decodes in plain polynomial time. -/
theorem decodeOutput_polyTime :
    ComputableInPolyTime decodeOutput encBits (encOption encOutput) := by
  convert outputPartialDecoder.computable using 1
  funext word
  apply Option.ext
  intro x
  rw [decodeOutput_eq_some_iff,
    outputPartialDecoder.decode_eq_some_iff]

end ListDecoding
