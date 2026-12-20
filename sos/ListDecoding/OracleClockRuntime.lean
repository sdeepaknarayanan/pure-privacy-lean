module

public import ListDecoding.OracleClock
public import ListDecoding.OracleRequestsRuntime
public import MaxCut.TM.ParamsCert

/-!
# Bit complexity of the rational oracle clocks

The sampler clock is polynomial even when written in unary. The counter clock
has a binary certificate so inverse accuracy is charged only when its tape is
allocated or sliced.
-/

@[expose] public section

open Turing.MultiTapeTM MaxCut.TM

namespace ListDecoding

/-- Assemble the encoded HKMN grid from its public components. -/
theorem hkmnGridParams_polyTime {A : Type} {encA : A ↪ List Bool}
    {dimension : A → ℕ} {inner outer meshAccuracy : A → ℚ}
    (hd : ComputableInPolyTime dimension encA encUnary)
    (hi : ComputableInPolyTime inner encA encRat)
    (ho : ComputableInPolyTime outer encA encRat)
    (hm : ComputableInPolyTime meshAccuracy encA encRat) :
    ComputableInPolyTime
      (fun a => (⟨dimension a, inner a, outer a, meshAccuracy a⟩ : Cited.HKMNGridParams))
      encA encHKMNGridParams :=
  (hd.prod (hi.prod (ho.prod hm))).of_enc_eq fun _ => rfl

private theorem gridFields_pt :
    ComputableInPolyTime hkmnGridFields encHKMNGridParams
      (encPair encUnary (encPair encRat (encPair encRat encRat))) :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- The exact logarithmic sampler size has unary polynomial complexity. -/
theorem samplerSize_polyTime :
    ComputableInPolyTime samplerSize encHKMNGridParams encUnary := by
  unfold samplerSize
  refine ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) gridFields_pt.fst')
      (clogQ_polyTime' (ComputableInPolyTime.rat_div' gridFields_pt.snd'.snd'.fst'
        gridFields_pt.snd'.fst'))) ?_
  exact clogQ_polyTime' (ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1)
    gridFields_pt.snd'.snd'.snd')

/-- The exact sampler clock has polynomial unary length, for fixed cited constants. -/
theorem sampleClock_polyTime (C c : ℕ) :
    ComputableInPolyTime (sampleClock C c) encHKMNGridParams encUnary := by
  unfold sampleClock
  exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const C)
    ((ComputableInPolyTime.unary_pow c).comp
      (ComputableInPolyTime.unary_add' samplerSize_polyTime
        (ComputableInPolyTime.length_bits.comp hkmnGridBits_polyTime)))

abbrev encHKMNCountParams : (Cited.HKMNGridParams × (ℚ × ℚ)) ↪ List Bool :=
  encPair encHKMNGridParams (encPair encRat encRat)

/-- Compute the counting size in binary, retaining its inverse-accuracy factor. -/
theorem counterSize_polyTime :
    ComputableInPolyTime
      (fun p : Cited.HKMNGridParams × (ℚ × ℚ) => counterSize p.1 p.2.1 p.2.2)
      encHKMNCountParams encNat := by
  let hgrid := ComputableInPolyTime.fst encHKMNGridParams (encPair encRat encRat)
  let hp := ComputableInPolyTime.snd encHKMNGridParams (encPair encRat encRat)
  have hsample := ComputableInPolyTime.unary_to_binary.comp (samplerSize_polyTime.comp hgrid)
  have haccuracy := natCeil_polyTime'
    (ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1) hp.fst')
  have hfailure := ComputableInPolyTime.unary_to_binary.comp
    (clogQ_polyTime' (ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1) hp.snd'))
  unfold counterSize
  exact ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add' hsample haccuracy) hfailure

/-- Write the exact counter clock in binary, for fixed cited constants. -/
theorem countClock_polyTime (C c : ℕ) :
    ComputableInPolyTime
      (fun p : Cited.HKMNGridParams × (ℚ × ℚ) => countClock C c p.1 p.2.1 p.2.2)
      encHKMNCountParams encNat := by
  unfold countClock
  exact ComputableInPolyTime.binary_mul.comp
    ((ComputableInPolyTime.const C).prod
      (ComputableInPolyTime.binary_pow'
        (ComputableInPolyTime.binary_add' counterSize_polyTime
          (ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.length_bits.comp hkmnCountBits_polyTime)))
        (ComputableInPolyTime.const c)))

end ListDecoding
