module

public import ListDecoding.PublicMachinePadding
public import MaxCut.TM.ParamsCert

/-!
# Binary computation of the uniform pad from canonical inputs
-/

@[expose] public section

open Turing.MultiTapeTM

namespace ListDecoding

private theorem encInput_layout : encInput =
    encPair encNat (encPair encBool (encPair encNat (encPair encNat
      (encPair encRat (encPair encRat (encPair encRat
        (encPair encRat (encList (encList encRat))))))))) := rfl

private theorem binarySize_polyTime {A : Type} {encA : A ↪ List Bool} {f : A → ℕ}
    (h : ComputableInPolyTime f encA encNat) :
    ComputableInPolyTime (fun x => (f x).size) encA encNat :=
  ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.binary_size.comp h)

theorem publicPadExponent_polyTime {A : Type} {encA : A ↪ List Bool}
    (K a b : ℕ) {n d t len inverse : A → ℕ}
    (hn : ComputableInPolyTime n encA encNat) (hd : ComputableInPolyTime d encA encNat)
    (ht : ComputableInPolyTime t encA encNat) (hL : ComputableInPolyTime len encA encNat)
    (hB : ComputableInPolyTime inverse encA encNat) :
    ComputableInPolyTime (fun x => publicPadExponent K a b (n x) (d x) (t x) (len x) (inverse x))
      encA encNat := by
  let hc (z : ℕ) : ComputableInPolyTime (fun _ : A => z) encA encNat := ComputableInPolyTime.const z
  let hN := binarySize_polyTime (ComputableInPolyTime.binary_add' hn (hc 1))
  let hD := binarySize_polyTime (ComputableInPolyTime.binary_sub' hd (hc 1))
  let hLen := binarySize_polyTime (ComputableInPolyTime.binary_add' hL (hc 1))
  let hInv := binarySize_polyTime (ComputableInPolyTime.binary_add' hB (hc 1))
  unfold publicPadExponent
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add' (hc (K + 1).size)
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_mul' (hc a) ht)
          (ComputableInPolyTime.binary_add' hN (ComputableInPolyTime.binary_mul' ht hD))))
      (ComputableInPolyTime.binary_mul' (hc b) hLen))
    (ComputableInPolyTime.binary_mul' (hc b) hInv)

def inputPadExponent (K a b : ℕ) (x : Input) (ell : ℕ) : ℕ :=
  let (d, _, t, _, _, _, β, _, X) := x
  publicPadExponent K a b X.length d t ell ⌈(1 : ℚ) / β⌉₊

def wordPadExponent (K a b : ℕ) (bytes : List Bool) : ℕ :=
  (decodeInput bytes).elim 0 fun x => inputPadExponent K a b x bytes.length

theorem wordPadExponent_encInput (K a b : ℕ) (x : Input) :
    wordPadExponent K a b (encInput x) = inputPadExponent K a b x (encInput x).length := by
  simp [wordPadExponent]

theorem wordPadExponent_polyTime (K a b : ℕ) :
    ComputableInPolyTime (wordPadExponent K a b) encBits encNat := by
  unfold wordPadExponent
  apply decodeInput_polyTime.optionElimWithInput (ComputableInPolyTime.const 0)
  let enc := encPair encBits encInput
  change ComputableInPolyTime (fun p : List Bool × Input => inputPadExponent K a b p.2 p.1.length)
    enc encNat
  have hLen : ComputableInPolyTime (fun p : List Bool × Input => p.1.length) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.length_bits.comp (by unfold enc; fun_prop))
  have hX : ComputableInPolyTime (fun p : List Bool × Input => inputRecords p.2) enc
      (encList (encList encRat)) := by
    unfold enc inputRecords
    rw [encInput_layout]
    fun_prop
  have hN := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list (encList encRat)).comp hX)
  have hD : ComputableInPolyTime (fun p : List Bool × Input => p.2.1) enc encNat := by
    unfold enc
    rw [encInput_layout]
    fun_prop
  have hT : ComputableInPolyTime (fun p : List Bool × Input => (inputParameters p.2).t) enc encNat := by
    unfold enc inputParameters
    rw [encInput_layout]
    fun_prop
  have hβ : ComputableInPolyTime (fun p : List Bool × Input => (inputParameters p.2).β) enc encRat := by
    unfold enc inputParameters
    rw [encInput_layout]
    fun_prop
  have hB := MaxCut.TM.natCeil_polyTime'
    (ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1) hβ)
  exact publicPadExponent_polyTime K a b hN hD hT hLen hB

end ListDecoding
