module

public import ListDecoding.PreciseBackend
public import ListDecoding.PreciseCoinBound
public import ListDecoding.FiniteCertificateFieldsRuntime

/-! Exact public header readers on the promised, unary-padded machine domain. -/

@[expose] public section

open Turing.MultiTapeTM

namespace ListDecoding

abbrev PaddedPreciseInput (B : PreciseBackend) (K a b : ℕ) :=
  {v : ℕ × (Input × List Bool) //
    B.valid v.2.1 ∧ v.2.2.length = B.program.coinCount v.2.1 ∧
      inputBitBudget K a b v.2.1 ≤ v.1}

namespace PaddedPreciseInput

variable {B : PreciseBackend} {K a b : ℕ}

abbrev enc (B : PreciseBackend) (K a b : ℕ) : PaddedPreciseInput B K a b ↪ List Bool :=
  (Function.Embedding.subtype _).trans (encPair encUnary (encPair encInput encBits))

abbrev pad (x : PaddedPreciseInput B K a b) := x.val.1
abbrev word (x : PaddedPreciseInput B K a b) := x.val.2.1
abbrev tape (x : PaddedPreciseInput B K a b) := x.val.2.2
def parameters (x : PaddedPreciseInput B K a b) := inputParameters x.word
def records (x : PaddedPreciseInput B K a b) := inputRecords x.word
abbrev n (x : PaddedPreciseInput B K a b) := x.records.length
abbrev d (x : PaddedPreciseInput B K a b) := x.word.1
abbrev blocks (x : PaddedPreciseInput B K a b) := preciseInputBlockCount x.word
abbrev bits (x : PaddedPreciseInput B K a b) := (encInput x.word).length
def cfg (x : PaddedPreciseInput B K a b) := finiteInputParameters B.constants x.word

private theorem mkInput_dim {n d : ℕ} (p : Parameters) (T : ℕ) (X : QData n d) :
    (mkInput p T X).1 = d := rfl

private theorem mkInput_blocks {n d : ℕ} (p : Parameters) (T : ℕ) (X : QData n d) :
    preciseInputBlockCount (mkInput p T X) = T := rfl

theorem valid (x : PaddedPreciseInput B K a b) : x.parameters.Valid x.n x.d 1 := by
  obtain ⟨p, n, d, T, X, hp, _, _, he⟩ := x.property.1
  simpa only [parameters, PaddedPreciseInput.n, PaddedPreciseInput.d, blocks, bits, records, word, he, inputParameters_mkInput, inputRecords_mkInput, mkInput_dim] using hp

theorem blockShape (x : PaddedPreciseInput B K a b) : BlockShape x.parameters x.n x.blocks := by
  obtain ⟨p, n, d, T, X, _, hs, _, he⟩ := x.property.1
  simpa only [parameters, PaddedPreciseInput.n, PaddedPreciseInput.d, blocks, bits, records, word, he, inputParameters_mkInput, inputRecords_mkInput, mkInput_blocks, mkInput_dim] using hs

theorem samples (x : PaddedPreciseInput B K a b) :
    PreciseSamples B.constants.C_RIP B.constants.c_RIP B.sizeConstant x.parameters x.n x.d x.blocks := by
  obtain ⟨p, n, d, T, X, hp, _, hs, he⟩ := x.property.1
  simpa only [parameters, PaddedPreciseInput.n, PaddedPreciseInput.d, blocks, bits, records, word, he, inputParameters_mkInput, inputRecords_mkInput, mkInput_blocks, mkInput_dim] using hs

theorem workSize_le_pad (x : PaddedPreciseInput B K a b)
    (hK : 1 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    preciseTailWorkSize x.parameters x.n x.d x.bits ≤ x.pad := by
  refine le_trans ?_ x.property.2.2
  obtain ⟨p, n, d, T, X, _, _, _, he⟩ := x.property.1
  simp only [parameters, PaddedPreciseInput.n, PaddedPreciseInput.d, bits, records, word, he, inputParameters_mkInput, inputRecords_mkInput, inputBitBudget_mkInput,
    preciseTailWorkSize, blockPublicBase, bitBound, mkInput_dim]
  exact Nat.mul_le_mul (Nat.mul_le_mul
    ((Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_mul_of_pos_left _ ha)).trans
      (Nat.le_mul_of_pos_left _ hK))
    (by simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos (encInput (mkInput p T X)).length) hb))
    (by simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos ⌈(1 : ℚ) / p.β⌉₊) hb)

theorem fields_le_pad (x : PaddedPreciseInput B K a b)
    (hK : 1 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    x.n ≤ x.pad ∧ x.d ≤ x.pad ∧ x.parameters.t ≤ x.pad ∧ x.blocks ≤ x.pad ∧
      ⌈1 / x.parameters.β⌉₊ ≤ x.pad := by
  obtain ⟨p, n, d, T, X, hp, hShape, _, he⟩ := x.property.1
  let v : ValidScoreInput B.constants := ⟨p, n, d, T, X, hp⟩
  have h := v.workSize_headers
  have hpad : v.workSize ≤ x.pad := by
    simpa only [ValidScoreInput.workSize, ValidScoreInput.bits, v, parameters, PaddedPreciseInput.n, PaddedPreciseInput.d, blocks, bits, records, word, he, inputParameters_mkInput, inputRecords_mkInput, mkInput_blocks, mkInput_dim] using
      x.workSize_le_pad hK ha hb
  have hT : T ≤ n := Nat.le_of_dvd hp.1 hShape.2.1
  simpa only [parameters, PaddedPreciseInput.n, PaddedPreciseInput.d, blocks, bits, records, word, he, inputParameters_mkInput, inputRecords_mkInput, mkInput_blocks, mkInput_dim] using
    (And.intro (h.1.trans hpad)
      ⟨h.2.1.trans hpad, h.2.2.1.trans hpad, hT.trans (h.1.trans hpad), h.2.2.2.2.trans hpad⟩ :
      n ≤ x.pad ∧ d ≤ x.pad ∧ p.t ≤ x.pad ∧ T ≤ x.pad ∧ ⌈1 / p.β⌉₊ ≤ x.pad)

theorem pair_polyTime :
    ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => x.val) (enc B K a b)
      (encPair encUnary (encPair encInput encBits)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem pad_polyTime :
    ComputableInPolyTime (pad (B := B) (K := K) (a := a) (b := b)) (enc B K a b) encUnary :=
  (ComputableInPolyTime.fst _ _).comp pair_polyTime

theorem word_polyTime :
    ComputableInPolyTime (word (B := B) (K := K) (a := a) (b := b)) (enc B K a b) encInput :=
  (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp pair_polyTime)

theorem tape_polyTime :
    ComputableInPolyTime (tape (B := B) (K := K) (a := a) (b := b)) (enc B K a b) encBits :=
  (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp pair_polyTime)

private theorem encInput_fields : encInput = encPair encNat (encPair encBool (encPair encNat
    (encPair encNat (encPair encRat (encPair encRat (encPair encRat
      (encPair encRat encOutput))))))) := rfl

theorem inputRecords_polyTime :
    ComputableInPolyTime inputRecords encInput encOutput := by
  unfold inputRecords
  rw [encInput_fields]
  fun_prop

theorem records_polyTime :
    ComputableInPolyTime (records (B := B) (K := K) (a := a) (b := b)) (enc B K a b) encOutput :=
  inputRecords_polyTime.comp word_polyTime

theorem n_polyTime :
    ComputableInPolyTime (n (B := B) (K := K) (a := a) (b := b)) (enc B K a b) encUnary :=
  (ComputableInPolyTime.length_list (encList encRat)).comp records_polyTime

theorem bits_polyTime :
    ComputableInPolyTime (bits (B := B) (K := K) (a := a) (b := b)) (enc B K a b) encUnary :=
  (ComputableInPolyTime.encoding_length encInput).comp word_polyTime

private theorem d_binary_polyTime : ComputableInPolyTime (fun x : Input => x.1) encInput encNat := by
  rw [encInput_fields]
  fun_prop

private theorem t_binary_polyTime :
    ComputableInPolyTime (fun x : Input => (inputParameters x).t) encInput encNat := by
  unfold inputParameters
  rw [encInput_fields]
  fun_prop

private theorem blocks_binary_polyTime :
    ComputableInPolyTime preciseInputBlockCount encInput encNat := by
  unfold preciseInputBlockCount
  rw [encInput_fields]
  fun_prop

theorem d_polyTime (hK : 1 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ComputableInPolyTime (d (B := B) (K := K) (a := a) (b := b)) (enc B K a b) encUnary :=
  ComputableInPolyTime.binary_to_unary_bounded (d_binary_polyTime.comp word_polyTime) pad_polyTime
    (fun x => (x.fields_le_pad hK ha hb).2.1)

theorem t_polyTime (hK : 1 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => x.parameters.t) (enc B K a b) encUnary :=
  ComputableInPolyTime.binary_to_unary_bounded (t_binary_polyTime.comp word_polyTime) pad_polyTime
    (fun x => (x.fields_le_pad hK ha hb).2.2.1)

theorem blocks_polyTime (hK : 1 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ComputableInPolyTime (blocks (B := B) (K := K) (a := a) (b := b)) (enc B K a b) encUnary :=
  ComputableInPolyTime.binary_to_unary_bounded (blocks_binary_polyTime.comp word_polyTime) pad_polyTime
    (fun x => (x.fields_le_pad hK ha hb).2.2.2.1)

theorem additive_polyTime :
    ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => decide (x.parameters.model = .additive))
      (enc B K a b) encBool := by
  have h : ComputableInPolyTime (fun x : Input => x.2.1) encInput encBool := by
    rw [encInput_fields]
    fun_prop
  refine (ComputableInPolyTime.bool_not.comp (h.comp word_polyTime)).of_enc_eq fun x => ?_
  rcases he : x.word with ⟨d,s,t,T,α,ε,β,R,X⟩
  simp only [parameters, Function.comp_apply, he, inputParameters]
  cases s <;> rfl

theorem alpha_polyTime :
    ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => x.parameters.α)
      (enc B K a b) encRat := by
  have h : ComputableInPolyTime (fun x : Input => (inputParameters x).α) encInput encRat := by
    unfold inputParameters
    rw [encInput_fields]
    fun_prop
  exact h.comp word_polyTime

theorem epsilon_polyTime :
    ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => x.parameters.ε)
      (enc B K a b) encRat := by
  have h : ComputableInPolyTime (fun x : Input => (inputParameters x).ε) encInput encRat := by
    unfold inputParameters
    rw [encInput_fields]
    fun_prop
  exact h.comp word_polyTime

theorem beta_polyTime :
    ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => x.parameters.β)
      (enc B K a b) encRat := by
  have h : ComputableInPolyTime (fun x : Input => (inputParameters x).β) encInput encRat := by
    unfold inputParameters
    rw [encInput_fields]
    fun_prop
  exact h.comp word_polyTime

theorem radius_polyTime :
    ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => x.parameters.R)
      (enc B K a b) encRat := by
  have h : ComputableInPolyTime (fun x : Input => (inputParameters x).R) encInput encRat := by
    unfold inputParameters
    rw [encInput_fields]
    fun_prop
  exact h.comp word_polyTime

theorem inverseBeta_polyTime (hK : 1 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => ⌈1 / x.parameters.β⌉₊)
      (enc B K a b) encUnary :=
  ComputableInPolyTime.binary_to_unary_bounded
    (MaxCut.TM.natCeil_polyTime' (ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1) beta_polyTime))
    pad_polyTime (fun x => (x.fields_le_pad hK ha hb).2.2.2.2)

theorem inverseEpsilon_polyTime :
    ComputableInPolyTime (fun x : PaddedPreciseInput B K a b => ⌈1 / x.parameters.ε⌉₊)
      (enc B K a b) encUnary :=
  ComputableInPolyTime.binary_to_unary_bounded
    (MaxCut.TM.natCeil_polyTime' (ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1) epsilon_polyTime))
    n_polyTime (fun x => Nat.ceil_le.2 (precise_inverse_epsilon_le x.valid x.samples))

theorem cfg_eq (x : PaddedPreciseInput B K a b) :
    x.cfg = chooseFiniteParameters B.constants x.parameters x.n x.d x.blocks x.bits := rfl

end PaddedPreciseInput

end ListDecoding
