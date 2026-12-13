import SparseMean.TM.ConstCert

/-!
# Decoding the records in polynomial time (`TM_PLAN.md`, item C3)

The statement (`SparseMean/Bit/Statement.lean`) writes a coordinate `z 2^{-ℓ₀}` as its sign, the
framed binary integer part `|z| / 2^{ℓ₀}`, and exactly `ℓ₀` fractional digits (`encCoordFun`).
The value of such a word does not depend on knowing `ℓ₀`: it is

  `coordVal w = ± (ofBits (unframe w.tail) + ofBits r / 2^{|r|})`, `r = dropFrame w.tail`,

with the sign read from the first symbol. So the uniform algorithm reads the records as raw bits.

* `coordVal_encCoordFun`: `coordVal (encCoordFun ℓ₀ z) = z / 2^{ℓ₀}`.
* `coordVal_polyTime`: `coordVal` is computable in polynomial time (from bits to `encRat`).
* `recordsVal w = (frames w).map ((frames ·).map coordVal)`; `recordsVal_encRecords`: on the
  records part of an input it gives the list of records with coordinates `z 2^{-ℓ₀}`;
  `recordsVal_polyTime`.
* `toRaw x = (p, ℓ₀, bits of the records)` and `encRaw`: `encRaw (toRaw x) = encInst x`
  (`encRaw_toRaw`), so a machine for a function of `encRaw` inputs is a machine for `encInst`
  inputs (as `MaxCut/TM/RunTime.lean`'s `toU`); `recordsVal_toRaw`; `nRecords_toRaw` (the sample
  size `n` is the number of framed words, `nRecords_polyTime`, in unary).
-/

open Turing.MultiTapeTM

namespace SparseMean.TM

open SparseMean.Bit

/-! ### The value of a coordinate word -/

/-- The value of a coordinate word: the sign, then the framed integer part, then the fractional
digits, least significant first. -/
def coordVal (w : List Bool) : ℚ :=
  (if w.headD false then -1 else 1) *
    ((ofBits (unframe w.tail) : ℚ) + (ofBits (dropFrame w.tail) : ℚ) / 2 ^ (dropFrame w.tail).length)

theorem ofBits_ofFn_testBit (r : ℕ) : ∀ ℓ : ℕ,
    ofBits (List.ofFn fun i : Fin ℓ ↦ r.testBit i) = r % 2 ^ ℓ
  | 0 => by simp [ofBits, Nat.mod_one]
  | ℓ + 1 => by
    have ih := ofBits_ofFn_testBit (r / 2) ℓ
    have e : (fun i : Fin ℓ ↦ r.testBit ((i.succ : Fin (ℓ + 1)) : ℕ)) =
        fun i : Fin ℓ ↦ (r / 2).testBit i := by
      funext i
      rw [Fin.val_succ, Nat.testBit_succ]
    rw [List.ofFn_succ, e]
    show Nat.bit (r.testBit 0) (ofBits (List.ofFn fun i : Fin ℓ ↦ (r / 2).testBit i)) = _
    rw [ih, Nat.bit_val, pow_succ, mul_comm (2 ^ ℓ) 2, Nat.mod_mul]
    have h2 := Nat.mod_two_eq_zero_or_one r
    rcases h2 with h | h
    · simp [Nat.testBit_zero, h]
    · simp [Nat.testBit_zero, h]; omega

/-- **Decoding a coordinate.** -/
theorem coordVal_encCoordFun (ℓ : ℕ) (z : ℤ) : coordVal (encCoordFun ℓ z) = (z : ℚ) / 2 ^ ℓ := by
  unfold coordVal encCoordFun
  simp only [List.headD_cons, List.tail_cons]
  rw [stmt_frame_eq, unframe_frame_append, dropFrame_frame_append, List.length_ofFn,
    ofBits_ofFn_testBit, Nat.mod_mod]
  have hb : ofBits (Encoding.encNat (z.natAbs / 2 ^ ℓ)) = z.natAbs / 2 ^ ℓ := by
    rw [stmt_encNat_eq]; exact Decoder.nat.decode_enc _
  rw [hb]
  have hp : (0 : ℚ) < 2 ^ ℓ := by positivity
  have hsum : ((z.natAbs / 2 ^ ℓ : ℕ) : ℚ) + ((z.natAbs % 2 ^ ℓ : ℕ) : ℚ) / 2 ^ ℓ =
      (z.natAbs : ℚ) / 2 ^ ℓ := by
    have h := Nat.div_add_mod z.natAbs (2 ^ ℓ)
    have hq : ((2 ^ ℓ * (z.natAbs / 2 ^ ℓ) + z.natAbs % 2 ^ ℓ : ℕ) : ℚ) = (z.natAbs : ℚ) := by
      rw [h]
    push_cast at hq
    field_simp
    linarith
  rw [hsum]
  have habs : ((z.natAbs : ℕ) : ℚ) = |(z : ℚ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [habs]
  by_cases hz : z < 0
  · have : (z : ℚ) < 0 := by exact_mod_cast hz
    simp only [hz, decide_true, ite_true, abs_of_neg this]
    ring
  · have : (0 : ℚ) ≤ z := by exact_mod_cast not_lt.1 hz
    simp only [hz, decide_false, Bool.false_eq_true, ite_false, abs_of_nonneg this]
    ring

/-- **Decoding a coordinate is computable in polynomial time.** -/
theorem coordVal_polyTime : ComputableInPolyTime coordVal encBits encRat := by
  have hhead : ComputableInPolyTime (fun w : List Bool ↦ w.headD false) encBits encBool :=
    Internal.DecoderWords.bool_degree.computableInPolyTime
  have htail : ComputableInPolyTime List.tail encBits encBits :=
    Internal.DecoderWords.tail_degree.computableInPolyTime
  have hunf : ComputableInPolyTime unframe encBits encBits :=
    Internal.DecoderWords.unframe_degree.computableInPolyTime
  have hdrop : ComputableInPolyTime dropFrame encBits encBits :=
    Internal.DecoderWords.dropFrame_degree.computableInPolyTime
  have hq : ComputableInPolyTime (fun w : List Bool ↦ (ofBits (unframe w.tail) : ℚ)) encBits encRat :=
    ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.bitsToNat.comp (hunf.comp htail))
  have hr : ComputableInPolyTime (fun w : List Bool ↦ dropFrame w.tail) encBits encBits :=
    hdrop.comp htail
  have hrv : ComputableInPolyTime (fun w : List Bool ↦ (ofBits (dropFrame w.tail) : ℚ)) encBits
      encRat := ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.bitsToNat.comp hr)
  have hlen : ComputableInPolyTime (fun w : List Bool ↦ (dropFrame w.tail).length) encBits
      encUnary := ComputableInPolyTime.length_bits.comp hr
  have hpow : ComputableInPolyTime (fun w : List Bool ↦ (2 : ℚ) ^ (dropFrame w.tail).length)
      encBits encRat := ComputableInPolyTime.rat_pow' (ComputableInPolyTime.const 2) hlen
  have hsign : ComputableInPolyTime (fun w : List Bool ↦ if w.headD false = true then (-1 : ℚ) else 1)
      encBits encRat := hhead.ite' (ComputableInPolyTime.const (-1)) (ComputableInPolyTime.const 1)
  exact ComputableInPolyTime.rat_mul' hsign
    (ComputableInPolyTime.rat_add' hq (ComputableInPolyTime.rat_div' hrv hpow))

/-! ### The records -/

/-- The records read from raw bits: the framed records, each split into framed coordinates. -/
def recordsVal (w : List Bool) : List (List ℚ) := (frames w).map fun r ↦ (frames r).map coordVal

/-- The records `l`, with coordinates `z 2^{-ℓ₀}`. -/
def scaledRecords (ℓ : ℕ) (l : List (List ℤ)) : List (List ℚ) :=
  l.map fun x ↦ x.map fun z : ℤ ↦ (z : ℚ) / 2 ^ ℓ

/-- The raw bits of the records with `ℓ₀` fractional digits. -/
def recordBits (ℓ : ℕ) (l : List (List ℤ)) : List Bool :=
  Encoding.encList (Encoding.encList (encCoord ℓ)) l

/-- **Decoding the records.** -/
theorem recordsVal_recordBits (ℓ : ℕ) (l : List (List ℤ)) :
    recordsVal (recordBits ℓ l) = scaledRecords ℓ l := by
  unfold recordsVal recordBits scaledRecords
  rw [stmt_encList_eq, frames_encList, List.map_map]
  refine List.map_congr_left fun x _ ↦ ?_
  simp only [Function.comp_apply]
  rw [stmt_encList_eq, frames_encList, List.map_map]
  refine List.map_congr_left fun z _ ↦ ?_
  exact coordVal_encCoordFun ℓ z

theorem recordsVal_polyTime : ComputableInPolyTime recordsVal encBits (encList (encList encRat)) :=
  (ComputableInPolyTime.map ((ComputableInPolyTime.map coordVal_polyTime).comp
    computableInPolyTime_frames)).comp computableInPolyTime_frames

/-- The number of framed words. -/
def nRecords (w : List Bool) : ℕ := (frames w).length

theorem nRecords_recordBits (ℓ : ℕ) (l : List (List ℤ)) : nRecords (recordBits ℓ l) = l.length := by
  unfold nRecords recordBits
  rw [stmt_encList_eq, frames_encList, List.length_map]

/-- The sample size, in unary. -/
theorem nRecords_polyTime : ComputableInPolyTime nRecords encBits encUnary :=
  (ComputableInPolyTime.length_list encBits).comp computableInPolyTime_frames

/-! ### The input with raw records -/

/-- An input with raw records: the parameters, `ℓ₀`, and the bits of the records. -/
abbrev RawInst := Params × ℕ × List Bool

/-- The encoding of raw inputs: the parameters framed, `ℓ₀` framed, the bits. -/
abbrev encRaw : RawInst ↪ List Bool :=
  encPair encParams (encPair encNat encBits)

/-- The raw form of an input. -/
def toRaw (x : Inst) : RawInst := (x.1, x.2.1, recordBits x.2.1 x.2.2)

/-- **The raw form has the same encoding.** -/
theorem encRaw_toRaw (x : Inst) : encRaw (toRaw x) = encInst x := rfl

theorem recordsVal_toRaw (x : Inst) : recordsVal (toRaw x).2.2 = scaledRecords x.2.1 x.2.2 :=
  recordsVal_recordBits _ _

theorem nRecords_toRaw (x : Inst) : nRecords (toRaw x).2.2 = x.2.2.length :=
  nRecords_recordBits _ _

/-- The records of a raw input, decoded. -/
theorem rawRecords_polyTime :
    ComputableInPolyTime (fun y : RawInst ↦ recordsVal y.2.2) encRaw (encList (encList encRat)) :=
  recordsVal_polyTime.comp (by polytime)

/-- The sample size of a raw input, in unary. -/
theorem rawN_polyTime : ComputableInPolyTime (fun y : RawInst ↦ nRecords y.2.2) encRaw encUnary :=
  nRecords_polyTime.comp (by polytime)

end SparseMean.TM
