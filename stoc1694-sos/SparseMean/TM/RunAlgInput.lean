import SparseMean.TM.RunAlgCore

/-! # Native input handling for the sparse mean algorithm

The binary dimension, sparsity, and precision fields are converted to unary only up to the
length of the record word. A valid, correctly shaped input has a nonempty record with a
coordinate, and that coordinate alone contains all the fractional digits. Thus none of
the caps changes an input on which the algorithm executes its core.
-/

open Turing.MultiTapeTM SparseMean.Assembly SparseMean.Bit

namespace SparseMean.TM

/-- A raw instance and the supplied fair-coin tape. -/
abbrev RawRun := RawInst × List Bool

abbrev encRawRun : RawRun ↪ List Bool := encPair encRaw encBits

/-- Check both public validity and record shape. -/
def guardW (T : Tune) (a : RawRun) : Bool :=
  validInB T a.1.1 (nRecords a.1.2.2) && shapeL a.1.1.2.1 (recordsVal a.1.2.2)

theorem guardW_toRaw (T : Tune) (x : Inst) (r : List Bool) :
    guardW T (toRaw x, r) = (validInB T x.1 x.2.2.length && shapeOK x) := by
  unfold guardW
  rw [nRecords_toRaw, recordsVal_toRaw, shapeOK_eq]
  rfl

set_option maxHeartbeats 1200000 in
theorem guardW_polyTime (T : Tune) :
    ComputableInPolyTime (guardW T) encRawRun encBool := by
  have hx : ComputableInPolyTime (fun a : RawRun => a.1) encRawRun encRaw :=
    ComputableInPolyTime.fst encRaw encBits
  have hp : ComputableInPolyTime (fun a : RawRun => a.1.1) encRawRun encParams' := by
    rw [← encParams_eq]
    exact (ComputableInPolyTime.fst encParams (encPair encNat encBits)).comp hx
  have hn := rawN_polyTime.comp hx
  have hd : ComputableInPolyTime (fun a : RawRun => a.1.1.2.1) encRawRun encNat := hp.snd'.fst'
  have hVArgs : ComputableInPolyTime (fun a : RawRun => (a.1.1, nRecords a.1.2.2))
      encRawRun (encPair encParams' encUnary) := hp.prod hn
  have hv := (validInB_polyTime T).comp hVArgs
  have hSArgs : ComputableInPolyTime (fun a : RawRun => (a.1.1.2.1, recordsVal a.1.2.2))
      encRawRun (encPair encNat (encList (encList encRat))) :=
    hd.prod (rawRecords_polyTime.comp hx)
  have hs := shapeL_polyTime.comp hSArgs
  exact ComputableInPolyTime.bool_and' hv hs

private theorem encList_length_head_le {A : Type} (enc : A ↪ List Bool) (a : A) (as : List A) :
    (enc a).length ≤ (encList enc (a :: as)).length := by
  rw [length_encList]
  simp only [List.map_cons, List.sum_cons]
  omega

/-- The number of records is at most the length of their encoding. -/
theorem records_length_le_bits (x : Inst) : x.2.2.length ≤ (recordBits x.2.1 x.2.2).length := by
  unfold recordBits
  rw [stmt_encList_eq]
  exact length_le_length_encList _ _

/-- For a valid, correctly shaped instance the record payload pays for all unary header fields. -/
theorem recordBits_header_bounds {T : Tune} {x : Inst}
    (hv : ValidIn T x.1 x.2.2.length) (hshape : shapeOK x = true) :
    x.1.1 ≤ (recordBits x.2.1 x.2.2).length ∧
      x.1.2.1 ≤ (recordBits x.2.1 x.2.2).length ∧
      x.2.1 ≤ (recordBits x.2.1 x.2.2).length := by
  rcases x with ⟨p, ell, records⟩
  obtain ⟨_, hkd, hd, _, _, _, _, _, _, _, hn, _, _, _, _⟩ := hv
  cases records with
  | nil => simp at hn
  | cons row rest =>
    have hrow : row.length = p.2.1 := by
      simpa [shapeOK] using (List.all_eq_true.mp hshape) row (List.mem_cons_self)
    have hbits :
        (Encoding.encList (encCoord ell) row).length ≤ (recordBits ell (row :: rest)).length := by
      unfold recordBits
      rw [stmt_encList_eq]
      exact encList_length_head_le _ _ _
    have hdim : p.2.1 ≤ (recordBits ell (row :: rest)).length := by
      rw [← hrow]
      exact (by rw [stmt_encList_eq]; exact length_le_length_encList _ _ :
        row.length ≤ (Encoding.encList (encCoord ell) row).length).trans hbits
    refine ⟨hkd.trans hdim, hdim, ?_⟩
    cases row with
    | nil =>
      change 2 ≤ p.2.1 at hd
      simp only [List.length_nil] at hrow
      omega
    | cons z zs =>
      have he : ell ≤ (encCoord ell z).length := by
        change ell ≤ (encCoordFun ell z).length
        simp only [encCoordFun, List.length_cons, List.length_append, List.length_ofFn]
        omega
      have hz : (encCoord ell z).length ≤ (Encoding.encList (encCoord ell) (z :: zs)).length := by
        rw [stmt_encList_eq]
        exact encList_length_head_le _ _ _
      exact he.trans (hz.trans hbits)

/-- Translate a raw input to the exact core input, capping potentially large unary fields. -/
def wOf (T : Tune) (a : RawRun) : WIn :=
  let payload := a.1.2.2
  let k := min a.1.1.1 payload.length
  let d := min a.1.1.2.1 payload.length
  let ell := min a.1.2.1 payload.length
  let c := mkCstT T ((k, d, ell, nRecords payload), a.1.1.2.2)
  ((c, (recordsVal payload).map (normRecQ d c.Rb)), a.2)

theorem wOf_toRaw (T : Tune) (x : Inst) (r : List Bool)
    (hv : ValidIn T x.1 x.2.2.length) (hs : shapeOK x = true) :
    wOf T (toRaw x, r) =
      let c := cstOf T x.1 x.2.1 x.2.2.length
      ((c, x.2.2.map (normRec x.1.2.1 x.2.1 c.Rb)), r) := by
  obtain ⟨hk, hd, he⟩ := recordBits_header_bounds hv hs
  unfold wOf
  simp only [toRaw, min_eq_left hk, min_eq_left hd, min_eq_left he,
    nRecords_recordBits, recordsVal_recordBits, map_normRecQ_scaledRecords, mkCstT, cstOf]

theorem wOf_polyTime (T : Tune) : ComputableInPolyTime (wOf T) encRawRun encWIn := by
  have hx : ComputableInPolyTime (fun a : RawRun => a.1) encRawRun encRaw :=
    ComputableInPolyTime.fst encRaw encBits
  have hp : ComputableInPolyTime (fun a : RawRun => a.1.1) encRawRun encParams' := by
    rw [← encParams_eq]
    exact (ComputableInPolyTime.fst encParams (encPair encNat encBits)).comp hx
  have hRight := (ComputableInPolyTime.snd encParams (encPair encNat encBits)).comp hx
  have hPayload := hRight.snd'
  have hLength := ComputableInPolyTime.length_bits.comp hPayload
  have hK : ComputableInPolyTime (fun a : RawRun => min a.1.1.1 a.1.2.2.length) encRawRun encUnary := by
    have h := ComputableInPolyTime.binary_min_unary' hLength hp.fst'
    refine h.of_enc_eq fun a => congrArg encUnary (min_comm _ _)
  have hD : ComputableInPolyTime (fun a : RawRun => min a.1.1.2.1 a.1.2.2.length) encRawRun encUnary := by
    have h := ComputableInPolyTime.binary_min_unary' hLength hp.snd'.fst'
    refine h.of_enc_eq fun a => congrArg encUnary (min_comm _ _)
  have hEll : ComputableInPolyTime (fun a : RawRun => min a.1.2.1 a.1.2.2.length) encRawRun encUnary := by
    have h := ComputableInPolyTime.binary_min_unary' hLength hRight.fst'
    refine h.of_enc_eq fun a => congrArg encUnary (min_comm _ _)
  have hN := rawN_polyTime.comp hx
  have hc := (mkCstT_polyTime T).comp ((hK.prod (hD.prod (hEll.prod hN))).prod hp.snd'.snd')
  have hy := normRecsQ_polyTime.comp ((hD.prod (Cst.Rb_polyTime' hc)).prod (rawRecords_polyTime.comp hx))
  exact (hc.prod hy).prod (ComputableInPolyTime.snd encRaw encBits)

/-- The native radius caps preserve both stages on the tuned valid parameter domain. -/
theorem coreOK_cstOf_of_valid {T : Tune} {p : Params} {ell n : ℕ}
    (hc : T.c ≤ 1 / 12) (hv : ValidIn T p n) : CoreOK T (cstOf T p ell n) := by
  obtain ⟨_, _, _, hε, he1, _, _, ha, ha1, _, _, _, _, _, _⟩ := hv
  have hα4 : p.2.2.2.2.1 ≤ 1 / 4 := ha1.trans (by linarith)
  have hc0 : 0 ≤ T.c := ha.le.trans ha1
  have hs := (sqrtLogQ_sq_bounds ha hα4).2.2
  have hsQ : (1 / 2 : ℚ) ≤ sqrtLogQ p.2.2.2.2.1 := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact hs
  have hEta : 0 ≤ etaQ T.c p.2.2.2.2.1 := by unfold etaQ; positivity
  have hEta' : etaQ T.c p.2.2.2.2.1 ≤ 2 * (⌈T.c⌉₊ : ℚ) ^ 2 := by
    unfold etaQ
    apply (div_le_iff₀ (show 0 < sqrtLogQ p.2.2.2.2.1 by linarith)).2
    have hceil : T.c ≤ (⌈T.c⌉₊ : ℚ) := Nat.le_ceil _
    have hnum := mul_le_mul hceil (ha1.trans hceil) ha.le
      (by positivity : (0 : ℚ) ≤ (⌈T.c⌉₊ : ℚ))
    have hs' := mul_le_mul_of_nonneg_left hsQ
      (show 0 ≤ 2 * (⌈T.c⌉₊ : ℚ) ^ 2 by positivity)
    nlinarith only [hnum, hs']
  refine ⟨?_, ?_, ?_⟩
  · change p.2.2.2.1 / 18 ≤ 8
    linarith
  · unfold redQ
    change ⌈2 * (p.2.2.2.1 / 32)⌉₊ + 1 ≤ 4
    have hceil : ⌈2 * (p.2.2.2.1 / 32)⌉₊ ≤ 1 := by
      apply Nat.ceil_le.2
      norm_num
      linarith
    omega
  · unfold Lf levelsQ thrf KL
    change 8 * n + 8 * ⌈|2 * etaQ T.c p.2.2.2.2.1 * (n : ℚ)|⌉₊ ≤ _
    rw [abs_of_nonneg (by positivity)]
    have hceil : ⌈2 * etaQ T.c p.2.2.2.2.1 * (n : ℚ)⌉₊ ≤ 4 * ⌈T.c⌉₊ ^ 2 * n := by
      apply Nat.ceil_le.2
      push_cast
      calc
        _ ≤ (2 * (2 * (⌈T.c⌉₊ : ℚ) ^ 2)) * (n : ℚ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEta' (by norm_num)) (by positivity)
        _ = _ := by ring
    calc
      _ ≤ 8 * n + 8 * (4 * ⌈T.c⌉₊ ^ 2 * n) := by gcongr
      _ = (8 + 32 * ⌈T.c⌉₊ ^ 2) * n := by ring
      _ ≤ _ := Nat.le_add_right _ _

end SparseMean.TM
