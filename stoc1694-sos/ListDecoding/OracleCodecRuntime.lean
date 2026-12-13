module

public import ListDecoding.InputCodecRuntime
public import ListDecoding.LevelOracle
public import ListDecoding.OracleReplayRuntime
public import MaxCut.TM.Prim

/-!
# Bit complexity of the A.9 lattice output codec

The raw list version preserves the canonical lattice-word check and the exact rational
translation, with the same output convention for both ordinary and fallback words.
-/

@[expose] public section

open Turing.MultiTapeTM

namespace ListDecoding

/-- Translate a valid lattice word using a list representation of the rational center. -/
def translateHKMNList (d : ℕ) (mesh : ℚ) (center : List ℚ) (word : List Bool) :
    Option (List ℚ) :=
  let coords := (frames word).map decodeIntBin
  if coords.length = d ∧ encList encIntBin coords = word then
    some (coords.zipIdx.map fun (z, i) => center.getD i 0 + mesh * (z : ℚ))
  else none

/-- The list representation returns exactly the translation used in the sampler law. -/
theorem translateHKMNList_eq {d : ℕ} (mesh : ℚ) (center : QPoint d) (word : List Bool) :
    translateHKMNList d mesh (List.ofFn center) word =
      (translateHKMNWord mesh center word).map List.ofFn := by
  unfold translateHKMNList translateHKMNWord
  let coords := (frames word).map decodeIntBin
  change (if coords.length = d ∧ encList encIntBin coords = word then
    some (coords.zipIdx.map fun (z, i) => (List.ofFn center).getD i 0 + mesh * (z : ℚ))
    else none) =
    (if coords.length = d then
      if hkmnLatticeWord (fun i : Fin d => coords.getD i.val 0) = word then
        some (fun i : Fin d => center i + mesh * (coords.getD i.val 0 : ℚ))
      else none
    else none).map List.ofFn
  by_cases hd : coords.length = d
  · have hcoords :
        List.ofFn (fun i : Fin d => coords.getD i.val 0) = coords := by
      apply List.ext_getElem
      · simp [hd]
      · intro i hi hi'
        simp only [List.getElem_ofFn]
        exact List.getD_eq_getElem _ _ hi'
    have hcodec :
        hkmnLatticeWord (fun i : Fin d => coords.getD i.val 0) = encList encIntBin coords := by
      unfold hkmnLatticeWord
      rw [hcoords]
      rfl
    simp only [hd, true_and, ↓reduceIte, hcodec]
    by_cases hw : encList encIntBin coords = word
    · simp only [hw, ↓reduceIte, Option.map_some, Option.some.injEq]
      apply List.ext_getElem
      · simp only [List.length_map, List.length_zipIdx, List.length_ofFn, hd]
      · intro i hi hi'
        have hc : i < (List.ofFn center).length := by simpa using hi'
        simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.getElem_ofFn,
          List.getD_eq_getElem _ _ hc,
          List.getD_eq_getElem coords _ (by simpa only [hd] using (show i < d by simpa using hi'))]
    · simp [hw]
  · simp only [hd, false_and, ↓reduceIte, Option.map_none]

/-- Translate decoded lattice coordinates in polynomial time, preserving every validation check. -/
theorem translateHKMNList_polyTime :
    ComputableInPolyTime
      (fun p : ℕ × (ℚ × (List ℚ × List Bool)) =>
        translateHKMNList p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encNat (encPair encRat (encPair (encList encRat) encBits)))
      (encOption (encList encRat)) := by
  let input := encPair encNat (encPair encRat (encPair (encList encRat) encBits))
  let coords (p : ℕ × (ℚ × (List ℚ × List Bool))) := (frames p.2.2.2).map decodeIntBin
  have hword : ComputableInPolyTime (fun p : ℕ × (ℚ × (List ℚ × List Bool)) => p.2.2.2)
      input encBits := by dsimp [input]; fun_prop
  have hcoords : ComputableInPolyTime coords input (encList encIntBin) :=
    (ComputableInPolyTime.map computableInPolyTime_decodeIntBin).comp
      (computableInPolyTime_frames.comp hword)
  have hlen := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encIntBin).comp hcoords)
  have hdim : ComputableInPolyTime (fun p : ℕ × (ℚ × (List ℚ × List Bool)) => p.1)
      input encNat := by dsimp [input]; fun_prop
  have hroundtrip : ComputableInPolyTime (fun p => encList encIntBin (coords p)) input encBits :=
    hcoords.of_enc_eq (fun _ => rfl)
  have hcoordsIdx := (ComputableInPolyTime.zipIdx encIntBin).comp hcoords
  have htranslate : ComputableInPolyTime
      (fun p : (ℕ × (ℚ × (List ℚ × List Bool))) × (ℤ × ℕ) =>
        p.1.2.2.1.getD p.2.2 0 + p.1.2.1 * (p.2.1 : ℚ))
      (encPair input (encPair encIntBin encUnary)) encRat := by
    dsimp [input]
    polytime
  exact ComputableInPolyTime.ite_decide
    (ComputableInPolyTime.decide_and (hlen.decide_eq' hdim) (hroundtrip.decide_eq' hword))
    ((ComputableInPolyTime.optionSome (encList encRat)).comp
      (ComputableInPolyTime.mapWithInput hcoordsIdx htranslate))
    (ComputableInPolyTime.const none)

def hkmnPointDecoder : PartialDecoder (encList encRat) :=
  PartialDecoder.list
    (PartialDecoder.checked decodeHKMNRat decodeHKMNRat_encRat decodeHKMNRat_polyTime)

/-- Decode the exact rational point layout for the membership oracle, with its dimension check. -/
def decodeHKMNPointList (d : ℕ) (word : List Bool) : Option (List ℚ) :=
  (hkmnPointDecoder.decode word).filter fun xs => decide (xs.length = d)

private theorem decodeHKMNPointList_eq_some_iff (d : ℕ) (word : List Bool) (xs : List ℚ) :
    decodeHKMNPointList d word = some xs ↔ xs.length = d ∧ encList encRat xs = word := by
  constructor
  · intro h
    cases hc : hkmnPointDecoder.decode word with
    | none => simp [decodeHKMNPointList, hc] at h
    | some vs =>
      simp only [decodeHKMNPointList, hc, Option.filter] at h
      split at h
      · obtain rfl := Option.some.inj h
        exact ⟨of_decide_eq_true ‹decide (vs.length = d) = true›,
          (hkmnPointDecoder.decode_eq_some_iff _ _).mp hc⟩
      · contradiction
  · rintro ⟨h, rfl⟩
    simp [decodeHKMNPointList, hkmnPointDecoder.decode_enc, h, Option.filter]

private theorem decodeHKMNPoint_canonical {d : ℕ} {word : List Bool} {x : QPoint d}
    (h : decodeHKMNPoint d word = some x) : hkmnPointWord x = word := by
  unfold decodeHKMNPoint at h
  cases hc : (frames word).mapM decodeHKMNRat with
  | none => simp [hc] at h
  | some vs =>
    simp only [hc] at h
    change (if vs.length = d ∧ hkmnPointWord (fun i : Fin d => vs.getD i.val 0) = word then
      some (fun i : Fin d => vs.getD i.val 0) else none) = some x at h
    split at h
    · obtain rfl := Option.some.inj h
      exact (show vs.length = d ∧
        hkmnPointWord (fun i : Fin d => vs.getD i.val 0) = word from ‹_›).2
    · contradiction

/-- The raw point decoder preserves the behavior of the dependent oracle decoder on every word. -/
theorem decodeHKMNPointList_eq (d : ℕ) (word : List Bool) :
    decodeHKMNPointList d word = (decodeHKMNPoint d word).map List.ofFn := by
  cases hh : decodeHKMNPoint d word with
  | none =>
    cases hx : decodeHKMNPointList d word with
    | none => rfl
    | some xs =>
      obtain ⟨hlen, hw⟩ := (decodeHKMNPointList_eq_some_iff d word xs).mp hx
      let x : QPoint d := fun i => xs.getD i.val 0
      have heq : List.ofFn x = xs := by
        apply List.ext_getElem (by simp [hlen])
        intro i hi hi'
        simp only [List.getElem_ofFn, x]
        exact List.getD_eq_getElem _ _ hi'
      have hword : hkmnPointWord x = word := by
        unfold hkmnPointWord
        rw [heq]
        exact hw
      rw [← hword, decodeHKMNPoint_pointWord] at hh
      contradiction
  | some x =>
    exact (decodeHKMNPointList_eq_some_iff d word (List.ofFn x)).mpr
      ⟨List.length_ofFn, decodeHKMNPoint_canonical hh⟩

/-- The rational query decoder is polynomial, including rejection of malformed raw words. -/
theorem decodeHKMNPointList_polyTime :
    ComputableInPolyTime (fun p : ℕ × List Bool => decodeHKMNPointList p.1 p.2)
      (encPair encNat encBits) (encOption (encList encRat)) := by
  let pEnc := encPair encNat encBits
  let aEnc := encList encRat
  let enc := encPair pEnc aEnc
  have hp := hkmnPointDecoder.computable.comp (ComputableInPolyTime.snd encNat encBits)
  have hlist := ComputableInPolyTime.snd pEnc aEnc
  have hlength := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encRat).comp hlist)
  have hdim : ComputableInPolyTime (fun p : (ℕ × List Bool) × List ℚ => p.1.1) enc encNat := by
    dsimp [enc, pEnc, aEnc]; fun_prop
  have hkeep := ComputableInPolyTime.ite_decide (hlength.decide_eq' hdim)
    ((ComputableInPolyTime.optionSome aEnc).comp hlist) (ComputableInPolyTime.const none)
  refine (hp.optionElimWithInput (encC := encOption aEnc)
    (body := fun p xs => if xs.length = p.1 then some xs else none)
    (ComputableInPolyTime.const none) hkeep).of_enc_eq fun p => ?_
  unfold decodeHKMNPointList
  simp only [Function.comp_apply]
  cases hkmnPointDecoder.decode p.2 with
  | none => rfl
  | some xs => simp [Option.filter, aEnc]

/-- Read the translated rational vector for a decoded local query. -/
def translatedQuery (center localPoint : List ℚ) : List ℚ :=
  localPoint.zipIdx.map fun (value, i) => center.getD i 0 + value

theorem translatedQuery_eq {d : ℕ} (center localPoint : QPoint d) :
    translatedQuery (List.ofFn center) (List.ofFn localPoint) = List.ofFn (center + localPoint) := by
  unfold translatedQuery
  apply List.ext_getElem (by simp)
  intro i hi hi'
  have hcenter : i < (List.ofFn center).length := by simpa using hi'
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.getElem_ofFn,
    List.getD_eq_getElem _ _ hcenter, Pi.add_apply]

theorem translatedQuery_polyTime :
    ComputableInPolyTime (fun p : List ℚ × List ℚ => translatedQuery p.1 p.2)
      (encPair (encList encRat) (encList encRat)) (encList encRat) := by
  unfold translatedQuery
  apply ComputableInPolyTime.mapWithInput
  · exact (ComputableInPolyTime.zipIdx encRat).comp
      (ComputableInPolyTime.snd (encList encRat) (encList encRat))
  · polytime

/-- Evaluate one translated membership reply against list-form score estimation. -/
def levelOracleList (d : ℕ) (radius threshold : ℚ) (center : List ℚ)
    (estimate : List ℚ → ℚ) (word : List Bool) : Bool :=
  (decodeHKMNPointList d word).elim false fun localPoint =>
    let x := translatedQuery center localPoint
    if (x.map (fun y => y ^ 2)).sum ≤ radius ^ 2 then decide (estimate x ≤ threshold) else false

/-- The read, translation, radius test and membership bit are the original oracle computation. -/
theorem levelOracleList_eq {d : ℕ} (radius threshold : ℚ) (center : QPoint d)
    (estimate : QPoint d → ℚ) (estimateList : List ℚ → ℚ)
    (he : ∀ x, estimateList (List.ofFn x) = estimate x) (word : List Bool) :
    levelOracleList d radius threshold (List.ofFn center) estimateList word =
      levelOracle radius threshold center estimate word := by
  unfold levelOracleList levelOracle
  rw [decodeHKMNPointList_eq]
  cases h : decodeHKMNPoint d word with
  | none => rfl
  | some localPoint =>
    simp only [Option.map_some, Option.elim_some, translatedQuery_eq, he, List.map_ofFn,
      List.sum_ofFn, Function.comp_apply]
    rfl

/-- Compile a translated query handler whose score estimator has a joint input/query bound. -/
theorem levelOracleList_polyTime {A : Type} {encA : A ↪ List Bool}
    {d : A → ℕ} {radius threshold : A → ℚ} {center : A → List ℚ}
    {estimate : A → List ℚ → ℚ} {word : A → List Bool}
    (hd : ComputableInPolyTime d encA encNat)
    (hradius : ComputableInPolyTime radius encA encRat)
    (hthreshold : ComputableInPolyTime threshold encA encRat)
    (hcenter : ComputableInPolyTime center encA (encList encRat))
    (hestimate : ComputableInPolyTime (fun p : A × List ℚ => estimate p.1 p.2)
      (encPair encA (encList encRat)) encRat)
    (hword : ComputableInPolyTime word encA encBits) :
    ComputableInPolyTime
      (fun a => levelOracleList (d a) (radius a) (threshold a) (center a) (estimate a) (word a))
      encA encBool := by
  unfold levelOracleList
  apply ComputableInPolyTime.optionElimWithInput
    (decodeHKMNPointList_polyTime.comp (hd.prod hword)) (ComputableInPolyTime.const false)
  let enc := encPair encA (encList encRat)
  let fst := ComputableInPolyTime.fst encA (encList encRat)
  have hr : ComputableInPolyTime (fun p : A × List ℚ => radius p.1) enc encRat := hradius.comp fst
  have ht : ComputableInPolyTime (fun p : A × List ℚ => threshold p.1) enc encRat :=
    hthreshold.comp fst
  have hx : ComputableInPolyTime (fun p : A × List ℚ => translatedQuery (center p.1) p.2)
      enc (encList encRat) :=
    translatedQuery_polyTime.comp
      ((hcenter.comp fst).prod (ComputableInPolyTime.snd encA (encList encRat)))
  have he : ComputableInPolyTime
      (fun p : A × List ℚ => estimate p.1 (translatedQuery (center p.1) p.2)) enc encRat :=
    hestimate.comp (fst.prod hx)
  polytime

end ListDecoding
