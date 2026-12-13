import SparseMean.TM.WeightCert
import SparseMean.Assembly.AlgUtility
import SparseMean.TM.RecordDecode

/-!
# Polynomial-time certificates for the normalization and the sketch (`TM_PLAN.md`, §5)

## Normalization (`normRec`)

`normRec d ℓ₀ Rb z` (`SparseMean/Assembly/AlgPrivacy.lean`) is written with `List.ofFn` over
`Fin d` and the test `Rb < |t|`. The list form `normRecL` uses `List.range d` and the test
`Rb < t ∨ t < -Rb` (`overB_eq`), and `normRec_eq` says the two agree. Certificates:

* `normRec_polyTime`: `((d, ℓ₀, Rb), z) ↦ normRec d ℓ₀ Rb z`, with `d` and `ℓ₀` in unary, `Rb` in
  `encRat` and the record in `encList encIntBin`;
* `normRecQ_polyTime`: the same on an already scaled record (the output of `recordsVal`), with no
  `ℓ₀`: `normRec d ℓ₀ Rb z = normRecQ d Rb (z.map (· / 2^ℓ₀))` (`normRec_eq_normRecQ`), and on all
  records `map_normRecQ_scaledRecords`; `normRecsQ_polyTime` maps it over the records.

Output sizes: `length_normRec` (exactly `d`), `normRec_size`, `normRecQ_size`, `normRecsQ_size`.

## The record-shape test

`shapeOK x` (every record has length `d`) is `shapeL d` of the decoded records (`shapeOK_eq`),
`shapeL_polyTime` (`d` in binary).

## The sketch

`Parts.sketch` is abstract, and no concrete sketch function exists yet. The sign pattern read by
`signsOf m d l` (`AlgUtility.lean`) is certified in the list form `signRows m d l : List (List Bool)`
(`m` rows of `d` signs, row `i` the coins `d i, …, d i + d - 1`): `signsOf_eq`, `signRows_take`
(only the first `m d` coins are read), `signRows_polyTime` (`m, d` in unary). The rational form
`sketchRows m d l` is the identity pattern when `m = d` and the `±1` pattern otherwise; the matrix
of `sketchMap` is `sketchRows` divided by `1` resp. `√m` (`sketchMatrix_eq`). `sketchRows_polyTime`.
-/

open Turing.MultiTapeTM SparseMean.Bit SparseMean.Assembly

namespace SparseMean.TM

/-! ### Normalization -/

/-- The coordinates `z_j 2^{-ℓ₀}`, `j < d`, padded with `0`. -/
def scaleRec (d ℓ₀ : ℕ) (z : List ℤ) : List ℚ :=
  (List.range d).map fun j => ((z.getD j 0 : ℤ) : ℚ) / 2 ^ ℓ₀

/-- Some coordinate exceeds `Rb` in absolute value. -/
def overB (Rb : ℚ) (y : List ℚ) : Bool :=
  y.any fun t => decide (Rb < t) || decide (t < -Rb)

/-- The zero record of length `d` if some coordinate exceeds `Rb`. -/
def zeroOut (d : ℕ) (Rb : ℚ) (y : List ℚ) : List ℚ :=
  if overB Rb y then List.replicate d 0 else y

/-- `normRec`, on lists. -/
def normRecL (d ℓ₀ : ℕ) (Rb : ℚ) (z : List ℤ) : List ℚ := zeroOut d Rb (scaleRec d ℓ₀ z)

/-- `normRec` on an already scaled record. -/
def normRecQ (d : ℕ) (Rb : ℚ) (y : List ℚ) : List ℚ :=
  zeroOut d Rb ((List.range d).map fun j => y.getD j 0)

theorem overB_eq (Rb : ℚ) (y : List ℚ) : overB Rb y = y.any fun t => decide (Rb < |t|) := by
  unfold overB
  congr 1
  funext t
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq, lt_abs]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by linarith)

/-- **`normRec` on lists.** -/
theorem normRec_eq (d ℓ₀ : ℕ) (Rb : ℚ) (z : List ℤ) : normRec d ℓ₀ Rb z = normRecL d ℓ₀ Rb z := by
  have e : (List.ofFn fun j : Fin d => ((z.getD j 0 : ℤ) : ℚ) / 2 ^ ℓ₀) = scaleRec d ℓ₀ z :=
    MaxCut.TM.ofFn_val d (fun j => ((z.getD j 0 : ℤ) : ℚ) / 2 ^ ℓ₀)
  unfold normRec normRecL zeroOut
  rw [e, overB_eq]

theorem getD_map_scale (z : List ℤ) (ℓ₀ j : ℕ) :
    (z.map fun t : ℤ => (t : ℚ) / 2 ^ ℓ₀).getD j 0 = ((z.getD j 0 : ℤ) : ℚ) / 2 ^ ℓ₀ := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases z[j]? <;> simp

/-- **`normRec` on the scaled record.** -/
theorem normRec_eq_normRecQ (d ℓ₀ : ℕ) (Rb : ℚ) (z : List ℤ) :
    normRec d ℓ₀ Rb z = normRecQ d Rb (z.map fun t : ℤ => (t : ℚ) / 2 ^ ℓ₀) := by
  rw [normRec_eq, normRecL, normRecQ, scaleRec]
  congr 2
  funext j
  rw [getD_map_scale]

/-- On the decoded records (`RecordDecode.lean`). -/
theorem map_normRecQ_scaledRecords (d ℓ₀ : ℕ) (Rb : ℚ) (l : List (List ℤ)) :
    (scaledRecords ℓ₀ l).map (normRecQ d Rb) = l.map (normRec d ℓ₀ Rb) := by
  unfold scaledRecords
  rw [List.map_map]
  refine List.map_congr_left fun z _ => ?_
  exact (normRec_eq_normRecQ d ℓ₀ Rb z).symm

theorem length_zeroOut (d : ℕ) (Rb : ℚ) {y : List ℚ} (hy : y.length = d) :
    (zeroOut d Rb y).length = d := by
  unfold zeroOut
  split_ifs <;> simp [hy]

theorem length_normRecQ (d : ℕ) (Rb : ℚ) (y : List ℚ) : (normRecQ d Rb y).length = d :=
  length_zeroOut d Rb (by simp)

/-- The normalized record has length `d`. -/
theorem length_normRec (d ℓ₀ : ℕ) (Rb : ℚ) (z : List ℤ) : (normRec d ℓ₀ Rb z).length = d := by
  rw [normRec_eq_normRecQ]; exact length_normRecQ _ _ _

/-! #### Certificates -/

theorem overB_polyTime :
    ComputableInPolyTime (fun p : ℚ × List ℚ => overB p.1 p.2) (encPair encRat (encList encRat))
      encBool := by
  unfold overB
  exact ComputableInPolyTime.anyWithInput (ComputableInPolyTime.snd _ _) (by polytime)

@[fun_prop]
theorem overB_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℚ} {g : α → List ℚ}
    (hf : ComputableInPolyTime f input encRat) (hg : ComputableInPolyTime g input (encList encRat)) :
    ComputableInPolyTime (fun a => overB (f a) (g a)) input encBool :=
  overB_polyTime.comp (hf.prod hg)

theorem zeroOut_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℚ) × List ℚ => zeroOut p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encRat) (encList encRat)) (encList encRat) := by
  unfold zeroOut
  exact (overB_polyTime' (by polytime) (ComputableInPolyTime.snd _ _)).ite' (by polytime)
    (ComputableInPolyTime.snd _ _)

@[fun_prop]
theorem zeroOut_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {g : α → ℚ}
    {h : α → List ℚ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encRat) (hh : ComputableInPolyTime h input (encList encRat)) :
    ComputableInPolyTime (fun a => zeroOut (f a) (g a) (h a)) input (encList encRat) :=
  zeroOut_polyTime.comp ((hf.prod hg).prod hh)

theorem scaleRec_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℤ => scaleRec p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList encIntBin)) (encList encRat) := by
  unfold scaleRec
  polytime

@[fun_prop]
theorem scaleRec_polyTime' {α : Type} {input : α ↪ List Bool} {f g : α → ℕ} {h : α → List ℤ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input (encList encIntBin)) :
    ComputableInPolyTime (fun a => scaleRec (f a) (g a) (h a)) input (encList encRat) :=
  scaleRec_polyTime.comp ((hf.prod hg).prod hh)

/-- The arguments `((d, ℓ₀, Rb), z)`: `d, ℓ₀` in unary. -/
abbrev encNormArgs : (ℕ × ℕ × ℚ) × List ℤ ↪ List Bool :=
  encPair (encPair encUnary (encPair encUnary encRat)) (encList encIntBin)

theorem normRecL_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ × ℚ) × List ℤ => normRecL p.1.1 p.1.2.1 p.1.2.2 p.2)
      encNormArgs (encList encRat) := by
  unfold normRecL
  exact zeroOut_polyTime' (by polytime) (by polytime) (scaleRec_polyTime' (by polytime)
    (by polytime) (ComputableInPolyTime.snd _ _))

/-- **The normalization of one record**, `d` and `ℓ₀` in unary. -/
theorem normRec_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ × ℚ) × List ℤ => normRec p.1.1 p.1.2.1 p.1.2.2 p.2)
      encNormArgs (encList encRat) := by
  have e : (fun p : (ℕ × ℕ × ℚ) × List ℤ => normRec p.1.1 p.1.2.1 p.1.2.2 p.2) =
      fun p => normRecL p.1.1 p.1.2.1 p.1.2.2 p.2 := funext fun p => normRec_eq _ _ _ _
  rw [e]
  exact normRecL_polyTime

@[fun_prop]
theorem normRec_polyTime' {α : Type} {input : α ↪ List Bool} {f g : α → ℕ} {h : α → ℚ}
    {z : α → List ℤ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encUnary) (hh : ComputableInPolyTime h input encRat)
    (hz : ComputableInPolyTime z input (encList encIntBin)) :
    ComputableInPolyTime (fun a => normRec (f a) (g a) (h a) (z a)) input (encList encRat) :=
  normRec_polyTime.comp ((hf.prod (hg.prod hh)).prod hz)

/-- **The normalization of one scaled record**, `d` in unary. -/
theorem normRecQ_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℚ) × List ℚ => normRecQ p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encRat) (encList encRat)) (encList encRat) := by
  unfold normRecQ
  exact zeroOut_polyTime' (by polytime) (by polytime) (by polytime)

@[fun_prop]
theorem normRecQ_polyTime' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {g : α → ℚ}
    {h : α → List ℚ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encRat) (hh : ComputableInPolyTime h input (encList encRat)) :
    ComputableInPolyTime (fun a => normRecQ (f a) (g a) (h a)) input (encList encRat) :=
  normRecQ_polyTime.comp ((hf.prod hg).prod hh)

/-- **All scaled records normalized.** -/
theorem normRecsQ_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℚ) × List (List ℚ) => p.2.map (normRecQ p.1.1 p.1.2))
      (encPair (encPair encUnary encRat) (encList (encList encRat))) (encList (encList encRat)) := by
  polytime

/-! #### Output sizes -/

theorem normRec_size : PolyBounded (fun p => (encNormArgs p).length)
    (fun p : (ℕ × ℕ × ℚ) × List ℤ => (encList encRat (normRec p.1.1 p.1.2.1 p.1.2.2 p.2)).length) :=
  normRec_polyTime.polyBounded_length

theorem normRecQ_size :
    PolyBounded (fun p => (encPair (encPair encUnary encRat) (encList encRat) p).length)
      (fun p : (ℕ × ℚ) × List ℚ => (encList encRat (normRecQ p.1.1 p.1.2 p.2)).length) :=
  normRecQ_polyTime.polyBounded_length

theorem normRecsQ_size :
    PolyBounded (fun p => (encPair (encPair encUnary encRat) (encList (encList encRat)) p).length)
      (fun p : (ℕ × ℚ) × List (List ℚ) =>
        (encList (encList encRat) (p.2.map (normRecQ p.1.1 p.1.2))).length) :=
  normRecsQ_polyTime.polyBounded_length

/-! ### The record-shape test -/

/-- The record-shape test `shapeOK` on the decoded records. -/
def shapeL (d : ℕ) (recs : List (List ℚ)) : Bool := recs.all fun z => MaxCut.TM.natEqB z.length d

/-- **`shapeOK` on the decoded records** (`RecordDecode.lean`). -/
theorem shapeOK_eq (x : Inst) : shapeOK x = shapeL x.1.2.1 (scaledRecords x.2.1 x.2.2) := by
  unfold shapeOK shapeL scaledRecords MaxCut.TM.natEqB
  rw [List.all_map]
  congr 1
  funext z
  simp only [Function.comp_apply, List.length_map]
  by_cases h : z.length = x.1.2.1 <;> simp [h]

/-- **The record-shape test**, `d` in binary. -/
theorem shapeL_polyTime :
    ComputableInPolyTime (fun p : ℕ × List (List ℚ) => shapeL p.1 p.2)
      (encPair encNat (encList (encList encRat))) encBool := by
  unfold shapeL
  have ht : ComputableInPolyTime (fun q : ℕ × List ℚ => MaxCut.TM.natEqB q.2.length q.1)
      (encPair encNat (encList encRat)) encBool :=
    MaxCut.TM.natEqB_polyTime' (ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encRat).comp (ComputableInPolyTime.snd _ _)))
      (ComputableInPolyTime.fst _ _)
  exact ComputableInPolyTime.allWith ht (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)

/-! ### The sketch -/

/-- The sign pattern as `m` rows of `d` signs: entry `(i, j)` is the coin at `j + d i`. -/
def signRows (m d : ℕ) (r : List Bool) : List (List Bool) :=
  (List.range m).map fun i => (List.range d).map fun j => r.getD (j + d * i) false

/-- **The sign pattern on lists.** -/
theorem signsOf_eq (m d : ℕ) (r : List Bool) (i : Fin m) (j : Fin d) :
    signsOf m d r i j = ((signRows m d r).getD i []).getD j false := by
  have hi := i.isLt
  have hj := j.isLt
  simp [signsOf, signRows, List.getD_eq_getElem?_getD, hi, hj,
    finProdFinEquiv_apply_val]

theorem lt_mul_of_lt {m d i j : ℕ} (hi : i < m) (hj : j < d) : j + d * i < m * d := by
  have : d * i + d ≤ d * m := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
  rw [Nat.mul_comm m d]
  omega

/-- Only the first `m d` coins are read. -/
theorem signRows_take (m d : ℕ) (r : List Bool) : signRows m d (r.take (m * d)) = signRows m d r := by
  unfold signRows
  refine List.map_congr_left fun i hi => List.map_congr_left fun j hj => ?_
  have h := lt_mul_of_lt (List.mem_range.1 hi) (List.mem_range.1 hj)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, h, ite_true]

theorem length_signRows (m d : ℕ) (r : List Bool) : (signRows m d r).length = m := by
  simp [signRows]

theorem length_row_signRows (m d : ℕ) (r : List Bool) {row : List Bool}
    (h : row ∈ signRows m d r) : row.length = d := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
  simp

/-- **The sign pattern**, `m` and `d` in unary. -/
theorem signRows_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => signRows p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encBits) (encList (encList encBool)) := by
  unfold signRows
  polytime

/-- The rational pattern of the sketch: the identity pattern if `m = d`, the signs `±1` otherwise. -/
def sketchRows (m d : ℕ) (r : List Bool) : List (List ℚ) :=
  (List.range m).map fun i => (List.range d).map fun j =>
    if m = d then (if i = j then 1 else 0) else (if r.getD (j + d * i) false then 1 else -1)

theorem getD_sketchRows (m d : ℕ) (r : List Bool) (i : Fin m) (j : Fin d) :
    ((sketchRows m d r).getD i []).getD j 0 =
      if m = d then (if (i : ℕ) = j then 1 else 0) else (if signsOf m d r i j then 1 else -1) := by
  have hi := i.isLt
  have hj := j.isLt
  rw [signsOf_eq]
  simp [sketchRows, signRows, List.getD_eq_getElem?_getD, hi, hj]

/-- **The matrix of `sketchMap`** is `sketchRows` divided by `1` (`m = d`) or `√m`. -/
theorem sketchMatrix_eq (m d : ℕ) (r : List Bool) (i : Fin m) (j : Fin d) :
    (if m = d then idMatrix m d else signMatrix (signsOf m d r)) i j =
      ((((sketchRows m d r).getD i []).getD j 0 : ℚ) : ℝ) / (if m = d then 1 else Real.sqrt m) := by
  rw [getD_sketchRows]
  by_cases h : m = d
  · simp only [h, ite_true, idMatrix, div_one]
    split_ifs <;> simp
  · simp only [h, ite_false, signMatrix]
    split_ifs <;> simp

theorem sketchRows_take (m d : ℕ) (r : List Bool) :
    sketchRows m d (r.take (m * d)) = sketchRows m d r := by
  unfold sketchRows
  refine List.map_congr_left fun i hi => List.map_congr_left fun j hj => ?_
  have h := lt_mul_of_lt (List.mem_range.1 hi) (List.mem_range.1 hj)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, h, ite_true]

/-- **The rational sketch pattern**, `m` and `d` in unary. -/
theorem sketchRows_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => sketchRows p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encBits) (encList (encList encRat)) := by
  unfold sketchRows
  polytime

theorem signRows_size :
    PolyBounded (fun p => (encPair (encPair encUnary encUnary) encBits p).length)
      (fun p : (ℕ × ℕ) × List Bool => (encList (encList encBool) (signRows p.1.1 p.1.2 p.2)).length) :=
  signRows_polyTime.polyBounded_length

theorem sketchRows_size :
    PolyBounded (fun p => (encPair (encPair encUnary encUnary) encBits p).length)
      (fun p : (ℕ × ℕ) × List Bool => (encList (encList encRat) (sketchRows p.1.1 p.1.2 p.2)).length) :=
  sketchRows_polyTime.polyBounded_length

end SparseMean.TM
