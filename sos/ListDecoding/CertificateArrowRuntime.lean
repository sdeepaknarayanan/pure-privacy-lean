module

public import ListDecoding.CertificateRowsRuntime

/-! Exact matrices for spread, radius, and sketched certificate rows. -/

@[expose] public section

open Turing.MultiTapeTM MaxCut.TM SoS.Solver

set_option maxHeartbeats 1500000

namespace ListDecoding

abbrev AffineScalarRows := ℚ × List ℚ

abbrev encAffineScalarRows : AffineScalarRows ↪ List Bool := encPair encRat (encList encRat)

def affineScalarRows {n : ℕ} (p : AffineScalar n) : AffineScalarRows :=
  (p.constant, List.ofFn p.linear)

def rawAffineRows (n : ℕ) (p : RawPoly) (M : List (List ℕ)) : AffineScalarRows :=
  (Poly.coeff n p (List.replicate n 0), M.map (Poly.coeff n p))

theorem rawAffineRows_eq (n D : ℕ) (p : RawPoly) :
    rawAffineRows n p (momentExponents n D) = affineScalarRows (rawAffine n D p) := by
  unfold rawAffineRows affineScalarRows rawAffine
  congr 1
  apply List.ext_getElem
  · simp [momentDimension]
  · intro i h h'
    simp

theorem rawAffineRows_polyTime {A : Type} {encA : A ↪ List Bool}
    {n : A → ℕ} {p : A → RawPoly} {M : A → List (List ℕ)}
    (hn : ComputableInPolyTime n encA encUnary) (hp : ComputableInPolyTime p encA encRP)
    (hM : ComputableInPolyTime M encA encCertificateExponents) :
    ComputableInPolyTime (fun x => rawAffineRows (n x) (p x) (M x)) encA encAffineScalarRows := by
  let a := ComputableInPolyTime.fst encA (encList encNat)
  let r := ComputableInPolyTime.snd encA (encList encNat)
  exact (Poly.coeff' hn hp (ComputableInPolyTime.replicate hn (ComputableInPolyTime.const 0))).prod
    (ComputableInPolyTime.mapWithInput hM (Poly.coeff' (hn.comp a) (hp.comp a) r))

def arrowEntry (head body : ℚ) (coordinates : List AffineScalarRows) (i j : ℕ) : AffineScalarRows :=
  if i = 0 then
    if j = 0 then (head, []) else coordinates.getD (j - 1) (0, [])
  else if j = 0 then coordinates.getD (i - 1) (0, [])
  else (if i = j then body else 0, [])

def arrowRows (moments : ℕ) (head body : ℚ) (coordinates : List AffineScalarRows) : AffineBlockRows :=
  let I := List.range (coordinates.length + 1)
  let matrix f := I.map fun i => I.map fun j => f (arrowEntry head body coordinates i j)
  (coordinates.length + 1, matrix Prod.fst,
    (List.range moments).map fun r => matrix fun row => row.2.getD r 0)

private theorem arrowEntry_eq {n q : ℕ} (head body : ℚ) (p : Fin q → AffineScalar n)
    (i j : Fin (q + 1)) : let a := arrowEntry head body (List.ofFn fun r => affineScalarRows (p r)) i j
    a.1 = (arrowBlock head body p).constant i j ∧
      ∀ r : Fin n, a.2.getD r 0 = (arrowBlock head body p).linear r i j := by
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp [arrowEntry, arrowBlock]
    | succ j =>
      simp [arrowEntry, arrowBlock, Fin.val_succ, affineScalarRows]
  | succ i =>
    induction j using Fin.cases with
    | zero =>
      simp [arrowEntry, arrowBlock, Fin.val_succ, affineScalarRows]
    | succ j =>
      simp [arrowEntry, arrowBlock, Fin.val_succ, Fin.ext_iff]

theorem arrowRows_eq {n q : ℕ} (head body : ℚ) (p : Fin q → AffineScalar n) :
    arrowRows n head body (List.ofFn fun i => affineScalarRows (p i)) =
      affineBlockRows (⟨q + 1, arrowBlock head body p⟩ : SizedBlock n) := by
  unfold arrowRows affineBlockRows
  simp only [List.ofFn_eq_map, List.length_map, List.length_finRange]
  rw [← map_finRange]
  congr 2
  · apply List.map_congr_left
    intro i hi
    rw [← map_finRange]
    apply List.map_congr_left
    intro j hj
    simpa only [List.ofFn_eq_map] using (arrowEntry_eq head body p i j).1
  · rw [← map_finRange]
    apply List.map_congr_left
    intro r hr
    rw [← map_finRange]
    apply List.map_congr_left
    intro i hi
    rw [← map_finRange]
    apply List.map_congr_left
    intro j hj
    simpa only [List.ofFn_eq_map] using (arrowEntry_eq head body p i j).2 r

theorem arrowEntry_polyTime {A : Type} {encA : A ↪ List Bool}
    {head body : A → ℚ} {coords : A → List AffineScalarRows} {i j : A → ℕ}
    (hh : ComputableInPolyTime head encA encRat) (hb : ComputableInPolyTime body encA encRat)
    (hc : ComputableInPolyTime coords encA (encList encAffineScalarRows))
    (hi : ComputableInPolyTime i encA encUnary) (hj : ComputableInPolyTime j encA encUnary) :
    ComputableInPolyTime (fun x => arrowEntry (head x) (body x) (coords x) (i x) (j x))
      encA encAffineScalarRows := by
  have hz := ComputableInPolyTime.const (encIn := encA) (encOut := encUnary) 0
  have ht := ComputableInPolyTime.decide_eq' hi hz
  have hu := ComputableInPolyTime.decide_eq' hj hz
  have hGet {i : A → ℕ} (hi : ComputableInPolyTime i encA encUnary) :
      ComputableInPolyTime (fun x => (coords x).getD (i x - 1) (0, [])) encA encAffineScalarRows :=
    (ComputableInPolyTime.listGetD (encA := encAffineScalarRows)
      (encL := encList encAffineScalarRows) (0, [])).comp
      (hc.prod (ComputableInPolyTime.unary_sub' hi (ComputableInPolyTime.const 1)))
  have hnil := ComputableInPolyTime.const (encIn := encA) (encOut := encList encRat) []
  exact (ComputableInPolyTime.ite ht
    (ComputableInPolyTime.ite hu (hh.prod hnil) (hGet hj))
    (ComputableInPolyTime.ite hu (hGet hi)
      ((ComputableInPolyTime.ite (ComputableInPolyTime.decide_eq' hi hj) hb
        (ComputableInPolyTime.const 0)).prod hnil))).of_enc_eq fun x => by
          simp only [arrowEntry, decide_eq_true_eq]

theorem arrowRows_polyTime {A : Type} {encA : A ↪ List Bool}
    {moments : A → ℕ} {head body : A → ℚ} {coords : A → List AffineScalarRows}
    (hm : ComputableInPolyTime moments encA encUnary)
    (hh : ComputableInPolyTime head encA encRat) (hb : ComputableInPolyTime body encA encRat)
    (hc : ComputableInPolyTime coords encA (encList encAffineScalarRows)) :
    ComputableInPolyTime (fun x => arrowRows (moments x) (head x) (body x) (coords x))
      encA encAffineBlockRows := by
  let I (x : A) := List.range ((coords x).length + 1)
  have hWidth := ComputableInPolyTime.unary_add'
    ((ComputableInPolyTime.length_list encAffineScalarRows).comp hc) (ComputableInPolyTime.const 1)
  have hI : ComputableInPolyTime I encA (encList encUnary) := ComputableInPolyTime.range.comp hWidth
  have matrix {U : Type} {encU : U ↪ List Bool} {read : U → A} {f : U → AffineScalarRows → ℚ}
      (hRead : ComputableInPolyTime read encU encA)
      (hf : ComputableInPolyTime (fun x : U × AffineScalarRows => f x.1 x.2)
        (encPair encU encAffineScalarRows) encRat) :
      ComputableInPolyTime (fun x => (I (read x)).map fun i => (I (read x)).map fun j =>
        f x (arrowEntry (head (read x)) (body (read x)) (coords (read x)) i j)) encU encOutput := by
    refine ComputableInPolyTime.mapWithInput (hI.comp hRead)
      (ComputableInPolyTime.mapWithInput
        (hI.comp (hRead.comp (ComputableInPolyTime.fst encU encUnary))) ?_)
    let row := ComputableInPolyTime.fst (encPair encU encUnary) encUnary
    let a := (ComputableInPolyTime.fst encU encUnary).comp row
    let i := (ComputableInPolyTime.snd encU encUnary).comp row
    let j := ComputableInPolyTime.snd (encPair encU encUnary) encUnary
    let v := hRead.comp a
    exact hf.comp (a.prod (arrowEntry_polyTime (hh.comp v) (hb.comp v) (hc.comp v) i j))
  refine hWidth.prod ((matrix (read := id) ComputableInPolyTime.id'
    (ComputableInPolyTime.snd encA encAffineScalarRows).fst').prod ?_)
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hm)
    (matrix (read := Prod.fst) (f := fun x row => row.2.getD x.2 0)
      (ComputableInPolyTime.fst encA encUnary) ?_)
  let e := encPair encA encUnary
  exact (ComputableInPolyTime.listGetD (encA := encRat) (encL := encList encRat) 0).comp
    ((ComputableInPolyTime.snd e encAffineScalarRows).snd'.prod
      (ComputableInPolyTime.fst e encAffineScalarRows).snd')

end ListDecoding
