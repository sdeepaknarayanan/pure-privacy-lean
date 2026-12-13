module

public import ListDecoding.RawSelectionRuntime
public import ListDecoding.CertificateArrowRuntime

/-! Exact generation of the solver inputs from the certificate rows. -/

@[expose] public section

open Turing.MultiTapeTM MaxCut.TM SoS.Solver

set_option maxHeartbeats 2000000

namespace ListDecoding

def rawSketchPacked (a : RawCertificate.Layout) (Z : ℕ → ℕ → ℕ → ℚ) (r : ℕ) : RawPoly :=
  (List.range a.dimension).flatMap fun i => (List.range a.dimension).flatMap fun j =>
    RawCertificate.scale (Z r i j) (RawCertificate.mul a.size
      (RawCertificate.indeterminate a.size (a.mean i))
      (RawCertificate.indeterminate a.size (a.mean j)))

theorem rawSketchPacked_eq {q : ℕ} (a : RawCertificate.Layout)
    (Z : Fin q → ℕ → ℕ → ℚ) (Zread : ℕ → ℕ → ℕ → ℚ)
    (hZ : ∀ (r : Fin q) i j, Zread r i j = Z r i j) (r : Fin q) :
    rawSketchPacked a Zread r = rawSketch a Z r := by
  simp only [rawSketchPacked, rawSketch, hZ]

theorem rawSketchPacked_polyTime {A : Type} {encA : A ↪ List Bool}
    {a : A → RawCertificate.Layout} {Z : A → ℕ → ℕ → ℕ → ℚ}
    (hn : ComputableInPolyTime (fun x => (a x).records) encA encUnary)
    (hd : ComputableInPolyTime (fun x => (a x).dimension) encA encUnary)
    (hs : ComputableInPolyTime (fun x => (a x).size) encA encUnary)
    (hZ : ComputableInPolyTime (fun x : ((A × ℕ) × ℕ) × ℕ => Z x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encPair (encPair (encPair encA encUnary) encUnary) encUnary) encRat) :
    ComputableInPolyTime (fun x : A × ℕ => rawSketchPacked (a x.1) (Z x.1) x.2)
      (encPair encA encUnary) encRP := by
  unfold rawSketchPacked RawCertificate.Layout.mean
  let e := encPair encA encUnary
  let e' := encPair e encUnary
  let f := ComputableInPolyTime.fst encA encUnary
  let f' := ComputableInPolyTime.fst e encUnary
  let f'' := ComputableInPolyTime.fst e' encUnary
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp (hd.comp f))
    (ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp (hd.comp (f.comp f'))) ?_)
  let read := f.comp (f'.comp f'')
  have hn' := hn.comp read
  have hd' := hd.comp read
  have hs' := hs.comp read
  let i := (ComputableInPolyTime.snd e encUnary).comp f''
  let j := ComputableInPolyTime.snd e' encUnary
  have hBase := ComputableInPolyTime.unary_add' hn' (ComputableInPolyTime.unary_mul' hn' hd')
  exact RawCertificate.scale_polyTime hZ (RawCertificate.mul_polyTime hs'
    (RawCertificate.indeterminate_polyTime hs' (ComputableInPolyTime.unary_add' hBase i))
    (RawCertificate.indeterminate_polyTime hs' (ComputableInPolyTime.unary_add' hBase j)))

theorem sketchAffineRows_polyTime {A : Type} {encA : A ↪ List Bool}
    {p : A → CertificateProgramParams} {q : A → ℕ} {Z : (a : A) → Fin (q a) → ℕ → ℕ → ℚ}
    {Zread : A → ℕ → ℕ → ℕ → ℚ}
    (hq : ComputableInPolyTime q encA encUnary)
    (hn : ComputableInPolyTime (fun x => (p x).layout.records) encA encUnary)
    (hd : ComputableInPolyTime (fun x => (p x).layout.dimension) encA encUnary)
    (hs : ComputableInPolyTime (fun x => (p x).layout.size) encA encUnary)
    (hMom : ComputableInPolyTime (fun x => momentExponents (p x).layout.size (p x).degree)
      encA encCertificateExponents)
    (hRead : ComputableInPolyTime (fun x : ((A × ℕ) × ℕ) × ℕ => Zread x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encPair (encPair (encPair encA encUnary) encUnary) encUnary) encRat)
    (hZ : ∀ x (r : Fin (q x)) i j, Zread x r i j = Z x r i j) :
    ComputableInPolyTime (fun x => List.ofFn fun r : Fin (q x) =>
      affineScalarRows (rawAffine (p x).layout.size (p x).degree (rawSketch (p x).layout (Z x) r)))
      encA (encList encAffineScalarRows) := by
  let f := ComputableInPolyTime.fst encA encUnary
  have hAffine : ComputableInPolyTime (fun x : A × ℕ =>
      rawAffineRows (p x.1).layout.size (rawSketchPacked (p x.1).layout (Zread x.1) x.2)
        (momentExponents (p x.1).layout.size (p x.1).degree)) (encPair encA encUnary) encAffineScalarRows :=
    rawAffineRows_polyTime (hs.comp f)
      (rawSketchPacked_polyTime (a := fun x => (p x).layout) (Z := Zread) hn hd hs hRead) (hMom.comp f)
  refine (ComputableInPolyTime.mapWithInput (f := fun x i =>
    rawAffineRows (p x).layout.size (rawSketchPacked (p x).layout (Zread x) i)
      (momentExponents (p x).layout.size (p x).degree))
    (ComputableInPolyTime.range.comp hq) hAffine).of_enc_eq fun x => ?_
  apply congrArg (encList encAffineScalarRows)
  simp only [List.ofFn_eq_map, Function.comp_apply]
  rw [← map_finRange]
  apply List.map_congr_left
  intro r hr
  exact ((rawAffineRows_eq (p x).layout.size (p x).degree
    (rawSketch (p x).layout (Z x) r)).symm.trans
      (congrArg (fun w => rawAffineRows (p x).layout.size w
        (momentExponents (p x).layout.size (p x).degree))
        (rawSketchPacked_eq (p x).layout (Z x) (Zread x) (hZ x) r).symm))

theorem spreadAffineRows_polyTime {A : Type} {encA : A ↪ List Bool} {p : A → CertificateProgramParams}
    (hn : ComputableInPolyTime (fun x => (p x).layout.records) encA encUnary)
    (hs : ComputableInPolyTime (fun x => (p x).layout.size) encA encUnary)
    (hMom : ComputableInPolyTime (fun x => momentExponents (p x).layout.size (p x).degree)
      encA encCertificateExponents) :
    ComputableInPolyTime (fun x => List.ofFn fun i : Fin (p x).layout.records =>
      affineScalarRows (rawAffine (p x).layout.size (p x).degree
        (RawCertificate.indeterminate (p x).layout.size i)))
      encA (encList encAffineScalarRows) := by
  let f := ComputableInPolyTime.fst encA encUnary
  let i := ComputableInPolyTime.snd encA encUnary
  have hAffine : ComputableInPolyTime (fun x : A × ℕ =>
      rawAffineRows (p x.1).layout.size (RawCertificate.indeterminate (p x.1).layout.size x.2)
        (momentExponents (p x.1).layout.size (p x.1).degree)) (encPair encA encUnary) encAffineScalarRows :=
    rawAffineRows_polyTime (hs.comp f) (RawCertificate.indeterminate_polyTime (hs.comp f) i) (hMom.comp f)
  refine (ComputableInPolyTime.mapWithInput (f := fun x i =>
    rawAffineRows (p x).layout.size (RawCertificate.indeterminate (p x).layout.size i)
      (momentExponents (p x).layout.size (p x).degree))
    (ComputableInPolyTime.range.comp hn) hAffine).of_enc_eq fun x => ?_
  apply congrArg (encList encAffineScalarRows)
  simp only [List.ofFn_eq_map, Function.comp_apply]
  rw [← map_finRange]
  apply List.map_congr_left
  intro r hr
  exact (rawAffineRows_eq _ _ _).symm

theorem unitAffineRows_polyTime {A : Type} {encA : A ↪ List Bool} {n : A → ℕ}
    (hn : ComputableInPolyTime n encA encUnary) :
    ComputableInPolyTime (fun x => List.ofFn fun i : Fin (n x + 1) => affineScalarRows
      (Fin.cases (⟨1, 0⟩ : AffineScalar (n x))
        (fun r : Fin (n x) => ⟨0, fun j => if r = j then 1 else 0⟩) i))
      encA (encList encAffineScalarRows) := by
  let I (x : A) := List.range (n x)
  let read := ComputableInPolyTime.fst encA encUnary
  let rwrd := ComputableInPolyTime.fst (encPair encA encUnary) encUnary
  let i := (ComputableInPolyTime.snd encA encUnary).comp rwrd
  let j := ComputableInPolyTime.snd (encPair encA encUnary) encUnary
  have hI : ComputableInPolyTime I encA (encList encUnary) := ComputableInPolyTime.range.comp hn
  have hRow : ComputableInPolyTime (fun x : A × ℕ =>
      (0, (I x.1).map fun j => (if x.2 = j then 1 else 0 : ℚ)))
      (encPair encA encUnary) encAffineScalarRows := by
    refine (ComputableInPolyTime.const 0).prod (ComputableInPolyTime.mapWithInput (hI.comp read) ?_)
    exact (ComputableInPolyTime.ite (ComputableInPolyTime.decide_eq' i j)
      (ComputableInPolyTime.const (encOut := encRat) 1) (ComputableInPolyTime.const 0)).of_enc_eq fun x => by
        simp only [Function.comp_apply, decide_eq_true_eq]
  have hList := ComputableInPolyTime.mapWithInput
    (f := fun x i => ((0 : ℚ), (I x).map fun j => (if i = j then 1 else 0 : ℚ))) hI hRow
  have hHead : ComputableInPolyTime (fun x => ((1 : ℚ), List.replicate (n x) (0 : ℚ))) encA encAffineScalarRows :=
    (ComputableInPolyTime.const 1).prod (ComputableInPolyTime.replicate hn (ComputableInPolyTime.const 0))
  refine ((ComputableInPolyTime.cons encAffineScalarRows).comp (hHead.prod hList)).of_enc_eq fun x => ?_
  apply congrArg (encList encAffineScalarRows)
  rw [List.ofFn_succ]
  dsimp only [Function.comp_apply, I]
  congr 1
  · change ((1 : ℚ), List.ofFn (fun _ : Fin (n x) => (0 : ℚ))) = _
    rw [List.ofFn_const]
  · rw [List.ofFn_eq_map, ← map_finRange]
    apply List.map_congr_left
    intro r hr
    simp only [Fin.cases_succ, affineScalarRows, Prod.mk.injEq, true_and, List.ofFn_eq_map]
    rw [← map_finRange]
    apply List.map_congr_left
    intro j hj
    simp only [Fin.ext_iff]

end ListDecoding
