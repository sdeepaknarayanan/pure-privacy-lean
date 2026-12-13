module

public import ListDecoding.AffineBlocksRuntime
public import SumOfSquaresSolver.Algorithm.RawPoly
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-! Exact finite localizing blocks under a public unary enumeration budget. -/

@[expose] public section

open Turing.MultiTapeTM MaxCut.TM SoS.Solver

set_option maxHeartbeats 1500000

namespace ListDecoding

abbrev encCertificateExponents := encList (encList encNat)

theorem momentExponents_polyTime {A : Type} {encA : A ↪ List Bool}
    {B n D : A → ℕ} (hB : ComputableInPolyTime B encA encUnary)
    (hn : ComputableInPolyTime n encA encUnary) (hD : ComputableInPolyTime D encA encUnary)
    (hBD : ∀ x, D x ≤ B x) (hBE : ∀ x, (n x + 1) ^ D x ≤ B x) :
    ComputableInPolyTime (fun x => momentExponents (n x) (D x)) encA encCertificateExponents := by
  have hAllU := Mono.allB_polytime.comp (hB.prod (hn.prod hD))
  have hAll : ComputableInPolyTime (fun x => Mono.all (n x) (D x)) encA encCertificateExponents := by
    have cv : ComputableInPolyTime (fun v : List (List ℕ) => v)
        (encList (encList encUnary)) encCertificateExponents :=
      (ComputableInPolyTime.map (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary)).of_enc_eq
        fun x => by simp
    exact (cv.comp hAllU).of_enc_eq fun x =>
      congrArg encCertificateExponents (Mono.allB_eq (hBD x) (hBE x)).symm
  unfold momentExponents
  refine ComputableInPolyTime.filterWithInput hAll ?_
  have hzero := (ComputableInPolyTime.replicate hn
    (ComputableInPolyTime.const (encOut := encNat) 0)).comp
      (ComputableInPolyTime.fst encA (encList encNat))
  have hArg := ComputableInPolyTime.snd encA (encList encNat)
  exact (ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.decide_eq' hArg hzero)).of_enc_eq fun x => by
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp [bne_iff_ne]
      
theorem testExponents_polyTime {A : Type} {encA : A ↪ List Bool}
    {B n D : A → ℕ} {g : A → RawPoly} (hB : ComputableInPolyTime B encA encUnary)
    (hn : ComputableInPolyTime n encA encUnary) (hD : ComputableInPolyTime D encA encUnary)
    (hg : ComputableInPolyTime g encA encRP)
    (hBD : ∀ x, D x ≤ B x) (hBE : ∀ x, (n x + 1) ^ D x ≤ B x) :
    ComputableInPolyTime (fun x => Mono.all (n x) ((D x - Poly.degree (n x) (g x)) / 2))
      encA encCertificateExponents := by
  let testD x := (D x - Poly.degree (n x) (g x)) / 2
  have hCap := Poly.degCap_polytime.comp (hn.prod (hD.prod hg))
  have hTestD : ComputableInPolyTime testD encA encUnary := by
    refine ((ComputableInPolyTime.unary_div_const 2).comp
      (ComputableInPolyTime.unary_sub' hD hCap)).of_enc_eq fun x => ?_
    congr 1
    simp only [testD, Poly.degCap_eq, Function.comp_apply]
    omega
  have hle (x : A) : testD x ≤ D x := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have hAllU := Mono.allB_polytime.comp (hB.prod (hn.prod hTestD))
  have cv : ComputableInPolyTime (fun v : List (List ℕ) => v)
      (encList (encList encUnary)) encCertificateExponents :=
    (ComputableInPolyTime.map (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary)).of_enc_eq
      fun x => by simp
  exact (cv.comp hAllU).of_enc_eq fun x =>
    congrArg encCertificateExponents (Mono.allB_eq ((hle x).trans (hBD x))
      ((Nat.pow_le_pow_right (by omega) (hle x)).trans (hBE x))).symm

def localizingRows (n : ℕ) (g : RawPoly) (slack : ℚ) (M T : List (List ℕ)) : AffineBlockRows :=
  let entry i j := Poly.shift n (Poly.addE n (T.getD i []) (T.getD j [])) g
  let I := List.range T.length
  let matrix f := I.map fun i => I.map fun j => f i j
  (T.length,
    matrix (fun i j => Poly.coeff n (entry i j) (List.replicate n 0) +
      if i = j then slack else 0),
    M.map fun r => matrix (fun i j => Poly.coeff n (entry i j) r))

theorem localizingRows_eq (n D : ℕ) (g : RawPoly) (slack : ℚ) :
    localizingRows n g slack (momentExponents n D) (Mono.all n ((D - Poly.degree n g) / 2)) =
      affineBlockRows (⟨testDimension n D g, localizingProgram n D g slack⟩ :
        SizedBlock (momentDimension n D)) := by
  unfold affineBlockRows localizingRows
  change (_, _, _) = (_, _, _)
  simp only [List.ofFn_eq_map]
  rw [← map_finRange]
  congr 2
  · apply List.map_congr_left
    intro i hi
    rw [← map_finRange]
    apply List.map_congr_left
    intro j hj
    have hi' := i.isLt
    have hj' := j.isLt
    simp [localizingProgram, localizedRaw, testExponent, Fin.ext_iff,
      hi', hj']
  · rw [← List.ofFn_eq_map]
    apply List.ext_getElem
    · simp [momentDimension]
    · intro r h₁ h₂
      simp only [List.getElem_map, List.getElem_ofFn]
      rw [← map_finRange]
      apply List.map_congr_left
      intro i hi
      rw [← map_finRange]
      apply List.map_congr_left
      intro j hj
      have hi' := i.isLt
      have hj' := j.isLt
      simp [localizingProgram, localizedRaw, testExponent, Fin.ext_iff,
        hi', hj']

private theorem localShift_polyTime {A : Type} {encA : A ↪ List Bool}
    {n i j : A → ℕ} {g : A → RawPoly} {T : A → List (List ℕ)}
    (hn : ComputableInPolyTime n encA encUnary) (hg : ComputableInPolyTime g encA encRP)
    (hT : ComputableInPolyTime T encA encCertificateExponents)
    (hi : ComputableInPolyTime i encA encUnary) (hj : ComputableInPolyTime j encA encUnary) :
    ComputableInPolyTime (fun x => Poly.shift (n x)
      (Poly.addE (n x) ((T x).getD (i x) []) ((T x).getD (j x) [])) (g x)) encA encRP := by
  have hget {i : A → ℕ} (hi : ComputableInPolyTime i encA encUnary) :
      ComputableInPolyTime (fun x => (T x).getD (i x) []) encA (encList encNat) :=
    (ComputableInPolyTime.listGetD (encA := encList encNat) (encL := encCertificateExponents) []).comp (hT.prod hi)
  exact Poly.shift' hn (Poly.addE' hn (hget hi) (hget hj)) hg

theorem localizingRows_polyTime {A : Type} {encA : A ↪ List Bool}
    {n : A → ℕ} {g : A → RawPoly} {slack : A → ℚ} {M T : A → List (List ℕ)}
    (hn : ComputableInPolyTime n encA encUnary) (hg : ComputableInPolyTime g encA encRP)
    (hs : ComputableInPolyTime slack encA encRat)
    (hM : ComputableInPolyTime M encA encCertificateExponents) (hT : ComputableInPolyTime T encA encCertificateExponents) :
    ComputableInPolyTime (fun x => localizingRows (n x) (g x) (slack x) (M x) (T x))
      encA encAffineBlockRows := by
  let I (x : A) := List.range (T x).length
  have hLength := (ComputableInPolyTime.length_list (encList encNat)).comp hT
  have hI : ComputableInPolyTime I encA (encList encUnary) :=
    ComputableInPolyTime.range.comp hLength
  have matrix {U : Type} {encU : U ↪ List Bool} {read : U → A} {f : U → ℕ → ℕ → ℚ}
      (hRead : ComputableInPolyTime read encU encA)
      (hf : ComputableInPolyTime (fun x : (U × ℕ) × ℕ => f x.1.1 x.1.2 x.2)
        (encPair (encPair encU encUnary) encUnary) encRat) :
      ComputableInPolyTime (fun x => (I (read x)).map fun i => (I (read x)).map fun j => f x i j)
        encU encOutput :=
    ComputableInPolyTime.mapWithInput (hI.comp hRead)
      (ComputableInPolyTime.mapWithInput
        (hI.comp (hRead.comp (ComputableInPolyTime.fst encU encUnary))) hf)
  have plain : ComputableInPolyTime (fun x => (I x).map fun i => (I x).map fun j =>
      Poly.coeff (n x) (Poly.shift (n x) (Poly.addE (n x) ((T x).getD i []) ((T x).getD j [])) (g x))
        (List.replicate (n x) 0) + if i = j then slack x else 0) encA encOutput := by
    apply matrix (read := id) ComputableInPolyTime.id'
    let fstA := ComputableInPolyTime.fst encA encUnary
    let outA := ComputableInPolyTime.fst (encPair encA encUnary) encUnary
    let a := fstA.comp outA
    let i := (ComputableInPolyTime.snd encA encUnary).comp outA
    let j := ComputableInPolyTime.snd (encPair encA encUnary) encUnary
    exact ComputableInPolyTime.rat_add'
      (Poly.coeff' (hn.comp a) (localShift_polyTime (hn.comp a) (hg.comp a) (hT.comp a) i j)
        (ComputableInPolyTime.replicate (hn.comp a) (ComputableInPolyTime.const (encOut := encNat) 0)))
      ((ComputableInPolyTime.ite (ComputableInPolyTime.decide_eq' i j) (hs.comp a)
        (ComputableInPolyTime.const 0)).of_enc_eq fun x => by simp only [decide_eq_true_eq, Function.comp_apply])
  have linear : ComputableInPolyTime (fun x => (M x).map fun r =>
      (I x).map fun i => (I x).map fun j =>
        Poly.coeff (n x) (Poly.shift (n x) (Poly.addE (n x) ((T x).getD i []) ((T x).getD j [])) (g x)) r)
      encA (encList encOutput) := by
    refine ComputableInPolyTime.mapWithInput hM ?_
    let e := encPair encA (encList encNat)
    let read := ComputableInPolyTime.fst encA (encList encNat)
    apply matrix (read := Prod.fst) read
    let fstA := ComputableInPolyTime.fst e encUnary
    let outA := ComputableInPolyTime.fst (encPair e encUnary) encUnary
    let a := read.comp (fstA.comp outA)
    let i := (ComputableInPolyTime.snd e encUnary).comp outA
    let j := ComputableInPolyTime.snd (encPair e encUnary) encUnary
    let r := (ComputableInPolyTime.snd encA (encList encNat)).comp (fstA.comp outA)
    exact Poly.coeff' (hn.comp a) (localShift_polyTime (hn.comp a) (hg.comp a) (hT.comp a) i j) r
  exact hLength.prod (plain.prod linear)

theorem localBlockRows_polyTime {A : Type} {encA : A ↪ List Bool}
    {p : A → CertificateProgramParams} {B : A → ℕ} {g : A → RawPoly} {slack : A → ℚ}
    (hB : ComputableInPolyTime B encA encUnary)
    (hn : ComputableInPolyTime (fun x => (p x).layout.size) encA encUnary)
    (hD : ComputableInPolyTime (fun x => (p x).degree) encA encUnary)
    (hg : ComputableInPolyTime g encA encRP) (hs : ComputableInPolyTime slack encA encRat)
    (hBD : ∀ x, (p x).degree ≤ B x)
    (hBE : ∀ x, ((p x).layout.size + 1) ^ (p x).degree ≤ B x) :
    ComputableInPolyTime (fun x => affineBlockRows ((p x).localBlock (slack x) (g x)))
      encA encAffineBlockRows :=
  (localizingRows_polyTime hn hg hs (momentExponents_polyTime hB hn hD hBD hBE)
    (testExponents_polyTime hB hn hD hg hBD hBE)).of_enc_eq fun x =>
      congrArg encAffineBlockRows (localizingRows_eq (p x).layout.size (p x).degree (g x) (slack x)).symm

theorem solveCertificateAt_polyTime_of_rows {C : ℕ} (hC : 1 ≤ C)
    {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolver : ComputableInTimeAndSpace solve SoS.Solver.encInput SoS.Solver.encOutput
      (SoS.Solver.timeBound C) (fun x => SoS.Solver.timeBound C x + (SoS.Solver.encInput x).length))
    {A : Type} {encA : A ↪ List Bool} {p : A → CertificateProgramParams} {q : A → ℕ}
    {X : A → ℕ → ℕ → ℚ} {Z : (a : A) → Fin (q a) → ℕ → ℕ → ℚ}
    {level threshold accuracy : A → ℚ} {θ : (a : A) → Option (QPoint (q a))}
    (hn : ComputableInPolyTime (fun x => (p x).moments) encA encUnary)
    (hr : ComputableInPolyTime (fun x => (p x).momentRadius) encA encRat)
    (hν : ComputableInPolyTime (fun x => (p x).nu) encA encRat)
    (hT : ComputableInPolyTime threshold encA encRat) (hacc : ComputableInPolyTime accuracy encA encRat)
    (hrows : ComputableInPolyTime (fun x =>
      (certificateBlocks (p x) (X x) (Z x) (level x) (threshold x) (θ x)).map affineBlockRows)
      encA (encList encAffineBlockRows)) :
    ComputableInPolyTime (fun x =>
      (solveCertificateAt solve (p x) (X x) (Z x) (level x) (threshold x) (accuracy x) (θ x)).map List.ofFn)
      encA (encOption (encList encRat)) :=
  ((solveAffineBlocksRows_polyTime hC hsolver).comp
    (hn.prod ((ComputableInPolyTime.rat_add' hr (ComputableInPolyTime.rat_mul' hν hT)).prod
      ((ComputableInPolyTime.rat_mul' hν hacc).prod hrows)))).of_enc_eq fun x =>
    congrArg (encOption (encList encRat))
      (solveAffineBlocksRows_eq solve ((p x).momentRadius + (p x).nu * threshold x)
        ((p x).nu * accuracy x) (certificateBlocks (p x) (X x) (Z x) (level x) (threshold x) (θ x))).symm

end ListDecoding
