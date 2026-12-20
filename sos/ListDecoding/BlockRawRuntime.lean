module

public import ListDecoding.BlockSolver
public import ListDecoding.RawSelectionRuntime
public import ListDecoding.CertificateArrowRuntime

/-! Exact expansion of the projected block SDP. -/

@[expose] public section

open Turing.MultiTapeTM MaxCut.TM SoS.Solver ListDecoding.RawCertificate

namespace ListDecoding

theorem blockDirectionAt_polyTime {A : Type} {encA : A ↪ List Bool}
    {a : A → Layout} {X : A → ℕ → ℕ → ℚ} {i : A → ℕ}
    (hn : ComputableInPolyTime (fun x => (a x).records) encA encUnary)
    (hd : ComputableInPolyTime (fun x => (a x).dimension) encA encUnary)
    (hs : ComputableInPolyTime (fun x => (a x).size) encA encUnary)
    (hi : ComputableInPolyTime i encA encUnary)
    (hX : ComputableInPolyTime (fun x : (A × ℕ) × ℕ => X x.1.1 x.1.2 x.2)
      (encPair (encPair encA encUnary) encUnary) encRat) :
    ComputableInPolyTime (fun x => blockDirectionAt (a x) (X x) (i x)) encA encRP := by
  have hExt : ComputableInPolyTime (fun x => (a x).extendedSize) encA encUnary := by
    unfold Layout.extendedSize
    polytime
  unfold blockDirectionAt Layout.mean
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hd) ?_
  let f := ComputableInPolyTime.fst encA encUnary
  let j := ComputableInPolyTime.snd encA encUnary
  have hCoeff := hX.comp ((f.prod (hi.comp f)).prod j)
  have hEx := hExt.comp f
  have hm := ComputableInPolyTime.unary_add' (hn.comp f) (ComputableInPolyTime.unary_mul' (hn.comp f) (hd.comp f))
  have hvar := ComputableInPolyTime.unary_add' hm j
  have hdir := ComputableInPolyTime.unary_add' (hs.comp f) j
  exact mul_polyTime hEx (sub_polyTime (constant_polyTime hEx hCoeff)
    (indeterminate_polyTime hEx hvar)) (indeterminate_polyTime hEx hdir)

theorem blockDirectionAt_terms (a : Layout) (X : ℕ → ℕ → ℚ) (i : ℕ) :
    (blockDirectionAt a X i).length = 2 * a.dimension := by
  simp [blockDirectionAt, length_mul, sub, scale, indeterminate, constant, List.length_flatMap,
    List.map_const', smul_eq_mul, Nat.mul_comm]

theorem blockMomentEquationsRaw_polyTime {A : Type} {encA : A ↪ List Bool}
    {a : A → Layout} {X : A → ℕ → ℕ → ℚ} {B inliers : A → ℕ} {bound gramScale : A → ℚ}
    (hB : ComputableInPolyTime B encA encUnary)
    (hn : ComputableInPolyTime (fun x => (a x).records) encA encUnary)
    (hd : ComputableInPolyTime (fun x => (a x).dimension) encA encUnary)
    (hs : ComputableInPolyTime (fun x => (a x).size) encA encUnary)
    (ht : ComputableInPolyTime (fun x => (a x).order) encA encUnary)
    (hm : ComputableInPolyTime (fun x => (a x).directionBasis) encA encCertificateExponents)
    (hi : ComputableInPolyTime inliers encA encNat) (hr : ComputableInPolyTime bound encA encRat)
    (hg : ComputableInPolyTime gramScale encA encRat)
    (hX : ComputableInPolyTime (fun x : (A × ℕ) × ℕ => X x.1.1 x.1.2 x.2)
      (encPair (encPair encA encUnary) encUnary) encRat)
    (hBD : ∀ x, (a x).order ≤ B x) (hBE : ∀ x, ((a x).dimension + 1) ^ (a x).order ≤ B x)
    (hBP : ∀ x, (2 * (a x).dimension) ^ (a x).order ≤ B x) :
    ComputableInPolyTime (fun x => blockMomentEquationsRaw (a x) (inliers x) (bound x) (gramScale x) (X x))
      encA (encList encRP) := by
  have hExt : ComputableInPolyTime (fun x => (a x).extendedSize) encA encUnary := by
    unfold Layout.extendedSize
    polytime
  have hMom : ComputableInPolyTime (fun x => (List.range (a x).records).flatMap fun i =>
      mul (a x).extendedSize (indeterminate (a x).extendedSize i)
        (pow (a x).extendedSize (blockDirectionAt (a x) (X x) i) (a x).order)) encA encRP := by
    let f := ComputableInPolyTime.fst encA encUnary
    let i := ComputableInPolyTime.snd encA encUnary
    let e := encPair encA encUnary
    have hEx := hExt.comp f
    have hX' : ComputableInPolyTime (fun x : ((A × ℕ) × ℕ) × ℕ => X x.1.1.1 x.1.2 x.2)
        (encPair (encPair e encUnary) encUnary) encRat := by
      let pair := ComputableInPolyTime.fst (encPair e encUnary) encUnary
      let fst := (ComputableInPolyTime.fst e encUnary).comp pair
      exact hX.comp (((f.comp fst).prod ((ComputableInPolyTime.snd e encUnary).comp pair)).prod
        (ComputableInPolyTime.snd (encPair e encUnary) encUnary))
    have hDir := blockDirectionAt_polyTime (X := fun p => X p.1)
      (hn.comp f) (hd.comp f) (hs.comp f) i hX'
    have hPow := pow_polyTime (hB.comp f) hEx (ht.comp f) hDir (fun x => by
      simpa only [blockDirectionAt_terms, Function.comp_apply] using hBP x.1)
    exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hn)
      (mul_polyTime hEx (indeterminate_polyTime hEx i) hPow)
  have hNorm := directionNormPower_polyTime hB hd hs ht fun x =>
    (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      ((Nat.pow_le_pow_right (by omega) (Nat.div_le_self _ _)).trans (hBE x))
  have hIn := ComputableInPolyTime.rat_natCast.comp hi
  have hRes := sub_polyTime (sub_polyTime (scale_polyTime hr hNorm)
    (scale_polyTime (ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1) hIn) hMom))
    (scale_polyTime hg (gramPolynomial_polyTime hn hd hs hm))
  unfold blockMomentEquationsRaw
  let f := ComputableInPolyTime.fst encA (encList encNat)
  let e := ComputableInPolyTime.snd encA (encList encNat)
  exact ComputableInPolyTime.mapWithInput (homogeneousExponents_polyTime hB hd ht hBD hBE)
    (directionCoefficient_polyTime (hEx := hExt.comp f) (hs.comp f) e (hRes.comp f))

theorem blockMeanEquations_polyTime {A : Type} {encA : A ↪ List Bool}
    {a : A → Layout} {X : A → ℕ → ℕ → ℚ} {inliers : A → ℕ}
    (hn : ComputableInPolyTime (fun x => (a x).records) encA encUnary)
    (hd : ComputableInPolyTime (fun x => (a x).dimension) encA encUnary)
    (hs : ComputableInPolyTime (fun x => (a x).size) encA encUnary)
    (hi : ComputableInPolyTime inliers encA encNat)
    (hX : ComputableInPolyTime (fun x : (A × ℕ) × ℕ => X x.1.1 x.1.2 x.2)
      (encPair (encPair encA encUnary) encUnary) encRat) :
    ComputableInPolyTime (fun x => blockMeanEquations (a x) (inliers x) (X x)) encA (encList encRP) := by
  let e := encPair encA encUnary
  let f := ComputableInPolyTime.fst encA encUnary
  let j := ComputableInPolyTime.snd encA encUnary
  let jPair := ComputableInPolyTime.fst e encUnary
  let i := ComputableInPolyTime.snd e encUnary
  let f' := f.comp jPair
  have hx := hX.comp (((f'.prod i).prod (j.comp jPair)))
  have hs' := hs.comp f'
  have hSum : ComputableInPolyTime (fun p : A × ℕ => (List.range (a p.1).records).flatMap fun i =>
      scale (X p.1 i p.2) (indeterminate (a p.1).size i)) e encRP :=
    ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp (hn.comp f))
      (scale_polyTime hx (indeterminate_polyTime hs' i))
  have hIn := ComputableInPolyTime.rat_natCast.comp hi
  have hm := ComputableInPolyTime.unary_add' (hn.comp f) (ComputableInPolyTime.unary_mul' (hn.comp f) (hd.comp f))
  have hμ := indeterminate_polyTime (hs.comp f) (ComputableInPolyTime.unary_add' hm j)
  unfold blockMeanEquations Layout.mean
  exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hd)
    (sub_polyTime hSum (scale_polyTime (hIn.comp f) hμ))

theorem blockSolverBall_polyTime {A : Type} {encA : A ↪ List Bool}
    {p : A → BlockSolverParams}
    (hr : ComputableInPolyTime (fun x => (p x).Rbar) encA encRat)
    (hn : ComputableInPolyTime (fun x => (p x).layout.records) encA encUnary)
    (hs : ComputableInPolyTime (fun x => (p x).layout.size) encA encUnary) :
    ComputableInPolyTime (fun x => blockSolverBall (p x)) encA encRP := by
  have hcast := ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hn)
  have hR₂ := ComputableInPolyTime.rat_pow' hr (ComputableInPolyTime.const 2)
  unfold blockSolverBall
  dsimp only
  refine sub_polyTime (constant_polyTime hs
    (ComputableInPolyTime.rat_add' (ComputableInPolyTime.rat_add' hcast hR₂) (ComputableInPolyTime.const 1))) ?_
  let f := ComputableInPolyTime.fst encA encUnary
  let i := ComputableInPolyTime.snd encA encUnary
  exact ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hs)
    (powTwo_polyTime (hs.comp f) (indeterminate_polyTime (hs.comp f) i))

private theorem blockLocalizingRows_polyTime {A : Type} {encA : A ↪ List Bool}
    {p : A → BlockSolverParams} {B : A → ℕ} {g : A → RawPoly} {slack : A → ℚ}
    (hB : ComputableInPolyTime B encA encUnary)
    (hn : ComputableInPolyTime (fun x => (p x).layout.size) encA encUnary)
    (hD : ComputableInPolyTime (fun x => (p x).degree) encA encUnary)
    (hg : ComputableInPolyTime g encA encRP) (hs : ComputableInPolyTime slack encA encRat)
    (hBD : ∀ x, (p x).degree ≤ B x)
    (hBE : ∀ x, ((p x).layout.size + 1) ^ (p x).degree ≤ B x) :
    ComputableInPolyTime (fun x => affineBlockRows (blockSolverLocal (n := (p x).layout.size)
      (p x).degree (g x) (slack x))) encA encAffineBlockRows :=
  (localizingRows_polyTime hn hg hs (momentExponents_polyTime hB hn hD hBD hBE)
    (testExponents_polyTime hB hn hD hg hBD hBE)).of_enc_eq fun x =>
      congrArg encAffineBlockRows (localizingRows_eq (p x).layout.size (p x).degree (g x) (slack x)).symm

private def momentBallCoordinates (M : ℕ) : List AffineScalarRows :=
  (1, List.replicate M 0) :: (List.range M).map fun i =>
    (0, (List.range M).map fun j => if i = j then 1 else 0)

private theorem momentBallCoordinates_eq (M : ℕ) :
    momentBallCoordinates M = List.ofFn (fun i : Fin (M + 1) => affineScalarRows
      (Fin.cases (motive := fun _ => AffineScalar M) ⟨1, 0⟩
        (fun r : Fin M => ⟨0, fun j => if r = j then 1 else 0⟩) i)) := by
  simp only [momentBallCoordinates, List.ofFn_succ, Fin.cases_zero, Fin.cases_succ, affineScalarRows]
  congr 1
  · apply congrArg (Prod.mk (1 : ℚ))
    exact (List.ofFn_const _ _).symm
  · apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Prod.mk.injEq, true_and]
      apply List.ext_getElem
      · simp
      · intro j hj hj'
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Fin.mk.injEq]

private theorem momentBallCoordinates_polyTime {A : Type} {encA : A ↪ List Bool} {M : A → ℕ}
    (hM : ComputableInPolyTime M encA encUnary) :
    ComputableInPolyTime (fun a => momentBallCoordinates (M a)) encA (encList encAffineScalarRows) := by
  unfold momentBallCoordinates
  have hfirst := (ComputableInPolyTime.const (encIn := encA) (encOut := encRat) 1).prod
    (ComputableInPolyTime.replicate hM (ComputableInPolyTime.const (encOut := encRat) 0))
  have hI := ComputableInPolyTime.range.comp hM
  let e := encPair encA encUnary
  let read := ComputableInPolyTime.fst (encPair encA encUnary) encUnary
  let i := (ComputableInPolyTime.snd encA encUnary).comp read
  let j := ComputableInPolyTime.snd e encUnary
  have hAxis : ComputableInPolyTime (fun x : A × ℕ => (List.range (M x.1)).map fun j =>
      if x.2 = j then (1 : ℚ) else 0) e (encList encRat) :=
    ComputableInPolyTime.mapWithInput (hI.comp (ComputableInPolyTime.fst encA encUnary))
      (ComputableInPolyTime.ite_decide (i.decide_eq' j)
        (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0))
  exact ComputableInPolyTime.cons' hfirst
    (ComputableInPolyTime.mapWithInput hI ((ComputableInPolyTime.const (encOut := encRat) 0).prod hAxis))

set_option maxHeartbeats 2000000 in
theorem blockSolverRows_polyTime {A : Type} {encA : A ↪ List Bool}
    {p : A → BlockSolverParams} {X : A → ℕ → ℕ → ℚ} {B : A → ℕ} {spread slack : A → ℚ}
    (hB : ComputableInPolyTime B encA encUnary)
    (hn : ComputableInPolyTime (fun x => (p x).layout.records) encA encUnary)
    (hd : ComputableInPolyTime (fun x => (p x).layout.dimension) encA encUnary)
    (hs : ComputableInPolyTime (fun x => (p x).layout.size) encA encUnary)
    (ht : ComputableInPolyTime (fun x => (p x).layout.order) encA encUnary)
    (hG : ComputableInPolyTime (fun x => (p x).layout.directionBasis) encA encCertificateExponents)
    (hD : ComputableInPolyTime (fun x => (p x).degree) encA encUnary)
    (hi : ComputableInPolyTime (fun x => (p x).inliers) encA encNat)
    (hR : ComputableInPolyTime (fun x => (p x).Rbar) encA encRat)
    (hU : ComputableInPolyTime (fun x => (p x).momentUpper) encA encRat)
    (hScale : ComputableInPolyTime (fun x => (p x).momentGramScale) encA encRat)
    (hRadius : ComputableInPolyTime (fun x => (p x).momentRadius) encA encRat)
    (hSpread : ComputableInPolyTime spread encA encRat)
    (hSlack : ComputableInPolyTime slack encA encRat)
    (hX : ComputableInPolyTime (fun x : (A × ℕ) × ℕ => X x.1.1 x.1.2 x.2)
      (encPair (encPair encA encUnary) encUnary) encRat)
    (hBD : ∀ x, (p x).degree ≤ B x) (hBE : ∀ x, ((p x).layout.size + 1) ^ (p x).degree ≤ B x)
    (hBO : ∀ x, (p x).layout.order ≤ B x)
    (hBM : ∀ x, ((p x).layout.dimension + 1) ^ (p x).layout.order ≤ B x)
    (hBP : ∀ x, (2 * (p x).layout.dimension) ^ (p x).layout.order ≤ B x) :
    ComputableInPolyTime (fun x => (blockSolverRows (p x) (X x) (spread x) (slack x)).map affineBlockRows)
      encA (encList encAffineBlockRows) := by
  let a (x : A) := (p x).layout
  let n (x : A) := (a x).size
  let D (x : A) := (p x).degree
  let M (x : A) := momentExponents (n x) (D x)
  have hM := momentExponents_polyTime hB hs hD hBD hBE
  have hML : ComputableInPolyTime (fun x => (p x).moments) encA encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp hM
  let compileLocal {g : A → RawPoly} (hg : ComputableInPolyTime g encA encRP) :=
    blockLocalizingRows_polyTime (p := p) hB hs hD hg hSlack hBD hBE
  have hOne := compileLocal (constant_polyTime hs (ComputableInPolyTime.const 1))
  have ball := blockSolverBall_polyTime hR hn hs
  have gram := gramRadius_polyTime hn hd hs hG
  have hBall := compileLocal ball
  have hGram := compileLocal gram
  have hProduct := compileLocal (mul_polyTime hs ball gram)
  have hZero := ComputableInPolyTime.const (encIn := encA) (encOut := encList encAffineBlockRows) []
  let f := ComputableInPolyTime.fst encA encUnary
  let i := ComputableInPolyTime.snd encA encUnary
  have hWeightsRaw := rawAffineRows_polyTime (hs.comp f) (indeterminate_polyTime (hs.comp f) i) (hM.comp f)
  have hWeights : ComputableInPolyTime (fun x => List.ofFn fun i : Fin (a x).records =>
      affineScalarRows (rawAffine (n x) (D x) (indeterminate (n x) i.val)))
      encA (encList encAffineScalarRows) :=
    (ComputableInPolyTime.mapWithInput (f := fun x i => rawAffineRows (n x) (indeterminate (n x) i) (M x))
      (ComputableInPolyTime.range.comp hn) hWeightsRaw).of_enc_eq fun x => congrArg (encList encAffineScalarRows) (by
        rw [ofFn_val (a x).records (fun i => affineScalarRows (rawAffine (n x) (D x) (indeterminate (n x) i)))]
        apply List.map_congr_left
        intro i _
        exact (rawAffineRows_eq (n x) (D x) (indeterminate (n x) i)).symm)
  have hObjective : ComputableInPolyTime (fun x => affineBlockRows
      (⟨(a x).records + 1, arrowBlock (spread x) 1 (fun i : Fin (a x).records =>
        rawAffine (n x) (D x) (indeterminate (n x) i.val))⟩ : SizedBlock (p x).moments)) encA encAffineBlockRows :=
    (arrowRows_polyTime hML hSpread (ComputableInPolyTime.const 1) hWeights).of_enc_eq
      (fun x => congrArg encAffineBlockRows (arrowRows_eq (spread x) 1
        (fun i : Fin (a x).records => rawAffine (n x) (D x) (indeterminate (n x) i.val))).symm)
  have hMomentBall : ComputableInPolyTime (fun x => affineBlockRows
      (⟨(p x).moments + 2, arrowBlock (p x).momentRadius (p x).momentRadius (Fin.cases ⟨1, 0⟩
        (fun r : Fin (p x).moments => ⟨0, fun j => if r = j then 1 else 0⟩))⟩ : SizedBlock (p x).moments))
        encA encAffineBlockRows :=
    (arrowRows_polyTime hML hRadius hRadius (momentBallCoordinates_polyTime hML)).of_enc_eq
      (fun x => congrArg encAffineBlockRows (by rw [momentBallCoordinates_eq, arrowRows_eq]))
  have hInitial := ComputableInPolyTime.cons' hObjective
    (ComputableInPolyTime.cons' hMomentBall
      (ComputableInPolyTime.cons' hOne (ComputableInPolyTime.cons' hBall
        (ComputableInPolyTime.cons' hGram (ComputableInPolyTime.cons' hProduct hZero)))))
  have hCard := sub_polyTime (weightSum_polyTime hn hs)
    (constant_polyTime hs (ComputableInPolyTime.rat_natCast.comp hi))
  have hEquations := ComputableInPolyTime.cons' hCard (ComputableInPolyTime.listAppend'
    (booleanEquations_polyTime hn hs) (ComputableInPolyTime.listAppend'
      (blockMeanEquations_polyTime hn hd hs hi hX)
      (blockMomentEquationsRaw_polyTime hB hn hd hs ht hG hi hU hScale hX hBO hBM hBP)))
  let f₂ := ComputableInPolyTime.fst encA encRP
  let g := ComputableInPolyTime.snd encA encRP
  have hLocal₁ := blockLocalizingRows_polyTime (p := p ∘ Prod.fst) (hB.comp f₂) (hs.comp f₂)
    (hD.comp f₂) g (hSlack.comp f₂) (fun x => hBD x.1) (fun x => hBE x.1)
  have hLocal₂ := blockLocalizingRows_polyTime (p := p ∘ Prod.fst) (hB.comp f₂) (hs.comp f₂) (hD.comp f₂)
    (scale_polyTime (ComputableInPolyTime.const (-1)) g) (hSlack.comp f₂) (fun x => hBD x.1) (fun x => hBE x.1)
  have hRest := ComputableInPolyTime.flatMapWithInput (encB := encAffineBlockRows)
    (f := fun x g => [affineBlockRows (blockSolverLocal (n := n x) (D x) g (slack x)),
      affineBlockRows (blockSolverLocal (n := n x) (D x) (scale (-1) g) (slack x))]) hEquations
    (ComputableInPolyTime.cons' hLocal₁ (ComputableInPolyTime.cons' hLocal₂ (ComputableInPolyTime.const [])))
  refine (ComputableInPolyTime.listAppend' hInitial hRest).of_enc_eq (fun x => ?_)
  unfold blockSolverRows
  simp only [List.map_append, List.map_cons, List.map_flatMap, List.append_assoc,
    Function.comp_apply, a, n, D]
  rfl

end ListDecoding
