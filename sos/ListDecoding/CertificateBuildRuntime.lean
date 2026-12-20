module

public import ListDecoding.CertificateBlocksRuntime

/-! Exact compilation of all certificate blocks and their packed feasibility test. -/

@[expose] public section

open Turing.MultiTapeTM MaxCut.TM SoS.Solver

set_option maxHeartbeats 3000000

namespace ListDecoding


def shiftAffineRows (rows : List AffineScalarRows) (point : List ℚ) : List AffineScalarRows :=
  (rows.zip point).map fun (row, v) => (row.1 + -v, row.2)

theorem shiftAffineRows_eq {n q : ℕ} (z : Fin q → AffineScalar n) (v : QPoint q) :
    shiftAffineRows (List.ofFn fun i => affineScalarRows (z i)) (List.ofFn v) =
      List.ofFn fun i => affineScalarRows ((z i).shift (-v i)) := by
  apply List.ext_getElem
  · simp [shiftAffineRows]
  · intro j h₁ h₂
    simp [shiftAffineRows, affineScalarRows, AffineScalar.shift]

theorem shiftAffineRows_polyTime {A : Type} {encA : A ↪ List Bool}
    {z : A → List AffineScalarRows} {v : A → List ℚ}
    (hz : ComputableInPolyTime z encA (encList encAffineScalarRows))
    (hv : ComputableInPolyTime v encA (encList encRat)) :
    ComputableInPolyTime (fun x => shiftAffineRows (z x) (v x)) encA (encList encAffineScalarRows) := by
  unfold shiftAffineRows
  have hzip := (ComputableInPolyTime.zip encAffineScalarRows encRat).comp (hz.prod hv)
  let x := ComputableInPolyTime.fst encAffineScalarRows encRat
  let v' := ComputableInPolyTime.snd encAffineScalarRows encRat
  exact (ComputableInPolyTime.map
    ((ComputableInPolyTime.rat_add' x.fst' (ComputableInPolyTime.rat_neg.comp v')).prod x.snd')).comp hzip

theorem certificateBlocks_polyTime {A : Type} {encA : A ↪ List Bool}
    {p : A → CertificateProgramParams} {q : A → ℕ} {B : A → ℕ} {X : A → ℕ → ℕ → ℚ}
    {Z : (a : A) → Fin (q a) → ℕ → ℕ → ℚ} {Zread : A → ℕ → ℕ → ℕ → ℚ}
    {level threshold : A → ℚ} {θ : (a : A) → Option (QPoint (q a))}
    (hB : ComputableInPolyTime B encA encUnary) (hq : ComputableInPolyTime q encA encUnary)
    (hn : ComputableInPolyTime (fun x => (p x).layout.records) encA encUnary)
    (hd : ComputableInPolyTime (fun x => (p x).layout.dimension) encA encUnary)
    (ht : ComputableInPolyTime (fun x => (p x).layout.order) encA encUnary)
    (hD : ComputableInPolyTime (fun x => (p x).degree) encA encUnary)
    (hBD : ∀ x, max (p x).degree (p x).layout.order ≤ B x)
    (hBE : ∀ x, ((p x).layout.size + 1) ^ (p x).degree ≤ B x)
    (hBM : ∀ x, ((p x).layout.dimension + 1) ^ (p x).layout.order ≤ B x)
    (hBP : ∀ x, (2 * (p x).layout.dimension) ^ (p x).layout.order ≤ B x)
    (hX : ComputableInPolyTime (fun x : (A × ℕ) × ℕ => X x.1.1 x.1.2 x.2)
      (encPair (encPair encA encUnary) encUnary) encRat)
    (hRead : ComputableInPolyTime (fun x : ((A × ℕ) × ℕ) × ℕ => Zread x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encPair (encPair (encPair encA encUnary) encUnary) encUnary) encRat)
    (hZ : ∀ x (r : Fin (q x)) i j, Zread x r i j = Z x r i j)
    (hL : ComputableInPolyTime level encA encRat)
    (hT : ComputableInPolyTime threshold encA encRat)
    (hθ : ComputableInPolyTime (fun x => (θ x).map List.ofFn) encA (encOption (encList encRat)))
    (hi : ComputableInPolyTime (fun x => (p x).inliers) encA encRat)
    (hR : ComputableInPolyTime (fun x => (p x).R) encA encRat)
    (hη : ComputableInPolyTime (fun x => (p x).eta) encA encRat)
    (hν : ComputableInPolyTime (fun x => (p x).nu) encA encRat)
    (hM : ComputableInPolyTime (fun x => (p x).momentRadius) encA encRat)
    (hU : ComputableInPolyTime (fun x => (p x).momentUpper) encA encRat)
    (hG : ComputableInPolyTime (fun x => (p x).momentGramScale) encA encRat)
    (hC : ComputableInPolyTime (fun x => (p x).covarianceUpper) encA encRat) :
    ComputableInPolyTime (fun x =>
      (certificateBlocks (p x) (X x) (Z x) (level x) (threshold x) (θ x)).map affineBlockRows)
      encA (encList encAffineBlockRows) := by
  have htB (x : A) := (le_max_right (p x).degree (p x).layout.order).trans (hBD x)
  have hDB (x : A) := (le_max_left (p x).degree (p x).layout.order).trans (hBD x)
  have hBasis : ComputableInPolyTime (fun x => (p x).layout.directionBasis) encA encCertificateExponents :=
    RawCertificate.homogeneousExponents_polyTime hB hd ((ComputableInPolyTime.unary_div_const 2).comp ht)
      (fun x => (Nat.div_le_self _ _).trans (htB x))
      (fun x => (Nat.pow_le_pow_right (by omega) (Nat.div_le_self _ _)).trans (hBM x))
  have hs : ComputableInPolyTime (fun x => (p x).layout.size) encA encUnary :=
    RawCertificate.layoutSize_polyTime hB hn hd ht (fun x => (Nat.div_le_self _ _).trans (htB x))
      (fun x => (Nat.pow_le_pow_right (by omega) (Nat.div_le_self _ _)).trans (hBM x))
  have hExp := momentExponents_polyTime hB hs hD hDB hBE
  have hm : ComputableInPolyTime (fun x => (p x).moments) encA encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp hExp
  have hSlack := ComputableInPolyTime.rat_mul' hν hT
  have hCardinal := ComputableInPolyTime.rat_mul'
    (ComputableInPolyTime.rat_sub' (ComputableInPolyTime.rat_add' (ComputableInPolyTime.const 1) hi) hL) hSlack
  have hMomentRadius := ComputableInPolyTime.rat_add' hM hSlack
  have hPos := localBlockRows_polyTime hB hs hD
    (RawCertificate.constant_polyTime hs (ComputableInPolyTime.const 1)) hSlack hDB hBE
  have hSum := RawCertificate.weightSum_polyTime hn hs
  have hCardLo := localBlockRows_polyTime hB hs hD
    (RawCertificate.sub_polyTime hSum (RawCertificate.constant_polyTime hs hL)) hCardinal hDB hBE
  have hCardHi := localBlockRows_polyTime hB hs hD
    (RawCertificate.sub_polyTime (RawCertificate.constant_polyTime hs hi) hSum) hCardinal hDB hBE
  have hSpreadHead := ComputableInPolyTime.rat_mul'
    (ComputableInPolyTime.rat_add' (ComputableInPolyTime.const 16) hν) hT
  have hSpreadBody := ComputableInPolyTime.rat_add' (ComputableInPolyTime.const 1) hSlack
  have hSpread : ComputableInPolyTime (fun x =>
      affineBlockRows (⟨(p x).layout.records + 1,
        arrowBlock ((16 + (p x).nu) * threshold x) (1 + (p x).nu * threshold x)
          (fun i : Fin (p x).layout.records => rawAffine (p x).layout.size (p x).degree
            (RawCertificate.indeterminate (p x).layout.size i))⟩ : SizedBlock (p x).moments))
      encA encAffineBlockRows :=
    (arrowRows_polyTime hm hSpreadHead hSpreadBody
    (spreadAffineRows_polyTime hn hs hExp)).of_enc_eq fun x => congrArg encAffineBlockRows
      (arrowRows_eq _ _ (fun i : Fin (p x).layout.records => rawAffine (p x).layout.size (p x).degree
        (RawCertificate.indeterminate (p x).layout.size i))).symm
  have hMoments : ComputableInPolyTime (fun x =>
      affineBlockRows (⟨(p x).moments + 2, arrowBlock ((p x).momentRadius + (p x).nu * threshold x)
        ((p x).momentRadius + (p x).nu * threshold x)
        (Fin.cases (⟨1, 0⟩ : AffineScalar (p x).moments)
          (fun r : Fin (p x).moments => ⟨0, fun j => if r = j then 1 else 0⟩))⟩ :
          SizedBlock (p x).moments)) encA encAffineBlockRows :=
    (arrowRows_polyTime hm hMomentRadius hMomentRadius
    (unitAffineRows_polyTime hm)).of_enc_eq fun x => congrArg encAffineBlockRows
      (arrowRows_eq _ _ (Fin.cases (⟨1, 0⟩ : AffineScalar (p x).moments)
        (fun r : Fin (p x).moments => ⟨0, fun j => if r = j then 1 else 0⟩))).symm
  let sketch (x : A) (r : Fin (q x)) :=
    rawAffine (p x).layout.size (p x).degree (rawSketch (p x).layout (Z x) r)
  have hSketch : ComputableInPolyTime (fun x => List.ofFn fun r => affineScalarRows (sketch x r))
      encA (encList encAffineScalarRows) := sketchAffineRows_polyTime hq hn hd hs hExp hRead hZ
  have hBound := ComputableInPolyTime.rat_add' (ComputableInPolyTime.rat_sub'
    (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.rat_pow' hR (ComputableInPolyTime.const 2)))
    (ComputableInPolyTime.rat_div' hη (ComputableInPolyTime.const 4))) hSlack
  have hNorm : ComputableInPolyTime (fun x => affineBlockRows
      (⟨q x + 1, arrowBlock (2 * (p x).R ^ 2 - (p x).eta / 4 + (p x).nu * threshold x)
        (2 * (p x).R ^ 2 - (p x).eta / 4 + (p x).nu * threshold x) (sketch x)⟩ :
        SizedBlock (p x).moments)) encA encAffineBlockRows :=
    (arrowRows_polyTime hm hBound hBound hSketch).of_enc_eq fun x =>
    congrArg encAffineBlockRows (arrowRows_eq _ _ (sketch x)).symm
  have hProxBound := ComputableInPolyTime.rat_add' hη hSlack
  have hProx : ComputableInPolyTime (fun x => match θ x with
      | none => []
      | some v => [affineBlockRows
        (⟨q x + 1, arrowBlock ((p x).eta + (p x).nu * threshold x)
          ((p x).eta + (p x).nu * threshold x) (fun r => (sketch x r).shift (-v r))⟩ :
          SizedBlock (p x).moments)]) encA (encList encAffineBlockRows) := by
    let read := ComputableInPolyTime.fst encA (encList encRat)
    let θRead := ComputableInPolyTime.snd encA (encList encRat)
    have h := arrowRows_polyTime (hm.comp read) (hProxBound.comp read) (hProxBound.comp read)
      (shiftAffineRows_polyTime (hSketch.comp read) θRead)
    have hOne := (ComputableInPolyTime.cons encAffineBlockRows).comp
      (h.prod (ComputableInPolyTime.const []))
    refine (hθ.optionElimWithInput (body := fun x v =>
      [arrowRows (p x).moments ((p x).eta + (p x).nu * threshold x)
        ((p x).eta + (p x).nu * threshold x)
        (shiftAffineRows (List.ofFn fun r => affineScalarRows (sketch x r)) v)])
      (ComputableInPolyTime.const []) hOne).of_enc_eq fun x => ?_
    apply congrArg (encList encAffineBlockRows)
    cases θ x with
    | none => rfl
    | some v =>
      simp only [Option.map_some, Option.elim_some, List.cons.injEq, and_true]
      rw [shiftAffineRows_eq]
      exact (arrowRows_eq (n := (p x).moments) _ _ (fun r => (sketch x r).shift (-v r))).symm
  have hWeight := RawCertificate.weightInequalities_polyTime hn hs
  have hMean := RawCertificate.meanRadius_polyTime hn hd hs hR
  have hGram := RawCertificate.gramRadius_polyTime hn hd hs hBasis
  let a (x : A) := (p x).layout
  let rows (x : A) := RawCertificate.weightInequalities (a x) ++
    [RawCertificate.meanRadius (a x) (p x).R, RawCertificate.gramRadius (a x)]
  have hRows : ComputableInPolyTime rows encA (encList encRP) := by
    unfold rows a
    polytime
  have hBool := RawCertificate.booleanEquations_polyTime hn hs
  have hAgree := RawCertificate.agreementEquations_polyTime hn hd hs hX
  have hMomEq := RawCertificate.momentEquations_polyTime hB hn hd hs ht hBasis hi hU hG htB hBM hBP
  have hCovEq := RawCertificate.covarianceEquations_polyTime hn hd hs hBasis hi hC
  let eqs (x : A) := RawCertificate.booleanEquations (a x) ++ RawCertificate.agreementEquations (a x) (X x) ++
    RawCertificate.momentEquations (a x) (p x).inliers (p x).momentUpper (p x).momentGramScale ++
    RawCertificate.covarianceEquations (a x) (p x).inliers (p x).covarianceUpper
  have hEqs : ComputableInPolyTime eqs encA (encList encRP) := by
    unfold eqs a
    polytime
  let read := ComputableInPolyTime.fst encA encRP
  let g := ComputableInPolyTime.snd encA encRP
  have hLocal {g : A × RawPoly → RawPoly} (hg : ComputableInPolyTime g (encPair encA encRP) encRP) :
      ComputableInPolyTime (fun x => affineBlockRows ((p x.1).localBlock ((p x.1).nu * threshold x.1) (g x)))
        (encPair encA encRP) encAffineBlockRows :=
    localBlockRows_polyTime (hB.comp read) (hs.comp read) (hD.comp read) hg (hSlack.comp read)
      (fun x => hDB x.1) (fun x => hBE x.1)
  have hLoc := hLocal g
  have hNeg := hLocal (RawCertificate.scale_polyTime (ComputableInPolyTime.const (-1)) g)
  have hBoth : ComputableInPolyTime (fun x : A × RawPoly =>
      [affineBlockRows ((p x.1).localBlock ((p x.1).nu * threshold x.1) x.2),
       affineBlockRows ((p x.1).localBlock ((p x.1).nu * threshold x.1) (RawCertificate.scale (-1) x.2))])
      (encPair encA encRP) (encList encAffineBlockRows) := by polytime
  have hRows' := ComputableInPolyTime.mapWithInput
    (f := fun x g => affineBlockRows ((p x).localBlock ((p x).nu * threshold x) g)) hRows hLoc
  have hEqs' := ComputableInPolyTime.flatMapWithInput (f := fun x g =>
    [affineBlockRows ((p x).localBlock ((p x).nu * threshold x) g),
      affineBlockRows ((p x).localBlock ((p x).nu * threshold x) (RawCertificate.scale (-1) g))]) hEqs hBoth
  have cons {x : A → AffineBlockRows} {y : A → List AffineBlockRows}
      (hx : ComputableInPolyTime x encA encAffineBlockRows)
      (hy : ComputableInPolyTime y encA (encList encAffineBlockRows)) :
      ComputableInPolyTime (fun t => x t :: y t) encA (encList encAffineBlockRows) :=
    (ComputableInPolyTime.cons encAffineBlockRows).comp (hx.prod hy)
  have append {x y : A → List AffineBlockRows}
      (hx : ComputableInPolyTime x encA (encList encAffineBlockRows))
      (hy : ComputableInPolyTime y encA (encList encAffineBlockRows)) :
      ComputableInPolyTime (fun t => x t ++ y t) encA (encList encAffineBlockRows) :=
    (ComputableInPolyTime.listAppend encAffineBlockRows).comp (hx.prod hy)
  have hTop := cons hPos (cons hCardLo (cons hCardHi (cons hSpread (cons hMoments
    (cons hNorm (ComputableInPolyTime.const []))))))
  have hFull := append (append (append hTop hRows') hEqs') hProx
  refine hFull.of_enc_eq fun x => congrArg (encList encAffineBlockRows) ?_
  simp only [certificateBlocks, List.map_append, List.map_cons, List.map_nil, List.map_map,
    List.map_flatMap, Function.comp_def, rows, a, eqs, sketch]
  cases θ x <;> rfl

end ListDecoding
