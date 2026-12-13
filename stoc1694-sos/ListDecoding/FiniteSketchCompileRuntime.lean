module

public import ListDecoding.CertificateBuildRuntime
public import ListDecoding.FiniteSketchRuntime

/-! Compile the two solver queries and the complete first-stage sketch. -/

@[expose] public section

open Turing.MultiTapeTM MaxCut.TM

set_option maxHeartbeats 2500000

namespace ListDecoding

abbrev SketchQuery (A : Type) := A × ((ℕ × Option (List ℚ)) × ℚ)

abbrev encSketchQuery {A : Type} (encA : A ↪ List Bool) : SketchQuery A ↪ List Bool :=
  encPair encA (encPair (encPair encUnary (encOption (encList encRat))) encRat)

theorem ofFn_listPoint_polyTime {A : Type} {encA : A ↪ List Bool}
    {n : A → ℕ} {xs : A → List ℚ}
    (hn : ComputableInPolyTime n encA encUnary) (hx : ComputableInPolyTime xs encA (encList encRat)) :
    ComputableInPolyTime (fun x => List.ofFn (listPoint (n x) (xs x))) encA (encList encRat) := by
  let read := ComputableInPolyTime.fst encA encUnary
  let index := ComputableInPolyTime.snd encA encUnary
  have hGet : ComputableInPolyTime (fun x : A × ℕ => (xs x.1).getD x.2 0)
      (encPair encA encUnary) encRat :=
    (ComputableInPolyTime.listGetD (encA := encRat) (encL := encList encRat) 0).comp
      ((hx.comp read).prod index)
  refine (ComputableInPolyTime.mapWithInput (f := fun x j => (xs x).getD j 0)
    (ComputableInPolyTime.range.comp hn) hGet).of_enc_eq fun x => ?_
  apply congrArg (encList encRat)
  simp only [Function.comp_apply, List.ofFn_eq_map]
  rw [← map_finRange]
  rfl

theorem certificateSketch_testCompiler {C : ℕ} (hC : 1 ≤ C)
    {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolver : ComputableInTimeAndSpace solve SoS.Solver.encInput SoS.Solver.encOutput
      (SoS.Solver.timeBound C) (fun x => SoS.Solver.timeBound C x + (SoS.Solver.encInput x).length))
    {A : Type} {encA : A ↪ List Bool} {c : A → FiniteStageParameters} {d : A → ℕ}
    {X : A → Output} {hscore : ∀ x, (c x).score.dimension = (c x).signsSide ^ 2}
    {Z : (x : A) → Fin ((c x).signsSide ^ 2) → Fin (d x) → Fin (d x) → ℚ}
    {B : A → ℕ} {Zread : A → ℕ → ℕ → ℕ → ℚ}
    (hB : ComputableInPolyTime B encA encUnary)
    (hq : ComputableInPolyTime (fun x => (c x).score.dimension) encA encUnary)
    (hn : ComputableInPolyTime (fun x => (c x).certificate.layout.records) encA encUnary)
    (hd : ComputableInPolyTime (fun x => (c x).certificate.layout.dimension) encA encUnary)
    (ht : ComputableInPolyTime (fun x => (c x).certificate.layout.order) encA encUnary)
    (hD : ComputableInPolyTime (fun x => (c x).certificate.degree) encA encUnary)
    (hBD : ∀ x, max (c x).certificate.degree (c x).certificate.layout.order ≤ B x)
    (hBE : ∀ x, ((c x).certificate.layout.size + 1) ^ (c x).certificate.degree ≤ B x)
    (hBM : ∀ x, ((c x).certificate.layout.dimension + 1) ^ (c x).certificate.layout.order ≤ B x)
    (hBP : ∀ x, (2 * (c x).certificate.layout.dimension) ^ (c x).certificate.layout.order ≤ B x)
    (hRead : ComputableInPolyTime (fun x : ((A × ℕ) × ℕ) × ℕ => Zread x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encPair (encPair (encPair encA encUnary) encUnary) encUnary) encRat)
    (hZ : ∀ x (r : Fin (c x).score.dimension) i j, Zread x r i j =
      finiteSketchMapRead (c x) (d x) (hscore x) (Z x) r i j)
    (hWidth : ComputableInPolyTime (fun x => (c x).offsetWidth) encA encUnary)
    (hd' : ComputableInPolyTime d encA encUnary)
    (hX : ComputableInPolyTime X encA encOutput)
    (hFar : ComputableInPolyTime (fun x => (c x).Rbar) encA encRat)
    (hi : ComputableInPolyTime (fun x => (c x).certificate.inliers) encA encRat)
    (hR : ComputableInPolyTime (fun x => (c x).certificate.R) encA encRat)
    (hη : ComputableInPolyTime (fun x => (c x).certificate.eta) encA encRat)
    (hν : ComputableInPolyTime (fun x => (c x).certificate.nu) encA encRat)
    (hM : ComputableInPolyTime (fun x => (c x).certificate.momentRadius) encA encRat)
    (hU : ComputableInPolyTime (fun x => (c x).certificate.momentUpper) encA encRat)
    (hG : ComputableInPolyTime (fun x => (c x).certificate.momentGramScale) encA encRat)
    (hCov : ComputableInPolyTime (fun x => (c x).certificate.covarianceUpper) encA encRat) :
    ComputableInPolyTime (fun x : SketchQuery A =>
      let c' := c x.1
      (solveCertificateAt solve c'.certificate (finiteSketchClipRead c'.Rbar (d x.1) (X x.1))
        (finiteSketchMapRead c' (d x.1) (hscore x.1) (Z x.1))
        x.2.1.1 x.2.2 (if x.2.1.2.isSome then (offsetMesh c'.offsetWidth / 2) / 4 else (1 / 32) / 32)
        (x.2.1.2.map (listPoint c'.score.dimension))).map List.ofFn)
      (encSketchQuery encA) (encOption (encList encRat)) := by
  let enq := encPair encUnary (encOption (encList encRat))
  let enrest := encPair enq encRat
  let read := ComputableInPolyTime.fst encA enrest
  let data := ComputableInPolyTime.snd encA enrest
  let hp (x : SketchQuery A) := (c x.1).certificate
  let z (x : SketchQuery A) := finiteSketchMapRead (c x.1) (d x.1) (hscore x.1) (Z x.1)
  let clipped (x : SketchQuery A) := finiteSketchClipRead (c x.1).Rbar (d x.1) (X x.1)
  let θ (x : SketchQuery A) := x.2.1.2.map (listPoint (c x.1).score.dimension)
  have hLevel : ComputableInPolyTime (fun x : SketchQuery A => (x.2.1.1 : ℚ)) (encSketchQuery encA) encRat :=
    ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp data.fst'.fst')
  have hθ : ComputableInPolyTime (fun x : SketchQuery A => (θ x).map List.ofFn)
      (encSketchQuery encA) (encOption (encList encRat)) := by
    let arg := ComputableInPolyTime.fst (encSketchQuery encA) (encList encRat)
    let v := ComputableInPolyTime.snd (encSketchQuery encA) (encList encRat)
    refine (data.fst'.snd'.optionElimWithInput (encC := encOption (encList encRat)) (body := fun x v => some (List.ofFn (listPoint
      (c x.1).score.dimension v))) (ComputableInPolyTime.const none) ?_).of_enc_eq fun x => ?_
    · exact (ComputableInPolyTime.optionSome (encList encRat)).comp
        (ofFn_listPoint_polyTime (hq.comp (read.comp arg)) v)
    · dsimp only [θ]
      cases x.2.1.2 <;> rfl
  have hAccuracy := ComputableInPolyTime.ite data.fst'.snd'.optionIsSome
    (ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_div'
      (offsetMesh_polyTime (hWidth.comp read)) (ComputableInPolyTime.const 2)) (ComputableInPolyTime.const 4))
    (ComputableInPolyTime.const ((1 / 32) / 32))
  let F := encPair (encSketchQuery encA) encUnary
  let G := encPair F encUnary
  let fa := ComputableInPolyTime.fst (encSketchQuery encA) encUnary
  let fb := ComputableInPolyTime.fst F encUnary
  let fc := ComputableInPolyTime.fst G encUnary
  let r := ComputableInPolyTime.snd (encSketchQuery encA) encUnary
  let i := ComputableInPolyTime.snd F encUnary
  let j := ComputableInPolyTime.snd G encUnary
  let packData := ((read.comp (fa.comp fb)).prod (r.comp fb)).prod i
  let packZ := (((read.comp (fa.comp (fb.comp fc))).prod (r.comp (fb.comp fc))).prod (i.comp fc)).prod j
  have hClipped : ComputableInPolyTime (fun x : (SketchQuery A × ℕ) × ℕ => clipped x.1.1 x.1.2 x.2)
      G encRat := (finiteSketchClipRead_polyTime hFar hd' hX).comp packData
  have hZread : ComputableInPolyTime (fun x : ((SketchQuery A × ℕ) × ℕ) × ℕ =>
      Zread x.1.1.1.1 x.1.1.2 x.1.2 x.2) (encPair G encUnary) encRat := hRead.comp packZ
  have hRows : ComputableInPolyTime (fun x : SketchQuery A =>
      (certificateBlocks (hp x) (clipped x) (z x) x.2.1.1 x.2.2 (θ x)).map affineBlockRows)
      (encSketchQuery encA) (encList encAffineBlockRows) :=
    certificateBlocks_polyTime (p := hp) (Z := z) (Zread := fun x => Zread x.1) (X := clipped)
      (hB.comp read) (hq.comp read) (hn.comp read) (hd.comp read) (ht.comp read) (hD.comp read)
      (fun x => hBD x.1) (fun x => hBE x.1) (fun x => hBM x.1) (fun x => hBP x.1)
      hClipped hZread (fun x => hZ x.1) hLevel data.snd' hθ (hi.comp read) (hR.comp read)
      (hη.comp read) (hν.comp read) (hM.comp read) (hU.comp read) (hG.comp read) (hCov.comp read)
  have hSize : ComputableInPolyTime (fun x => (c x).certificate.layout.size) encA encUnary :=
    RawCertificate.layoutSize_polyTime hB hn hd ht
      (fun x => (Nat.div_le_self _ _).trans ((le_max_right _ _).trans (hBD x)))
      (fun x => (Nat.pow_le_pow_right (by omega) (Nat.div_le_self _ _)).trans (hBM x))
  have hExponents := momentExponents_polyTime hB hSize hD
    (fun x => (le_max_left _ _).trans (hBD x)) hBE
  have hMom : ComputableInPolyTime (fun x => (c x).certificate.moments) encA encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp hExponents
  refine (solveCertificateAt_polyTime_of_rows hC hsolver (hMom.comp read)
    (hM.comp read) (hν.comp read) data.snd' hAccuracy hRows).of_enc_eq fun x => ?_
  rfl

theorem finiteSketchWithMap_polyTime_of_query {ks kc : ℕ} {S C A : Type} [Finite S] [Finite C]
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    {encA : A ↪ List Bool} {c : A → FiniteStageParameters} {d : A → ℕ}
    {solve : SoS.Solver.Input → SoS.Solver.Output}
    {X : A → Output} {hscore : ∀ x, (c x).score.dimension = (c x).signsSide ^ 2}
    {Z : (x : A) → Fin ((c x).signsSide ^ 2) → Fin (d x) → Fin (d x) → ℚ}
    {inverse : A → ℕ} {tape : A → List Bool}
    (hd : ComputableInPolyTime (fun x => (c x).score.dimension) encA encUnary)
    (hk : ComputableInPolyTime (fun x => (c x).score.levels) encA encUnary)
    (he : ComputableInPolyTime (fun x => (c x).score.epsilon) encA encRat)
    (heV : ∀ x, 0 < (c x).score.epsilon ∧ (c x).score.epsilon ≤ 1)
    (hr : ComputableInPolyTime (fun x => (c x).score.radius) encA encRat)
    (hη : ComputableInPolyTime (fun x => (c x).score.tolerance) encA encRat)
    (hν : ComputableInPolyTime (fun x => (c x).score.slack) encA encRat)
    (hw : ComputableInPolyTime (fun x => (c x).offsetWidth) encA encUnary)
    (hI : ComputableInPolyTime inverse encA encUnary) (hIB : ∀ x, 1 / (c x).score.lambda ≤ (inverse x : ℚ))
    (hq : ComputableInPolyTime (fun x => (c x).scoreDrawWidth) encA encUnary)
    (hCount : ComputableInPolyTime (fun x => (c x).countCalls) encA encUnary)
    (hc : ComputableInPolyTime (fun x => (c x).countWidth) encA encUnary)
    (ht : ComputableInPolyTime tape encA encBits)
    (hQuery : ComputableInPolyTime (fun x : SketchQuery A =>
      let c' := c x.1
      (solveCertificateAt solve c'.certificate (finiteSketchClipRead c'.Rbar (d x.1) (X x.1))
        (finiteSketchMapRead c' (d x.1) (hscore x.1) (Z x.1))
        x.2.1.1 x.2.2 (if x.2.1.2.isSome then (offsetMesh c'.offsetWidth / 2) / 4 else (1 / 32) / 32)
        (x.2.1.2.map (listPoint c'.score.dimension))).map List.ofFn)
      (encSketchQuery encA) (encOption (encList encRat)))
    (hSketch : ComputableInPolyTime (fun x => List.ofFn fun r : Fin (c x).score.dimension =>
      affineScalarRows (rawAffine (c x).certificate.layout.size (c x).certificate.degree
        (rawSketch (c x).certificate.layout (finiteSketchMapRead (c x) (d x) (hscore x) (Z x)) r)))
      encA (encList encAffineScalarRows))
    (hm : ComputableInPolyTime (fun x => (c x).certificate.moments) encA encUnary) :
    ComputableInPolyTime (fun x => List.ofFn (finiteSketchWithMap sample count solve
      (c x) (d x) (X x) (tape x) (hscore x) (Z x))) encA (encList encRat) := by
  refine finiteSketchWithMap_polyTime_of_tests sample count hd hk he heV hr hη hν hw hI hIB hq
    hCount hc ht ?_ ?_ hSketch hm
  · let left := ComputableInPolyTime.fst (encPair encA encUnary) encRat
    let threshold := ComputableInPolyTime.snd (encPair encA encUnary) encRat
    have hp : ComputableInPolyTime (fun x : (A × ℕ) × ℚ => (x.1.1, (x.1.2, none), x.2))
        (encPair (encPair encA encUnary) encRat) (encSketchQuery encA) :=
      (left.fst').prod
        (((left.snd').prod (ComputableInPolyTime.const none)).prod threshold)
    exact hQuery.comp hp
  · let elevel := encPair encUnary (encList encRat)
    let e := encPair encA elevel
    let left := ComputableInPolyTime.fst e encRat
    let threshold := ComputableInPolyTime.snd e encRat
    let params := left.snd'
    have hp : ComputableInPolyTime (fun x : (A × (ℕ × List ℚ)) × ℚ =>
        (x.1.1, (x.1.2.1, some x.1.2.2), x.2))
        (encPair e encRat) (encSketchQuery encA) :=
      (left.fst').prod ((params.fst'.prod
        ((ComputableInPolyTime.optionSome (encList encRat)).comp params.snd')).prod threshold)
    refine ((hQuery.comp hp).optionIsSome).of_enc_eq fun x => ?_
    apply congrArg encBool
    change (solveCertificateAt _ _ _ _ _ _ _ _).isSome =
      (Option.map List.ofFn (solveCertificateAt _ _ _ _ _ _ _ _)).isSome
    simp only [Option.isSome_map, Option.isSome_some, ite_true, Option.map_some]

/-- The complete deterministic implementation of the first-stage sampler on the packed,
publicly padded input. -/
theorem finiteSketchWithMap_polyTime {ks kc : ℕ} {S C A : Type} [Finite S] [Finite C]
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    {Csolve : ℕ} (hC : 1 ≤ Csolve)
    {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolver : ComputableInTimeAndSpace solve SoS.Solver.encInput SoS.Solver.encOutput
      (SoS.Solver.timeBound Csolve) (fun x => SoS.Solver.timeBound Csolve x + (SoS.Solver.encInput x).length))
    {encA : A ↪ List Bool} {c : A → FiniteStageParameters} {d : A → ℕ}
    {X : A → Output} {hscore : ∀ x, (c x).score.dimension = (c x).signsSide ^ 2}
    {Z : (x : A) → Fin ((c x).signsSide ^ 2) → Fin (d x) → Fin (d x) → ℚ}
    {B : A → ℕ} {Zread : A → ℕ → ℕ → ℕ → ℚ} {inverse : A → ℕ} {tape : A → List Bool}
    (hB : ComputableInPolyTime B encA encUnary)
    (hq : ComputableInPolyTime (fun x => (c x).score.dimension) encA encUnary)
    (hn : ComputableInPolyTime (fun x => (c x).certificate.layout.records) encA encUnary)
    (hd : ComputableInPolyTime (fun x => (c x).certificate.layout.dimension) encA encUnary)
    (ht : ComputableInPolyTime (fun x => (c x).certificate.layout.order) encA encUnary)
    (hD : ComputableInPolyTime (fun x => (c x).certificate.degree) encA encUnary)
    (hBD : ∀ x, max (c x).certificate.degree (c x).certificate.layout.order ≤ B x)
    (hBE : ∀ x, ((c x).certificate.layout.size + 1) ^ (c x).certificate.degree ≤ B x)
    (hBM : ∀ x, ((c x).certificate.layout.dimension + 1) ^ (c x).certificate.layout.order ≤ B x)
    (hBP : ∀ x, (2 * (c x).certificate.layout.dimension) ^ (c x).certificate.layout.order ≤ B x)
    (hRead : ComputableInPolyTime (fun x : ((A × ℕ) × ℕ) × ℕ => Zread x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encPair (encPair (encPair encA encUnary) encUnary) encUnary) encRat)
    (hZ : ∀ x (r : Fin (c x).score.dimension) i j, Zread x r i j =
      finiteSketchMapRead (c x) (d x) (hscore x) (Z x) r i j)
    (hWidth : ComputableInPolyTime (fun x => (c x).offsetWidth) encA encUnary)
    (hd' : ComputableInPolyTime d encA encUnary)
    (hX : ComputableInPolyTime X encA encOutput)
    (hFar : ComputableInPolyTime (fun x => (c x).Rbar) encA encRat)
    (hi : ComputableInPolyTime (fun x => (c x).certificate.inliers) encA encRat)
    (hR : ComputableInPolyTime (fun x => (c x).certificate.R) encA encRat)
    (hη : ComputableInPolyTime (fun x => (c x).certificate.eta) encA encRat)
    (hν : ComputableInPolyTime (fun x => (c x).certificate.nu) encA encRat)
    (hM : ComputableInPolyTime (fun x => (c x).certificate.momentRadius) encA encRat)
    (hU : ComputableInPolyTime (fun x => (c x).certificate.momentUpper) encA encRat)
    (hG : ComputableInPolyTime (fun x => (c x).certificate.momentGramScale) encA encRat)
    (hCov : ComputableInPolyTime (fun x => (c x).certificate.covarianceUpper) encA encRat)
    (hk : ComputableInPolyTime (fun x => (c x).score.levels) encA encUnary)
    (he : ComputableInPolyTime (fun x => (c x).score.epsilon) encA encRat)
    (heV : ∀ x, 0 < (c x).score.epsilon ∧ (c x).score.epsilon ≤ 1)
    (hr : ComputableInPolyTime (fun x => (c x).score.radius) encA encRat)
    (hScoreη : ComputableInPolyTime (fun x => (c x).score.tolerance) encA encRat)
    (hScoreν : ComputableInPolyTime (fun x => (c x).score.slack) encA encRat)
    (hI : ComputableInPolyTime inverse encA encUnary) (hIB : ∀ x, 1 / (c x).score.lambda ≤ (inverse x : ℚ))
    (hDraw : ComputableInPolyTime (fun x => (c x).scoreDrawWidth) encA encUnary)
    (hCount : ComputableInPolyTime (fun x => (c x).countCalls) encA encUnary)
    (hClock : ComputableInPolyTime (fun x => (c x).countWidth) encA encUnary)
    (hTape : ComputableInPolyTime tape encA encBits) :
    ComputableInPolyTime (fun x => List.ofFn (finiteSketchWithMap sample count solve
      (c x) (d x) (X x) (tape x) (hscore x) (Z x))) encA (encList encRat) := by
  have hSize : ComputableInPolyTime (fun x => (c x).certificate.layout.size) encA encUnary :=
    RawCertificate.layoutSize_polyTime hB hn hd ht
      (fun x => (Nat.div_le_self _ _).trans ((le_max_right _ _).trans (hBD x)))
      (fun x => (Nat.pow_le_pow_right (by omega) (Nat.div_le_self _ _)).trans (hBM x))
  have hExponents := momentExponents_polyTime hB hSize hD
    (fun x => (le_max_left _ _).trans (hBD x)) hBE
  have hMom : ComputableInPolyTime (fun x => (c x).certificate.moments) encA encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp hExponents
  have hSketch := sketchAffineRows_polyTime (p := fun x => (c x).certificate)
    (Z := fun x => finiteSketchMapRead (c x) (d x) (hscore x) (Z x)) (Zread := Zread)
    hq hn hd hSize hExponents hRead hZ
  have hQuery := certificateSketch_testCompiler hC hsolver (c := c) (d := d)
    (X := X) (hscore := hscore) (Z := Z) (Zread := Zread)
    hB hq hn hd ht hD hBD hBE hBM hBP hRead hZ hWidth hd' hX hFar hi hR hη hν hM hU hG hCov
  exact finiteSketchWithMap_polyTime_of_query sample count (c := c) (d := d)
    (X := X) (hscore := hscore) (Z := Z) hq hk he heV hr hScoreη hScoreν hWidth hI hIB hDraw
    hCount hClock hTape hQuery hSketch hMom

end ListDecoding
