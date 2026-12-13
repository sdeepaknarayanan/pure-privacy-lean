module

public import ListDecoding.CertificateSketchRuntime

/-! Bit readers for the first-stage input and the exact sketch sampler. -/

@[expose] public section

open Turing.MultiTapeTM MaxCut.TM

set_option maxHeartbeats 2000000

namespace ListDecoding

def finiteSketchClipRead (R : ℚ) (d : ℕ) (X : Output) (i j : ℕ) : ℚ :=
  if hj : j < d then (clipPoint R (listPoint d (X.getD i []))) ⟨j, hj⟩ else 0

def finiteSketchMapRead (c : FiniteStageParameters) (d : ℕ)
    (hscore : c.score.dimension = c.signsSide ^ 2)
    (Z : Fin (c.signsSide ^ 2) → Fin d → Fin d → ℚ)
    (r : Fin c.score.dimension) (i j : ℕ) : ℚ :=
  if hi : i < d then if hj : j < d then Z (Fin.cast hscore r) ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

theorem finiteSketchClipRead_polyTime {A : Type} {encA : A ↪ List Bool}
    {R : A → ℚ} {d : A → ℕ} {X : A → Output}
    (hR : ComputableInPolyTime R encA encRat) (hd : ComputableInPolyTime d encA encUnary)
    (hX : ComputableInPolyTime X encA encOutput) :
    ComputableInPolyTime (fun x : (A × ℕ) × ℕ => finiteSketchClipRead (R x.1.1) (d x.1.1) (X x.1.1) x.1.2 x.2)
      (encPair (encPair encA encUnary) encUnary) encRat := by
  let e := encPair encA encUnary
  let e' := encPair e encUnary
  let read := ComputableInPolyTime.fst encA encUnary
  let parent := ComputableInPolyTime.fst e encUnary
  let source := read.comp parent
  let j := ComputableInPolyTime.snd e encUnary
  let i := ComputableInPolyTime.snd encA encUnary
  let D := hd.comp source
  have hX' : ComputableInPolyTime X encA (encList (encList encRat)) := hX.of_enc_eq fun _ => rfl
  let rows := (ComputableInPolyTime.listGetD (encA := encList encRat)
    (encL := encList (encList encRat)) []).comp ((hX'.comp read).prod i)
  have get {B : Type} {encB : B ↪ List Bool} {row : B → List ℚ} {i : B → ℕ}
      (hr : ComputableInPolyTime row encB (encList encRat))
      (hi : ComputableInPolyTime i encB encUnary) :
      ComputableInPolyTime (fun x => (row x).getD (i x) 0) encB encRat :=
    (ComputableInPolyTime.listGetD (encA := encRat) (encL := encList encRat) 0).comp (hr.prod hi)
  have norm : ComputableInPolyTime (fun x : A × ℕ =>
      rationalNormSq (listPoint (d x.1) ((X x.1).getD x.2 []))) e encRat := by
    let atInput := ComputableInPolyTime.fst e encUnary
    let col := ComputableInPolyTime.snd e encUnary
    have hSq := ComputableInPolyTime.rat_pow' (get (rows.comp atInput) col) (ComputableInPolyTime.const 2)
    have hSq' : ComputableInPolyTime (fun x : (A × ℕ) × ℕ =>
        (((X x.1.1).getD x.1.2 []).getD x.2 0) ^ 2) (encPair e encUnary) encRat := hSq
    refine (ratSum_polyTime.comp (ComputableInPolyTime.mapWithInput
      (f := fun x j => (((X x.1).getD x.2 []).getD j 0) ^ 2)
      (ComputableInPolyTime.range.comp (hd.comp read)) hSq')).of_enc_eq fun x => ?_
    apply congrArg encRat
    unfold rationalNormSq listPoint
    simp only [Function.comp_apply, List.ofFn_eq_map]
    rw [← map_finRange]
  have hCoord := get (rows.comp parent) j
  have hClip := ComputableInPolyTime.rat_le' (norm.comp parent)
    (ComputableInPolyTime.rat_pow' (hR.comp source) (ComputableInPolyTime.const 2))
  exact (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' j D)
    (ComputableInPolyTime.ite hClip hCoord (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.const 0)).of_enc_eq fun x => by
      apply congrArg encRat
      simp only [Function.comp_apply, decide_eq_true_eq]
      by_cases hj : x.2 < d x.1.1
      · rw [finiteSketchClipRead, dite_eq_left hj, ite_eq_left hj, clipPoint]
        split <;> rfl
      · rw [finiteSketchClipRead, dite_eq_right hj, ite_eq_right hj]

def signMapPackedRead (side d : ℕ) (tape : List Bool) (r i j : ℕ) : ℚ :=
  if i < d ∧ j < d then
    (if tape.getD (j + d * i + d * d * r) false then 1 else -1) / side
  else 0

theorem signMapPackedRead_polyTime {A : Type} {encA : A ↪ List Bool}
    {side d : A → ℕ} {tape : A → List Bool}
    (hSide : ComputableInPolyTime side encA encUnary) (hd : ComputableInPolyTime d encA encUnary)
    (hTape : ComputableInPolyTime tape encA encBits) :
    ComputableInPolyTime (fun x : ((A × ℕ) × ℕ) × ℕ => signMapPackedRead (side x.1.1.1) (d x.1.1.1)
      (tape x.1.1.1) x.1.1.2 x.1.2 x.2)
      (encPair (encPair (encPair encA encUnary) encUnary) encUnary) encRat := by
  let e := encPair encA encUnary
  let e' := encPair e encUnary
  let p₂ := ComputableInPolyTime.fst e' encUnary
  let p₁ := (ComputableInPolyTime.fst e encUnary).comp p₂
  let source := (ComputableInPolyTime.fst encA encUnary).comp p₁
  let r := (ComputableInPolyTime.snd encA encUnary).comp p₁
  let i := (ComputableInPolyTime.snd e encUnary).comp p₂
  let j := ComputableInPolyTime.snd e' encUnary
  let D := hd.comp source
  have index := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' j (ComputableInPolyTime.unary_mul' D i))
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_mul' D D) r)
  have hb := (ComputableInPolyTime.listGetD (encA := encBool) (encL := encBits) false).comp
    ((hTape.comp source).prod index)
  have value := ComputableInPolyTime.ite hb (ComputableInPolyTime.const (encOut := encRat) 1)
    (ComputableInPolyTime.const (-1))
  have hvalue := ComputableInPolyTime.rat_div' value (ComputableInPolyTime.rat_natCast.comp
    (ComputableInPolyTime.unary_to_binary.comp (hSide.comp source)))
  exact (ComputableInPolyTime.ite (ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.unary_lt' i D).prod (ComputableInPolyTime.unary_lt' j D))) hvalue
    (ComputableInPolyTime.const 0)).of_enc_eq fun x => by
      simp only [signMapPackedRead, Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]

theorem signMapPackedRead_eq (c : FiniteStageParameters) (d : ℕ) (tape : List Bool)
    (hscore : c.score.dimension = c.signsSide ^ 2) (r : Fin c.score.dimension) (i j : ℕ) :
    signMapPackedRead c.signsSide d tape r i j =
      finiteSketchMapRead c d hscore
        (MaxCut.signZ c.signsSide (MaxCut.signsOf (c.signsSide ^ 2) d tape)) r i j := by
  unfold signMapPackedRead finiteSketchMapRead
  by_cases hi : i < d
  · by_cases hj : j < d
    · rw [ite_eq_left ⟨hi, hj⟩, dite_eq_left hi, dite_eq_left hj]
      rfl
    · rw [ite_eq_right (fun h => hj h.2), dite_eq_left hi, dite_eq_right hj]
  · rw [ite_eq_right (fun h => hi h.1), dite_eq_right hi]

theorem finiteSketchWithMap_polyTime_of_searches {ks kc : ℕ} {S C A : Type} [Finite S] [Finite C]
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
    (hLow : ComputableInPolyTime (fun x : A × ℕ =>
      let c' := c x.1
      let result := certificateLowBall solve c'.certificate (finiteSketchClipRead c'.Rbar (d x.1) (X x.1))
        (finiteSketchMapRead c' (d x.1) (hscore x.1) (Z x.1))
        x.2 (c'.score.cap x.2) (1 / 32)
      (result.1, List.ofFn result.2))
      (encPair encA encUnary) (encPair encRat (encList encRat)))
    (hEst : ComputableInPolyTime (fun x : A × (ℕ × List ℚ) =>
      let c' := c x.1
      estimateCertificateDeficit solve c'.certificate (finiteSketchClipRead c'.Rbar (d x.1) (X x.1))
        (finiteSketchMapRead c' (d x.1) (hscore x.1) (Z x.1))
        x.2.1 (c'.score.cap x.2.1) (offsetMesh c'.offsetWidth / 2)
        (listPoint c'.score.dimension x.2.2))
      (encPair encA (encPair encUnary (encList encRat))) encRat) :
    ComputableInPolyTime (fun x => List.ofFn (finiteSketchWithMap sample count solve
      (c x) (d x) (X x) (tape x) (hscore x) (Z x))) encA (encList encRat) := by
  have hOffsetBudget := ComputableInPolyTime.unary_mul' hk hw
  have hCoBudget := ComputableInPolyTime.unary_mul' hCount hc
  have hOffset := ComputableInPolyTime.bitsTakeWithInput ht hOffsetBudget
  have hCountTape := ComputableInPolyTime.bitsDropWithInput ht hOffsetBudget
  have hCounts := ComputableInPolyTime.bitsTakeWithInput hCountTape hCoBudget
  have hDraw := ComputableInPolyTime.bitsDropWithInput hCountTape hCoBudget
  exact runCertificateSketch_polyTime_of_search sample count hd hk he heV hr hη hν hw hOffset
    hI hIB hq hc hCounts hDraw hLow hEst

theorem finiteSketchWithMap_polyTime_of_tests {ks kc : ℕ} {S C A : Type} [Finite S] [Finite C]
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
    (hLow : ComputableInPolyTime (fun x : (A × ℕ) × ℚ =>
      let c' := c x.1.1
      (solveCertificateAt solve c'.certificate (finiteSketchClipRead c'.Rbar (d x.1.1) (X x.1.1))
        (finiteSketchMapRead c' (d x.1.1) (hscore x.1.1) (Z x.1.1))
        x.1.2 x.2 ((1 / 32) / 32) none).map List.ofFn)
      (encPair (encPair encA encUnary) encRat) (encOption (encList encRat)))
    (hEst : ComputableInPolyTime (fun x : (A × (ℕ × List ℚ)) × ℚ =>
      let c' := c x.1.1
      (solveCertificateAt solve c'.certificate (finiteSketchClipRead c'.Rbar (d x.1.1) (X x.1.1))
        (finiteSketchMapRead c' (d x.1.1) (hscore x.1.1) (Z x.1.1))
        x.1.2.1 x.2 ((offsetMesh c'.offsetWidth / 2) / 4)
        (some (listPoint c'.score.dimension x.1.2.2))).isSome)
      (encPair (encPair encA (encPair encUnary (encList encRat))) encRat) encBool)
    (hSketch : ComputableInPolyTime (fun x => List.ofFn fun r : Fin (c x).score.dimension =>
      affineScalarRows (rawAffine (c x).certificate.layout.size (c x).certificate.degree
        (rawSketch (c x).certificate.layout (finiteSketchMapRead (c x) (d x) (hscore x) (Z x)) r)))
      encA (encList encAffineScalarRows))
    (hm : ComputableInPolyTime (fun x => (c x).certificate.moments) encA encUnary) :
    ComputableInPolyTime (fun x => List.ofFn (finiteSketchWithMap sample count solve
      (c x) (d x) (X x) (tape x) (hscore x) (Z x))) encA (encList encRat) := by
  let clipped (x : A) := finiteSketchClipRead (c x).Rbar (d x) (X x)
  let z (x : A) := finiteSketchMapRead (c x) (d x) (hscore x) (Z x)
  let left := ComputableInPolyTime.fst encA encUnary
  let level := ComputableInPolyTime.snd encA encUnary
  let p (x : A) := (c x).certificate
  let e := encPair (encPair encA encUnary) (encList encRat)
  have hEval := evalSketchRows_polyTime (p := p) (q := fun x => (c x).score.dimension) (Z := z) hSketch hm
  have hRead : ComputableInPolyTime (fun x : (A × ℕ) × List ℚ => (x.1.1, x.2))
      e (encPair encA (encList encRat)) :=
    (left.comp (ComputableInPolyTime.fst (encPair encA encUnary) (encList encRat))).prod
      (ComputableInPolyTime.snd (encPair encA encUnary) (encList encRat))
  have hLow' := certificateLowBall_polyTime (encA := encPair encA encUnary) solve
    (p := fun x : A × ℕ => p x.1) (q := fun x => (c x.1).score.dimension)
    (X := fun x => clipped x.1) (Z := fun x => z x.1) (level := fun x => x.2)
    (cap := fun x => (c x.1).score.cap x.2) (accuracy := fun _ => (1 / 32 : ℚ))
    (hd.comp left) (scoreCap_polyTime (p := fun x : A × ℕ => (c x.1).score) (he.comp left) level)
    (ComputableInPolyTime.const (1 / 32)) hLow (hEval.comp hRead)
  let a := ComputableInPolyTime.fst encA (encPair encUnary (encList encRat))
  let b := ComputableInPolyTime.snd encA (encPair encUnary (encList encRat))
  have hEst' := estimateCertificateDeficit_polyTime
    (encA := encPair encA (encPair encUnary (encList encRat))) solve
    (p := fun x : A × (ℕ × List ℚ) => p x.1) (q := fun x => (c x.1).score.dimension)
    (X := fun x => clipped x.1) (Z := fun x => z x.1) (level := fun x => x.2.1)
    (cap := fun x => (c x.1).score.cap x.2.1)
    (accuracy := fun x => offsetMesh (c x.1).offsetWidth / 2)
    (center := fun x => listPoint (c x.1).score.dimension x.2.2)
    (scoreCap_polyTime (p := fun x : A × (ℕ × List ℚ) => (c x.1).score) (he.comp a) b.fst')
    (ComputableInPolyTime.rat_div' (offsetMesh_polyTime (hw.comp a)) (ComputableInPolyTime.const 2)) hEst
  exact finiteSketchWithMap_polyTime_of_searches sample count (c := c) (d := d) (X := X)
    (hscore := hscore) (Z := Z) hd hk he heV hr hη hν hw hI hIB hq hCount hc ht hLow' hEst'

end ListDecoding
