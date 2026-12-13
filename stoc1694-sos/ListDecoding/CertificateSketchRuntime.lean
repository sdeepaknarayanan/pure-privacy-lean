module

public import ListDecoding.ScoreComponentRuntime
public import ListDecoding.ScoreOptimizersRuntime
public import ListDecoding.CertificateArrowRuntime

/-! Assemble bounded score sampling with the exact certificate search and center readout. -/

@[expose] public section

open Turing.MultiTapeTM MaxCut.TM

set_option maxHeartbeats 2500000

namespace ListDecoding

theorem certificateLowBall_range {q : ℕ} (solve : SoS.Solver.Input → SoS.Solver.Output)
    (p : CertificateProgramParams) (X : ℕ → ℕ → ℚ) (Z : Fin q → ℕ → ℕ → ℚ)
    (level cap accuracy : ℚ) (hc : 0 ≤ cap) :
    0 ≤ (certificateLowBall solve p X Z level cap accuracy).1 ∧
      (certificateLowBall solve p X Z level cap accuracy).1 ≤ cap := by
  let test (T : ℚ) := solveCertificateAt solve p X Z level T (accuracy / 32) none
  let step := scoreBisectionSteps cap (accuracy / 32)
  let hi := (scoreInterval (fun T => (test T).isSome) cap step).2
  rcases scoreInterval_bounds (fun T => (test T).isSome) hc step with ⟨h₁, h₂, h₃⟩
  have hHi : 0 ≤ hi ∧ hi ≤ cap := ⟨h₁.trans h₂, h₃⟩
  unfold certificateLowBall
  let answer := match test cap with
    | none => (cap, (0 : QPoint q))
    | some _ => if cap ≤ hi + accuracy / 16 then (cap, 0) else
      match test hi with
      | none => (cap, 0)
      | some x => (hi, fun r => evalAffineScalar
        (rawAffine p.layout.size p.degree (rawSketch p.layout Z r)) x)
  change 0 ≤ answer.1 ∧ answer.1 ≤ cap
  unfold answer
  cases h : test cap <;> dsimp only
  · exact ⟨hc, le_rfl⟩
  · by_cases hh : cap ≤ hi + accuracy / 16
    · simp only [hh, ite_true]
      exact ⟨hc, le_rfl⟩
    · simp only [hh, ite_false]
      cases test hi <;> first | exact ⟨hc, le_rfl⟩ | exact hHi

theorem evalSketchRows_polyTime {A : Type} {encA : A ↪ List Bool}
    {p : A → CertificateProgramParams} {q : A → ℕ} {Z : (a : A) → Fin (q a) → ℕ → ℕ → ℚ}
    (hRows : ComputableInPolyTime (fun x => List.ofFn fun r : Fin (q x) =>
      affineScalarRows (rawAffine (p x).layout.size (p x).degree (rawSketch (p x).layout (Z x) r)))
      encA (encList encAffineScalarRows))
    (hm : ComputableInPolyTime (fun x => (p x).moments) encA encUnary) :
    ComputableInPolyTime (fun x : A × List ℚ => List.ofFn fun r : Fin (q x.1) =>
      evalAffineScalar (rawAffine (p x.1).layout.size (p x.1).degree (rawSketch (p x.1).layout (Z x.1) r))
        (listPoint (p x.1).moments x.2)) (encPair encA (encList encRat)) (encList encRat) := by
  let e := encPair encA (encList encRat)
  let read := ComputableInPolyTime.fst encA (encList encRat)
  let list := ComputableInPolyTime.snd encA (encList encRat)
  let f := ComputableInPolyTime.fst e encUnary
  let j := ComputableInPolyTime.snd e encUnary
  have hPoint : ComputableInPolyTime (fun x : A × List ℚ =>
      List.ofFn (listPoint (p x.1).moments x.2)) e (encList encRat) := by
    have hGet : ComputableInPolyTime (fun x : (A × List ℚ) × ℕ => x.1.2.getD x.2 0)
        (encPair e encUnary) encRat :=
      (ComputableInPolyTime.listGetD (encA := encRat) (encL := encList encRat) 0).comp
        ((list.comp f).prod j)
    refine (ComputableInPolyTime.mapWithInput (f := fun x j => x.2.getD j 0)
      (ComputableInPolyTime.range.comp (hm.comp read)) hGet).of_enc_eq fun x => ?_
    apply congrArg (encList encRat)
    simp only [Function.comp_apply, List.ofFn_eq_map]
    rw [← map_finRange]
    rfl
  let pack := ComputableInPolyTime.fst e encAffineScalarRows
  let row := ComputableInPolyTime.snd e encAffineScalarRows
  let entry (x : A × List ℚ) (row : AffineScalarRows) :=
    evalAffineScalarList row.1 row.2 (List.ofFn (listPoint (p x.1).moments x.2))
  refine (ComputableInPolyTime.mapWithInput (f := entry) (hRows.comp read)
    (evalAffineScalarList_polyTime row.fst' row.snd' (hPoint.comp pack))).of_enc_eq fun x => ?_
  apply congrArg (encList encRat)
  simp only [entry, Function.comp_apply, List.map_ofFn, Function.comp_def, affineScalarRows,
    ]
  apply congrArg List.ofFn
  funext r
  exact (evalAffineScalarList_eq _ _).symm

theorem runCertificateSketch_polyTime_of_search {ks kc : ℕ} {S C A : Type} [Finite S] [Finite C]
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    {encA : A ↪ List Bool} {p : A → ScoreSamplerParameters} {c : A → CertificateProgramParams}
    {solve : SoS.Solver.Input → SoS.Solver.Output}
    {X : A → ℕ → ℕ → ℚ} {Z : (x : A) → Fin (p x).dimension → ℕ → ℕ → ℚ}
    {width q clock inverse : A → ℕ} {offset counts tape : A → List Bool}
    (hd : ComputableInPolyTime (fun a => (p a).dimension) encA encUnary)
    (hk : ComputableInPolyTime (fun a => (p a).levels) encA encUnary)
    (he : ComputableInPolyTime (fun a => (p a).epsilon) encA encRat)
    (heV : ∀ a, 0 < (p a).epsilon ∧ (p a).epsilon ≤ 1)
    (hr : ComputableInPolyTime (fun a => (p a).radius) encA encRat)
    (hη : ComputableInPolyTime (fun a => (p a).tolerance) encA encRat)
    (hν : ComputableInPolyTime (fun a => (p a).slack) encA encRat)
    (hw : ComputableInPolyTime width encA encUnary) (ho : ComputableInPolyTime offset encA encBits)
    (hI : ComputableInPolyTime inverse encA encUnary) (hIB : ∀ x, 1 / (p x).lambda ≤ (inverse x : ℚ))
    (hq : ComputableInPolyTime q encA encUnary) (hc : ComputableInPolyTime clock encA encUnary)
    (hn : ComputableInPolyTime counts encA encBits) (ht : ComputableInPolyTime tape encA encBits)
    (hLow : ComputableInPolyTime (fun x : A × ℕ =>
      let result := certificateLowBall solve (c x.1) (X x.1) (Z x.1) x.2 ((p x.1).cap x.2) (1 / 32)
      (result.1, List.ofFn result.2))
      (encPair encA encUnary) (encPair encRat (encList encRat)))
    (hEst : ComputableInPolyTime (fun x : A × (ℕ × List ℚ) =>
      estimateCertificateDeficit solve (c x.1) (X x.1) (Z x.1) x.2.1 ((p x.1).cap x.2.1)
        (offsetMesh (width x.1) / 2) (listPoint (p x.1).dimension x.2.2))
      (encPair encA (encPair encUnary (encList encRat))) encRat) :
    ComputableInPolyTime (fun x => List.ofFn (runCertificateSketch sample count solve (p x) (c x)
      (X x) (Z x) (width x) (q x) (scoreOffsetTape (width x) (offset x))
      (scoreOffsetTape (clock x) (counts x)) (tape x))) encA (encList encRat) := by
  let s (x : A) : ScoreDensitySchedule (p x) := ⟨width x,
    fun k => certificateLowBall solve (c x) (X x) (Z x) k ((p x).cap k) (1 / 32),
    fun k θ => estimateCertificateDeficit solve (c x) (X x) (Z x) k ((p x).cap k)
      (offsetMesh (width x) / 2) θ, offset x⟩
  have hRange (x : A) (k : ℕ) : 0 ≤ ((s x).lowBall k).1 ∧ ((s x).lowBall k).1 ≤ (p x).cap k := by
    apply certificateLowBall_range
    unfold ScoreSamplerParameters.cap ScoreSamplerParameters.lambda
    have := (heV x).1
    positivity
  let row (x : A × ℕ) := 8 * ((x.2 + 1) + inverse x.1)
  let left := ComputableInPolyTime.fst encA encUnary
  let right := ComputableInPolyTime.snd encA encUnary
  have hRow : ComputableInPolyTime row (encPair encA encUnary) encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 8)
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' right (ComputableInPolyTime.const 1))
        (hI.comp left))
  exact runScoreSampler_polyTime_of_oracleSearch sample count (s := s) hd hk he heV hr hη hν hw ho hRow
    (fun x k => scoreRowLast_le (s x) k (inverse x) (hIB x) (hRange x (k + 1)).1)
    hq hc hn ht hLow hRange hEst

end ListDecoding
