module

public import ListDecoding.BlockSolverIntegration
public import ListDecoding.AffineBlocksRuntime
public import ListDecoding.ScoreBisectionRuntime
public import ListDecoding.BlockReadoutRuntime
public import ListDecoding.ProjectionRuntime
public import ListDecoding.CertificateArrowRuntime
public import ListDecoding.RawCertificateRuntime

/-! Exact affine calls and optimal-spread search in the block decoder. -/

@[expose] public section

open Turing.MultiTapeTM MaxCut.TM

namespace ListDecoding

theorem blockSearchAtRows_polyTime {C : ℕ} (hC : 1 ≤ C)
    {solve : SoS.Solver.Input → SoS.Solver.Output}
    (hsolver : ComputableInTimeAndSpace solve SoS.Solver.encInput SoS.Solver.encOutput
      (SoS.Solver.timeBound C) (fun x => SoS.Solver.timeBound C x + (SoS.Solver.encInput x).length))
    {A : Type} {encA : A ↪ List Bool} {p : A → BlockSolverParams}
    {X : A → ℕ → ℕ → ℚ} {spread delta : A → ℚ}
    (hn : ComputableInPolyTime (fun a => (p a).moments) encA encUnary)
    (hR : ComputableInPolyTime (fun a => (p a).momentRadius) encA encRat)
    (hTol : ComputableInPolyTime (fun a => blockSearchTolerance (p a) (delta a)) encA encRat)
    (hRows : ComputableInPolyTime
      (fun a => (blockSolverRows (p a) (X a) (spread a) (blockSearchSlack (delta a))).map affineBlockRows)
      encA (encList encAffineBlockRows)) :
    ComputableInPolyTime (fun a => (blockSearchAt solve (p a) (X a) (delta a) (spread a)).map List.ofFn)
      encA (encOption (encList encRat)) :=
  ((solveAffineBlocksRows_polyTime hC hsolver).comp (hn.prod (hR.prod (hTol.prod hRows)))).of_enc_eq fun a =>
    congrArg (encOption (encList encRat)) (solveAffineBlocksRows_eq solve
      (p a).momentRadius (blockSearchTolerance (p a) (delta a))
      (blockSolverRows (p a) (X a) (spread a) (blockSearchSlack (delta a)))).symm

theorem blockSearchThreshold_polyTime
    {solve : SoS.Solver.Input → SoS.Solver.Output}
    {A : Type} {encA : A ↪ List Bool} {p : A → BlockSolverParams}
    {X : A → ℕ → ℕ → ℚ} {delta : A → ℚ}
    (hcap : ComputableInPolyTime (fun a => blockSearchCap (p a)) encA encRat)
    (hres : ComputableInPolyTime (fun a => blockSearchResolution (delta a)) encA encRat)
    (hSolveAt : ComputableInPolyTime
      (fun x : A × ℚ => (blockSearchAt solve (p x.1) (X x.1) (delta x.1) x.2).map List.ofFn)
      (encPair encA encRat) (encOption (encList encRat))) :
    ComputableInPolyTime (fun a => blockSearchThreshold solve (p a) (X a) (delta a)) encA encRat := by
  have hTest : ComputableInPolyTime
      (fun x : A × ℚ => (blockSearchAt solve (p x.1) (X x.1) (delta x.1) x.2).isSome)
      (encPair encA encRat) encBool := by
    refine hSolveAt.optionIsSome.of_enc_eq fun x => ?_
    cases blockSearchAt solve (p x.1) (X x.1) (delta x.1) x.2 <;> rfl
  exact (scoreInterval_polyTime
    (test := fun a s => (blockSearchAt solve (p a) (X a) (delta a) s).isSome)
    hTest hcap (scoreBisectionSteps_polyTime hcap hres)).snd'

theorem solveBlockMoments_polyTime_of_search
    {solve : SoS.Solver.Input → SoS.Solver.Output}
    {A : Type} {encA : A ↪ List Bool} {p : A → BlockSolverParams}
    {X : A → ℕ → ℕ → ℚ} {delta : A → ℚ} {read : A × List ℚ → MomentRows}
    (hcap : ComputableInPolyTime (fun a => blockSearchCap (p a)) encA encRat)
    (hres : ComputableInPolyTime (fun a => blockSearchResolution (delta a)) encA encRat)
    (hInliers : ComputableInPolyTime (fun a => (p a).inliers) encA encNat)
    (hSolveAt : ComputableInPolyTime
      (fun x : A × ℚ => (blockSearchAt solve (p x.1) (X x.1) (delta x.1) x.2).map List.ofFn)
      (encPair encA encRat) (encOption (encList encRat)))
    (hRead : ComputableInPolyTime read (encPair encA (encList encRat)) encMomentRows)
    (hReadEq : ∀ a (y : Fin (p a).moments → ℚ), read (a, List.ofFn y) = packMomentRows (blockReadback (p a) y)) :
    ComputableInPolyTime
      (fun a => (solveBlockMoments solve (p a) (X a) (delta a)).map packMomentRows)
      encA (encOption encMomentRows) := by
  let row := encList encRat
  let result := encOption encMomentRows
  have hNone := ComputableInPolyTime.const (encIn := encA) (encOut := result) none
  have hCapResult := hSolveAt.comp (ComputableInPolyTime.id'.prod hcap)
  have hThresh := blockSearchThreshold_polyTime hcap hres hSolveAt
  have hSol := hSolveAt.comp (ComputableInPolyTime.id'.prod hThresh)
  have hOne := hSol.optionElimWithInput (body := fun a r => some (read (a, r))) hNone
    ((ComputableInPolyTime.optionSome encMomentRows).comp hRead)
  have hRun := hCapResult.optionElimWithInput (body := fun a _ =>
    (Option.map List.ofFn (blockSearchAt solve (p a) (X a) (delta a)
      (blockSearchThreshold solve (p a) (X a) (delta a)))).elim none (fun r => some (read (a, r)))) hNone
    (hOne.comp (ComputableInPolyTime.fst encA row))
  refine (ComputableInPolyTime.ite_decide (hInliers.decide_eq' (ComputableInPolyTime.const 0))
    hNone hRun).of_enc_eq fun a => congrArg result ?_
  rw [solveBlockMoments_eq_search]
  by_cases h : (p a).inliers = 0
  · simp [h]
  · simp only [h, ite_false, Function.comp_apply]
    cases blockSearchAt solve (p a) (X a) (delta a) (blockSearchCap (p a))
    · rfl
    · cases blockSearchAt solve (p a) (X a) (delta a) (blockSearchThreshold solve (p a) (X a) (delta a)) with
      | none => rfl
      | some y => exact congrArg some (hReadEq a y).symm

def readAffineMomentRow (m : ℕ) (a : AffineScalarRows) (y : List ℚ) : ℚ :=
  a.1 + recordDot m a.2 y

theorem readAffineMomentRow_eq {m : ℕ} (a : AffineScalar m) (y : Fin m → ℚ) :
    readAffineMomentRow m (affineScalarRows a) (List.ofFn y) = evalAffineScalar a y := by
  unfold readAffineMomentRow affineScalarRows recordDot evalAffineScalar
  congr 1
  congr 1
  rw [List.finRange, List.map_ofFn]
  let f (i : ℕ) := (List.ofFn a.linear).getD i 0 * (List.ofFn y).getD i 0
  change (List.range m).map f = _
  rw [← MaxCut.TM.ofFn_val m f]
  apply congrArg List.ofFn
  funext i
  unfold f
  rw [MaxCut.TM.getD_ofFn_val, MaxCut.TM.getD_ofFn_val]
  rfl

theorem readAffineMomentRow_polyTime {A : Type} {encA : A ↪ List Bool}
    {m : A → ℕ} {a : A → AffineScalarRows} {y : A → List ℚ}
    (hm : ComputableInPolyTime m encA encUnary)
    (ha : ComputableInPolyTime a encA encAffineScalarRows)
    (hy : ComputableInPolyTime y encA (encList encRat)) :
    ComputableInPolyTime (fun x => readAffineMomentRow (m x) (a x) (y x)) encA encRat :=
  ComputableInPolyTime.rat_add' ha.fst' (recordDot_polyTime.comp (hm.prod (ha.snd'.prod hy)))

open SoS.Solver ListDecoding.RawCertificate

def blockReadbackRows (p : BlockSolverParams) (y : List ℚ) : MomentRows :=
  let N := p.layout.size
  let E := momentExponents N p.degree
  let eval := fun g => readAffineMomentRow p.moments (rawAffineRows N g E) y
  let indicator := indeterminate N
  (List.range p.layout.records).map fun i =>
    (eval (indicator i), (List.range p.layout.dimension).map fun j =>
      eval (RawCertificate.mul N (indicator i) (indicator (p.layout.mean j))))

theorem blockReadbackRows_eq (p : BlockSolverParams) (y : Fin p.moments → ℚ) :
    blockReadbackRows p (List.ofFn y) = packMomentRows (blockReadback p y) := by
  unfold blockReadbackRows packMomentRows
  dsimp only
  rw [← ofFn_val p.layout.records]
  apply congrArg List.ofFn
  funext i
  simp only [blockReadback, rawAffineRows_eq]
  apply Prod.ext
  · exact readAffineMomentRow_eq _ y
  · let eval (j : ℕ) := evalAffineScalar (rawAffine p.layout.size p.degree
        (RawCertificate.mul p.layout.size (indeterminate p.layout.size i.val)
          (indeterminate p.layout.size (p.layout.mean j)))) y
    change _ = List.ofFn (fun j : Fin p.layout.dimension => eval j.val)
    rw [ofFn_val p.layout.dimension eval]
    apply List.map_congr_left
    intro j _
    exact readAffineMomentRow_eq _ y

theorem blockReadbackRows_polyTime {A : Type} {encA : A ↪ List Bool} {p : A → BlockSolverParams}
    {y : A → List ℚ}
    (hn : ComputableInPolyTime (fun a => (p a).layout.records) encA encUnary)
    (hd : ComputableInPolyTime (fun a => (p a).layout.dimension) encA encUnary)
    (hs : ComputableInPolyTime (fun a => (p a).layout.size) encA encUnary)
    (he : ComputableInPolyTime (fun a => momentExponents (p a).layout.size (p a).degree)
      encA encCertificateExponents)
    (hy : ComputableInPolyTime y encA (encList encRat)) :
    ComputableInPolyTime (fun a => blockReadbackRows (p a) (y a)) encA encMomentRows := by
  have hm : ComputableInPolyTime (fun a => (p a).moments) encA encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp he
  unfold blockReadbackRows Layout.mean
  dsimp only
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hn) ?_
  let e := encPair encA encUnary
  let f := ComputableInPolyTime.fst encA encUnary
  let i := ComputableInPolyTime.snd encA encUnary
  have hVar := indeterminate_polyTime (hs.comp f) i
  have hW := readAffineMomentRow_polyTime (hm.comp f)
    (rawAffineRows_polyTime (hs.comp f) hVar (he.comp f)) (hy.comp f)
  refine hW.prod (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (hd.comp f)) ?_)
  let f' := ComputableInPolyTime.fst e encUnary
  let j := ComputableInPolyTime.snd e encUnary
  let orig := f.comp f'
  have hNum := ComputableInPolyTime.unary_add' (hn.comp orig) (ComputableInPolyTime.unary_mul' (hn.comp orig) (hd.comp orig))
  have hMean := indeterminate_polyTime (hs.comp orig) (ComputableInPolyTime.unary_add' hNum j)
  have hNumerator := RawCertificate.mul_polyTime (hs.comp orig) (hVar.comp f') hMean
  exact readAffineMomentRow_polyTime (hm.comp orig)
    (rawAffineRows_polyTime (hs.comp orig) hNumerator (he.comp orig)) (hy.comp orig)

end ListDecoding
