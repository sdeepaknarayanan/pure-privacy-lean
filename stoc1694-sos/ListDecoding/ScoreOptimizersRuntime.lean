module

public import ListDecoding.FiniteStages
public import ListDecoding.ScoreBisectionRuntime
public import MaxCut.TM.RatSum

/-! Exact machine composition of the two certificate searches around their packed solver calls. -/

@[expose] public section

open Turing.MultiTapeTM

set_option maxHeartbeats 1000000

namespace ListDecoding

/-- Entry point for the exact affine objective of a packed moment row. -/
def evalAffineScalarList (constant : ℚ) (linear point : List ℚ) : ℚ :=
  constant + ((linear.zip point).map fun v => v.1 * v.2).sum

theorem evalAffineScalarList_eq {n : ℕ} (f : AffineScalar n) (x : Fin n → ℚ) :
    evalAffineScalarList f.constant (List.ofFn f.linear) (List.ofFn x) = evalAffineScalar f x := by
  unfold evalAffineScalarList evalAffineScalar
  congr 1
  have hz : (List.ofFn f.linear).zip (List.ofFn x) = List.ofFn fun i => (f.linear i, x i) := by
    apply List.ext_getElem <;> simp
  rw [hz]
  simp only [List.ofFn_eq_map, List.map_map, Function.comp_def]

theorem evalAffineScalarList_polyTime {A : Type} {encA : A ↪ List Bool}
    {constant : A → ℚ} {linear point : A → List ℚ}
    (hc : ComputableInPolyTime constant encA encRat)
    (hl : ComputableInPolyTime linear encA (encList encRat))
    (hp : ComputableInPolyTime point encA (encList encRat)) :
    ComputableInPolyTime (fun a => evalAffineScalarList (constant a) (linear a) (point a)) encA encRat := by
  have hz := (ComputableInPolyTime.zip encRat encRat).comp (hl.prod hp)
  have hm := ComputableInPolyTime.rat_mul'
    (ComputableInPolyTime.fst encRat encRat) (ComputableInPolyTime.snd encRat encRat)
  exact ComputableInPolyTime.rat_add' hc
    (MaxCut.TM.ratSum_polyTime.comp ((ComputableInPolyTime.map hm).comp hz))

/-- Compile the exact A.57 estimate using a single packed feasibility-test certificate. -/
theorem estimateCertificateDeficit_polyTime {A : Type} {encA : A ↪ List Bool}
    (solve : SoS.Solver.Input → SoS.Solver.Output)
    {p : A → CertificateProgramParams} {q : A → ℕ}
    {X : A → ℕ → ℕ → ℚ} {Z : (a : A) → Fin (q a) → ℕ → ℕ → ℚ}
    {level cap accuracy : A → ℚ} {center : (a : A) → QPoint (q a)}
    (hcap : ComputableInPolyTime cap encA encRat) (haccuracy : ComputableInPolyTime accuracy encA encRat)
    (hTest : ComputableInPolyTime (fun a : A × ℚ =>
      (solveCertificateAt solve (p a.1) (X a.1) (Z a.1) (level a.1) a.2 (accuracy a.1 / 4)
        (some (center a.1))).isSome) (encPair encA encRat) encBool) :
    ComputableInPolyTime (fun a => estimateCertificateDeficit solve (p a) (X a) (Z a)
      (level a) (cap a) (accuracy a) (center a)) encA encRat :=
  searchDeficit_polyTime (test := fun a T => (solveCertificateAt solve (p a) (X a) (Z a) (level a) T
    (accuracy a / 4) (some (center a))).isSome) hTest hcap
      (scoreBisectionSteps_polyTime hcap (ComputableInPolyTime.rat_div' haccuracy (ComputableInPolyTime.const 2)))

/-- Compile the exact low-ball search, including both paths returning the cap and origin. -/
theorem certificateLowBall_polyTime {A : Type} {encA : A ↪ List Bool}
    (solve : SoS.Solver.Input → SoS.Solver.Output)
    {p : A → CertificateProgramParams} {q : A → ℕ}
    {X : A → ℕ → ℕ → ℚ} {Z : (a : A) → Fin (q a) → ℕ → ℕ → ℚ}
    {level cap accuracy : A → ℚ}
    (hq : ComputableInPolyTime q encA encUnary)
    (hcap : ComputableInPolyTime cap encA encRat) (haccuracy : ComputableInPolyTime accuracy encA encRat)
    (hSolve : ComputableInPolyTime (fun a : A × ℚ =>
      (solveCertificateAt solve (p a.1) (X a.1) (Z a.1) (level a.1) a.2 (accuracy a.1 / 32)
        none).map List.ofFn) (encPair encA encRat) (encOption (encList encRat)))
    (hEval : ComputableInPolyTime (fun a : A × List ℚ => List.ofFn fun r : Fin (q a.1) =>
      evalAffineScalar (rawAffine (p a.1).layout.size (p a.1).degree (rawSketch (p a.1).layout (Z a.1) r))
        (listPoint (p a.1).moments a.2)) (encPair encA (encList encRat)) (encList encRat)) :
    ComputableInPolyTime (fun a =>
      let out := certificateLowBall solve (p a) (X a) (Z a) (level a) (cap a) (accuracy a)
      (out.1, List.ofFn out.2)) encA (encPair encRat (encList encRat)) := by
  let test (a : A) (T : ℚ) := solveCertificateAt solve (p a) (X a) (Z a) (level a) T (accuracy a / 32) none
  let high (a : A) := (scoreInterval (fun T => (test a T).isSome) (cap a)
    (scoreBisectionSteps (cap a) (accuracy a / 32))).2
  have ht : ComputableInPolyTime (fun a : A × ℚ => (test a.1 a.2).isSome) (encPair encA encRat) encBool := by
    refine hSolve.optionIsSome.of_enc_eq fun a => ?_
    change encBool (test a.1 a.2).isSome = encBool (((test a.1 a.2).map List.ofFn).isSome)
    cases test a.1 a.2 <;> rfl
  have hResolution := ComputableInPolyTime.rat_div' haccuracy (ComputableInPolyTime.const 32)
  have hHigh : ComputableInPolyTime high encA encRat :=
    (scoreInterval_polyTime (test := fun a T => (test a T).isSome)
      ht hcap (scoreBisectionSteps_polyTime hcap hResolution)).snd'
  have hDefault := hcap.prod
    (ComputableInPolyTime.replicate hq (ComputableInPolyTime.const (encOut := encRat) 0))
  have hHitCap := ht.comp (ComputableInPolyTime.id'.prod hcap)
  have hClose := ComputableInPolyTime.rat_le' hcap
    (ComputableInPolyTime.rat_add' hHigh
      (ComputableInPolyTime.rat_div' haccuracy (ComputableInPolyTime.const 16)))
  have hLast := hSolve.comp (ComputableInPolyTime.id'.prod hHigh)
  have hCenter := (hHigh.comp (ComputableInPolyTime.fst encA (encList encRat))).prod hEval
  have hSearchResult := hLast.optionElimWithInput (body := fun a w => (high a, List.ofFn fun r : Fin (q a) =>
      evalAffineScalar (rawAffine (p a).layout.size (p a).degree (rawSketch (p a).layout (Z a) r))
        (listPoint (p a).moments w))) hDefault hCenter
  have hRun := ComputableInPolyTime.ite hHitCap (ComputableInPolyTime.ite hClose hDefault hSearchResult) hDefault
  refine hRun.of_enc_eq fun a => congrArg (encPair encRat (encList encRat)) ?_
  unfold certificateLowBall
  simp only [Function.comp_apply, decide_eq_true_eq]
  set capTest := test a (cap a) with hcapTest
  set top := high a with htop
  set topTest := test a top with htopTest
  have e₁ : solveCertificateAt solve (p a) (X a) (Z a) (level a) (cap a) (accuracy a / 32) none = capTest := hcapTest.symm
  have e₂ : (scoreInterval (fun T => (solveCertificateAt solve (p a) (X a) (Z a) (level a) T
      (accuracy a / 32) none).isSome) (cap a) (scoreBisectionSteps (cap a) (accuracy a / 32))).2 = top := htop.symm
  have e₃ : solveCertificateAt solve (p a) (X a) (Z a) (level a) top (accuracy a / 32) none = topTest := htopTest.symm
  simp only [e₁, e₂, e₃]
  have hz : List.ofFn (0 : QPoint (q a)) = List.replicate (q a) 0 := List.ofFn_const _ _
  cases capTest with
  | none => simp [hz]
  | some v =>
    simp only [Option.isSome_some, ite_true]
    by_cases hh : cap a ≤ top + accuracy a / 16
    · simp [hh, hz]
    · simp only [hh, ite_false]
      cases topTest with
      | none => simp [hz]
      | some w =>
        simp only [Option.map_some, Option.elim_some, Prod.mk.injEq, true_and]
        congr 1
        funext i
        congr 1
        funext j
        exact (MaxCut.TM.getD_ofFn_val _ _ _).symm

end ListDecoding
