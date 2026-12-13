module

public import ListDecoding.ConfiguredPrecise
public import SumOfSquaresSolver.Main

/-! One concrete finite implementation from the approved Section 11 contracts. -/

@[expose] public section

open Turing.MultiTapeTM

namespace ListDecoding

structure PreciseBackend where
  ks : ℕ
  kc : ℕ
  S : Type
  CS : Type
  stateS : Finite S
  stateCS : Finite CS
  sample : Turing.MultiTapePTM ks Bool S Unit
  count : Turing.MultiTapePTM kc Bool CS Unit
  solve : SoS.Solver.Input → SoS.Solver.Output
  solverClock : ℕ
  solverClock_pos : 1 ≤ solverClock
  solverMachine : ComputableInTimeAndSpace solve SoS.Solver.encInput SoS.Solver.encOutput
    (SoS.Solver.timeBound solverClock)
    (fun x => SoS.Solver.timeBound solverClock x + (SoS.Solver.encInput x).length)
  choose : Cited.DensestBallInput × List Bool → List ℚ
  ballCoinK : ℕ
  ballCoinD : ℕ
  ballTimeK : ℕ
  ballTimeD : ℕ
  ballMachine : let coins := Cited.densestBallBudget ballCoinK ballCoinD
    ComputableInTimeAndSpace (fun a : Cited.DensestBallCoinInput coins => choose a.val)
      ((Function.Embedding.subtype _).trans (Encoding.encPair Cited.encDensestBallInput Encoding.encBits))
      (Encoding.encList Encoding.encRat)
      (fun a => Cited.densestBallBudget ballTimeK ballTimeD a.val.1)
      (fun a => Cited.densestBallBudget ballTimeK ballTimeD a.val.1)
  constants : FiniteConstants
  sizeConstant : ℚ
  sizeConstant_pos : 0 < sizeConstant
  ripConstant_one : 1 ≤ constants.C_RIP
  ripRate_pos : 0 < constants.c_RIP
  paddingConstant_pos : 0 < constants.paddingConstant
  paddingExponent_pos : 0 < constants.paddingExponent
  frameConstant : ℕ
  frameExponent : ℕ

namespace PreciseBackend

def coins (B : PreciseBackend) : Cited.DensestBallInput → ℕ :=
  Cited.densestBallBudget B.ballCoinK B.ballCoinD

def program (B : PreciseBackend) : Program :=
  finitePreciseProgram B.sample B.count B.solve B.choose B.coins B.constants

def valid (B : PreciseBackend) : Input → Prop :=
  PreciseMachineInput B.constants.C_RIP B.constants.c_RIP B.sizeConstant

structure Guarantees (B : PreciseBackend) : Prop where
  statistical : PreciseGuarantee B.constants.C_RIP B.constants.c_RIP B.sizeConstant B.program
  scoreBudget : ∀ x : PreciseScoreInput B.constants B.sizeConstant,
    let f := x.config
    f.score.dimension * x.d ^ 2 + scorePublicBudget f ≤ f.scoreDrawWidth
  frameSize : ∀ (p : Parameters) (n d T : ℕ) (X : QData n d), p.Valid n d 1 → BlockShape p n T →
    ∀ tape : List Bool, ∀ U : Matrix (Fin d) (Fin (min (finiteSketchRank p) d)) ℚ,
      let f := chooseFiniteParameters B.constants p n d T (encInput (mkInput p T X)).length
      finiteProjection B.sample B.count B.solve f d (List.ofFn (fun i => List.ofFn (X i))) tape rfl =
        some U → recoveryConfiguredFrameCap p n d B.frameConstant B.frameExponent U

  tailWidth : ∀ (p : Parameters) (n d T : ℕ) (X : QData n d), p.Valid n d 1 → BlockShape p n T →
    ∀ U, recoveryConfiguredFrameCap p n d B.frameConstant B.frameExponent U →
      FiniteTailPadding B.solve B.coins
        (chooseFiniteParameters B.constants p n d T (encInput (mkInput p T X)).length)
        U n T p.β (List.ofFn (fun i => List.ofFn (X i)))

end PreciseBackend

/-- The statistical guarantee has no resource or extra accuracy assumptions. It
uses only the verified solver and the five cited inputs to the precise procedure. -/
theorem exists_preciseBackend
    (hRIP : Cited.RandomSignRIP) (hMatrix : Cited.MatrixSamplingWithoutReplacement)
    (hBall : Cited.PrivateDensestBall)
    (hSample : Cited.HKMNConvexBodySampling) (hCount : Cited.HKMNConvexBodyCounting) :
    ∃ B : PreciseBackend, B.Guarantees := by
  obtain ⟨C_RIP, c_RIP, hCRIP, hcRIP, hrip⟩ := exists_finiteSignRIPBudget hRIP
  obtain ⟨Cs, ds, ks, Cc, dc, kc, S, hS, sample, CS, hCS, count, _, _, _, _, horacle⟩ :=
    exists_citedScoreMachines hSample hCount
  obtain ⟨Csolve, solve, hTM, hSolve⟩ := SoS.Solver.exists_solver_quadratic
  have hTime (x : SoS.Solver.Input) : SoS.Solver.timeBound Csolve x ≤
      SoS.Solver.timeBound (Csolve + 1) x := by
    unfold SoS.Solver.timeBound
    exact Nat.mul_le_mul
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (Nat.le_succ _)))
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have hTM' := hTM.mono hTime (fun x => Nat.add_le_add_right (hTime x) _)
  obtain ⟨Cball, choose, Kcoin, Dcoin, Ktime, Dtime, hCb, _, _, hBallTM, hPrivacy, hLen, hAccuracy⟩ :=
    hBall (1 / 2000) (by norm_num) (by norm_num)
  let M : ℝ := max 1920000 (4 * 8 * 81 ^ 2 * 6 * Cball)
  obtain ⟨Csize, hM, _⟩ := exists_rat_btwn (lt_add_one M)
  have hE2 : (1920000 : ℝ) ≤ Csize := (le_max_left _ _).trans hM.le
  have hAgg : 4 * 8 * 81 ^ 2 * 6 * Cball ≤ (Csize : ℝ) := (le_max_right _ _).trans hM.le
  have hSize : 0 < Csize := by exact_mod_cast (show (0 : ℝ) < Csize by linarith)
  let c : FiniteConstants := ⟨C_RIP, c_RIP, 6, 100, Cs, ds, Cc, dc, 0, 0⟩
  obtain ⟨K, e, frameK, frameE, hK, hE, hStat, hScore, hFrame, hTail⟩ :=
    exists_configuredPrecise sample count solve hSolve (by omega : 1 ≤ Csolve + 1) hTM'
      hMatrix choose Kcoin Dcoin hPrivacy hLen hCb.le hAccuracy Csize hE2 hAgg
      c hCRIP hcRIP hrip (by rfl) (by rfl) horacle
  let c' := {c with paddingConstant := K, paddingExponent := e}
  let B : PreciseBackend :=
    ⟨ks, kc, S, CS, hS, hCS, sample, count, solve, Csolve + 1, by omega, hTM',
      choose, Kcoin, Dcoin, Ktime, Dtime, hBallTM, c', Csize, hSize, hCRIP, hcRIP,
      hK, hE, frameK, frameE⟩
  refine ⟨B, hStat, ?_, hFrame, hTail⟩
  intro x
  let y : PreciseScoreInput c Csize :=
    ⟨⟨x.p, x.n, x.d, x.blocks, x.data, x.valid⟩, x.samples⟩
  exact hScore y

end ListDecoding
