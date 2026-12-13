module

public import ListDecoding.PreciseBackend
public import ListDecoding.MainProgramBounds
public import ListDecoding.CovarianceCorollary
public import ListDecoding.SubgaussianTransfer

/-! A single precise backend and main program supply the Section 11 statements. -/

@[expose] public section

namespace ListDecoding

open Turing.MultiTapeTM

/-- The native implementation on padded inputs, with an agreement law on the precise domain. -/
def PreciseBackend.PaddedCompiler (B : PreciseBackend) : Prop :=
  ∃ (K a b : ℕ) (A_pad : ℕ → Program), 0 < K ∧ 0 < a ∧ 0 < b ∧
    (∀ x, B.valid x → B.program.coinCount x ≤ inputBitBudget K a b x) ∧
    (∀ x, B.valid x → ∀ tape : List Bool, tape.length = B.program.coinCount x →
      ∀ pad, inputBitBudget K a b x ≤ pad →
        (A_pad pad).run (encInput x) tape = B.program.run (encInput x) tape) ∧
    ComputableInPolyTime (fun p : ℕ × (List Bool × List Bool) =>
      (A_pad p.1).run p.2.1 p.2.2) encPaddedMainRun encOutput

/-- The full main guarantee for a common sample constant and program, uniformly in the model. -/
structure SharedRationalMainSpec (C : ℚ) (A : Program) : Prop where
  constant_pos : 0 < C
  runtime : MainRuntime A
  statistical : ∀ (p : Parameters) (n d : ℕ), p.Valid n d 2 →
    PrivateLists (fun X : QData n d => lawOf A (mkInput p 0 X)) d p.ε (324 / (p.α : ℝ)) ∧
    ∀ (X : QData n d) (μ : Vec d), ‖μ‖ ≤ (p.R : ℝ) →
      mainThreshold C p d ≤ n →
      InputMoments p.model (inlierCount p.α n) p.t (fun i => ofRat (X i)) μ →
      (lawOf A (mkInput p 0 X)).toOuterMeasure
        {L | ¬ Hits L μ (mainErrorConstant p.model * errorFactor p.model p.t p.α)} ≤
          ENNReal.ofReal p.β

def SharedRationalMain : Prop := ∃ (C : ℚ) (A : Program), SharedRationalMainSpec C A

/-- The same precise program is used for Theorem 11.58 and in both branches of the main program. -/
theorem preciseAndSharedMain_of_paddedCompiler
    (hBackend : ∃ B : PreciseBackend, B.Guarantees ∧ B.PaddedCompiler) :
    Theorem11_58 ∧ SharedRationalMain := by
  obtain ⟨B, hB, K, a, b, A_pad, hK, ha, hb, hCoin, hAgree, hPoly⟩ := hBackend
  have hCRIP : 0 < B.constants.C_RIP := zero_lt_one.trans_le B.ripConstant_one
  have hDim (x : Input) (hx : B.valid x) : 0 < x.1 := by
    obtain ⟨p, n, d, T, X, hv, hs, hSamples, rfl⟩ := hx
    exact hv.2.1
  obtain ⟨K', a', b', hK', ha', hb', hPreciseRuntime⟩ := runsWithin_of_padded_program
    A_pad K a b hK ha hb hDim hCoin hAgree hPoly
  refine ⟨⟨B.constants.C_RIP, B.constants.c_RIP, B.sizeConstant, K', a', b', B.program,
    hCRIP, B.ripRate_pos, B.sizeConstant_pos, hK', ha', hb', hPreciseRuntime, hB.statistical⟩, ?_⟩
  obtain ⟨gate, hgate, hCalls, hStats⟩ := exists_rationalMainLaw_spec
    B.constants.C_RIP B.constants.c_RIP B.sizeConstant B.program hCRIP.le B.ripRate_pos
      B.sizeConstant_pos.le hB.statistical
  have hMainRuntime := mainRuntime_of_padded_precise A_pad gate K a b hK ha hb hCoin hAgree hPoly
    (fun p n d X hp hpass => by
      obtain ⟨p', n', T, X', hv, hs, hSamples, hInput⟩ := hCalls p n d X hp hpass
      exact ⟨p', n', d, T, X', hv, hs, hSamples, hInput⟩)
  have hgate_pos : (0 : ℚ) < gate := by
    exact_mod_cast (show (0 : ℝ) < gate by linarith)
  refine ⟨1600 * (gate : ℚ), rationalMainProgram B.program gate B.sizeConstant,
    ⟨by positivity, hMainRuntime, ?_⟩⟩
  intro p n d hp
  simp only [rationalMainProgram_law]
  simpa only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] using hStats p n d hp

theorem SharedRationalMainSpec.mainTheorem {C : ℚ} {A : Program}
    (hMain : SharedRationalMainSpec C A) (model : Model) : MainTheorem model := by
  refine ⟨C, A, hMain.constant_pos, hMain.runtime, ?_⟩
  intro p n d hModel hValid
  subst model
  exact hMain.statistical p n d hValid

/-- The deterministic and distributional headlines all use the shared rational program. -/
theorem headlines_of_sharedRationalMain
    (hMain : SharedRationalMain) (hHL : Cited.HopkinsLiEmpiricalMoments)
    (hDKP : Cited.DiakonikolasKanePensiaStability)
    (hDHPT : Cited.DiakonikolasHopkinsPensiaTiegelCertifiability) :
    Theorem11_6 ∧ Theorem11_7 ∧ CorollaryA ∧ CorollaryB ∧ CorollaryC ∧ CorollaryD := by
  obtain ⟨C, A, h⟩ := hMain
  have hA := corollaryA_of_main hHL C A h.constant_pos h.runtime h.statistical
  have hB := corollaryB_of_main hDKP C A h.constant_pos h.runtime h.statistical
  exact ⟨h.mainTheorem .additive, h.mainTheorem .strong, hA, hB, corollaryC_of_A hA,
    corollaryD_of_A hA hDHPT⟩

/-- The padded native compiler discharges the runtime in all seven frozen statements. -/
theorem headlines_of_paddedCompiler
    (hBackend : ∃ B : PreciseBackend, B.Guarantees ∧ B.PaddedCompiler)
    (hHL : Cited.HopkinsLiEmpiricalMoments) (hDKP : Cited.DiakonikolasKanePensiaStability)
    (hDHPT : Cited.DiakonikolasHopkinsPensiaTiegelCertifiability) :
    Theorem11_58 ∧ Theorem11_6 ∧ Theorem11_7 ∧ CorollaryA ∧ CorollaryB ∧ CorollaryC ∧ CorollaryD := by
  obtain ⟨hPrecise, hMain⟩ := preciseAndSharedMain_of_paddedCompiler hBackend
  exact ⟨hPrecise, headlines_of_sharedRationalMain hMain hHL hDKP hDHPT⟩

end ListDecoding
