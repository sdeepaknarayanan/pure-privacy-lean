module

public import ListDecoding.MainProgramBounds
public import ListDecoding.PreciseAlgorithm
public import ListDecoding.PublicFrameBound
public import ListDecoding.TailPaddingGrowth

/-!
# Closing the precise statistical proof with the actual public widths
-/

@[expose] public section

open Matrix Turing.MultiTapeTM
open scoped ENNReal

namespace ListDecoding

def recoveryConfiguredFrameCap (p : Parameters) (n d K e : ℕ)
    (U : Matrix (Fin d) (Fin (min (finiteSketchRank p) d)) ℚ) : Prop :=
  (encOutput (projectionColumns U)).length ≤ bitBound K e e n d p.t p.β (recoveryPublicBits p)

def PublicRecoveryBound (c : FiniteConstants) (solve : SoS.Solver.Input → SoS.Solver.Output)
    (K e : ℕ) : Prop :=
  ∀ (x : RecoveryGridInput c) (T ell : ℕ),
    let cfg := chooseFiniteParameters c x.p x.n x.d T ell
    ∀ U : Matrix (Fin x.d) (Fin (min cfg.rank x.d)) ℚ,
      finiteRecoverWithMap solve cfg x.d rfl x.Z x.query = some U →
        recoveryConfiguredFrameCap x.p x.n x.d K e U

/-- Changing the tape padding does not change the recovery problem for a fixed
sketch and validated query. The bound applies on every tape, even a failing draw. -/
theorem finiteProjection_frameCap {ks kc : ℕ} {S Q : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool Q Unit)
    (solve : SoS.Solver.Input → SoS.Solver.Output) (c : FiniteConstants)
    (hCRIP : 1 ≤ c.C_RIP) (hcRIP : 0 < c.c_RIP) (hDeg : 1 ≤ c.degreeMultiplier)
    (hPrec : 100 ≤ c.precisionMultiplier)
    (K e Kpad epad : ℕ) (hCap : PublicRecoveryBound c solve K e)
    (p : Parameters) {n d T : ℕ} (X : QData n d) (hv : p.Valid n d 1)
    (hShape : BlockShape p n T) (tape : List Bool)
    (U : Matrix (Fin d) (Fin (min (finiteSketchRank p) d)) ℚ)
    (hU : let f := chooseFiniteParameters {c with paddingConstant := Kpad, paddingExponent := epad}
            p n d T (encInput (mkInput p T X)).length
          finiteProjection sample count solve f d (List.ofFn (fun i => List.ofFn (X i))) tape rfl =
            some U) :
    recoveryConfiguredFrameCap p n d K e U := by
  let c' := {c with paddingConstant := Kpad, paddingExponent := epad}
  let ell := (encInput (mkInput p T X)).length
  let f := chooseFiniteParameters c' p n d T ell
  let data := (List.ofFn (fun i => List.ofFn (X i)) : Output)
  let signBudget := f.signsSide ^ 2 * (d * d)
  let signs := MaxCut.signsOf (f.signsSide ^ 2) d (tape.take signBudget)
  let Z := MaxCut.signZ f.signsSide signs
  let θ := finiteSketchWithMap sample count solve f d data (tape.drop signBudget) rfl Z
  have hT : (1 : ℝ) ≤ T := by exact_mod_cast hShape.1
  have hMass : (1 : ℝ) ≤ (p.α : ℝ) * n := by linarith only [hT, hShape.2.2]
  have hValid := chooseFinite_certificateSamplerValid c' p n d T ell hv hMass
    hCRIP hcRIP hDeg hPrec
  obtain ⟨hGrid, _, _, _, _, _⟩ := scoreSampler_inputs_valid f.score
    hValid.dimension hValid.epsilon hValid.epsilonLe hValid.radiusOne
    (hValid.tolerance.symm ▸ hValid.search.tolerance)
  have hOn : inLevelMixtureGrid f.score.grid f.score.radius θ = true := by
    unfold θ finiteSketchWithMap runCertificateSketch
    exact runScoreSampler_onGrid sample count f.score hGrid
      ((show (0 : ℚ) ≤ 1 by norm_num).trans hValid.radiusOne) _ _ _ _ _ _ _
  let x : RecoveryGridInput c := ⟨p, n, d, hv, signs, θ, hOn⟩
  exact hCap x T ell U hU

/-- Take a single configured padding width that dominates the tail request and both
score bounds. Recovery's public word-size bound is unaffected by this choice. -/
theorem exists_configuredPrecise {ks kc : ℕ} {S CS : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool CS Unit)
    (solve : SoS.Solver.Input → SoS.Solver.Output) (hsolve : ScoreSolverCorrect solve)
    {Csolver : ℕ} (hCsolver : 1 ≤ Csolver)
    (hTM : ComputableInTimeAndSpace solve SoS.Solver.encInput SoS.Solver.encOutput
      (SoS.Solver.timeBound Csolver)
      (fun x => SoS.Solver.timeBound Csolver x + (SoS.Solver.encInput x).length))
    (matrixSampling : Cited.MatrixSamplingWithoutReplacement)
    (choose : Cited.DensestBallInput × List Bool → List ℚ) (Kcoin Dcoin : ℕ)
    (hPrivate : ∀ ε : ℚ, Cslib.Privacy.DifferentiallyPrivate
      (fun a b => Cited.DensestBallNeighbor a b ∧ a.epsilon = ε)
      (Cited.densestBallLaw choose (Cited.densestBallBudget Kcoin Dcoin)) (ε : ℝ) 0)
    (hlen : ∀ a : Cited.DensestBallInput, a.Valid → ∀ r : List Bool,
      r.length = Cited.densestBallBudget Kcoin Dcoin a → (choose (a, r)).length = a.dimension)
    {Cball : ℝ} (hCball : 0 ≤ Cball)
    (hCount : DensestBallCountGuarantee choose (Cited.densestBallBudget Kcoin Dcoin) Cball)
    (Csize : ℚ) (hCE2 : (1920000 : ℝ) ≤ Csize)
    (hCAgg : 4 * 8 * 81 ^ 2 * 6 * Cball ≤ (Csize : ℝ))
    (c : FiniteConstants) (hCRIP : 1 ≤ c.C_RIP) (hcRIP : 0 < c.c_RIP)
    (hRIP : FiniteSignRIPBudget c.C_RIP c.c_RIP)
    (hDegree : 6 ≤ c.degreeMultiplier) (hPrecision : 100 ≤ c.precisionMultiplier)
    (hOracles : ∀ p : ScoreSamplerParameters, 0 < p.dimension → 0 < p.epsilon → p.epsilon ≤ 1 →
      1 ≤ p.radius → 0 < p.tolerance →
      ScoreSamplingCorrect sample p c.samplerConstant c.samplerExponent ∧
      ScoreCountingCorrect count p c.counterConstant c.counterExponent) :
    ∃ K e frameK frameE : ℕ, 0 < K ∧ 0 < e ∧
      let c' := {c with paddingConstant := K, paddingExponent := e}
      let A := finitePreciseProgram sample count solve choose (Cited.densestBallBudget Kcoin Dcoin) c'
      PreciseGuarantee c.C_RIP c.c_RIP Csize A ∧
      (∀ x : PreciseScoreInput c Csize,
        let f := chooseFiniteParameters c' x.p x.n x.d x.blocks x.bits
        f.score.dimension * x.d ^ 2 + scorePublicBudget f ≤ f.scoreDrawWidth) ∧
      (∀ (p : Parameters) (n d T : ℕ) (X : QData n d), p.Valid n d 1 → BlockShape p n T →
        ∀ tape : List Bool, ∀ U : Matrix (Fin d) (Fin (min (finiteSketchRank p) d)) ℚ,
        let f := chooseFiniteParameters c' p n d T (encInput (mkInput p T X)).length
        finiteProjection sample count solve f d (List.ofFn (fun i => List.ofFn (X i))) tape rfl =
          some U → recoveryConfiguredFrameCap p n d frameK frameE U) ∧
      (∀ (p : Parameters) (n d T : ℕ) (X : QData n d), p.Valid n d 1 → BlockShape p n T →
        ∀ U, recoveryConfiguredFrameCap p n d frameK frameE U →
          FiniteTailPadding solve (Cited.densestBallBudget Kcoin Dcoin)
            (chooseFiniteParameters c' p n d T (encInput (mkInput p T X)).length)
            U n T p.β (List.ofFn (fun i => List.ofFn (X i)))) := by
  have hc : 0 < c.C_RIP := lt_of_lt_of_le zero_lt_one hCRIP
  obtain ⟨frameK, frameE, hFrame⟩ := exists_publicRecoveryFrameBound c hc hcRIP hCsolver hTM
  obtain ⟨Kt, et, hTail⟩ :=
    exists_finiteTailPadding_from_frame_bit_bound c frameK frameE Kcoin Dcoin hCsolver hTM
  obtain ⟨Ks, es, hKs, hes, hDraw, hScore⟩ :=
    exists_finiteScorePadding_complete c (Csize : ℝ) hc hcRIP
  let K := max Ks Kt
  let e := max es et
  let c' := {c with paddingConstant := K, paddingExponent := e}
  have hFrame' (p : Parameters) (n d T : ℕ) (X : QData n d)
      (hv : p.Valid n d 1) (hs : BlockShape p n T) (tape : List Bool)
      (U : Matrix (Fin d) (Fin (min (finiteSketchRank p) d)) ℚ) :
      let f := chooseFiniteParameters c' p n d T (encInput (mkInput p T X)).length
      finiteProjection sample count solve f d (List.ofFn (fun i => List.ofFn (X i))) tape rfl =
        some U → recoveryConfiguredFrameCap p n d frameK frameE U :=
    finiteProjection_frameCap sample count solve c hCRIP hcRIP (by omega) hPrecision
      frameK frameE K e hFrame p X hv hs tape U
  have hMono (p : Parameters) (n d T : ℕ) (X : QData n d)
      {P i : ℕ} (hP : P ≤ K) (hi : i ≤ e) :
      bitBound P i i n d p.t p.β (encInput (mkInput p T X)).length ≤
        bitBound K e e n d p.t p.β (encInput (mkInput p T X)).length := by
    simpa only [inputBitBudget_mkInput] using inputBitBudget_mono hP hi hi (mkInput p T X)
  have hTail' (p : Parameters) (n d T : ℕ) (X : QData n d)
      (hv : p.Valid n d 1) (hs : BlockShape p n T)
      (U : Matrix (Fin d) (Fin (min (finiteSketchRank p) d)) ℚ)
      (hU : recoveryConfiguredFrameCap p n d frameK frameE U) :
      FiniteTailPadding solve (Cited.densestBallBudget Kcoin Dcoin)
        (chooseFiniteParameters c' p n d T (encInput (mkInput p T X)).length)
        U n T p.β (List.ofFn (fun i => List.ofFn (X i))) := by
    intro tape part Z
    dsimp only
    intro hZ
    let x := tailPaddingInstanceFromPublicFrame p n d T X U hv hs frameK frameE hU
    exact (hTail x tape part Z hZ).trans (hMono p n d T X (le_max_right _ _) (le_max_right _ _))
  refine ⟨K, e, frameK, frameE, hKs.trans_le (le_max_left _ _),
    hes.trans_le (le_max_left _ _), ?_, ?_, hFrame', hTail'⟩
  · intro p n d T hv hs
    apply finitePreciseProgram_spec sample count solve hsolve matrixSampling choose
      (Cited.densestBallBudget Kcoin Dcoin) hPrivate hlen hCball hCount hCE2 hCAgg c'
      hCRIP hcRIP hRIP hDegree hPrecision hOracles p n d T hv hs
      (recoveryConfiguredFrameCap p n d frameK frameE)
    · intro X U hU
      unfold finitePreciseFirstLaw at hU
      obtain ⟨tape, _, ht⟩ := (PMF.mem_support_map_iff _ _ _).mp hU
      exact hFrame' p n d T X hv hs tape U ht
    · intro X
      exact (hDraw ⟨p, n, d, T, X, hv⟩).trans (hMono p n d T X (le_max_left _ _) (le_max_left _ _))
    · intro X U hU
      exact hTail' p n d T X hv hs U hU
  · intro x f
    exact (hScore x).trans (hMono x.p x.n x.d x.blocks x.data (le_max_left _ _) (le_max_left _ _))

end ListDecoding
