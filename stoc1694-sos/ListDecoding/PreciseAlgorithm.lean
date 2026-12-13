module

public import ListDecoding.FiniteFirstUtility
public import ListDecoding.CitedScoreMachines

/-!
# Privacy, list size, and utility of the complete precise algorithm
-/

@[expose] public section

open Cslib.Privacy Matrix
open scoped ENNReal

namespace ListDecoding

theorem finitePreciseProgram_spec {ks kc : ℕ} {S CS : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool CS Unit)
    (solve : SoS.Solver.Input → SoS.Solver.Output) (hsolve : ScoreSolverCorrect solve)
    (matrixSampling : Cited.MatrixSamplingWithoutReplacement)
    (choose : Cited.DensestBallInput × List Bool → List ℚ) (coins : Cited.DensestBallInput → ℕ)
    (hPrivate : ∀ ε : ℚ, DifferentiallyPrivate
      (fun a b => Cited.DensestBallNeighbor a b ∧ a.epsilon = ε)
      (Cited.densestBallLaw choose coins) (ε : ℝ) 0)
    (hlen : ∀ a : Cited.DensestBallInput, a.Valid → ∀ r : List Bool, r.length = coins a →
      (choose (a, r)).length = a.dimension)
    {Cball Csize : ℝ} (hCball : 0 ≤ Cball) (hCount : DensestBallCountGuarantee choose coins Cball)
    (hCE2 : 1920000 ≤ Csize) (hCAgg : 4 * 8 * 81 ^ 2 * 6 * Cball ≤ Csize)
    (c : FiniteConstants) (hCRIP : 1 ≤ c.C_RIP) (hcRIP : 0 < c.c_RIP)
    (hRIP : FiniteSignRIPBudget c.C_RIP c.c_RIP)
    (hDegree : 6 ≤ c.degreeMultiplier) (hPrecision : 100 ≤ c.precisionMultiplier)
    (hOracles : ∀ p : ScoreSamplerParameters, 0 < p.dimension → 0 < p.epsilon → p.epsilon ≤ 1 →
      1 ≤ p.radius → 0 < p.tolerance →
      ScoreSamplingCorrect sample p c.samplerConstant c.samplerExponent ∧
      ScoreCountingCorrect count p c.counterConstant c.counterExponent)
    (p : Parameters) (n d T : ℕ) (hv : p.Valid n d 1) (hShape : BlockShape p n T)
    (admissible : Matrix (Fin d) (Fin (min (finiteSketchRank p) d)) ℚ → Prop)
    (hSupport : ∀ (X : QData n d) U, some U ∈ (finitePreciseFirstLaw sample count solve c p T X).support → admissible U)
    (hScoreWidth : ∀ X : QData n d, FinitePreciseScoreWidth c p T X)
    (hDensestWidth : ∀ (X : QData n d) U, admissible U → FiniteTailPadding solve coins
      (chooseFiniteParameters c p n d T (encInput (mkInput p T X)).length) U n T p.β
      (List.ofFn (fun i => List.ofFn (X i)))) :
    let A := finitePreciseProgram sample count solve choose coins c
    PrivateLists (fun X : QData n d => lawOf A (mkInput p T X)) d p.ε (162 / (p.α : ℝ)) ∧
      ∀ (X : QData n d) (μ : Vec d), ‖μ‖ ≤ (p.R : ℝ) →
        PreciseSamples c.C_RIP c.c_RIP Csize p n d T →
        InputMoments p.model (inlierCount p.α n) p.t (fun i => ofRat (X i)) μ →
        (lawOf A (mkInput p T X)).toOuterMeasure
          {L | ¬ Hits L μ (91 * errorFactor p.model p.t p.α)} ≤ ENNReal.ofReal p.β := by
  have hT : (1 : ℝ) ≤ T := by exact_mod_cast hShape.1
  have hMass : (1 : ℝ) ≤ (p.α : ℝ) * n := by linarith only [hT, hShape.2.2]
  have hOracles' (ell : ℕ) :
      let f := chooseFiniteParameters c p n d T ell
      ScoreSamplingCorrect sample f.score c.samplerConstant c.samplerExponent ∧
        ScoreCountingCorrect count f.score c.counterConstant c.counterExponent := by
    intro f
    have hf := chooseFinite_certificateSamplerValid c p n d T ell hv hMass hCRIP hcRIP
      (by omega : 1 ≤ c.degreeMultiplier) hPrecision
    exact hOracles f.score hf.dimension hf.epsilon hf.epsilonLe hf.radiusOne
      (hf.tolerance.symm ▸ hf.search.tolerance)
  apply finitePreciseProgram_guarantees sample count solve hsolve matrixSampling choose coins hPrivate
    hlen hCball hCount c p n d T (by omega) (by omega) hv hShape hCE2 hCAgg admissible
    hSupport hScoreWidth hDensestWidth
  · intro hW
    exact finitePreciseFirstLaw_private sample count solve hsolve c p hv hShape hCRIP hcRIP
      (by omega) hPrecision hW (hOracles' 0).1 (hOracles' 0).2
  · intro X μ hμ hSample hMom hWidth
    let ell := (encInput (mkInput p T X)).length
    exact finiteProjection_failure sample count solve hsolve c p n d T ell hv hSample hCRIP hcRIP hRIP
      hDegree hPrecision X μ hμ hMom hWidth (hOracles' ell).1 (hOracles' ell).2

end ListDecoding
