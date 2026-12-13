module

public import ListDecoding.CertificateSamplerLaw
public import ListDecoding.FiniteRecoveryUtility
public import ListDecoding.FinitePreciseAccuracy

/-!
# The law of the exact first-stage tape
-/

@[expose] public section

open Matrix Cslib.Privacy
open scoped ENNReal

namespace ListDecoding

theorem finiteSketchWithMap_law {ks kc : ℕ} {S C : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    (solve : SoS.Solver.Input → SoS.Solver.Output)
    (c : FiniteConstants) (p : Parameters) (n d T ell : ℕ) (X : Output) :
    let cfg := chooseFiniteParameters c p n d T ell
    let b := cfg.score.levels * cfg.offsetWidth + cfg.countCalls * cfg.countWidth +
      cfg.scoreDrawWidth + cfg.sampleWidth
    ∀ (Z : Fin cfg.score.dimension → Matrix (Fin d) (Fin d) ℚ),
      (MaxCut.coins b).map (fun tape => finiteSketchWithMap sample count solve cfg d X tape rfl Z) =
        certificateSamplerLaw sample count solve cfg.score cfg.certificate
          (finiteRecoveryClipped cfg.Rbar d X) (utilitySketchRows Z)
          c.samplerConstant c.samplerExponent c.counterConstant c.counterExponent cfg.scoreDrawWidth := by
  intro cfg b Z
  have hb : b = cfg.score.levels * cfg.offsetWidth +
      (cfg.countCalls * cfg.countWidth + (cfg.scoreDrawWidth + cfg.sampleWidth)) := by
    dsimp only [b]
    omega
  rw [hb]
  apply congrArg ((MaxCut.coins _).map)
  funext tape
  rfl

theorem finiteRecoveryClipped_read_ofFn {n d : ℕ} (R : ℚ) (X : QData n d)
    (i : Fin n) (j : Fin d) :
    finiteRecoveryClipped R d (List.ofFn fun i => List.ofFn (X i)) i j = clipPoint R (X i) j := by
  unfold finiteRecoveryClipped
  rw [dite_eq_left j.isLt]
  have hrow : (List.ofFn (fun i => List.ofFn (X i)) : Output).getD i [] =
      List.ofFn (X i) := by
    simp [List.getD_eq_getElem?_getD, i.isLt]
  rw [hrow]
  have hp : listPoint d (List.ofFn (X i)) = X i := by
    funext a
    simp [listPoint, List.getD_eq_getElem?_getD, a.isLt]
  rw [hp]

/-- Public padding is allowed to depend on the input word length. The score
analytical bounds compare every sufficient width to a common private density. -/
theorem private_law_of_public_mixture {D B A : Type} {Adj : D → D → Prop} {ε : ℝ}
    (P : PMF B) (K : B → D → PMF A) (hK : ∀ b, DifferentiallyPrivate Adj (K b) ε 0) :
    DifferentiallyPrivate Adj (fun x => P.bind fun b => K b x) ε 0 := by
  apply DifferentiallyPrivate.of_apply_le
  intro x y hxy r
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro b
  dsimp only
  rw [mul_left_comm]
  gcongr
  exact DifferentiallyPrivate.iff_apply_le.mp (hK b) hxy r

/-- The released frame is private on every valid fixed-size dataset, including when the
sample-size test for utility does not hold. -/
theorem finitePreciseFirstLaw_private {ks kc : ℕ} {S C : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    (solve : SoS.Solver.Input → SoS.Solver.Output) (hsolve : ScoreSolverCorrect solve)
    (c : FiniteConstants) (p : Parameters) {n d T : ℕ}
    (hv : p.Valid n d 1) (hBlock : BlockShape p n T)
    (hC : 1 ≤ c.C_RIP) (hc : 0 < c.c_RIP)
    (hDegree : 1 ≤ c.degreeMultiplier) (hPrecision : 100 ≤ c.precisionMultiplier)
    (hwidth : ∀ X : QData n d,
      let f := chooseFiniteParameters c p n d T (encInput (mkInput p T X)).length
      scoreSufficientDrawWidth f.score ≤ f.scoreDrawWidth)
    (hSampling : ScoreSamplingCorrect sample (chooseFiniteParameters c p n d T 0).score
      c.samplerConstant c.samplerExponent)
    (hCounting : ScoreCountingCorrect count (chooseFiniteParameters c p n d T 0).score
      c.counterConstant c.counterExponent) :
    DifferentiallyPrivate Replacement (finitePreciseFirstLaw sample count solve c p (n := n) (d := d) T)
      ((p.ε : ℝ) / 2) 0 := by
  let f := chooseFiniteParameters c p n d T 0
  let width (X : QData n d) :=
    (chooseFiniteParameters c p n d T (encInput (mkInput p T X)).length).scoreDrawWidth
  let data (X : QData n d) := List.ofFn fun i => List.ofFn (X i)
  let cfg := fun t => MaxCut.signZ f.signsSide (MaxCut.signsOf (f.signsSide ^ 2) d t)
  let recover := fun t => finiteRecoverWithMap solve f d rfl (cfg t)
  let K (t : List Bool) (X : QData n d) :=
    (certificateSamplerLaw sample count solve f.score f.certificate
      (finiteRecoveryClipped f.Rbar d (data X)) (utilitySketchRows (cfg t))
      c.samplerConstant c.samplerExponent c.counterConstant c.counterExponent (width X)).map (recover t)
  have hsame : finitePreciseFirstLaw sample count solve c p (n := n) (d := d) T =
      fun X => (MaxCut.coins (f.signsSide ^ 2 * (d * d))).bind (fun t => K t X) := by
    funext X
    let fx := chooseFiniteParameters c p n d T (encInput (mkInput p T X)).length
    have hproj : fx.score.dimension = fx.signsSide ^ 2 := rfl
    change (MaxCut.coins (projectionDrawBudget fx d)).map
      (fun t => finiteProjection sample count solve fx d (data X) t hproj) = _
    refine (finiteProjection_law sample count solve fx d (data X) hproj).trans ?_
    dsimp only
    congr 1
    funext t
    have h := finiteSketchWithMap_law sample count solve c p n d T (encInput (mkInput p T X)).length
      (data X) (cfg t)
    change ((MaxCut.coins _).map (fun y => finiteSketchWithMap sample count solve fx d (data X)
      y hproj (cfg t))).map (recover t) = _
    exact congrArg (fun P' => P'.map (recover t)) h
  rw [hsame]
  apply private_law_of_public_mixture
  intro t
  have hT : (1 : ℝ) ≤ T := by exact_mod_cast hBlock.1
  have hM : (1 : ℝ) ≤ (p.α : ℝ) * n := by linarith only [hT, hBlock.2.2]
  have hcfg : CertificateSamplerValid f.score f.certificate :=
    chooseFinite_certificateSamplerValid c p n d T 0 hv hM hC hc hDegree hPrecision
  have hsk : DifferentiallyPrivate Replacement
      (fun X : QData n d => certificateSamplerLaw sample count solve f.score f.certificate
        (finiteRecoveryClipped f.Rbar d (data X)) (utilitySketchRows (cfg t))
        c.samplerConstant c.samplerExponent c.counterConstant c.counterExponent (width X))
      (f.score.epsilon : ℝ) 0 :=
    certificateSamplerLaw_private sample count solve hsolve f.score f.certificate hcfg
      (utilitySketchRows (cfg t)) (clipPoint f.Rbar)
      (fun X => finiteRecoveryClipped f.Rbar d (data X))
      (fun X i j => finiteRecoveryClipped_read_ofFn f.Rbar X i j)
      c.samplerConstant c.samplerExponent c.counterConstant c.counterExponent width hwidth
      hSampling hCounting
  have hε : (f.score.epsilon : ℝ) = (p.ε : ℝ) / 2 := by
    change ((p.ε / 2 : ℚ) : ℝ) = _
    norm_cast
  rw [hε] at hsk
  exact hsk.map (recover t)

end ListDecoding
