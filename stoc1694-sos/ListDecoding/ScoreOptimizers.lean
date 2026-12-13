module

public import ListDecoding.CertificateProgram
public import ListDecoding.ScoreSearch
public import ListDecoding.ScoreSampler

/-!
# Rational score and low-ball routines

The score test calls the finite affine solver at bounded thresholds. When computing
the low-ball center, the proximity constraint is omitted and the retained feasible
moments give the center's rational sketch.
-/

@[expose] public section

namespace ListDecoding

def evalAffineScalar {n : ℕ} (f : AffineScalar n) (x : Fin n → ℚ) : ℚ :=
  f.constant + ((List.finRange n).map fun i => f.linear i * x i).sum

def scoreBisectionSteps (cap accuracy : ℚ) : ℕ :=
  MaxCut.clogQ (cap / accuracy) + 1

/-- A.57 test and bisection with fixed accuracy. -/
def estimateCertificateDeficit {q : ℕ} (solve : SoS.Solver.Input → SoS.Solver.Output)
    (p : CertificateProgramParams) (X : ℕ → ℕ → ℚ) (Z : Fin q → ℕ → ℕ → ℚ)
    (level cap accuracy : ℚ) (θ : QPoint q) : ℚ :=
  let test := fun T => (solveCertificateAt solve p X Z level T (accuracy / 4) (some θ)).isSome
  searchDeficit test cap (scoreBisectionSteps cap (accuracy / 2))

/-- A.59 uses the sketch of a feasible moment vector, or the capped branch's origin. -/
def certificateLowBall {q : ℕ} (solve : SoS.Solver.Input → SoS.Solver.Output)
    (p : CertificateProgramParams) (X : ℕ → ℕ → ℚ) (Z : Fin q → ℕ → ℕ → ℚ)
    (level cap accuracy : ℚ) : ℚ × QPoint q :=
  let resolution := accuracy / 32
  let test := fun T => solveCertificateAt solve p X Z level T resolution none
  match test cap with
  | none => (cap, 0)
  | some _ =>
    let high := (scoreInterval (fun T => (test T).isSome) cap
      (scoreBisectionSteps cap resolution)).2
    if cap ≤ high + accuracy / 16 then (cap, 0)
    else match test high with
      | none => (cap, 0)
      | some x => (high, fun r => evalAffineScalar
        (rawAffine p.layout.size p.degree (rawSketch p.layout Z r)) x)

/-- First-stage sketch routine using the actual certificate blocks in the two searches. -/
def runCertificateSketch {ks kc : ℕ} {S C : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    (solve : SoS.Solver.Input → SoS.Solver.Output)
    (p : ScoreSamplerParameters) (certificate : CertificateProgramParams)
    (X : ℕ → ℕ → ℚ) (Z : Fin p.dimension → ℕ → ℕ → ℚ) (width q : ℕ)
    (offsetTape countTape : ℕ → List Bool) (drawTape : List Bool) : QPoint p.dimension :=
  runScoreSampler sample count p width q
    (fun k => certificateLowBall solve certificate X Z k (p.cap k) (1 / 32))
    (fun k θ => estimateCertificateDeficit solve certificate X Z k (p.cap k)
      (offsetMesh width / 2) θ) offsetTape countTape drawTape

end ListDecoding
