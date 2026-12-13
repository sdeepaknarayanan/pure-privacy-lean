module

public import ListDecoding.LevelMixture
public import ListDecoding.LevelOracle
public import ListDecoding.OracleClock
public import ListDecoding.MixtureWeights

/-!
# Finite schedule for the A.69 level mixture

All parameters, thresholds, rounded centers, and mixture coefficients below are
computed by rational or integer arithmetic. The score and low-ball routines receive
the rational point and level, so the scheduler uses the same executable inputs as
the affine feasibility test.
-/

@[expose] public section

open Turing.MultiTapeTM

namespace ListDecoding

structure ScoreSamplerParameters where
  dimension : ℕ
  levels : ℕ
  epsilon : ℚ
  radius : ℚ
  tolerance : ℚ
  slack : ℚ

def ScoreSamplerParameters.grid (p : ScoreSamplerParameters) : Cited.HKMNGridParams :=
  scoreGridParams p.dimension p.epsilon p.radius p.tolerance

def ScoreSamplerParameters.lambda (p : ScoreSamplerParameters) : ℚ := p.epsilon / 4

def ScoreSamplerParameters.zeta (p : ScoreSamplerParameters) : ℚ := p.epsilon / 32

def ScoreSamplerParameters.cap (p : ScoreSamplerParameters) (k : ℕ) : ℚ :=
  k + 1 / p.lambda

def ScoreSamplerParameters.maxCalls (p : ScoreSamplerParameters) : ℚ :=
  1 + (p.levels : ℚ) * (8 * p.cap p.levels + 3)

def ScoreSamplerParameters.failureBudget (p : ScoreSamplerParameters) : ℚ :=
  p.zeta / 4 * (p.grid.mesh / (3 * p.radius)) ^ p.dimension *
    ((2 : ℚ) ^ ⌈2 * p.lambda * p.levels⌉₊)⁻¹

def ScoreSamplerParameters.shellVolume (p : ScoreSamplerParameters) (Cs cs Cc cc : ℕ) : ℚ :=
  (jointShellTolerance p.grid Cs cs Cc cc * p.grid.innerRadius / (6 * p.dimension)) ^ p.dimension

def ScoreSamplerParameters.offsetWidth (p : ScoreSamplerParameters) (Cs cs Cc cc : ℕ) : ℕ :=
  max 3 (MaxCut.clogQ (4 * p.maxCalls * (2 * p.radius) ^ p.dimension /
    (p.failureBudget * p.shellVolume Cs cs Cc cc)))

def offsetMesh (width : ℕ) : ℚ := (1 / 8) / (2 : ℚ) ^ width

def ScoreSamplerParameters.queryMesh (p : ScoreSamplerParameters) (width : ℕ) : ℚ :=
  ((2 : ℚ) ^ ((MaxCut.clogQ ((p.dimension : ℚ) / (p.slack * offsetMesh width) ^ 2) + 1) / 2))⁻¹

def levelLastIndex (m B : ℚ) : ℕ := ⌈8 * (B - m)⌉₊

def levelThreshold (m offset : ℚ) (j : ℕ) : ℚ :=
  m + 1 / 16 + offset + (j : ℚ) / 8

/-- The local center lies on the same grid as the public output. -/
def scoreLevelComponents (p : ScoreSamplerParameters) (width : ℕ) (k : ℕ)
    (lowBall : ℚ × QPoint p.dimension) (estimate : QPoint p.dimension → ℚ)
    (offsetTape : List Bool) : List (LevelMixtureComponent p.dimension) :=
  let offset := offsetMesh width * (ofBits (offsetTape.take width) + 1)
  let c : QPoint p.dimension := fun i => nearestMesh p.grid.mesh (lowBall.2 i)
  let J := levelLastIndex lowBall.1 (p.cap k)
  (List.range (J + 1)).map fun j =>
    let threshold := levelThreshold lowBall.1 offset j
    ⟨c, levelOracle p.radius threshold c
       (fun x => estimate (fun i => nearestMesh (p.queryMesh width) (x i))),
      ScoreMixture.thresholdWeight (p.zeta / 8) p.lambda p.zeta threshold k (j == J)⟩

/-- The public sampling ball is the baseline component. -/
def scoreBaseComponent (p : ScoreSamplerParameters) : LevelMixtureComponent p.dimension :=
  ⟨0, levelOracle (d := p.dimension) p.radius 0 0 (fun _ => 0), ScoreMixture.baselineWeight (p.zeta / 8) p.lambda⟩

/-- Build the finite level enumeration and invoke the bounded count/choose/sample program.
All tapes are supplied separately, so the final sampling coins remain fresh. -/
def runScoreSampler {ks kc : ℕ} {S C : Type}
    (sample : Turing.MultiTapePTM ks Bool S Unit) (count : Turing.MultiTapePTM kc Bool C Unit)
    (p : ScoreSamplerParameters) (width q : ℕ)
    (lowBall : ℕ → ℚ × QPoint p.dimension) (estimate : ℕ → QPoint p.dimension → ℚ)
    (offsetTape countTape : ℕ → List Bool) (drawTape : List Bool) : QPoint p.dimension :=
  let components := (List.range p.levels).flatMap fun i =>
    scoreLevelComponents p width (i + 1) (lowBall (i + 1)) (estimate (i + 1)) (offsetTape i)
  runLevelMixture sample count p.grid p.radius (p.zeta / 2) (p.failureBudget / (2 * p.maxCalls))
    (fun idx : Option (Fin components.length) => idx.elim (scoreBaseComponent p)
      (fun i => components[i.val]))
    (fun idx => countTape (idx.elim 0 (·.val + 1))) q drawTape

theorem levelLastIndex_covers {m B offset : ℚ} (hu : 0 < offset) :
    B + 1 / 16 ≤ levelThreshold m offset (levelLastIndex m B) := by
  have h := Nat.le_ceil (8 * (B - m))
  unfold levelThreshold levelLastIndex
  linarith

end ListDecoding
