module

public import ListDecoding.CertificateProgram
public import ListDecoding.ScoreOptimizers
public import ListDecoding.BlockReadout

/-!
# The finite block decoder program

The projected observations are fixed coefficients in the mean and moment equations.
The private candidate stage reads the conditioned means by exact rational division.
-/

@[expose] public section

open SoS.Solver ListDecoding.RawCertificate

namespace ListDecoding

structure BlockSolverParams where
  layout : RawCertificate.Layout
  degree : ℕ
  inliers : ℕ
  Rbar : ℚ
  momentUpper : ℚ
  momentGramScale : ℚ
  momentRadius : ℚ

def BlockSolverParams.moments (p : BlockSolverParams) : ℕ :=
  momentDimension p.layout.size p.degree

def blockMeanEquations (a : RawCertificate.Layout) (k : ℕ) (X : ℕ → ℕ → ℚ) : List RawPoly :=
  (List.range a.dimension).map fun j =>
    let sum := (List.range a.records).flatMap fun i => RawCertificate.scale (X i j)
      (indeterminate a.size i)
    RawCertificate.sub sum (RawCertificate.scale k (indeterminate a.size (a.mean j)))

def blockDirectionAt (a : RawCertificate.Layout) (X : ℕ → ℕ → ℚ) (i : ℕ) : RawPoly :=
  (List.range a.dimension).flatMap fun j =>
    RawCertificate.mul a.extendedSize
      (RawCertificate.sub (RawCertificate.constant a.extendedSize (X i j))
        (indeterminate a.extendedSize (a.mean j)))
      (indeterminate a.extendedSize (a.size + j))

def blockMomentEquationsRaw (a : RawCertificate.Layout) (k : ℕ) (bound gramScale : ℚ)
    (X : ℕ → ℕ → ℚ) : List RawPoly :=
  let moments := (List.range a.records).flatMap fun i =>
    RawCertificate.mul a.extendedSize (indeterminate a.extendedSize i)
      (RawCertificate.pow a.extendedSize (blockDirectionAt a X i) a.order)
  let residual := RawCertificate.sub
    (RawCertificate.sub (RawCertificate.scale bound (directionNormPower a))
      (RawCertificate.scale (1 / (k : ℚ)) moments))
    (RawCertificate.scale gramScale (gramPolynomial a))
  (homogeneousExponents a.dimension a.order).map fun e => directionCoefficient a e residual

def blockSolverBall (p : BlockSolverParams) : RawPoly :=
  let n := p.layout.size
  RawCertificate.sub (RawCertificate.constant n (p.layout.records + p.Rbar ^ 2 + 1))
    ((List.range n).flatMap fun i => RawCertificate.pow n (indeterminate n i) 2)

def blockSolverLocal {n : ℕ} (degree : ℕ) (g : RawPoly) (slack : ℚ) :
    SizedBlock (momentDimension n degree) :=
  ⟨testDimension n degree g, localizingProgram n degree g slack⟩

/-- For fixed spread bound the block optimization is an affine matrix feasibility problem. -/
def blockSolverRows (p : BlockSolverParams) (X : ℕ → ℕ → ℚ)
    (spreadBound slack : ℚ) : List (SizedBlock p.moments) :=
  let a := p.layout
  let localRow : RawPoly → SizedBlock p.moments := fun g =>
    blockSolverLocal (n := a.size) p.degree g slack
  let weight := fun i : Fin a.records => rawAffine a.size p.degree (indeterminate a.size i.val)
  let objective := (⟨a.records + 1, arrowBlock spreadBound 1 weight⟩ : SizedBlock p.moments)
  let radius := p.momentRadius
  let moments := arrowBlock radius radius (Fin.cases ⟨1, 0⟩
    (fun r : Fin p.moments => ⟨0, fun j => if r = j then 1 else 0⟩))
  let card := RawCertificate.sub (weightSum a) (RawCertificate.constant a.size p.inliers)
  let equations := card :: (booleanEquations a ++ blockMeanEquations a p.inliers X ++
    blockMomentEquationsRaw a p.inliers p.momentUpper p.momentGramScale X)
  let ball := blockSolverBall p
  let gram := gramRadius a
  ([objective, ⟨p.moments + 2, moments⟩, localRow (RawCertificate.constant a.size 1),
    localRow ball, localRow gram, localRow (RawCertificate.mul a.size ball gram)] :
    List (SizedBlock p.moments)) ++
    equations.flatMap (fun g => [localRow g, localRow (RawCertificate.scale (-1) g)])

/-- Determine the feasible objective bound, retaining the moments at the upper endpoint. -/
def solveBlockMoments (solve : SoS.Solver.Input → SoS.Solver.Output) (p : BlockSolverParams)
    (X : ℕ → ℕ → ℚ) (delta : ℚ) : Option (BlockMoments p.layout.records p.layout.dimension) := do
  if p.inliers = 0 then none else
    let a := p.layout
    let slack := delta - delta ^ 2
    let resolution := delta ^ 2 / 4
    let tol := delta ^ 2 / (8 * (a.records + 1))
    let cap : ℚ := 2 * a.records
    let solveAt := fun T => solveAffineBlocks solve p.momentRadius tol (blockSolverRows p X T slack)
    let _ ← solveAt cap
    let hi := (scoreInterval (fun T => (solveAt T).isSome) cap
      (MaxCut.clogQ (cap / resolution) + 1)).2
    let x ← solveAt hi
    let read := fun g => (rawAffine a.size p.degree g).constant +
      ((List.finRange p.moments).map fun r => (rawAffine a.size p.degree g).linear r * x r).sum
    return {
      weight := fun i => read (indeterminate a.size i.val)
      numerator := fun i j => read (RawCertificate.mul a.size (indeterminate a.size i.val)
        (indeterminate a.size (a.mean j.val))) }

/-- The nonprivate decoder produces exactly the prescribed number of rational candidates. -/
def runBlockDecoder (solve : SoS.Solver.Input → SoS.Solver.Output) (p : BlockSolverParams)
    (X : ℕ → ℕ → ℚ) (threshold R τ : ℚ) (slots width : ℕ) (coins : List Bool) : Output :=
  blockReadout (solveBlockMoments solve p X (threshold ^ 2)) threshold R τ slots width coins

theorem runBlockDecoder_length (solve : SoS.Solver.Input → SoS.Solver.Output)
    (p : BlockSolverParams) (X : ℕ → ℕ → ℚ) (threshold R τ : ℚ) (slots width : ℕ)
    (coins : List Bool) :
    (runBlockDecoder solve p X threshold R τ slots width coins).length = slots :=
  blockReadout_length _ _ _ _ _ _ _

theorem runBlockDecoder_norm_le (solve : SoS.Solver.Input → SoS.Solver.Output)
    (p : BlockSolverParams) (X : ℕ → ℕ → ℚ) (threshold R τ : ℚ) (slots width : ℕ)
    (coins : List Bool) (hR : 0 ≤ R) (hτ : 0 < τ) :
    ∀ c ∈ runBlockDecoder solve p X threshold R τ slots width coins,
      ∃ x : QPoint p.layout.dimension, c = List.ofFn x ∧ ‖ofRat x‖ ≤ (R : ℝ) :=
  blockReadout_norm_le _ _ _ _ _ _ _ hR hτ

end ListDecoding
