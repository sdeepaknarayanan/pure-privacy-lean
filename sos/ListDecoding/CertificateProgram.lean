module

public import ListDecoding.RawCertificateSystem

/-!
# The finite affine program for a certificate test

Every block is assembled from rational input. Constant moments are folded into the
affine constant term. A test threshold fixes every right-hand side, leaving an
instance of the degree-two affine matrix solver.
-/

@[expose] public section

open SoS.Solver

namespace ListDecoding

structure AffineScalar (n : ℕ) where
  constant : ℚ
  linear : Fin n → ℚ

def AffineScalar.shift {n : ℕ} (a : AffineScalar n) (c : ℚ) : AffineScalar n :=
  { a with constant := a.constant + c }

def rawAffine (n D : ℕ) (p : RawPoly) : AffineScalar (momentDimension n D) :=
  ⟨SoS.Solver.Poly.coeff n p (List.replicate n 0),
    fun r => SoS.Solver.Poly.coeff n p (momentExponents n D)[r.val]⟩

/-- A block with fixed diagonal and affine off-diagonal first row and column. -/
def arrowBlock {n q : ℕ} (head body : ℚ) (coordinates : Fin q → AffineScalar n) :
    AffineBlock n (q + 1) :=
  let entry : Fin (q + 1) → Fin (q + 1) → AffineScalar n :=
    Fin.cases (Fin.cases ⟨head, 0⟩ coordinates)
      (fun i => Fin.cases (coordinates i) (fun j => ⟨if i = j then body else 0, 0⟩))
  ⟨fun i j => (entry i j).constant, fun r i j => (entry i j).linear r⟩

abbrev SizedBlock (n : ℕ) := Sigma (AffineBlock n)

/-- Pad with zeros to the common size used by the executable affine solver. -/
def padAffineBlock {n : ℕ} (D : ℕ) (B : SizedBlock n) : AffineBlock n D where
  constant i j :=
    if hi : i.val < B.1 then
      if hj : j.val < B.1 then B.2.constant ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else 0
  linear r i j :=
    if hi : i.val < B.1 then
      if hj : j.val < B.1 then B.2.linear r ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else 0

def affineBlockWidth {n : ℕ} (B : List (SizedBlock n)) : ℕ :=
  B.foldl (fun m A => max m A.1) 1

/-- A ball for the lifted moment and Gram factor coordinates. -/
def liftBallBound {n : ℕ} (R : ℚ) (blocks : List (SizedBlock n)) : ℚ :=
  1 + R ^ 2 + (blocks.map fun ⟨k, A⟩ => ((List.finRange k).map fun i =>
    |A.constant i i| + R * ((List.finRange n).map fun r => |A.linear r i i|).sum).sum).sum

def solveAffineBlocks {n : ℕ} (solve : SoS.Solver.Input → SoS.Solver.Output) (radius tolerance : ℚ)
    (blocks : List (SizedBlock n)) : Option (Fin n → ℚ) := do
  let width := affineBlockWidth blocks
  let padded : Fin blocks.length → AffineBlock n width := fun i => padAffineBlock width blocks[i.val]
  let out ← testAffine solve padded (liftBallBound radius blocks) (tolerance / width)
  let m := liftSize n blocks.length width
  return fun i => SolverLift.evalRawMoments m out
    (RawCertificate.indeterminate m (liftMoment (blocks := blocks.length) (size := width) i).val)

structure CertificateProgramParams where
  layout : RawCertificate.Layout
  degree : ℕ
  inliers : ℚ
  R : ℚ
  eta : ℚ
  nu : ℚ
  momentRadius : ℚ
  momentUpper : ℚ
  momentGramScale : ℚ
  covarianceUpper : ℚ

def CertificateProgramParams.moments (p : CertificateProgramParams) : ℕ :=
  momentDimension p.layout.size p.degree

def CertificateProgramParams.localBlock (p : CertificateProgramParams) (slack : ℚ)
    (poly : RawPoly) : SizedBlock p.moments :=
  ⟨testDimension p.layout.size p.degree poly, localizingProgram p.layout.size p.degree poly slack⟩

/-- The linear sketch coordinates, in the mean variables of the raw certificate. -/
def rawSketch {q : ℕ} (a : RawCertificate.Layout) (Z : Fin q → ℕ → ℕ → ℚ)
    (row : Fin q) : RawPoly :=
  (List.range a.dimension).flatMap fun i => (List.range a.dimension).flatMap fun j =>
    RawCertificate.scale (Z row i j) (RawCertificate.mul a.size
      (RawCertificate.indeterminate a.size (a.mean i))
      (RawCertificate.indeterminate a.size (a.mean j)))

/-- The localizing rows, spread, and the two sketch bounds of one certificate. -/
def certificateBlocks {q : ℕ} (p : CertificateProgramParams) (X : ℕ → ℕ → ℚ)
    (Z : Fin q → ℕ → ℕ → ℚ) (level threshold : ℚ) (θ : Option (QPoint q)) :
    List (SizedBlock p.moments) :=
  let a := p.layout
  let s := p.nu * threshold
  let radius := p.momentRadius + s
  let localRow := p.localBlock s
  let cardinal := p.localBlock ((1 + p.inliers - level) * s)
  let positivity := localRow (RawCertificate.constant a.size 1)
  let rows := RawCertificate.weightInequalities a ++ [RawCertificate.meanRadius a p.R,
    RawCertificate.gramRadius a]
  let eqs := RawCertificate.booleanEquations a ++ RawCertificate.agreementEquations a X ++
    RawCertificate.momentEquations a p.inliers p.momentUpper p.momentGramScale ++
    RawCertificate.covarianceEquations a p.inliers p.covarianceUpper
  let lower := cardinal (RawCertificate.sub (RawCertificate.weightSum a)
    (RawCertificate.constant a.size level))
  let upper := cardinal (RawCertificate.sub (RawCertificate.constant a.size p.inliers)
    (RawCertificate.weightSum a))
  let spread := arrowBlock ((16 + p.nu) * threshold) (1 + s)
    (fun i : Fin a.records => rawAffine a.size p.degree (RawCertificate.indeterminate a.size i.val))
  let moments := arrowBlock radius radius (Fin.cases ⟨1, 0⟩
    (fun r : Fin p.moments => ⟨0, fun j => if r = j then 1 else 0⟩))
  let sketch := fun r : Fin q => rawAffine a.size p.degree (rawSketch a Z r)
  let normBound := 2 * p.R ^ 2 - p.eta / 4 + s
  let normRow := (⟨q + 1, arrowBlock normBound normBound sketch⟩ : SizedBlock p.moments)
  let proximityRows := match θ with
    | none => []
    | some v => [⟨q + 1, arrowBlock (p.eta + s) (p.eta + s) (fun r => (sketch r).shift (-v r))⟩]
  [positivity, lower, upper, ⟨a.records + 1, spread⟩, ⟨p.moments + 2, moments⟩, normRow] ++
    rows.map localRow ++ eqs.flatMap (fun g => [localRow g, localRow (RawCertificate.scale (-1) g)]) ++
      proximityRows

/-- One threshold test, optionally omitting proximity for the low-ball routine. -/
def solveCertificateAt {q : ℕ} (solve : SoS.Solver.Input → SoS.Solver.Output) (p : CertificateProgramParams)
    (X : ℕ → ℕ → ℚ) (Z : Fin q → ℕ → ℕ → ℚ) (level threshold accuracy : ℚ)
    (θ : Option (QPoint q)) : Option (Fin p.moments → ℚ) :=
  solveAffineBlocks solve (p.momentRadius + p.nu * threshold) (p.nu * accuracy)
    (certificateBlocks p X Z level threshold θ)

end ListDecoding
