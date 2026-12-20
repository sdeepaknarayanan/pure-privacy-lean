module

public import ListDecoding.LocalizingProgram
public import ListDecoding.Statement

/-!
# Raw encoding of the selection constraints

The equations in the paper use polynomials in the selection variables, latent
records, mean, and two Gram factors. Direction variables are appended only while
expanding the moment identity and are stripped by exact coefficient extraction.
-/

@[expose] public section

open SoS.Solver

namespace ListDecoding.RawCertificate

def constant (size : ℕ) (c : ℚ) : RawPoly := [(List.replicate size 0, c)]

def indeterminate (size i : ℕ) : RawPoly :=
  [((List.range size).map (fun j => if j = i then 1 else 0), 1)]

def scale (a : ℚ) (p : RawPoly) : RawPoly :=
  p.map fun (e, c) => (e, a * c)

def sub (p q : RawPoly) : RawPoly := p ++ scale (-1) q

def mul (size : ℕ) (p q : RawPoly) : RawPoly := SoS.Solver.Coords.mulRaw size p q

def pow (size : ℕ) (p : RawPoly) : ℕ → RawPoly
  | 0 => constant size 1
  | n + 1 => mul size p (pow size p n)

def homogeneousExponents (dimension order : ℕ) : List (List ℕ) :=
  (Mono.all dimension order).filter fun a => a.sum == order

/-- Public indeterminate offsets for the certificate system. -/
structure Layout where
  records : ℕ
  dimension : ℕ
  order : ℕ

def Layout.directionBasis (a : Layout) : List (List ℕ) :=
  homogeneousExponents a.dimension (a.order / 2)

def Layout.y (a : Layout) (i j : ℕ) : ℕ := a.records + i * a.dimension + j

def Layout.mean (a : Layout) (j : ℕ) : ℕ := a.records + a.records * a.dimension + j

def Layout.gramStart (a : Layout) : ℕ := a.mean a.dimension

def Layout.gram (a : Layout) (i j : ℕ) : ℕ :=
  a.gramStart + i * a.directionBasis.length + j

def Layout.covarianceStart (a : Layout) : ℕ :=
  a.gramStart + a.directionBasis.length ^ 2

def Layout.covariance (a : Layout) (i j : ℕ) : ℕ :=
  a.covarianceStart + i * a.dimension + j

def Layout.size (a : Layout) : ℕ := a.covarianceStart + a.dimension ^ 2

def Layout.extendedSize (a : Layout) : ℕ := a.size + a.dimension

def deviation (a : Layout) (size i j : ℕ) : RawPoly :=
  sub (indeterminate size (a.y i j)) (indeterminate size (a.mean j))

def directionAt (a : Layout) (i : ℕ) : RawPoly :=
  (List.range a.dimension).flatMap fun j =>
    mul a.extendedSize (deviation a a.extendedSize i j)
      (indeterminate a.extendedSize (a.size + j))

def directionNormPower (a : Layout) : RawPoly :=
  pow a.extendedSize ((List.range a.dimension).flatMap fun j =>
    pow a.extendedSize (indeterminate a.extendedSize (a.size + j)) 2) (a.order / 2)

/-- The Gram polynomial in the appended direction variables. -/
def gramPolynomial (a : Layout) : RawPoly :=
  let m := a.directionBasis
  let I := List.range m.length
  I.flatMap fun i => I.flatMap fun j => I.flatMap fun u =>
    let q := mul a.extendedSize (indeterminate a.extendedSize (a.gram i u))
      (indeterminate a.extendedSize (a.gram j u))
    SoS.Solver.Poly.shift a.extendedSize
      (List.replicate a.size 0 ++ SoS.Solver.Poly.addE a.dimension (m.getD i []) (m.getD j [])) q

/-- Extract the coefficient of one direction monomial, retaining a raw internal polynomial. -/
def directionCoefficient (a : Layout) (e : List ℕ) (p : RawPoly) : RawPoly :=
  ((p.filter fun t => (SoS.Solver.Poly.expo a.extendedSize t.1).drop a.size == e).map
    fun (v, c) => (v.take a.size, c))

def momentEquations (a : Layout) (inliers bound gramScale : ℚ) : List RawPoly :=
  let moments := (List.range a.records).flatMap fun i =>
    pow a.extendedSize (directionAt a i) a.order
  let residual := sub (sub (scale bound (directionNormPower a)) (scale (1 / inliers) moments))
    (scale gramScale (gramPolynomial a))
  (homogeneousExponents a.dimension a.order).map fun e => directionCoefficient a e residual

def covarianceEquations (a : Layout) (inliers bound : ℚ) : List RawPoly :=
  let I := List.range a.dimension
  I.flatMap fun i => I.map fun j =>
    let moment := (List.range a.records).flatMap fun k =>
      mul a.size (deviation a a.size k i) (deviation a a.size k j)
    let gram := I.flatMap fun k =>
      mul a.size (indeterminate a.size (a.covariance i k)) (indeterminate a.size (a.covariance j k))
    sub (sub (constant a.size (if i = j then bound else 0)) (scale (1 / inliers) moment)) gram

def weightSum (a : Layout) : RawPoly :=
  (List.range a.records).flatMap (indeterminate a.size)

def weightInequalities (a : Layout) : List RawPoly :=
  (List.range a.records).flatMap fun i => [indeterminate a.size i, sub (constant a.size 1) (indeterminate a.size i)]

def booleanEquations (a : Layout) : List RawPoly :=
  (List.range a.records).map fun i => sub (pow a.size (indeterminate a.size i) 2) (indeterminate a.size i)

def agreementEquations (a : Layout) (read : ℕ → ℕ → ℚ) : List RawPoly :=
  (List.range a.records).flatMap fun i => (List.range a.dimension).map fun j =>
    mul a.size (indeterminate a.size i) (sub (constant a.size (read i j)) (indeterminate a.size (a.y i j)))

def meanRadius (a : Layout) (R : ℚ) : RawPoly :=
  sub (constant a.size (R ^ 2)) ((List.range a.dimension).flatMap
    fun j => pow a.size (indeterminate a.size (a.mean j)) 2)

def gramRadius (a : Layout) : RawPoly :=
  sub (constant a.size 1) ((List.range (a.directionBasis.length ^ 2)).flatMap
    fun j => pow a.size (indeterminate a.size (a.gramStart + j)) 2)

end ListDecoding.RawCertificate
