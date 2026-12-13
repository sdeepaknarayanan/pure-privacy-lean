module

public import ListDecoding.LocalizingMatrix
public import ListDecoding.AffineTest
public import SumOfSquaresSolver.Algorithm.Coords

/-!
# Executable localizing matrices for a raw selection system

The moment vector omits the constant monomial, fixing its value to one. For a raw
polynomial g and two test monomials a and b, extract the coefficients of g x^(a+b)
to form the affine row of the degree-two feasibility test.
-/

@[expose] public section

open Finset Matrix MvPolynomial SoS SoS.Solver

namespace ListDecoding

/-- Nonconstant moment exponents of degree at most D. -/
def momentExponents (n D : ℕ) : List (List ℕ) :=
  (Mono.all n D).filter fun e => e != List.replicate n 0

def momentDimension (n D : ℕ) : ℕ := (momentExponents n D).length

def testDimension (n D : ℕ) (g : RawPoly) : ℕ :=
  (Mono.all n ((D - SoS.Solver.Poly.degree n g) / 2)).length

def testExponent (n D : ℕ) (g : RawPoly) (i : Fin (testDimension n D g)) : List ℕ :=
  (Mono.all n ((D - SoS.Solver.Poly.degree n g) / 2))[i.val]

def localizedRaw (n D : ℕ) (g : RawPoly) (i j : Fin (testDimension n D g)) : RawPoly :=
  SoS.Solver.Poly.shift n (SoS.Solver.Poly.addE n (testExponent n D g i) (testExponent n D g j)) g

def localizingProgram (n D : ℕ) (g : RawPoly) (slack : ℚ) :
    AffineBlock (momentDimension n D) (testDimension n D g) where
  constant i j := SoS.Solver.Poly.coeff n (localizedRaw n D g i j) (List.replicate n 0) +
    if i = j then slack else 0
  linear r i j := SoS.Solver.Poly.coeff n (localizedRaw n D g i j) (momentExponents n D)[r.val]

/-- The linear functional represented by the nonconstant moments, normalized at one. -/
noncomputable def normalizedMomentMap (n D : ℕ) (y : Fin (momentDimension n D) → ℝ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ :=
  lcoeff ℝ 0 + ∑ r, y r • lcoeff ℝ (Mono.toFinsupp n (momentExponents n D)[r.val])

private theorem momentExponent_length {n D : ℕ} (r : Fin (momentDimension n D)) :
    ((momentExponents n D)[r.val]).length = n := by
  have h := List.getElem_mem (l := momentExponents n D) (n := r.val) r.isLt
  exact (Mono.mem_all.mp (List.mem_filter.mp h).1).1

private theorem zeroExponent_toFinsupp (n : ℕ) : Mono.toFinsupp n (List.replicate n 0) = 0 := by
  ext i
  rw [Mono.toFinsupp_apply]
  simp

/-- The affine block implements the actual localizing matrix plus the public diagonal slack. -/
theorem localizingProgram_correct (n D : ℕ) (g : RawPoly) (slack : ℚ)
    (y : Fin (momentDimension n D) → ℝ) :
    (show Matrix (Fin (testDimension n D g)) (Fin (testDimension n D g)) ℝ from fun i j =>
      ((localizingProgram n D g slack).constant i j : ℝ) +
        ∑ r, ((localizingProgram n D g slack).linear r i j : ℝ) * y r) =
    localizingMatrix (fun i => Mono.toFinsupp n (testExponent n D g i))
      (normalizedMomentMap n D y) (g.toPoly n) + (slack : ℝ) • 1 := by
  ext i j
  change _ = normalizedMomentMap n D y
    (g.toPoly n * (monomial (Mono.toFinsupp n (testExponent n D g i)) 1 *
      monomial (Mono.toFinsupp n (testExponent n D g j)) 1)) +
      (((slack : ℝ) • (1 : Matrix (Fin (testDimension n D g))
        (Fin (testDimension n D g)) ℝ)) i j)
  have hp : (localizedRaw n D g i j).toPoly n =
      g.toPoly n * (monomial (Mono.toFinsupp n (testExponent n D g i)) 1 *
        monomial (Mono.toFinsupp n (testExponent n D g j)) 1) := by
    rw [localizedRaw, SoS.Solver.Poly.toPoly_shift, SoS.Solver.Poly.toFinsupp_addE,
      monomial_mul_monomial, mul_one, mul_comm]
  rw [← hp]
  have hzero := SoS.Solver.Poly.coeff_toPoly (n := n) (localizedRaw n D g i j)
    (m := List.replicate n 0) (by simp)
  rw [zeroExponent_toFinsupp] at hzero
  have hcoeff (r : Fin (momentDimension n D)) :=
    SoS.Solver.Poly.coeff_toPoly (n := n) (localizedRaw n D g i j) (momentExponent_length r)
  simp only [localizingProgram, Rat.cast_add, normalizedMomentMap, LinearMap.add_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, MvPolynomial.lcoeff_apply, hzero, hcoeff,
    smul_eq_mul]
  split <;> simp_all [mul_comm, add_assoc, add_comm]

end ListDecoding
