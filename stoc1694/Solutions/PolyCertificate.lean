import Solutions.PolyGraphPreparation
import Solutions.PolyNonbacktracking
import Solutions.PolyCertificateAlgebra

set_option autoImplicit false

/-!
# The exact certificate matrix is a PolyBit map on the graph encoding

The public degree cutoff, walk length, pivot exponent, and rational
coefficients are fixed for a given bit map. The map works uniformly over the
number of vertices.
-/

namespace PurePrivacy1694.PolyCertificate

open Polynomial PolyComputable
open PolyElimination (gridCodec Grid)
open PolyMatrix (encodeRect)

/-- The rational values of the submitted certificate. -/
def certQRat {n : ℕ} (B l k : ℕ) (t s : ℚ) (G : KSMain.Graph n) :
    Matrix (Fin n) (Fin n) ℚ :=
  certFormula k t (certK0Rat B t) s (truncAdjRat B G) (retainedDegreesRat B G)
    (walkMatrixRat B l G)

/-- Each exact rational entry casts to the original real certificate. -/
theorem certQRat_cast {n : ℕ} (B l k : ℕ) (t s : ℚ) (G : KSMain.Graph n) (i j : Fin n) :
    (certQRat B l k t s G i j : ℝ) =
      KSCert.certQ B l k (t : ℝ) (KSCert.certK₀ B (t : ℝ)) (s : ℝ) G i j :=
  certFormula_cast B l k t s G i j

private def runtimeCert (B l k : ℕ) (t s : ℚ) (g : BoolGrid) : Grid :=
  runtimeCertMatrix k (certK0Rat B t) s (runtimeHessian B t g)
    (runtimeWalk l (runtimeTrunc B g))

private theorem poly_runtimeCert (B l k : ℕ) (t s : ℚ) :
    PolyComputable boolGridCodec gridCodec (runtimeCert B l k t s) := by
  obtain ⟨emit, he, ee⟩ := poly_runtimeCertMatrix k (certK0Rat B t) s
  obtain ⟨hessian, hh, eh⟩ := poly_runtimeHessian B t
  obtain ⟨trunc, ht, et⟩ := poly_runtimeTrunc B
  obtain ⟨walk, hw, ew⟩ := poly_runtimeWalk l
  refine ⟨fun w => emit (bitPair (hessian w) (walk (trunc w))),
    PolyBit.comp he (PolyBit.pair hh (PolyBit.comp hw ht)), ?_⟩
  intro g
  change emit (bitPair (hessian (boolGridCodec.encode g))
    (walk (trunc (boolGridCodec.encode g)))) = _
  rw [eh, et, ew]
  exact ee (runtimeHessian B t g, runtimeWalk l (runtimeTrunc B g))

private theorem runtimeCert_encode {n : ℕ} (B l k : ℕ) (t s : ℚ) (G : KSMain.Graph n) :
    runtimeCert B l k t s (encodeBoolGrid (KSMain.adj G)) =
      encodeRect (certQRat B l k t s G) := by
  unfold runtimeCert certQRat
  rw [runtimeHessian_encode, runtimeTrunc_encode, runtimeWalk_encode]
  exact runtimeCertMatrix_encode k t (certK0Rat B t) s
    (truncAdjRat B G) (retainedDegreesRat B G) (walkMatrixRat B l G)

/-- The bit program computes the same certificate on every canonically
encoded graph. Its class is independent of the input graph size. -/
theorem poly_certQ (B l k : ℕ) (t s : ℚ) :
    ∃ f : List Bool → List Bool, PolyBit f ∧
      ∀ {n : ℕ} (G : KSMain.Graph n),
        f (KSMain.encodeGraph G) = gridCodec.encode (encodeRect (certQRat B l k t s G)) := by
  obtain ⟨decode, hd, ed⟩ := poly_decodeGraph
  obtain ⟨compute, hc, ec⟩ := poly_runtimeCert B l k t s
  refine ⟨fun w => compute (decode w), hc.comp hd, ?_⟩
  intro n G
  change compute (decode (KSMain.encodeGraph G)) = _
  rw [ed G, ec, runtimeCert_encode]

/-- The same uniform bit program has a polynomial output length in the vertex
count. This follows from its PolyBit certificate and the exact input length. -/
theorem poly_certQ_length (B l k : ℕ) (t s : ℚ) :
    ∃ (f : List Bool → List Bool) (p : Polynomial ℕ), PolyBit f ∧
      ∀ {n : ℕ} (G : KSMain.Graph n),
        f (KSMain.encodeGraph G) = gridCodec.encode (encodeRect (certQRat B l k t s G)) ∧
        (f (KSMain.encodeGraph G)).length ≤ p.eval n := by
  obtain ⟨f, hf, hEq⟩ := poly_certQ B l k t s
  obtain ⟨p, hp⟩ := hf.length_le
  refine ⟨f, p.comp (X * X + X + 1), hf, ?_⟩
  intro n G
  refine ⟨hEq G, ?_⟩
  simpa [eval_comp, KSMain.encodeGraph_length, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
    using hp (KSMain.encodeGraph G)

end PurePrivacy1694.PolyCertificate
