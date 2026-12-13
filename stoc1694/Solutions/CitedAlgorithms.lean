import Solutions.PolyBit

set_option autoImplicit false

/-!
# Cited algorithms, stated as hypotheses in the bit-time model

Theorem 1.1 uses two published algorithms over
convex bodies given by oracles. This file states each one as a `Prop` in the
model of `Solutions/PolyBit.lean`. NOTHING HERE IS PROVED OR ASSUMED: a theorem
that needs one of them takes the corresponding `Prop` as an explicit hypothesis.

* `GLSWeakOptimization`: M. Grötschel, L. Lovász, A. Schrijver, *Geometric
  Algorithms and Combinatorial Optimization*, 2nd corrected edition, Springer
  1993, Corollary (4.2.7): "There exists an oracle-polynomial time algorithm
  that solves the weak optimization problem for every circumscribed convex body
  (K; n, R) given by a weak separation oracle." The problems are (2.1.10) WOPT
  and (2.1.13) WSEP; circumscribed bodies are (2.1.16). Used in Lemmas A13,
  A24 and A27 in the implementation of Theorem 1.1.
* `LVVolume`: L. Lovász and S. Vempala, *Simulated annealing in convex bodies
  and an O*(n⁴) volume algorithm*, J. Comput. System Sci. 72 (2006), Theorem 1.1
  with the paragraph that follows it: the volume of a convex body `K` given by a
  (weak) membership oracle and `R` with `B ⊆ K ⊆ R B` can be approximated to
  relative error `ε` with probability `1 - δ` using `O*(n⁴)` oracle calls and
  `O*(n⁶)` arithmetic operations on numbers with polylogarithmically many
  digits. Used in Lemma A28 in the implementation of Theorem 1.1.

## How the oracle statements are rendered

A family of bodies is indexed by an instance string that encodes `n`, `R` and a
free-form name: `instanceCode n R name`. An oracle is ONE bit function for the
whole family, applied to the instance string and the query. It must return the
exact encoding of a valid answer for every query on every instance that
satisfies the promises. The hypothesis then provides ONE bit function (or
randomized bit algorithm) for the whole family with the stated guarantee.

The oracle model of GLS counts an oracle call as one step and requires answers of
polynomial length; substituting a polynomial-time oracle gives a polynomial-time
algorithm (GLS, §1.2). Rendering this as "`PolyBit` oracle ⇒ `PolyBit`
algorithm" uses, in both directions, that `PolyBit` is exactly polynomial time.
That equivalence is the standard simulation argument and is NOT formalized here
(see `Solutions/PolyBit.lean`). One more step is not literally in GLS: their
running-time bound holds for each fixed polynomial bounding the oracle's answer
lengths, while here that polynomial may grow with the instance (through the name
and `R`). This is harmless for the ellipsoid method, which reads and rounds each
answer in time linear in its length, but it is our reading.

## What the LV06 statement adds to the printed theorem

These points are our reading, not text of [LV06]:
* fair random bits replace the real-valued random choices of the algorithm;
* the cost bound is worst-case on every random tape (the printed bound counts
  oracle calls and arithmetic operations, with no expectation);
* the accuracy `ε = 1/k` is given in unary, because the cost grows like `1/ε²`,
  while the confidence `δ` is given in binary, because the cost grows like
  `log (1/δ)`.
The paper (Lemma A28) additionally stops each run after a public multiple of its
work bound; with a worst-case bound that cutoff is never reached.

Vectors are `Fin n → ℝ` with the Euclidean norm written out explicitly; the
default norm on `Fin n → ℝ` is the sup norm and is not used.
-/

open MeasureTheory

namespace PurePrivacy1694.Cited

/-! ## Encodings -/

/-- A natural number: its bit length in unary, a separator, then its bits. -/
def encNat (n : ℕ) : List Bool :=
  List.replicate n.bits.length true ++ false :: n.bits

/-- A rational number: sign bit, absolute numerator, denominator (reduced form). -/
def encRat (q : ℚ) : List Bool :=
  decide (q.num < 0) :: (encNat q.num.natAbs ++ encNat q.den)

/-- A list of rationals: its length, then the entries. -/
def encRatList (l : List ℚ) : List Bool :=
  encNat l.length ++ l.flatMap encRat

/-- A rational vector. -/
def encVec {n : ℕ} (y : Fin n → ℚ) : List Bool := encRatList (List.ofFn y)

/-- The instance string of a body in a family: dimension IN UNARY, outer radius,
name. GLS measure a circumscribed body by `⟨K⟩ = n + ⟨R⟩`, so the dimension is
written in unary. With a binary `n`, `LVVolume` would be false: for the cube
`[-1, 1]ⁿ` the volume `2ⁿ` needs `n` output bits while the volume query would have
length `O(log n)`. -/
def instanceCode (n : ℕ) (R : ℚ) (name : List Bool) : List Bool :=
  bitPair (List.replicate n true) (bitPair (encRat R) name)

/-! ## Euclidean geometry on `Fin n → ℝ` -/

/-- The Euclidean norm. -/
noncomputable def eNorm {n : ℕ} (x : Fin n → ℝ) : ℝ := Real.sqrt (∑ i, x i ^ 2)

/-- The closed Euclidean ball of radius `r` about the origin. -/
def eBall (n : ℕ) (r : ℝ) : Set (Fin n → ℝ) := {x | eNorm x ≤ r}

/-- GLS `S(K, ε)`: points within distance `ε` of `K`. -/
def outerNbhd {n : ℕ} (K : Set (Fin n → ℝ)) (ε : ℝ) : Set (Fin n → ℝ) :=
  {x | ∃ z ∈ K, eNorm (x - z) ≤ ε}

/-- GLS `S(K, -ε)`: points whose ball of radius `ε` lies in `K`. -/
def innerNbhd {n : ℕ} (K : Set (Fin n → ℝ)) (ε : ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ z, eNorm (x - z) ≤ ε → z ∈ K}

/-- A rational vector as a real vector. -/
def toReal {n : ℕ} (y : Fin n → ℚ) : Fin n → ℝ := fun i => (y i : ℝ)

/-- The pairing `cᵀ x`. -/
def pairing {n : ℕ} (c : Fin n → ℚ) (x : Fin n → ℝ) : ℝ := ∑ i, (c i : ℝ) * x i

/-- A circumscribed convex body (GLS (2.1.16)): compact, convex, with nonempty
interior, inside the ball of radius `R > 0`. -/
def CircumscribedBody {n : ℕ} (K : Set (Fin n → ℝ)) (R : ℚ) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty ∧ 0 < R ∧ K ⊆ eBall n R

/-! ## The weak problems -/

/-- GLS (2.1.13) WSEP. Answer `none`: assert `y ∈ S(K, δ)`. Answer `some c`:
`‖c‖_∞ = 1` and `cᵀ x ≤ cᵀ y + δ` for every `x ∈ S(K, -δ)`. -/
def WSEPValid {n : ℕ} (K : Set (Fin n → ℝ)) (y : Fin n → ℚ) (δ : ℚ) :
    Option (Fin n → ℚ) → Prop
  | none => toReal y ∈ outerNbhd K δ
  | some c => ((∀ i, |c i| ≤ 1) ∧ ∃ i, |c i| = 1) ∧
      ∀ x ∈ innerNbhd K δ, pairing c x ≤ pairing c (toReal y) + δ

/-- GLS (2.1.10) WOPT. Answer `none`: assert `S(K, -ε) = ∅`. Answer `some y`:
`y ∈ S(K, ε)` and `cᵀ x ≤ cᵀ y + ε` for every `x ∈ S(K, -ε)`. -/
def WOPTValid {n : ℕ} (K : Set (Fin n → ℝ)) (c : Fin n → ℚ) (ε : ℚ) :
    Option (Fin n → ℚ) → Prop
  | none => innerNbhd K ε = ∅
  | some y => toReal y ∈ outerNbhd K ε ∧
      ∀ x ∈ innerNbhd K ε, pairing c x ≤ pairing c (toReal y) + ε

/-- GLS (2.1.14) WMEM. Answer `true`: assert `y ∈ S(K, δ)`. Answer `false`:
assert `y ∉ S(K, -δ)`. -/
def WMEMValid {n : ℕ} (K : Set (Fin n → ℝ)) (y : Fin n → ℚ) (δ : ℚ) (b : Bool) : Prop :=
  (b = true → toReal y ∈ outerNbhd K δ) ∧ (b = false → toReal y ∉ innerNbhd K δ)

/-! ## Queries and answers as bit strings -/

/-- A separation or membership query `(y, δ)` on an instance. -/
def pointQuery (n : ℕ) (R : ℚ) (name : List Bool) (y : Fin n → ℚ) (δ : ℚ) : List Bool :=
  bitPair (instanceCode n R name) (bitPair (encVec y) (encRat δ))

/-- An optimization query `(c, ε)` on an instance. -/
def optQuery (n : ℕ) (R : ℚ) (name : List Bool) (c : Fin n → ℚ) (ε : ℚ) : List Bool :=
  bitPair (instanceCode n R name) (bitPair (encVec c) (encRat ε))

/-- A volume query: accuracy `1/k` in unary, confidence `δ` in binary. -/
def volQuery (n : ℕ) (R : ℚ) (name : List Bool) (k : ℕ) (δ : ℚ) : List Bool :=
  bitPair (instanceCode n R name) (bitPair (List.replicate k true) (encRat δ))

/-- An optional vector answer: `none` as `[false]`, `some y` as `true` then `y`. -/
def encOptVec {n : ℕ} : Option (Fin n → ℚ) → List Bool
  | none => [false]
  | some y => true :: encVec y

/-! ## The two contracts -/

/-- **GLS (4.2.7) in the bit-time model.** For every family of circumscribed
convex bodies and every bit function `sep` that answers the weak separation
problem correctly on every instance, there is one bit function `opt` that
answers the weak optimization problem correctly on every such instance. -/
def GLSWeakOptimization : Prop :=
  ∀ (K : (n : ℕ) → ℚ → List Bool → Set (Fin n → ℝ)) (sep : List Bool → List Bool),
    PolyBit sep →
    ∃ opt : List Bool → List Bool, PolyBit opt ∧
      ∀ (n : ℕ) (R : ℚ) (name : List Bool), CircumscribedBody (K n R name) R →
        (∀ (y : Fin n → ℚ) (δ : ℚ), 0 < δ →
          ∃ a, sep (pointQuery n R name y δ) = encOptVec a ∧ WSEPValid (K n R name) y δ a) →
        ∀ (c : Fin n → ℚ) (ε : ℚ), 0 < ε →
          ∃ a, opt (optQuery n R name c ε) = encOptVec a ∧ WOPTValid (K n R name) c ε a

/-- The probability of an event under a law on bit strings. -/
noncomputable def probOf (P : PMF (List Bool)) (E : Set (List Bool)) : ℝ :=
  (P.toOuterMeasure E).toReal

/-- **[LV06, Theorem 1.1] in the bit-time model.** For every family of convex
bodies with `B ⊆ K ⊆ R B` and every bit function `mem` that answers the weak
membership problem correctly on every instance, there is one randomized bit
algorithm `V` which, on every such instance, for every `k ≥ 1` and every
`0 < δ < 1`, returns a rational within relative error `1/k` of the volume with
probability at least `1 - δ` over its fair random bits. Its bit-time and number
of random bits are polynomial in the length of its input on every tape. -/
def LVVolume : Prop :=
  ∀ (K : (n : ℕ) → ℚ → List Bool → Set (Fin n → ℝ)) (mem : List Bool → List Bool),
    PolyBit mem →
    ∃ V : RandAlg,
      ∀ (n : ℕ) (R : ℚ) (name : List Bool),
        1 ≤ n → 1 ≤ R → Convex ℝ (K n R name) → IsCompact (K n R name) →
        eBall n 1 ⊆ K n R name → K n R name ⊆ eBall n R →
        (∀ (y : Fin n → ℚ) (δ : ℚ), 0 < δ →
          ∃ b, mem (pointQuery n R name y δ) = [b] ∧ WMEMValid (K n R name) y δ b) →
        ∀ (k : ℕ) (δ : ℚ), 1 ≤ k → 0 < δ → δ < 1 →
          1 - (δ : ℝ) ≤ probOf (V.law (volQuery n R name k δ))
            {out | ∃ q : ℚ, out = encRat q ∧
              (1 - 1 / (k : ℝ)) * (volume (K n R name)).toReal ≤ q ∧
              (q : ℝ) ≤ (1 + 1 / (k : ℝ)) * (volume (K n R name)).toReal}

end PurePrivacy1694.Cited
