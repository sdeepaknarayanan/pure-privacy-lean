import Mathlib

set_option autoImplicit false

/-!
# Polynomial bit-time as an inductively defined class of functions

STOC 2027 submission 1694 states its running times as a polynomial number of
bit operations and fair random bits (Appendix A). This file fixes what
"polynomial bit-time" means in every final statement of this project.

`PolyBit f` says that a function `f : List Bool → List Bool` on bit strings can
be built from six linear-time string operations by pairing, composition, case
distinction on a leading bit, and iteration. An iteration runs a polynomial
number of rounds, and all its intermediate strings must have polynomial length.
No arithmetic, optimization, integration or sampling primitive is supplied.

Scope of the claim. Every constructor preserves polynomial-time computability
on a multitape Turing machine, by the usual simulation: the base functions take
linear time, and an iteration of `p(|w|)` rounds on strings of length at most
`q(|w|)` costs `p(|w|)` times a polynomial in `q(|w|)`. Conversely the class
contains every polynomial-time function, by simulating the machine for
`p(|w|)` steps. These two facts are the standard argument behind Cobham's
characterization of polynomial time. THEY ARE NOT FORMALIZED HERE. Mathlib has
`Turing.TM2ComputableInPolyTime`, but its closure under composition is still a
`proof_wanted` at the pinned commit, so no statement of this project is phrased
with Turing machines.

Nothing in this file is specific to one theorem of the paper.
-/

namespace PurePrivacy1694

/-- Self-delimiting pairing of two bit strings: the length of `x` in unary,
a `false` separator, then `x` followed by `y`. Its length is `2|x| + 1 + |y|`. -/
def bitPair (x y : List Bool) : List Bool :=
  List.replicate x.length true ++ false :: (x ++ y)

/-- Number of leading `true` bits. -/
def leadingOnes : List Bool → ℕ
  | true :: w => leadingOnes w + 1
  | _ => 0

/-- First component of a pair. Total: defined on every bit string. -/
def bitFst (w : List Bool) : List Bool :=
  (w.drop (leadingOnes w + 1)).take (leadingOnes w)

/-- Second component of a pair. Total: defined on every bit string. -/
def bitSnd (w : List Bool) : List Bool :=
  w.drop (2 * leadingOnes w + 1)

theorem leadingOnes_replicate (k : ℕ) (w : List Bool) :
    leadingOnes (List.replicate k true ++ false :: w) = k := by
  induction k with
  | zero => simp [leadingOnes]
  | succ k ih => simp [List.replicate_succ, leadingOnes, ih]

theorem bitPair_length (x y : List Bool) :
    (bitPair x y).length = 2 * x.length + 1 + y.length := by
  simp [bitPair]
  omega

/-- The projections invert the pairing. -/
@[simp] theorem bitFst_bitPair (x y : List Bool) : bitFst (bitPair x y) = x := by
  have h : leadingOnes (bitPair x y) = x.length := leadingOnes_replicate _ _
  have hd : (bitPair x y).drop (x.length + 1) = x ++ y := by
    have : bitPair x y = (List.replicate x.length true ++ [false]) ++ (x ++ y) := by
      simp [bitPair]
    rw [this]
    exact List.drop_left' (by simp)
  rw [bitFst, h, hd]
  exact List.take_left' rfl

@[simp] theorem bitSnd_bitPair (x y : List Bool) : bitSnd (bitPair x y) = y := by
  have h : leadingOnes (bitPair x y) = x.length := leadingOnes_replicate _ _
  have : bitPair x y = (List.replicate x.length true ++ [false] ++ x) ++ y := by
    simp [bitPair]
  rw [bitSnd, h, this]
  exact List.drop_left' (by simp; omega)

/-- Polynomial bit-time functions on bit strings.

The six base functions are the identity, constants, prepending a bit, removing
the first bit, and the two projections of `bitPair`. The class is closed under
pairing, composition, a three-way case distinction on the head of a computed
string, and iteration. In `iter` the number of rounds is a fixed polynomial `p`
of the input length, and every intermediate string is at most `q` of the input
length. Without the bound `q`, repeated doubling would produce strings of
exponential length. -/
inductive PolyBit : (List Bool → List Bool) → Prop
  | id : PolyBit (fun w => w)
  | const (c : List Bool) : PolyBit (fun _ => c)
  | cons (b : Bool) : PolyBit (fun w => b :: w)
  | tail : PolyBit (fun w => w.tail)
  | fst : PolyBit bitFst
  | snd : PolyBit bitSnd
  | pair {f g : List Bool → List Bool} :
      PolyBit f → PolyBit g → PolyBit (fun w => bitPair (f w) (g w))
  | comp {f g : List Bool → List Bool} :
      PolyBit f → PolyBit g → PolyBit (fun w => f (g w))
  | cases {c f₀ f₁ f₂ : List Bool → List Bool} :
      PolyBit c → PolyBit f₀ → PolyBit f₁ → PolyBit f₂ →
      PolyBit (fun w =>
        match c w with
        | [] => f₀ w
        | false :: _ => f₁ w
        | true :: _ => f₂ w)
  | iter {step : List Bool → List Bool} (p q : Polynomial ℕ) :
      PolyBit step →
      (∀ (w : List Bool) (k : ℕ), k ≤ p.eval w.length →
        (step^[k] w).length ≤ q.eval w.length) →
      PolyBit (fun w => step^[p.eval w.length] w)

/-- A randomized algorithm with polynomial bit-time and a polynomial number of
fair random bits. The same deterministic map is applied on every input and
every tape, so the bounds are worst-case over inputs and over randomness. -/
structure RandAlg where
  /-- The deterministic map, applied to `bitPair input tape`. -/
  map : List Bool → List Bool
  /-- The number of fair random bits, as a polynomial in the input length. -/
  bits : Polynomial ℕ
  /-- The map has polynomial bit-time. -/
  polyBit : PolyBit map

namespace RandAlg

/-- The output on a given input and a given random tape. -/
def run (A : RandAlg) (input tape : List Bool) : List Bool :=
  A.map (bitPair input tape)

/-- The output law on a given input: the tape consists of exactly
`bits(|input|)` independent fair bits. -/
noncomputable def law (A : RandAlg) (input : List Bool) : PMF (List Bool) :=
  (PMF.uniformOfFintype (Fin (A.bits.eval input.length) → Bool)).map
    fun tape => A.run input (List.ofFn tape)

end RandAlg

end PurePrivacy1694
