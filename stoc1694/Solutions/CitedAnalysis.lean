import Mathlib

set_option autoImplicit false

/-!
# Cited results from analysis, stated as hypotheses

Theorem 8.1 of STOC 2027 submission 1694 uses three published results about
log-concave functions and random walks. This file states each one as a `Prop`.
NOTHING HERE IS PROVED OR ASSUMED: a theorem that needs one of these results
takes the corresponding `Prop` as an explicit hypothesis.

Source: L. Lovász and S. Vempala, *The geometry of logconcave functions and
sampling algorithms*, Random Structures & Algorithms 30 (2007), cited as
[LV07]. Transcribed from the revised preprint of March 2005 (`logcon.pdf` in
the formalization folder). Each statement below is either the cited statement
or a special case of it; every deviation is listed in its docstring.

* `PrekopaMarginal`: [LV07, Theorem 5.1], first assertion, credited there to
  Dinghas, Leindler and Prékopa. Used in Lemma 8.14 (submitted p.75), where it
  is applied without a citation, and in Appendix A.4.2 and Lemma A.29.
* `LV07Isoperimetry`: [LV07, Theorem 2.5], for densities with bounded support.
  Used in Appendix A.4.2 (p.224) and Lemma A.29 (p.239).
* `LV07Mixing`: [LV07, Lemma 9.1], which is [Lovász–Simonovits 1993,
  Corollary 1.6(b)], for lazy reversible walks with an atom-free stationary
  law and `s ≤ 1/4`. Used in the same places.

Euclidean space is `EuclideanSpace ℝ (Fin n)` with its Lebesgue measure.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PurePrivacy1694.Cited

/-- Euclidean space `ℝⁿ`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ## Log-concave functions -/

/-- [LV07, §2.1]: `f : V → ℝ₊` is logconcave if
`f (α x + (1 - α) y) ≥ f x ^ α * f y ^ (1 - α)` for all `x, y` and `0 ≤ α ≤ 1`.
Nonnegativity is part of the definition, as `f` takes values in `ℝ₊` there. -/
def LogConcave {V : Type*} [AddCommGroup V] [Module ℝ V] (f : V → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧
    ∀ (x y : V) (α : ℝ), 0 ≤ α → α ≤ 1 →
      f x ^ α * f y ^ (1 - α) ≤ f (α • x + (1 - α) • y)

/-- **[LV07, Theorem 5.1], marginals.** "All marginals … of a logconcave function
are logconcave." A marginal integrates out a block of coordinates; here `ℝⁿ⁺ᵐ`
is written as `ℝⁿ × ℝᵐ` and the second block is integrated out.

Deviation: we assume that `f` is measurable and that every section
`y ↦ f (x, y)` is integrable, so that the marginal is a real number at every
`x`. These assumptions only restrict the statement. -/
def PrekopaMarginal : Prop :=
  ∀ (n m : ℕ) (f : E n × E m → ℝ), LogConcave f → Measurable f →
    (∀ x, Integrable (fun y => f (x, y))) →
    LogConcave (fun x => ∫ y, f (x, y))

/-! ## The cross-ratio distance and isoperimetry -/

/-- Largest parameter `t` with `u + t (v - u)` in `K`. -/
noncomputable def chordHi {n : ℕ} (K : Set (E n)) (u v : E n) : ℝ :=
  sSup {t : ℝ | u + t • (v - u) ∈ K}

/-- Smallest parameter `t` with `u + t (v - u)` in `K`. -/
noncomputable def chordLo {n : ℕ} (K : Set (E n)) (u v : E n) : ℝ :=
  sInf {t : ℝ | u + t • (v - u) ∈ K}

/-- [LV07, §2.3]: for `u, v ∈ K` and `p, q` the endpoints of the chord
`ℓ(u, v) ∩ K`, in the order `p, u, v, q`,
`d_K(u, v) = |u - v| |p - q| / (|p - u| |v - q|)`. Writing
`p = u + t₋ (v - u)` and `q = u + t₊ (v - u)` this is
`(t₊ - t₋) / ((-t₋) (t₊ - 1))`, which is the formula used here. -/
noncomputable def crossRatioDist {n : ℕ} (K : Set (E n)) (u v : E n) : ℝ :=
  (chordHi K u v - chordLo K u v) / ((-chordLo K u v) * (chordHi K u v - 1))

/-- `d_K(S₁, S₂) = inf {d_K(u, v) : u ∈ S₁, v ∈ S₂}`, with the infimum taken over
INTERIOR points of `K`. At a chord endpoint the formula above divides by zero,
which Lean evaluates to `0` while the true value is `+∞`; restricting to interior
points avoids that useless value. Since the boundary of a convex set of positive
volume is null, this version is still implied by [LV07, Theorem 2.5]: move the
boundary points of `S₁` and `S₂` into `S₃`. -/
noncomputable def crossRatioSetDist {n : ℕ} (K S₁ S₂ : Set (E n)) : ℝ :=
  ⨅ u : ↥(S₁ ∩ interior K), ⨅ v : ↥(S₂ ∩ interior K), crossRatioDist K u v

/-- **[LV07, Theorem 2.5].** "Let `f` be a logconcave density function on `ℝⁿ`
with support `K`. For any partition of `K` into three measurable sets
`S₁, S₂, S₃`, `π_f(S₃) ≥ d_K(S₁, S₂) π_f(S₁) π_f(S₂)`."

Here the support is `{x | 0 < f x}` and `π_f(S) = ∫_S f`.
Deviation: we assume that the support is bounded, the only case used in the
paper (the walk lives in a Euclidean ball). This only restricts the statement;
it also keeps the chord endpoints finite. -/
def LV07Isoperimetry : Prop :=
  ∀ (n : ℕ) (f : E n → ℝ), LogConcave f → Integrable f → ∫ x, f x = 1 →
    Bornology.IsBounded {x | 0 < f x} →
    ∀ S₁ S₂ S₃ : Set (E n), MeasurableSet S₁ → MeasurableSet S₂ → MeasurableSet S₃ →
      Disjoint S₁ S₂ → Disjoint S₁ S₃ → Disjoint S₂ S₃ →
      S₁ ∪ S₂ ∪ S₃ = {x | 0 < f x} →
      crossRatioSetDist {x | 0 < f x} S₁ S₂ * (∫ x in S₁, f x) * (∫ x in S₂, f x) ≤
        ∫ x in S₃, f x

/-! ## Conductance and mixing -/

/-- The distribution after `m` steps of the walk `P` started from `σ₀`. -/
noncomputable def stepLaw {n : ℕ} (P : Kernel (E n) (E n)) (σ₀ : Measure (E n)) (m : ℕ) :
    Measure (E n) :=
  (fun μ : Measure (E n) => μ.bind P)^[m] σ₀

/-- [LV07, §9]: the ergodic flow `Φ(S) = ∫_S P_u(ℝⁿ ∖ S) dπ(u)`. -/
noncomputable def ergodicFlow {n : ℕ} (P : Kernel (E n) (E n)) (π : Measure (E n))
    (S : Set (E n)) : ℝ :=
  ∫ u in S, (P u Sᶜ).toReal ∂π

/-- [LV07, §9]: the `s`-conductance
`Φ_s = inf {Φ(A) / (π(A) - s) : s < π(A) ≤ 1/2}`. -/
noncomputable def sConductance {n : ℕ} (P : Kernel (E n) (E n)) (π : Measure (E n)) (s : ℝ) :
    ℝ :=
  ⨅ A : {A : Set (E n) // MeasurableSet A ∧ s < (π A).toReal ∧ (π A).toReal ≤ 1 / 2},
    ergodicFlow P π A.1 / ((π A.1).toReal - s)

/-- [LV07, §9]: the starting error `H_s = sup {|σ₀(A) - π(A)| : π(A) ≤ s}`. -/
noncomputable def startError {n : ℕ} (σ₀ π : Measure (E n)) (s : ℝ) : ℝ :=
  ⨆ A : {A : Set (E n) // MeasurableSet A ∧ (π A).toReal ≤ s},
    |(σ₀ A.1).toReal - (π A.1).toReal|

/-- **[LV07, Lemma 9.1]** = [Lovász–Simonovits 1993, Corollary 1.6(b)].
"Let `0 < s ≤ 1/2`. Then for every measurable `S ⊆ ℝⁿ` and every `m ≥ 0`,
`|σ^m(S) - π(S)| ≤ H_s + (H_s / s) (1 - Φ_s² / 2)^m`," for a random walk on
`ℝⁿ` with stationary distribution `π`.

Deviations, each of which only restricts the statement:
* the walk is lazy (`P_u({u}) ≥ 1/2`) and reversible with respect to `π`;
* `π` has no atoms;
* `s ≤ 1/4` instead of `s ≤ 1/2`.
The printed statement needs these restrictions. Without laziness it fails for
periodic walks; without the atom-free condition it fails for the identity walk
with a two-point `π`. It also fails for `s` near `1/2`: for the lazy resampling
walk `P_u = ½ δ_u + ½ π` with `π` uniform on a ball, `Φ_s = 1/(4 - 8s)`, and at
`s = 0.49`, `σ₀ = δ_p`, `m = 1` the right-hand side is negative. For `s ≤ 1/4`,
laziness and no atoms give `Φ_s ≤ 1/2` (average `Φ(A)` over random unions of half
of `2N` equal-mass cells), and the Lovász–Simonovits induction goes through. The
paper's Metropolis ball walk satisfies all four conditions. -/
def LV07Mixing : Prop :=
  ∀ (n : ℕ) (P : Kernel (E n) (E n)) (π σ₀ : Measure (E n)),
    IsMarkovKernel P → IsProbabilityMeasure π → IsProbabilityMeasure σ₀ → NullSingletonClass π →
    π.bind P = π →
    (∀ A B : Set (E n), MeasurableSet A → MeasurableSet B →
      ∫⁻ u in A, P u B ∂π = ∫⁻ u in B, P u A ∂π) →
    (∀ u, (1 / 2 : ℝ≥0∞) ≤ P u {u}) →
    ∀ s : ℝ, 0 < s → s ≤ 1 / 4 →
      ∀ S : Set (E n), MeasurableSet S → ∀ m : ℕ,
        |(stepLaw P σ₀ m S).toReal - (π S).toReal| ≤
          startError σ₀ π s +
            startError σ₀ π s / s * (1 - sConductance P π s ^ 2 / 2) ^ m

end PurePrivacy1694.Cited
