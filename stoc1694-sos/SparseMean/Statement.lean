import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Theorem 10.1 (private sparse mean estimation): law-level statement

This file states Theorem 10.1 (`thm:sparse-main`) of *Pure privacy for structured problems in
polynomial time* (STOC 2027 submission 1694) for the ideal Algorithm 10.19 (`alg:sparse`), without
the running-time sentence. It is the only file a reader has to check, together with Mathlib.
Results are cited by their number in the submitted PDF and by their tex label.

## Conventions

* **Vectors.** `Vec d` is `ℝ^d` with the Euclidean norm. `l1Norm`, `restrictTo S x` (the vector
  `x_S`), `IsSparse k x` (`‖x‖₀ ≤ k`) and `sparseNorm k x` (`‖x‖_{2,k}`, the Euclidean norm of
  the `k` entries of largest absolute value, written as the largest `‖x_S‖₂` over `|S| ≤ k`)
  follow Section 6.5.2 (`sec:rip-vectors`).
* **Data sets and adjacency.** A data set is `X : Fin n → Vec d`. Two data sets of the same size
  `n` are adjacent (`Neighbor`) when they agree outside one index (replacement adjacency).
  `IsCorruption η X⋆ X` is Definition 10.7 (`def:sparse-corruption`): `X i ≠ X⋆ i` for at most
  `η n` indices.
* **Certifiable means, abstractly.** Milestone 1 works with an abstract family
  `M_T(X) ⊆ ℝ^d` (`CertFamily`) that carries exactly the properties of Definition 10.5
  (`def:sparse-estimates`) that the later proofs use: Lemma 10.6 (`lem:sparse-basic`: convex,
  monotone in `T`, `0 ∈ M_n(X)`), the neighbor inclusion `M_T(X) ⊆ M_{T+1}(X')` proved in the
  first part of Lemma 10.11 (`lem:sparse-profile`), and the third link condition
  `‖A(x)‖₂ ≤ 2R` of (10.5). The family depends on `k, R, η` and the sketch `A`.
* **Robust estimator.** `SparseSound F` is Lemma 10.8 (`lem:sparse-sound`) for the family `F`.
  "With probability at least `1 - β`" is the outer measure bound `P(bad) ≤ β`, under the law of
  `n` independent samples from `N(μ⋆, I_d)` (`sampleLaw`).
* **Random-sign maps.** `signMatrix σ` has entries `±1/√m`; `SparseRIP` is Fact 6.24
  (`fact:sparse-rip`, Baraniuk et al., Theorem 5.2) under the uniform law of the signs.
  Step 2 of the algorithm uses the identity map when `m = d` (`sketchMap`); the signs `σ` are then
  drawn and ignored.
* **Output laws.** `expMass s λ j = e^{-λ s_j} / ∑_i e^{-λ s_i}` is a finite law with
  probabilities proportional to `e^{-λ s_j}`. For a set `Θ` and a weight `g ≥ 0`,
  `gibbs Θ g (B) = ∫_{B ∩ Θ} g / ∫_Θ g` is "the density on `Θ` proportional to `g`" (Lebesgue
  measure on `ℝ^m`; the formula is the outer measure for non-measurable `B`).
* **The algorithm.** For a fixed linear sketch `A`, `algLaw` is the joint law of the transcript
  `(L̂, θ)` of steps 3 and 4 of Algorithm 10.19: the radius `L̂` of the two crossing mechanisms of
  Lemma 10.13 (`lem:sparse-radius`) and the point `θ ∈ 3R·B_m` of step 4. Step 5 ("output a
  minimizer of `‖z‖₁` subject to `‖A(z) - θ‖₂ ≤ 10 δ₀`, or `0`") does not have a unique output.
  Privacy is therefore stated for the transcript and for every measurable post-processing of it,
  and utility for every minimizer, together with feasibility of the program.
* **Utility and corruptions.** The randomness is the map (signs `σ`), then the samples `X⋆`, then
  the transcript. The adversary sees `X⋆` and the map. The utility clause says: outside a set of
  maps of probability at most `β/8`, outside a set of samples of probability at most `β/4`, for
  every corruption `X` of `X⋆` of fraction at most `η`, the transcript fails with probability at
  most `β/2`. For any adversary (any choice of `X` from `(σ, X⋆)`), the total failure probability
  is therefore at most `β/8 + β/4 + β/2 < β`.
* **Constants.** The absolute constants `C, c` of the theorem, and the constants `C_rob`, `C_A`
  the algorithm uses, are quantified before all parameters.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace SparseMean

/-! ### Vectors -/

/-- `ℝ^d` with the Euclidean norm. -/
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The `ℓ₁` norm `‖x‖₁`. -/
def l1Norm {d : ℕ} (x : Vec d) : ℝ := ∑ i, |x i|

/-- The `ℓ₁` ball `𝓑₁(L) = {x : ‖x‖₁ ≤ L}`. -/
def l1Ball (d : ℕ) (L : ℝ) : Set (Vec d) := {x | l1Norm x ≤ L}

/-- The support of `x`. -/
def supp {d : ℕ} (x : Vec d) : Finset (Fin d) := Finset.univ.filter fun i => x i ≠ 0

/-- `x` is `k`-sparse: `‖x‖₀ ≤ k`. -/
def IsSparse {d : ℕ} (k : ℕ) (x : Vec d) : Prop := (supp x).card ≤ k

/-- `x_S`: agrees with `x` on `S` and vanishes outside `S`. -/
def restrictTo {d : ℕ} (S : Finset (Fin d)) (x : Vec d) : Vec d :=
  WithLp.toLp 2 fun i => if i ∈ S then x i else 0

/-- `‖x‖_{2,k}`: the Euclidean norm of the `k` entries of `x` of largest absolute value, i.e. the
largest `‖x_S‖₂` over coordinate sets `S` with `|S| ≤ k`. -/
def sparseNorm {d : ℕ} (k : ℕ) (x : Vec d) : ℝ :=
  ⨆ S : {S : Finset (Fin d) // S.card ≤ k}, ‖restrictTo S.1 x‖

/-- `ψ(x) = x √(log(1/x))`. -/
def psi (x : ℝ) : ℝ := x * Real.sqrt (Real.log (1 / x))

/-! ### Linear sketches -/

/-- The linear map `x ↦ (⟨g_1, x⟩, …, ⟨g_m, x⟩)` with rows `g_i = G i`. -/
def matMap {m d : ℕ} (G : Matrix (Fin m) (Fin d) ℝ) : Vec d →ₗ[ℝ] Vec m where
  toFun x := WithLp.toLp 2 fun i => ∑ j, G i j * x j
  map_add' x y := by
    ext i
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext i
    simp [Finset.mul_sum, mul_left_comm]

/-- Random-sign rows: entry `(i, j)` is `1/√m` if `σ i j` and `-1/√m` otherwise. -/
def signMatrix {m d : ℕ} (σ : Fin m → Fin d → Bool) : Matrix (Fin m) (Fin d) ℝ :=
  fun i j => (if σ i j then 1 else -1) / Real.sqrt m

/-- The `m × d` matrix with ones at positions `(i, i)`; the identity map when `m = d`. -/
def idMatrix (m d : ℕ) : Matrix (Fin m) (Fin d) ℝ :=
  fun i j => if (i : ℕ) = j then 1 else 0

/-- Step 2 of Algorithm 10.19: the identity map if `m = d`, otherwise the random-sign map. -/
def sketchMap {m d : ℕ} (σ : Fin m → Fin d → Bool) : Vec d →ₗ[ℝ] Vec m :=
  matMap (if m = d then idMatrix m d else signMatrix σ)

/-- Definition 6.23 (`def:sparse-rip`): RIP at sparsity `s` with constant `δ`. -/
def IsRIP {d m : ℕ} (s : ℕ) (δ : ℝ) (A : Vec d →ₗ[ℝ] Vec m) : Prop :=
  ∀ x : Vec d, IsSparse s x → (1 - δ) * ‖x‖ ^ 2 ≤ ‖A x‖ ^ 2 ∧ ‖A x‖ ^ 2 ≤ (1 + δ) * ‖x‖ ^ 2

open Classical in
/-- The uniform law of the signs: the fraction of sign patterns `σ` in `G`. -/
def signProb (m d : ℕ) (G : Set (Fin m → Fin d → Bool)) : ℝ≥0∞ :=
  ((Finset.univ.filter fun σ => σ ∈ G).card : ℝ≥0∞) / Fintype.card (Fin m → Fin d → Bool)

/-- **Fact 6.24** (`fact:sparse-rip`; Baraniuk, Davenport, DeVore and Wakin, *A simple proof of
the restricted isometry property for random matrices*, Theorem 5.2). There is an absolute
constant `C_A ≥ 2` such that for `1 ≤ s ≤ d`, `d ≥ 2`, `β ∈ (0, 1)` and
`m ≥ C_A (s log d + log(1/β))`, the random-sign map satisfies RIP at sparsity `s` with constant
`1/10` with probability at least `1 - β`. A cited result. -/
def SparseRIP : Prop :=
  ∃ CA : ℝ, 2 ≤ CA ∧
    ∀ (s d m : ℕ) (β : ℝ), 1 ≤ s → s ≤ d → 2 ≤ d → 0 < β → β < 1 →
      CA * (s * Real.log d + Real.log (1 / β)) ≤ m →
      signProb m d {σ | ¬ IsRIP s (1 / 10) (matMap (signMatrix σ))} ≤ ENNReal.ofReal β

/-! ### Data, adjacency, corruption, samples -/

/-- Replacement adjacency for data sets of a fixed size `n`. -/
def Neighbor {n d : ℕ} (X X' : Fin n → Vec d) : Prop := ∃ j, ∀ i, i ≠ j → X i = X' i

/-- Definition 10.7 (`def:sparse-corruption`): `X` is an `η`-corruption of `X⋆`. -/
def IsCorruption {n d : ℕ} (η : ℝ) (Xs X : Fin n → Vec d) : Prop :=
  ((Finset.univ.filter fun i => X i ≠ Xs i).card : ℝ) ≤ η * n

/-- The law of `n` independent samples from `N(μ⋆, I_d)`. -/
def sampleLaw {d : ℕ} (μs : Vec d) (n : ℕ) : Measure (Fin n → Vec d) :=
  Measure.pi fun _ => multivariateGaussian μs (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Pure `ε`-differential privacy of a family of output laws, on measurable events. -/
def PureDP {D Ω : Type*} [MeasurableSpace Ω] (Adj : D → D → Prop) (P : D → Measure Ω)
    (ε : ℝ) : Prop :=
  ∀ ⦃X X'⦄, Adj X X' → ∀ B : Set Ω, MeasurableSet B →
    P X B ≤ ENNReal.ofReal (Real.exp ε) * P X' B

/-! ### Certifiable means (abstract) -/

/-- An abstract family of certifiable means `M_T(X) = F.M k R η A X T`, with the properties of
Definition 10.5 (`def:sparse-estimates`) used by the proof of Theorem 10.1. -/
structure CertFamily where
  /-- `M_T(X)` for sparsity `k`, radius `R`, corruption level `η` and sketch `A`. -/
  M : ∀ {n d m : ℕ}, ℕ → ℝ → ℝ → (Vec d →ₗ[ℝ] Vec m) → (Fin n → Vec d) → ℕ → Set (Vec d)
  /-- Lemma 10.6 (`lem:sparse-basic`), part 1. -/
  convex : ∀ {n d m : ℕ} (k : ℕ) (R η : ℝ) (A : Vec d →ₗ[ℝ] Vec m) (X : Fin n → Vec d) (T : ℕ),
    Convex ℝ (M k R η A X T)
  /-- Lemma 10.6 (`lem:sparse-basic`), part 2. -/
  mono : ∀ {n d m : ℕ} (k : ℕ) (R η : ℝ) (A : Vec d →ₗ[ℝ] Vec m) (X : Fin n → Vec d)
    (T T' : ℕ), T ≤ T' → M k R η A X T ⊆ M k R η A X T'
  /-- Lemma 10.6 (`lem:sparse-basic`), part 3 (under the standing assumptions on `η, R`). -/
  zero_mem : ∀ {n d m : ℕ} (k : ℕ) (R η : ℝ) (A : Vec d →ₗ[ℝ] Vec m) (X : Fin n → Vec d),
    0 < η → η ≤ 1 / 8 → 0 ≤ R → (0 : Vec d) ∈ M k R η A X n
  /-- Lemma 10.11 (`lem:sparse-profile`), part 1: `M_T(X) ⊆ M_{T+1}(X')` for neighbors. -/
  neighbor : ∀ {n d m : ℕ} (k : ℕ) (R η : ℝ) (A : Vec d →ₗ[ℝ] Vec m) (X X' : Fin n → Vec d)
    (T : ℕ), Neighbor X X' → T < n → M k R η A X T ⊆ M k R η A X' (T + 1)
  /-- The third link condition of (10.5): `‖A(x)‖₂ ≤ 2R`. -/
  sketch_le : ∀ {n d m : ℕ} (k : ℕ) (R η : ℝ) (A : Vec d →ₗ[ℝ] Vec m) (X : Fin n → Vec d)
    (T : ℕ), ∀ x ∈ M k R η A X T, ‖A x‖ ≤ 2 * R

variable (F : CertFamily)

/-- The two conclusions of Lemma 10.8 (`lem:sparse-sound`) for one data set `X`. -/
def SoundConclusions {n d m : ℕ} (k : ℕ) (R η Crob : ℝ) (A : Vec d →ₗ[ℝ] Vec m) (μs : Vec d)
    (X : Fin n → Vec d) : Prop :=
  (∀ T : ℕ, T ≤ n → ⌊η * n⌋₊ ≤ T → μs ∈ F.M k R η A X T) ∧
  (∀ T : ℕ, T ≤ n → η + T / n ≤ 1 / 8 →
    ∀ x ∈ F.M k R η A X T, sparseNorm k (x - μs) ≤ Crob * psi (η + T / n))

/-- **Lemma 10.8** (`lem:sparse-sound`, robust estimator) for the family `F`. A lemma of the
paper, proved there by sum of squares (Section 10.7.2); an explicit hypothesis in Milestone 1. -/
def SparseSound : Prop :=
  ∃ C Crob : ℝ, 0 < C ∧ 0 < Crob ∧
    ∀ (n d m k : ℕ) (R η β : ℝ) (A : Vec d →ₗ[ℝ] Vec m) (μs : Vec d),
      1 ≤ k → k ≤ d → 2 ≤ d → 2 ≤ R → 0 < η → η ≤ 1 / 8 → 0 < β → β < 1 →
      IsSparse k μs → ‖μs‖ ≤ R → ‖A μs‖ ≤ 2 * R →
      C * (k ^ 2 * Real.log d + Real.log (1 / β)) / psi η ^ 2 ≤ n →
      sampleLaw μs n
          {Xs | ¬ ∀ X : Fin n → Vec d, IsCorruption η Xs X →
            SoundConclusions F k R η Crob A μs X} ≤ ENNReal.ofReal β

/-! ### Algorithm 10.19 (`alg:sparse`) -/

/-- Definition 10.10 (`def:sparse-profile`): the radius profile
`f_X(L) = min {T ∈ {0, …, n} : M_T(X) ∩ 𝓑₁(L) ≠ ∅}`. -/
def profile {n d m : ℕ} (k : ℕ) (R η : ℝ) (A : Vec d →ₗ[ℝ] Vec m) (X : Fin n → Vec d)
    (L : ℝ) : ℕ :=
  sInf {T | T ≤ n ∧ (F.M k R η A X T ∩ l1Ball d L).Nonempty}

/-- The crossing score `Γ(j)` for profile values `f j = f_X(L_j)` and target `b`. -/
def crossScore (f : ℕ → ℝ) (b : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then max (f 0 - b) 0 else max (max (f j - b) (b - f (j - 1))) 0

/-- The finite law with probabilities proportional to `exp(-λ s_j)`. -/
def expMass {J : ℕ} (s : Fin (J + 1) → ℝ) (lam : ℝ) (j : Fin (J + 1)) : ℝ :=
  Real.exp (-lam * s j) / ∑ i, Real.exp (-lam * s i)

/-- The constant `C₀ = C_rob ψ(1/16)`. -/
def constC0 (Crob : ℝ) : ℝ := Crob * psi (1 / 16)

/-- The radius `δ₀ = C_rob ψ(7η)` (also `r = δ₀`). -/
def delta0 (Crob η : ℝ) : ℝ := Crob * psi (7 * η)

/-- The coarse grid `L_j = j √k`, `0 ≤ j ≤ ⌈R⌉`. -/
def coarseGrid (k : ℕ) (j : ℕ) : ℝ := j * Real.sqrt k

/-- The number of coarse steps `⌈R⌉`. -/
def coarseJ (R : ℝ) : ℕ := ⌈R⌉₊

/-- The fine grid `L'_j = L₋ + j √k δ₀` with `L₋ = max(0, L_c - √k)`. -/
def fineGrid (k : ℕ) (δ0 Lc : ℝ) (j : ℕ) : ℝ := max 0 (Lc - Real.sqrt k) + j * Real.sqrt k * δ0

/-- The number of fine steps `⌈(1 + C₀)/δ₀⌉ + 1`. -/
def fineJ (Crob η : ℝ) : ℕ := ⌈(1 + constC0 Crob) / delta0 Crob η⌉₊ + 1

/-- Lemma 10.13 (`lem:sparse-radius`): the coarse crossing law (privacy `ε/4`, target `n/32`). -/
def coarseMass {n d m : ℕ} (k : ℕ) (R η ε : ℝ) (A : Vec d →ₗ[ℝ] Vec m) (X : Fin n → Vec d)
    (j : Fin (coarseJ R + 1)) : ℝ :=
  expMass (fun i : Fin (coarseJ R + 1) =>
      crossScore (fun i => (profile F k R η A X (coarseGrid k i) : ℝ)) (n / 32) i)
    (ε / 4 / 2) j

/-- Lemma 10.13: the fine crossing law after coarse index `j₁` (privacy `ε/4`, target `2ηn`). -/
def fineMass {n d m : ℕ} (k : ℕ) (R η ε Crob : ℝ) (A : Vec d →ₗ[ℝ] Vec m)
    (X : Fin n → Vec d) (j₁ : ℕ) (j : Fin (fineJ Crob η + 1)) : ℝ :=
  expMass (fun i : Fin (fineJ Crob η + 1) =>
      crossScore (fun i => (profile F k R η A X
        (fineGrid k (delta0 Crob η) (coarseGrid k j₁) i) : ℝ)) (2 * η * n) i)
    (ε / 4 / 2) j

/-- The selected radius `L̂ = L'_{j₂}` for coarse index `j₁` and fine index `j₂`. -/
def radiusOf (k : ℕ) (Crob η : ℝ) (j₁ j₂ : ℕ) : ℝ :=
  fineGrid k (delta0 Crob η) (coarseGrid k j₁) j₂

/-- The score `S_{X,L}(θ) = min ({n} ∪ {T : ‖θ - A(x)‖₂ ≤ r for some x ∈ M_T(X) ∩ 𝓑₁(L)})`. -/
def score {n d m : ℕ} (k : ℕ) (R η : ℝ) (A : Vec d →ₗ[ℝ] Vec m) (X : Fin n → Vec d)
    (L r : ℝ) (θ : Vec m) : ℕ :=
  sInf ({n} ∪ {T | T ≤ n ∧ ∃ x ∈ F.M k R η A X T ∩ l1Ball d L, ‖θ - A x‖ ≤ r})

/-- The law on `Θ` with density proportional to `g`. -/
def gibbs {m : ℕ} (Θ : Set (Vec m)) (g : Vec m → ℝ≥0∞) : Measure (Vec m) :=
  (∫⁻ θ in Θ, g θ)⁻¹ • (volume.restrict Θ).withDensity g

/-- Step 4: the law of `θ ∈ Θ = 3R·B_m` with density proportional to `exp(-ε S_{X,L}(θ)/4)`,
with `r = δ₀`. -/
def thetaLaw {n d m : ℕ} (k : ℕ) (R η ε Crob : ℝ) (A : Vec d →ₗ[ℝ] Vec m)
    (X : Fin n → Vec d) (L : ℝ) : Measure (Vec m) :=
  gibbs (Metric.closedBall 0 (3 * R))
    fun θ => ENNReal.ofReal (Real.exp (-(ε / 4) * score F k R η A X L (delta0 Crob η) θ))

/-- Steps 3 and 4 of Algorithm 10.19 for a fixed sketch `A`: the joint law of `(L̂, θ)`. -/
def algLaw {n d m : ℕ} (k : ℕ) (R η ε Crob : ℝ) (A : Vec d →ₗ[ℝ] Vec m)
    (X : Fin n → Vec d) : Measure (ℝ × Vec m) :=
  ∑ q : Fin (coarseJ R + 1) × Fin (fineJ Crob η + 1),
    ENNReal.ofReal (coarseMass F k R η ε A X q.1 * fineMass F k R η ε Crob A X q.1 q.2) •
      (thetaLaw F k R η ε Crob A X (radiusOf k Crob η q.1 q.2)).map
        fun θ => (radiusOf k Crob η q.1 q.2, θ)

/-- `z` minimizes `‖z‖₁` subject to `‖A(z) - θ‖₂ ≤ E` (step 5, basis pursuit). -/
def IsBPMin {d m : ℕ} (A : Vec d →ₗ[ℝ] Vec m) (θ : Vec m) (E : ℝ) (z : Vec d) : Prop :=
  ‖A z - θ‖ ≤ E ∧ ∀ z' : Vec d, ‖A z' - θ‖ ≤ E → l1Norm z ≤ l1Norm z'

/-- Step 1: `η = c α / √(log(1/α))`. -/
def etaOf (c α : ℝ) : ℝ := c * α / Real.sqrt (Real.log (1 / α))

/-- Step 1: `m = min {d, ⌈2 C_A (k log d + log(8/β))⌉}`. -/
def sketchDim (CA : ℝ) (d k : ℕ) (β : ℝ) : ℕ :=
  min d ⌈2 * CA * (k * Real.log d + Real.log (8 / β))⌉₊

/-- The sample-size bound (10.1) without the constant `C`. -/
def sampleBound (d k : ℕ) (ε β α R : ℝ) : ℝ :=
  (k ^ 2 * Real.log d + Real.log (1 / β)) / α ^ 2 +
    Real.sqrt (Real.log (1 / α)) / (α * ε) * (k * Real.log d + Real.log (1 / (α * β))) +
    Real.log R / ε * (k * Real.log d + Real.log (1 / β))

/-! ### Theorem 10.1 -/

/-- **Theorem 10.1** (`thm:sparse-main`), without the running-time sentence, for Algorithm 10.19
with the family `F` of certifiable means. There are absolute constants `C, c > 0` (and constants
`C_rob, C_A > 0` used by the algorithm) such that for `1 ≤ k ≤ d`, `d ≥ 2`, `ε ∈ (0, 1]`,
`β ∈ (0, 1/10)`, `α ∈ (0, c]` and `R ≥ 2`:

1. for every linear sketch `A`, steps 3 and 4 have a probability law on every data set, and this
   law and every measurable post-processing of it are pure `ε`-differentially private;
2. if `n ≥ C · sampleBound`, then for every `k`-sparse `μ⋆` with `‖μ⋆‖₂ ≤ R`: outside a set of
   signs of probability at most `β/8`, outside a set of samples of probability at most `β/4`, for
   every `η₀`-corruption `X` of the samples with `η₀ ≤ c α / √(log(1/α))`, with probability at
   least `1 - β/2` over the transcript the program of step 5 is feasible and every minimizer `z`
   has `‖z - μ⋆‖₂ ≤ α`. -/
def Theorem10_1_Law : Prop :=
  ∃ C c Crob CA : ℝ, 0 < C ∧ 0 < c ∧ 0 < Crob ∧ 0 < CA ∧
    ∀ (n d k : ℕ) (ε β α R : ℝ), 1 ≤ k → k ≤ d → 2 ≤ d → 0 < ε → ε ≤ 1 → 0 < β → β < 1 / 10 →
      0 < α → α ≤ c → 2 ≤ R →
      -- privacy, for every sketch
      (∀ A : Vec d →ₗ[ℝ] Vec (sketchDim CA d k β),
        (∀ X : Fin n → Vec d, IsProbabilityMeasure (algLaw F k R (etaOf c α) ε Crob A X)) ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (post : ℝ × Vec (sketchDim CA d k β) → Ω),
          Measurable post →
          PureDP Neighbor (fun X : Fin n → Vec d =>
            (algLaw F k R (etaOf c α) ε Crob A X).map post) ε) ∧
      -- utility, robust to corruptions
      (C * sampleBound d k ε β α R ≤ n →
        ∀ μs : Vec d, IsSparse k μs → ‖μs‖ ≤ R →
          ∃ Gmap : Set (Fin (sketchDim CA d k β) → Fin d → Bool),
            signProb _ d Gmapᶜ ≤ ENNReal.ofReal (β / 8) ∧
            ∀ σ ∈ Gmap, ∃ Gdata : Set (Fin n → Vec d),
              sampleLaw μs n Gdataᶜ ≤ ENNReal.ofReal (β / 4) ∧
              ∀ Xs ∈ Gdata, ∀ η₀ : ℝ, η₀ ≤ etaOf c α → ∀ X : Fin n → Vec d,
                IsCorruption η₀ Xs X →
                algLaw F k R (etaOf c α) ε Crob (sketchMap σ) X
                    {o | ¬ ((∃ z : Vec d, ‖sketchMap σ z - o.2‖ ≤ 10 * delta0 Crob (etaOf c α)) ∧
                      ∀ z : Vec d, IsBPMin (sketchMap σ) o.2 (10 * delta0 Crob (etaOf c α)) z →
                        ‖z - μs‖ ≤ α)}
                  ≤ ENNReal.ofReal (β / 2))

end SparseMean
