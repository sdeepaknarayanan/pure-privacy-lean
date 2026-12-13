import SparseMean.SoS.Family

/-!
# The deficit for the sos-lean solver: definitions

See `SparseMean/Bit/DEFICIT.md` §0–§1 and Appendix A.6 for the score used by
the finite algorithm. The program `𝒫^L_T` extends the ideal program `𝒫_{X,T}`
(`progSystem`) with the following variables and constraints:
* the candidate indeterminates `μ̃, s, y, t ∈ ℝ^d` and `λ`;
* the ball `B - ∑ v² ≥ 0` and the Boolean bounds `wᵢ ≥ 0`, `1 - wᵢ ≥ 0`;
* the `ℓ₁`, norm and top-`k` constraints.

The cardinality constraint `∑ wᵢ - n + T ≥ 0` takes a real threshold `T`. Approximate satisfaction
is sos-lean's `PseudoExpectation.ApproxSatisfies`, the notion of the solver
(`SoS.Solver.Correct`). The slack is `ν_c F(T)` with `F(T) = 2^{⌊κT⌋}(1 + {κT})`. Proximity is a
condition on the first moments `Ẽ[μ̃]`.

Defined here: `cert` (`T`-certifiability), `deficit` (the infimum over `T ∈ [0, n]`, `n` if
none), `profile` (the same without proximity).
-/

open MvPolynomial SoS
open scoped BigOperators

noncomputable section

namespace SparseMean.Deficit

/-- The candidate indeterminates: `(0, j) = μ̃ⱼ`, `(1, j) = sⱼ`, `(2, j) = yⱼ`, `(3, j) = tⱼ`, and
`λ`. -/
abbrev CVar (d : ℕ) := (Fin 4 × Fin d) ⊕ Unit

/-- All indeterminates: those of `𝒫_{X,T}` (`PVar`), then the candidate ones. -/
abbrev DVar (n d : ℕ) (ι : Type) := PVar n d ι ⊕ CVar d

variable {n d m : ℕ} {ι : Type}

/-- `wᵢ`. -/
def wD (i : Fin n) : MvPolynomial (DVar n d ι) ℝ := X (Sum.inl (Sum.inl i))

/-- `Y_{i,a}`. -/
def yD (i : Fin n) (a : Fin d) : MvPolynomial (DVar n d ι) ℝ :=
  X (Sum.inl (Sum.inr (Sum.inl (i, a))))

/-- A candidate indeterminate. -/
def cand (q : Fin 4) (j : Fin d) : MvPolynomial (DVar n d ι) ℝ := X (Sum.inr (Sum.inl (q, j)))

/-- `μ̃ⱼ`. -/
def muT (j : Fin d) : MvPolynomial (DVar n d ι) ℝ := cand 0 j
/-- `sⱼ`. -/
def sV (j : Fin d) : MvPolynomial (DVar n d ι) ℝ := cand 1 j
/-- `yⱼ`. -/
def yT (j : Fin d) : MvPolynomial (DVar n d ι) ℝ := cand 2 j
/-- `tⱼ`. -/
def tV (j : Fin d) : MvPolynomial (DVar n d ι) ℝ := cand 3 j
/-- `λ`. -/
def lamV : MvPolynomial (DVar n d ι) ℝ := X (Sum.inr (Sum.inr ()))

/-- `μⱼ(Y) = (1/n) ∑ᵢ Y_{i,j}`. -/
def meanD (j : Fin d) : MvPolynomial (DVar n d ι) ℝ := C (1 / n : ℝ) * ∑ i : Fin n, yD i j

/-- The public parameters of the deficit (`DEFICIT.md` §1.1): sparsity `k`, the norm bound `R`,
the `ℓ₁` radius `L`, the rational `ψ̄ ≥ ψ(η)`, the ball constant `B`, the proximity radius `r`, the
slacks `ν_c, ν_ρ`, the rate `κ`, and the sketch matrix `A`. -/
structure Params (d m : ℕ) where
  k : ℕ
  R : ℝ
  L : ℝ
  psiB : ℝ
  ball : ℝ
  r : ℝ
  nuc : ℝ
  nur : ℝ
  kappa : ℕ
  A : Fin m → Fin d → ℝ

/-! ### The inequalities -/

section Ineqs

variable [Fintype ι]

/-- The ball `B - ∑_v v²`. -/
def ballP (B : ℝ) : MvPolynomial (DVar n d ι) ℝ := C B - ∑ v, X v ^ 2

/-- The cardinality constraint `∑ᵢ wᵢ - n + T`, for a real threshold `T`. -/
def cardD (T : ℝ) : MvPolynomial (DVar n d ι) ℝ := ∑ i, wD i + C (T - n)

/-- The `ℓ₁` constraint `L - ∑ⱼ sⱼ`. -/
def gL (L : ℝ) : MvPolynomial (DVar n d ι) ℝ := C L - ∑ j : Fin d, sV j

/-- `R² - ‖μ̃‖²`. -/
def normR (R : ℝ) : MvPolynomial (DVar n d ι) ℝ := C (R ^ 2) - ∑ j : Fin d, muT j ^ 2

/-- `(A μ̃)ᵢ`. -/
def sketchP (A : Fin m → Fin d → ℝ) (i : Fin m) : MvPolynomial (DVar n d ι) ℝ :=
  ∑ j, C (A i j) * muT j

/-- `4R² - ‖A μ̃‖²`. -/
def normA (R : ℝ) (A : Fin m → Fin d → ℝ) : MvPolynomial (DVar n d ι) ℝ :=
  C (4 * R ^ 2) - ∑ i, sketchP A i ^ 2

/-- `ψ̄² - kλ - ∑ⱼ tⱼ`. -/
def topK (psiB : ℝ) (k : ℕ) : MvPolynomial (DVar n d ι) ℝ :=
  C (psiB ^ 2) - C (k : ℝ) * lamV - ∑ j : Fin d, tV j

/-- The inequalities of `𝒫^L_T` (`DEFICIT.md` §1.2). -/
def ineqs (P : Params d m) (T : ℝ) : Set (MvPolynomial (DVar n d ι) ℝ) :=
  {ballP P.ball, cardD T, gL P.L, normR P.R, normA P.R P.A, topK P.psiB P.k} ∪
    Set.range (fun i : Fin n => wD i) ∪ Set.range (fun i : Fin n => 1 - wD i) ∪
    Set.range (fun j : Fin d => sV j - muT j) ∪ Set.range (fun j : Fin d => sV j + muT j) ∪
    Set.range (fun j : Fin d => yT j - (muT j - meanD j) ^ 2) ∪ Set.range (fun j : Fin d => tV j) ∪
    Set.range (fun j : Fin d => tV j - yT j + lamV)

/-- **The program `𝒫^L_T`** (`DEFICIT.md` §1.2): the inequalities `ineqs`, and the equations of
`𝒫_{X,T}` (`progSystem`, which do not depend on `T`) renamed into the larger variable set. -/
def sys (P : Params d m) (eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ)) (X : Fin n → Vec d)
    (T : ℝ) : System (DVar n d ι) :=
  ⟨ineqs P T, rename Sum.inl '' (progSystem eqs X 0).eq⟩

end Ineqs

/-! ### Slack schedule, certifiability, deficit, profile -/

/-- `F(T) = 2^{⌊κT⌋}(1 + {κT})`, the piecewise-linear interpolation of `2^{κT}`. -/
def slackF (κ : ℕ) (T : ℝ) : ℝ := (2 : ℝ) ^ ⌊(κ : ℝ) * T⌋ * (1 + Int.fract ((κ : ℝ) * T))

/-- The constraint slack `η(T) = ν_c F(T)`. -/
def slack (P : Params d m) (T : ℝ) : ℝ := P.nuc * slackF P.kappa T

/-- The first moments `Ẽ[μ̃]`. -/
def meanT {ℓ : ℕ} (E : PseudoExpectation (DVar n d ι) ℓ) (j : Fin d) : ℝ := E (muT j)

/-- `‖A Ẽ[μ̃] - θ‖₂`. -/
def proxDist (P : Params d m) {ℓ : ℕ} (E : PseudoExpectation (DVar n d ι) ℓ) (θ : Fin m → ℝ) :
    ℝ :=
  Real.sqrt (∑ i, (∑ j, P.A i j * meanT E j - θ i) ^ 2)

variable [Fintype ι]

/-- `Ẽ` witnesses the program at threshold `T` (no proximity). -/
def Feasible (P : Params d m) (eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ))
    (X : Fin n → Vec d) (T : ℝ) (E : PseudoExpectation (DVar n d ι) 8) : Prop :=
  E.ApproxSatisfies (sys P eqs X T) (slack P T)

/-- **`θ` is `T`-certifiable** (`DEFICIT.md` §0): some degree-`8` pseudoexpectation satisfies
`𝒫^L_T` up to `ν_c F(T)` and has `‖A Ẽ[μ̃] - θ‖₂ ≤ r + ν_ρ T`. -/
def Cert (P : Params d m) (eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ))
    (X : Fin n → Vec d) (θ : Fin m → ℝ) (T : ℝ) : Prop :=
  ∃ E : PseudoExpectation (DVar n d ι) 8, Feasible P eqs X T E ∧
    proxDist P E θ ≤ P.r + P.nur * T

/-- The program is feasible at `T` (the profile's condition). -/
def CertNP (P : Params d m) (eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ))
    (X : Fin n → Vec d) (T : ℝ) : Prop :=
  ∃ E : PseudoExpectation (DVar n d ι) 8, Feasible P eqs X T E

open Classical in
/-- **The deficit** `σ_{X,L}(θ)`: the infimum of the `T ∈ [0, n]` at which `θ` is
`T`-certifiable, and `n` if there is none. -/
def deficit (P : Params d m) (eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ))
    (X : Fin n → Vec d) (θ : Fin m → ℝ) : ℝ :=
  if ∃ T ∈ Set.Icc (0 : ℝ) n, Cert P eqs X θ T then
    sInf {T | T ∈ Set.Icc (0 : ℝ) n ∧ Cert P eqs X θ T}
  else n

open Classical in
/-- **The profile** `f_X(L)`: the same infimum without proximity. -/
def profile (P : Params d m) (eqs : Set (MvPolynomial ((Fin n × Fin d) ⊕ ι) ℝ))
    (X : Fin n → Vec d) : ℝ :=
  if ∃ T ∈ Set.Icc (0 : ℝ) n, CertNP P eqs X T then
    sInf {T | T ∈ Set.Icc (0 : ℝ) n ∧ CertNP P eqs X T}
  else n

end SparseMean.Deficit
