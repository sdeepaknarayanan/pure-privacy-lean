import SparseMean.Statement
import MaxCut.Encoding
import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
import CslibFrontier.Privacy.DifferentialPrivacy.Basic
import Cslib.Probability.PMF

/-!
# Theorem 10.1 in the bit model: statement (M4.0, for review)

This file states Theorem 10.1 (`thm:sparse-main`, private sparse mean estimation) for one
multitape Turing machine, in the style of `MaxCut/Statement.lean`. It reuses the definitions of
`SparseMean/Statement.lean` (M1) for the Gaussian model, corruptions, `η = cα/√log(1/α)` and the
sample-size bound, and adds the encodings, the record map `π` and the machine model.

## Conventions

* **Inputs.** An input is the public parameters `(k, d, R, ε, α, β)`, with `k, d` in binary and
  `R, ε, α, β` rational, then the number `ℓ₀` of binary digits after the point, then the records.
  A record is a list of integers `z`, standing for the coordinates `z 2^{-ℓ₀}`. Each coordinate is
  written as in `def:sparse-record-map` (`numerical_implementation.tex` lines 67–68): its sign,
  then the binary digits of its absolute value, with exactly `ℓ₀` digits after the binary point
  (`encCoord`). The number of records is the sample size `n`; it is not written separately. A
  data set `X : Fin n → Fin d → ℤ` is the input `records X`.
* **Outputs.** A list of rationals `y`; the estimate is `μ̂_j = y.getD j 0` (`outVec`).
* **Algorithms.** As in `MaxCut.RunsWithin`: a function `A` of the encoded input and a coin
  string, with a coin count `coins m` for inputs of length `m`; one deterministic multitape
  machine computes `A` within `K (|x| + 1)^D` steps and cells on every input `x` and every coin
  string of length exactly `coins |x|`. The output law `lawOf A coins x` applies `A` to
  `coins |x|` fair coins.
* **One machine.** `A`, `coins`, `K` and `D` are chosen once, after the absolute constants `C, c`
  and before all parameters. So the exponent `D` is absolute, and the parameters are read from the
  input. The paper's bound `poly(n, d, ℓ)` (`numerical_implementation.tex` lines 4–5, 453–467)
  holds under the sample-size condition. Since `|x| ≥ n + d` for well-formed inputs with `n ≥ 1`,
  it is a bound `K (|x| + 1)^D`. On the other inputs the machine must still stop within the bound.
* **Parameter tests** (a deviation from the paper's algorithm). The natural running time is also
  polynomial in `1/ε`, `log R` and `log(1/δ₀)`, which need not be polynomial in `|x|`. So the
  machine first runs rational tests on the public input, such as `1/ε ≤ n`, `log₂ R ≤ n`,
  `α² n ≥ 1` and `log₂(1/β) ≤ n`. The tests are implied by the sample-size condition
  `n ≥ C · sampleBound`. If one fails, the machine outputs a constant. The tests read only the
  parameters and `n`, which neighboring data sets share, so privacy is unaffected.
* **The rational `η`** (`numerical_implementation.tex` lines 30–39). The algorithm replaces
  `η = cα/√log(1/α)` by a rational upper bound, and the analysis only uses that this rational
  lies between `η` and `2η`. Here it is a function `etaQ` of `α`, chosen with the algorithm and
  constrained to that range.
* **Record map `π`** (`def:sparse-record-map`, lines 54–64). `ℓ₀` is the least nonnegative
  integer with `2^{-ℓ₀} ≤ etaQ(α) / (20 k)` (`meshOf`), and `R̄` is a rational with
  `R + 2√d + √(2 log(8n/β)) ≤ R̄ ≤ R + 2√d + √(2 log(8n/β)) + 1` (`RbarOK`). Then `π(x) = 0` if
  some `|x_j| > R̄`; otherwise `π(x)_j` is the largest multiple of `2^{-ℓ₀}` that is at most `x_j`.
  `roundRec` returns the integers `2^{ℓ₀} π(x)_j`. The utility clause holds for every such `R̄`.
  The algorithm does not receive `R̄`.
* **Privacy domain.** Privacy is stated for every `ℓ₀` and every data set of `n` records of `d`
  integers, not only for those in the image of `π`. The image of `π` is contained in this
  domain. This is the use of `fact:dp-closure` in lines 188–190.
* **Utility.** As in `SparseMean.Theorem10_1_Law`, in sequential form: a set `Gdata` of Gaussian
  samples of probability at least `1 - β/2`, and for every `X⋆ ∈ Gdata`, every `η₀ ≤ η` and every
  `η₀`-corruption `X` of `X⋆` (chosen after seeing `X⋆`), the algorithm on the records `π(X)`
  errs with probability at most `β/2`. The sketch is drawn from the algorithm's coins, so unlike
  in `Theorem10_1_Law` the corruption cannot depend on it.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace SparseMean.Bit

open Encoding

/-! ### Inputs and outputs -/

/-- The public parameters `(k, d, R, ε, α, β)`. -/
abbrev Params := ℕ × ℕ × ℚ × ℚ × ℚ × ℚ

/-- The parameters: `k` and `d` in binary, then `R, ε, α, β`. -/
def encParams : Params ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encRat (encPair encRat (encPair encRat encRat))))

/-- A coordinate `z 2^{-ℓ₀}` of a record: its sign (`true` for negative), then the binary digits of
`|z| / 2^{ℓ₀}` (the integer part; framed, least significant first, as `encNat`), then exactly `ℓ₀`
binary digits after the point (those of `|z| mod 2^{ℓ₀}`, least significant first). -/
def encCoordFun (ℓ₀ : ℕ) (z : ℤ) : List Bool :=
  decide (z < 0) :: (frame (encNat (z.natAbs / 2 ^ ℓ₀)) ++
    List.ofFn fun i : Fin ℓ₀ => (z.natAbs % 2 ^ ℓ₀).testBit i)

theorem encCoordFun_injective (ℓ₀ : ℕ) : Function.Injective (encCoordFun ℓ₀) := by
  intro z z' h
  simp only [encCoordFun, List.cons.injEq, decide_eq_decide] at h
  obtain ⟨hs, h⟩ := h
  obtain ⟨hq, hr⟩ := frame_append_inj h
  have hq' : z.natAbs / 2 ^ ℓ₀ = z'.natAbs / 2 ^ ℓ₀ := encNat.injective hq
  have hr' : z.natAbs % 2 ^ ℓ₀ = z'.natAbs % 2 ^ ℓ₀ := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < ℓ₀
    · simpa using congrFun (List.ofFn_injective hr) ⟨i, hi⟩
    · have h1 : z.natAbs % 2 ^ ℓ₀ < 2 ^ i :=
        (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h2 : z'.natAbs % 2 ^ ℓ₀ < 2 ^ i :=
        (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  have habs : z.natAbs = z'.natAbs := by
    rw [← Nat.div_add_mod z.natAbs (2 ^ ℓ₀), ← Nat.div_add_mod z'.natAbs (2 ^ ℓ₀), hq', hr']
  rcases Int.natAbs_eq_natAbs_iff.1 habs with h' | h'
  · exact h'
  · omega

/-- The coordinates with `ℓ₀` digits after the point. -/
def encCoord (ℓ₀ : ℕ) : ℤ ↪ List Bool := ⟨encCoordFun ℓ₀, encCoordFun_injective ℓ₀⟩

/-- The digits after the point and the records: `ℓ₀` framed, then the list of records, each a
list of coordinates `encCoord ℓ₀`. -/
def encRecords : ℕ × List (List ℤ) ↪ List Bool :=
  ⟨fun a => frame (encNat a.1) ++ encList (encList (encCoord a.1)) a.2, by
    rintro ⟨ℓ, l⟩ ⟨ℓ', l'⟩ h
    obtain ⟨h1, h2⟩ := frame_append_inj h
    obtain rfl : ℓ = ℓ' := encNat.injective h1
    have h3 : l = l' := (encList (encList (encCoord ℓ))).injective h2
    rw [h3]⟩

/-- An input: the parameters, the number `ℓ₀` of digits after the point, and the records. -/
abbrev Inst := Params × ℕ × List (List ℤ)

/-- An input: the parameters, framed, then `encRecords`. -/
def encInst : Inst ↪ List Bool := encPair encParams encRecords

/-- An output: a list of rationals. -/
def encOut : List ℚ ↪ List Bool := encList encRat

/-- A data set of `n` records of `d` integers (coordinates `z 2^{-ℓ₀}`). -/
abbrev Data (n d : ℕ) := Fin n → Fin d → ℤ

/-- The records of a data set, in order. -/
def records {n d : ℕ} (X : Data n d) : List (List ℤ) := List.ofFn fun i => List.ofFn (X i)

/-- Replace-one adjacency of data sets: they differ in at most one record. -/
def QNeighbor {n d : ℕ} (X X' : Data n d) : Prop := ∃ j, ∀ i, i ≠ j → X i = X' i

/-- The estimate read from an output: `μ̂_j = y.getD j 0`. -/
def outVec (d : ℕ) (y : List ℚ) : Fin d → ℝ := fun j => (y.getD j 0 : ℝ)

/-! ### Randomized algorithms on Turing machines -/

/-- The inputs that the output law uses: an input `x` together with exactly `coins |x|` coins. -/
abbrev CoinInput (coins : ℕ → ℕ) : Type :=
  {xr : Inst × List Bool // xr.2.length = coins (encInst xr.1).length}

/-- `A` is computed by one multitape Turing machine within `K (|x| + 1)^D` steps and cells on
every input `x` with exactly `coins |x|` coins, and the coin count is at most `K (m + 1)^D` on
inputs of length `m` (as `MaxCut.RunsWithin`). -/
def RunsWithin (A : Inst × List Bool → List ℚ) (coins : ℕ → ℕ) (K D : ℕ) : Prop :=
  (∀ m, coins m ≤ K * (m + 1) ^ D) ∧
  Turing.MultiTapeTM.ComputableInTimeAndSpace (fun a : CoinInput coins => A a.1)
    ((Function.Embedding.subtype _).trans (encPair encInst encBits)) encOut
    (fun a => K * ((encInst a.1.1).length + 1) ^ D)
    (fun a => K * ((encInst a.1.1).length + 1) ^ D)

/-- The output law of `A` on the input `x`: `A` applied to `coins |x|` fair coins. -/
def lawOf (A : Inst × List Bool → List ℚ) (coins : ℕ → ℕ) (x : Inst) : PMF (List ℚ) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin (coins (encInst x).length) → Bool)).map
    fun r => A (x, List.ofFn r)

/-! ### The record map `π` -/

/-- `ℓ₀`: the least nonnegative integer with `2^{-ℓ₀} ≤ η / (20 k)`, that is, with
`2^{ℓ₀} ≥ 20 k / η` (`def:sparse-record-map`, line 56). -/
def meshOf (k : ℕ) (η : ℚ) : ℕ := Nat.clog 2 ⌈(20 * k / η : ℚ)⌉₊

/-- `R̄` is admissible: `R + 2√d + √(2 log(8n/β)) ≤ R̄ ≤ R + 2√d + √(2 log(8n/β)) + 1`. -/
def RbarOK (R : ℝ) (n d : ℕ) (β : ℝ) (Rb : ℝ) : Prop :=
  R + 2 * Real.sqrt d + Real.sqrt (2 * Real.log (8 * n / β)) ≤ Rb ∧
    Rb ≤ R + 2 * Real.sqrt d + Real.sqrt (2 * Real.log (8 * n / β)) + 1

open Classical in
/-- The record map `π = π_{ℓ₀, R̄}` (`def:sparse-record-map`), as the integers `2^{ℓ₀} π(x)_j`:
`π(x) = 0` if some `|x_j| > R̄`, and otherwise `π(x)_j` is the largest multiple of `2^{-ℓ₀}` that
is at most `x_j`. -/
def roundRec {d : ℕ} (ℓ₀ : ℕ) (Rb : ℚ) (x : Vec d) : Fin d → ℤ :=
  if ∃ j, (Rb : ℝ) < |x j| then 0 else fun j => ⌊x j * 2 ^ ℓ₀⌋

/-! ### Theorem 10.1 -/

/-- **Theorem 10.1** (`thm:sparse-main`), bit model. There are absolute constants `C, c > 0`, a
rational stand-in `etaQ(α) ∈ [η, 2η]` for `η = cα/√log(1/α)`, one algorithm `A` with coin count
`coins`, and `K, D` such that `A` runs within `K (|x| + 1)^D` on every input, and for all
parameters `1 ≤ k ≤ d`, `d ≥ 2`, `0 < ε ≤ 1`, `0 < β < 1/10`, `0 < α ≤ c`, `R ≥ 2`:

1. (privacy) for every `n` and every `ℓ₀`, `A` is pure `ε`-differentially private, under
   replace-one adjacency, on the data sets of `n` records of `d` integers;
2. (utility) if `n ≥ C (sample bound (10.1))`, then for every `k`-sparse `μ⋆` with `‖μ⋆‖₂ ≤ R` and
   every admissible `R̄`: with probability at least `1 - β/2` over `X⋆ ~ N(μ⋆, I_d)^n`, every
   `η₀`-corruption `X` of `X⋆` with `η₀ ≤ η` gives, on the records `π(X)` with
   `ℓ₀ = meshOf k (etaQ α)`, an estimate with `‖μ̂ - μ⋆‖₂ ≤ α` with probability at least
   `1 - β/2`. -/
def Theorem10_1 : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∃ etaQ : ℚ → ℚ, (∀ α : ℚ, 0 < α → (α : ℝ) ≤ c →
      etaOf c α ≤ etaQ α ∧ (etaQ α : ℝ) ≤ 2 * etaOf c α) ∧
    ∃ (A : Inst × List Bool → List ℚ) (coins : ℕ → ℕ) (K D : ℕ), RunsWithin A coins K D ∧
      ∀ (n d k : ℕ) (R ε α β : ℚ), 1 ≤ k → k ≤ d → 2 ≤ d → 0 < ε → ε ≤ 1 → 0 < β →
        β < 1 / 10 → 0 < α → (α : ℝ) ≤ c → 2 ≤ R →
        -- privacy, on every data set of integer records, for every mesh
        (∀ ℓ₀ : ℕ, Cslib.Privacy.DifferentiallyPrivate (QNeighbor (n := n) (d := d))
          (fun X => lawOf A coins ((k, d, R, ε, α, β), ℓ₀, records X)) ε 0) ∧
        -- utility, on the records `π(X)` of a corruption `X` of Gaussian samples
        (C * sampleBound d k ε β α R ≤ n →
          ∀ μs : Vec d, IsSparse k μs → ‖μs‖ ≤ R → ∀ Rb : ℚ, RbarOK R n d β Rb →
            ∃ Gdata : Set (Fin n → Vec d),
              sampleLaw μs n Gdataᶜ ≤ ENNReal.ofReal (β / 2) ∧
              ∀ Xs ∈ Gdata, ∀ η₀ : ℝ, η₀ ≤ etaOf c α → ∀ X : Fin n → Vec d,
                IsCorruption η₀ Xs X →
                (lawOf A coins ((k, d, R, ε, α, β), meshOf k (etaQ α),
                    records fun i => roundRec (meshOf k (etaQ α)) Rb (X i))).toOuterMeasure
                  {y | (α : ℝ) ^ 2 < ∑ j, (outVec d y j - μs j) ^ 2}
                  ≤ ENNReal.ofReal (β / 2))

end SparseMean.Bit
